import ctypes as C, sys, os, time, pathlib, json
from collections import Counter
n=int(sys.argv[1]); chunk=int(sys.argv[2]) if len(sys.argv)>2 else 1<<24
if chunk<=0 or chunk%32: raise ValueError("chunk must be a positive multiple of 32")
tb=time.perf_counter()
I=C.c_int; U=C.c_uint; L=C.c_uint64; Z=C.c_size_t; P=C.c_void_p; S=C.c_char_p
libpath=os.environ["KQK_NVRTC_DIR"]
os.environ["PATH"]=libpath+os.pathsep+os.environ["PATH"]
dlls=os.add_dll_directory(libpath)
rt=C.WinDLL(os.path.join(libpath,"nvrtc64_130_0.dll"))
dr=C.WinDLL("nvcuda.dll")
def api(d,n,*args):
 f=getattr(d,n); f.argtypes=args; f.restype=I
 def call(*vals):
  rc=f(*vals)
  if rc: raise RuntimeError(f"{n} failed: {rc}")
 return call
def r(n,*a):return api(rt,n,*a)
def c(n,*a):return api(dr,n,*a)
ref=C.byref
c("cuInit",U)(0)
device=I()
c("cuDeviceGet",P,I)(ref(device),0)
ctx=P()
c("cuDevicePrimaryCtxRetain",P,I)(ref(ctx),device)
c("cuCtxSetCurrent",P)(ctx)
p=P()
cu=r("nvrtcCreateProgram",P,S,S,I,P,P)
cu(ref(p),pathlib.Path(__file__).with_name("retro.cu").read_bytes(),b"retro.cu",0,None,None)
opts=[b"--gpu-architecture=sm_120",f"-DEDGE={n}".encode()]
try: r("nvrtcCompileProgram",P,I,P)(p,len(opts),(S*len(opts))(*opts))
except RuntimeError:
 sz=Z();r("nvrtcGetProgramLogSize",P,P)(p,ref(sz));buf=C.create_string_buffer(sz.value)
 r("nvrtcGetProgramLog",P,P)(p,buf);print(buf.value.decode(),flush=True);raise
sz=Z();r("nvrtcGetCUBINSize",P,P)(p,ref(sz));buf=C.create_string_buffer(sz.value)
r("nvrtcGetCUBIN",P,P)(p,buf)
mod=P();c("cuModuleLoadData",P,P)(ref(mod),buf)
fns={}
for name in ("seed","wb","bw","record","census"):
 fn=P(); c("cuModuleGetFunction",P,P,S)(ref(fn),mod,name.encode());fns[name]=fn
alloc=c("cuMemAlloc_v2",P,Z)
h2d=c("cuMemcpyHtoD_v2",L,P,Z)
d2h=c("cuMemcpyDtoH_v2",P,L,Z)
memset=c("cuMemsetD8_v2",L,I,Z)
sync=c("cuCtxSynchronize")
launch=c("cuLaunchKernel",P,U,U,U,U,U,U,U,P,P,P)
def new(size):
 p=L();alloc(ref(p),size);return p
def upload(t,vals):
 a=(t*len(vals))(*vals); p=new(C.sizeof(a));h2d(p,a,C.sizeof(a));return p
def kernel(name,blocks,*args):
 pars=(P*len(args))(*(C.cast(ref(a),P) for a in args))
 launch(fns[name],blocks,1,1,256,1,1,0,None,pars,None)
s=n*n
def transform(i,g):
 x,y=i%n,i//n
 if g&1: x=n-1-x
 if g&2: y=n-1-y
 if g&4: x,y=y,x
 return y*n+x
xf=[[transform(i,g) for i in range(s)] for g in range(8)]
inv=[next(h for h in range(8) if all(xf[h][xf[g][i]]==i for i in range(s))) for g in range(8)]
can=[min((xf[g][b],g) for g in range(8)) for b in range(s)]
bs=sorted(set(b for b,_ in can)); bi={b:i for i,b in enumerate(bs)}
incoming=[[] for _ in bs]
for a,b in enumerate(bs):
 for dy in (-1,0,1):
  for dx in (-1,0,1):
   x,y=b%n+dx,b//n+dy
   if (dx or dy) and 0<=x<n and 0<=y<n:
    bcan,g=can[y*n+x]
    incoming[bi[bcan]].extend((a,inv[g]))
beg=[0];src=[]
for vals in incoming:src.extend(vals);beg.append(len(src)//2)
cnt=len(bs)*s*s
bit_bytes=(cnt+31)//32*4
count_bytes=(cnt+7)//8*4
allocated=count_bytes+3*bit_bytes
free=Z();total=Z();c("cuMemGetInfo_v2",P,P)(ref(free),ref(total))
if len(sys.argv)>3 and sys.argv[3]=="--check-only":
 print(f"planned_bytes={allocated} gpu_free_bytes={free.value}");sys.exit(0)
print(f"n={n} positions_per_side={cnt} alloc_table_bytes={allocated} gpu_free_bytes={free.value} cpu_setup_seconds={time.perf_counter()-tb:.3f}",flush=True)
if allocated+512*2**20>free.value:raise RuntimeError("insufficient dedicated memory headroom")
w,wf,bf,b=new(bit_bytes),new(bit_bytes),new(bit_bytes),new(count_bytes)
d_bs=upload(I,bs); d_beg=upload(I,beg); d_src=upload(I,src);d_xf=upload(I,sum(xf,[]))
dh=new(4);th=time.perf_counter()
for v in (w,wf,bf): memset(v,0,bit_bytes)
def step(name,*args,d=None):
 for j,start in enumerate(range(0,cnt,chunk)):
  end=min(start+chunk,cnt)
  last=(L(start),L(end)) if d is None else (L(start),L(end),U(d))
  kernel(name,min(8192,(end-start+255)//256),*args,*last)
  if j%12==11:sync()
 sync()
step("seed",b,bf,d_bs);seed=time.perf_counter()-th
print(f"seed_seconds={seed:.3f}",flush=True)
hist=[]
def phase(name,d,*args):
 memset(dh,0,4); ts=time.perf_counter()
 step(name,*args,dh)
 h=U();d2h(ref(h),dh,4)
 return h.value,time.perf_counter()-ts
def ix(k,q,b):
 bc,g=can[b];return (bi[bc]*s+xf[g][k])*s+xf[g][q]
t=(n+1)//2; z=t*n+t; k=n+1
coords=((1,1),(0,1),(-1,1),(-1,0),(-1,-1),(1,-1))
ids=[ix(0,1,z),ix(k,1,z)]+[ix(k,1,z+x+n*y) for x,y in coords]
# Probe additional deterministic independently chosen placements for C++ comparison.
import random
rng=random.Random(63819)
samples=[tuple(rng.randrange(s) for _ in range(3)) for _ in range(32768 if n>13 else 8192)]
if os.getenv("KQK_EXHAUSTIVE_CONTROL") == "1":
 if n>9: raise ValueError("exhaustive exported probes only allowed through n=9")
 from itertools import product
 samples=list(product(range(s),repeat=3))
ids.extend(ix(*p) for p in samples)
dids=upload(L,ids);out=new(len(ids)*8)
memset(out,255,len(ids)*8)
def record(front,side,d):
 kernel("record",(len(ids)+255)//256,front,dids,out,I(len(ids)),I(side),I(d))
def probeval(i):
 return i if i>=0 else 255
for d in range(1,125):
 record(bf,1,d-1)
 cb,tb1=phase("wb",d,w,wf,bf,d_bs)
 record(wf,0,d)
 memset(bf,0,bit_bytes)
 cw,tw=phase("bw",d,wf,b,bf,d_beg,d_src,d_xf)
 memset(wf,0,bit_bytes)
 hist.append((d,cb,cw,round(tb1,3),round(tw,3)))
 if n<=13 or d%5==0 or not cw:print(f"layer={d} black_prev={cb} white={cw} wb_s={tb1:.3f} bw_s={tw:.3f} elapsed={time.perf_counter()-th:.3f}",flush=True)
 if not cw:break
else: raise RuntimeError("distance-byte guard reached")
host=(I*(2*len(ids)))();d2h(host,out,C.sizeof(host));host=list(map(probeval,host))
elapsed=time.perf_counter()-th
mx=max(d for d,_,cw,*_ in hist if cw)
replies=[host[2*i] for i in range(2,8)]
print(f"summary n={n} exact={host[0]} kb2={1+host[3]} budget={3*t-4} maxTable={mx} replies={replies} elapsed_seconds={elapsed:.3f} gpu_table_GiB={allocated/2**30:.3f}",flush=True)
ct0=time.perf_counter()
counts=Counter(b for b,_ in can)
orbit=upload(I,[counts[b] for b in bs]); dc=new(16); memset(dc,0,16)
step("census",w,b,orbit,dc)
totals=(L*2)();d2h(totals,dc,16)
census=dict(zip(("white_wins","black_losses"),map(int,totals)))
print(f"census={census} census_seconds={time.perf_counter()-ct0:.3f} wall_seconds={time.perf_counter()-tb:.3f}",flush=True)
base=pathlib.Path(__file__).resolve().parent
(base/f"gpu-n{n}-probes.txt").write_text("".join(f"{k} {q} {b} {host[2*i]} {host[2*i+1]}\n" for i,(k,q,b) in enumerate(samples,8)),encoding="ascii")
(base/f"gpu-n{n}.json").write_text(json.dumps({"n":n,"gpu_allocated_table_bytes":allocated,"device_free_bytes_before":free.value,"seed_seconds":seed,"elapsed_seconds":elapsed,"white_exact":host[0],"post_black_moves":host[3],"replies":replies,"max_moves":mx,"phases":hist,"census":census,"census_seconds":time.perf_counter()-ct0,"wall_seconds":time.perf_counter()-tb},indent=2),encoding="ascii")
