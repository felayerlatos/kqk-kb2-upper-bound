
using U=unsigned;
using L=unsigned long long;
constexpr int N=EDGE,S=N*N;
__device__ __forceinline__ int ax(int x){return x<0?-x:x;}
__device__ __forceinline__ int sg(int x){return (x>0)-(x<0);}
__device__ __forceinline__ bool near(int a,int b){return ax(a%N-b%N)<=1&&ax(a/N-b/N)<=1;}
__device__ __forceinline__ bool check(int q,int b,int k){
 int x=q%N,y=q/N, dx=b%N-x,dy=b/N-y;
 if(dx&&dy&&ax(dx)!=ax(dy))return false;
 int kx=k%N-x,ky=k/N-y;
 if(!dx) return !(kx==0&&ky*dy>0&&ax(ky)<ax(dy));
 if(!dy) return !(ky==0&&kx*dx>0&&ax(kx)<ax(dx));
 return !(ax(kx)==ax(ky)&&kx*dx>0&&ky*dy>0&&ax(kx)<ax(dx));
}
__device__ __forceinline__ L id(int a,int k,int q){return (L(a)*S+k)*S+q;}
__device__ __forceinline__ void split(L i,int &a,int &k,int &q){
 q=i%S; L j=i/S; k=j%S; a=j/S;
}
// W: one visited bit plus its current frontier. B: 4-bit counter (0 solved,
 // 1..8 open edges, 15 never winning) plus its current frontier.
__device__ __forceinline__ U bit(L i){return 1u<<(i&31);}
__device__ __forceinline__ bool has(const U *v,L i){return v[i>>5]&bit(i);}
__device__ __forceinline__ void set(U*v,L i){atomicOr(v+(i>>5),bit(i));}
__device__ __forceinline__ void white(U *seen,U *front,L i){
 U *p=seen+(i>>5), m=bit(i);
 if(!(*reinterpret_cast<volatile U*>(p)&m) && !(atomicOr(p,m)&m))set(front,i);
}
__device__ __forceinline__ void black(U *b,U *front,L i){
 U *p=b+(i>>3), off=(i&7)*4, mask=15u<<off;
 // CAS is the linearisation point for each edge. Other nibbles share the word.
 U v=*reinterpret_cast<volatile U*>(p);
 for(;;) {
  U c=(v>>off)&15;
  if(!c||c>8)return;
  U old=atomicCAS(p,v,(v&~mask)|((c-1)<<off));
  if(old==v){if(c==1)set(front,i);return;}
  v=old;
 }
}
extern "C" __global__ void seed(U *b,U *bf,const int *bs,L start,L end){
 // Rounding to whole warps leaves each shuffle's 8 participating lanes live.
 for(L i=start+L(blockIdx.x)*blockDim.x+threadIdx.x;i<((end+31)&~31ull);i+=L(gridDim.x)*blockDim.x){
  U c=15;
  if(i<end) {
   int a,k,q;split(i,a,k,q); int z=bs[a];
   if(!(near(k,z)||q==k||q==z)){
    int count=0; bool capture=false;
    for(int dy=-1;dy<=1;++dy)for(int dx=-1;dx<=1;++dx){
     if(!dx&&!dy)continue;int x=z%N+dx,y=z/N+dy;
     if((U)x>=N||(U)y>=N)continue; int j=x+N*y;
     if(near(j,k))continue;
     if(j==q){capture=true;continue;}
     if(!check(q,j,k))++count;
    }
    c=capture?15:count?count:check(q,z,k)?0:15;
    if(!c)set(bf,i);
   }
  }
  U v=c<<((i&7)*4);
  for(int k=1;k<8;k*=2)v|=__shfl_xor_sync(0xffffffff,v,k,8);
  if(!(i&7)&&i<end)b[i>>3]=v;
 }
}
__device__ __forceinline__ void addcount(U*m,U v){
 for(int s=16;s;s>>=1)v+=__shfl_down_sync(0xffffffff,v,s);
 __shared__ U sums[8];int w=threadIdx.x/32,l=threadIdx.x%32;
 if(!l)sums[w]=v;__syncthreads();
 if(!threadIdx.x){U c=0;for(int i=0;i<8;i++)c+=sums[i];if(c)atomicAdd(m,c);}
}
extern "C" __global__ void wb(U *w,U *wf,const U *bf,const int *bs,U *hist,L start,L end){
 U seen=0;
 for(L i=start+L(blockIdx.x)*blockDim.x+threadIdx.x;i<end;i+=L(gridDim.x)*blockDim.x){
  if(!has(bf,i))continue;
  ++seen;int a,k,q;split(i,a,k,q);int z=bs[a];
  {
   for(int dy=-1;dy<=1;++dy)for(int dx=-1;dx<=1;++dx){
    if(!dx&&!dy)continue;int x=k%N+dx,y=k/N+dy;
    if((U)x>=N||(U)y>=N)continue;int j=x+N*y;
    if(j!=q&&!near(j,z)&&!check(q,z,j))white(w,wf,id(a,j,q));
   }
  }
  for(int dy=-1;dy<=1;++dy)for(int dx=-1;dx<=1;++dx){
   if(!dx&&!dy)continue;
   for(int x=q%N+dx,y=q/N+dy;(U)x<N&&(U)y<N;x+=dx,y+=dy){
    int j=x+N*y;if(j==k||j==z)break;
    if(!check(j,z,k))white(w,wf,id(a,k,j));
   }
  }
 }
 addcount(hist,seen);
}
extern "C" __global__ void bw(const U *wf,U *b,U *bf,const int *beg,const int *src,const int *xf,U *hist,L start,L end){
 U seen=0;
 for(L i=start+L(blockIdx.x)*blockDim.x+threadIdx.x;i<end;i+=L(gridDim.x)*blockDim.x){
  if(!has(wf,i))continue;
  ++seen;int a,k,q;split(i,a,k,q);
  for(int j=beg[a];j<beg[a+1];++j){
   const int *p=xf+src[2*j+1]*S;
   black(b,bf,id(src[2*j],p[k],p[q]));
  }
 }
 addcount(hist,seen);
}
extern "C" __global__ void record(const U *front,const L *ids,int *out,int count,int side,int depth){
 int k=blockIdx.x*blockDim.x+threadIdx.x;
 if(k<count&&has(front,ids[k]))out[2*k+side]=depth;
}
extern "C" __global__ void census(const U *w,const U *b,const int *orbit,L *out,L start,L end){
 L cw=0,cb=0;
 for(L i=start+L(blockIdx.x)*blockDim.x+threadIdx.x;i<end;i+=L(gridDim.x)*blockDim.x){
  int wt=orbit[i/(L(S)*S)];
  if(has(w,i))cw+=wt;
  if(!((b[i>>3]>>((i&7)*4))&15))cb+=wt;
 }
 for(int s=16;s;s>>=1){cw+=__shfl_down_sync(0xffffffff,cw,s);cb+=__shfl_down_sync(0xffffffff,cb,s);}
 __shared__ L a[8],e[8];int j=threadIdx.x/32;
 if(!(threadIdx.x%32)){a[j]=cw;e[j]=cb;}__syncthreads();
 if(!threadIdx.x){cw=0;cb=0;for(int k=0;k<8;k++){cw+=a[k];cb+=e[k];}
  if(cw)atomicAdd(out,cw);if(cb)atomicAdd(out+1,cb);
 }
}
