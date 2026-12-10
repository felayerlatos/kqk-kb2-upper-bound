
"""Build the published dependency closure using pinned Lean and Mathlib."""
import argparse, concurrent.futures as cf, heapq, json, os, subprocess, sys
from pathlib import Path
parser=argparse.ArgumentParser()
parser.add_argument('--jobs',type=int,default=4)
parser.add_argument('--lean',default='lean')
parser.add_argument('--output',default='.proof-build')
parser.add_argument('--check-plan',action='store_true')
args=parser.parse_args()
root=Path(__file__).resolve().parent
src=root/'Proof'
build=(root/args.output).resolve()
graph=json.loads((root/'module-deps.json').read_text())
def modpath(module,ext):
    return Path(*module.split('.')).with_suffix(ext)
# These modules read archive metadata and replay the selected declarations.
# They must be built first, but cannot be normal imports (overlapping chess declarations).
archives=json.loads((root/'archive-deps.json').read_text())
for m,ds in archives.items():
    if m not in graph or set(ds)-graph.keys():
        raise SystemExit(f'invalid archive dependency entry: {m} -> {ds}')
edges={m:(set(ds)&graph.keys())|set(archives.get(m,[])) for m,ds in graph.items()}
followers={m:[] for m in edges}
for m,ds in edges.items():
    if not (src/modpath(m,'.lean')).is_file(): raise SystemExit(f'missing source: {m}')
    for dep in ds: followers[dep].append(m)
ready=[m for m,ds in edges.items() if not ds]
heapq.heapify(ready)
if args.check_plan:
    seen=0
    while ready:
        m=heapq.heappop(ready);seen+=1
        for dep in followers[m]:
            edges[dep].remove(m)
            if not edges[dep]:heapq.heappush(ready,dep)
    if seen!=len(graph):raise SystemExit('dependency cycle')
    print(f'acyclic dependency plan: {seen} modules');sys.exit()
env=os.environ.copy()
env['LEAN_PATH']=os.pathsep.join(filter(None,[str(build),env.get('LEAN_PATH')]))
version=subprocess.check_output([args.lean,'--version'],text=True,cwd=root)
if 'version 4.33.1,' not in version:raise SystemExit(version)
logs=build/'logs';logs.mkdir(parents=True,exist_ok=True)
def compile(m):
    dest=build/modpath(m,'.olean');dest.parent.mkdir(parents=True,exist_ok=True)
    log=logs/modpath(m,'.log');log.parent.mkdir(parents=True,exist_ok=True)
    with log.open('wb') as f:
        # Keep a directory in the input path for Lean's include_str/include_bin.
        # --root preserves module names independently of the checkout location.
        source=src/modpath(m,'.lean')
        r=subprocess.run([args.lean,'-j','1',f'--root={src}','-o',str(dest),str(source.relative_to(root))],
                         cwd=root,env=env,stdout=f,stderr=subprocess.STDOUT)
    if r.returncode:raise RuntimeError(f'{m}: see {log}')
    return m
if args.jobs<1:raise SystemExit('--jobs must be positive')
done=0
with cf.ThreadPoolExecutor(max_workers=args.jobs) as pool:
    running=set()
    while ready or running:
        while ready and len(running)<args.jobs:
            running.add(pool.submit(compile,heapq.heappop(ready)))
        complete,running=cf.wait(running,return_when=cf.FIRST_COMPLETED)
        for f in complete:
            m=f.result();done+=1
            if done%25==0 or m=='Round11FullOrigClock':print(f'{done}/{len(graph)} {m}',flush=True)
            for dep in followers[m]:
                edges[dep].remove(m)
                if not edges[dep]:heapq.heappush(ready,dep)
if done!=len(graph):raise SystemExit('dependency graph incomplete')
print(logs/'Round11FullOrigClock.log')
