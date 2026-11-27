# Usage (from fc/): python3 buildchunks.py BUDGET  (memory weight budget, weight = max(1, lines/5000))
# Compiles OpenMath/P7TC_*.lean then P7TCore.lean in dependency order with at most NJOBS lean processes
# (lake build ran 8 at once and hit the OOM killer). Writes .olean into .lake/build/lib/lean/OpenMath.
import os, re, subprocess, time, glob, sys
B=float(sys.argv[1]); out='.lake/build/lib/lean/OpenMath'; logd='/tmp/p7tc_logs'; os.makedirs(logd,exist_ok=True)
mods={}; W={}
for f in glob.glob('OpenMath/P7TC_*.lean')+['OpenMath/P7TCore.lean']:
    m=os.path.basename(f)[:-5]
    deps=re.findall(r'^import OpenMath\.(P7TC_\d+)$',open(f).read(),re.M)
    mods[m]=set(deps)
    W[m]=max(1.0,sum(1 for _ in open(f))/5000)
done=set(m for m in mods if os.path.exists(f'{out}/{m}.olean') and os.path.exists(f'{logd}/{m}.ok'))
running={}; failed=set()
def start(m):
    cmd=['lake','env','lean','-o',f'{out}/{m}.olean','-i',f'{out}/{m}.ilean',f'OpenMath/{m}.lean']
    running[m]=(subprocess.Popen(cmd,stdout=open(f'{logd}/{m}.log','w'),stderr=subprocess.STDOUT),time.time())
# biggest fan-out first: modules needed by many others
need={m:0 for m in mods}
for m,d in mods.items():
    for x in d: need[x]+=1
while True:
    for m,(p,t0) in list(running.items()):
        r=p.poll()
        if r is not None:
            del running[m]
            txt=open(f'{logd}/{m}.log').read()
            ok = r==0 and 'error' not in txt and 'sorry' not in txt
            print(time.strftime('%H:%M:%S'),m,'OK' if ok else 'FAIL',int(time.time()-t0),'s',flush=True)
            if ok: done.add(m); open(f'{logd}/{m}.ok','w').close()
            else: failed.add(m)
    ready=[m for m in mods if m not in done and m not in running and m not in failed and mods[m]<=done]
    ready.sort(key=lambda m:(m=='P7TCore',-need[m]))
    while ready and (not running or sum(W[m] for m in running)+W[ready[0]]<=B): start(ready.pop(0))
    if not running and not ready: break
    time.sleep(5)
print('done',len(done),'of',len(mods),'failed',sorted(failed),flush=True)
