import sys, math, subprocess
from check import parse_g6, analyze
for n in range(2,int(sys.argv[1])+1):
    p=subprocess.Popen(['nauty-geng','-cq',str(n)],stdout=subprocess.PIPE,text=True)
    bad=0; tight=0; tot=0; badres=0
    for line in p.stdout:
        tot+=1; nn,adj=parse_g6(line); R=analyze(nn,adj)
        lhs=R['alpha']+math.ceil(R['diam']/3)
        if lhs>R['forest']:
            bad+=1
            if bad<=3: print('alpha-version fails',line.strip(),R['alpha'],R['diam'],R['forest'],R['res'])
        if R['res']+math.ceil(R['diam']/3)==R['forest']: tight+=1
    print(n,tot,'alpha-version fails',bad,'61 tight',tight,flush=True)
