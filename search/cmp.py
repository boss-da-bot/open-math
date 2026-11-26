import sys; sys.path.insert(0,'.')
from check import *
c=open('c.out').read().split('\n')
for i,line in enumerate(open('g6.txt')):
    n,adj=parse_g6(line); R=analyze(n,adj)
    py=[R['forest'],R['b'],R['tree'],R['pcn'],kappa(n,adj),R['res'],1 if R['pcn']==1 else 0]
    cc=list(map(int,c[i].split()))
    if py!=cc: print("MISMATCH",line.strip(),py,cc)
print("done")
