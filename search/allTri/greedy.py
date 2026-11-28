import os, sys
os.environ.setdefault('NO_H3','1'); os.environ.setdefault('NO_H4','1')
import gameK as g
from minstrat import kids
cnt={'reveal':0,'leaf':0}
choice={}
def pick(s,d):
    best=None
    for mv in set(g.moves(s)):
        ch=kids(s,mv)
        if ch is None: continue
        if not all(g.win(c,d-1) for c in ch): continue
        sc=sum(0 if g.has_ip(c.adj) else 1 for c in ch)
        sc2=len(ch)
        if best is None or (sc,sc2)<best[0]: best=((sc,sc2),mv,ch)
    return best
def walk(s,d):
    if g.has_ip(s.adj): cnt['leaf']+=1; return
    b=pick(s,d); assert b
    cnt['reveal']+=1
    choice[(g.key(s),d)]=b[1]
    for c in b[2]: walk(c,d-1)
if __name__=="__main__":
    for s in g.initial_states(): walk(s,4)
    print(cnt)
