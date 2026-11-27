# Usage: splitdag.py body.lean outdir maxlines
# Split generator output into modules OpenMath/P7TC_K.lean; each imports exactly the chunks whose lemmas
# it references, so lake can build them in parallel. OpenMath/P7TCore.lean holds core7t_A4.
import sys, os, re
body=open(sys.argv[1]).read().split('\n'); outdir=sys.argv[2]; maxl=int(sys.argv[3])
head=open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'head7t.lean')).read()
blocks=[]; cur=[]
for ln in body:
    if ln.startswith('theorem ') and cur: blocks.append(cur); cur=[]
    if ln.startswith('nodes '): continue
    cur.append(ln)
if cur: blocks.append(cur)
main=blocks[-1]; subs=blocks[:-1]
assert main[0].startswith('theorem core7t_A4')
pat=re.compile(r'\bsub\d+\b')
chunks=[]; c=[]; n=0
for b in subs:
    if n+len(b)>maxl and c: chunks.append(c); c=[]; n=0
    c.append(b); n+=len(b)
if c: chunks.append(c)
where={}
for i,ch in enumerate(chunks):
    for b in ch: where[b[0].split()[1]]=i
def deps(blocks,self_i):
    s=set()
    for b in blocks:
        for m in pat.findall('\n'.join(b[1:])):
            j=where[m]
            if j!=self_i: assert j<self_i if self_i is not None else True; s.add(j)
    return sorted(s)
def write(name, imps, blocks, extra=''):
    h=head.replace('import OpenMath.P7TCount\n',''.join('import %s\n'%m for m in imps))
    with open(os.path.join(outdir,name+'.lean'),'w') as f:
        f.write(h)
        for b in blocks: f.write('\n'.join(b)+'\n')
        f.write('\nend OpenMath.P7TCore\n'+extra)
for i,ch in enumerate(chunks):
    d=deps(ch,i); write('P7TC_%d'%i,['OpenMath.P7TCount']+['OpenMath.P7TC_%d'%j for j in d],ch)
d=deps([main],None)
write('P7TCore',['OpenMath.P7TCount']+['OpenMath.P7TC_%d'%j for j in d],[main],'\n#print axioms OpenMath.P7TCore.core7t_A4\n')
print(len(subs),'lemmas',len(chunks),'chunks; main deps',len(d))
