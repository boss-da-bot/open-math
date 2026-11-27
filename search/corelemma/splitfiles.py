# Usage: splitfiles.py body.lean outdir maxlines
# Splits generator output (sub-lemmas, then core7t_A4) into chained Lean modules OpenMath/P7TCoreK.lean,
# with OpenMath/P7TCore.lean (imports the last chunk) holding core7t_A4.
import sys, os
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
chunks=[]; c=[]; n=0
for b in subs:
    if n+len(b)>maxl and c: chunks.append(c); c=[]; n=0
    c.append(b); n+=len(b)
if c: chunks.append(c)
prev='OpenMath.P7TCount'
def write(name, imp, blocks, extra=''):
    h=head.replace('import OpenMath.P7TCount','import '+imp)
    with open(os.path.join(outdir,name+'.lean'),'w') as f:
        f.write(h)
        for b in blocks: f.write('\n'.join(b)+'\n')
        f.write('\nend OpenMath.P7TCore\n'+extra)
for i,ch in enumerate(chunks):
    nm='P7TCore%d'%i; write(nm,prev,ch); prev='OpenMath.'+nm
write('P7TCore',prev,[main],'\n#print axioms OpenMath.P7TCore.core7t_A4\n')
print(len(subs),'lemmas',len(chunks),'chunks')
