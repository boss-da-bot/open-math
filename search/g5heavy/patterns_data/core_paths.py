"""Which long induced paths does an UNSAT certificate really need? Rebuild the checker CNF, put a selector on every
path clause, extract (and shrink) an unsatisfiable core with CaDiCaL, and classify the core paths:
  R   = induced (LH)-path starting at h (the rooted bound L(h) <= k),
  Gh  = induced (LP)-path through h (two arms out of h),
  G   = induced (LP)-path avoiding h.
Also reports arm lengths of Gh paths, how deep into slot trees the core reaches, and which labelled vertices occur.
usage: python3 core_paths.py spec.py blk checker.py"""
import sys, os, collections, re
from pysat.solvers import Cadical153
ARGV = list(sys.argv); specf, blkf, checker = sys.argv[1:4]
sp = {}; exec(open(specf).read(), sp)
os.environ['NOSOLVE'] = '1'
ns = {'__name__': 'chk'}; sys.argv = [checker, specf, blkf, '/tmp/core.cnf', '/tmp/core.x']
try: exec(compile(open(checker).read(), checker, 'exec'), ns)
except SystemExit: pass
F, pool = ns['F'], ns['pool']
paths = []
for line in open(blkf):
    w = line.split()
    if w and w[0] == 'P': paths.append(w[1:])
e = lambda a, b: pool.id(('E',) + tuple(sorted((a, b))))
key = {}
for i, P in enumerate(paths): key[tuple(sorted(-e(P[j], P[j + 1]) for j in range(len(P) - 1)))] = i
top = pool.top
S = Cadical153()
sel = {}
for c in F:
    neg = tuple(sorted(l for l in c if l < 0))
    i = key.get(neg) if len(neg) >= 7 else None
    if i is not None and i not in sel:
        top += 1; sel[i] = top; S.add_clause(c + [-top])
    else:
        S.add_clause(c)
assum = list(sel.values())
assert not S.solve(assumptions=assum), 'not UNSAT?'
core = set(S.get_core())
for _ in range(3):
    S.solve(assumptions=sorted(core)); c2 = set(S.get_core())
    if len(c2) >= len(core): break
    core = c2
inv = {v: i for i, v in sel.items()}
CP = [paths[inv[x]] for x in core]
if len(ARGV) > 4: open(ARGV[4], 'w').write('\n'.join(' '.join(P) for P in CP) + '\n')
LH = sp['LH']
kind = collections.Counter(); arms = collections.Counter(); depth = collections.Counter(); lab = collections.Counter()
for P in CP:
    if len(P) == LH and P[0] == 'h': kind['R'] += 1
    elif 'h' in P:
        kind['Gh'] += 1; i = P.index('h'); arms[tuple(sorted((i, len(P) - 1 - i)))] += 1
    else: kind['G'] += 1
    depth[max(v.count('.') + v.count('^') for v in P)] += 1
    for v in P:
        if '.' not in v and '^' not in v: lab[re.sub(r'\d+$', '', v)] += 1
print(os.path.basename(specf), 'paths', len(paths), 'core', len(CP), dict(kind), 'Gh arms', dict(arms.most_common(6)),
      'max slot depth in path', dict(sorted(depth.items())), 'labelled kinds', dict(lab.most_common(12)))
