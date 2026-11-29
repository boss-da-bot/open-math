"""Independent re-check of the n3sat2.py UNSAT verdict.
Rebuilds the CNF from the written model description (README.md) with its own variable numbering and a different
cardinality encoding (totalizer), validates every blocking clause as 'this exact induced 8-path from h or induced
9-path is not present', solves with Glucose4 and writes a DRUP proof for drat-trim.
usage: python3 check_n3.py cert.json out.cnf out.drup"""
import sys, json, itertools
from pysat.solvers import Glucose4
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

cert = json.load(open(sys.argv[1]))
SX, SS, SF, NSIB = map(int, cert['args'][:4])
NEXTRA = int(cert['args'][5]) if len(cert['args']) > 5 else 0
SQ = int(cert['args'][6]) if len(cert['args']) > 6 else 3
V = ['h', 't', 'f'] + [f'{c}{i}' for c in 'px' for i in (1, 2, 3)]
V += [f's{i}{j}' for i in (1, 2, 3) for j in range(1, NSIB + 1)] + [f'q{j}' for j in range(1, NEXTRA + 1)]
need = {f'x{i}': SX for i in (1, 2, 3)}
need.update({f's{i}{j}': SS for i in (1, 2, 3) for j in range(1, NSIB + 1)})
need['f'] = SF
need.update({f'q{j}': SQ for j in range(1, NEXTRA + 1)})
slots = {}
for v, k in need.items():
    for a in range(k):
        slots[f'a_{v}_{a}'] = (v, a)
labelled = list(V)
V = V + list(slots)
assert set(V) == set(cert['names']), 'vertex sets differ'
pool = IDPool(start_from=1)
def e(u, v):
    return pool.id(tuple(sorted((u, v))))
def act(s):
    return pool.id(('act', s))
F = []
fixed = [('t', f'x{i}') for i in (1, 2, 3)] + [('t', 'f')] + [('h', f'p{i}') for i in (1, 2, 3)]
fixed += [(f'p{i}', f'x{i}') for i in (1, 2, 3)] + [(f'p{i}', f's{i}{j}') for i in (1, 2, 3) for j in range(1, NSIB + 1)]
fixed += [('h', f'q{j}') for j in range(1, NEXTRA + 1)]
for u, v in fixed:
    F.append([e(u, v)])
tn = {'x1', 'x2', 'x3', 'f'}
for v in V:
    if v != 't' and v not in tn:
        F.append([-e('t', v)])          # deg(t) = 4 exactly
for v in ('x1', 'x2', 'x3', 'f', 't'):
    F.append([-e('h', v)])              # these are not in N1
for s, (own, a) in slots.items():
    F.append([-act(s), e(s, own)])
    for w in V:
        if w != s:
            F.append([act(s), -e(s, w)])
    if a > 0:
        F.append([-act(s), act(f'a_{own}_{a-1}')])
for a, b, c in itertools.combinations(V, 3):
    F.append([-e(a, b), -e(b, c), -e(a, c)])
for a, b, c, d in itertools.combinations(V, 4):
    for w, x, y, z in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
        F.append([-e(w, x), -e(x, y), -e(y, z), -e(z, w)])
for v in list(need) + ['t']:
    lits = [e(v, w) for w in V if w != v]
    F.extend(CardEnc.atleast(lits=lits, bound=4, vpool=pool, encoding=EncType.totalizer).clauses)
nb = 0
for P in cert['paths']:
    assert len(set(P)) == len(P) and all(v in V for v in P)
    assert (len(P) == 8 and P[0] == 'h') or len(P) == 9, P
    c = [-e(P[i], P[i + 1]) for i in range(len(P) - 1)]
    c += [e(P[i], P[j]) for i in range(len(P)) for j in range(i + 2, len(P))]
    F.append(c); nb += 1
nv = pool.top
with open(sys.argv[2], 'w') as fh:
    fh.write(f'p cnf {nv} {len(F)}\n')
    for c in F:
        fh.write(' '.join(map(str, c)) + ' 0\n')
S = Glucose4(bootstrap_with=F, with_proof=True)
r = S.solve()
print('clauses', len(F), 'blocking', nb, 'vars', nv, 'result', 'SAT' if r else 'UNSAT')
if not r:
    with open(sys.argv[3], 'w') as fh:
        for line in S.get_proof():
            fh.write(line + '\n')
    print('proof written')
