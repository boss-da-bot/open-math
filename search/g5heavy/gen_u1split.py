"""L4 case split on the parents of y_1..y_6 (the up-neighbours of t's N3 neighbours f_j).
Each y_j is in N2, so it has a neighbour in N1 (a neighbour of h). Pick one such parent r(y_j) for each j.
Case = partition of {y_1..y_6} by equal parent, plus which block (if any) has parent p1.
Up to the symmetry permuting (f_j, y_j) simultaneously, a case is an integer partition of 6 and a choice of
at most one part size for p1. Blocks with parents other than p1 get distinct new labelled N1 vertices r_k.
h keeps degree >= 8: q's fill the rest (NQ = 7 - number of new r's, at least 0).
All cases UNSAT => L4 (no N3 vertex with u = 1 and degree >= 7)."""
import itertools, os
base = open('spec_s8_u1y.py').read()
def parts(n, m=None):
    m = m or n
    if n == 0: yield []; return
    for k in range(min(n, m), 0, -1):
        for p in parts(n - k, k): yield [k] + p
cases = []
for P in parts(6):
    for pb in [None] + sorted(set(P), reverse=True):
        cases.append((P, pb))
for P, pb in cases:
    name = 'u1s_' + ''.join(map(str, P)) + ('_p' + str(pb) if pb else '_n')
    blocks, j = [], 1
    for k in P: blocks.append(list(range(j, j + k))); j += k
    used_p = False; extra = []; nr = 0
    for b in blocks:
        if pb is not None and len(b) == pb and not used_p:
            used_p = True
            extra += [f"EDGES += [('p1', 'y{j}')]" for j in b]
        else:
            nr += 1
            extra += [f"LABELLED += ['r{nr}']", f"EDGES += [('h', 'r{nr}')]", f"LAYERS['r{nr}'] = 1", f"MINDEG['r{nr}'] = 4"]
            extra += [f"EDGES += [('r{nr}', 'y{j}')]" for j in b]
    nq = max(0, 7 - nr)
    s = base.replace('NQ = 7', f'NQ = {nq}')
    # the f/y symmetry generators are no longer valid once blocks differ: drop SYMGEN for f/y
    s += '\n# ---- case ' + name + '\n' + '\n'.join(extra) + '\n'
    s += "SYMGEN = [g for g in SYMGEN if not any(k.startswith(('f', 'y')) for k in g)]\n"
    open(f'split/spec_{name}.py', 'w').write(s)
print(len(cases), 'cases')
