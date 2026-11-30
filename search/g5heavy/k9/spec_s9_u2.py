# EVIDENCE / S9 local lemma L3_9 (E2-RG+(9) is open). S9 MC, N4(h) empty: N3 vertex t with exactly 2 up-neighbours
# x1, x2 (parents p1, p2) and >= 5 N3 neighbours f1..f5, each with an up-neighbour y_j in N2.
# UNSAT => no N3 vertex with u = 2 and degree >= 7 (deg + u >= 9). Same shape as spec_s8_u2y.py.
LP, LH = 11, 10
SLOTMIN = 5
NQ = 7
F = 5
LABELLED = ['h', 't', 'p1', 'p2', 'x1', 'x2'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', 'p1'), ('h', 'p2'), ('p1', 'x1'), ('p2', 'x2'), ('t', 'x1'), ('t', 'x2')]
EDGES += [('t', f'f{j}') for j in range(1, F + 1)] + [(f'f{j}', f'y{j}') for j in range(1, F + 1)]
EDGES += [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 5 for v in ['x1', 'x2'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)] + [f'q{j}' for j in range(1, NQ + 1)]}
LAYERS = {'h': 0, 'p1': 1, 'p2': 1, 'x1': 2, 'x2': 2, 't': 3}
for j in range(1, F + 1): LAYERS[f'f{j}'] = 3; LAYERS[f'y{j}'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
UB = {}
SYMGEN = []
for v in [w for w in LABELLED if w.startswith('p')]: MINDEG[v] = 5
SLOTDEPTH = {v: 1 for v in LABELLED if v.startswith('p')}
for j in range(1, F + 1): SLOTDEPTH[f'y{j}'] = 1
