# S8 MC, N4(h) empty: an N3 vertex t with exactly 1 up-neighbour x1 (parent p1) and >= 6 N3 neighbours
# f1..f4, each with an up-neighbour y_j in N2. UNSAT => no N3 vertex with u = 1 and degree >= 7.
LP, LH = 10, 9
NQ = 1
F = 6
LABELLED = ['h', 't', 'p1', 'x1'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', 'p1'), ('p1', 'x1'), ('t', 'x1')]
EDGES += [('t', f'f{j}') for j in range(1, F + 1)] + [(f'f{j}', f'y{j}') for j in range(1, F + 1)]
EDGES += [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 4 for v in ['x1'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)] + [f'q{j}' for j in range(1, NQ + 1)]}
LAYERS = {'h': 0, 'p1': 1, 'x1': 2, 't': 3}
for j in range(1, F + 1): LAYERS[f'f{j}'] = 3; LAYERS[f'y{j}'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
UB = {}
SYMGEN = [{f'f{j}': f'f{j+1}', f'f{j+1}': f'f{j}', f'y{j}': f'y{j+1}', f'y{j+1}': f'y{j}'} for j in range(1, F)]
SYMGEN += [{f'q{j}': f'q{j+1}', f'q{j+1}': f'q{j}'} for j in range(1, NQ)]
if 'x2' in LABELLED:
    SYMGEN += [{'p1': 'p2', 'p2': 'p1', 'x1': 'x2', 'x2': 'x1'}]

# p_i: degree >= 4 via slots (depth 1: those neighbours have degree >= 4 too). Sound: the greedy choice may
# reuse an already chosen vertex (e.g. some y_j), it never needs two labels for one vertex.
for v in [w for w in LABELLED if w.startswith('p')]: MINDEG[v] = 4
SLOTDEPTH = {v: 1 for v in LABELLED if v.startswith('p')}
for j in range(1, F + 1): SLOTDEPTH[f'y{j}'] = 1

# ---- case u1s_111111_n
LABELLED += ['r1']
EDGES += [('h', 'r1')]
LAYERS['r1'] = 1
MINDEG['r1'] = 4
EDGES += [('r1', 'y1')]
LABELLED += ['r2']
EDGES += [('h', 'r2')]
LAYERS['r2'] = 1
MINDEG['r2'] = 4
EDGES += [('r2', 'y2')]
LABELLED += ['r3']
EDGES += [('h', 'r3')]
LAYERS['r3'] = 1
MINDEG['r3'] = 4
EDGES += [('r3', 'y3')]
LABELLED += ['r4']
EDGES += [('h', 'r4')]
LAYERS['r4'] = 1
MINDEG['r4'] = 4
EDGES += [('r4', 'y4')]
LABELLED += ['r5']
EDGES += [('h', 'r5')]
LAYERS['r5'] = 1
MINDEG['r5'] = 4
EDGES += [('r5', 'y5')]
LABELLED += ['r6']
EDGES += [('h', 'r6')]
LAYERS['r6'] = 1
MINDEG['r6'] = 4
EDGES += [('r6', 'y6')]
SYMGEN = [g for g in SYMGEN if not any(k.startswith(('f', 'y')) for k in g)]
