# S8 MC, N4(h) empty: an N3 vertex t with exactly 2 up-neighbours x1, x2 (parents p1, p2) and >= 4 N3 neighbours
# f1..f4, each with an up-neighbour y_j in N2. UNSAT => no N3 vertex with u = 2 and degree >= 6.
LP, LH = 10, 9
NQ = 6   # h has degree >= 8: p1, p2 + 6 more
F = 3
LABELLED = ['h', 't', 'p1', 'p2', 'x1', 'x2'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', 'p1'), ('h', 'p2'), ('p1', 'x1'), ('p2', 'x2'), ('t', 'x1'), ('t', 'x2')]
EDGES += [('t', f'f{j}') for j in range(1, F + 1)] + [(f'f{j}', f'y{j}') for j in range(1, F + 1)]
EDGES += [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 4 for v in ['x1', 'x2'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)] + [f'q{j}' for j in range(1, NQ + 1)]}
LAYERS = {'h': 0, 'p1': 1, 'p2': 1, 'x1': 2, 'x2': 2, 't': 3}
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
# CONTROL (boundary): u = 2, deg t >= 5 (deg + u = 7 allowed)
