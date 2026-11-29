# S8 MC, N4(h) empty: an N3 vertex t with exactly 1 up-neighbour x1 (parent p1) and >= 6 N3 neighbours
# f1..f4, each with an up-neighbour y_j in N2. UNSAT => no N3 vertex with u = 1 and degree >= 7.
LP, LH = 10, 9
NQ = 7
F = 6
LABELLED = ['h', 't', 'p1', 'x1'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)]
LABELLED += [f's{i}{j}' for i in (1,) for j in (1, 2)] + [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', 'p1'), ('p1', 'x1'), ('t', 'x1')]
EDGES += [('t', f'f{j}') for j in range(1, F + 1)] + [(f'f{j}', f'y{j}') for j in range(1, F + 1)]
EDGES += [(f'p{i}', f's{i}{j}') for i in (1,) for j in (1, 2)] + [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 4 for v in ['x1'] + [f'f{j}' for j in range(1, F + 1)] + [f'y{j}' for j in range(1, F + 1)]
          + [f's{i}{j}' for i in (1,) for j in (1, 2)] + [f'q{j}' for j in range(1, NQ + 1)]}
LAYERS = {'h': 0, 'p1': 1, 'x1': 2, 't': 3, 's11': 2, 's12': 2}
for j in range(1, F + 1): LAYERS[f'f{j}'] = 3; LAYERS[f'y{j}'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
UB = {}
SYMGEN = [{f'f{j}': f'f{j+1}', f'f{j+1}': f'f{j}', f'y{j}': f'y{j+1}', f'y{j+1}': f'y{j}'} for j in range(1, F)]
SYMGEN += [{f'q{j}': f'q{j+1}', f'q{j+1}': f'q{j}'} for j in range(1, NQ)] + [{'s11': 's12', 's12': 's11'}]
if 'x2' in LABELLED:
    SYMGEN += [{'p1': 'p2', 'p2': 'p1', 'x1': 'x2', 'x2': 'x1', 's11': 's21', 's21': 's11', 's12': 's22', 's22': 's12'}]
