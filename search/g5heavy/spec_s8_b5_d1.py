# smaller relaxation: one sibling per parent, no extra root neighbours (still sound)
# case B5: N3 vertex t of degree exactly 5: up-neighbours x1..x3 and f1, f2 (N2 or N3).
LP, LH = 10, 9
NQ = 0
LABELLED = ['h', 't', 'f1', 'f2'] + [f'{c}{i}' for c in 'px' for i in (1, 2, 3)] + [f's{i}{j}' for i in (1, 2, 3) for j in (1,)]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', f'p{i}') for i in (1, 2, 3)] + [(f'p{i}', f'x{i}') for i in (1, 2, 3)] + [('t', f'x{i}') for i in (1, 2, 3)]
EDGES += [('t', 'f1'), ('t', 'f2')] + [(f'p{i}', f's{i}{j}') for i in (1, 2, 3) for j in (1,)] + [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 4 for v in ['t', 'x1', 'x2', 'x3', 'f1', 'f2'] + [f's{i}{j}' for i in (1, 2, 3) for j in (1,)] + [f'q{j}' for j in range(1, NQ + 1)]}
MINDEG['t'] = 5
LAYERS = {'h': 0, 'p1': 1, 'p2': 1, 'p3': 1, 'x1': 2, 'x2': 2, 'x3': 2, 't': 3,
          's11': 2, 's12': 2, 's21': 2, 's22': 2, 's31': 2, 's32': 2}
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
LB = {'f1': 2, 'f2': 2}
UB = {'f1': 3, 'f2': 3}
SYMGEN = [{'p1': 'p2', 'p2': 'p1', 'x1': 'x2', 'x2': 'x1', 's11': 's21', 's21': 's11', 's12': 's22', 's22': 's12'},
          {'p2': 'p3', 'p3': 'p2', 'x2': 'x3', 'x3': 'x2', 's21': 's31', 's31': 's21', 's22': 's32', 's32': 's22'},
          {'s11': 's12', 's12': 's11'}, {'f1': 'f2', 'f2': 'f1'}]
SYMGEN += [{f'q{j}': f'q{j+1}', f'q{j+1}': f'q{j}'} for j in range(1, NQ)]

ONLY = {'t': {'x1', 'x2', 'x3', 'f1', 'f2'}}

for k in [k for k in list(LAYERS) if k.endswith('2') and k.startswith('s')]: LAYERS.pop(k)
SYMGEN = [g for g in SYMGEN if all(v in LABELLED for v in g)]
SLOTDEPTH = {v: 1 for v in ['f1', 'f2', 'x1', 'x2', 'x3', 's11', 's21', 's31']}
