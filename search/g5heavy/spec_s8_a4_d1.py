# smaller relaxation: one sibling per parent, no extra root neighbours (still sound)
# case A4: N3 vertex t of degree exactly 4 with 4 up-neighbours; t's neighbours then have degree >= 5
# (adjacent degree-4 vertices are deletable in the S8 MC: e_inc = 7 <= 3.5 * 2).
LP, LH = 10, 9
NQ = 0
I = (1, 2, 3, 4)
LABELLED = ['h', 't'] + [f'{c}{i}' for c in 'px' for i in I] + [f's{i}{j}' for i in I for j in (1,)]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', f'p{i}') for i in I] + [(f'p{i}', f'x{i}') for i in I] + [('t', f'x{i}') for i in I]
EDGES += [(f'p{i}', f's{i}{j}') for i in I for j in (1,)] + [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 4 for v in [f'x{i}' for i in I] + [f's{i}{j}' for i in I for j in (1,)] + [f'q{j}' for j in range(1, NQ + 1)]}
LAYERS = {'h': 0, 't': 3}
for i in I:
    LAYERS[f'p{i}'] = 1; LAYERS[f'x{i}'] = 2; LAYERS[f's{i}1'] = 2; LAYERS[f's{i}2'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
SYMGEN = []
for a in (1, 2, 3):
    b = a + 1
    SYMGEN.append({f'p{a}': f'p{b}', f'p{b}': f'p{a}', f'x{a}': f'x{b}', f'x{b}': f'x{a}', f's{a}1': f's{b}1', f's{b}1': f's{a}1', f's{a}2': f's{b}2', f's{b}2': f's{a}2'})
SYMGEN += [{'s11': 's12', 's12': 's11'}] + [{f'q{j}': f'q{j+1}', f'q{j+1}': f'q{j}'} for j in range(1, NQ)]

ONLY = {'t': {'x1', 'x2', 'x3', 'x4'}}
for i in I: MINDEG[f'x{i}'] = 5

for k in [k for k in list(LAYERS) if k.endswith('2') and k.startswith('s')]: LAYERS.pop(k)
SYMGEN = [g for g in SYMGEN if all(v in LABELLED for v in g)]
SLOTDEPTH = {v: 1 for v in ['x1', 'x2', 'x3', 'x4', 's11', 's21', 's31', 's41']}
