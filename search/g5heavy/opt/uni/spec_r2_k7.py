# R2 at k = 7 (opt/uni/gen_r2k.py)
LP, LH = 9, 8
SLOTMIN = 4
UBALL = 2
KMAX = 4
PARENTS = True
SB = True
LAZYTRI = True
LABELLED = ['h', 'py', 'y', 'w1', 'w2', 'p1', 'p2'] + [f'z{j}' for j in range(4)]
EDGES = [('h', 'py'), ('py', 'y'), ('h', 'p1'), ('h', 'p2'), ('p1', 'w1'), ('p2', 'w2'), ('y', 'w1'), ('y', 'w2')] + [('h', f'z{j}') for j in range(4)]
MINDEG = {'y': 4, 'w1': 6, 'w2': 6}
LAYERS = {'h': 0, 'py': 1, 'p1': 1, 'p2': 1, 'y': 2, 'w1': 2, 'w2': 2}
for j in range(4): LAYERS[f'z{j}'] = 1
SLOTDEPTH = {'y': 1, 'w1': 1, 'w2': 1}
LB = {}
for o, n in (('y', 1), ('w1', 4), ('w2', 4)):
    for a in range(n): LB[f'{o}.{a}'] = 2
SYMGEN = [{'w1': 'w2', 'w2': 'w1', 'p1': 'p2', 'p2': 'p1'}] + [{f'z{j}': f'z{j+1}', f'z{j+1}': f'z{j}'} for j in range(3)]
