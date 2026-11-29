# S8 minimal counterexample (P10-free, heavy root L(h) <= 8), y at distance 4. UNSAT => N4(h) empty.
LP, LH = 10, 9
LABELLED = ['h', 'p', 'x', 'z', 'y']
EDGES = [('h', 'p'), ('p', 'x'), ('x', 'z'), ('z', 'y')]
NONEDGES = [('h', 'x'), ('h', 'z'), ('h', 'y'), ('p', 'z'), ('p', 'y'), ('x', 'y')]
MINDEG = {'p': 4, 'x': 4, 'z': 4, 'y': 4}
SLOTDEPTH = {'y': 3}
for i in range(3):
    NONEDGES += [('h', f'y.{i}'), ('p', f'y.{i}')]
    for j in range(3):
        NONEDGES += [('h', f'y.{i}.{j}')]
for i in range(3):
    for j in range(3):
        for k in range(3):
            pass
LAYERS = {'h': 0, 'p': 1, 'x': 2, 'z': 3, 'y': 4}
# n4b: h has degree >= 8 (q1..q7 besides p); p, x, z get depth-1 slots.
NQ = 7
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES += [('h', f'q{j}') for j in range(1, NQ + 1)]
for j in range(1, NQ + 1): MINDEG[f'q{j}'] = 4; LAYERS[f'q{j}'] = 1
SLOTDEPTH.update({'p': 1, 'x': 1, 'z': 1})

# ---- case n4s_23: z's further neighbours w1, w2 at distances (2, 3)
SLOTDEPTH.pop('z', None)
MINDEG['z'] = 4
PARENTED = {}
LABELLED += ['w1']
EDGES += [('z', 'w1')]
LAYERS['w1'] = 2
MINDEG['w1'] = 4
PARENTED['w1'] = 1
LABELLED += ['w2']
EDGES += [('z', 'w2')]
LAYERS['w2'] = 3
MINDEG['w2'] = 4
PARENTED['w2'] = 2
PARENTED['y'] = 3
