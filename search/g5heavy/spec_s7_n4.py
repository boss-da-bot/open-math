# S7 minimal counterexample, heavy root h, a vertex y at distance 4 (path h p x z y). UNSAT => N4(h) empty
# (reproves Theorem N4 in the P9-free setting).
LP, LH = 9, 8
LABELLED = ['h', 'p', 'x', 'z', 'y']
EDGES = [('h', 'p'), ('p', 'x'), ('x', 'z'), ('z', 'y')]
NONEDGES = [('h', 'x'), ('h', 'z'), ('h', 'y'), ('p', 'z'), ('p', 'y'), ('x', 'y')]
MINDEG = {'p': 4, 'x': 4, 'z': 4, 'y': 4}
SLOTDEPTH = {'y': 2}
for i in range(3):
    NONEDGES += [('h', f'y.{i}'), ('p', f'y.{i}')]
    for j in range(3):
        NONEDGES += [('h', f'y.{i}.{j}')]
LAYERS = {'h': 0, 'p': 1, 'x': 2, 'z': 3, 'y': 4}
