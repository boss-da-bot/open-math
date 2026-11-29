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
