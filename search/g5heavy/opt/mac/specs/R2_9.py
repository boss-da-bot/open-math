# R2g: E2S(9) MC, y in N2 with two H-neighbours w1, w2 of s >= 7. UNSAT => no vertex has two high neighbours.
LP, LH = 11, 10
SLOTMIN = 5
UBALL = 2
PARENTS = True
KMAX = 4
LABELLED = ['h', 'py', 'y', 'w1', 'w2', 'p1', 'p2'] + [f'z{j}' for j in range(6)]
EDGES = [('h', 'py'), ('py', 'y'), ('h', 'p1'), ('h', 'p2'), ('p1', 'w1'), ('p2', 'w2'), ('y', 'w1'), ('y', 'w2')] + [('h', f'z{j}') for j in range(6)]
MINDEG = {'y': 5, 'w1': 8, 'w2': 8}
LAYERS = {'h': 0, 'py': 1, 'p1': 1, 'p2': 1, 'y': 2, 'w1': 2, 'w2': 2}
for j in range(6): LAYERS[f'z{j}'] = 1
SLOTDEPTH = {'y': 1, 'w1': 1, 'w2': 1}
LB = {}
for o, n in (('y', 2), ('w1', 6), ('w2', 6)):
    for a in range(n): LB[f'{o}.{a}'] = 2

SB = True

# labelled symmetries accepted by export_model.py (re-verified literally by check_loc2.py)
SYMGEN = [{'z0': 'z1', 'z1': 'z0'}, {'z1': 'z2', 'z2': 'z1'}, {'z2': 'z3', 'z3': 'z2'}, {'z3': 'z4', 'z4': 'z3'}, {'z4': 'z5', 'z5': 'z4'}, {'p1': 'p2', 'p2': 'p1', 'w1': 'w2', 'w2': 'w1'}]

SB = True
LAZYTRI = True
