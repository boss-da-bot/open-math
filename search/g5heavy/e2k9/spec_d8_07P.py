# D8_07: E2S**(9) MC, s(w) >= 8; u1..u0 have all three chosen v's with s >= 6, u1..u7 two each.
# UNSAT for all five (a, b) => |Lambda(w)| >= 10 when s(w) = 8 (P3).
LP, LH = 11, 10
SLOTMIN = 5
UBALL = 2
KMAX = 4
PARENTS = True
I = range(1, 9)
HI = [(1, 1), (1, 2), (2, 1), (2, 2), (3, 1), (3, 2), (4, 1), (4, 2), (5, 1), (5, 2), (6, 1), (6, 2), (7, 1), (7, 2)]
LABELLED = ['h', 'pw', 'w'] + [f'u{i}' for i in I] + [f'q{i}' for i in I] + [f'v{i}{j}' for i, j in HI]
EDGES = [('h', 'pw'), ('pw', 'w')] + [('h', f'q{i}') for i in I] + [(f'q{i}', f'u{i}') for i in I] + [('w', f'u{i}') for i in I]
EDGES += [(f'u{i}', f'v{i}{j}') for i, j in HI]
MINDEG = {'w': 9}
for i in I: MINDEG[f'u{i}'] = 5
for i, j in HI: MINDEG[f'v{i}{j}'] = 7
LAYERS = {'h': 0, 'pw': 1, 'w': 2}
for i in I: LAYERS[f'q{i}'] = 1; LAYERS[f'u{i}'] = 2
for i, j in HI: LAYERS[f'v{i}{j}'] = 2
SLOTDEPTH = {}
