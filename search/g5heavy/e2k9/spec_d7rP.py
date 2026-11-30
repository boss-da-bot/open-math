# D7r: E2S(9) MC, w in N2 with s(w) >= 7 (u1..u7), and u1, u2, u3 each have three further H-neighbours
# v_ij with s >= 6. UNSAT => at most 2 of the u_i have all three chosen v's of s >= 6 => >= 5 low (s <= 5) vertices in V2(w).
LP, LH = 99, 10
SLOTMIN = 5
UBALL = 2
PARENTS = True
KMAX = 4
I = range(1, 8)
LABELLED = ['h', 'pw', 'w'] + [f'u{i}' for i in I] + [f'q{i}' for i in I] + [f'v{i}{j}' for i in (1, 2, 3) for j in (1, 2, 3)]
LABELLED += [f'z{j}' for j in range(0)]
EDGES = [('h', 'pw'), ('pw', 'w')] + [('h', f'q{i}') for i in I] + [(f'q{i}', f'u{i}') for i in I] + [('w', f'u{i}') for i in I]
EDGES += [(f'u{i}', f'v{i}{j}') for i in (1, 2, 3) for j in (1, 2, 3)] + [('h', f'z{j}') for j in range(0)]
MINDEG = {'w': 8}
for i in I: MINDEG[f'u{i}'] = 5
for i in (1, 2, 3):
    for j in (1, 2, 3): MINDEG[f'v{i}{j}'] = 7
LAYERS = {'h': 0, 'pw': 1, 'w': 2}
for i in I: LAYERS[f'q{i}'] = 1; LAYERS[f'u{i}'] = 2
for i in (1, 2, 3):
    for j in (1, 2, 3): LAYERS[f'v{i}{j}'] = 2
for j in range(0): LAYERS[f'z{j}'] = 1
SLOTDEPTH = {f'u{i}': 1 for i in range(4, 8)}
LB = {}
for i in range(4, 8):
    for a in range(3): LB[f'u{i}.{a}'] = 2
