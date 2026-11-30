# CONTROL (pattern test, not a lemma): u = 3, deg t = 5, deg + u = 8 is ALLOWED by the S9 count. UNSAT => u <= 2 on N3 at k = 9 too (as at k = 7, 8).
# EVIDENCE / S9 local lemma L2_9 (E2-RG+(9) is open, so not yet part of a proof).
# S9 MC (girth >= 5, 2m > 8n, no induced P11; delta >= 5, deg h >= 9, L(h) <= 9), N4(h) empty: N3 vertex t with
# >= 3 up-neighbours x1..x3 (parents p1..p3) and degree >= 6 (three more neighbours f1..f3 in N2 or N3).
# UNSAT => no N3 vertex with u = 3 and deg >= 6 (deg + u >= 9). Same shape as spec_s8_u3x.py.
LP, LH = 11, 10
SLOTMIN = 5
NQ = 6
I = (1, 2, 3); J = (1, 2, 3)
LABELLED = ['h', 't', 'f1', 'f2'] + [f'{c}{i}' for c in 'px' for i in I] + [f's{i}{j}' for i in I for j in J]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', f'p{i}') for i in I] + [(f'p{i}', f'x{i}') for i in I] + [('t', f'x{i}') for i in I]
EDGES += [('t', 'f1'), ('t', 'f2'), ] + [(f'p{i}', f's{i}{j}') for i in I for j in J] + [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 5 for v in ['x1', 'x2', 'x3', 'f1', 'f2'] + [f's{i}{j}' for i in I for j in J] + [f'q{j}' for j in range(1, NQ + 1)]}
MINDEG['t'] = 5
LAYERS = {'h': 0, 't': 3}
for i in I:
    LAYERS[f'p{i}'] = 1; LAYERS[f'x{i}'] = 2
    for j in J: LAYERS[f's{i}{j}'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
LB = {'f1': 2, 'f2': 2}
UB = {'f1': 3, 'f2': 3}
SYMGEN = []
SLOTDEPTH = {f'x{i}': 1 for i in I}
