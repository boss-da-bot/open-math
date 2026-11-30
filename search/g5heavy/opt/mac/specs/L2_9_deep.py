# EVIDENCE / S9 local lemma L2_9 (E2-RG+(9) is open, so not yet part of a proof).
# S9 MC (girth >= 5, 2m > 8n, no induced P11; delta >= 5, deg h >= 9, L(h) <= 9), N4(h) empty: N3 vertex t with
# >= 3 up-neighbours x1..x3 (parents p1..p3) and degree >= 6 (three more neighbours f1..f3 in N2 or N3).
# UNSAT => no N3 vertex with u = 3 and deg >= 6 (deg + u >= 9). Same shape as spec_s8_u3x.py.
LP, LH = 11, 10
SLOTMIN = 5
NQ = 6
I = (1, 2, 3); J = (1, 2, 3)
LABELLED = ['h', 't', 'f1', 'f2', 'f3'] + [f'{c}{i}' for c in 'px' for i in I] + [f's{i}{j}' for i in I for j in J]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', f'p{i}') for i in I] + [(f'p{i}', f'x{i}') for i in I] + [('t', f'x{i}') for i in I]
EDGES += [('t', 'f1'), ('t', 'f2'), ('t', 'f3')] + [(f'p{i}', f's{i}{j}') for i in I for j in J] + [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 5 for v in ['x1', 'x2', 'x3', 'f1', 'f2', 'f3'] + [f's{i}{j}' for i in I for j in J] + [f'q{j}' for j in range(1, NQ + 1)]}
MINDEG['t'] = 6
LAYERS = {'h': 0, 't': 3}
for i in I:
    LAYERS[f'p{i}'] = 1; LAYERS[f'x{i}'] = 2
    for j in J: LAYERS[f's{i}{j}'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
LB = {'f1': 2, 'f2': 2, 'f3': 2}
UB = {'f1': 3, 'f2': 3, 'f3': 3}
SYMGEN = []
SLOTDEPTH = {f'x{i}': 1 for i in I}

SB = True
# labelled symmetries (verified as symmetries of the encoding by export_model.py and check_loc2.py)
SYMGEN = []
for a in (1, 2):
    b = a + 1; g = {f'p{a}': f'p{b}', f'p{b}': f'p{a}', f'x{a}': f'x{b}', f'x{b}': f'x{a}'}
    for j in J: g[f's{a}{j}'] = f's{b}{j}'; g[f's{b}{j}'] = f's{a}{j}'
    SYMGEN.append(g)
SYMGEN += [{'s11': 's12', 's12': 's11'}, {'s12': 's13', 's13': 's12'}, {'f1': 'f2', 'f2': 'f1'}, {'f2': 'f3', 'f3': 'f2'}]
SYMGEN += [{f'q{j}': f'q{j+1}', f'q{j+1}': f'q{j}'} for j in range(1, NQ)]
# parent chains for the f's (UB 3): without them the relaxation is SAT with f at real distance 4 (opt/NOTES.md)
PCHAIN = {f: 2 for f in ('f1', 'f2', 'f3')}
# deeper: every slot of f, s, q gets degree >= 5 too (delta >= 5 in an S9 MC)
SLOTDEPTH.update({v: 1 for v in ['f1', 'f2', 'f3'] + [f's{i}{j}' for i in I for j in J] + [f'q{j}' for j in range(1, NQ + 1)]})

LAZYTRI = True

SB = True
LAZYTRI = True
