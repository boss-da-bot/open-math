# EVIDENCE ONLY (k = 9, not part of any proof; E2-RG+(9) is open): S9 minimal counterexample (girth >= 5, 2m > 8n,
# no induced P11) has delta >= 5, heavy root deg h >= 9, L(h) <= 9. N3 vertex t with >= 4 up-neighbours x1..x4
# (deg + u >= 9 since deg >= 5 > 4: always a violation of deg + u <= 8). Same shape as spec_s8_u4x.py.
LP, LH = 11, 10
SLOTMIN = 5
I = (1, 2, 3, 4)
NQ = 5
LABELLED = ['h', 't'] + [f'{c}{i}' for c in 'px' for i in I] + [f's{i}{j}' for i in I for j in (1, 2, 3)]
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES = [('h', f'p{i}') for i in I] + [(f'p{i}', f'x{i}') for i in I] + [('t', f'x{i}') for i in I]
EDGES += [(f'p{i}', f's{i}{j}') for i in I for j in (1, 2, 3)] + [('h', f'q{j}') for j in range(1, NQ + 1)]
MINDEG = {v: 5 for v in ['t'] + [f'x{i}' for i in I] + [f's{i}{j}' for i in I for j in (1, 2, 3)] + [f'q{j}' for j in range(1, NQ + 1)]}
LAYERS = {'h': 0, 't': 3}
for i in I:
    LAYERS[f'p{i}'] = 1; LAYERS[f'x{i}'] = 2
    for j in (1, 2, 3): LAYERS[f's{i}{j}'] = 2
for j in range(1, NQ + 1): LAYERS[f'q{j}'] = 1
SYMGEN = []
SLOTDEPTH = {f'x{i}': 1 for i in I}

SB = True
# labelled symmetries (verified as symmetries of the encoding by export_model.py and check_loc2.py)
SYMGEN = []
for a in (1, 2, 3):
    b = a + 1; g = {f'p{a}': f'p{b}', f'p{b}': f'p{a}', f'x{a}': f'x{b}', f'x{b}': f'x{a}'}
    for j in (1, 2, 3): g[f's{a}{j}'] = f's{b}{j}'; g[f's{b}{j}'] = f's{a}{j}'
    SYMGEN.append(g)
SYMGEN += [{'s11': 's12', 's12': 's11'}, {'s12': 's13', 's13': 's12'}]
SYMGEN += [{f'q{j}': f'q{j+1}', f'q{j+1}': f'q{j}'} for j in range(1, NQ)]

SB = True
LAZYTRI = True
