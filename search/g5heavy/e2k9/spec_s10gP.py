# S10g: E2S(9) MC, w with s(w) >= 10.
LP, LH = 11, 10
SLOTMIN = 5
UBALL = 2
PARENTS = True
KMAX = 4
I = range(1, 11)
LABELLED = ['h', 'pw', 'w'] + [f'u{i}' for i in I] + [f'q{i}' for i in I]
EDGES = [('h', 'pw'), ('pw', 'w')] + [('h', f'q{i}') for i in I] + [(f'q{i}', f'u{i}') for i in I] + [('w', f'u{i}') for i in I]
MINDEG = {'w': 11}
for i in I: MINDEG[f'u{i}'] = 5
LAYERS = {'h': 0, 'pw': 1, 'w': 2}
for i in I: LAYERS[f'q{i}'] = 1; LAYERS[f'u{i}'] = 2
SLOTDEPTH = {}
