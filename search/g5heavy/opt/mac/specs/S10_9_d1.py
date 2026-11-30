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
SLOTDEPTH = {f'u{i}': 1 for i in I}   # M1: every N2 vertex has s >= 4, i.e. degree >= 5 in R

SB = True

# labelled symmetries accepted by export_model.py (re-verified literally by check_loc2.py)
SYMGEN = [{'u1': 'u2', 'u2': 'u1', 'q1': 'q2', 'q2': 'q1'}, {'u2': 'u3', 'u3': 'u2', 'q2': 'q3', 'q3': 'q2'}, {'u3': 'u4', 'u4': 'u3', 'q3': 'q4', 'q4': 'q3'}, {'u4': 'u5', 'u5': 'u4', 'q4': 'q5', 'q5': 'q4'}, {'u5': 'u6', 'u6': 'u5', 'q5': 'q6', 'q6': 'q5'}, {'u6': 'u7', 'u7': 'u6', 'q6': 'q7', 'q7': 'q6'}, {'u7': 'u8', 'u8': 'u7', 'q7': 'q8', 'q8': 'q7'}, {'u8': 'u9', 'u9': 'u8', 'q8': 'q9', 'q9': 'q8'}, {'u9': 'u10', 'u10': 'u9', 'q9': 'q10', 'q10': 'q9'}]

SB = True
LAZYTRI = True
