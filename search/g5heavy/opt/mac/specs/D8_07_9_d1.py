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

SB = True

# labelled symmetries accepted by export_model.py (re-verified literally by check_loc2.py)
SYMGEN = [{'u1': 'u2', 'u2': 'u1', 'q1': 'q2', 'q2': 'q1', 'v11': 'v21', 'v12': 'v22', 'v21': 'v11', 'v22': 'v12'}, {'u2': 'u3', 'u3': 'u2', 'q2': 'q3', 'q3': 'q2', 'v21': 'v31', 'v22': 'v32', 'v31': 'v21', 'v32': 'v22'}, {'u3': 'u4', 'u4': 'u3', 'q3': 'q4', 'q4': 'q3', 'v31': 'v41', 'v32': 'v42', 'v41': 'v31', 'v42': 'v32'}, {'u4': 'u5', 'u5': 'u4', 'q4': 'q5', 'q5': 'q4', 'v41': 'v51', 'v42': 'v52', 'v51': 'v41', 'v52': 'v42'}, {'u5': 'u6', 'u6': 'u5', 'q5': 'q6', 'q6': 'q5', 'v51': 'v61', 'v52': 'v62', 'v61': 'v51', 'v62': 'v52'}, {'u6': 'u7', 'u7': 'u6', 'q6': 'q7', 'q7': 'q6', 'v61': 'v71', 'v62': 'v72', 'v71': 'v61', 'v72': 'v62'}, {'v11': 'v12', 'v12': 'v11'}, {'v21': 'v22', 'v22': 'v21'}, {'v31': 'v32', 'v32': 'v31'}, {'v41': 'v42', 'v42': 'v41'}, {'v51': 'v52', 'v52': 'v51'}, {'v61': 'v62', 'v62': 'v61'}, {'v71': 'v72', 'v72': 'v71'}]

SB = True
LAZYTRI = True
SLOTDEPTH = {f'u{i}': 1 for i in I}   # M1: every N2 vertex has s >= 4 (degree >= 5); u's non-parent neighbours are in N2
LB = {s_: 2 for s_ in [f'u{i}.{a}' for i in I for a in range(5)]}
