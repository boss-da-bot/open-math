# D8_40: E2S**(9) MC, s(w) >= 8; u1..u4 have all three chosen v's with s >= 6, u5..u4 two each.
# UNSAT for all five (a, b) => |Lambda(w)| >= 10 when s(w) = 8 (P3).
LP, LH = 11, 10
SLOTMIN = 5
UBALL = 2
KMAX = 4
PARENTS = True
I = range(1, 9)
HI = [(1, 1), (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), (4, 1), (4, 2), (4, 3)]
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
SYMGEN = [{'u1': 'u2', 'u2': 'u1', 'q1': 'q2', 'q2': 'q1', 'v11': 'v21', 'v12': 'v22', 'v13': 'v23', 'v21': 'v11', 'v22': 'v12', 'v23': 'v13'}, {'u2': 'u3', 'u3': 'u2', 'q2': 'q3', 'q3': 'q2', 'v21': 'v31', 'v22': 'v32', 'v23': 'v33', 'v31': 'v21', 'v32': 'v22', 'v33': 'v23'}, {'u3': 'u4', 'u4': 'u3', 'q3': 'q4', 'q4': 'q3', 'v31': 'v41', 'v32': 'v42', 'v33': 'v43', 'v41': 'v31', 'v42': 'v32', 'v43': 'v33'}, {'u5': 'u6', 'u6': 'u5', 'q5': 'q6', 'q6': 'q5'}, {'u6': 'u7', 'u7': 'u6', 'q6': 'q7', 'q7': 'q6'}, {'u7': 'u8', 'u8': 'u7', 'q7': 'q8', 'q8': 'q7'}, {'v11': 'v12', 'v12': 'v11'}, {'v12': 'v13', 'v13': 'v12'}, {'v21': 'v22', 'v22': 'v21'}, {'v22': 'v23', 'v23': 'v22'}, {'v31': 'v32', 'v32': 'v31'}, {'v32': 'v33', 'v33': 'v32'}, {'v41': 'v42', 'v42': 'v41'}, {'v42': 'v43', 'v43': 'v42'}]

SB = True
LAZYTRI = True
SLOTDEPTH = {f'u{i}': 1 for i in I}   # M1: every N2 vertex has s >= 4 (degree >= 5); u's non-parent neighbours are in N2
LB = {s_: 2 for s_ in [f'u{i}.{a}' for i in I for a in range(5)]}
