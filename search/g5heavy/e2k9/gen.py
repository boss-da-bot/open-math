"""Generate local SAT specs for the s = 7 donor / receiver claims of E2S(9) (e2_k9.md).
Setting E2**(9): rooted R, girth >= 5, every vertex at distance <= 2 from h, L(h) <= 9 (no induced rooted 10-path),
minimal counterexample to sum_{N2} s <= 6|N2| (so every N2 vertex has s >= 4, i.e. degree >= 5).
Variant 'r' : rooted only (LP = 99): this is E2S(9) itself.  Variant 'g': R also has no induced P11 and deg h >= 9.
Slots: depth 0 (no degree demand) except for neighbours of vertices whose parent is labelled (their unlabelled
neighbours are N2 vertices: degree >= 5, layer 2), see SOUND notes."""
import sys
def write(name, body):
    open(name, 'w').write(body); print('wrote', name)
COMMON = "SLOTMIN = 5\nUBALL = 2\nKMAX = 4\n"
# ---------- check D7: w with s(w) >= 7; u1, u2, u3 each have 3 further neighbours v_ij, all with s >= 6
def d7(var):
    LP = 99 if var == 'r' else 11
    nq_extra = 0 if var == 'r' else 1          # h: pw + q1..q7 = 8 neighbours; 'g' needs deg h >= 9
    s = f"# D7{var}: E2S(9) MC, w in N2 with s(w) >= 7 (u1..u7), and u1, u2, u3 each have three further H-neighbours\n"
    s += f"# v_ij with s >= 6. UNSAT => at most 2 of the u_i have all three chosen v's of s >= 6 => >= 5 low (s <= 5) vertices in V2(w).\n"
    s += f"LP, LH = {LP}, 10\n" + COMMON
    s += "I = range(1, 8)\n"
    s += "LABELLED = ['h', 'pw', 'w'] + [f'u{i}' for i in I] + [f'q{i}' for i in I] + [f'v{i}{j}' for i in (1, 2, 3) for j in (1, 2, 3)]\n"
    s += f"LABELLED += [f'z{{j}}' for j in range({nq_extra})]\n"
    s += "EDGES = [('h', 'pw'), ('pw', 'w')] + [('h', f'q{i}') for i in I] + [(f'q{i}', f'u{i}') for i in I] + [('w', f'u{i}') for i in I]\n"
    s += "EDGES += [(f'u{i}', f'v{i}{j}') for i in (1, 2, 3) for j in (1, 2, 3)] + [('h', f'z{j}') for j in range(%d)]\n" % nq_extra
    s += "MINDEG = {'w': 8}\nfor i in I: MINDEG[f'u{i}'] = 5\nfor i in (1, 2, 3):\n    for j in (1, 2, 3): MINDEG[f'v{i}{j}'] = 7\n"
    s += "LAYERS = {'h': 0, 'pw': 1, 'w': 2}\nfor i in I: LAYERS[f'q{i}'] = 1; LAYERS[f'u{i}'] = 2\n"
    s += "for i in (1, 2, 3):\n    for j in (1, 2, 3): LAYERS[f'v{i}{j}'] = 2\n"
    s += f"for j in range({nq_extra}): LAYERS[f'z{{j}}'] = 1\n"
    # SOUND: u4..u7 have labelled parent q_i and labelled w, so their slots are N2 vertices (deg >= 5): depth 1, LB 2.
    s += "SLOTDEPTH = {f'u{i}': 1 for i in range(4, 8)}\nLB = {}\nfor i in range(4, 8):\n    for a in range(3): LB[f'u{i}.{a}'] = 2\n"
    return s
# ---------- check R2: y in N2 with two H-neighbours w1, w2, both s >= 7
def r2(var):
    LP = 99 if var == 'r' else 11
    nq = 0 if var == 'r' else 6               # h: py, p1, p2 + 6 = 9
    s = f"# R2{var}: E2S(9) MC, y in N2 with two H-neighbours w1, w2 of s >= 7. UNSAT => no vertex has two high neighbours.\n"
    s += f"LP, LH = {LP}, 10\n" + COMMON
    s += f"LABELLED = ['h', 'py', 'y', 'w1', 'w2', 'p1', 'p2'] + [f'z{{j}}' for j in range({nq})]\n"
    s += f"EDGES = [('h', 'py'), ('py', 'y'), ('h', 'p1'), ('h', 'p2'), ('p1', 'w1'), ('p2', 'w2'), ('y', 'w1'), ('y', 'w2')] + [('h', f'z{{j}}') for j in range({nq})]\n"
    s += "MINDEG = {'y': 5, 'w1': 8, 'w2': 8}\n"
    s += f"LAYERS = {{'h': 0, 'py': 1, 'p1': 1, 'p2': 1, 'y': 2, 'w1': 2, 'w2': 2}}\nfor j in range({nq}): LAYERS[f'z{{j}}'] = 1\n"
    # SOUND: y, w1, w2 have labelled parents, so all their slots are N2 vertices: depth 1, LB 2.
    s += "SLOTDEPTH = {'y': 1, 'w1': 1, 'w2': 1}\nLB = {}\nfor o, n in (('y', 2), ('w1', 6), ('w2', 6)):\n    for a in range(n): LB[f'{o}.{a}'] = 2\n"
    return s
for v in 'rg':
    write(f'spec_d7{v}.py', d7(v)); write(f'spec_r2{v}.py', r2(v))
# ---------- check D9: s(w) >= 9 and some v in V2(w) with s >= 6 (paper Step 2 says impossible);  S10: s(w) >= 10
def hub(var, sw, vhigh):
    LP = 99 if var == 'r' else 11
    n = sw
    s = f"# {'D9' if vhigh else 'S10'}{var}: E2S(9) MC, w with s(w) >= {sw}" + (", v11 in S(u1) - w with s >= 6" if vhigh else "") + ".\n"
    s += f"LP, LH = {LP}, 10\n" + COMMON + f"I = range(1, {n + 1})\n"
    s += "LABELLED = ['h', 'pw', 'w'] + [f'u{i}' for i in I] + [f'q{i}' for i in I]" + (" + ['v11']" if vhigh else "") + "\n"
    s += "EDGES = [('h', 'pw'), ('pw', 'w')] + [('h', f'q{i}') for i in I] + [(f'q{i}', f'u{i}') for i in I] + [('w', f'u{i}') for i in I]" + (" + [('u1', 'v11')]" if vhigh else "") + "\n"
    s += f"MINDEG = {{'w': {sw + 1}}}\nfor i in I: MINDEG[f'u{{i}}'] = 5\n" + ("MINDEG['v11'] = 7\n" if vhigh else "")
    s += "LAYERS = {'h': 0, 'pw': 1, 'w': 2}\nfor i in I: LAYERS[f'q{i}'] = 1; LAYERS[f'u{i}'] = 2\n" + ("LAYERS['v11'] = 2\n" if vhigh else "")
    s += "SLOTDEPTH = {}\n"
    return s
write('spec_d9g.py', hub('g', 9, True)); write('spec_s10g.py', hub('g', 10, False))
# ---------- check D8(a,b): s(w) >= 8 (u1..u8, each with three chosen further neighbours v_ij); a groups with all three
# v's of s >= 6 and b further groups with two v's of s >= 6.  Fewer than 10 low vertices among the 24 forces
# 2a + b >= 7 (a = #groups with 3 non-low, b = #groups with exactly 2), so the cases (0,7),(1,5),(2,3),(3,1),(4,0) cover it.
def d8(a, b):
    s = f"# D8_{a}{b}: E2S**(9) MC, s(w) >= 8; u1..u{a} have all three chosen v's with s >= 6, u{a+1}..u{a+b} two each.\n"
    s += "# UNSAT for all five (a, b) => |Lambda(w)| >= 10 when s(w) = 8 (P3).\n"
    s += "LP, LH = 11, 10\n" + COMMON + "PARENTS = True\nI = range(1, 9)\n"
    hi = [(i, j) for i in range(1, a + 1) for j in (1, 2, 3)] + [(i, j) for i in range(a + 1, a + b + 1) for j in (1, 2)]
    s += f"HI = {hi!r}\n"
    s += "LABELLED = ['h', 'pw', 'w'] + [f'u{i}' for i in I] + [f'q{i}' for i in I] + [f'v{i}{j}' for i, j in HI]\n"
    s += "EDGES = [('h', 'pw'), ('pw', 'w')] + [('h', f'q{i}') for i in I] + [(f'q{i}', f'u{i}') for i in I] + [('w', f'u{i}') for i in I]\n"
    s += "EDGES += [(f'u{i}', f'v{i}{j}') for i, j in HI]\n"
    s += "MINDEG = {'w': 9}\nfor i in I: MINDEG[f'u{i}'] = 5\nfor i, j in HI: MINDEG[f'v{i}{j}'] = 7\n"
    s += "LAYERS = {'h': 0, 'pw': 1, 'w': 2}\nfor i in I: LAYERS[f'q{i}'] = 1; LAYERS[f'u{i}'] = 2\nfor i, j in HI: LAYERS[f'v{i}{j}'] = 2\n"
    s += "SLOTDEPTH = {}\n"
    return s
for a, b in ((0, 7), (1, 5), (2, 3), (3, 1), (4, 0)):
    write(f'spec_d8_{a}{b}P.py', d8(a, b))
