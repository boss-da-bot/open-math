"""(B_k) data check: E2S(k) MC (rooted ball, girth >= 5, ecc <= 2, no induced rooted (k+1)-path, no induced P_{k+2},
deg h >= k), y in N2 with two H-neighbours w1, w2 of s >= k - 2 ("high"). UNSAT at k => (B_k) holds locally.
M1 for E2S(k): deleting w changes X by -2 s(w) and b by -1, so an MC has s >= ceil((k - 2) / 2) on N2, i.e. degree
>= ceil((k - 2) / 2) + 1. Same shape as e2k9/gen.py r2('g') (k = 9)."""
import sys
k = int(sys.argv[1])
D = (k - 2 + 1) // 2 + 1                     # min degree of an N2 vertex in the MC
nz = k - 3                                   # h: py, p1, p2 + nz = k
s = f"# R2 at k = {k} (opt/uni/gen_r2k.py)\nLP, LH = {k + 2}, {k + 1}\nSLOTMIN = {D}\nUBALL = 2\nKMAX = 4\nPARENTS = True\nSB = True\nLAZYTRI = True\n"
s += f"LABELLED = ['h', 'py', 'y', 'w1', 'w2', 'p1', 'p2'] + [f'z{{j}}' for j in range({nz})]\n"
s += f"EDGES = [('h', 'py'), ('py', 'y'), ('h', 'p1'), ('h', 'p2'), ('p1', 'w1'), ('p2', 'w2'), ('y', 'w1'), ('y', 'w2')] + [('h', f'z{{j}}') for j in range({nz})]\n"
s += f"MINDEG = {{'y': {D}, 'w1': {k - 1}, 'w2': {k - 1}}}\n"
s += f"LAYERS = {{'h': 0, 'py': 1, 'p1': 1, 'p2': 1, 'y': 2, 'w1': 2, 'w2': 2}}\nfor j in range({nz}): LAYERS[f'z{{j}}'] = 1\n"
s += "SLOTDEPTH = {'y': 1, 'w1': 1, 'w2': 1}\nLB = {}\n"
s += f"for o, n in (('y', {max(D - 3, 0)}), ('w1', {k - 3}), ('w2', {k - 3})):\n    for a in range(n): LB[f'{{o}}.{{a}}'] = 2\n"
s += f"SYMGEN = [{{'w1': 'w2', 'w2': 'w1', 'p1': 'p2', 'p2': 'p1'}}] + [{{f'z{{j}}': f'z{{j+1}}', f'z{{j+1}}': f'z{{j}}'}} for j in range({nz - 1})]\n"
open(f'opt/uni/spec_r2_k{k}.py', 'w').write(s); print('wrote', k)
