"""L0 split v3 (refines an n4t case): y's further neighbours v_i at distance 3 have parents a_i in N2. The a_i are
distinct (a shared parent gives the C4 a v_i y v_j) and not x or a w (C4 through z). Each a_i has an N1 parent;
case = partition of the a_i at distance-3 positions by equal N1 parent, plus whether p is one of these parents.
New N1 parents b_k are labelled (adjacent to h); h keeps degree >= 8 via q's (NQ = 7 - #b).
usage: python3 gen_n4u.py n4t_22_333"""
import sys, re
base_name = sys.argv[1]
base = open(f'split/spec_{base_name}.py').read()
vc = base_name.split('_')[2]
idx3 = [i + 1 for i, d in enumerate(vc) if d == '3']
m = len(idx3)
def parts(n, mx=None):
    mx = mx or n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for p in parts(n - k, k): yield [k] + p
out = []
for P in parts(m):
    for pb in [None] + sorted(set(P), reverse=True):
        name = base_name.replace('n4t', 'n4u') + '_' + ''.join(map(str, P)) + ('p' + str(pb) if pb else 'n')
        s = base.replace('NQ = 7\n', 'NQ = 7\n', 1)
        s += f"\n# ---- refinement {name}\n"
        blocks, j = [], 0
        for k in P: blocks.append(idx3[j:j + k]); j += k
        used = False; nb = 0
        for i in idx3:
            s += f"LABELLED += ['a{i}']\nEDGES += [('v{i}', 'a{i}')]\nLAYERS['a{i}'] = 2\nMINDEG['a{i}'] = 4\nPARENTED.pop('v{i}', None)\n"
        for b in blocks:
            if pb is not None and len(b) == pb and not used:
                used = True; s += ''.join(f"EDGES += [('p', 'a{i}')]\n" for i in b)
            else:
                nb += 1
                s += f"LABELLED += ['b{nb}']\nEDGES += [('h', 'b{nb}')]\nLAYERS['b{nb}'] = 1\nMINDEG['b{nb}'] = 4\n"
                s += ''.join(f"EDGES += [('b{nb}', 'a{i}')]\n" for i in b)
        # h degree >= 8: p + b's + q's; drop surplus q's
        s += f"_nq = max(0, 7 - {nb})\n"
        s += "_drop = {f'q{j}' for j in range(_nq + 1, 8)}\n"
        s += "LABELLED = [v for v in LABELLED if v not in _drop]\nEDGES = [e for e in EDGES if not (set(e) & _drop)]\n"
        s += "MINDEG = {k: v for k, v in MINDEG.items() if k not in _drop}\nLAYERS = {k: v for k, v in LAYERS.items() if k not in _drop}\n"
        s += "SLOTDEPTH = {k: v for k, v in SLOTDEPTH.items() if k not in _drop}\n"
        open(f'split/spec_{name}.py', 'w').write(s); out.append(name)
print(len(out), out)
