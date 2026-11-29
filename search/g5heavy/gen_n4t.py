"""L0 split v2: as gen_n4split (z's further neighbours w1, w2 at distances a, b) and also y's three further
neighbours v1, v2, v3 labelled (distances in {3, 4, 5}), each with degree >= 4 and depth-1 slots, so the model can
no longer satisfy y's degree with low-degree leaves of other slot trees. Parent chains on w's and v's.
y's own anonymous slot tree is removed (its neighbours are now labelled)."""
import itertools, sys
base = open('spec_s8_n4b.py').read()
for wc in itertools.combinations_with_replacement((2, 3, 4), 2):
    for vc in itertools.combinations_with_replacement((3, 4, 5), 3):
        name = 'n4t_' + ''.join(map(str, wc)) + '_' + ''.join(map(str, vc))
        s = base + f"\n# ---- case {name}\n"
        s += "SLOTDEPTH.pop('z', None); SLOTDEPTH.pop('y', None)\nMINDEG['z'] = 4\nPARENTED = {}\n"
        s += "NONEDGES = [(a, b) for a, b in NONEDGES if not (a.startswith('y.') or b.startswith('y.'))]\n"
        for i, d in enumerate(wc, 1):
            s += f"LABELLED += ['w{i}']\nEDGES += [('z', 'w{i}')]\nLAYERS['w{i}'] = {d}\nMINDEG['w{i}'] = 4\nPARENTED['w{i}'] = {d - 1}\n"
        for i, d in enumerate(vc, 1):
            s += f"LABELLED += ['v{i}']\nEDGES += [('y', 'v{i}')]\nLAYERS['v{i}'] = {d}\nMINDEG['v{i}'] = 4\nSLOTDEPTH['v{i}'] = 1\n"
            if d <= 4: s += f"PARENTED['v{i}'] = {d - 1}\n"
        open(f'split/spec_{name}.py', 'w').write(s)
