"""L0 case split on the distances of z's other neighbours, with parent chains (model2 PARENTED).
Setting: shortest path h-p-x-z-y with y in N4. z (in N3) has degree >= 4: x, y and >= 2 more neighbours w1, w2 (the
spec labels exactly two; extra neighbours are not needed). Each w is in N2, N3 or N4 (adjacent to z in N3).
Case = multiset of the two distances. Each w at distance d gets a parent chain of length d - 1 (its real path
back to h), so paths through h are visible to the model. h has degree >= 8 (q1..q7).
All cases UNSAT => N4(h) empty (L0)."""
import itertools
base = open('spec_s8_n4b.py').read()
cases = list(itertools.combinations_with_replacement((2, 3, 4), 2))
for c in cases:
    name = 'n4s_' + ''.join(map(str, c))
    s = base + f"\n# ---- case {name}: z's further neighbours w1, w2 at distances {c}\n"
    s += "SLOTDEPTH.pop('z', None)\nMINDEG['z'] = 4\n"
    s += "PARENTED = {}\n"
    for i, d in enumerate(c, 1):
        s += f"LABELLED += ['w{i}']\nEDGES += [('z', 'w{i}')]\nLAYERS['w{i}'] = {d}\nMINDEG['w{i}'] = 4\n"
        s += f"PARENTED['w{i}'] = {d - 1}\n"
    s += "PARENTED['y'] = 3\n"
    open(f'split/spec_{name}.py', 'w').write(s)
print(len(cases), 'cases')
