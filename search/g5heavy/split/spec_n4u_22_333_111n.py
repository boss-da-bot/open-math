# S8 minimal counterexample (P10-free, heavy root L(h) <= 8), y at distance 4. UNSAT => N4(h) empty.
LP, LH = 10, 9
LABELLED = ['h', 'p', 'x', 'z', 'y']
EDGES = [('h', 'p'), ('p', 'x'), ('x', 'z'), ('z', 'y')]
NONEDGES = [('h', 'x'), ('h', 'z'), ('h', 'y'), ('p', 'z'), ('p', 'y'), ('x', 'y')]
MINDEG = {'p': 4, 'x': 4, 'z': 4, 'y': 4}
SLOTDEPTH = {'y': 3}
for i in range(3):
    NONEDGES += [('h', f'y.{i}'), ('p', f'y.{i}')]
    for j in range(3):
        NONEDGES += [('h', f'y.{i}.{j}')]
for i in range(3):
    for j in range(3):
        for k in range(3):
            pass
LAYERS = {'h': 0, 'p': 1, 'x': 2, 'z': 3, 'y': 4}
# n4b: h has degree >= 8 (q1..q7 besides p); p, x, z get depth-1 slots.
NQ = 7
LABELLED += [f'q{j}' for j in range(1, NQ + 1)]
EDGES += [('h', f'q{j}') for j in range(1, NQ + 1)]
for j in range(1, NQ + 1): MINDEG[f'q{j}'] = 4; LAYERS[f'q{j}'] = 1
SLOTDEPTH.update({'p': 1, 'x': 1, 'z': 1})

# ---- case n4t_22_333
SLOTDEPTH.pop('z', None); SLOTDEPTH.pop('y', None)
MINDEG['z'] = 4
PARENTED = {}
NONEDGES = [(a, b) for a, b in NONEDGES if not (a.startswith('y.') or b.startswith('y.'))]
LABELLED += ['w1']
EDGES += [('z', 'w1')]
LAYERS['w1'] = 2
MINDEG['w1'] = 4
PARENTED['w1'] = 1
LABELLED += ['w2']
EDGES += [('z', 'w2')]
LAYERS['w2'] = 2
MINDEG['w2'] = 4
PARENTED['w2'] = 1
LABELLED += ['v1']
EDGES += [('y', 'v1')]
LAYERS['v1'] = 3
MINDEG['v1'] = 4
SLOTDEPTH['v1'] = 1
PARENTED['v1'] = 2
LABELLED += ['v2']
EDGES += [('y', 'v2')]
LAYERS['v2'] = 3
MINDEG['v2'] = 4
SLOTDEPTH['v2'] = 1
PARENTED['v2'] = 2
LABELLED += ['v3']
EDGES += [('y', 'v3')]
LAYERS['v3'] = 3
MINDEG['v3'] = 4
SLOTDEPTH['v3'] = 1
PARENTED['v3'] = 2

# ---- refinement n4u_22_333_111n
LABELLED += ['a1']
EDGES += [('v1', 'a1')]
LAYERS['a1'] = 2
MINDEG['a1'] = 4
PARENTED.pop('v1', None)
LABELLED += ['a2']
EDGES += [('v2', 'a2')]
LAYERS['a2'] = 2
MINDEG['a2'] = 4
PARENTED.pop('v2', None)
LABELLED += ['a3']
EDGES += [('v3', 'a3')]
LAYERS['a3'] = 2
MINDEG['a3'] = 4
PARENTED.pop('v3', None)
LABELLED += ['b1']
EDGES += [('h', 'b1')]
LAYERS['b1'] = 1
MINDEG['b1'] = 4
EDGES += [('b1', 'a1')]
LABELLED += ['b2']
EDGES += [('h', 'b2')]
LAYERS['b2'] = 1
MINDEG['b2'] = 4
EDGES += [('b2', 'a2')]
LABELLED += ['b3']
EDGES += [('h', 'b3')]
LAYERS['b3'] = 1
MINDEG['b3'] = 4
EDGES += [('b3', 'a3')]
_nq = max(0, 7 - 3)
_drop = {f'q{j}' for j in range(_nq + 1, 8)}
LABELLED = [v for v in LABELLED if v not in _drop]
EDGES = [e for e in EDGES if not (set(e) & _drop)]
MINDEG = {k: v for k, v in MINDEG.items() if k not in _drop}
LAYERS = {k: v for k, v in LAYERS.items() if k not in _drop}
SLOTDEPTH = {k: v for k, v in SLOTDEPTH.items() if k not in _drop}
