# re-encoding of the n3sat2 model (sanity: must be UNSAT)
LP, LH = 9, 8
LABELLED = ['h', 't', 'f'] + [f'{c}{i}' for c in 'px' for i in (1, 2, 3)] + [f's{i}{j}' for i in (1, 2, 3) for j in (1, 2)]
EDGES = [('h', f'p{i}') for i in (1, 2, 3)] + [(f'p{i}', f'x{i}') for i in (1, 2, 3)] + [('t', f'x{i}') for i in (1, 2, 3)]
EDGES += [('t', 'f')] + [(f'p{i}', f's{i}{j}') for i in (1, 2, 3) for j in (1, 2)]
NONEDGES = [('h', v) for v in ('x1', 'x2', 'x3', 'f', 't')]
ONLY = {'t': {'x1', 'x2', 'x3', 'f'}}
MINDEG = {v: 4 for v in ['x1', 'x2', 'x3', 'f'] + [f's{i}{j}' for i in (1, 2, 3) for j in (1, 2)]}
