"""export2: build the model2 relaxation of a spec and write the .model file for pathprop."""
import sys
import model2
spec = {}; exec(open(sys.argv[1]).read(), spec)
M = model2.build(spec)
out = sys.argv[1].replace('.py', '.model2')
N, E = M['N'], M['E']
with open(out, 'w') as fh:
    fh.write(f"{N} {M['LP']} {M['LH']} {M['h']} {M['pool'].top} {len(M['clauses'])}\n")
    fh.write(' '.join(M['names']) + '\n')
    for a in range(N):
        for b in range(a + 1, N): fh.write(f'{a} {b} {E(a, b)}\n')
    for c in M['clauses']: fh.write(' '.join(map(str, c)) + ' 0\n')
print('wrote', out, 'N', N, 'vars', M['pool'].top, 'clauses', len(M['clauses']))
