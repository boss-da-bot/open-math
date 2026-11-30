"""Print the S8 status table (verified vs solver-only) and splice it into README.md between STATUS markers."""
import os, re, glob
def ver(*fs):
    return any(os.path.exists(f) and re.search(r'^.?s VERIFIED', open(f, errors='ignore').read(), re.M) for f in fs)
def unsat(f):
    return os.path.exists(f) and re.search(r'^UNSAT', open(f, errors='ignore').read(), re.M)
def mono(v):
    if ver(f'chk_s8_{v}.log', f'blk/chk_s8_{v}.txt'): return 'drat-trim VERIFIED'
    f = f'chk_s8_{v}.lrat.log'
    if os.path.exists(f) and re.search(r'^c VERIFIED', open(f, errors='ignore').read(), re.M): return 'lrat-check VERIFIED (CaDiCaL LRAT)'
    return ''
def mono_unsat(v): return any(unsat(f) for f in glob.glob(f'runC_s8_{v}*.log') + glob.glob(f'run*_s8_{v}.log')) or os.path.exists(f'chk_s8_{v}.log') and 'UNSATISFIABLE' in open(f'chk_s8_{v}.log', errors='ignore').read()
L0 = open('split/L0_leaves.txt').read().split()
L0v = sum(ver(f'split/spec_{n}.chk', f'split/spec_{n}.chkc') for n in L0)
L0u = sum(bool(unsat(f'split/spec_{n}.log')) for n in L0)
L4 = [l[:-4] for l in glob.glob('split/spec_u1s_*.log') if unsat(l) and not l.endswith('6_p6_dq.log')]
L4v = sum(ver(b + '.chk') for b in L4)
rows = [
 ('L0', 'N4 empty', 'split: 60 cases (gen_n4t), 7 refined (gen_n4u); 96 leaves', f'{L0u}/96 UNSAT', f'{L0v}/96 drat-trim VERIFIED'),
 ('L1', 'no N3 vertex with u >= 4', 'spec_s8_u4x (a4x: degree-4 subcase)', 'UNSAT', mono('u4x') or 'pending'),
 ('L2', 'no N3 vertex, u = 3, deg >= 5', 'spec_s8_u3x (b5x: degree-5 subcase, subsumed)', 'UNSAT (CaDiCaL on rebuilt CNF)', mono('u3x') or 'proof check running'),
 ('L3', 'no N3 vertex, u = 2, deg >= 6', 'spec_s8_u2y', 'UNSAT (CaDiCaL on rebuilt CNF)', mono('u2y') or 'proof check running'),
 ('L4', 'no N3 vertex, u = 1, deg >= 7', f'split: {len(L4)} cases (gen_u1split; 6_p6 via deeper 6_p6_d)', f'{len(L4)}/30 UNSAT', f'{L4v}/30 drat-trim VERIFIED'),
]
t = ['| lemma | statement | instance | solver | proof check |', '|---|---|---|---|---|']
t += ['| ' + ' | '.join(r) + ' |' for r in rows]
done = L0v == 96 and L4v == 30 and all(mono(v) for v in ('u4x', 'u3x', 'u2y'))
t += ['', 'S8 (G5 for avgdeg <= 8), given s8_reduction.md: ' + ('ALL LEMMAS proof-checked (drat-trim / lrat-check VERIFIED).' if done else 'not yet fully certified (solver-only rows above are not proofs yet).')]
block = '<!-- STATUS -->\n## S8 status: verified vs solver-only (auto: status.py)\n\n' + '\n'.join(t) + '\n<!-- /STATUS -->\n'
s = open('README.md').read()
s = re.sub(r'<!-- STATUS -->.*?<!-- /STATUS -->\n', lambda m: block, s, flags=re.S) if '<!-- STATUS -->' in s else s.replace('## Round "grind 8"', block + '\n## Round "grind 8"', 1)
open('README.md', 'w').write(s); print('\n'.join(t))
