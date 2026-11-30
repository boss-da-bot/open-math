"""Coverage audit for L0: every n4t case (60 = 6 w-multisets x 10 v-multisets) is pathprop UNSAT, or every case of
its gen_n4u refinement is pathprop UNSAT. Also reports certificate status (split/*.chk)."""
import itertools, glob, os, re, subprocess
def unsat(n): 
    p = f'split/spec_{n}.log'
    return os.path.exists(p) and open(p).read().lstrip().startswith('UNSAT') or any(l.startswith('UNSAT') for l in open(p)) if os.path.exists(p) else False
def verified(n):
    ps = [f'split/spec_{n}.chk', f'split/spec_{n}.chkc']   # .chk: Glucose DRUP path, .chkc: CaDiCaL DRAT path
    return any(os.path.exists(p) and any(re.match(r'^.?s VERIFIED', l) for l in open(p, errors='ignore')) for p in ps)
def parts(n, mx=None):
    mx = mx or n
    if n == 0: yield []; return
    for k in range(min(n, mx), 0, -1):
        for p in parts(n - k, k): yield [k] + p
rows = []; ok_all = True; leaves = []
for wc in itertools.combinations_with_replacement((2, 3, 4), 2):
    for vc in itertools.combinations_with_replacement((3, 4, 5), 3):
        n = 'n4t_' + ''.join(map(str, wc)) + '_' + ''.join(map(str, vc))
        if unsat(n): rows.append((n, 'direct')); leaves.append(n); continue
        m = vc.count(3)
        subs = [n.replace('n4t', 'n4u') + '_' + ''.join(map(str, P)) + ('p' + str(pb) if pb else 'n')
                for P in parts(m) for pb in [None] + sorted(set(P), reverse=True)] if m else []
        if subs and all(unsat(s) for s in subs): rows.append((n, f'refined {len(subs)}')); leaves += subs
        else: rows.append((n, 'OPEN')); ok_all = False
print('cases', len(rows), 'open', sum(r[1] == 'OPEN' for r in rows))
for r in rows:
    if r[1] != 'direct': print(*r)
print('leaf cases', len(leaves), 'verified', sum(verified(l) for l in leaves))
print('L0 pathprop-closed:', ok_all)
assert sorted(leaves) == sorted(open('split/L0_leaves.txt').read().split()), 'leaf list mismatch'
print('leaf list matches split/L0_leaves.txt')
