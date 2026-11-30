"""Append candidate labelled symmetries to an E2 SB spec; keep only those export_model.py accepts (the checker
re-verifies them literally). usage: python3 opt/e2/addsym.py opt/e2/spec_X_sb.py"""
import sys, subprocess, re
f = sys.argv[1]; src = open(f).read()
sp = {}; exec(src, sp); L = sp['LABELLED']
cand = []
us = sorted([v for v in L if re.fullmatch(r'u\d+', v)], key=lambda v: int(v[1:]))
for a, b in zip(us, us[1:]):
    i, j = a[1:], b[1:]
    g = {a: b, b: a, f'q{i}': f'q{j}', f'q{j}': f'q{i}'}
    for v in L:
        if re.fullmatch(rf'v{i}\d', v): g[v] = f'v{j}{v[-1]}'
        if re.fullmatch(rf'v{j}\d', v): g[v] = f'v{i}{v[-1]}'
    cand.append(g)
for v in L:
    m = re.fullmatch(r'v(\d)(\d)', v)
    if m and f'v{m[1]}{int(m[2]) + 1}' in L: w = f'v{m[1]}{int(m[2]) + 1}'; cand.append({v: w, w: v})
zs = [v for v in L if re.fullmatch(r'z\d+', v)]
cand += [{a: b, b: a} for a, b in zip(zs, zs[1:])]
if {'p1', 'p2', 'w1', 'w2'} <= set(L): cand.append({'p1': 'p2', 'p2': 'p1', 'w1': 'w2', 'w2': 'w1'})
test = src + f'\nSYMGEN = {cand!r}\n'
open('/tmp/addsym_test.py', 'w').write(test)
out = subprocess.run(['python3', 'export_model.py', '/tmp/addsym_test.py'], capture_output=True, text=True,
                     env={'MODEL_OUT': '/tmp/addsym_test.model', 'PATH': '/usr/bin:/bin'}).stdout
bad = set(int(m) for m in re.findall(r'SYMGEN (\d+) rejected', out))
good = [g for i, g in enumerate(cand) if i not in bad]
open(f, 'w').write(src + '\n# labelled symmetries accepted by export_model.py (re-verified literally by check_loc2.py)\nSYMGEN = '
                    + repr(good) + '\n')
print(f, 'candidates', len(cand), 'accepted', len(good))
