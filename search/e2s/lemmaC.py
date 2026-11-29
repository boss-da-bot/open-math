# Check general Lemma C_l on dumped E2 states with L(r) <= l (root 0, N1 = 1..a).
# Chain (i, x_1..x_t), t = l - 5: induced H-path w u_i x_1 .. x_t, s(w) >= l - 2.
# Blocked j != i: pi(x_m) = q_j (m = 1..t) or u_j ~ x_m (m = 2..t). U = #unblocked.
# Claim U >= 2: S(x_t) - x_{t-1} is inside union of S(x_m), m = -1..t-3 (x_-1 = w, x_0 = u_i).
# Claim U >= 1: at most one vertex of S(x_t) - x_{t-1} lies outside that union.
import sys
l = int(sys.argv[2]); t = l - 5
def states(fn):
    L = open(fn).read().split('\n'); i = 0
    while i < len(L):
        if L[i].startswith('G'):
            _, n, m = L[i].split(); n, m = int(n), int(m)
            E = [tuple(map(int, L[i + 1 + k].split())) for k in range(m)]
            yield n, E; i += m + 1
        else: i += 1
checked = viol = 0
for n, E in states(sys.argv[1]):
    adj = [set() for _ in range(n)]
    for u, v in E: adj[u].add(v); adj[v].add(u)
    N1 = adj[0]; N2 = [y for y in range(n) if y and y not in N1 and adj[y] & N1]
    N2s = set(N2); pi = {y: next(iter(adj[y] & N1)) for y in N2}
    S = {y: adj[y] & N2s for y in N2}
    for w in N2:
        if len(S[w]) < l - 2: continue
        us = sorted(S[w]); q = {u: pi[u] for u in us}
        def ext(path):
            if len(path) == t + 2:
                yield path; return
            for y in S[path[-1]]:
                if y == w or y in path: continue
                if any(y in adj[z] for z in [w] + path[:-1]): continue
                yield from ext(path + [y])
        for ui in us:
            for ch in ext([ui]):
                xs = ch[1:]  # x_1..x_t
                U = 0
                for uj in us:
                    if uj == ui: continue
                    if any(pi[x] == q[uj] for x in xs) or any(x in S[uj] for x in xs[1:]): continue
                    U += 1
                tot = globals().get("tot", 0) + 1; globals()["tot"] = tot
                if U == 0: continue
                xt, xprev = xs[-1], xs[-2]
                seq = [w, ui] + xs  # x_-1, x_0, x_1, ...
                allowed = set().union(*[S[z] for z in seq[:t - 1]])  # x_-1 .. x_{t-3}
                out = [a for a in S[xt] - {xprev} if a not in allowed]
                checked += 1
                if (U >= 2 and out) or (U == 1 and len(out) > 1):
                    viol += 1; print("VIOLATION", U, w, ch, out)
print("l", l, "chains", globals().get("tot", 0), "with U >= 1 checked", checked, "violations", viol)
