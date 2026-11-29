// Random search for E2 instances (root r, ecc 2, girth 5) with L(r) <= l maximizing 2m - (l-1)(n-1).
// usage: e2sa a t l iters seed     (n = 1 + a + a*t <= 64)
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
typedef uint64_t u64;
int n, a, t, l; u64 adj[64]; int par[64];
static int found;
static void dfs(int last, u64 blocked, int len) {
    if (found) return;
    if (len > l) { found = 1; return; }
    u64 c = adj[last] & ~blocked;
    u64 nb = blocked | adj[last] | (1ULL << last);
    while (c) { int y = __builtin_ctzll(c); c &= c - 1; dfs(y, nb, len + 1); if (found) return; }
}
static int Ltoo_long(void) { found = 0; dfs(0, 1ULL, 1); return found; }
static int dist_ok(int u, int v) { // dist(u,v) >= 4
    u64 b1 = adj[u], b2 = 0, b3 = 0, x;
    if (b1 >> v & 1) return 0;
    x = b1; while (x) { int y = __builtin_ctzll(x); x &= x - 1; b2 |= adj[y]; }
    if (b2 >> v & 1) return 0;
    x = b2; while (x) { int y = __builtin_ctzll(x); x &= x - 1; b3 |= adj[y]; }
    return !(b3 >> v & 1);
}
static void tog(int u, int v) { adj[u] ^= 1ULL << v; adj[v] ^= 1ULL << u; }
int main(int argc, char **argv) {
    a = atoi(argv[1]); t = atoi(argv[2]); l = atoi(argv[3]); long iters = atol(argv[4]); srand(atoi(argv[5]));
    n = 1 + a + a * t; if (n > 64) { printf("n too big\n"); return 1; }
    for (int p = 1; p <= a; p++) tog(0, p);
    int id = a + 1; for (int p = 1; p <= a; p++) for (int j = 0; j < t; j++) { tog(p, id); par[id] = p; id++; }
    int first = a + 1, m = a + a * t, best = -1000000;
    for (long it = 0; it < iters; it++) {
        int u = first + rand() % (n - first), v = first + rand() % (n - first);
        if (u == v || par[u] == par[v]) continue;
        if (adj[u] >> v & 1) { if (rand() % 4 == 0) { tog(u, v); m--; } continue; }
        if (!dist_ok(u, v)) continue;
        tog(u, v);
        if (Ltoo_long()) { tog(u, v); continue; }
        m++;
        int score = 2 * m - (l - 1) * (n - 1);
        if (score > best) {
            best = score; int mins = 99, maxs = 0;
            for (int y = first; y < n; y++) { int s = __builtin_popcountll(adj[y]) - 1; if (s < mins) mins = s; if (s > maxs) maxs = s; }
            printf("it %ld m %d 2m-(l-1)(n-1) = %d  s in [%d,%d]\n", it, m, score, mins, maxs); fflush(stdout);
            if (score > 0) { printf("COUNTEREXAMPLE\n"); for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) if (adj[y] >> z & 1) printf("%d %d\n", y, z); return 0; }
        }
    }
    printf("best %d\n", best);
}
