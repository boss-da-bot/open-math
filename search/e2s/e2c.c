// Strong form E2S(l): rooted girth-5 graph, ecc(r) <= 2, L(r) <= l  =>  sum_{N2} s <= (l-3)|N2|.
// Random local search: root 0, a parents, t children each; add/remove H edges keeping girth 5 and L(r) <= l.
// Score of the best induced sub-configuration: peel N2 vertices with 2s <= l-3 (never lowers the score),
// then score = 2e(H') - (l-3)|N2'|. Positive score = counterexample.  usage: e2s a t l iters seed [dumpfile: every 5th accepted state] [hubs: first child of the first hubs parents gets half the proposals]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 2
typedef struct { uint64_t w[W]; } bs;
static int n, a, t, l; static bs adj[128]; static int par[128];
static inline int has(const bs *b, int i) { return b->w[i >> 6] >> (i & 63) & 1; }
static inline void setb(bs *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline void tog(int u, int v) { adj[u].w[v >> 6] ^= 1ULL << (v & 63); adj[v].w[u >> 6] ^= 1ULL << (u & 63); }
static int found;
static void dfs(int last, bs blocked, int len) {
    if (found) return;
    if (len > l) { found = 1; return; }
    bs nb; for (int k = 0; k < W; k++) nb.w[k] = blocked.w[k] | adj[last].w[k];
    setb(&nb, last);
    for (int k = 0; k < W; k++) {
        uint64_t c = adj[last].w[k] & ~blocked.w[k];
        while (c) { int y = k * 64 + __builtin_ctzll(c); c &= c - 1; dfs(y, nb, len + 1); if (found) return; }
    }
}
static int too_long(void) { bs b; memset(&b, 0, sizeof b); setb(&b, 0); found = 0; dfs(0, b, 1); return found; }
static int dist_ok(int u, int v) {
    if (has(&adj[u], v)) return 0;
    bs b2; memset(&b2, 0, sizeof b2);
    for (int x = 0; x < n; x++) if (has(&adj[u], x)) { if (has(&adj[x], v)) return 0; for (int k = 0; k < W; k++) b2.w[k] |= adj[x].w[k]; }
    for (int x = 0; x < n; x++) if (has(&b2, x) && has(&adj[x], v)) return 0;
    return 1;
}
static int score(int *nb_out) {
    int first = a + 1, alive[128], s[128], k = l - 3;
    for (int y = first; y < n; y++) { alive[y] = 1; s[y] = 0; for (int z = first; z < n; z++) if (has(&adj[y], z)) s[y]++; }
    int changed = 1;
    while (changed) { changed = 0;
        for (int y = first; y < n; y++) if (alive[y] && (getenv("SMIN") ? s[y] < atoi(getenv("SMIN")) : 2 * s[y] <= k)) { alive[y] = 0; changed = 1;
            for (int z = first; z < n; z++) if (alive[z] && has(&adj[y], z)) s[z]--; } }
    int X = 0, b = 0; for (int y = first; y < n; y++) if (alive[y]) { X += s[y]; b++; }
    *nb_out = b; return X - k * b;
}
static FILE *dump; static long ndump; static int hubs;
int main(int argc, char **argv) {
    if (argc > 6) dump = fopen(argv[6], "w");
    if (argc > 7) hubs = atoi(argv[7]);
    a = atoi(argv[1]); t = atoi(argv[2]); l = atoi(argv[3]); long iters = atol(argv[4]); srand(atoi(argv[5]));
    n = 1 + a + a * t; if (n > 64 * W) { printf("n too big\n"); return 1; }
    for (int p = 1; p <= a; p++) tog(0, p);
    int id = a + 1; for (int p = 1; p <= a; p++) for (int j = 0; j < t; j++) { tog(p, id); par[id] = p; id++; }
    int first = a + 1, best = -1000000;
    for (long it = 0; it < iters; it++) {
        int u = first + rand() % (n - first), v = first + rand() % (n - first);
        if (hubs && rand() % 2) u = first + t * (rand() % hubs);
        if (u == v || par[u] == par[v]) continue;
        if (has(&adj[u], v)) { int hu = hubs && ((u - first) % t == 0) && (u - first) / t < hubs, hv = hubs && ((v - first) % t == 0) && (v - first) / t < hubs;
            if (!hu && !hv && rand() % 5 == 0) tog(u, v); continue; }
        if (!dist_ok(u, v)) continue;
        tog(u, v);
        if (too_long()) { tog(u, v); continue; }
        if (dump && (++ndump % 5) == 0) { int mm = 0; for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) if (has(&adj[y], z)) mm++;
            fprintf(dump, "G %d %d\n", n, mm); for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) if (has(&adj[y], z)) fprintf(dump, "%d %d\n", y, z); }
        int b, sc = score(&b);
        if (b == 0) { int X = 0; for (int y = first; y < n; y++) for (int z = first; z < n; z++) if (has(&adj[y], z)) X++;
            sc = X - (l - 3) * (n - first) - 100000; }
        if (sc > best) { best = sc; printf("it %ld score %d (peeled |N2| %d; -100000 offset = nothing survives peeling)\n", it, sc, b); fflush(stdout);
            if (sc > 0) { printf("COUNTEREXAMPLE\n");
                for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) if (has(&adj[y], z)) printf("%d %d\n", y, z);
                return 0; } }
    }
    printf("best %d\n", best);
}
