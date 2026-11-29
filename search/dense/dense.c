// Dense near-extremal rooted girth-5 graphs with L(r) <= l (root 0), by annealed local search on edges.
// Objective: score = 2m - (l-1)(n-1) after peeling non-root vertices of degree <= (l-1)/2 (MC reduction (P1)).
// Mode e2=1 additionally keeps ecc(r) <= 2.  usage: dense n l iters seed e2 outfile [prem]
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 2
typedef struct { uint64_t w[W]; } bs;
static int n, l, e2; static FILE *dumpf; static bs adj[128];
static inline int has(const bs *b, int i) { return b->w[i >> 6] >> (i & 63) & 1; }
static inline void setb(bs *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline void tog(int u, int v) { adj[u].w[v >> 6] ^= 1ULL << (v & 63); adj[v].w[u >> 6] ^= 1ULL << (u & 63); }
static int found;
static void dfs(int last, bs blocked, int len) {
    if (found) return;
    if (len > l) { found = 1; return; }
    bs nb; for (int k = 0; k < W; k++) nb.w[k] = blocked.w[k] | adj[last].w[k];
    setb(&nb, last);
    for (int k = 0; k < W; k++) { uint64_t c = adj[last].w[k] & ~blocked.w[k];
        while (c) { int y = k * 64 + __builtin_ctzll(c); c &= c - 1; dfs(y, nb, len + 1); if (found) return; } }
}
static int too_long(void) { bs b; memset(&b, 0, sizeof b); setb(&b, 0); found = 0; dfs(0, b, 1); return found; }
static int dist_ok(int u, int v) { // no path of length <= 3 between u, v
    if (has(&adj[u], v)) return 0;
    for (int x = 0; x < n; x++) if (has(&adj[u], x)) { if (has(&adj[x], v)) return 0;
        for (int y = 0; y < n; y++) if (has(&adj[x], y) && has(&adj[y], v)) return 0; }
    return 1;
}
static int dist[128];
static int bfs_ok(void) { int q[128], h = 0, tl = 0; for (int i = 0; i < n; i++) dist[i] = -1; dist[0] = 0; q[tl++] = 0;
    while (h < tl) { int x = q[h++]; for (int y = 0; y < n; y++) if (has(&adj[x], y) && dist[y] < 0) { dist[y] = dist[x] + 1; q[tl++] = y; } }
    if (tl < n) return 0; if (e2) for (int i = 0; i < n; i++) if (dist[i] > 2) return 0; return 1; }
static int score(int *nn) { int alive[128], d[128], thr = (l - 1) / 2, m = 0, cnt = n;
    for (int i = 0; i < n; i++) { alive[i] = 1; d[i] = 0; for (int j = 0; j < n; j++) d[i] += has(&adj[i], j); m += d[i]; }
    m /= 2; int ch = 1;
    while (ch) { ch = 0; for (int i = 1; i < n; i++) if (alive[i] && 2 * d[i] <= l - 1) { alive[i] = 0; ch = 1; cnt--; m -= d[i];
        for (int j = 0; j < n; j++) if (alive[j] && has(&adj[i], j)) d[j]--; } }
    (void)thr; *nn = cnt; return 2 * m - (l - 1) * (cnt - 1); }
int main(int argc, char **argv) {
    n = atoi(argv[1]); l = atoi(argv[2]); long iters = atol(argv[3]); srand(atoi(argv[4])); e2 = atoi(argv[5]);
    double prem = argc > 7 ? atof(argv[7]) : 0.02; if (argc > 8) dumpf = fopen(argv[8], "w");
    // initial tree: e2 -> root with ~sqrt(n) parents; else random recursive tree of depth <= 2 then grow
    int a = 2; while (a * a < n - 1) a++;
    if (e2) { for (int i = 1; i <= a; i++) tog(0, i);
        for (int i = a + 1; i < n; i++) tog(i, 1 + (i - a - 1) % a); }
    else { int dep[128]; dep[0] = 0; int maxd = getenv("MAXD") ? atoi(getenv("MAXD")) : 4;
        for (int i = 1; i < n; i++) { int j; do j = rand() % i; while (dep[j] >= maxd); tog(i, j); dep[i] = dep[j] + 1; } }
    int best = -1000000, bestn = 0;
    for (long it = 0; it < iters; it++) {
        int u = rand() % n, v = rand() % n; if (u == v) continue;
        if (has(&adj[u], v)) { if ((double)rand() / RAND_MAX < prem) { tog(u, v); if (!bfs_ok()) tog(u, v); } continue; }
        if (!dist_ok(u, v)) continue;
        tog(u, v); if (too_long()) { tog(u, v); continue; }
        int nn, sc = score(&nn), mm0 = 0;
        for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) mm0 += has(&adj[y], z);
        if (sc > 0) printf("POSITIVE %d\n", sc);
        if (dumpf && mm0 >= best - 2 && rand() % 20 == 0) { fprintf(dumpf, "G %d %d\n", n, mm0);
            for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) if (has(&adj[y], z)) fprintf(dumpf, "%d %d\n", y, z); }
        if (mm0 > best) { best = mm0; bestn = nn; FILE *f = fopen(argv[6], "w"); int mm = 0;
            for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) mm += has(&adj[y], z);
            fprintf(f, "G %d %d target %d peeled_score %d peeled_n %d\n", n, mm, (l - 1) * (n - 1) / 2, sc, nn);
            for (int y = 0; y < n; y++) for (int z = y + 1; z < n; z++) if (has(&adj[y], z)) fprintf(f, "%d %d\n", y, z); fclose(f);
            if (sc > 0) printf("POSITIVE SCORE %d\n", sc); }
    }
    printf("n %d l %d e2 %d best_m %d target_m %d peeled_n %d\n", n, l, e2, best, (l - 1) * (n - 1) / 2, bestn);
}
