// Local-(H4) search: rooted girth-5 graphs with L(r) <= 7 and ecc(r) <= 3 containing a vertex y at depth 3 such that
// every non-root vertex within distance R of y has degree >= 4.  Annealing on edges; objective
//   max over depth-3 y of [ 1000 * ok(y) + 10*|U(y)| + |S(y)| - (#deficient vertices within distance R of y) ].
// Prints the best (|U|,|S|) found with ok = 1.  usage: n3loc n R iters seed T
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#define W 2
typedef struct { uint64_t w[W]; } bs;
static int n, R, LL = 7; static bs adj[128];
static inline int has(const bs *b, int i) { return b->w[i >> 6] >> (i & 63) & 1; }
static inline void setb(bs *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline void tog(int u, int v) { adj[u].w[v >> 6] ^= 1ULL << (v & 63); adj[v].w[u >> 6] ^= 1ULL << (u & 63); }
static int found;
static void dfs(int last, bs blocked, int len) {
    if (found) return; if (len > LL) { found = 1; return; }
    bs nb; for (int k = 0; k < W; k++) nb.w[k] = blocked.w[k] | adj[last].w[k]; setb(&nb, last);
    for (int k = 0; k < W; k++) { uint64_t c = adj[last].w[k] & ~blocked.w[k];
        while (c) { int y = k * 64 + __builtin_ctzll(c); c &= c - 1; dfs(y, nb, len + 1); if (found) return; } } }
static int too_long(void) { bs b; memset(&b, 0, sizeof b); setb(&b, 0); found = 0; dfs(0, b, 1); return found; }
static int dist_ok(int u, int v) { if (has(&adj[u], v)) return 0;
    for (int x = 0; x < n; x++) if (has(&adj[u], x)) { if (has(&adj[x], v)) return 0;
        for (int y = 0; y < n; y++) if (has(&adj[x], y) && has(&adj[y], v)) return 0; } return 1; }
static int dep[128], deg[128];
static int bfs(int s, int *d) { int q[128], h = 0, t = 0; for (int i = 0; i < n; i++) d[i] = -1; d[s] = 0; q[t++] = s;
    while (h < t) { int x = q[h++]; for (int y = 0; y < n; y++) if (has(&adj[x], y) && d[y] < 0) { d[y] = d[x] + 1; q[t++] = y; } } return t; }
static int bU, bS, minbad = 1000;
static double objective(void) {
    if (bfs(0, dep) < n) return -1e9; for (int i = 0; i < n; i++) if (dep[i] > (getenv("ECC") ? atoi(getenv("ECC")) : 3)) return -1e9;
    for (int i = 0; i < n; i++) { deg[i] = 0; for (int j = 0; j < n; j++) deg[i] += has(&adj[i], j); }
    double best = -1e9; int d2[128];
    for (int y = 1; y < n; y++) if (dep[y] == (getenv("YD") ? atoi(getenv("YD")) : 3)) { bfs(y, d2); int bad = 0, U = 0, S = 0;
        for (int v = 1; v < n; v++) if (d2[v] >= 0 && d2[v] <= R && deg[v] < 4) bad += 4 - deg[v];
        for (int v = 0; v < n; v++) if (has(&adj[y], v)) { if (dep[v] == 2) U++; else if (dep[v] == 3) S++; }
        if (bad < minbad) minbad = bad; double sc = 1000.0 * (bad == 0) + 10 * U + S - (getenv("BW") ? atof(getenv("BW")) : 5) * bad;
        if (sc > best) { best = sc; if (bad == 0) { bU = U; bS = S; } else { bU = -1; bS = -1; } } }
    return best; }
int main(int argc, char **argv) {
    n = atoi(argv[1]); R = atoi(argv[2]); if (getenv("LL")) LL = atoi(getenv("LL")); long iters = atol(argv[3]); srand(atoi(argv[4])); double T = atof(argv[5]);
    int dd[128]; dd[0] = 0; for (int i = 1; i < n; i++) { int j; do j = rand() % i; while (dd[j] >= (getenv("ECC") ? atoi(getenv("ECC")) : 3)); tog(i, j); dd[i] = dd[j] + 1; }
    double cur = objective(), best = cur; int seen[16][16]; memset(seen, 0, sizeof seen);
    for (long it = 0; it < iters; it++) {
        int u = rand() % n, v = rand() % n; if (u == v) continue;
        int add = !has(&adj[u], v);
        if (add && !dist_ok(u, v)) continue;
        tog(u, v);
        if (add && too_long()) { tog(u, v); continue; }
        double nw = objective();
        if (nw >= cur || exp((nw - cur) / T) > (double)rand() / RAND_MAX) { cur = nw;
            if (bU >= 0 && bU < 16 && bS < 16 && cur >= 1000) seen[bU][bS] = 1;
            if (cur > best) { best = cur; } }
        else tog(u, v);
    }
    printf("minbad %d n %d R %d best %.0f; ok (|U|,|S|) seen:", minbad, n, R, best);
    for (int a = 0; a < 16; a++) for (int b = 0; b < 16; b++) if (seen[a][b]) printf(" (%d,%d)", a, b);
    printf("\n");
}
