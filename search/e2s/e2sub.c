// E2S slack on induced sub-configurations of a given graph rooted at a vertex r with ecc(r) <= 2.
// Keeps r and N1, deletes subsets of N2 by local search, minimizing slack = (L(r)-3)|N2'| - sum_{N2'} s.
// usage: e2sub edges_file root iters seed     (edges file: "n m" then m pairs)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define W 4
typedef struct { uint64_t w[W]; } bs;
static int n; static bs adj[256], alive;
static inline int has(const bs *b, int i) { return b->w[i >> 6] >> (i & 63) & 1; }
static inline void setb(bs *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline void flip(bs *b, int i) { b->w[i >> 6] ^= 1ULL << (i & 63); }
static int best;
static void dfs(int last, bs blocked, int len) {
    if (len > best) best = len;
    bs nb; for (int k = 0; k < W; k++) nb.w[k] = blocked.w[k] | adj[last].w[k];
    setb(&nb, last);
    for (int k = 0; k < W; k++) {
        uint64_t c = adj[last].w[k] & ~blocked.w[k] & alive.w[k];
        while (c) { int y = k * 64 + __builtin_ctzll(c); c &= c - 1; dfs(y, nb, len + 1); }
    }
}
static int r, dist[256];
static int Lr(void) { bs b; memset(&b, 0, sizeof b); setb(&b, r); best = 0; dfs(r, b, 1); return best; }
static int slack(int *Lo, int *Xo, int *bo) {
    int L = Lr(), X = 0, b = 0;
    for (int y = 0; y < n; y++) if (dist[y] == 2 && has(&alive, y)) { b++;
        for (int z = 0; z < n; z++) if (dist[z] == 2 && has(&alive, z) && has(&adj[y], z)) X++; }
    *Lo = L; *Xo = X; *bo = b; return (L - 3) * b - X;
}
int main(int argc, char **argv) {
    FILE *f = fopen(argv[1], "r"); int m; if (fscanf(f, "%d %d", &n, &m) != 2) return 1;
    for (int i = 0; i < m; i++) { int u, v; if (fscanf(f, "%d %d", &u, &v) != 2) return 1; setb(&adj[u], v); setb(&adj[v], u); }
    r = atoi(argv[2]); long iters = atol(argv[3]); srand(atoi(argv[4]));
    for (int y = 0; y < n; y++) { dist[y] = y == r ? 0 : (has(&adj[r], y) ? 1 : 9); setb(&alive, y); }
    for (int y = 0; y < n; y++) if (dist[y] == 9) for (int z = 0; z < n; z++) if (dist[z] == 1 && has(&adj[y], z)) dist[y] = 2;
    for (int y = 0; y < n; y++) if (dist[y] == 9) { printf("ecc(r) > 2\n"); return 1; }
    int L, X, b, cur = slack(&L, &X, &b), bestsl = cur;
    printf("full: L %d |N2| %d X %d slack %d\n", L, b, X, cur); fflush(stdout);
    for (long it = 0; it < iters; it++) {
        int y; do y = rand() % n; while (dist[y] != 2);
        flip(&alive, y);
        int s2 = slack(&L, &X, &b);
        if (s2 <= cur || rand() % 10 == 0) { cur = s2;
            if (s2 < bestsl) { bestsl = s2; printf("it %ld L %d |N2| %d X %d slack %d\n", it, L, b, X, s2); fflush(stdout);
                if (s2 < 0) { printf("COUNTEREXAMPLE (alive N2 set):"); for (int z = 0; z < n; z++) if (dist[z] == 2 && has(&alive, z)) printf(" %d", z); printf("\n"); return 0; } } }
        else flip(&alive, y);
    }
    printf("best slack %d\n", bestsl);
}
