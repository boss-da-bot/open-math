// pathprop: CaDiCaL + IPASIR-UP propagator for the locsat models (see locprop.py, same semantics).
// usage: pathprop model_file blk_out [seconds]
// Adds, on partial assignments, (a) a C4 of true edges, (b) an induced path from h on LH vertices, (c) an induced
// path on LP vertices, where "induced" means path edges true and all chords at path distance >= 4 false
// (distance 2/3 chords are excluded by girth). Logs each clause as a C/P line with vertex names.
#include "cadical.hpp"
#include <cstdio>
#include <cstdlib>
#include <ctime>
#include <cstdint>
#include <cstring>
#include <vector>
#include <string>
#include <fstream>
#include <utility>
using namespace std;
#include <algorithm>
#ifndef MAXN_
#define MAXN_ 256
#endif
static const int MAXN = MAXN_;
// portable fixed-size bitset (libc++ on macOS has no _Find_first/_Find_next)
struct B {
  static const int W = (MAXN + 63) / 64; uint64_t w[W];
  B() { memset(w, 0, sizeof w); }
  B(int) { memset(w, 0, sizeof w); }
  void set(int i) { w[i >> 6] |= 1ULL << (i & 63); }
  void reset(int i) { w[i >> 6] &= ~(1ULL << (i & 63)); }
  void reset() { memset(w, 0, sizeof w); }
  bool any() const { for (int i = 0; i < W; i++) if (w[i]) return true; return false; }
  bool none() const { return !any(); }
  B operator&(const B &o) const { B r; for (int i = 0; i < W; i++) r.w[i] = w[i] & o.w[i]; return r; }
  B operator~() const { B r; for (int i = 0; i < W; i++) r.w[i] = ~w[i]; return r; }
  bool operator==(const B &o) const { return memcmp(w, o.w, sizeof w) == 0; }
  bool operator!=(const B &o) const { return !(*this == o); }
  int _Find_next(int i) const {   // first set bit > i, or MAXN
    i++; if (i >= MAXN) return MAXN;
    int k = i >> 6; uint64_t x = w[k] & (~0ULL << (i & 63));
    while (true) { if (x) { int r = (k << 6) + __builtin_ctzll(x); return r < MAXN ? r : MAXN; }
      if (++k >= W) return MAXN; x = w[k]; }
  }
  int _Find_first() const { return (w[0] & 1ULL) ? 0 : _Find_next(0); }
};
static int N, LP, LH, H, NV, NC;
static vector<string> names;
static vector<vector<int>> ev;           // ev[a][b] = var
static vector<pair<int,int>> vend;       // var -> (a,b) or (-1,-1)
static vector<char> never;               // var statically false
struct Prop : CaDiCaL::ExternalPropagator {
  vector<signed char> val;               // var -> -1 unassigned, 0 false, 1 true
  vector<B> T, F;                        // adjacency of true edges / false-or-never edges
  vector<int> trail; vector<size_t> lim;
  bool dirty = false; vector<int> clause; size_t cpos = 0; bool have = false;
  FILE *fo; long nadd = 0, nsearch = 0; double t0;
  Prop(FILE *f) : fo(f) {
    val.assign(NV + 1, -1); T.assign(N, 0); F.assign(N, 0);
    for (int a = 0; a < N; a++) for (int b = 0; b < N; b++) if (a != b && never[ev[a][b]]) F[a].set(b);
    t0 = clock() / (double) CLOCKS_PER_SEC;
  }
  void set(int v, int x) {
    val[v] = x; auto [a, b] = vend[v]; if (a < 0) return;
    if (x == 1) { T[a].set(b); T[b].set(a); }
    else if (!never[v]) { F[a].set(b); F[b].set(a); }
  }
  void unset(int v) {
    int x = val[v]; val[v] = -1; auto [a, b] = vend[v]; if (a < 0) return;
    if (x == 1) { T[a].reset(b); T[b].reset(a); }
    else if (x == 0 && !never[v]) { F[a].reset(b); F[b].reset(a); }
  }
  void notify_assignment(const vector<int> &lits) override {
    for (int l : lits) { int v = abs(l); if (v > NV || vend[v].first < 0) continue; if (val[v] != -1) continue;
      set(v, l > 0); trail.push_back(v); dirty = true; }
  }
  void notify_new_decision_level() override { lim.push_back(trail.size()); }
  void notify_backtrack(size_t nl) override {
    if (nl >= lim.size()) return;
    size_t k = lim[nl]; while (trail.size() > k) { unset(trail.back()); trail.pop_back(); }
    lim.resize(nl); have = false; dirty = true;
  }
  int path[64]; B pre[64];
  bool rec(int k, int L) {
    if (k == L) return true;
    int last = path[k - 1];
    B cand = T[last] & ~pre[k - 1];
    B need; if (k >= 4) need = pre[k - 4];   // path[0..k-4] must be false-adjacent to w
    for (int w = cand._Find_first(); w < MAXN; w = cand._Find_next(w)) {
      if (k >= 4 && (F[w] & need) != need) continue;
      path[k] = w; pre[k] = pre[k - 1]; pre[k].set(w);
      if (rec(k + 1, L)) return true;
    }
    return false;
  }
  bool findpath(int L, int start) {
    for (int s = 0; s < N; s++) {
      if (start >= 0 && s != start) continue;
      if (T[s].none()) continue;
      path[0] = s; pre[0].reset(); pre[0].set(s);
      if (rec(1, L)) return true;
    }
    return false;
  }
  bool search() {
    nsearch++;
    // C3 (lazy triangles; the model may omit the eager triangle clauses)
    for (int a = 0; a < N; a++) for (int b = T[a]._Find_next(a); b < MAXN; b = T[a]._Find_next(b)) {
      B d = T[a] & T[b];
      if (d.any()) { int c = d._Find_first(); clause.clear();
        clause.push_back(-ev[a][b]); clause.push_back(-ev[b][c]); clause.push_back(-ev[a][c]);
        fprintf(fo, "T %s %s %s\n", names[a].c_str(), names[b].c_str(), names[c].c_str());
        return true; } }
    // C4
    for (int a = 0; a < N; a++) for (int b = T[a]._Find_first(); b < MAXN; b = T[a]._Find_next(b))
      for (int c = T[b]._Find_first(); c < MAXN; c = T[b]._Find_next(c))
      if (c != a) { B d = T[c] & T[a]; d.reset(b); if (d.any()) {
        int dd = d._Find_first();
        int q[4] = {a, b, c, dd}; clause.clear();
        for (int i = 0; i < 4; i++) clause.push_back(-ev[q[i]][q[(i + 1) % 4]]);
        fprintf(fo, "C %s %s %s %s\n", names[a].c_str(), names[b].c_str(), names[c].c_str(), names[dd].c_str());
        return true; } }
    int L = 0;
    if (findpath(LH, H)) L = LH; else if (findpath(LP, -1)) L = LP;
    if (!L) return false;
    clause.clear();
    for (int i = 0; i + 1 < L; i++) clause.push_back(-ev[path[i]][path[i + 1]]);
    for (int i = 0; i < L; i++) for (int j = i + 4; j < L; j++) { int v = ev[path[i]][path[j]]; if (!never[v]) clause.push_back(v); }
    fprintf(fo, "P"); for (int i = 0; i < L; i++) fprintf(fo, " %s", names[path[i]].c_str()); fprintf(fo, "\n");
    return true;
  }
  bool cb_check_found_model(const vector<int> &model) override {
    if (have) return false;
    if (search()) { have = true; cpos = 0; return false; }
    return true;
  }
  bool cb_has_external_clause(bool &forgettable) override {
    forgettable = false;
    if (have) return true;
    if (!dirty) return false;
    dirty = false;
    if (search()) { have = true; cpos = 0; return true; }
    return false;
  }
  int cb_add_external_clause_lit() override {
    if (cpos < clause.size()) return clause[cpos++];
    have = false; nadd++;
    if (nadd % 5000 == 0) { fflush(fo); fprintf(stderr, "external %ld searches %ld %.1fs\n", nadd, nsearch, clock() / (double) CLOCKS_PER_SEC - t0); }
    return 0;
  }
};
int main(int argc, char **argv) {
  ifstream in(argv[1]);
  in >> N >> LP >> LH >> H >> NV >> NC;
  if (N > MAXN) { fprintf(stderr, "N > MAXN\n"); return 1; }
  names.resize(N); for (auto &s : names) in >> s;
  ev.assign(N, vector<int>(N, 0)); vend.assign(NV + 1, {-1, -1});
  for (int i = 0; i < N * (N - 1) / 2; i++) { int a, b, v; in >> a >> b >> v; ev[a][b] = ev[b][a] = v; vend[v] = {a, b}; }
  never.assign(NV + 1, 0);
  CaDiCaL::Solver S;
  vector<int> c; long nc = 0;
  for (int x; in >> x;) { if (x == 0) { if (c.size() == 1 && c[0] < 0 && vend[-c[0]].first >= 0) never[-c[0]] = 1;
      for (int l : c) S.add(l); S.add(0); c.clear(); nc++; } else c.push_back(x); }
  fprintf(stderr, "N %d vars %d clauses %ld\n", N, NV, nc);
  FILE *fo = fopen(argv[2], "a");
  Prop P(fo);
  S.connect_external_propagator(&P);
  for (int v = 1; v <= NV; v++) if (vend[v].first >= 0) S.add_observed_var(v);
  int r = S.solve();
  fflush(fo); fclose(fo);
  printf("%s external %ld searches %ld\n", r == 10 ? "SAT" : r == 20 ? "UNSAT" : "UNKNOWN", P.nadd, P.nsearch);
  if (r == 10) {
    FILE *fs = fopen((string(argv[2]) + ".sat").c_str(), "w");
    for (int a = 0; a < N; a++) { fprintf(fs, "%s", names[a].c_str());
      for (int b = 0; b < N; b++) if (b != a && S.val(ev[a][b]) > 0) fprintf(fs, " %s", names[b].c_str()); fprintf(fs, "\n"); }
    fclose(fs);
  }
  return 0;
}
