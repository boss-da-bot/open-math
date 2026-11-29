# Referee report: Theorem S7 (G5 for average degree <= 7)

Date: 2026-11-29, 13:30-14:00 CET. Same standards as search/rgplus/REVIEW.md. Read-only on the author's files.
No Gemini calls.
Scope: s7_proof.md and README.md (commits de8df3c, 5e87e8d, 292618c, 4f019e9, b398aed); n3sat2.py, check_n3.py,
cert_main.json.gz (the certificate S7 rests on); spec_s7_n4.py / cert_s7_n4.json.gz (supplementary).
Later commits ef1d727, 148872a, e77e754 do not touch s7_proof.md, n3sat2.py, check_n3.py or cert_main.json.gz.
The "unsound sibling labelling" fixed in e77e754 concerns the spec_s7_u* / spec_s8_u* files only. S7 does not use them.

## Verdict
CORRECT, conditional on its paper inputs. It has no gaps that need fixing and nothing in it is wrong. The certificate
re-checked with my own encoding, a different SAT solver and drat-trim built from source: s VERIFIED.

What S7 actually proves (slightly more than its headline): every graph of girth >= 5 with 2m > 6n has an induced
path on 9 vertices. With RG+(<= 6) this gives G5 for every average degree <= 7. It also gives WOWII 133 for
radius-2 triangle-free C4-free graphs with average degree in (6, 7], with no condition on the centre's degree.
Pass to the 2-core if there are leaves: its average degree is still > 6, so it has a P9.

Paper inputs (not in Lean). I refereed them CORRECT in search/rgplus/REVIEW.md. Note that this is the same
reviewer, so they have had one independent reading, not two:
- k4_n4.md Theorem N4 (N4 empty) and "every N3 vertex has degree 4", under (H4); with rgplus7_partial.md (D1), (D2).
- E2-RG+(7) (e2_rgplus7_proof.md).

## 1. Minimal-counterexample reduction (s7_proof.md sections 1-2)
| step | verdict | notes |
|---|---|---|
| Setting: girth >= 5, 2m > 6n, no induced P9, n minimal | CORRECT | the class needs no connectivity or degree hypothesis |
| (M0) connected | CORRECT | some component has 2m_C > 6n_C |
| (M1) delta >= 4 | CORRECT | 2(m - deg v) > 6(n - 1) when deg v <= 3; G - v stays in the class |
| (M3) deg h >= 7 => L(h) <= 7 | CORRECT | the >= 6 other neighbours of h are off the path (no chords to h); v2 sees none of them (triangle), nor does v3 (C4), and each of v4..v8 sees <= 1 (C4 through h); 5 < 6. A vertex of degree >= 7 exists since max deg >= avg > 6 |
| (G, h) satisfies (H4) | CORRECT | girth, connected, non-root degree >= 4, L(h) <= 7. (H4) is exactly what Theorem N4 and "N3 degree 4" assume, including (D1), (D2) for ecc <= 4 |
| 2m = 2e(B) + sum_{N3} (4 + u(t)) | CORRECT | the edges outside B are N2-N3 (sum u) and N3-N3 (sum w / 2), and u + w = 4 |
| leaf trimming of G[B], then E2-RG+(7) | CORRECT | a leaf lies on no shortest path, so ecc(h) <= 2 survives; each deletion lowers 2e by 2 and the bound by 6; G[B] is connected, and L_{G[B]}(h) <= L(h) |
| all u(t) <= 2 => 2m <= 6(n - 1) | CORRECT | n = |B| + |N3| because N4 is empty |
| hence some t with x1, x2, x3 in N2 and a 4th neighbour f (N2 or N3) | CORRECT | t has exactly these 4 neighbours |
| (README / de8df3c variant: N3 forest via (M2), then a leaf t of the forest) | CORRECT | e_inc(C) <= 3|C| for a cycle of degree-4 vertices. s7_proof.md's layer count makes this step unnecessary; both routes are valid |

## 2. The local configuration and its encoding (s7_proof.md section 3, n3sat2.py, check_n3.py)
Construction re-checked:
- The p_i are distinct (C4 p x_i t x_j). Each p_i has >= 2 further children s_i1, s_i2, all in N2.
- The 15 labelled vertices are distinct. Every coincidence closes a C3 or C4 or breaks layers; I re-checked
  s_ij = x_k, s_ij = f, s_ij = s_kl, and f in {h, p_i}.
- Slot counts 2 / 3 / 3 suffice: x_i already has p_i and t, s_ij has p_i, f has t.

Clause-by-clause comparison of the CNF with the induced subgraph H on the chosen vertices:
| clause family | true in H? | complete? |
|---|---|---|
| fixed edges h p_i, p_i x_i, p_i s_ij, t x_i, t f | yes | |
| t adjacent to nothing else | yes (deg_G t = 4 and all 4 neighbours are in H) | |
| h not adjacent to x_i, f, t | yes (layers; f is in N2 or N3) | h - s_ij is excluded by the triangle clause anyway |
| slot inactive => no edges; active => adjacent to owner | yes | |
| slots used in order (symmetry breaking) | yes: the construction records slots in order, so the used slots form a prefix | valid, and the only symmetry breaking in the main certificate |
| no C3, no C4 on any vertex triple / quadruple | yes (H is an induced subgraph of a girth-5 graph) | |
| deg >= 4 for x_i, s_ij, f, t | yes: each owner ends with 4 chosen neighbours | |
| path clauses: "this 8-sequence from h / 9-sequence is not an induced path" | yes: H is induced in G, G has no P9, and L(h) <= 7 | each of the 87,859 is re-validated (distinct vertices, length 8 starting at h, or length 9) |

Things the encoding deliberately leaves free, which is sound because it only weakens the model:
- p_i's further edges are free.
- Slot to slot and slot to labelled edges are free. In particular h may be adjacent to a slot of f, and this is
  needed: if f is in N2, its parent can be chosen as a slot. I checked this case is allowed.
- No layer information is used for slots.

No missing constraint makes the model too weak to be sound, and no extra constraint is false in H.

Symmetry images in locsat.py (b398aed): every image of a path clause is again a clause of the form "this sequence
is not an induced 9-path", or "...8-path from h" with h fixed by all generators. So images are sound whatever the
generators are. They are not used in cert_main.

## 3. Independent certificate re-check
- Encoder: written from the text of s7_proof.md section 3, without reusing n3sat2.py or check_n3.py (source
  below). It uses a different variable numbering. "deg >= 4" uses NO auxiliary variables (every 38-subset of the
  41 potential neighbours contains an edge), whereas the author used a sequential counter and a totalizer.
  Each 4-cycle is enumerated separately. The path clauses are read from cert_main.json and re-validated
  structurally.
- Sanity: the formula WITHOUT the path clauses is SAT (CaDiCaL 1.5.3, 0.2 s). So the UNSAT comes from the path
  clauses and not from an encoding accident.
- Full formula: 888 variables, 553,598 clauses (87,859 path clauses: 42,139 8-paths from h, 45,720 9-paths).
  CaDiCaL 1.5.3 (via PySAT, a different solver from the author's Glucose4) returns UNSAT and writes a DRAT proof
  of 1,355,852 lines.
- drat-trim, built from source (github.com/marijnheule/drat-trim, gcc -O2): s VERIFIED in 6.9 s; 17,654 of
  553,598 clauses in the core; 79,824 lemmas; 0 RAT lemmas.
- Supplementary N4 certificate (spec_s7_n4.py, cert_s7_n4.json.gz). I used the author's check_loc.py to build
  the CNF (740,932 clauses), so this check is not independent of the author's encoder. Solving was mine:
  CaDiCaL returns UNSAT, and my drat-trim gives s VERIFIED in 2.9 s. S7 itself relies on the paper Theorem N4,
  not on this.

## 4. Issues (all minor, none affects validity)
1. s7_proof.md, Theorem line: the proof gives "2m > 6n => induced P9" for every average degree > 6, not only (6, 7].
   Stating that is cleaner and is what the 2-core step needs.
2. s7_proof.md "Status: PAPER, needs an independent re-read of sections 2 and 4". Sections 2-4 are now re-read
   (this file). The status can say "refereed". The remaining trust is in the paper inputs listed above, which have
   one referee reading each and are not in Lean.
3. s7_proof.md section 3 should say explicitly that h may be adjacent to slot vertices (the parent of f when f is
   in N2), and that the model allows this. It does, so this is only a clarity point.
4. README "Corollary: radius-2 graphs with low-degree centres and 6 < d <= 7 are covered": correct for
   triangle-free C4-free graphs, via the 2-core as above.

## 5. Encoder used for section 3 (reproducible; run with the certificate json)
```python
import json, itertools, sys
cert = json.load(open(sys.argv[1])); paths = cert['paths']
V = ['h','t','f','p1','p2','p3','x1','x2','x3'] + [f's{i}{j}' for i in (1,2,3) for j in (1,2)]
own = {}
for v,k in [(f'x{i}',2) for i in (1,2,3)] + [(f's{i}{j}',3) for i in (1,2,3) for j in (1,2)] + [('f',3)]:
    for a in range(k): own[f'a_{v}_{a}'] = (v,a)
V += sorted(own); assert set(V) == set(cert['names']) and len(V) == 42
n = len(V); ix = {v:i for i,v in enumerate(V)}
pairs = {}
for i in range(n):
    for j in range(i+1, n): pairs[(i,j)] = len(pairs) + 1
def E(u,v): a,b = sorted((ix[u],ix[v])); return pairs[(a,b)]
actv = {s: len(pairs) + 1 + k for k,s in enumerate(sorted(own))}
cls = []
must = [('h','p1'),('h','p2'),('h','p3'),('p1','x1'),('p2','x2'),('p3','x3'),('t','x1'),('t','x2'),('t','x3'),('t','f')]
must += [(f'p{i}', f's{i}{j}') for i in (1,2,3) for j in (1,2)]
for u,v in must: cls.append([E(u,v)])
for v in V:
    if v not in ('t','x1','x2','x3','f'): cls.append([-E('t',v)])
for v in ('x1','x2','x3','f','t'): cls.append([-E('h',v)])
for s,(o,a) in own.items():
    cls.append([-actv[s], E(s,o)])
    for w in V:
        if w != s: cls.append([actv[s], -E(s,w)])
    if a > 0: cls.append([-actv[s], actv[f'a_{o}_{a-1}']])
for a,b,c in itertools.combinations(V,3): cls.append([-E(a,b),-E(b,c),-E(a,c)])
for q in itertools.combinations(V,4):
    a = q[0]
    for b,c,d in itertools.permutations(q[1:]):
        if b < d: cls.append([-E(a,b),-E(b,c),-E(c,d),-E(d,a)])
for v in ['x1','x2','x3','f','t'] + [f's{i}{j}' for i in (1,2,3) for j in (1,2)]:
    others = [w for w in V if w != v]
    for drop in itertools.combinations(others, 3):
        cls.append([E(v,w) for w in others if w not in set(drop)])
for P in paths:
    assert len(P) == len(set(P)) and all(p in ix for p in P)
    assert (len(P) == 8 and P[0] == 'h') or len(P) == 9
    cls.append([-E(P[i],P[i+1]) for i in range(len(P)-1)] + [E(P[i],P[j]) for i in range(len(P)) for j in range(i+2,len(P))])
nv = len(pairs) + len(own)
with open(sys.argv[2],'w') as fh:
    fh.write(f'p cnf {nv} {len(cls)}\n')
    for c in cls: fh.write(' '.join(map(str,c)) + ' 0\n')
```
Then: PySAT `Solver(name='cd15', with_proof=True)` on the CNF, write `get_proof()`, and
`drat-trim main.cnf main.drat` gives `s VERIFIED`.
