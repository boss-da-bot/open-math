# Optimising the lazy path-clause runs (2026-11-30)

## 1. Profile: why the k = 9 runs do not finish
Clause logs of the four k=9 runs (each one ran to its 2 to 4 h cap):

| run | N | base clauses | P lines | C lines | external rounds at cap |
|---|---|---|---|---|---|
| s9_u4 (L1_9) | 156 | 858k | 1.55M | 130k | 1.675M (2 h) |
| s9_u3 (L2_9) | 143 | 677k | 3.02M | 176k | 3.195M (4 h) |
| s9_u2 (L3_9) | 202 | 1.76M | 2.23M | 221k | 2.45M (4 h) |
| d8_31P (E2) | 208 | | 1.02M | 162k | 1.18M (2 h) |

* About 92% of the lazily added clauses are induced-path clauses (P). Their number grows linearly with time and shows
  no sign of saturating. Each refuted partial graph is paid for with one path clause.
* The base encoding is not the bottleneck: 0.7 to 1.8M clauses, solved instantly without the path clauses.
* Symmetry is a large multiplier. Sibling degree slots (o.0, o.1, ...) are interchangeable, and so are the labelled
  branches listed in SYMGEN. The only symmetry handling so far was the activation-order chain act(o.i+1) => act(o.i).
  The solver therefore re-learns the same path clause, and refutes the same partial graph, once per relabelling of
  the slot trees. That is up to (#slots)! per owner, multiplied across the owners.

## 2. Change: lex-leader symmetry breaking (spec flag SB = True)
Generators:
(a) For every owner o, the swaps of consecutive sibling slots o.i <-> o.(i+1). The whole slot subtree moves with its
    root (prefix renaming), including the PARENTS slots o.i.p.
(b) Every SYMGEN map of the spec, extended to the slot subtrees by prefix renaming.

Soundness argument. Let F be the complete formula: the base encoding plus ALL triangle, C4, induced-LP-path and
rooted-LH-path clauses. pathprop only ever adds members of these families.
1. Every path or girth family is invariant under any vertex permutation fixing h.
2. The base encoding is invariant under each generator once the activation-order chain of the swapped sibling group
   is dropped. Exception: the cardinality encodings are invariant only up to renaming their auxiliary variables.
   That is harmless, because the auxiliaries are functionally determined by the edge and activation variables.
3. The lex-leader of any orbit (the lexicographically largest edge vector in one fixed order) satisfies x >=_lex pi(x)
   for every group element pi, and in particular for every generator.
4. Hence F + SB is satisfiable iff F is. So UNSAT of F + SB + (any valid path clauses) still refutes every genuine
   configuration.

Edge order. Canonical vertex key = (position of the labelled root in LABELLED, slot path with p = -1). Pairs are
ordered by (key(u), key(w)). export_model.py and check_loc2.py implement this separately. The lex constraint uses the
standard chain encoding with prefix-equal auxiliaries.

Checks built in:
* export_model.py accepts a generator only if it preserves every spec datum the encoding reads: names, LABELLED,
  EDGES, NONEDGES, ONLY, MINDEG, LB, UB, LAYERS, parent slots, NOPARENT, the owner relation, and the remaining order
  clauses. A sibling group whose swaps are not all symmetries keeps its order chain and gets no SB.
* check_loc2.py (the certificate rebuild) does not trust the declaration. It maps every non-cardinality clause of its
  own CNF through each generator and asserts that the clause set is literally invariant, and that the degree bounds
  are preserved. A planted fake SYMGEN (x1 <-> s11) is rejected by both scripts.
* Certificates are unchanged: check_loc2 CNF (now including its own SB clauses) -> CaDiCaL DRAT -> drat-trim
  (opt/cert.sh).

Bug found on the way. The first version used different edge orders in the generator and the checker. The checker CNF
was then SAT (a different, equally sound lex-leader choice that the logged path clauses do not refute). The order is
now a shared written convention. This is why every UNSAT is re-certified from the checker side.

## 3. Validation on k = 8 (known UNSAT instances; same box, running alongside 4 to 6 other solvers)
See the table in section 5, filled in from opt/*.log and opt/*.chk.

SAT control: review/controls/ctl_u4x_rooted (rooted-path clauses only, known SAT with a validated 90-vertex
witness). With SB it is still SAT, after 71 searches instead of 6.5M. The new witness passes review/validate_sat.py.
So SB does not cut away the genuine models of this control.

## 4. Second change: parent chains (spec option PCHAIN = {v: L})
For a labelled vertex whose distance bound is not certified by fixed edges, the encoding now adds L depth-0 parent
slots v.p, v.p.p, ... with the clauses
 * d(x) <= 1  =>  x adjacent to h
 * d(x) = d in [2, KMAX)  =>  x has a neighbour with d <= d - 1
for x = v and its chain slots. It is sound by the same greedy argument as PARENTS: the real parent of each chain
vertex goes to the next chain slot exactly when that parent is not already chosen. It is implemented separately in
export_model.py and check_loc2.py, and the checker's symmetry check covers the new CHP variables.

Why it was needed. With SB, L2_9 (opt/k9/spec_s9_u3_sb.py without PCHAIN) came back SAT within seconds, but the
witness had f1..f3 at real distance 4 while the spec claims UB 3. The claimed distances only had |d(u) - d(w)| <= 1
on edges, so nothing forced them up to the real distance.

## 5. Results (all times CET, 2026-11-30)

### k = 8 validation (known UNSAT)
All runs shared the box with 6 to 9 other solvers.

| case | before (runC_ logs) | with SB | certificate |
|---|---|---|---|
| s8_u4x | 1107 s solver (986 s in a same-load rerun) | UNSAT, 316 s wall | VERIFIED (drat-trim) |
| s8_u3x | 5356 s | UNSAT, 774 s wall | see opt/s8_u3x_sb.chk |
| s8_u2y | 5257 s | UNSAT, 896 s wall | see opt/s8_u2y_sb.chk |
| s8_u1y | unresolved after 4 h (it was split by hand) | running, cap 17:06 | |
| s8_n4b | unresolved after 4 h (it was split by hand) | running, cap 17:08 | |

The speedup is about 3x on u4x and 6 to 7x on u3x and u2y. Every result is the same as before (UNSAT).

### k = 9
* L2_9 (k9 u3, f with parent chains): SAT in 137 searches. The witness passes review/validate_sat.py:
  - 149 vertices, girth >= 5, no induced P11, no induced 10-path from h
  - real layers match LAYERS, LB and UB (opt/witness_info.py)
  - the leaf slots have degree 1
  So the k = 9 analogue of the u <= 2 lemma CANNOT be refuted at the current slot depth. The 4 h baseline run was
  on a satisfiable instance and could never have finished UNSAT. It just had not found a model. A deeper variant
  (degree >= 5 on every slot of f, s, q; N = 437, 18M clauses) is running (k9_s9_u3d_sb).
* S10 (E2, s <= 9 check) with PARENTS + SB: SAT in 61 searches. The witness is a valid radius-2 ball:
  - w has 10 N2 neighbours
  - layers are correct
  - but the N2 neighbours of the u_i have s = 1
  This violates M1 (s >= 4 for every N2 vertex in an MC), which the depth-0 spec does not encode. So S10gP as
  specified can never certify P1. The M1-strengthened variant s10gPd1 (SLOTDEPTH 1 on the u_i; N = 334, 8.2M
  clauses) is running.
* L1_9 (u4), L3_9 (u2, with PCHAIN), D9gP, R2gP: running with SB.

## 6. What did not get done
* Cube-and-conquer: not implemented. The SAT results above show the bottleneck for L2_9 and S10 is that the
  encoding is too weak, not solver time. Cubes would only make a SAT relaxation fail faster.
* Lazy triangles: pathprop has no triangle propagator, so N(N-1)(N-2)/6 eager triangle clauses dominate the big
  models (13.8M of 18M for N = 437). Adding one would shrink them a lot. This is the next encoding-size lever.

## 7. Round 2 (18:55 to 19:20 CET)
* Lazy triangles (spec flag LAZYTRI). pathprop now finds triangles on partial assignments and logs them as T
  lines. check_loc2.py adds the logged triangles instead of all N^3/6 of them (each is a genuine girth clause).
  - L2_9 deep: 18.0M -> 4.2M clauses. s8_u4x: 117k fewer clauses, but the run is slower (985 s vs 316 s with eager
    triangles, UNSAT). So LAZYTRI is only for big models.
* pathprop uses its own portable bitset (libc++ has no _Find_first). It is rebuilt as opt/pp256/512/1024.
  Regression check: R2 at k = 7 gives the identical search (43218 external clauses) and certifies.
* Witness-guided deepening (opt/lowdeg.py lists below-minimum-degree vertices of a SAT witness by slot class):
  - u1y (k = 8): low vertices are f, q and x slots and y's second level -> s8_u1yd_lt (N = 405), cap 23:01.
  - S10: low vertices are the u-slots (N2, so M1 applies) -> S10gPd1 with LAZYTRI, cap 23:01.
  - L2_9: low vertices are f, s and q slots and x's second level -> L2_9 deep with LAZYTRI, 6 GB, cap 00:59.
* Uniform rule data (opt/uni): R2 at k = 7, i.e. (B_7), is UNSAT and CERTIFIED (drat-trim VERIFIED, twice:
  old and new pathprop). R2 at k = 8 is running. See opt/uni/theoremR_case.md for the all-k discharging reduction.
* Mac bundle: /workspace/g5-mac-bundle.tar.gz (copy of the scripts in opt/mac/). It was tested end to end on the box
  on R2_k7: generate, solve, certify, delete the proof.
