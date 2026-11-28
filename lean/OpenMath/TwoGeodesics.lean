import OpenMath.Girth5P8

/-!
# Two shortest paths out of one vertex (sub-lemmas towards (K4))

All lemmas: `G` connected and `C4`-free, `v` a vertex, distances measured from `v`.

* `eight_le_path_of_geodesics_43`: shortest paths `v p1 p2 p3 p4` and `v q1 q2 q3` with `p1 ≠ q1`,
  `p1 ≁ q1` and none of the cross edges `p2q2, p2q3, p3q2, p3q3, p4q3` give an induced `P8`
  (`q3 q2 q1 v p1 p2 p3 p4`). This is the "hexagon" step: in a `P8`-free graph one of these five
  edges must exist.
* `eight_le_path_of_geodesics_52`: the same for shortest paths of lengths 5 and 2
  (cross edges `p2q2, p3q2`).
* `eight_le_path_of_far_tri`: shortest path `v p1 … p5`, two distinct non-adjacent neighbours
  `u, u'` of `v` other than `p1`, `w ~ u` with `d(v, w) = 2`, `w ~ p2`, `w ≁ p3` give an induced `P8`
  (`p5 p4 p3 p2 w u v u'`).
* `eight_le_path_of_ecc6`: shortest path `v p1 … p6`, two distinct non-adjacent neighbours `u, u'`
  of `v` other than `p1` with `u ≁ p1`, and `w ~ u` with `d(v, w) = 2` give an induced `P8`.
  Consequence: in a `C4`-free `P8`-free graph a vertex with a (K4) configuration has eccentricity
  `≤ 5` (at least two of its four independent neighbours are not `p1` and not adjacent to `p1`).
-/

namespace OpenMath.TwoGeodesics

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [DecidableRel G.Adj] in
/-- Shortest paths of lengths 4 and 3 out of `v` without the five possible cross edges. -/
theorem eight_le_path_of_geodesics_43 (hG : G.Connected) (hC4 : C4free G)
    {v p1 p2 p3 p4 q1 q2 q3 : α}
    (d1 : G.dist v p1 = 1) (d2 : G.dist v p2 = 2) (d3 : G.dist v p3 = 3) (d4 : G.dist v p4 = 4)
    (f1 : G.dist v q1 = 1) (f2 : G.dist v q2 = 2) (f3 : G.dist v q3 = 3)
    (e01 : G.Adj v p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (g01 : G.Adj v q1) (g12 : G.Adj q1 q2) (g23 : G.Adj q2 q3)
    (h11 : p1 ≠ q1) (n11 : ¬ G.Adj p1 q1) (n22 : ¬ G.Adj p2 q2) (n23 : ¬ G.Adj p2 q3)
    (n32 : ¬ G.Adj p3 q2) (n33 : ¬ G.Adj p3 q3) (n43 : ¬ G.Adj p4 q3) : 8 ≤ path G := by
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have far : ∀ {a b : α}, G.dist v b + 2 ≤ G.dist v a → ¬ G.Adj a b :=
    fun h hab => nadj_le hG (c := v) h hab.symm
  have nq2p1 : ¬ G.Adj q2 p1 := fun h =>
    c4 hC4 h e01.symm g01 g12 (ne_d (G := G) (c := v) (by omega)) h11
  have nq1p2 : ¬ G.Adj q1 p2 := fun h =>
    c4 hC4 h e12.symm e01.symm g01 h11.symm (ne_d (G := G) (c := v) (by omega))
  have L := IP_eight (G := G) g23.symm g12.symm g01.symm e01 e12 e23 e34
    (far (by omega)) (far (by omega)) (far (by omega)) (fun h => n23 h.symm) (fun h => n33 h.symm)
    (fun h => n43 h.symm)
    (far (by omega)) nq2p1 (fun h => n22 h.symm) (fun h => n32 h.symm)
    (nadj_le hG (c := v) (by omega))
    (fun h => n11 h.symm) nq1p2 (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega))
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
  simpa using this

omit [DecidableRel G.Adj] in
/-- Shortest paths of lengths 5 and 2 out of `v` without the cross edges `p2q2`, `p3q2`. -/
theorem eight_le_path_of_geodesics_52 (hG : G.Connected) (hC4 : C4free G)
    {v p1 p2 p3 p4 p5 q1 q2 : α}
    (d1 : G.dist v p1 = 1) (d2 : G.dist v p2 = 2) (d3 : G.dist v p3 = 3) (d4 : G.dist v p4 = 4)
    (d5 : G.dist v p5 = 5) (f1 : G.dist v q1 = 1) (f2 : G.dist v q2 = 2)
    (e01 : G.Adj v p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (e45 : G.Adj p4 p5) (g01 : G.Adj v q1) (g12 : G.Adj q1 q2)
    (h11 : p1 ≠ q1) (n11 : ¬ G.Adj p1 q1) (n22 : ¬ G.Adj p2 q2) (n32 : ¬ G.Adj p3 q2) :
    8 ≤ path G := by
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have far : ∀ {a b : α}, G.dist v b + 2 ≤ G.dist v a → ¬ G.Adj a b :=
    fun h hab => nadj_le hG (c := v) h hab.symm
  have nq2p1 : ¬ G.Adj q2 p1 := fun h =>
    c4 hC4 h e01.symm g01 g12 (ne_d (G := G) (c := v) (by omega)) h11
  have nq1p2 : ¬ G.Adj q1 p2 := fun h =>
    c4 hC4 h e12.symm e01.symm g01 h11.symm (ne_d (G := G) (c := v) (by omega))
  have L := IP_eight (G := G) g12.symm g01.symm e01 e12 e23 e34 e45
    (far (by omega)) nq2p1 (fun h => n22 h.symm) (fun h => n32 h.symm)
    (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (fun h => n11 h.symm) nq1p2 (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    (nadj_le hG (c := v) (by omega))
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
  simpa using this

omit [DecidableRel G.Adj] in
/-- `w` (a second neighbour of `v` through `u`) adjacent to `p2` but not to `p3` on a shortest path
of length 5 gives the induced path `p5 p4 p3 p2 w u v u'`. -/
theorem eight_le_path_of_far_tri (hG : G.Connected) (hC4 : C4free G)
    {v p1 p2 p3 p4 p5 u u' w : α}
    (_d1 : G.dist v p1 = 1) (d2 : G.dist v p2 = 2) (d3 : G.dist v p3 = 3) (d4 : G.dist v p4 = 4)
    (d5 : G.dist v p5 = 5)
    (e01 : G.Adj v p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (e45 : G.Adj p4 p5) (hu : G.Adj v u) (hu' : G.Adj v u') (huu : u ≠ u') (nuu : ¬ G.Adj u u')
    (hup : u ≠ p1) (hup' : u' ≠ p1) (hw : G.Adj u w) (dw : G.dist v w = 2)
    (hw2 : G.Adj w p2) (nw3 : ¬ G.Adj w p3) : 8 ≤ path G := by
  have far : ∀ {a b : α}, G.dist v b + 2 ≤ G.dist v a → ¬ G.Adj a b :=
    fun h hab => nadj_le hG (c := v) h hab.symm
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have du' : G.dist v u' = 1 := dist_eq_one_iff_adj.mpr hu'
  have np2u : ¬ G.Adj p2 u := fun h =>
    c4 hC4 h hu.symm e01 e12 (ne_d (G := G) (c := v) (by omega)) hup
  have np2u' : ¬ G.Adj p2 u' := fun h =>
    c4 hC4 h hu'.symm e01 e12 (ne_d (G := G) (c := v) (by omega)) hup'
  have nwu' : ¬ G.Adj w u' := fun h =>
    c4 hC4 h hu'.symm hu hw (ne_d (G := G) (c := v) (by omega)) huu.symm
  have L := IP_eight (G := G) e45.symm e34.symm e23.symm hw2.symm hw.symm hu.symm hu'
    (far (by omega)) (far (by omega)) (far (by omega)) (far (by omega)) (far (by omega))
    (far (by omega))
    (far (by omega)) (far (by omega)) (far (by omega)) (far (by omega)) (far (by omega))
    (fun h => nw3 h.symm) (far (by omega)) (far (by omega)) (far (by omega))
    np2u (far (by omega)) np2u'
    (far (by omega)) nwu' nuu
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
  simpa using this

/-- **Eccentricity `≥ 6` at `v` with two good independent neighbours gives an induced `P8`.** -/
theorem eight_le_path_of_ecc6 (hG : G.Connected) (hC4 : C4free G)
    {v p1 p2 p3 p4 p5 p6 u u' w : α}
    (d1 : G.dist v p1 = 1) (d2 : G.dist v p2 = 2) (d3 : G.dist v p3 = 3) (d4 : G.dist v p4 = 4)
    (d5 : G.dist v p5 = 5) (d6 : G.dist v p6 = 6)
    (e01 : G.Adj v p1) (e12 : G.Adj p1 p2) (e23 : G.Adj p2 p3) (e34 : G.Adj p3 p4)
    (e45 : G.Adj p4 p5) (e56 : G.Adj p5 p6) (hu : G.Adj v u) (hu' : G.Adj v u') (huu : u ≠ u')
    (nuu : ¬ G.Adj u u') (hup : u ≠ p1) (nup : ¬ G.Adj u p1) (hup' : u' ≠ p1)
    (hw : G.Adj u w) (dw : G.dist v w = 2) : 8 ≤ path G := by
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have du' : G.dist v u' = 1 := dist_eq_one_iff_adj.mpr hu'
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  by_cases hw3 : G.Adj w p3
  · -- induced path `u' v u w p3 p4 p5 p6`
    have far : ∀ {a b : α}, G.dist v b + 2 ≤ G.dist v a → ¬ G.Adj a b :=
      fun h hab => nadj_le hG (c := v) h hab.symm
    have nwu' : ¬ G.Adj u' w := fun h =>
      c4 hC4 h hw.symm hu.symm hu' huu.symm (ne_d (G := G) (c := v) (by omega))
    have L := IP_eight (G := G) hu'.symm hu hw hw3 e34 e45 e56
      (fun h => nuu h.symm) nwu' (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
      (nadj_le hG (c := v) (by omega)) (nadj_le hG (c := v) (by omega))
    have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
    simpa using this
  · by_cases hw2 : G.Adj w p2
    · exact eight_le_path_of_far_tri hG hC4 d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 hu hu' huu nuu
        hup hup' hw dw hw2 hw3
    · exact eight_le_path_of_geodesics_52 hG hC4 d1 d2 d3 d4 d5 du dw e01 e12 e23 e34 e45 hu hw
        hup.symm (fun h => nup h.symm) (fun h => hw2 h.symm) (fun h => hw3 h.symm)

end OpenMath.TwoGeodesics

#print axioms OpenMath.TwoGeodesics.eight_le_path_of_geodesics_43
#print axioms OpenMath.TwoGeodesics.eight_le_path_of_geodesics_52
#print axioms OpenMath.TwoGeodesics.eight_le_path_of_far_tri
#print axioms OpenMath.TwoGeodesics.eight_le_path_of_ecc6
