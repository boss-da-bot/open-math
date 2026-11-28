import OpenMath.K4Ecc5

/-!
# Towards (K4) at a centre (eccentricity 4): the far vertex of `x1`

Setting: `G` connected, `C4`-free, `path G < 8`; `v x1 x2 x3 y` a shortest path (`d(v,y) = 4`) and `z` a
vertex with `d(x1, z) ≥ 4` (it exists when `ecc(x1) ≥ 4`; then `d(v, z) ∈ {3, 4}`).

* `adj_or_adj_of_far_x1_three`: if `d(v,z) = 3` with shortest path `v p q z`, then `x3 ~ q` or `y ~ z`
  (an induced 6-cycle `v x1 x2 x3 q p` or 8-cycle `v x1 x2 x3 y z q p` through `v`).
* `eight_le_path_of_hex_leg`, `eight_le_path_of_oct_leg`: in those two cases a leg `v u w` with `u` good
  for `x1` (and `u ≠ p` for the hexagon), `d(v,w) = 2`, `w` missing the last vertices of the long induced
  path out of `v`, gives an induced `P8` (`w u v x1 x2 x3 q z`, resp. `w u v x1 x2 x3 y z`).
* `chords_of_far_x1_four`: if `d(v,z) = 4` with shortest path `v p q r z`, then
  `x2 ~ q ∨ x3 ~ q ∨ x3 ~ r ∨ (x1 ~ p ∧ (y ~ r ∨ y ~ z))`.
-/

namespace OpenMath.K4Ecc4

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8 OpenMath.TwoGeodesics
  OpenMath.K4Ecc5

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

set_option hygiene false in
macro "nadj'" : tactic => `(tactic| first
  | assumption
  | exact fun h => absurd h.symm (by assumption)
  | exact nadj_le hG (c := v) (by omega)
  | exact fun h => nadj_le hG (c := v) (by omega) h.symm)

section

set_option linter.unusedSectionVars false

variable (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8) {v x1 x2 x3 y z : α}
  (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v y = 4)
  (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 y)
  (hz : 4 ≤ G.dist x1 z)

include hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz

/-- **Far vertex of `x1` at distance 3 from `v`: a hexagon or an octagon through `v`.** -/
theorem adj_or_adj_of_far_x1_three {p q : α} (dp : G.dist v p = 1) (dq : G.dist v q = 2)
    (dz : G.dist v z = 3) (ep : G.Adj v p) (epq : G.Adj p q) (eqz : G.Adj q z) :
    G.Adj x3 q ∨ G.Adj y z := by
  by_contra hno
  push Not at hno
  obtain ⟨n3q, nyz⟩ := hno
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have hp1 : x1 ≠ p := by intro h; rw [← h] at epq; have := dle hG eqz (dle hG epq b0); omega
  have np1 : ¬ G.Adj x1 p := fun h => by
    have := dle hG eqz (dle hG epq (dle hG h b0)); omega
  have n2q : ¬ G.Adj x2 q := fun h => by
    have := dle hG eqz (dle hG h (dle hG e12 b0)); omega
  have n2z : ¬ G.Adj x2 z := fun h => by have := dle hG h (dle hG e12 b0); omega
  have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
  have := eight_le_path_of_geodesics_43 hG hC4 d1 d2 d3 d4 dp dq dz e01 e12 e23 e34 ep epq eqz
    hp1 np1 n2q n2z n3q n3z nyz
  omega

/-- **Hexagon case: a leg avoiding `x2, x3, q, z` gives an induced `P8`** (`w u v x1 x2 x3 q z`). -/
theorem eight_le_path_of_hex_leg {p q u w : α} (_dp : G.dist v p = 1) (dq : G.dist v q = 2)
    (dz : G.dist v z = 3) (ep : G.Adj v p) (epq : G.Adj p q) (eqz : G.Adj q z) (h3q : G.Adj x3 q)
    (hu : G.Adj v u) (hu1 : u ≠ x1) (nu1 : ¬ G.Adj u x1) (hup : u ≠ p) (hw : G.Adj u w)
    (dw : G.dist v w = 2) (nw2 : ¬ G.Adj w x2) (nw3 : ¬ G.Adj w x3) (nwq : ¬ G.Adj w q)
    (nwz : ¬ G.Adj w z) : 8 ≤ path G := by
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have nw1 : ¬ G.Adj w x1 := fun h =>
    c4 hC4 hu hw h e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nu2 : ¬ G.Adj u x2 := fun h =>
    c4 hC4 hu h e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nuq : ¬ G.Adj u q := fun h =>
    c4 hC4 hu h epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hup
  have n1q : ¬ G.Adj x1 q := fun h => by have := dle hG eqz (dle hG h b0); omega
  have n1z : ¬ G.Adj x1 z := fun h => by have := dle hG h b0; omega
  have n2q : ¬ G.Adj x2 q := fun h => by
    have := dle hG eqz (dle hG h (dle hG e12 b0)); omega
  have n2z : ¬ G.Adj x2 z := fun h => by have := dle hG h (dle hG e12 b0); omega
  have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
  exact ip8 hw.symm hu.symm e01 e12 e23 h3q eqz (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj')

/-- **Octagon case: a leg avoiding `x2, x3, z` gives an induced `P8`** (`w u v x1 x2 x3 y z`). -/
theorem eight_le_path_of_oct_leg {u w : α} (dz : G.dist v z = 3) (hyz : G.Adj y z)
    (hu : G.Adj v u) (hu1 : u ≠ x1) (nu1 : ¬ G.Adj u x1) (hw : G.Adj u w)
    (dw : G.dist v w = 2) (nw2 : ¬ G.Adj w x2) (nw3 : ¬ G.Adj w x3) (nwz : ¬ G.Adj w z) :
    8 ≤ path G := by
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have nw1 : ¬ G.Adj w x1 := fun h =>
    c4 hC4 hu hw h e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nu2 : ¬ G.Adj u x2 := fun h =>
    c4 hC4 hu h e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have n1z : ¬ G.Adj x1 z := fun h => by have := dle hG h b0; omega
  have n2z : ¬ G.Adj x2 z := fun h => by have := dle hG h (dle hG e12 b0); omega
  have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
  exact ip8 hw.symm hu.symm e01 e12 e23 e34 hyz (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj')

/-- **Far vertex of `x1` at distance 4 from `v`: the possible chords.** -/
theorem chords_of_far_x1_four {p q r : α} (dp : G.dist v p = 1) (dq : G.dist v q = 2)
    (dr : G.dist v r = 3) (dz : G.dist v z = 4) (ep : G.Adj v p) (epq : G.Adj p q)
    (eqr : G.Adj q r) (erz : G.Adj r z) :
    G.Adj x2 q ∨ G.Adj x3 q ∨ G.Adj x3 r ∨ (G.Adj x1 p ∧ (G.Adj y r ∨ G.Adj y z)) := by
  by_contra hno
  push Not at hno
  obtain ⟨n2q, n3q, n3r, hrest⟩ := hno
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have hp1 : x1 ≠ p := by
    intro h; rw [← h] at epq; have := dle hG erz (dle hG eqr (dle hG epq b0)); omega
  have n1q : ¬ G.Adj x1 q := fun h => by have := dle hG erz (dle hG eqr (dle hG h b0)); omega
  have n1r : ¬ G.Adj x1 r := fun h => by have := dle hG erz (dle hG h b0); omega
  have n1z : ¬ G.Adj x1 z := fun h => by have := dle hG h b0; omega
  have n2r : ¬ G.Adj x2 r := fun h => by have := dle hG erz (dle hG h (dle hG e12 b0)); omega
  have n2z : ¬ G.Adj x2 z := fun h => by have := dle hG h (dle hG e12 b0); omega
  have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
  have n2p : ¬ G.Adj x2 p := fun h =>
    c4 hC4 e01 e12 h ep.symm (ne_d (G := G) (c := v) (by omega)) hp1
  by_cases h1p : G.Adj x1 p
  · -- induced path `y x3 x2 x1 p q r z`
    obtain ⟨nyr, nyz⟩ := hrest h1p
    have := ip8 e34.symm e23.symm e12.symm h1p epq eqr erz (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj')
    omega
  · -- induced path `x3 x2 x1 v p q r z`
    have := ip8 e23.symm e12.symm e01.symm ep epq eqr erz (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj')
    omega

/-- **The octagon case is impossible** (hint from Gemini, checked here): with a neighbour `u` of `v`,
`u ≠ x1`, `u ≁ x1`, `u ≠ p`, the far vertex `z` at distance 3 forces `x3 ~ q`
(else `u v x1 x2 x3 y z q` is an induced `P8`). -/
theorem adj_x3_q_of_far_x1_three {p q u : α} (dp : G.dist v p = 1) (dq : G.dist v q = 2)
    (dz : G.dist v z = 3) (ep : G.Adj v p) (epq : G.Adj p q) (eqz : G.Adj q z)
    (hu : G.Adj v u) (hu1 : u ≠ x1) (nu1 : ¬ G.Adj u x1) (hup : u ≠ p) : G.Adj x3 q := by
  by_contra n3q
  have hyz : G.Adj y z := (adj_or_adj_of_far_x1_three hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq
    dz ep epq eqz).resolve_left n3q
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have nu2 : ¬ G.Adj u x2 := fun h =>
    c4 hC4 hu h e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nuq : ¬ G.Adj u q := fun h =>
    c4 hC4 hu h epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hup
  have n1q : ¬ G.Adj x1 q := fun h => by have := dle hG eqz (dle hG h b0); omega
  have n1z : ¬ G.Adj x1 z := fun h => by have := dle hG h b0; omega
  have n2q : ¬ G.Adj x2 q := fun h => by
    have := dle hG eqz (dle hG h (dle hG e12 b0)); omega
  have n2z : ¬ G.Adj x2 z := fun h => by have := dle hG h (dle hG e12 b0); omega
  have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
  have := ip8 hu.symm e01 e12 e23 e34 hyz eqz.symm (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj')
  omega

/-- **Hexagon case: every leg attaches to `x3`, `q` or `z`** (hint from Gemini, checked here). `u` is
good for `x1` and `p`; `u'` is another neighbour of `v`, `u' ≠ x1, p`, `u' ≁ u`. -/
theorem leg_attach_of_hex {p q u u' w : α} (dp : G.dist v p = 1) (dq : G.dist v q = 2)
    (dz : G.dist v z = 3) (ep : G.Adj v p) (epq : G.Adj p q) (eqz : G.Adj q z) (h3q : G.Adj x3 q)
    (hu : G.Adj v u) (hu1 : u ≠ x1) (nu1 : ¬ G.Adj u x1) (hup : u ≠ p) (hu' : G.Adj v u')
    (hu'1 : u' ≠ x1) (hu'p : u' ≠ p) (huu : u ≠ u') (nuu : ¬ G.Adj u u') (hw : G.Adj u w)
    (dw : G.dist v w = 2) : G.Adj w x3 ∨ G.Adj w q ∨ G.Adj w z := by
  by_contra hno
  push Not at hno
  obtain ⟨nw3, nwq, nwz⟩ := hno
  by_cases nw2 : G.Adj w x2
  · have d0 : G.dist v v = 0 := SimpleGraph.dist_self
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
    have du' : G.dist v u' = 1 := dist_eq_one_iff_adj.mpr hu'
    have b0 : G.dist x1 x1 ≤ 0 := by simp
    have nu2 : ¬ G.Adj u x2 := fun h =>
      c4 hC4 hu h e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
    have nu'2 : ¬ G.Adj u' x2 := fun h =>
      c4 hC4 hu' h e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu'1
    have nuq : ¬ G.Adj u q := fun h =>
      c4 hC4 hu h epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hup
    have nu'q : ¬ G.Adj u' q := fun h =>
      c4 hC4 hu' h epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hu'p
    have nu'w : ¬ G.Adj u' w := fun h =>
      c4 hC4 hu hw h.symm hu'.symm (ne_d (G := G) (c := v) (by omega)) huu
    have n2q : ¬ G.Adj x2 q := fun h => by
      have := dle hG eqz (dle hG h (dle hG e12 b0)); omega
    have n2z : ¬ G.Adj x2 z := fun h => by have := dle hG h (dle hG e12 b0); omega
    have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
    have := ip8 hu'.symm hu hw nw2 e23 h3q eqz (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj')
    omega
  · have := eight_le_path_of_hex_leg hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dz ep epq eqz
      h3q hu hu1 nu1 hup hw dw nw2 nw3 nwq nwz
    omega

/-- **Distance-4 case with a good leg** (hint from Gemini, checked here): with `u` good for `x1` and
`p`, the far vertex `z` at distance 4 forces `x2 ~ q`, `x3 ~ q` or `x3 ~ r`. -/
theorem chords_of_far_x1_four' {p q r u : α} (dp : G.dist v p = 1) (dq : G.dist v q = 2)
    (dr : G.dist v r = 3) (dz : G.dist v z = 4) (ep : G.Adj v p) (epq : G.Adj p q)
    (eqr : G.Adj q r) (erz : G.Adj r z) (hu : G.Adj v u) (hu1 : u ≠ x1) (hup : u ≠ p)
    (nup : ¬ G.Adj u p) : G.Adj x2 q ∨ G.Adj x3 q ∨ G.Adj x3 r := by
  by_contra hno
  push Not at hno
  obtain ⟨n2q, n3q, n3r⟩ := hno
  have hc := chords_of_far_x1_four hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr
    erz
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have hp1 : x1 ≠ p := by
    intro h; rw [← h] at epq; have := dle hG erz (dle hG eqr (dle hG epq b0)); omega
  have nu2 : ¬ G.Adj u x2 := fun h =>
    c4 hC4 hu h e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nuq : ¬ G.Adj u q := fun h =>
    c4 hC4 hu h epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hup
  have n2p : ¬ G.Adj x2 p := fun h =>
    c4 hC4 e01 e12 h ep.symm (ne_d (G := G) (c := v) (by omega)) hp1
  have n2r : ¬ G.Adj x2 r := fun h => by have := dle hG erz (dle hG h (dle hG e12 b0)); omega
  have n3z : ¬ G.Adj x3 z := fun h => by have := dle hG h (dle hG e23 (dle hG e12 b0)); omega
  rcases hc with h | h | h | ⟨-, hyr | hyz⟩
  · exact n2q h
  · exact n3q h
  · exact n3r h
  · -- induced path `u v p q r y x3 x2`
    have := ip8 hu.symm ep epq eqr hyr.symm e34.symm e23.symm (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj')
    omega
  · by_cases hyr : G.Adj y r
    · have := ip8 hu.symm ep epq eqr hyr.symm e34.symm e23.symm (by nadj') (by nadj') (by nadj')
        (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
        (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
        (by nadj') (by nadj')
      omega
    · -- induced path `u v p q r z y x3`
      have := ip8 hu.symm ep epq eqr erz hyz.symm e34.symm (by nadj') (by nadj') (by nadj')
        (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
        (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
        (by nadj') (by nadj')
      omega

end

section D4

set_option linter.unusedSectionVars false

variable (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8) {v x1 x2 x3 y z p q r : α}
  (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v y = 4)
  (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 y)
  (hz : 4 ≤ G.dist x1 z) (dp : G.dist v p = 1) (dq : G.dist v q = 2) (dr : G.dist v r = 3)
  (dz : G.dist v z = 4) (ep : G.Adj v p) (epq : G.Adj p q) (eqr : G.Adj q r) (erz : G.Adj r z)

include hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz

/-- Non-adjacencies forced by `d(x1, z) ≥ 4` along the two shortest paths. -/
lemma far4_facts : x1 ≠ p ∧ ¬ G.Adj x1 q ∧ ¬ G.Adj x1 r ∧ ¬ G.Adj x1 z ∧ ¬ G.Adj x2 r ∧
    ¬ G.Adj x2 z ∧ ¬ G.Adj x3 z ∧ ¬ G.Adj x2 p := by
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have b0 : G.dist x1 x1 ≤ 0 := by simp
  have hp1 : x1 ≠ p := by
    intro h; rw [← h] at epq; have := dle hG erz (dle hG eqr (dle hG epq b0)); omega
  refine ⟨hp1, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_,
    fun h => c4 hC4 e01 e12 h ep.symm (ne_d (G := G) (c := v) (by omega)) hp1⟩
  · have := dle hG erz (dle hG eqr (dle hG h b0)); omega
  · have := dle hG erz (dle hG h b0); omega
  · have := dle hG h b0; omega
  · have := dle hG erz (dle hG h (dle hG e12 b0)); omega
  · have := dle hG h (dle hG e12 b0); omega
  · have := dle hG h (dle hG e23 (dle hG e12 b0)); omega

/-- **Distance-4 case: `x2 ~ q` or `x3 ~ r`** (Gemini hint, checked here). -/
theorem x2q_or_x3r {u : α} (hu : G.Adj v u) (hu1 : u ≠ x1) (nu1 : ¬ G.Adj u x1) (hup : u ≠ p)
    (nup : ¬ G.Adj u p) : G.Adj x2 q ∨ G.Adj x3 r := by
  obtain ⟨hp1, n1q, n1r, n1z, n2r, n2z, n3z, n2p⟩ :=
    far4_facts hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
  rcases chords_of_far_x1_four' hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
    hu hu1 hup nup with h | h | h
  · exact Or.inl h
  · by_contra hno
    push Not at hno
    obtain ⟨n2q, n3r⟩ := hno
    have d0 : G.dist v v = 0 := SimpleGraph.dist_self
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
    have nu2 : ¬ G.Adj u x2 := fun h' =>
      c4 hC4 hu h' e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
    have nuq : ¬ G.Adj u q := fun h' =>
      c4 hC4 hu h' epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hup
    -- induced path `u v x1 x2 x3 q r z`
    have := ip8 hu.symm e01 e12 e23 h eqr erz (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
      (by nadj')
    omega
  · exact Or.inr h

/-- **Distance-4 case, `x2 ~ q`: legs attach to `x2`, `q` or `r`** (Gemini hint, checked here). -/
theorem leg_attach_of_x2q {u w : α} (h2q : G.Adj x2 q) (hu : G.Adj v u) (hu1 : u ≠ x1)
    (nu1 : ¬ G.Adj u x1) (hup : u ≠ p) (hw : G.Adj u w) (dw : G.dist v w = 2) :
    G.Adj w x2 ∨ G.Adj w q ∨ G.Adj w r := by
  obtain ⟨hp1, n1q, n1r, n1z, n2r, n2z, n3z, n2p⟩ :=
    far4_facts hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
  by_contra hno
  push Not at hno
  obtain ⟨nw2, nwq, nwr⟩ := hno
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have nu2 : ¬ G.Adj u x2 := fun h' =>
    c4 hC4 hu h' e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nuq : ¬ G.Adj u q := fun h' =>
    c4 hC4 hu h' epq.symm ep.symm (ne_d (G := G) (c := v) (by omega)) hup
  have nw1 : ¬ G.Adj w x1 := fun h =>
    c4 hC4 hu hw h e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  -- induced path `w u v x1 x2 q r z`
  have := ip8 hw.symm hu.symm e01 e12 h2q eqr erz (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj')
  omega

/-- **Distance-4 case, `x3 ~ r`: legs attach to `x2`, `x3` or `r`** (Gemini hint, checked here). -/
theorem leg_attach_of_x3r {u w : α} (h3r : G.Adj x3 r) (hu : G.Adj v u) (hu1 : u ≠ x1)
    (nu1 : ¬ G.Adj u x1) (hw : G.Adj u w) (dw : G.dist v w = 2) :
    G.Adj w x2 ∨ G.Adj w x3 ∨ G.Adj w r := by
  obtain ⟨hp1, n1q, n1r, n1z, n2r, n2z, n3z, n2p⟩ :=
    far4_facts hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
  by_contra hno
  push Not at hno
  obtain ⟨nw2, nw3, nwr⟩ := hno
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have nu2 : ¬ G.Adj u x2 := fun h' =>
    c4 hC4 hu h' e12.symm e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  have nw1 : ¬ G.Adj w x1 := fun h =>
    c4 hC4 hu hw h e01.symm (ne_d (G := G) (c := v) (by omega)) hu1
  -- induced path `w u v x1 x2 x3 r z`
  have := ip8 hw.symm hu.symm e01 e12 e23 h3r erz (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj') (by nadj')
    (by nadj')
  omega

end D4

#print axioms adj_or_adj_of_far_x1_three
#print axioms eight_le_path_of_hex_leg
#print axioms eight_le_path_of_oct_leg
#print axioms chords_of_far_x1_four
#print axioms adj_x3_q_of_far_x1_three
#print axioms leg_attach_of_hex
#print axioms chords_of_far_x1_four'
#print axioms x2q_or_x3r
#print axioms leg_attach_of_x2q
#print axioms leg_attach_of_x3r

end OpenMath.K4Ecc4
