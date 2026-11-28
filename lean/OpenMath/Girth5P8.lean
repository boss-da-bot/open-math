import OpenMath.P6Free
import OpenMath.WOWII133

/-!
# Induced `P8` from minimum degree 3 and a pair of vertices at distance 4

* `eight_le_path_of_girth5`: a connected graph with no triangle and no `C4`, minimum degree `≥ 3`,
  and two vertices at distance `≥ 4` has an induced path on 8 vertices.
* `eight_le_path_of_dist_five`: a connected `C4`-free graph (triangles allowed) with minimum degree
  `≥ 3` and two vertices at distance `≥ 5` has an induced path on 8 vertices.
* `conjecture133_triangleFree_rad4`: WOWII 133 for connected triangle-free graphs with minimum
  degree `≥ 3`, `rad(G) = 4` and `l(G) ≤ 4` (part of the open radius-4 slice).

Proof found with Gemini 4 Neon (Nov 28 2026) and checked by hand; here it is checked by Lean.
Set-up: `q0 … q4` a shortest path, layers by distance from `q0`, two extra neighbours at each end,
and a two-case analysis of the second neighbours of `q0`'s extra neighbours.
-/

namespace OpenMath.Girth5P8

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- Eight vertices with the seven path edges and no other edges form an induced path. -/
lemma IP_eight {v0 v1 v2 v3 v4 v5 v6 v7 : α} (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n05 : ¬ G.Adj v0 v5) (n06 : ¬ G.Adj v0 v6) (n07 : ¬ G.Adj v0 v7) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5) (n16 : ¬ G.Adj v1 v6) (n17 : ¬ G.Adj v1 v7) (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n26 : ¬ G.Adj v2 v6) (n27 : ¬ G.Adj v2 v7) (n35 : ¬ G.Adj v3 v5) (n36 : ¬ G.Adj v3 v6) (n37 : ¬ G.Adj v3 v7) (n46 : ¬ G.Adj v4 v6) (n47 : ¬ G.Adj v4 v7) (n57 : ¬ G.Adj v5 v7) :
    IP G [v0, v1, v2, v3, v4, v5, v6, v7] := by
  have d02 : v0 ≠ v2 := fun h => n03 (by rw [h]; exact e23)
  have d03 : v0 ≠ v3 := fun h => n04 (by rw [h]; exact e34)
  have d04 : v0 ≠ v4 := fun h => n05 (by rw [h]; exact e45)
  have d05 : v0 ≠ v5 := fun h => n06 (by rw [h]; exact e56)
  have d06 : v0 ≠ v6 := fun h => n07 (by rw [h]; exact e67)
  have d07 : v0 ≠ v7 := fun h => n17 (by rw [← h]; exact e01.symm)
  have d13 : v1 ≠ v3 := fun h => n14 (by rw [h]; exact e34)
  have d14 : v1 ≠ v4 := fun h => n15 (by rw [h]; exact e45)
  have d15 : v1 ≠ v5 := fun h => n16 (by rw [h]; exact e56)
  have d16 : v1 ≠ v6 := fun h => n17 (by rw [h]; exact e67)
  have d17 : v1 ≠ v7 := fun h => n07 (by rw [← h]; exact e01)
  have d24 : v2 ≠ v4 := fun h => n25 (by rw [h]; exact e45)
  have d25 : v2 ≠ v5 := fun h => n26 (by rw [h]; exact e56)
  have d26 : v2 ≠ v6 := fun h => n27 (by rw [h]; exact e67)
  have d27 : v2 ≠ v7 := fun h => n17 (by rw [← h]; exact e12)
  have d35 : v3 ≠ v5 := fun h => n36 (by rw [h]; exact e56)
  have d36 : v3 ≠ v6 := fun h => n37 (by rw [h]; exact e67)
  have d37 : v3 ≠ v7 := fun h => n27 (by rw [← h]; exact e23)
  have d46 : v4 ≠ v6 := fun h => n47 (by rw [h]; exact e67)
  have d47 : v4 ≠ v7 := fun h => n37 (by rw [← h]; exact e34)
  have d57 : v5 ≠ v7 := fun h => n47 (by rw [← h]; exact e45)
  have d01 : v0 ≠ v1 := e01.ne
  have d12 : v1 ≠ v2 := e12.ne
  have d23 : v2 ≠ v3 := e23.ne
  have d34 : v3 ≠ v4 := e34.ne
  have d45 : v4 ≠ v5 := e45.ne
  have d56 : v5 ≠ v6 := e56.ne
  have d67 : v6 ≠ v7 := e67.ne
  have n02' : ¬ G.Adj v2 v0 := fun h => n02 h.symm
  have n03' : ¬ G.Adj v3 v0 := fun h => n03 h.symm
  have n04' : ¬ G.Adj v4 v0 := fun h => n04 h.symm
  have n05' : ¬ G.Adj v5 v0 := fun h => n05 h.symm
  have n06' : ¬ G.Adj v6 v0 := fun h => n06 h.symm
  have n07' : ¬ G.Adj v7 v0 := fun h => n07 h.symm
  have n13' : ¬ G.Adj v3 v1 := fun h => n13 h.symm
  have n14' : ¬ G.Adj v4 v1 := fun h => n14 h.symm
  have n15' : ¬ G.Adj v5 v1 := fun h => n15 h.symm
  have n16' : ¬ G.Adj v6 v1 := fun h => n16 h.symm
  have n17' : ¬ G.Adj v7 v1 := fun h => n17 h.symm
  have n24' : ¬ G.Adj v4 v2 := fun h => n24 h.symm
  have n25' : ¬ G.Adj v5 v2 := fun h => n25 h.symm
  have n26' : ¬ G.Adj v6 v2 := fun h => n26 h.symm
  have n27' : ¬ G.Adj v7 v2 := fun h => n27 h.symm
  have n35' : ¬ G.Adj v5 v3 := fun h => n35 h.symm
  have n36' : ¬ G.Adj v6 v3 := fun h => n36 h.symm
  have n37' : ¬ G.Adj v7 v3 := fun h => n37 h.symm
  have n46' : ¬ G.Adj v6 v4 := fun h => n46 h.symm
  have n47' : ¬ G.Adj v7 v4 := fun h => n47 h.symm
  have n57' : ¬ G.Adj v7 v5 := fun h => n57 h.symm
  refine ⟨by simp [d01, d02, d03, d04, d05, d06, d07, d12, d13, d14, d15, d16, d17, d23, d24, d25, d26, d27, d34, d35, d36, d37, d45, d46, d47, d56, d57, d67], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [e01, e12, e23, e34, e45, e56, e67, e01.symm, e12.symm, e23.symm, e34.symm, e45.symm, e56.symm, e67.symm, n02, n03, n04, n05, n06, n07, n13, n14, n15, n16, n17, n24, n25, n26, n27, n35, n36, n37, n46, n47, n57, n02', n03', n04', n05', n06', n07', n13', n14', n15', n16', n17', n24', n25', n26', n27', n35', n36', n37', n46', n47', n57']

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma c4 (hC4 : C4free G) {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : False :=
  hC4 ⟨a, b, c, d, hab.ne, hac, hda.ne.symm, hbc.ne, hbd, hcd.ne, hab, hbc, hcd, hda⟩

omit [DecidableEq α] in
lemma exists_two_nbrs (hδ : ∀ v, 3 ≤ G.degree v) (v p : α) :
    ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ a ≠ p ∧ b ≠ p := by
  classical
  have h : 1 < ((G.neighborFinset v).erase p).card := by
    have h1 := Finset.pred_card_le_card_erase (s := G.neighborFinset v) (a := p)
    rw [card_neighborFinset_eq_degree] at h1
    have := hδ v
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h
  simp only [Finset.mem_erase, mem_neighborFinset] at ha hb
  exact ⟨a, b, ha.2, hb.2, hab, ha.1, hb.1⟩

omit [DecidableEq α] in
/-- With minimum degree `≥ 3` and no `C4`, every vertex `v` has a neighbour other than `p`
that is not adjacent to `p` (for `p` adjacent to `v`). -/
lemma exists_nbr_nadj (hC4 : C4free G) (hδ : ∀ v, 3 ≤ G.degree v) {v p : α} (hvp : G.Adj v p) :
    ∃ a, G.Adj v a ∧ a ≠ p ∧ ¬ G.Adj a p := by
  obtain ⟨a, b, ha, hb, hab, hap, hbp⟩ := exists_two_nbrs hδ v p
  by_cases h1 : G.Adj a p
  · refine ⟨b, hb, hbp, fun h2 => c4 hC4 ha h1 h2.symm hb.symm hvp.ne hab⟩
  · exact ⟨a, ha, hap, h1⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma exists_geo (hG : G.Connected) {u w : α} (k : ℕ) (hk : k ≤ G.dist u w) :
    ∃ f : ℕ → α, f 0 = u ∧ (∀ i, i < k → G.Adj (f i) (f (i + 1))) ∧
      ∀ i, i ≤ k → G.dist u (f i) = i := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  exact ⟨p.getVert, p.getVert_zero, fun i hi => p.adj_getVert_succ (by omega),
    fun i hi => dist_start_getVert_of_shortest hG p hp (by omega)⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma dist_adj_le (hG : G.Connected) {c u v : α} (h : G.Adj u v) :
    G.dist c v ≤ G.dist c u + 1 := by
  have t := hG.dist_triangle (u := c) (v := u) (w := v)
  rw [dist_eq_one_iff_adj.mpr h] at t
  exact t

omit [DecidableRel G.Adj] in
lemma nadj_le (hG : G.Connected) {c u v : α} (h : G.dist c u + 2 ≤ G.dist c v) :
    ¬ G.Adj u v := nadj_of_dist hG rfl rfl (Or.inl h)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma ne_d {c u v : α} (h : G.dist c u ≠ G.dist c v) : u ≠ v := by
  rintro rfl; exact h rfl

/-- **Girth `≥ 5`, minimum degree `≥ 3`, two vertices at distance `≥ 4` give an induced `P8`.** -/
theorem eight_le_path_of_girth5 (hG : G.Connected) (hC4 : C4free G)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (hδ : ∀ v, 3 ≤ G.degree v) {u w : α} (huw : 4 ≤ G.dist u w) : 8 ≤ path G := by
  obtain ⟨f, hf0, hfa, hfd⟩ := exists_geo hG 4 huw
  set q0 := f 0 with hq0
  set q1 := f 1
  set q2 := f 2
  set q3 := f 3
  set q4 := f 4
  have e01 : G.Adj q0 q1 := hfa 0 (by omega)
  have e12 : G.Adj q1 q2 := hfa 1 (by omega)
  have e23 : G.Adj q2 q3 := hfa 2 (by omega)
  have e34 : G.Adj q3 q4 := hfa 3 (by omega)
  have D0 : G.dist q0 q0 = 0 := SimpleGraph.dist_self
  have D1 : G.dist q0 q1 = 1 := by have h := hfd 1 (by omega); rw [← hf0] at h; exact h
  have D2 : G.dist q0 q2 = 2 := by have h := hfd 2 (by omega); rw [← hf0] at h; exact h
  have D3 : G.dist q0 q3 = 3 := by have h := hfd 3 (by omega); rw [← hf0] at h; exact h
  have D4 : G.dist q0 q4 = 4 := by have h := hfd 4 (by omega); rw [← hf0] at h; exact h
  -- two extra neighbours at each end
  obtain ⟨a1, b1, ha1, hb1, hab, ha1q, hb1q⟩ := exists_two_nbrs hδ q0 q1
  obtain ⟨r1, r2, hr1, hr2, hr12, hr1q, hr2q⟩ := exists_two_nbrs hδ q4 q3
  have Da1 : G.dist q0 a1 = 1 := dist_eq_one_iff_adj.mpr ha1
  have Db1 : G.dist q0 b1 = 1 := dist_eq_one_iff_adj.mpr hb1
  have Dr1 : 3 ≤ G.dist q0 r1 := by have := dist_adj_le hG (c := q0) hr1.symm; omega
  have Dr2 : 3 ≤ G.dist q0 r2 := by have := dist_adj_le hG (c := q0) hr2.symm; omega
  -- facts about an extra neighbour `x` of `q0`
  have side : ∀ x, G.Adj q0 x → x ≠ q1 → ¬ G.Adj x q1 ∧ ¬ G.Adj x q2 := by
    intro x hx hxq
    refine ⟨fun h => hT e01 hx h.symm, fun h => c4 hC4 hx h e12.symm e01.symm ?_ hxq⟩
    exact ne_d (G := G) (c := q0) (by omega)
  -- facts about an extra neighbour `r` of `q4`
  have rside : ∀ r, G.Adj q4 r → r ≠ q3 → ¬ G.Adj q2 r ∧ ¬ G.Adj q3 r := by
    intro r hr hrq
    have Dr : 3 ≤ G.dist q0 r := by have := dist_adj_le hG (c := q0) hr.symm; omega
    refine ⟨fun h => c4 hC4 h hr.symm e34.symm e23.symm (ne_d (G := G) (c := q0) (by omega)) hrq,
      fun h => hT e34.symm hr h⟩
  -- a vertex adjacent to both `r1` and `r2` gives a `C4` through `q4`
  have pick_r : ∀ x, G.dist q0 x ≤ 2 → ∃ r, G.Adj q4 r ∧ r ≠ q3 ∧ 3 ≤ G.dist q0 r ∧ ¬ G.Adj x r := by
    intro x hx
    by_cases h1 : G.Adj x r1
    · refine ⟨r2, hr2, hr2q, Dr2, fun h2 => c4 hC4 h1 hr1.symm hr2 h2.symm ?_ hr12⟩
      exact ne_d (G := G) (c := q0) (by omega)
    · exact ⟨r1, hr1, hr1q, Dr1, h1⟩
  have xa := side a1 ha1 ha1q
  have xb := side b1 hb1 hb1q
  -- second neighbours of `a1` and `b1`
  obtain ⟨c, d, hc, hd, hcd, hcq, hdq⟩ := exists_two_nbrs hδ a1 q0
  obtain ⟨c', d', hc', hd', hcd', hcq', hdq'⟩ := exists_two_nbrs hδ b1 q0
  have D2le : ∀ x y, G.Adj q0 x → G.Adj x y → G.dist q0 y ≤ 2 := by
    intro x y hx hy
    have := dist_adj_le hG (c := q0) hy
    rw [dist_eq_one_iff_adj.mpr hx] at this
    exact this
  -- Case 1 builder: a second neighbour `x2` of `x1` avoiding `q2, q3`
  have case1 : ∀ x1 x2, G.Adj q0 x1 → x1 ≠ q1 → G.Adj x1 x2 → x2 ≠ q0 →
      ¬ G.Adj x2 q2 → ¬ G.Adj x2 q3 → 8 ≤ path G := by
    intro x1 x2 hx1 hx1q hx2 hx2q n2 n3
    obtain ⟨n11, n12⟩ := side x1 hx1 hx1q
    have Dx1 : G.dist q0 x1 = 1 := dist_eq_one_iff_adj.mpr hx1
    have Dx2 : G.dist q0 x2 ≤ 2 := D2le x1 x2 hx1 hx2
    obtain ⟨r, hr, hrq, Dr, nxr⟩ := pick_r x2 Dx2
    obtain ⟨n2r, n3r⟩ := rside r hr hrq
    have nx2q0 : ¬ G.Adj x2 q0 := fun h => hT hx1.symm hx2 h.symm
    have nx2q1 : ¬ G.Adj x2 q1 := by
      intro h
      exact c4 hC4 hx2 h e01.symm hx1 hx1q hx2q
    have L := IP_eight (G := G) hx2.symm hx1.symm e01 e12 e23 e34 hr
      nx2q0 nx2q1 n2 n3 (nadj_le hG (c := q0) (by omega)) nxr
      n11 n12 (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
      (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
      (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
      (nadj_le hG (c := q0) (by omega)) n2r
      n3r
    have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
    simpa using this
  by_cases A1 : ∃ x1 x2, G.Adj q0 x1 ∧ x1 ≠ q1 ∧ G.Adj x1 x2 ∧ x2 ≠ q0 ∧ ¬ G.Adj x2 q2 ∧
      ¬ G.Adj x2 q3
  · obtain ⟨x1, x2, h1, h2, h3, h4, h5, h6⟩ := A1
    exact case1 x1 x2 h1 h2 h3 h4 h5 h6
  push Not at A1
  -- Case 2: every second neighbour hits `q2` or `q3`
  have hit : ∀ x1 x2, G.Adj q0 x1 → x1 ≠ q1 → G.Adj x1 x2 → x2 ≠ q0 → G.Adj x2 q2 ∨ G.Adj x2 q3 := by
    intro x1 x2 h1 h2 h3 h4
    by_contra h
    push Not at h
    exact h.2 (A1 x1 x2 h1 h2 h3 h4 h.1)
  -- `a1` has a second neighbour `va` adjacent to `q3`
  obtain ⟨va, hva, hvaq, hva3⟩ : ∃ va, G.Adj a1 va ∧ va ≠ q0 ∧ G.Adj va q3 := by
    by_cases h : G.Adj c q3
    · exact ⟨c, hc, hcq, h⟩
    by_cases h' : G.Adj d q3
    · exact ⟨d, hd, hdq, h'⟩
    exfalso
    have hc2 := (hit a1 c ha1 ha1q hc hcq).resolve_right h
    have hd2 := (hit a1 d ha1 ha1q hd hdq).resolve_right h'
    exact c4 hC4 hc hc2 hd2.symm hd.symm (ne_d (G := G) (c := q0) (by omega)) hcd
  -- `b1` has a second neighbour `ub` adjacent to `q2`
  obtain ⟨ub, hub, hubq, hub2⟩ : ∃ ub, G.Adj b1 ub ∧ ub ≠ q0 ∧ G.Adj ub q2 := by
    by_cases h : G.Adj c' q2
    · exact ⟨c', hc', hcq', h⟩
    by_cases h' : G.Adj d' q2
    · exact ⟨d', hd', hdq', h'⟩
    exfalso
    have hc3 := (hit b1 c' hb1 hb1q hc' hcq').resolve_left h
    have hd3 := (hit b1 d' hb1 hb1q hd' hdq').resolve_left h'
    have Db1' : G.dist q0 b1 = 1 := Db1
    exact c4 hC4 hc' hc3 hd3.symm hd'.symm (ne_d (G := G) (c := q0) (by omega)) hcd'
  have Dva : G.dist q0 va ≤ 2 := D2le a1 va ha1 hva
  have Dub : G.dist q0 ub ≤ 2 := D2le b1 ub hb1 hub
  obtain ⟨r, hr, hrq, Dr, nur⟩ := pick_r ub Dub
  obtain ⟨n2r, n3r⟩ := rside r hr hrq
  have nab1 : ¬ G.Adj b1 a1 := fun h => hT ha1 hb1 h.symm
  have nub0 : ¬ G.Adj ub q0 := fun h => hT hb1.symm hub h.symm
  have nua : ¬ G.Adj ub a1 := fun h => c4 hC4 h ha1.symm hb1 hub hubq hab
  have nuva : ¬ G.Adj ub va := fun h =>
    c4 hC4 h hva3 e23.symm hub2.symm (ne_d (G := G) (c := q0) (by omega)) (fun h' => xa.2 (h' ▸ hva))
  have nu3 : ¬ G.Adj ub q3 := fun h => hT hub2.symm e23 h
  have nbva : ¬ G.Adj b1 va := fun h => c4 hC4 h hva.symm ha1.symm hb1 hab.symm hvaq
  have n0va : ¬ G.Adj q0 va := fun h => hT ha1.symm hva h
  have nvar : ¬ G.Adj va r := fun h => c4 hC4 hva3 e34 hr h.symm (ne_d (G := G) (c := q0) (by omega)) hrq.symm
  have L := IP_eight (G := G) hub.symm hb1.symm ha1 hva hva3 e34 hr
    nub0 nua nuva nu3 (nadj_le hG (c := q0) (by omega)) nur
    nab1 nbva (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    n0va (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega)) nvar
    n3r
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
  simpa using this

/-- **`C4`-free (triangles allowed), minimum degree `≥ 3`, two vertices at distance `≥ 5` give an
induced `P8`.** -/
theorem eight_le_path_of_dist_five (hG : G.Connected) (hC4 : C4free G)
    (hδ : ∀ v, 3 ≤ G.degree v) {u w : α} (huw : 5 ≤ G.dist u w) : 8 ≤ path G := by
  obtain ⟨f, hf0, hfa, hfd⟩ := exists_geo hG 5 huw
  set q0 := f 0 with hq0
  set q1 := f 1
  set q2 := f 2
  set q3 := f 3
  set q4 := f 4
  set q5 := f 5
  have e01 : G.Adj q0 q1 := hfa 0 (by omega)
  have e12 : G.Adj q1 q2 := hfa 1 (by omega)
  have e23 : G.Adj q2 q3 := hfa 2 (by omega)
  have e34 : G.Adj q3 q4 := hfa 3 (by omega)
  have e45 : G.Adj q4 q5 := hfa 4 (by omega)
  have D0 : G.dist q0 q0 = 0 := SimpleGraph.dist_self
  have D1 : G.dist q0 q1 = 1 := by have h := hfd 1 (by omega); rw [← hf0] at h; exact h
  have D2 : G.dist q0 q2 = 2 := by have h := hfd 2 (by omega); rw [← hf0] at h; exact h
  have D3 : G.dist q0 q3 = 3 := by have h := hfd 3 (by omega); rw [← hf0] at h; exact h
  have D4 : G.dist q0 q4 = 4 := by have h := hfd 4 (by omega); rw [← hf0] at h; exact h
  have D5 : G.dist q0 q5 = 5 := by have h := hfd 5 (by omega); rw [← hf0] at h; exact h
  obtain ⟨y, hy, hyq, nyq⟩ := exists_nbr_nadj hC4 hδ e01
  obtain ⟨x, hx, hxq, nxq⟩ := exists_nbr_nadj hC4 hδ e45.symm
  have Dy : G.dist q0 y = 1 := dist_eq_one_iff_adj.mpr hy
  have Dx : 4 ≤ G.dist q0 x := by have := dist_adj_le hG (c := q0) hx.symm; omega
  have ny2 : ¬ G.Adj y q2 := fun h => c4 hC4 hy h e12.symm e01.symm (ne_d (G := G) (c := q0) (by omega)) hyq
  have n3x : ¬ G.Adj q3 x := fun h =>
    c4 hC4 e34 e45 hx h.symm (ne_d (G := G) (c := q0) (by omega)) hxq.symm
  have n4x : ¬ G.Adj q4 x := fun h => nxq h.symm
  have L := IP_eight (G := G) hy.symm e01 e12 e23 e34 e45 hx
    (fun h => nyq h) ny2 (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega)) (nadj_le hG (c := q0) (by omega))
    (nadj_le hG (c := q0) (by omega)) n3x
    n4x
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
  simpa using this

omit [DecidableEq α] [DecidableRel G.Adj] in
/-- A connected graph has two vertices at distance `rad(G)`. -/
lemma exists_dist_ge_radius [Nonempty α] (hG : G.Connected) :
    ∃ u w : α, G.radius.toNat ≤ G.dist u w := by
  obtain ⟨u⟩ := (inferInstance : Nonempty α)
  obtain ⟨w, hw⟩ := OpenMath.Chung.exists_dist_eq_eccent hG u
  exact ⟨u, w, hw ▸ OpenMath.Chung.radius_toNat_le_eccent_toNat hG u⟩

/-- **WOWII 133 for connected triangle-free graphs with minimum degree `≥ 3`, `rad(G) = 4` and
`l(G) ≤ 4`.** (Part of the open radius-4 slice `3 < l ≤ 4`, `rad = 4`.) -/
theorem conjecture133_triangleFree_rad4 [Nontrivial α] (h : G.Connected)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (hδ : ∀ v, 3 ≤ G.degree v) (hl : l G ≤ 4) (h4 : G.radius.toNat = 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  obtain ⟨u, w, huw⟩ := exists_dist_ge_radius h
  have h8 := eight_le_path_of_girth5 h hC hT hδ (u := u) (w := w) (by omega)
  have h8' : (8 : ℝ) ≤ path G := by exact_mod_cast h8
  have : (rad : ℝ) = 4 := by simp [rad, h4]
  linarith

end OpenMath.Girth5P8

#print axioms OpenMath.Girth5P8.eight_le_path_of_girth5
#print axioms OpenMath.Girth5P8.eight_le_path_of_dist_five
#print axioms OpenMath.Girth5P8.conjecture133_triangleFree_rad4
