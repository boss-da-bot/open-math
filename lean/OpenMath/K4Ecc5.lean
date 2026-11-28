import OpenMath.TwoGeodesics
import OpenMath.K4Reduction

/-!
# (K4) at vertices of eccentricity `≥ 5`

Setting: `G` connected, `C4`-free, no induced `P8` (`path G < 8`), every vertex has eccentricity
`≥ 4` (`rad(G) ≥ 4`). A *(K4) configuration* at `v` is a set `I` of `≥ 4` pairwise non-adjacent
neighbours of `v`, none of them clique-like.

* `false_of_K4_ecc_ge_five`: no vertex of eccentricity `≥ 5` carries a (K4) configuration.

Proof. Let `v x1 x2 x3 x4 x5` be a shortest path (eccentricity `6` is `eight_le_path_of_ecc6`).
Call `u ∈ I` *good* if `u ≠ x1`, `u ≁ x1`; at least `3` members of `I` are good. Every good `u` has
a neighbour `w` at distance `2` from `v`, and every such `w` is adjacent to `x3` (`adj_x3`, from the
two-geodesic lemmas). Then every vertex is within distance `3` of `x2`, layer by layer from `v`
(`dist_x2_le_L2/L3/L4`, plus a bottleneck argument for layer 5: two members of `I` good for both
geodesics force every shortest path to a layer-5 vertex through `x3`). This contradicts
`ecc(x2) ≥ 4`. Each step either gives the distance bound or an explicit induced `P8`.
-/

namespace OpenMath.K4Ecc5

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8 OpenMath.TwoGeodesics
  OpenMath.K4Reduction

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

set_option hygiene false in
/-- Non-adjacency from a hypothesis (either orientation) or from distances to `v`. -/
macro "nadj" : tactic => `(tactic| first
  | assumption
  | exact fun h => absurd h.symm (by assumption)
  | exact nadj_le hG (c := v) (by omega)
  | exact fun h => nadj_le hG (c := v) (by omega) h.symm)

lemma ip8 {v0 v1 v2 v3 v4 v5 v6 v7 : α} (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2)
    (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6)
    (e67 : G.Adj v6 v7) (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4)
    (n05 : ¬ G.Adj v0 v5) (n06 : ¬ G.Adj v0 v6) (n07 : ¬ G.Adj v0 v7) (n13 : ¬ G.Adj v1 v3)
    (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5) (n16 : ¬ G.Adj v1 v6) (n17 : ¬ G.Adj v1 v7)
    (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n26 : ¬ G.Adj v2 v6) (n27 : ¬ G.Adj v2 v7)
    (n35 : ¬ G.Adj v3 v5) (n36 : ¬ G.Adj v3 v6) (n37 : ¬ G.Adj v3 v7) (n46 : ¬ G.Adj v4 v6)
    (n47 : ¬ G.Adj v4 v7) (n57 : ¬ G.Adj v5 v7) : 8 ≤ path G := by
  classical
  have L := IP_eight (G := G) e01 e12 e23 e34 e45 e56 e67 n02 n03 n04 n05 n06 n07 n13 n14 n15 n16
    n17 n24 n25 n26 n27 n35 n36 n37 n46 n47 n57
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP L)
  simpa using this

omit [Fintype α] [DecidableEq α] in
lemma dle (hG : G.Connected) {c a b : α} (h : G.Adj a b) {k : ℕ} (hk : G.dist c a ≤ k) :
    G.dist c b ≤ k + 1 := (dist_adj_le hG h).trans (by omega)

omit [Fintype α] [DecidableEq α] in
lemma exists_geo_to (hG : G.Connected) (u w : α) :
    ∃ f : ℕ → α, f 0 = u ∧ f (G.dist u w) = w ∧
      (∀ i, i < G.dist u w → G.Adj (f i) (f (i + 1))) ∧
      ∀ i, i ≤ G.dist u w → G.dist u (f i) = i := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u w
  refine ⟨p.getVert, p.getVert_zero, ?_, fun i hi => p.adj_getVert_succ (by omega),
    fun i hi => dist_start_getVert_of_shortest hG p hp (by omega)⟩
  rw [← hp]; exact p.getVert_length

omit [Fintype α] [DecidableEq α] in
lemma geo2 (hG : G.Connected) {v y : α} (h : G.dist v y = 2) :
    ∃ p, G.Adj v p ∧ G.Adj p y ∧ G.dist v p = 1 := by
  obtain ⟨f, hf0, hfy, hfa, hfd⟩ := exists_geo_to hG v y
  rw [h] at hfy hfa hfd
  refine ⟨f 1, ?_, ?_, hfd 1 (by omega)⟩
  · have := hfa 0 (by omega); rwa [hf0] at this
  · have : G.Adj (f 1) (f 2) := hfa 1 (by omega); rwa [hfy] at this

omit [Fintype α] [DecidableEq α] in
lemma geo3 (hG : G.Connected) {v y : α} (h : G.dist v y = 3) :
    ∃ p q, G.Adj v p ∧ G.Adj p q ∧ G.Adj q y ∧ G.dist v p = 1 ∧ G.dist v q = 2 := by
  obtain ⟨f, hf0, hfy, hfa, hfd⟩ := exists_geo_to hG v y
  rw [h] at hfy hfa hfd
  refine ⟨f 1, f 2, ?_, hfa 1 (by omega), ?_, hfd 1 (by omega), hfd 2 (by omega)⟩
  · have := hfa 0 (by omega); rwa [hf0] at this
  · have : G.Adj (f 2) (f 3) := hfa 2 (by omega); rwa [hfy] at this

omit [Fintype α] [DecidableEq α] in
lemma geo4 (hG : G.Connected) {v y : α} (h : G.dist v y = 4) :
    ∃ p q r, G.Adj v p ∧ G.Adj p q ∧ G.Adj q r ∧ G.Adj r y ∧ G.dist v p = 1 ∧
      G.dist v q = 2 ∧ G.dist v r = 3 := by
  obtain ⟨f, hf0, hfy, hfa, hfd⟩ := exists_geo_to hG v y
  rw [h] at hfy hfa hfd
  refine ⟨f 1, f 2, f 3, ?_, hfa 1 (by omega), hfa 2 (by omega), ?_, hfd 1 (by omega),
    hfd 2 (by omega), hfd 3 (by omega)⟩
  · have := hfa 0 (by omega); rwa [hf0] at this
  · have : G.Adj (f 3) (f 4) := hfa 3 (by omega); rwa [hfy] at this

omit [Fintype α] [DecidableEq α] in
lemma geo5 (hG : G.Connected) {v y : α} (h : G.dist v y = 5) :
    ∃ p q r s, G.Adj v p ∧ G.Adj p q ∧ G.Adj q r ∧ G.Adj r s ∧ G.Adj s y ∧ G.dist v p = 1 ∧
      G.dist v q = 2 ∧ G.dist v r = 3 ∧ G.dist v s = 4 := by
  obtain ⟨f, hf0, hfy, hfa, hfd⟩ := exists_geo_to hG v y
  rw [h] at hfy hfa hfd
  refine ⟨f 1, f 2, f 3, f 4, ?_, hfa 1 (by omega), hfa 2 (by omega), hfa 3 (by omega), ?_,
    hfd 1 (by omega), hfd 2 (by omega), hfd 3 (by omega), hfd 4 (by omega)⟩
  · have := hfa 0 (by omega); rwa [hf0] at this
  · have : G.Adj (f 4) (f 5) := hfa 4 (by omega); rwa [hfy] at this

omit [Fintype α] [DecidableEq α] in
/-- A non-clique-like neighbour `u` of `v` has a neighbour at distance `2` from `v`. -/
lemma exists_far_nbr (hG : G.Connected) (hC4 : C4free G) {v u : α} (hu : G.Adj v u)
    (hL : ¬ CliqueLike G u) : ∃ w, G.Adj u w ∧ G.dist v w = 2 := by
  simp only [CliqueLike, not_forall] at hL
  obtain ⟨x, y, hx, hy, hxy, nxy⟩ := hL
  have dvu : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  have hx2 : G.dist v x ≤ 2 := by have := dist_adj_le hG (c := v) hx; omega
  have hy2 : G.dist v y ≤ 2 := by have := dist_adj_le hG (c := v) hy; omega
  by_cases hdx : G.dist v x = 2
  · exact ⟨x, hx, hdx⟩
  by_cases hdy : G.dist v y = 2
  · exact ⟨y, hy, hdy⟩
  exfalso
  have key : ∀ z, G.dist v z ≤ 2 → G.dist v z ≠ 2 → z = v ∨ G.Adj v z := by
    intro z h1 h2
    rcases Nat.lt_or_ge (G.dist v z) 1 with h | h
    · left; exact ((hG.dist_eq_zero_iff).mp (by omega)).symm
    · right; exact dist_eq_one_iff_adj.mp (by omega)
  rcases key x hx2 hdx with hxv | hvx <;> rcases key y hy2 hdy with hyv | hvy
  · exact hxy (hxv.trans hyv.symm)
  · exact nxy (by rw [hxv]; exact hvy)
  · exact nxy (by rw [hyv]; exact hvx.symm)
  · exact c4 hC4 hvx hx.symm hy hvy.symm hu.ne hxy

omit [Fintype α] [DecidableEq α] in
lemma bad_unique (hC4 : C4free G) {v x a b : α} (hx : G.Adj v x) (ha : G.Adj v a)
    (hb : G.Adj v b) (nab : ¬ G.Adj a b) (hA : a = x ∨ G.Adj a x) (hB : b = x ∨ G.Adj b x) :
    a = b := by
  by_contra hab
  rcases hA with h1 | h1 <;> rcases hB with h2 | h2
  · exact hab (h1.trans h2.symm)
  · exact nab (by rw [h1]; exact h2.symm)
  · exact nab (by rw [h2]; exact h1)
  · exact c4 hC4 ha h1 h2.symm hb.symm hx.ne hab

omit [Fintype α] in
lemma exists_avoid (S : Finset α) (hS : 3 ≤ S.card) (A B : α → Prop)
    (hA : ∀ a ∈ S, ∀ b ∈ S, A a → A b → a = b) (hB : ∀ a ∈ S, ∀ b ∈ S, B a → B b → a = b) :
    ∃ u ∈ S, ¬ A u ∧ ¬ B u := by
  classical
  by_contra hno
  push Not at hno
  have h1 : (S.filter A).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hA a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2
  have h2 : (S.filter B).card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb =>
    hB a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp ha).2
      (Finset.mem_filter.mp hb).2
  have hsub : S ⊆ S.filter A ∪ S.filter B := by
    intro u hu
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : A u
    · exact Or.inl ⟨hu, h⟩
    · exact Or.inr ⟨hu, hno u hu h⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

omit [Fintype α] in
open Classical in
/-- In a (K4) set, at least `|I| - 1` members are good for `x` (`≠ x`, `≁ x`). -/
lemma card_good (hC4 : C4free G) {v x : α} (hx : G.Adj v x) (I : Finset α)
    (hIv : ∀ a ∈ I, G.Adj v a) (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    I.card ≤ (I.filter (fun a => a ≠ x ∧ ¬ G.Adj a x)).card + 1 := by
  classical
  have h1 : (I.filter (fun a => a = x ∨ G.Adj a x)).card ≤ 1 := Finset.card_le_one.mpr
    fun a ha b hb => by
      rw [Finset.mem_filter] at ha hb
      exact bad_unique hC4 hx (hIv a ha.1) (hIv b hb.1) (hind a ha.1 b hb.1) ha.2 hb.2
  have hsub : I ⊆ I.filter (fun a => a ≠ x ∧ ¬ G.Adj a x) ∪ I.filter (fun a => a = x ∨ G.Adj a x) := by
    intro a ha
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases h : a = x ∨ G.Adj a x
    · exact Or.inr ⟨ha, h⟩
    · exact Or.inl ⟨ha, not_or.mp h⟩
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  omega

omit [Fintype α] in
open Classical in
/-- Two members of a (K4) set that are good for both `x` and `y`. -/
lemma two_good (hC4 : C4free G) {v x y : α} (hx : G.Adj v x) (hy : G.Adj v y) (I : Finset α)
    (hI4 : 4 ≤ I.card) (hIv : ∀ a ∈ I, G.Adj v a) (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) :
    ∃ a ∈ I, ∃ b ∈ I, a ≠ b ∧ (a ≠ x ∧ ¬ G.Adj a x) ∧ (a ≠ y ∧ ¬ G.Adj a y) ∧
      (b ≠ x ∧ ¬ G.Adj b x) ∧ (b ≠ y ∧ ¬ G.Adj b y) := by
  classical
  have bx : (I.filter (fun a => a = x ∨ G.Adj a x)).card ≤ 1 := Finset.card_le_one.mpr
    fun a ha b hb => by
      rw [Finset.mem_filter] at ha hb
      exact bad_unique hC4 hx (hIv a ha.1) (hIv b hb.1) (hind a ha.1 b hb.1) ha.2 hb.2
  have by' : (I.filter (fun a => a = y ∨ G.Adj a y)).card ≤ 1 := Finset.card_le_one.mpr
    fun a ha b hb => by
      rw [Finset.mem_filter] at ha hb
      exact bad_unique hC4 hy (hIv a ha.1) (hIv b hb.1) (hind a ha.1 b hb.1) ha.2 hb.2
  set T := I.filter (fun a => (a ≠ x ∧ ¬ G.Adj a x) ∧ (a ≠ y ∧ ¬ G.Adj a y)) with hT
  have hsub : I ⊆ T ∪ I.filter (fun a => a = x ∨ G.Adj a x) ∪
      I.filter (fun a => a = y ∨ G.Adj a y) := by
    intro a ha
    simp only [hT, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : a = x ∨ G.Adj a x
    · exact Or.inl (Or.inr ⟨ha, h1⟩)
    by_cases h2 : a = y ∨ G.Adj a y
    · exact Or.inr ⟨ha, h2⟩
    exact Or.inl (Or.inl ⟨ha, not_or.mp h1, not_or.mp h2⟩)
  have h := (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hT2 : 1 < T.card := by omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hT2
  rw [hT, Finset.mem_filter] at ha hb
  exact ⟨a, ha.1, b, hb.1, hab, ha.2.1, ha.2.2, hb.2.1, hb.2.2⟩

/-- **Good neighbours attach to `x3`.** -/
lemma adj_x3 (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    {v x1 x2 x3 x4 x5 u u' w : α}
    (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v x4 = 4)
    (d5 : G.dist v x5 = 5)
    (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4)
    (e45 : G.Adj x4 x5) (hu : G.Adj v u) (hu' : G.Adj v u') (huu : u ≠ u') (nuu : ¬ G.Adj u u')
    (hup : u ≠ x1) (nup : ¬ G.Adj u x1) (hup' : u' ≠ x1) (hw : G.Adj u w)
    (dw : G.dist v w = 2) : G.Adj w x3 := by
  by_contra hw3
  have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
  by_cases hw2 : G.Adj w x2
  · have := eight_le_path_of_far_tri hG hC4 d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 hu hu' huu nuu
      hup hup' hw dw hw2 hw3
    omega
  · have := eight_le_path_of_geodesics_52 hG hC4 d1 d2 d3 d4 d5 du dw e01 e12 e23 e34 e45 hu hw
      hup.symm (fun h => nup h.symm) (fun h => hw2 h.symm) (fun h => hw3 h.symm)
    omega

/-- `∃ w`, a far neighbour of `u` adjacent to `z`. -/
def HasW (G : SimpleGraph α) (v z u : α) : Prop := ∃ w, G.Adj u w ∧ G.dist v w = 2 ∧ G.Adj z w

omit [Fintype α] [DecidableEq α] in
lemma w_ne (hC4 : C4free G) {v a b w w' : α} (ha : G.Adj v a) (hb : G.Adj v b) (hab : a ≠ b)
    (hw : G.Adj a w) (hw' : G.Adj b w') (dw : G.dist v w = 2) : w ≠ w' := by
  intro h
  rw [← h] at hw'
  exact c4 hC4 ha hw hw'.symm hb.symm (fun h' => by rw [← h', SimpleGraph.dist_self] at dw; omega)
    hab

section Layers

set_option linter.unusedSectionVars false

variable (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8) {v x1 x2 x3 x4 x5 : α}
  (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v x4 = 4)
  (d5 : G.dist v x5 = 5)
  (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 x4)
  (e45 : G.Adj x4 x5) {S : Finset α} (hS3 : 3 ≤ S.card) (hSv : ∀ a ∈ S, G.Adj v a)
  (hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (hSg : ∀ a ∈ S, a ≠ x1 ∧ ¬ G.Adj a x1)
  (hSw : ∀ a ∈ S, ∃ w, G.Adj a w ∧ G.dist v w = 2)
  (hSx3 : ∀ a ∈ S, ∀ w, G.Adj a w → G.dist v w = 2 → G.Adj w x3)

include hC4 hSv hSx3 in
omit [Fintype α] [DecidableEq α] in
lemma hasW_unique {z : α} (hz : z ≠ x3) :
    ∀ a ∈ S, ∀ b ∈ S, HasW G v z a → HasW G v z b → a = b := by
  intro a ha b hb ⟨w, hw, dw, hzw⟩ ⟨w', hw', dw', hzw'⟩
  by_contra hab
  exact c4 hC4 hzw (hSx3 a ha w hw dw) (hSx3 b hb w' hw' dw').symm hzw'.symm hz
    (w_ne hC4 (hSv a ha) (hSv b hb) hab hw hw' dw)

include hG hC4 hP d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 hS3 hSv hSind hSg hSw hSx3 in
/-- `x2` is the only neighbour of `x1` at distance `2` from `v`. -/
lemma x1_nbr_eq {s : α} (hs : G.Adj x1 s) (ds : G.dist v s = 2) : s = x2 := by
  by_contra hne
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  obtain ⟨u, hu, hu1, -⟩ := exists_avoid S hS3 (fun _ => False) (fun _ => False)
    (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
  obtain ⟨u', hu', hu'1, -⟩ := exists_avoid S hS3 (· = u) (· = u)
    (fun a _ b _ h1 h2 => h1.trans h2.symm) (fun a _ b _ h1 h2 => h1.trans h2.symm)
  have key : ∀ a ∈ S, ∀ w, G.Adj a w → G.dist v w = 2 → G.Adj s w := by
    intro a ha w hw dw
    by_contra nsw
    have hva := hSv a ha
    have da : G.dist v a = 1 := dist_eq_one_iff_adj.mpr hva
    obtain ⟨ha1, na1⟩ := hSg a ha
    have nsa : ¬ G.Adj s a := fun h =>
      c4 hC4 e01 hs h hva.symm (ne_d (G := G) (c := v) (by omega)) ha1.symm
    have nsx3 : ¬ G.Adj s x3 := fun h =>
      c4 hC4 e12 e23 h.symm hs.symm (ne_d (G := G) (c := v) (by omega)) (fun h' => hne h'.symm)
    have nx1w : ¬ G.Adj x1 w := fun h =>
      c4 hC4 e01 h hw.symm hva.symm (ne_d (G := G) (c := v) (by omega)) ha1.symm
    have := ip8 hs.symm e01.symm hva hw (hSx3 a ha w hw dw) e34 e45 (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
    omega
  obtain ⟨w, hw, dw⟩ := hSw u hu
  obtain ⟨w', hw', dw'⟩ := hSw u' hu'
  have hww := w_ne hC4 (hSv u hu) (hSv u' hu') (fun h => hu'1 h.symm) hw hw' dw
  exact c4 hC4 (key u hu w hw dw) (hSx3 u hu w hw dw) (hSx3 u' hu' w' hw' dw').symm
    (key u' hu' w' hw' dw').symm (ne_d (G := G) (c := v) (by omega)) hww

include hG hC4 hP d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 in
lemma dist_x2_le_L2 {y : α} (hy : G.dist v y = 2) : G.dist x2 y ≤ 3 := by
  obtain ⟨p, ep, epy, dp⟩ := geo2 hG hy
  have b0 : G.dist x2 x2 ≤ 0 := by simp
  have c1 := dle hG e12.symm b0
  by_contra hc
  by_cases hp1 : p = x1
  · rw [hp1] at epy; have := dle hG epy c1; omega
  by_cases hpa : G.Adj p x1
  · have := dle hG epy (dle hG hpa.symm c1); omega
  by_cases y2 : G.Adj y x2
  · have := dle hG y2.symm b0; omega
  by_cases y3 : G.Adj y x3
  · have := dle hG y3.symm (dle hG e23 b0); omega
  have := eight_le_path_of_geodesics_52 hG hC4 d1 d2 d3 d4 d5 dp hy e01 e12 e23 e34 e45 ep epy
    (fun h => hp1 h.symm) (fun h => hpa h.symm) (fun h => y2 h.symm) (fun h => y3 h.symm)
  omega

include hG hC4 hP d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 hS3 hSv hSind hSg hSw hSx3 in
lemma dist_x2_le_L3 {y : α} (hy : G.dist v y = 3) : G.dist x2 y ≤ 3 := by
  classical
  obtain ⟨p, q, ep, epq, eqy, dp, dq⟩ := geo3 hG hy
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have b0 : G.dist x2 x2 ≤ 0 := by simp
  have c1 := dle hG e12.symm b0
  have c3 := dle hG e23 b0
  have c4' := dle hG e34 c3
  by_contra hc
  have nq2 : ¬ G.Adj q x2 := fun h => by have := dle hG eqy (dle hG h.symm b0); omega
  have ny2 : ¬ G.Adj y x2 := fun h => by have := dle hG h.symm b0; omega
  have nq3 : ¬ G.Adj q x3 := fun h => by have := dle hG eqy (dle hG h.symm c3); omega
  have ny3 : ¬ G.Adj y x3 := fun h => by have := dle hG h.symm c3; omega
  have ny4 : ¬ G.Adj y x4 := fun h => by have := dle hG h.symm c4'; omega
  by_cases hp1 : p = x1
  · rw [hp1] at epq; have := dle hG eqy (dle hG epq c1); omega
  by_cases hpa : G.Adj p x1
  · have hq3 : q ≠ x3 := ne_d (G := G) (c := v) (by omega)
    obtain ⟨u, hu, hAu, -⟩ := exists_avoid S hS3 (HasW G v q) (HasW G v q)
      (hasW_unique hC4 hSv hSx3 hq3) (hasW_unique hC4 hSv hSx3 hq3)
    obtain ⟨w, hw, dw⟩ := hSw u hu
    have hvu := hSv u hu
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
    obtain ⟨hu1, nu1⟩ := hSg u hu
    have hw3 := hSx3 u hu w hw dw
    have hpu : p ≠ u := fun h => nu1 (h ▸ hpa)
    have nqw : ¬ G.Adj q w := fun h => hAu ⟨w, hw, dw, h⟩
    have nyw : ¬ G.Adj y w := fun h => by have := dle hG h.symm (dle hG hw3.symm c3); omega
    have nqu : ¬ G.Adj q u := fun h =>
      c4 hC4 ep epq h hvu.symm (ne_d (G := G) (c := v) (by omega)) hpu
    have npu : ¬ G.Adj p u := fun h =>
      c4 hC4 hpa e01.symm hvu h.symm (ne_d (G := G) (c := v) (by omega)) hu1.symm
    have npw : ¬ G.Adj p w := fun h =>
      c4 hC4 ep h hw.symm hvu.symm (ne_d (G := G) (c := v) (by omega)) hpu
    have := ip8 eqy.symm epq.symm ep.symm hvu hw hw3 e34 (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
    omega
  have := eight_le_path_of_geodesics_43 hG hC4 d1 d2 d3 d4 dp dq hy e01 e12 e23 e34 ep epq eqy
    (fun h => hp1 h.symm) (fun h => hpa h.symm) (fun h => nq2 h.symm) (fun h => ny2 h.symm)
    (fun h => nq3 h.symm) (fun h => ny3 h.symm) (fun h => ny4 h.symm)
  omega

include hG hC4 hP d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 hS3 hSv hSind hSg hSw hSx3 in
lemma dist_x2_le_L4 {y : α} (hy : G.dist v y = 4) : G.dist x2 y ≤ 3 := by
  classical
  obtain ⟨p, q, r, ep, epq, eqr, ery, dp, dq, dr⟩ := geo4 hG hy
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  have b0 : G.dist x2 x2 ≤ 0 := by simp
  have c1 := dle hG e12.symm b0
  have c3 := dle hG e23 b0
  by_contra hc
  have nr2 : ¬ G.Adj r x2 := fun h => by have := dle hG ery (dle hG h.symm b0); omega
  have ny2 : ¬ G.Adj y x2 := fun h => by have := dle hG h.symm b0; omega
  have nr3 : ¬ G.Adj r x3 := fun h => by have := dle hG ery (dle hG h.symm c3); omega
  have ny3 : ¬ G.Adj y x3 := fun h => by have := dle hG h.symm c3; omega
  have nq2 : ¬ G.Adj q x2 := fun h => by
    have := dle hG ery (dle hG eqr (dle hG h.symm b0)); omega
  have hr3 : r ≠ x3 := by
    intro h; rw [h] at ery; have := dle hG ery c3; omega
  by_cases hp1 : p = x1
  · rw [hp1] at epq
    have := x1_nbr_eq hG hC4 hP d1 d2 d3 d4 d5 e01 e12 e23 e34 e45 hS3 hSv hSind hSg hSw hSx3 epq dq
    rw [this] at eqr
    exact nr2 eqr.symm
  by_cases hq3 : G.Adj q x3
  · -- induced path `y r q x3 w u v u'`
    have hBu : ∀ a ∈ S, ∀ b ∈ S, (a = p ∨ G.Adj a p) → (b = p ∨ G.Adj b p) → a = b :=
      fun a ha b hb h1 h2 => bad_unique hC4 ep (hSv a ha) (hSv b hb) (hSind a ha b hb) h1 h2
    have hq3' : q ≠ x3 := ne_d (G := G) (c := v) (by omega)
    obtain ⟨u, hu, hBn, hAu⟩ := exists_avoid S hS3 (fun a => a = p ∨ G.Adj a p) (HasW G v q)
      hBu (hasW_unique hC4 hSv hSx3 hq3')
    obtain ⟨u', hu', hu'u, hu'p⟩ := exists_avoid S hS3 (· = u) (· = p)
      (fun a _ b _ h1 h2 => h1.trans h2.symm) (fun a _ b _ h1 h2 => h1.trans h2.symm)
    obtain ⟨w, hw, dw⟩ := hSw u hu
    have hvu := hSv u hu
    have hvu' := hSv u' hu'
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
    have du' : G.dist v u' = 1 := dist_eq_one_iff_adj.mpr hvu'
    have hw3 := hSx3 u hu w hw dw
    have hup : u ≠ p := fun h => hBn (Or.inl h)
    have nqw : ¬ G.Adj q w := fun h => hAu ⟨w, hw, dw, h⟩
    have nqu : ¬ G.Adj q u := fun h =>
      c4 hC4 ep epq h hvu.symm (ne_d (G := G) (c := v) (by omega)) (fun h' => hup h'.symm)
    have nqu' : ¬ G.Adj q u' := fun h =>
      c4 hC4 ep epq h hvu'.symm (ne_d (G := G) (c := v) (by omega)) (fun h' => hu'p h'.symm)
    have hqw : q ≠ w := fun h => nqu (by rw [h]; exact hw.symm)
    have nrw : ¬ G.Adj r w := fun h => c4 hC4 eqr.symm hq3 hw3.symm h.symm hr3.symm.symm hqw
    have nwu' : ¬ G.Adj w u' := fun h =>
      c4 hC4 hvu hw h hvu'.symm (ne_d (G := G) (c := v) (by omega)) (fun h' => hu'u h'.symm)
    have nuu' := hSind u hu u' hu'
    have := ip8 ery.symm eqr.symm hq3 hw3.symm hw.symm hvu.symm hvu' (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
      (by nadj)
    omega
  by_cases hpa : G.Adj p x1
  · -- induced path `y r q p v u w x3`
    have hq3' : q ≠ x3 := ne_d (G := G) (c := v) (by omega)
    obtain ⟨u, hu, hAq, hAr⟩ := exists_avoid S hS3 (HasW G v q) (HasW G v r)
      (hasW_unique hC4 hSv hSx3 hq3') (hasW_unique hC4 hSv hSx3 hr3)
    obtain ⟨w, hw, dw⟩ := hSw u hu
    have hvu := hSv u hu
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hvu
    obtain ⟨hu1, nu1⟩ := hSg u hu
    have hw3 := hSx3 u hu w hw dw
    have hpu : p ≠ u := fun h => nu1 (h ▸ hpa)
    have nqw : ¬ G.Adj q w := fun h => hAq ⟨w, hw, dw, h⟩
    have nrw : ¬ G.Adj r w := fun h => hAr ⟨w, hw, dw, h⟩
    have nqu : ¬ G.Adj q u := fun h =>
      c4 hC4 ep epq h hvu.symm (ne_d (G := G) (c := v) (by omega)) hpu
    have npu : ¬ G.Adj p u := fun h =>
      c4 hC4 hpa e01.symm hvu h.symm (ne_d (G := G) (c := v) (by omega)) hu1.symm
    have npw : ¬ G.Adj p w := fun h =>
      c4 hC4 ep h hw.symm hvu.symm (ne_d (G := G) (c := v) (by omega)) hpu
    have := ip8 ery.symm eqr.symm epq.symm ep.symm hvu hw hw3 (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
      (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj) (by nadj)
    omega
  have := eight_le_path_of_geodesics_43 hG hC4 dp dq dr hy d1 d2 d3 ep epq eqr ery e01 e12 e23
    hp1 hpa nq2 hq3 nr2 nr3 ny3
  omega

end Layers

/-- **No vertex of eccentricity `≥ 5` carries a (K4) configuration** (`C4`-free, no induced `P8`,
`rad ≥ 4`). -/
theorem false_of_K4_ecc_ge_five (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    (hrad : ∀ z, ∃ y, 4 ≤ G.dist z y) {v : α} (I : Finset α) (hI4 : 4 ≤ I.card)
    (hIv : ∀ a ∈ I, G.Adj v a) (hind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    (hL : ∀ a ∈ I, ¬ CliqueLike G a) {y : α} (hy : 5 ≤ G.dist v y) : False := by
  classical
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  -- the good set for the first vertex `x` of a geodesic
  have goodS : ∀ x, G.Adj v x → 3 ≤ (I.filter (fun a => a ≠ x ∧ ¬ G.Adj a x)).card := by
    intro x hx; have := card_good hC4 hx I hIv hind; omega
  by_cases h6 : ∃ z, 6 ≤ G.dist v z
  · obtain ⟨z, hz⟩ := h6
    obtain ⟨f, hf0, hfa, hfd⟩ := exists_geo hG (u := v) (w := z) 6 hz
    have e01 : G.Adj v (f 1) := by have := hfa 0 (by omega); rwa [hf0] at this
    set S := I.filter (fun a => a ≠ f 1 ∧ ¬ G.Adj a (f 1)) with hS
    obtain ⟨u, hu, -, -⟩ := exists_avoid S (goodS _ e01) (fun _ => False) (fun _ => False)
      (fun _ _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
    obtain ⟨u', hu', hu'u, -⟩ := exists_avoid S (goodS _ e01) (· = u) (· = u)
      (fun a _ b _ h1 h2 => h1.trans h2.symm) (fun a _ b _ h1 h2 => h1.trans h2.symm)
    rw [hS, Finset.mem_filter] at hu hu'
    obtain ⟨w, hw, dw⟩ := exists_far_nbr hG hC4 (hIv u hu.1) (hL u hu.1)
    have := eight_le_path_of_ecc6 hG hC4 (hfd 1 (by omega)) (hfd 2 (by omega))
      (hfd 3 (by omega)) (hfd 4 (by omega)) (hfd 5 (by omega)) (hfd 6 (by omega)) e01
      (hfa 1 (by omega)) (hfa 2 (by omega)) (hfa 3 (by omega)) (hfa 4 (by omega))
      (hfa 5 (by omega)) (hIv u hu.1) (hIv u' hu'.1) (fun h => hu'u h.symm)
      (hind u hu.1 u' hu'.1) hu.2.1 hu.2.2 hu'.2.1 hw dw
    omega
  push Not at h6
  have hy5 : G.dist v y = 5 := by have := h6 y; omega
  obtain ⟨x1, x2, x3, x4, e01, e12, e23, e34, e45, d1, d2, d3, d4⟩ := geo5 hG hy5
  set S := I.filter (fun a => a ≠ x1 ∧ ¬ G.Adj a x1) with hS
  have hS3 : 3 ≤ S.card := goodS x1 e01
  have hmem : ∀ a ∈ S, a ∈ I ∧ (a ≠ x1 ∧ ¬ G.Adj a x1) := fun a ha => Finset.mem_filter.mp ha
  have hSv : ∀ a ∈ S, G.Adj v a := fun a ha => hIv a (hmem a ha).1
  have hSind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b := fun a ha b hb => hind a (hmem a ha).1 b (hmem b hb).1
  have hSg : ∀ a ∈ S, a ≠ x1 ∧ ¬ G.Adj a x1 := fun a ha => (hmem a ha).2
  have hSw : ∀ a ∈ S, ∃ w, G.Adj a w ∧ G.dist v w = 2 := fun a ha =>
    exists_far_nbr hG hC4 (hSv a ha) (hL a (hmem a ha).1)
  have hSx3 : ∀ a ∈ S, ∀ w, G.Adj a w → G.dist v w = 2 → G.Adj w x3 := by
    intro a ha w hw dw
    obtain ⟨u', hu', hu'a, -⟩ := exists_avoid S hS3 (· = a) (· = a)
      (fun a _ b _ h1 h2 => h1.trans h2.symm) (fun a _ b _ h1 h2 => h1.trans h2.symm)
    exact adj_x3 hG hC4 hP d1 d2 d3 d4 hy5 e01 e12 e23 e34 e45 (hSv a ha) (hSv u' hu')
      (fun h => hu'a h.symm) (hSind a ha u' hu') (hSg a ha).1 (hSg a ha).2 (hSg u' hu').1 hw dw
  -- every vertex is within distance 3 of x2
  obtain ⟨z, hz⟩ := hrad x2
  have b0 : G.dist x2 x2 ≤ 0 := by simp
  have c1 := dle hG e12.symm b0
  have c3 := dle hG e23 b0
  have cv := dle hG e01.symm c1
  have hz5 := h6 z
  have hdz : G.dist v z = 0 ∨ G.dist v z = 1 ∨ G.dist v z = 2 ∨ G.dist v z = 3 ∨
      G.dist v z = 4 ∨ G.dist v z = 5 := by omega
  rcases hdz with h | h | h | h | h | h
  · rw [← (hG.dist_eq_zero_iff).mp h] at hz; omega
  · have := dle hG (dist_eq_one_iff_adj.mp h) cv; omega
  · have := dist_x2_le_L2 hG hC4 hP d1 d2 d3 d4 hy5 e01 e12 e23 e34 e45 h; omega
  · have := dist_x2_le_L3 hG hC4 hP d1 d2 d3 d4 hy5 e01 e12 e23 e34 e45 hS3 hSv hSind hSg hSw
      hSx3 h; omega
  · have := dist_x2_le_L4 hG hC4 hP d1 d2 d3 d4 hy5 e01 e12 e23 e34 e45 hS3 hSv hSind hSg hSw
      hSx3 h; omega
  · -- bottleneck: the third vertex of a shortest path to `z` is `x3`
    obtain ⟨p, q, r, s, ep, epq, eqr, ers, esz, dp, dq, dr, ds⟩ := geo5 hG h
    obtain ⟨a, ha, b, hb, hab, ha1, hap, hb1, hbp⟩ := two_good hC4 e01 ep I hI4 hIv hind
    obtain ⟨w, hw, dw⟩ := exists_far_nbr hG hC4 (hIv a ha) (hL a ha)
    obtain ⟨w', hw', dw'⟩ := exists_far_nbr hG hC4 (hIv b hb) (hL b hb)
    have hab' := hind a ha b hb
    have wx := adj_x3 hG hC4 hP d1 d2 d3 d4 hy5 e01 e12 e23 e34 e45 (hIv a ha) (hIv b hb) hab
      hab' ha1.1 ha1.2 hb1.1 hw dw
    have wx' := adj_x3 hG hC4 hP d1 d2 d3 d4 hy5 e01 e12 e23 e34 e45 (hIv b hb) (hIv a ha)
      (fun h => hab h.symm) (fun h => hab' h.symm) hb1.1 hb1.2 ha1.1 hw' dw'
    have wr := adj_x3 hG hC4 hP dp dq dr ds h ep epq eqr ers esz (hIv a ha) (hIv b hb) hab
      hab' hap.1 hap.2 hbp.1 hw dw
    have wr' := adj_x3 hG hC4 hP dp dq dr ds h ep epq eqr ers esz (hIv b hb) (hIv a ha)
      (fun h => hab h.symm) (fun h => hab' h.symm) hbp.1 hbp.2 hap.1 hw' dw'
    have hww := w_ne hC4 (hIv a ha) (hIv b hb) hab hw hw' dw
    by_cases hr : r = x3
    · rw [hr] at ers
      have := dle hG esz (dle hG ers c3); omega
    · exact c4 hC4 wx.symm wr wr'.symm wx' (fun h' => hr h'.symm) hww

#print axioms false_of_K4_ecc_ge_five

end OpenMath.K4Ecc5
