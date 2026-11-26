import FormalConjectures.WrittenOnTheWallII.GraphConjecture133
import OpenMath.Chung

/-!
# Partial results on WOWII Conjecture 133

Conjecture (DeLaVina, Graffiti.pc, WOWII #133, status open):
for a simple connected graph `G`, `path(G) ≥ rad(G) + l(G)^{cC4(G)}`, where `path` is the
order of a largest induced path, `l(G)` the average independence number of the open
neighbourhoods, and `cC4(G) = 1` if `G` is `C4`-free, `0` otherwise.

Upstream statement: `WrittenOnTheWallII.GraphConjecture133.conjecture133`
(google-deepmind/formal-conjectures @ 9097e2f90e66, real-valued `l G`, no floor).

Proved here, without using the upstream `sorry`:
* `isInducedPath_support_of_length_eq_dist`: the vertex list of a shortest walk is an
  induced path (in the upstream `isInducedPath` sense).
* `radius_toNat_add_one_le_path`, `diam_add_one_le_path`.
* `conjecture133_of_hasC4`: the conjecture holds for every connected graph containing a `C4`.
* `conjecture133_of_l_le_one`: the conjecture holds whenever `l(G) ≤ 1`.
* `conjecture133_of_l_le_diam_sub_radius_add_one`: it holds whenever
  `l(G) ≤ diam(G) - rad(G) + 1` (in particular when `l(G) ≤ 2` and `G` is not self-centred).
-/

namespace OpenMath.WOWII133

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
/-- In a shortest walk, two vertices at positions `a + 2 ≤ b` are never adjacent. -/
lemma not_adj_getVert_of_length_eq_dist {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {a b : ℕ} (hab : a + 2 ≤ b) (hb : b ≤ p.length) :
    ¬ G.Adj (p.getVert a) (p.getVert b) := by
  intro hadj
  let q : G.Walk u v := (p.take a).append ((p.drop b).cons hadj)
  have hq : q.length = a + 1 + (p.length - b) := by
    simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length, Walk.drop_length]
    omega
  have := G.dist_le q
  omega

omit [Fintype α] [DecidableEq α] in
/-- The support of a shortest walk is an induced path. -/
lemma isInducedPath_support_of_length_eq_dist {G : SimpleGraph α} {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : G.isInducedPath p.support := by
  refine ⟨(p.isPath_of_length_eq_dist hp).support_nodup, ?_⟩
  intro i j
  have hi : i.val ≤ p.length := by have := i.isLt; have := p.length_support; omega
  have hj : j.val ≤ p.length := by have := j.isLt; have := p.length_support; omega
  simp only [List.get_eq_getElem, Walk.support_getElem_eq_getVert]
  constructor
  · intro hadj
    by_contra hne
    push Not at hne
    rcases lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact not_adj_getVert_of_length_eq_dist p hp (by omega) hj hadj
    · rw [heq] at hadj
      exact hadj.ne rfl
    · exact not_adj_getVert_of_length_eq_dist p hp (by omega) hi hadj.symm
  · rintro (h | h)
    · rw [← h]
      exact p.adj_getVert_succ (by omega)
    · rw [← h]
      exact (p.adj_getVert_succ (by omega)).symm

lemma dist_add_one_le_path (G : SimpleGraph α) (hG : G.Connected) (u v : α) :
    G.dist u v + 1 ≤ path G := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have := length_le_path_of_isInducedPath G _ (isInducedPath_support_of_length_eq_dist p hp)
  rw [Walk.length_support] at this
  omega

lemma diam_add_one_le_path [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) :
    G.diam + 1 ≤ path G := by
  obtain ⟨u, v, huv⟩ := G.exists_dist_eq_diam
  have := dist_add_one_le_path G hG u v
  omega

omit [DecidableEq α] in
lemma eccent_ne_top (G : SimpleGraph α) (hG : G.Connected) (u : α) : G.eccent u ≠ ⊤ := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  rw [← hv]
  exact edist_ne_top_iff_reachable.mpr (hG.preconnected u v)

omit [DecidableEq α] in
lemma exists_dist_eq_eccent (G : SimpleGraph α) (hG : G.Connected) (u : α) :
    ∃ v, G.dist u v = (G.eccent u).toNat := by
  obtain ⟨v, hv⟩ := G.exists_edist_eq_eccent_of_finite u
  refine ⟨v, ?_⟩
  rw [← hv, ← (hG.preconnected u v).coe_dist_eq_edist]
  rfl

/-- Every connected graph has an induced path on `rad(G) + 1` vertices. -/
theorem radius_toNat_add_one_le_path [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) :
    G.radius.toNat + 1 ≤ path G := by
  let u : α := Classical.arbitrary α
  obtain ⟨v, hv⟩ := exists_dist_eq_eccent G hG u
  have h1 := dist_add_one_le_path G hG u v
  have h2 : G.radius.toNat ≤ (G.eccent u).toNat :=
    ENat.toNat_le_toNat G.radius_le_eccent (eccent_ne_top G hG u)
  omega

/-- WOWII 133 holds for every connected graph that contains a (not necessarily induced) `C4`. -/
theorem conjecture133_of_hasC4 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hC4 : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  have hc : cC4 = 0 := if_pos hC4
  rw [hc, pow_zero]
  have := radius_toNat_add_one_le_path G h
  exact_mod_cast this

/-- WOWII 133 holds whenever `l(G) ≤ diam(G) - rad(G) + 1`. -/
theorem conjecture133_of_l_le_diam_sub_radius_add_one [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hl : l G ≤ (G.diam : ℝ) - (G.radius.toNat : ℝ) + 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact conjecture133_of_hasC4 G h hC
  · have hc : cC4 = 1 := if_neg hC
    rw [hc, pow_one]
    have hd := diam_add_one_le_path G h
    have hd' : (G.diam : ℝ) + 1 ≤ path G := by exact_mod_cast hd
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith

/-- WOWII 133 holds whenever `l(G) ≤ 1`. -/
theorem conjecture133_of_l_le_one [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  apply conjecture133_of_l_le_diam_sub_radius_add_one G h
  have hrd : G.radius.toNat ≤ G.diam := by
    obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
    have hne := eccent_ne_top G h u
    have h1 : G.eccent u ≤ G.ediam := G.eccent_le_ediam
    rw [hu] at h1 hne
    have h2 : G.ediam ≠ ⊤ := (G.connected_iff_ediam_ne_top).mp h
    exact ENat.toNat_le_toNat h1 h2
  have : (G.radius.toNat : ℝ) ≤ G.diam := by exact_mod_cast hrd
  linarith

/- ### Using Chung's theorem: the case `l(G) ≤ 2` -/

/-- With Chung's theorem: WOWII 133 holds whenever `l(G) ≤ rad(G) - 1`. -/
theorem conjecture133_of_l_le_radius_sub_one [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hl : l G ≤ (G.radius.toNat : ℝ) - 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact conjecture133_of_hasC4 G h hC
  · have hc : cC4 = 1 := if_neg hC
    rw [hc, pow_one]
    have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
    have hch' : 2 * (G.radius.toNat : ℝ) ≤ path G + 1 := by exact_mod_cast hch
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith

omit [Fintype α] [DecidableEq α] in
/-- In a complete graph every vertex neighbourhood has independence number at most one. -/
lemma indepNeighborsCard_le_one_of_complete (G : SimpleGraph α)
    (hcomp : ∀ u v, u ≠ v → G.Adj u v) (v : α) : indepNeighborsCard G v ≤ 1 := by
  unfold indepNeighborsCard
  obtain ⟨s, hs⟩ := (G.induce (G.neighborSet v)).exists_isNIndepSet_indepNum
  rw [← hs.2]
  by_contra hcon
  push Not at hcon
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcon
  exact hs.1 ha hb hab (hcomp a.1 b.1 (fun h => hab (Subtype.ext h)))

omit [DecidableEq α] in
lemma l_le_one_of_complete [Nonempty α] (G : SimpleGraph α)
    (hcomp : ∀ u v, u ≠ v → G.Adj u v) : l G ≤ 1 := by
  simp only [l, averageIndepNeighbors, indepNeighbors]
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hn]
  calc (∑ v, (indepNeighborsCard G v : ℝ)) ≤ ∑ _v : α, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro v _
        exact_mod_cast indepNeighborsCard_le_one_of_complete G hcomp v
    _ = Fintype.card α := by simp

omit [Fintype α] [DecidableEq α] in
/-- A four-vertex induced path from explicit (non-)adjacencies. -/
lemma IP_four {G : SimpleGraph α} {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) :
    OpenMath.Chung.IP G [a, b, c, d] := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : a ≠ c := fun h => by subst h; exact had (by simpa using hcd)
  have h5 : a ≠ d := fun h => by subst h; exact hac hcd.symm
  have h6 : b ≠ d := fun h => by subst h; exact had hab
  have hac' : ¬ G.Adj c a := fun h => hac h.symm
  have had' : ¬ G.Adj d a := fun h => had h.symm
  have hbd' : ¬ G.Adj d b := fun h => hbd h.symm
  refine ⟨?_, ?_⟩
  · simp [h1, h2, h3, h4, h5, h6]
  · intro i j hi hj
    simp only [List.length_cons, List.length_nil] at hi hj
    interval_cases i <;> interval_cases j <;>
      simp [hab, hbc, hcd, hac, had, hbd, hab.symm, hbc.symm, hcd.symm, hac', had', hbd']

omit [Fintype α] in
/-- A `C4`-free graph in which non-adjacent vertices have a common neighbour and no vertex
dominates has an induced path on four vertices. -/
lemma exists_IP_four [Nonempty α] (G : SimpleGraph α)
    (hC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (hd2 : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ m, G.Adj u m ∧ G.Adj m v)
    (hnodom : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w) :
    ∃ l : List α, OpenMath.Chung.IP G l ∧ l.length = 4 := by
  obtain w : α := Classical.arbitrary α
  obtain ⟨x, hxw, hwx⟩ := hnodom w
  obtain ⟨y, hwy, hyx⟩ := hd2 w x hxw.symm hwx
  -- `y` is the only common neighbour of `w` and `x`
  have huniq : ∀ t, G.Adj w t → G.Adj t x → t = y := by
    intro t hwt htx
    by_contra hty
    exact hC4 ⟨w, t, x, y, hwt.ne, hxw.symm, hwy.ne, htx.ne, hty, hyx.ne.symm,
      hwt, htx, hyx.symm, hwy.symm⟩
  by_cases h1 : ∃ t, G.Adj w t ∧ t ≠ y ∧ ¬ G.Adj t y
  · obtain ⟨t, hwt, hty, hnty⟩ := h1
    refine ⟨[t, w, y, x], IP_four hwt.symm hwy hyx hnty (fun htx => hty (huniq t hwt htx)) hwx,
      rfl⟩
  by_cases h2 : ∃ s, G.Adj x s ∧ s ≠ y ∧ ¬ G.Adj s y
  · obtain ⟨s, hxs, hsy, hnsy⟩ := h2
    refine ⟨[w, y, x, s], IP_four hwy hyx hxs hwx (fun hws => hsy (huniq s hws hxs.symm))
      (fun hys => hnsy hys.symm), rfl⟩
  push Not at h1 h2
  exfalso
  obtain ⟨q, hqy, hyq⟩ := hnodom y
  have hwq : ¬ G.Adj w q := fun h => hyq (h1 q h hqy).symm
  have hxq : ¬ G.Adj x q := fun h => hyq (h2 q h hqy).symm
  have hqw : q ≠ w := fun h => by subst h; exact hyq hwy.symm
  have hqx : q ≠ x := fun h => by subst h; exact hyq hyx
  obtain ⟨t, hwt, htq⟩ := hd2 w q hqw.symm hwq
  obtain ⟨s, hxs, hsq⟩ := hd2 x q hqx.symm hxq
  have hty : t ≠ y := fun h => by subst h; exact hyq htq
  have hsy : s ≠ y := fun h => by subst h; exact hyq hsq
  have hyt := (h1 t hwt hty).symm
  have hys := (h2 s hxs hsy).symm
  have hts : t ≠ s := by
    intro h; subst h
    exact hty (huniq t hwt hxs.symm)
  exact hC4 ⟨y, t, q, s, hyt.ne, hqy.symm, hys.ne, htq.ne, hts, hsq.ne.symm,
    hyt, htq, hsq.symm, hys.symm⟩

/-- Key bound for the `C4`-free branch: if `l(G) > 1` and `G` is `C4`-free then
`path(G) ≥ rad(G) + 2`. -/
theorem radius_add_two_le_path_of_C4free [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a)
    (hl : 1 < l G) : G.radius.toNat + 2 ≤ path G := by
  have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
  have hdiam := diam_add_one_le_path G h
  have hne : G.ediam ≠ ⊤ := (G.connected_iff_ediam_ne_top).mp h
  -- `rad ≤ diam`
  have hrd : G.radius.toNat ≤ G.diam := by
    obtain ⟨u, hu⟩ := G.exists_eccent_eq_radius
    have h1 : G.eccent u ≤ G.ediam := G.eccent_le_ediam
    rw [hu] at h1
    exact ENat.toNat_le_toNat h1 hne
  have hr0 : G.radius.toNat ≠ 0 := by
    intro h0
    have hne' : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h
    have : G.radius = 0 := by
      rcases ENat.toNat_eq_zero.mp h0 with h' | h'
      · exact h'
      · exact absurd h' hne'
    exact G.radius_ne_zero_of_nontrivial this
  by_cases h3 : 3 ≤ G.radius.toNat
  · omega
  by_cases hdr : G.radius.toNat + 1 ≤ G.diam
  · omega
  have hdeq : G.diam = G.radius.toNat := by omega
  have hrad_ne_top : G.radius ≠ ⊤ := G.radius_ne_top_iff.mpr h
  rcases (show G.radius.toNat = 1 ∨ G.radius.toNat = 2 by omega) with h1 | h2
  · -- complete graph: `l ≤ 1`, contradiction
    exfalso
    have hd1 : G.diam = 1 := by omega
    have htop : G = ⊤ := (G.diam_eq_one).mp hd1
    have hcomp : ∀ u v, u ≠ v → G.Adj u v := by
      intro u v huv; rw [htop]; exact huv
    have := l_le_one_of_complete G hcomp
    linarith
  · -- radius = diameter = 2: an induced `P4`
    have hd2 : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ m, G.Adj u m ∧ G.Adj m v := by
      intro u v huv hnadj
      have hdist : G.dist u v ≤ 2 := by
        have := dist_le_diam hne (u := u) (v := v); omega
      have hdist2 : G.dist u v = 2 := by
        have h0 : G.dist u v ≠ 0 := fun h0 =>
          huv ((h.preconnected u v).dist_eq_zero_iff.mp h0)
        have h1' : G.dist u v ≠ 1 := fun h1' => hnadj (dist_eq_one_iff_adj.mp h1')
        omega
      obtain ⟨p, hp⟩ := h.exists_walk_length_eq_dist u v
      refine ⟨p.getVert 1, ?_, ?_⟩
      · have := p.adj_getVert_succ (i := 0) (by omega)
        rwa [Walk.getVert_zero] at this
      · have := p.adj_getVert_succ (i := 1) (by omega)
        rwa [show p.getVert (1 + 1) = v by rw [show 1 + 1 = p.length by omega,
          Walk.getVert_length]] at this
    have hnodom : ∀ v, ∃ w, w ≠ v ∧ ¬ G.Adj v w := by
      intro v
      by_contra hcon
      push Not at hcon
      have hle : G.eccent v ≤ 1 := (G.eccent_le_one_iff v).mpr (fun w hvw => hcon w hvw.symm)
      have hr : G.radius ≤ 1 := G.radius_le_eccent.trans hle
      have : G.radius.toNat ≤ 1 := by
        have := ENat.toNat_le_toNat hr (by simp)
        simpa using this
      omega
    obtain ⟨l4, hl4, hlen⟩ := exists_IP_four G hC4 hd2 hnodom
    have := length_le_path_of_isInducedPath G l4 (OpenMath.Chung.isInducedPath_of_IP hl4)
    omega

/-- **WOWII 133 holds whenever `l(G) ≤ 2`** (upstream real-valued statement at 9097e2f). -/
theorem conjecture133_of_l_le_two [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ 2) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact conjecture133_of_hasC4 G h hC
  by_cases hl1 : l G ≤ 1
  · exact conjecture133_of_l_le_one G h hl1
  push Not at hl1
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have := radius_add_two_le_path_of_C4free G h hC hl1
  have h' : (G.radius.toNat : ℝ) + 2 ≤ path G := by exact_mod_cast this
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- The floor form used by newer upstream versions:
`rad(G) + ⌊l(G)⌋^{cC4} ≤ path(G)` holds whenever `l(G) < 3`. -/
theorem conjecture133_floor_of_l_lt_three [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hl : l G < 3) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  have hpr := radius_toNat_add_one_le_path G h
  have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]; linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have hfl : (⌊l G⌋ : ℝ) ≤ l G := Int.floor_le _
  by_cases hl1 : l G < 2
  · have : ⌊l G⌋ ≤ 1 := by
      have := Int.floor_lt.mpr (show l G < ((2 : ℤ) : ℝ) by exact_mod_cast hl1); omega
    have : (⌊l G⌋ : ℝ) ≤ 1 := by exact_mod_cast this
    linarith
  · push Not at hl1
    have hp := radius_add_two_le_path_of_C4free G h hC (by linarith)
    have hp' : (G.radius.toNat : ℝ) + 2 ≤ path G := by exact_mod_cast hp
    have : ⌊l G⌋ ≤ 2 := by
      have := Int.floor_lt.mpr (show l G < ((3 : ℤ) : ℝ) by exact_mod_cast hl); omega
    have : (⌊l G⌋ : ℝ) ≤ 2 := by exact_mod_cast this
    linarith

end OpenMath.WOWII133

#print axioms OpenMath.WOWII133.conjecture133_of_hasC4
#print axioms OpenMath.WOWII133.conjecture133_of_l_le_one
#print axioms OpenMath.WOWII133.conjecture133_of_l_le_diam_sub_radius_add_one
#print axioms OpenMath.WOWII133.conjecture133_of_l_le_two
#print axioms OpenMath.WOWII133.conjecture133_floor_of_l_lt_three
#print axioms OpenMath.WOWII133.conjecture133_of_l_le_radius_sub_one
