import FormalConjectures.WrittenOnTheWallII.GraphConjecture133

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

end OpenMath.WOWII133

#print axioms OpenMath.WOWII133.conjecture133_of_hasC4
#print axioms OpenMath.WOWII133.conjecture133_of_l_le_one
#print axioms OpenMath.WOWII133.conjecture133_of_l_le_diam_sub_radius_add_one
