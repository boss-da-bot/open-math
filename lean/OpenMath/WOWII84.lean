import FormalConjectures.WrittenOnTheWallII.GraphConjecture84

/-!
# Partial results on WOWII Conjecture 84

Conjecture (DeLaVina, Graffiti.pc, WOWII #84, status open):
for a simple connected graph `G`, `tree(G) ≥ 2 rad(G) / δ(G)`.

Upstream statement: `WrittenOnTheWallII.GraphConjecture84.conjecture84`
(google-deepmind/formal-conjectures @ 9097e2f90e66).

We prove (without using the upstream `sorry`):
* `radius_toNat_add_one_le_tree`: `rad(G) + 1 ≤ tree(G)` for every connected graph.
* `radius_toNat_add_two_le_tree_of_leaf`: if `G` has a vertex of degree one and
  `rad(G) ≥ 2`, then `rad(G) + 2 ≤ tree(G)`.
* `conjecture84_of_two_le_minDegree`: the conjecture holds when `δ(G) ≥ 2`.
* `conjecture84_of_radius_le_two`: the conjecture holds when `rad(G) ≤ 2`.
* `conjecture84_of_minDegree_ne_one_or_radius_le_two`: combined statement, i.e. the
  conjecture is reduced to the case `δ(G) = 1`, `rad(G) ≥ 3`.
-/

namespace OpenMath.WOWII84

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A shortest `u`–`v` walk induces a tree on `dist u v + 1` vertices. -/
lemma dist_add_one_le_tree (G : SimpleGraph α) (hG : G.Connected) (u v : α) :
    G.dist u v + 1 ≤ G.largestInducedTreeSize := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  have hT := p.induce_support_isTree_of_length_eq_dist hp
  have hpath : p.IsPath := p.isPath_of_length_eq_dist hp
  have hcard : p.support.toFinset.card = p.length + 1 := by
    rw [List.toFinset_card_of_nodup hpath.support_nodup, Walk.length_support]
  have := card_le_largestInducedTreeSize hT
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

lemma radius_toNat_le_eccent_toNat (G : SimpleGraph α) (hG : G.Connected) (u : α) :
    G.radius.toNat ≤ (G.eccent u).toNat :=
  ENat.toNat_le_toNat G.radius_le_eccent (eccent_ne_top G hG u)

/-- Every connected graph has an induced tree on `rad(G) + 1` vertices. -/
theorem radius_toNat_add_one_le_tree [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) :
    G.radius.toNat + 1 ≤ G.largestInducedTreeSize := by
  let u : α := Classical.arbitrary α
  obtain ⟨v, hv⟩ := exists_dist_eq_eccent G hG u
  have h1 := dist_add_one_le_tree G hG u v
  have h2 := radius_toNat_le_eccent_toNat G hG u
  omega

omit [Fintype α] [DecidableEq α] in
/-- If `w` has `x` as its only neighbour, then distances from `w` are one more than
distances from `x` (for targets other than `w`). -/
lemma dist_add_one_le_dist_of_unique_adj (G : SimpleGraph α) (hG : G.Connected) {w x : α}
    (hx : ∀ y, G.Adj w y → y = x) {v : α} (hwv : w ≠ v) :
    G.dist x v + 1 ≤ G.dist w v := by
  obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist w v
  cases q with
  | nil => exact absurd rfl hwv
  | cons h q' =>
    rename_i y
    have hy := hx _ h
    subst hy
    have := G.dist_le q'
    simp only [Walk.length_cons] at hq
    omega

/-- If `G` has a vertex of degree one and `rad(G) ≥ 2`, then `G` has an induced tree
on `rad(G) + 2` vertices. -/
theorem radius_toNat_add_two_le_tree_of_leaf (G : SimpleGraph α) [DecidableRel G.Adj]
    (hG : G.Connected) {w : α} (hw : G.degree w = 1) (hr : 2 ≤ G.radius.toNat) :
    G.radius.toNat + 2 ≤ G.largestInducedTreeSize := by
  obtain ⟨x, hwx, hxu⟩ := degree_eq_one_iff_existsUnique_adj.mp hw
  obtain ⟨v, hv⟩ := exists_dist_eq_eccent G hG x
  have hrx := radius_toNat_le_eccent_toNat G hG x
  have hwv : w ≠ v := by
    rintro rfl
    have : G.dist x w = 1 := dist_eq_one_iff_adj.mpr hwx.symm
    omega
  have h1 := dist_add_one_le_dist_of_unique_adj G hG (fun y hy => hxu y hy) hwv
  have h2 := dist_add_one_le_tree G hG w v
  omega

/-- WOWII 84 holds whenever the minimum degree is at least two. -/
theorem conjecture84_of_two_le_minDegree [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (hG : G.Connected) (hδ : 2 ≤ G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (G.largestInducedTreeSize : ℝ) := by
  have ht := radius_toNat_add_one_le_tree G hG
  have hδpos : (0 : ℝ) < G.minDegree := by exact_mod_cast (by omega : 0 < G.minDegree)
  rw [div_le_iff₀ hδpos]
  have ht' : (G.radius.toNat : ℝ) + 1 ≤ G.largestInducedTreeSize := by exact_mod_cast ht
  have hδ' : (2 : ℝ) ≤ G.minDegree := by exact_mod_cast hδ
  have hr0 : (0 : ℝ) ≤ G.radius.toNat := Nat.cast_nonneg _
  nlinarith

/-- WOWII 84 holds whenever the radius is at most two. -/
theorem conjecture84_of_radius_le_two [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (hG : G.Connected) (hδ : 0 < G.minDegree)
    (hr : G.radius.toNat ≤ 2) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (G.largestInducedTreeSize : ℝ) := by
  by_cases h2 : 2 ≤ G.minDegree
  · exact conjecture84_of_two_le_minDegree G hG h2
  have hδ1 : G.minDegree = 1 := by omega
  rw [hδ1, Nat.cast_one, div_one]
  have ht := radius_toNat_add_one_le_tree G hG
  rcases Nat.lt_or_ge G.radius.toNat 2 with hlt | hge
  · have : 2 * G.radius.toNat ≤ G.largestInducedTreeSize := by omega
    exact_mod_cast this
  · obtain ⟨w, hw⟩ := G.exists_minimal_degree_vertex
    have hw1 : G.degree w = 1 := by omega
    have := radius_toNat_add_two_le_tree_of_leaf G hG hw1 hge
    have : 2 * G.radius.toNat ≤ G.largestInducedTreeSize := by omega
    exact_mod_cast this

/-- Combined partial result: WOWII 84 holds unless `δ(G) = 1` and `rad(G) ≥ 3`. -/
theorem conjecture84_of_minDegree_ne_one_or_radius_le_two [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) (hδ : 0 < G.minDegree)
    (h : G.minDegree ≠ 1 ∨ G.radius.toNat ≤ 2) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (G.largestInducedTreeSize : ℝ) := by
  rcases h with h | h
  · exact conjecture84_of_two_le_minDegree G hG (by omega)
  · exact conjecture84_of_radius_le_two G hG hδ h

end OpenMath.WOWII84

#print axioms OpenMath.WOWII84.conjecture84_of_minDegree_ne_one_or_radius_le_two
#print axioms OpenMath.WOWII84.radius_toNat_add_two_le_tree_of_leaf
