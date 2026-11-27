import FormalConjectures.WrittenOnTheWallII.GraphConjecture72
import OpenMath.WOWII84

/-!
# Partial results on WOWII Conjecture 72

Conjecture (DeLaVina, Graffiti.pc, WOWII #72, status open): for a simple connected graph `G`,
`tree(G) ≥ ⌈ecc_avg(G) + max_v λ(v) / 3⌉`, where `λ(v)` is the independence number of `N(v)`.

Upstream statement: `WrittenOnTheWallII.GraphConjecture72.conjecture72`
(google-deepmind/formal-conjectures @ 9097e2f90e66).

We prove (without the upstream `sorry`):
* `averageEccentricity_le_tree_sub_one`: `ecc_avg(G) ≤ tree(G) - 1` (a shortest path from `v` to
  a farthest vertex induces a tree on `ecc(v) + 1` vertices).
* `conjecture72_of_maxL_le_three`: the conjecture holds when every neighbourhood has independence
  number at most 3, i.e. for every connected `K_{1,4}`-free graph.
* `conjecture72_of_avg_le`: it holds when `ecc_avg(G) ≤ 2 λmax / 3 + 1` (star bound
  `tree ≥ λmax + 1`).
-/

namespace OpenMath.WOWII72

open SimpleGraph OpenMath.WOWII84

variable {α : Type*} [Fintype α] [DecidableEq α]

theorem averageEccentricity_le_tree_sub_one [Nonempty α] (G : SimpleGraph α) (hG : G.Connected) :
    averageEccentricity G ≤ (G.largestInducedTreeSize : ℝ) - 1 := by
  have hv : ∀ v : α, ((G.eccent v).toNat : ℝ) ≤ (G.largestInducedTreeSize : ℝ) - 1 := by
    intro v
    obtain ⟨w, hw⟩ := exists_dist_eq_eccent G hG v
    have := dist_add_one_le_tree G hG v w
    have h' : (G.eccent v).toNat + 1 ≤ G.largestInducedTreeSize := by omega
    have h'' : ((G.eccent v).toNat : ℝ) + 1 ≤ (G.largestInducedTreeSize : ℝ) := by exact_mod_cast h'
    linarith
  unfold averageEccentricity
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  have hs := Finset.sum_le_sum (fun v (_ : v ∈ (Finset.univ : Finset α)) => hv v)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  push_cast at hs ⊢
  linarith

omit [DecidableEq α] in
lemma maxL_mem [Nonempty α] (G : SimpleGraph α) :
    (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp) ∈
      Finset.univ.image (fun v => indepNeighborsCard G v) := Finset.max'_mem _ _

omit [Fintype α] [DecidableEq α] in
/-- General form: `tree(G) ≥ ⌈x⌉` as soon as `x ≤ tree(G)`. -/
lemma ceil_le_tree (G : SimpleGraph α) {x : ℝ} (hx : x ≤ (G.largestInducedTreeSize : ℝ)) :
    ((⌈x⌉ : ℤ) : ℝ) ≤ (G.largestInducedTreeSize : ℝ) := by
  have : ⌈x⌉ ≤ (G.largestInducedTreeSize : ℤ) := Int.ceil_le.mpr (by exact_mod_cast hx)
  exact_mod_cast this

/-- **WOWII 72 for graphs whose neighbourhoods have independence number at most 3**
(equivalently, connected `K_{1,4}`-free graphs). -/
theorem conjecture72_of_maxL_le_three [Nontrivial α] (G : SimpleGraph α) (h : G.Connected)
    (hL : ∀ v, indepNeighborsCard G v ≤ 3) :
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    ⌈averageEccentricity G + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize G : ℝ) := by
  intro maxL
  have hm : maxL ≤ 3 := by
    apply Finset.max'_le
    intro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hy
    exact hL v
  have hm' : (maxL : ℝ) ≤ 3 := by exact_mod_cast hm
  have ha := averageEccentricity_le_tree_sub_one G h
  apply ceil_le_tree
  linarith

/-- **WOWII 72 when `ecc_avg(G) ≤ 2 λmax / 3 + 1`**, from the star bound `tree ≥ λmax + 1`. -/
theorem conjecture72_of_avg_le [Nontrivial α] (G : SimpleGraph α)
    (hA : let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
      averageEccentricity G ≤ 2 * (maxL : ℝ) / 3 + 1) :
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    ⌈averageEccentricity G + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize G : ℝ) := by
  intro maxL
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp (maxL_mem G)
  have hs := indepNeighborsCard_add_one_le_largestInducedTreeSize G v
  have hs' : (maxL : ℝ) + 1 ≤ (largestInducedTreeSize G : ℝ) := by
    have : maxL + 1 ≤ largestInducedTreeSize G := by
      have e : indepNeighborsCard G v = maxL := hv
      omega
    exact_mod_cast this
  apply ceil_le_tree
  simp only at hA
  linarith

/-- Combined: WOWII 72 holds if `λmax ≤ 3` or `ecc_avg(G) ≤ 2 λmax / 3 + 1`. -/
theorem conjecture72_of_maxL_le_three_or_avg_le [Nontrivial α] (G : SimpleGraph α)
    (h : G.Connected)
    (hc : (∀ v, indepNeighborsCard G v ≤ 3) ∨
      averageEccentricity G ≤
        2 * ((Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp) : ℝ) / 3 + 1) :
    let maxL := (Finset.univ.image (fun v => indepNeighborsCard G v)).max' (by simp)
    ⌈averageEccentricity G + (maxL : ℝ) / 3⌉ ≤ (largestInducedTreeSize G : ℝ) := by
  rcases hc with hL | hA
  · exact conjecture72_of_maxL_le_three G h hL
  · exact conjecture72_of_avg_le G hA

end OpenMath.WOWII72

#print axioms OpenMath.WOWII72.averageEccentricity_le_tree_sub_one
#print axioms OpenMath.WOWII72.conjecture72_of_maxL_le_three
#print axioms OpenMath.WOWII72.conjecture72_of_avg_le
#print axioms OpenMath.WOWII72.conjecture72_of_maxL_le_three_or_avg_le
