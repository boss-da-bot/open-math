import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Double extension of an induced path at its start

In a graph with no triangle and no `C4`, let `c p a_1 .. a_j` (`j ≥ 1`) be an induced path. If
`deg c ≥ j + 1` and every neighbour of `c` has degree `≥ j + 2`, the path extends to
`y z c p a_1 .. a_j`: `z` is a neighbour of `c` other than `p` adjacent to no `a_i` (each `a_i` has at
most one neighbour in `N(c)`, and for `a_1` it is `p`), `y` a neighbour of `z` other than `c` adjacent
to no `a_i` (each `a_i` has at most one common neighbour with `z`).
Used at a radius-2 centre after the root-eccentricity-2 bounds (search/rgplus/double_extension.md).
-/

namespace OpenMath.DoubleExt

open SimpleGraph Finset

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Induced path, recursively: the head is new, adjacent to the next vertex and to nothing later. -/
def IndPath : List α → Prop
  | [] => True
  | [_] => True
  | x :: y :: l => IndPath (y :: l) ∧ x ∉ y :: l ∧ G.Adj x y ∧ ∀ w ∈ l, ¬ G.Adj x w

variable {G}

lemma card_inter_le_one_or (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    {a b u v : α} (hab : a ≠ b) (hu : G.Adj a u ∧ G.Adj b u) (hv : G.Adj a v ∧ G.Adj b v) : u = v := by
  have h := hc4 a b hab
  rw [Finset.card_le_one] at h
  exact h u (by simp [hu.1, hu.2]) v (by simp [hv.1, hv.2])

lemma card_biUnion_inter_le (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    (z : α) (L : List α) (hz : z ∉ L) :
    #(L.toFinset.biUnion (fun x => G.neighborFinset z ∩ G.neighborFinset x)) ≤ L.length := by
  calc #(L.toFinset.biUnion (fun x => G.neighborFinset z ∩ G.neighborFinset x))
      ≤ ∑ x ∈ L.toFinset, #(G.neighborFinset z ∩ G.neighborFinset x) := card_biUnion_le
    _ ≤ ∑ _x ∈ L.toFinset, 1 := by
        apply Finset.sum_le_sum
        intro x hx
        apply hc4
        rintro rfl
        exact hz (List.mem_toFinset.mp hx)
    _ = #L.toFinset := by simp
    _ ≤ L.length := List.toFinset_card_le L

theorem double_extension
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    {c p a : α} {rest : List α}
    (hP : IndPath G (c :: p :: a :: rest))
    (hc : rest.length + 2 ≤ G.degree c)
    (hz : ∀ z, G.Adj c z → rest.length + 3 ≤ G.degree z) :
    ∃ y z, IndPath G (y :: z :: c :: p :: a :: rest) := by
  obtain ⟨hP1, hcnot, hcp, hcfar⟩ := hP
  have hP1' := hP1
  obtain ⟨_, hpnot, hpa, _⟩ := hP1'
  -- c is adjacent to no a_i and differs from all of them
  have hcne : ∀ x ∈ a :: rest, c ≠ x := by
    intro x hx h; subst h; exact hcnot (List.mem_cons_of_mem _ hx)
  have hcfar' : ∀ x ∈ a :: rest, ¬ G.Adj c x := hcfar
  -- choose z
  set Bad := insert p (rest.toFinset.biUnion (fun x => G.neighborFinset c ∩ G.neighborFinset x))
  have hBad : #Bad ≤ rest.length + 1 := by
    have h1 := card_insert_le p (rest.toFinset.biUnion (fun x => G.neighborFinset c ∩ G.neighborFinset x))
    have h2 := card_biUnion_inter_le hc4 c rest (fun h => hcnot (by simp [h]))
    change #(insert p _) ≤ _
    omega
  obtain ⟨z, hzN, hzB⟩ := exists_mem_notMem_of_card_lt_card
    (s := Bad) (t := G.neighborFinset c) (by rw [card_neighborFinset_eq_degree]; omega)
  rw [mem_neighborFinset] at hzN
  have hzp : z ≠ p := fun h => hzB (by simp [Bad, h])
  have hzfar : ∀ x ∈ a :: rest, ¬ G.Adj z x := by
    intro x hx hzx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hzp (card_inter_le_one_or hc4 (hcne x (by simp)) ⟨hzN, hzx.symm⟩ ⟨hcp, hpa.symm⟩)
    · exact hzB (by
        simp only [Bad, mem_insert, mem_biUnion, List.mem_toFinset, mem_inter, mem_neighborFinset]
        exact Or.inr ⟨x, hx, hzN, hzx.symm⟩)
  have hzne : ∀ x ∈ a :: rest, z ≠ x := by
    intro x hx h; subst h; exact hcfar' z hx hzN
  -- choose y
  set Bad2 := insert c ((a :: rest).toFinset.biUnion (fun x => G.neighborFinset z ∩ G.neighborFinset x))
  have hBad2 : #Bad2 ≤ rest.length + 2 := by
    have h1 := card_insert_le c ((a :: rest).toFinset.biUnion
      (fun x => G.neighborFinset z ∩ G.neighborFinset x))
    have h2 := card_biUnion_inter_le hc4 z (a :: rest) (fun h => hzne z h rfl)
    simp only [List.length_cons] at h2
    change #(insert c _) ≤ _
    omega
  obtain ⟨y, hyN, hyB⟩ := exists_mem_notMem_of_card_lt_card
    (s := Bad2) (t := G.neighborFinset z) (by rw [card_neighborFinset_eq_degree]; have := hz z hzN; omega)
  rw [mem_neighborFinset] at hyN
  have hyc : y ≠ c := fun h => hyB (by simp [Bad2, h])
  have hyfar : ∀ x ∈ a :: rest, ¬ G.Adj y x := by
    intro x hx hyx
    exact hyB (by
      simp only [Bad2, mem_insert, mem_biUnion, List.mem_toFinset, mem_inter, mem_neighborFinset]
      exact Or.inr ⟨x, hx, hyN, hyx.symm⟩)
  have hzc : G.Adj z c := hzN.symm
  have hzpn : ¬ G.Adj z p := htri z c p hzc hcp
  have hypn : ¬ G.Adj y p := by
    intro hyp
    exact hyc (card_inter_le_one_or hc4 (a := z) (b := p) hzp ⟨hyN, hyp.symm⟩ ⟨hzN.symm, hcp.symm⟩)
  refine ⟨y, z, ⟨⟨⟨hP1, hcnot, hcp, hcfar⟩, ?_, hzc, ?_⟩, ?_, hyN.symm, ?_⟩⟩
  · -- z is not on the old path
    intro hm
    rcases List.mem_cons.mp hm with h | hm
    · exact G.ne_of_adj hzc h
    rcases List.mem_cons.mp hm with h | hm
    · exact hzp h
    · exact hzne z hm rfl
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hzpn
    · exact hzfar w hw
  · -- y is not on the new path
    intro hm
    rcases List.mem_cons.mp hm with h | hm
    · exact G.ne_of_adj hyN h.symm
    rcases List.mem_cons.mp hm with h | hm
    · exact hyc h
    rcases List.mem_cons.mp hm with h | hm
    · subst h; exact hzpn hyN
    · exact hzfar y hm hyN
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact htri y z w hyN.symm hzc
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hypn
    · exact hyfar w hw

#print axioms double_extension

end OpenMath.DoubleExt
