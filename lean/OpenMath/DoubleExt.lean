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

Also: `single_extension` (one step at `c` when `deg c ≥ j + 1`), `IndPath.take`, and the reduction steps
`radius2_B`, `radius2_C` of Theorem R2 (search/rgplus/radius2_theorem.md). These take E2-RG+(l) at the
centre as a hypothesis `RGAt G l c` (any `l ≥ 2`); the paper proofs of that hypothesis for `l ≤ 8`
(rgplus6_proof.md, e2_rgplus7_proof.md, e2_rgplus8_proof.md) are not formalised.
-/

namespace OpenMath.DoubleExt

set_option linter.unusedSectionVars false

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

theorem single_extension
    (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    {c p a : α} {rest : List α}
    (hP : IndPath G (c :: p :: a :: rest))
    (hc : rest.length + 2 ≤ G.degree c) :
    ∃ z, IndPath G (z :: c :: p :: a :: rest) := by
  have hP0 := hP
  obtain ⟨hP1, hcnot, hcp, hcfar⟩ := hP
  obtain ⟨_, _, hpa, _⟩ := hP1
  have hcne : ∀ x ∈ a :: rest, c ≠ x := by
    intro x hx h; subst h; exact hcnot (List.mem_cons_of_mem _ hx)
  have hcfar' : ∀ x ∈ a :: rest, ¬ G.Adj c x := hcfar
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
  have hzc : G.Adj z c := hzN.symm
  refine ⟨z, hP0, ?_, hzc, ?_⟩
  · intro hm
    rcases List.mem_cons.mp hm with h | hm
    · exact G.ne_of_adj hzc h
    rcases List.mem_cons.mp hm with h | hm
    · exact hzp h
    · exact hzne z hm rfl
  · intro w hw
    rcases List.mem_cons.mp hw with h | hw
    · rw [h]; exact htri z c p hzc hcp
    · exact hzfar w hw

/-- Prefixes of induced paths are induced paths. -/
theorem IndPath.take : ∀ (l : List α) (k : ℕ), IndPath G l → IndPath G (l.take k)
  | [], _, _ => by simp [IndPath]
  | [_], k, _ => by cases k <;> simp [IndPath]
  | _ :: _ :: _, 0, _ => by simp [IndPath]
  | _ :: _ :: _, 1, _ => by simp [IndPath]
  | x :: y :: l, k + 2, ⟨h1, h2, h3, h4⟩ => by
      have ih := IndPath.take (y :: l) (k + 1) h1
      simp only [List.take_succ_cons] at ih ⊢
      refine ⟨ih, ?_, h3, fun w hw => h4 w (List.mem_of_mem_take hw)⟩
      intro hm
      apply h2
      rcases List.mem_cons.mp hm with h | h
      · simp [h]
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_take h)

lemma shape (l : ℕ) (hl : 2 ≤ l) (c : α) :
    ∀ Q : List α, Q.length = l + 1 → Q.head? = some c →
      ∃ p a rest, Q = c :: p :: a :: rest ∧ rest.length + 2 = l := by
  intro Q hlen hh
  rcases Q with _ | ⟨x, _ | ⟨p, _ | ⟨a, rest⟩⟩⟩
  · simp at hlen
  · simp at hlen; omega
  · simp at hlen; omega
  · simp at hh hlen
    exact ⟨p, a, rest, by rw [hh], by omega⟩

/-- E2-RG+(l) at the root `c`, for this graph only: if every induced path starting at `c` has at most `l`
vertices, then `2 m ≤ (l - 1)(n - 1)`. -/
def RGAt (G : SimpleGraph α) [DecidableRel G.Adj] (l : ℕ) (c : α) : Prop :=
  (∀ P : List α, IndPath G P → P.head? = some c → P.length ≤ l) →
    2 * #G.edgeFinset ≤ (l - 1) * (Fintype.card α - 1)

lemma long_path_from (l : ℕ) (hl : 2 ≤ l) (c : α) (hRG : RGAt G l c)
    (hdense : (l - 1) * (Fintype.card α - 1) < 2 * #G.edgeFinset) :
    ∃ p a rest, IndPath G (c :: p :: a :: rest) ∧ rest.length + 2 = l := by
  have hex : ∃ P : List α, IndPath G P ∧ P.head? = some c ∧ l + 1 ≤ P.length := by
    by_contra h
    push Not at h
    have := hRG (fun P hP hh => by have := h P hP hh; omega)
    omega
  obtain ⟨P, hP, hh, hlen⟩ := hex
  have hQ := IndPath.take P (l + 1) hP
  have hQlen : (P.take (l + 1)).length = l + 1 := by simp; omega
  have hQh : (P.take (l + 1)).head? = some c := by
    rw [List.head?_take]; simp [hh]
  obtain ⟨p, a, rest, hEq, hr⟩ := shape l hl c _ hQlen hQh
  exact ⟨p, a, rest, hEq ▸ hQ, hr⟩

/-- Theorem R2 (B), reduction step: from E2-RG+(l) at `c`, density `2m > (l-1)(n-1)` and `deg c ≥ l`,
an induced path on `l + 2` vertices. With `2m ≤ l n` this is a path on at least `avgdeg + 2` vertices. -/
theorem radius2_B (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    (l : ℕ) (hl : 2 ≤ l) (c : α) (hRG : RGAt G l c)
    (hdense : (l - 1) * (Fintype.card α - 1) < 2 * #G.edgeFinset)
    (hdeg : l ≤ G.degree c) (havg : 2 * #G.edgeFinset ≤ l * Fintype.card α) :
    ∃ P : List α, IndPath G P ∧ 2 * #G.edgeFinset + 2 * Fintype.card α ≤ P.length * Fintype.card α := by
  obtain ⟨p, a, rest, hP, hr⟩ := long_path_from l hl c hRG hdense
  obtain ⟨z, hz⟩ := single_extension htri hc4 hP (by omega)
  refine ⟨_, hz, ?_⟩
  simp only [List.length_cons]
  have : rest.length + 1 + 1 + 1 + 1 = l + 2 := by omega
  rw [this, Nat.add_mul]
  omega

/-- Theorem R2 (C), reduction step: from E2-RG+(l) at `c`, `2m > (l-1)(n-1)`, `deg c ≥ l` and all
neighbours of `c` of degree `≥ l + 1`, an induced path on `l + 3` vertices; with `2m ≤ (l+1) n` this is
at least `avgdeg + 2` vertices. -/
theorem radius2_C (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    (l : ℕ) (hl : 2 ≤ l) (c : α) (hRG : RGAt G l c)
    (hdense : (l - 1) * (Fintype.card α - 1) < 2 * #G.edgeFinset)
    (hdeg : l ≤ G.degree c) (hnb : ∀ z, G.Adj c z → l + 1 ≤ G.degree z)
    (havg : 2 * #G.edgeFinset ≤ (l + 1) * Fintype.card α) :
    ∃ P : List α, IndPath G P ∧ 2 * #G.edgeFinset + 2 * Fintype.card α ≤ P.length * Fintype.card α := by
  obtain ⟨p, a, rest, hP, hr⟩ := long_path_from l hl c hRG hdense
  obtain ⟨y, z, hyz⟩ := double_extension htri hc4 hP (by omega) (fun z hz => by have := hnb z hz; omega)
  refine ⟨_, hyz, ?_⟩
  simp only [List.length_cons]
  have : rest.length + 1 + 1 + 1 + 1 + 1 = (l + 1) + 2 := by omega
  rw [this, Nat.add_mul]
  omega

/-- Greedy bound: a C3/C4-free graph with minimum degree `≥ k ≥ 2` has an induced path on `k + 2` vertices.
So G5 (an induced path on `≥ avgdeg + 2` vertices) holds whenever the minimum degree is `≥ avgdeg`. -/
theorem min_degree_path [Nonempty α] (htri : ∀ a b d, G.Adj a b → G.Adj b d → ¬ G.Adj a d)
    (hc4 : ∀ a b, a ≠ b → #(G.neighborFinset a ∩ G.neighborFinset b) ≤ 1)
    (k : ℕ) (hk : 2 ≤ k) (hdeg : ∀ v, k ≤ G.degree v) :
    ∃ P : List α, IndPath G P ∧ P.length = k + 2 := by
  have step : ∀ t, t + 1 ≤ k → ∃ c p a rest, IndPath G (c :: p :: a :: rest) ∧ rest.length = t := by
    intro t
    induction t with
    | zero =>
      intro _
      obtain ⟨v⟩ := ‹Nonempty α›
      have hv : 0 < #(G.neighborFinset v) := by rw [card_neighborFinset_eq_degree]; have := hdeg v; omega
      obtain ⟨y, hy⟩ := Finset.card_pos.mp hv
      rw [mem_neighborFinset] at hy
      have hy2 : 0 < #((G.neighborFinset y).erase v) := by
        rw [card_erase_of_mem (by simpa using hy.symm), card_neighborFinset_eq_degree]
        have := hdeg y; omega
      obtain ⟨z, hz⟩ := Finset.card_pos.mp hy2
      rw [mem_erase, mem_neighborFinset] at hz
      refine ⟨z, y, v, [], ?_, rfl⟩
      refine ⟨⟨trivial, ?_, hy.symm, by simp⟩, ?_, hz.2.symm, ?_⟩
      · simpa using (G.ne_of_adj hy).symm
      · simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
        exact ⟨(G.ne_of_adj hz.2).symm, hz.1⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq]
        exact htri z y v hz.2.symm hy.symm
    | succ t ih =>
      intro ht
      obtain ⟨c, p, a, rest, hP, hr⟩ := ih (by omega)
      obtain ⟨z, hz⟩ := single_extension htri hc4 hP (by have := hdeg c; omega)
      exact ⟨z, c, p, a :: rest, hz, by simp [hr]⟩
  obtain ⟨c, p, a, rest, hP, hr⟩ := step (k - 1) (by omega)
  exact ⟨_, hP, by simp [hr]; omega⟩

#print axioms double_extension
#print axioms single_extension
#print axioms radius2_B
#print axioms radius2_C
#print axioms min_degree_path

end OpenMath.DoubleExt
