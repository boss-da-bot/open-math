import OpenMath.P7TCore

/-!
# C4-free graphs without an induced P7 have `l(G) ≤ 3` (triangles allowed)

Consequence: WOWII 133 holds for every connected graph with `l(G) ≤ 4` and `rad(G) ≠ 4`
(this closes the slice `rad(G) = 3`, `l(G) ≤ 4`; `l(G) > 4` stays open).
-/

namespace OpenMath.P7TMain

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free OpenMath.P6Core OpenMath.P7Core
  OpenMath.P6Count OpenMath.P7Count OpenMath.P7TCount OpenMath.P7TCore

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

lemma core_A3 (hC4 : C4free G) (hP7 : ∀ L, IP G L → L.length ≤ 6) (S : Finset α)
    (n1 : NC1 G S) (n2 : NC2 G S) (n3 : NC3 G S) (n4 : NC4 G S) (n5 : NC5 G S) :
    ∀ v ∈ S, A G S v ≤ 3 := by
  intro v hv
  by_contra h
  push Not at h
  obtain ⟨I, hIS, hIv, hind, hc⟩ := exists_A (G := G) S v
  have h4 : 3 < I.card := hc ▸ h
  obtain ⟨u1, hu1⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
  have h3 : 2 < (I.erase u1).card := by
    rw [Finset.card_erase_of_mem hu1]; omega
  obtain ⟨u2, u3, u4, h2, h3', h4', d23, d24, d34⟩ := Finset.two_lt_card_iff.mp h3
  have m2 := Finset.mem_of_mem_erase h2
  have m3 := Finset.mem_of_mem_erase h3'
  have m4 := Finset.mem_of_mem_erase h4'
  exact core7t_A4 hC4 hP7 n1 n2 n3 n4 n5 hv (hIS hu1) (hIS m2) (hIS m3) (hIS m4)
    (hIv u1 hu1) (hIv u2 m2) (hIv u3 m3) (hIv u4 m4)
    (hind u1 hu1 u2 m2) (hind u1 hu1 u3 m3) (hind u1 hu1 u4 m4) (hind u2 m2 u3 m3)
    (hind u2 m2 u4 m4) (hind u3 m3 u4 m4)
    (Finset.ne_of_mem_erase h2).symm (Finset.ne_of_mem_erase h3').symm
    (Finset.ne_of_mem_erase h4').symm d23 d24 d34

omit [DecidableRel G.Adj] in
/-- **`l(G) ≤ 3` for `C4`-free graphs without an induced `P7`.** -/
theorem l_le_three_of_P7' (hC4 : C4free G)
    (hP7 : ∀ L, IP G L → L.length ≤ 6) : l G ≤ 3 := by
  classical
  simp only [l, averageIndepNeighbors, indepNeighbors]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  have h : ∑ v, indepNeighborsCard G v ≤ 3 * Fintype.card α := by
    calc ∑ v, indepNeighborsCard G v ≤ ∑ v, A G Finset.univ v := by
          apply Finset.sum_le_sum
          intro v _
          obtain ⟨T, hadj, hind, hc⟩ := exists_indepSet_finset_neighbors G v
          rw [← hc]
          refine card_le_A (Finset.subset_univ _) hadj ?_
          intro x hx y hy
          by_cases hxy : x = y
          · rw [hxy]; exact G.irrefl
          · exact hind (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy) hxy
      _ ≤ 3 * (Finset.univ : Finset α).card := sum_A_le_three_of_core hC4 (core_A3 hC4 hP7) _
      _ = 3 * Fintype.card α := by rw [Finset.card_univ]
  have h' : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤ ((3 * Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

omit [DecidableRel G.Adj] in
/-- A `C4`-free graph with `l(G) > 3` has an induced path on 7 vertices. -/
theorem seven_le_path' (hC4 : C4free G) (hl : 3 < l G) :
    7 ≤ path G := by
  by_contra h
  push Not at h
  have hP7 : ∀ L, IP G L → L.length ≤ 6 := fun L hL => by
    have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL)
    omega
  have := l_le_three_of_P7' hC4 hP7
  linarith

/-- **WOWII 133 (upstream real-valued form) holds for every connected graph with
`l(G) ≤ 4` and `rad(G) ≠ 4`.** -/
theorem conjecture133_of_l_le_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hl : l G ≤ 4)
    (h4 : G.radius.toNat ≠ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hl3 : l G ≤ 3
  · exact OpenMath.WOWII133L3.conjecture133_of_l_le_three G h hl3
  push Not at hl3
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
  have h7 := seven_le_path' hC hl3
  have : G.radius.toNat + 4 ≤ path G := by omega
  have h' : (G.radius.toNat : ℝ) + 4 ≤ path G := by exact_mod_cast this
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- The floor form for connected graphs with `l(G) < 5` and `rad(G) ≠ 4`. -/
theorem conjecture133_floor_of_l_lt_five [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hl : l G < 5)
    (h4 : G.radius.toNat ≠ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hl4 : l G < 4
  · exact OpenMath.WOWII133L3.conjecture133_floor_of_l_lt_four G h hl4
  push Not at hl4
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have hpr := OpenMath.WOWII133.radius_toNat_add_one_le_path G h
    have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
  have h7 := seven_le_path' hC (by linarith)
  have : G.radius.toNat + 4 ≤ path G := by omega
  have h' : (G.radius.toNat : ℝ) + 4 ≤ path G := by exact_mod_cast this
  have hfl : ⌊l G⌋ ≤ 4 := by
    have := Int.floor_lt.mpr (show l G < ((5 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

end OpenMath.P7TMain

#print axioms OpenMath.P7TMain.l_le_three_of_P7'
#print axioms OpenMath.P7TMain.conjecture133_of_l_le_four
#print axioms OpenMath.P7TMain.conjecture133_floor_of_l_lt_five
