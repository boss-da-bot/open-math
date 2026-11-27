import OpenMath.P6Count

/-!
# WOWII 133 for `l(G) ≤ 4` outside radius 3 and 4

* `C4`-free, `3 < l`: `path ≥ 6` (`P6Count.six_le_path_of_three_lt_l`), which is `rad + 4` when
  `rad ≤ 2`; Chung's theorem gives `path ≥ 2 rad - 1 ≥ rad + 4` when `rad ≥ 5`.
* So WOWII 133 holds for every connected graph with `l(G) ≤ 4` and `rad(G) ∉ {3, 4}`
  (real form), resp. `l(G) < 5` (floor form).
-/

namespace OpenMath.WOWII133L4

open SimpleGraph OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In a connected `C4`-free graph with `l(G) > 3` and `rad(G) ∉ {3, 4}`,
`path(G) ≥ rad(G) + 4`. -/
theorem radius_add_four_le_path [Nontrivial α] {G : SimpleGraph α} (h : G.Connected)
    (hC4 : C4free G) (hl : 3 < l G) (h3 : G.radius.toNat ≠ 3) (h4 : G.radius.toNat ≠ 4) :
    G.radius.toNat + 4 ≤ path G := by
  have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
  have h6 := OpenMath.P6Count.six_le_path_of_three_lt_l hC4 hl
  omega

/-- **WOWII 133 (upstream real-valued form) holds for every connected graph with
`l(G) ≤ 4` and `rad(G) ∉ {3, 4}`.** -/
theorem conjecture133_of_l_le_four [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ 4) (h3 : G.radius.toNat ≠ 3) (h4 : G.radius.toNat ≠ 4) :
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
  have := radius_add_four_le_path h hC hl3 h3 h4
  have h' : (G.radius.toNat : ℝ) + 4 ≤ path G := by exact_mod_cast this
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- **The floor form holds for every connected graph with `l(G) < 5` and
`rad(G) ∉ {3, 4}`.** -/
theorem conjecture133_floor_of_l_lt_five [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hl : l G < 5) (h3 : G.radius.toNat ≠ 3)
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
  have := radius_add_four_le_path h hC (by linarith) h3 h4
  have h' : (G.radius.toNat : ℝ) + 4 ≤ path G := by exact_mod_cast this
  have hfl : ⌊l G⌋ ≤ 4 := by
    have := Int.floor_lt.mpr (show l G < ((5 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

end OpenMath.WOWII133L4

#print axioms OpenMath.WOWII133L4.conjecture133_of_l_le_four
#print axioms OpenMath.WOWII133L4.conjecture133_floor_of_l_lt_five
