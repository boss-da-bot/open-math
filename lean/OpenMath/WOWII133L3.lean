import OpenMath.P6FreeMain

/-!
# WOWII 133 holds whenever `l(G) ≤ 3`

Upstream statement (formal-conjectures @ 9097e2f): `rad(G) + l(G)^{cC4(G)} ≤ path(G)`.
* `C4` present: `rad + 1 ≤ path` (`conjecture133_of_hasC4`).
* `C4`-free, `l ≤ 2`: `conjecture133_of_l_le_two`.
* `C4`-free, `2 < l ≤ 3`: `path ≥ rad + 3`, by `five_le_path` (rad ≤ 2), `six_le_path`
  (rad = 3) and Chung's theorem (rad ≥ 4).
-/

namespace OpenMath.WOWII133L3

open SimpleGraph OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- In a connected `C4`-free graph with `l(G) > 2`, `path(G) ≥ rad(G) + 3`. -/
theorem radius_add_three_le_path [Nontrivial α] {G : SimpleGraph α} (h : G.Connected)
    (hC4 : C4free G) (hl : 2 < l G) : G.radius.toNat + 3 ≤ path G := by
  have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
  have h5 := five_le_path hC4 hl
  by_cases hr : G.radius.toNat = 3
  · have := OpenMath.P6Free.six_le_path h hC4 (by omega) hl
    omega
  · omega

/-- **WOWII 133 (upstream real-valued form) holds for every connected graph with
`l(G) ≤ 3`.** -/
theorem conjecture133_of_l_le_three [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ 3) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hl2 : l G ≤ 2
  · exact OpenMath.WOWII133.conjecture133_of_l_le_two G h hl2
  push Not at hl2
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have := radius_add_three_le_path h hC hl2
  have h' : (G.radius.toNat : ℝ) + 3 ≤ path G := by exact_mod_cast this
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- **The floor form `rad(G) + ⌊l(G)⌋^{cC4} ≤ path(G)` holds for every connected graph with
`l(G) < 4`.** -/
theorem conjecture133_floor_of_l_lt_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hl : l G < 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hl3 : l G < 3
  · exact OpenMath.WOWII133.conjecture133_floor_of_l_lt_three G h hl3
  push Not at hl3
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have hpr := OpenMath.WOWII133.radius_toNat_add_one_le_path G h
    have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have := radius_add_three_le_path h hC (by linarith)
  have h' : (G.radius.toNat : ℝ) + 3 ≤ path G := by exact_mod_cast this
  have hfl : ⌊l G⌋ ≤ 3 := by
    have := Int.floor_lt.mpr (show l G < ((4 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 3 := by exact_mod_cast hfl
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

end OpenMath.WOWII133L3

#print axioms OpenMath.WOWII133L3.conjecture133_of_l_le_three
#print axioms OpenMath.WOWII133L3.conjecture133_floor_of_l_lt_four
