import OpenMath.P7TMain
import OpenMath.K4Centre

/-!
# WOWII 133 for every connected graph with `l ≤ 4`

* `conjecture133_of_l_le_four_all`: `rad + l^{c(C4)} ≤ path` whenever `l ≤ 4` (any radius, any minimum
  degree). Radius `4` is `K4Centre.conjecture133_of_radius_four_l_le_four`; every other radius is
  `P7TMain.conjecture133_of_l_le_four`.
-/

namespace OpenMath.WOWII133L4All

open SimpleGraph OpenMath.Chung

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 holds for every connected graph with `l ≤ 4`.** -/
theorem conjecture133_of_l_le_four_all [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hl : l G ≤ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  by_cases h4 : G.radius.toNat = 4
  · exact OpenMath.K4Centre.conjecture133_of_radius_four_l_le_four G h h4 hl
  · exact OpenMath.P7TMain.conjecture133_of_l_le_four G h hl h4

end OpenMath.WOWII133L4All

#print axioms OpenMath.WOWII133L4All.conjecture133_of_l_le_four_all
