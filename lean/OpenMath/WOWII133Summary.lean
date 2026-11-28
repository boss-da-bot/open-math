import OpenMath.P7Count
import OpenMath.P7TMain
import OpenMath.Girth5P8
import OpenMath.EndTriP8
import OpenMath.RadFourP8

/-!
# WOWII 133: combined ranges

* `conjecture133_of_radius_add_l_le_six`: every connected graph with `rad(G) + l(G) ≤ 6`.
* `conjecture133_triangleFree_of_radius_add_l_le_seven`: every connected triangle-free graph with
  `rad(G) + l(G) ≤ 7`.
(Together with `WOWII133.conjecture133_of_l_le_radius_sub_one`, `WOWII133L3` and `P7TMain`.)
-/

namespace OpenMath.WOWII133Summary

open SimpleGraph OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 holds for every connected graph with `rad(G) + l(G) ≤ 6`.** -/
theorem conjecture133_of_radius_add_l_le_six [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hl : (G.radius.toNat : ℝ) + l G ≤ 6) :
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
  have h6 := OpenMath.P6Count.six_le_path_of_three_lt_l hC hl3
  have h6' : (6 : ℝ) ≤ path G := by exact_mod_cast h6
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- **WOWII 133 holds for every connected triangle-free graph with `rad(G) + l(G) ≤ 7`.** -/
theorem conjecture133_triangleFree_of_radius_add_l_le_seven [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (hl : (G.radius.toNat : ℝ) + l G ≤ 7) :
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
  have h7 := OpenMath.P7Count.seven_le_path hC hT hl3
  have h7' : (7 : ℝ) ≤ path G := by exact_mod_cast h7
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- **WOWII 133 for connected triangle-free graphs with minimum degree `≥ 3` and `l(G) ≤ 4`**
(every radius; `rad = 4` uses `Girth5P8`, the other radii `P7TMain`). -/
theorem conjecture133_triangleFree_minDeg3_of_l_le_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (hδ : ∀ v, 3 ≤ G.degree v) (hl : l G ≤ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  by_cases h4 : G.radius.toNat = 4
  · exact OpenMath.Girth5P8.conjecture133_triangleFree_rad4 h hT hδ hl h4
  · exact OpenMath.P7TMain.conjecture133_of_l_le_four G h hl h4

/-- Floor form: connected triangle-free graphs with minimum degree `≥ 3` and `l(G) < 5`. -/
theorem conjecture133_floor_triangleFree_minDeg3_of_l_lt_five [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (hδ : ∀ v, 3 ≤ G.degree v) (hl : l G < 5) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases h4 : G.radius.toNat ≠ 4
  · exact OpenMath.P7TMain.conjecture133_floor_of_l_lt_five G h hl h4
  push Not at h4
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have hpr := OpenMath.WOWII133.radius_toNat_add_one_le_path G h
    have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  obtain ⟨u, w, huw⟩ := OpenMath.Girth5P8.exists_dist_ge_radius h
  have h8 := OpenMath.Girth5P8.eight_le_path_of_girth5 h hC hT hδ (u := u) (w := w) (by omega)
  have h8' : (8 : ℝ) ≤ path G := by exact_mod_cast h8
  have hfl : ⌊l G⌋ ≤ 4 := by
    have := Int.floor_lt.mpr (show l G < ((5 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have : (rad : ℝ) = 4 := by simp [rad, h4]
  linarith

/-- **WOWII 133 for connected graphs with minimum degree `≥ 3`, `l(G) ≤ 4` and some vertex in no
triangle** (every radius; `rad = 4` uses `EndTriP8`, the other radii `P7TMain`). -/
theorem conjecture133_minDeg3_noTriVertex_of_l_le_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : ∀ v, 3 ≤ G.degree v) (hu : ∃ u : α, ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False)
    (hl : l G ≤ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  obtain ⟨u, hu⟩ := hu
  by_cases h4 : G.radius.toNat = 4
  · exact OpenMath.EndTriP8.conjecture133_rad4_of_noTri_vertex h hδ hu hl h4
  · exact OpenMath.P7TMain.conjecture133_of_l_le_four G h hl h4

/-- Floor form: minimum degree `≥ 3`, `l(G) < 5`, some vertex in no triangle. -/
theorem conjecture133_floor_minDeg3_noTriVertex_of_l_lt_five [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : ∀ v, 3 ≤ G.degree v) (hu : ∃ u : α, ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False)
    (hl : l G < 5) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  obtain ⟨u, hu⟩ := hu
  by_cases h4 : G.radius.toNat ≠ 4
  · exact OpenMath.P7TMain.conjecture133_floor_of_l_lt_five G h hl h4
  push Not at h4
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have hpr := OpenMath.WOWII133.radius_toNat_add_one_le_path G h
    have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have h8 := OpenMath.EndTriP8.eight_le_path_of_rad4_noTri h hC hδ (by omega) hu
  have h8' : (8 : ℝ) ≤ path G := by exact_mod_cast h8
  have hfl : ⌊l G⌋ ≤ 4 := by
    have := Int.floor_lt.mpr (show l G < ((5 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have : (rad : ℝ) = 4 := by simp [rad, h4]
  linarith

/-- **WOWII 133 for connected graphs with minimum degree `≥ 3` and `l(G) ≤ 4`** (every radius;
`rad = 4` uses the generated case analysis `RadFourP8`, the other radii `P7TMain`). -/
theorem conjecture133_minDeg3_of_l_le_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : ∀ v, 3 ≤ G.degree v) (hl : l G ≤ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  by_cases h4 : G.radius.toNat = 4
  · exact OpenMath.RadFourP8.conjecture133_rad4_minDeg3 h hδ hl h4
  · exact OpenMath.P7TMain.conjecture133_of_l_le_four G h hl h4

/-- Floor form: minimum degree `≥ 3` and `l(G) < 5`. -/
theorem conjecture133_floor_minDeg3_of_l_lt_five [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : ∀ v, 3 ≤ G.degree v) (hl : l G < 5) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases h4 : G.radius.toNat ≠ 4
  · exact OpenMath.P7TMain.conjecture133_floor_of_l_lt_five G h hl h4
  push Not at h4
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have hpr := OpenMath.WOWII133.radius_toNat_add_one_le_path G h
    have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have h8 := OpenMath.RadFourP8.eight_le_path_of_rad4 h hC hδ (by omega)
  have h8' : (8 : ℝ) ≤ path G := by exact_mod_cast h8
  have hfl : ⌊l G⌋ ≤ 4 := by
    have := Int.floor_lt.mpr (show l G < ((5 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have : (rad : ℝ) = 4 := by simp [rad, h4]
  linarith

/-- **Everything proved here about WOWII 133 (upstream real-valued form), in one statement.**
The conjecture holds for a connected graph `G` if `G` contains a `C4`, or `l ≤ 3`, or `l ≤ 4` with
`rad ≠ 4` (this includes the slice `rad = 3`, `l ≤ 4`), or `rad + l ≤ 6`, or `l ≤ rad - 1`, or `G`
is triangle-free with `rad + l ≤ 7`, or `G` is triangle-free with minimum degree `≥ 3` and `l ≤ 4`, or
`G` has minimum degree `≥ 3`, `l ≤ 4` and some vertex in no triangle, or `G` has minimum degree `≥ 3`
and `l ≤ 4`. Within `l ≤ 4`, what remains open for `C4`-free graphs is `3 < l ≤ 4` with `rad = 4`
when some vertex has degree `≤ 2`. Everything with `l > 4` and `l > rad - 1` is also open, so the
full conjecture is still open. -/
theorem conjecture133_proved_cases [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hcase : (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∨
      l G ≤ 3 ∨
      (l G ≤ 4 ∧ G.radius.toNat ≠ 4) ∨
      (G.radius.toNat : ℝ) + l G ≤ 6 ∨
      l G ≤ (G.radius.toNat : ℝ) - 1 ∨
      ((∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) ∧
        (G.radius.toNat : ℝ) + l G ≤ 7) ∨
      ((∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) ∧
        (∀ v, 3 ≤ G.degree v) ∧ l G ≤ 4) ∨
      ((∀ v, 3 ≤ G.degree v) ∧ (∃ u : α, ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False) ∧ l G ≤ 4) ∨
      ((∀ v, 3 ≤ G.degree v) ∧ l G ≤ 4)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  rcases hcase with hC | hl | ⟨hl, h4⟩ | hl | hl | ⟨hT, hl⟩ | ⟨hT, hδ, hl⟩ | ⟨hδ, hu, hl⟩ | ⟨hδ, hl⟩
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  · exact OpenMath.WOWII133L3.conjecture133_of_l_le_three G h hl
  · exact OpenMath.P7TMain.conjecture133_of_l_le_four G h hl h4
  · exact conjecture133_of_radius_add_l_le_six G h hl
  · exact OpenMath.WOWII133.conjecture133_of_l_le_radius_sub_one G h hl
  · exact conjecture133_triangleFree_of_radius_add_l_le_seven G h hT hl
  · exact conjecture133_triangleFree_minDeg3_of_l_le_four G h hT hδ hl
  · exact conjecture133_minDeg3_noTriVertex_of_l_le_four G h hδ hu hl
  · exact conjecture133_minDeg3_of_l_le_four G h hδ hl

/-- The real-valued form implies the floor form (`⌊l⌋ ≤ l`, and with a `C4` both sides use exponent 0). -/
theorem floor_of_real [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (hr : let rad := G.radius.toNat
      let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
      let cC4 : ℕ := if hasC4 then 0 else 1
      (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  dsimp only at hr ⊢
  split_ifs at hr ⊢ with hc
  · simpa using hr
  · have := Int.floor_le (l G)
    simp only [pow_one] at hr ⊢
    linarith

/-- **Floor form, everything proved here in one statement.**
The floor form holds if `G` contains a `C4`, or `l < 4`, or `l < 5` with `rad ≠ 4`, or
`rad + l ≤ 6`, or `l ≤ rad - 1`, or `G` is triangle-free with `rad + l ≤ 7`, or `G` is triangle-free
with minimum degree `≥ 3` and `l < 5`, or `G` has minimum degree `≥ 3`, `l < 5` and some vertex in no
triangle, or `G` has minimum degree `≥ 3` and `l < 5`. -/
theorem conjecture133_floor_proved_cases [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected)
    (hcase : (∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) ∨
      l G < 4 ∨
      (l G < 5 ∧ G.radius.toNat ≠ 4) ∨
      (G.radius.toNat : ℝ) + l G ≤ 6 ∨
      l G ≤ (G.radius.toNat : ℝ) - 1 ∨
      ((∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) ∧
        (G.radius.toNat : ℝ) + l G ≤ 7) ∨
      ((∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) ∧
        (∀ v, 3 ≤ G.degree v) ∧ l G < 5) ∨
      ((∀ v, 3 ≤ G.degree v) ∧ (∃ u : α, ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False) ∧ l G < 5) ∨
      ((∀ v, 3 ≤ G.degree v) ∧ l G < 5)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  rcases hcase with hC | hl | ⟨hl, h4⟩ | hl | hl | ⟨hT, hl⟩ | ⟨hT, hδ, hl⟩ | ⟨hδ, hu, hl⟩ | ⟨hδ, hl⟩
  · exact floor_of_real G (conjecture133_proved_cases G h (Or.inl hC))
  · exact OpenMath.WOWII133L3.conjecture133_floor_of_l_lt_four G h hl
  · exact OpenMath.P7TMain.conjecture133_floor_of_l_lt_five G h hl h4
  · exact floor_of_real G (conjecture133_proved_cases G h (Or.inr (Or.inr (Or.inr (Or.inl hl)))))
  · exact floor_of_real G (conjecture133_proved_cases G h (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hl))))))
  · exact floor_of_real G (conjecture133_proved_cases G h
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hT, hl⟩)))))))
  · exact conjecture133_floor_triangleFree_minDeg3_of_l_lt_five G h hT hδ hl
  · exact conjecture133_floor_minDeg3_noTriVertex_of_l_lt_five G h hδ hu hl
  · exact conjecture133_floor_minDeg3_of_l_lt_five G h hδ hl

end OpenMath.WOWII133Summary

#print axioms OpenMath.WOWII133Summary.conjecture133_of_radius_add_l_le_six
#print axioms OpenMath.WOWII133Summary.conjecture133_triangleFree_of_radius_add_l_le_seven
#print axioms OpenMath.WOWII133Summary.conjecture133_triangleFree_minDeg3_of_l_le_four
#print axioms OpenMath.WOWII133Summary.conjecture133_floor_triangleFree_minDeg3_of_l_lt_five
#print axioms OpenMath.WOWII133Summary.conjecture133_minDeg3_noTriVertex_of_l_le_four
#print axioms OpenMath.WOWII133Summary.conjecture133_floor_minDeg3_noTriVertex_of_l_lt_five
#print axioms OpenMath.WOWII133Summary.conjecture133_proved_cases
#print axioms OpenMath.WOWII133Summary.conjecture133_floor_proved_cases
#print axioms OpenMath.WOWII133Summary.conjecture133_minDeg3_of_l_le_four
#print axioms OpenMath.WOWII133Summary.conjecture133_floor_minDeg3_of_l_lt_five
