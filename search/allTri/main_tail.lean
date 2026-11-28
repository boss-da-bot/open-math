
/-- **Connected, `C4`-free, minimum degree `≥ 3` and `rad(G) ≥ 4`: induced `P8`.** -/
theorem eight_le_path_of_rad4 (hG : G.Connected) (hC4 : C4free G) (hδ : ∀ v, 3 ≤ G.degree v)
    (hr : 4 ≤ G.radius.toNat) : 8 ≤ path G := by
  by_contra h8
  have hfar : ∀ a b : α, G.dist a b ≤ 4 := by
    intro a b
    by_contra h5
    exact h8 (eight_le_path_of_dist_five hG hC4 hδ (u := a) (w := b) (by omega))
  have := hG.nonempty
  obtain ⟨u, w, huw⟩ := exists_dist_ge_radius hG (G := G)
  obtain ⟨f, hf0, hfa, hfd⟩ := exists_geo hG 4 (u := u) (w := w) (by omega)
  have e01 : G.Adj u (f 1) := by have h := hfa 0 (by omega); rw [hf0] at h; exact h
  have hd : G.dist u (f 4) = 4 := hfd 4 (by omega)
  obtain ⟨r, hrr⟩ := OpenMath.Chung.exists_dist_eq_eccent hG (f 2)
  have hre := OpenMath.Chung.radius_toNat_le_eccent_toNat hG (f 2)
  have h25 : G.dist (f 2) r = 4 := by have := hfar (f 2) r; omega
  exact h8 (eight_le_path_of_labels hG hC4 hδ hfar e01 (hfa 1 (by omega)) (hfa 2 (by omega))
    (hfa 3 (by omega)) hd h25)

/-- **WOWII 133 for connected graphs with minimum degree `≥ 3` and `rad(G) = 4`.** -/
theorem conjecture133_rad4_minDeg3 [Nontrivial α] (h : G.Connected)
    (hδ : ∀ v, 3 ≤ G.degree v) (hl : l G ≤ 4) (h4 : G.radius.toNat = 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have h8 := eight_le_path_of_rad4 h hC hδ (by omega)
  have h8' : (8 : ℝ) ≤ path G := by exact_mod_cast h8
  have : (rad : ℝ) = 4 := by simp [rad, h4]
  linarith

end OpenMath.RadFourP8

#print axioms OpenMath.RadFourP8.eight_le_path_of_labels
#print axioms OpenMath.RadFourP8.eight_le_path_of_rad4
#print axioms OpenMath.RadFourP8.conjecture133_rad4_minDeg3
