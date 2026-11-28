
/-- No triangle through `v0` at all. -/
theorem eight_le_path_of_q0_noTri (hC4 : C4free G) (hδ : ∀ v, 3 ≤ G.degree v)
    {v0 v1 v2 v3 v4 : α} (a_0_1 : G.Adj v0 v1) (a_1_2 : G.Adj v1 v2) (a_2_3 : G.Adj v2 v3)
    (a_3_4 : G.Adj v3 v4) (hd : G.dist v0 v4 = 4)
    (hT0 : ∀ {b c : α}, G.Adj v0 b → G.Adj v0 c → G.Adj b c → False) : 8 ≤ path G :=
  eight_le_path_of_endTri hC4 hδ a_0_1 a_1_2 a_2_3 a_3_4 hd (fun hb hc hbc => (hT0 hb hc hbc).elim)

/-- **Connected, `C4`-free, minimum degree `≥ 3`, a vertex `u` in no triangle with some `w` at distance
`≥ 4`: induced `P8`.** -/
theorem eight_le_path_of_noTri_vertex (hG : G.Connected) (hC4 : C4free G)
    (hδ : ∀ v, 3 ≤ G.degree v) {u w : α} (huw : 4 ≤ G.dist u w)
    (hu : ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False) : 8 ≤ path G := by
  by_cases h5 : 5 ≤ G.dist u w
  · exact eight_le_path_of_dist_five hG hC4 hδ h5
  obtain ⟨f, hf0, hfa, hfd⟩ := exists_geo hG 4 huw
  have e01 : G.Adj u (f 1) := by have h := hfa 0 (by omega); rw [hf0] at h; exact h
  have hd : G.dist u (f 4) = 4 := hfd 4 (by omega)
  exact eight_le_path_of_q0_noTri hC4 hδ e01 (hfa 1 (by omega)) (hfa 2 (by omega))
    (hfa 3 (by omega)) hd hu

/-- **Connected, `C4`-free, minimum degree `≥ 3`, `rad ≥ 4`, and a vertex in no triangle: induced
`P8`.** -/
theorem eight_le_path_of_rad4_noTri (hG : G.Connected) (hC4 : C4free G)
    (hδ : ∀ v, 3 ≤ G.degree v) (hr : 4 ≤ G.radius.toNat) {u : α}
    (hu : ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False) : 8 ≤ path G := by
  obtain ⟨w, hw⟩ := OpenMath.Chung.exists_dist_eq_eccent hG u
  have h := OpenMath.Chung.radius_toNat_le_eccent_toNat hG u
  exact eight_le_path_of_noTri_vertex hG hC4 hδ (w := w) (by omega) hu

/-- **WOWII 133 for connected graphs with minimum degree `≥ 3`, `rad(G) = 4`, `l(G) ≤ 4` and a vertex
in no triangle** (part of the open radius-4 slice; triangles elsewhere are allowed). -/
theorem conjecture133_rad4_of_noTri_vertex [Nontrivial α] (h : G.Connected)
    (hδ : ∀ v, 3 ≤ G.degree v) {u : α}
    (hu : ∀ {b c : α}, G.Adj u b → G.Adj u c → G.Adj b c → False)
    (hl : l G ≤ 4) (h4 : G.radius.toNat = 4) :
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
  have h8 := eight_le_path_of_rad4_noTri h hC hδ (by omega) hu
  have h8' : (8 : ℝ) ≤ path G := by exact_mod_cast h8
  have : (rad : ℝ) = 4 := by simp [rad, h4]
  linarith

end OpenMath.EndTriP8

#print axioms OpenMath.EndTriP8.eight_le_path_of_endTri
#print axioms OpenMath.EndTriP8.eight_le_path_of_noTri_vertex
#print axioms OpenMath.EndTriP8.eight_le_path_of_rad4_noTri
#print axioms OpenMath.EndTriP8.conjecture133_rad4_of_noTri_vertex
