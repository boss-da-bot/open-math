import OpenMath.P7Core
import OpenMath.WOWII133L4

/-!
# Triangle-free C4-free graphs without an induced P7 have `l(G) ≤ 3`

Same induction as `P6Count.lean`. Without triangles the cheap configurations are
* a vertex with at most one `S`-neighbour (cost `≤ 2`), and
* two adjacent vertices with exactly two `S`-neighbours each (cost `≤ 6` for two vertices).
If neither exists, the generated case analysis `P7Core.core7_A4` gives `A G S v ≤ 3` for all `v`.

For a triangle-free graph, `l(G)` is the average degree. Consequence: WOWII 133 holds for every
connected triangle-free graph with `l(G) ≤ 4` and `rad(G) ≠ 4`.
-/

namespace OpenMath.P7Count

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free OpenMath.P6Core OpenMath.P7Core
  OpenMath.P6Count

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

lemma sum_ind_le_one (T : Finset α) (p : α) : ∑ v ∈ T, (if v = p then 1 else 0) ≤ 1 := by
  rw [Finset.sum_ite_eq']
  split_ifs <;> simp

lemma A_le_of_nbrs2 {S : Finset α} {s y p : α} (h : ∀ z ∈ S, G.Adj s z → z = y ∨ z = p) :
    A G S s ≤ 2 := by
  refine (A_le_card_filter S s).trans ?_
  have : S.filter (G.Adj s) ⊆ {y, p} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    rcases h x hx.1 hx.2 with rfl | rfl <;> simp
  exact (Finset.card_le_card this).trans Finset.card_le_two

lemma A_le_of_nbrs1 {S : Finset α} {s p : α} (h : ∀ z ∈ S, G.Adj s z → z = p) :
    A G S s ≤ 1 := by
  refine (A_le_card_filter S s).trans ?_
  have : S.filter (G.Adj s) ⊆ {p} := by
    intro x hx
    rw [Finset.mem_filter] at hx
    simp [h x hx.1 hx.2]
  exact (Finset.card_le_card this).trans (by simp)

theorem sum_A_le_three_of_P7 (hC4 : C4free G)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
    (hP7 : ∀ L, IP G L → L.length ≤ 6) (S : Finset α) :
    ∑ v ∈ S, A G S v ≤ 3 * S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
  by_cases c1 : ∃ s ∈ S, ∃ p : α, ∀ x ∈ S, G.Adj s x → x = p
  · obtain ⟨s, hs, p, hp⟩ := c1
    have hAs : A G S s ≤ 1 := A_le_of_nbrs1 hp
    refine step hs (ih _ (Finset.erase_ssubset hs)) 1 (by omega) ?_
    have hle : ∀ v ∈ S.erase s,
        A G S v ≤ A G (S.erase s) v + (if v = p then 1 else 0) := by
      intro v hv
      by_cases hvp : v = p
      · rw [if_pos hvp]; exact A_erase_le S s v
      · rw [if_neg hvp, add_zero]
        exact le_of_eq (A_erase_of_nadj fun h => hvp (hp v (Finset.mem_of_mem_erase hv) h.symm))
    have h1 := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib] at h1
    have h2 := sum_ind_le_one (S.erase s) p
    omega
  by_cases c4 : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ ∃ p q : α,
      (∀ z ∈ S, G.Adj x z → z = y ∨ z = p) ∧ (∀ z ∈ S, G.Adj y z → z = x ∨ z = q)
  · obtain ⟨x, hx, y, hy, hxy, p, q, hpx, hqy⟩ := c4
    have hyx : y ≠ x := hxy.ne.symm
    have hy' : y ∈ S.erase x := Finset.mem_erase.mpr ⟨hyx, hy⟩
    have hsub : (S.erase x).erase y ⊂ S :=
      (Finset.erase_ssubset hy').trans_le (Finset.erase_subset x S)
    have ih' := ih _ hsub
    have hAx : A G S x ≤ 2 := A_le_of_nbrs2 hpx
    have hAy : A G (S.erase x) y ≤ 1 := by
      apply A_le_of_nbrs1 (p := q)
      intro z hz hyz
      rcases hqy z (Finset.mem_of_mem_erase hz) hyz with rfl | h
      · exact absurd rfl (Finset.ne_of_mem_erase hz)
      · exact h
    -- first deletion
    have hle1 : ∀ v ∈ S.erase x, A G S v ≤ A G (S.erase x) v +
        ((if v = y then 1 else 0) + (if v = p then 1 else 0)) := by
      intro v hv
      by_cases hxv : G.Adj v x
      · have h0 := A_erase_le (G := G) S x v
        have h1 : 1 ≤ (if v = y then 1 else 0) + (if v = p then 1 else 0) := by
          rcases hpx v (Finset.mem_of_mem_erase hv) hxv.symm with h | h <;> simp [h]
        omega
      · have := A_erase_of_nadj (S := S) hxv
        omega
    have s1 := Finset.sum_le_sum hle1
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at s1
    have i1 := sum_ind_le_one (S.erase x) y
    have i2 := sum_ind_le_one (S.erase x) p
    -- second deletion
    have hle2 : ∀ v ∈ (S.erase x).erase y, A G (S.erase x) v ≤ A G ((S.erase x).erase y) v +
        (if v = q then 1 else 0) := by
      intro v hv
      by_cases hyv : G.Adj v y
      · rcases hqy v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) hyv.symm with
          rfl | rfl
        · exact absurd rfl (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv))
        · rw [if_pos rfl]; exact A_erase_le _ y v
      · rw [A_erase_of_nadj (S := S.erase x) hyv]; omega
    have s2 := Finset.sum_le_sum hle2
    rw [Finset.sum_add_distrib] at s2
    have i3 := sum_ind_le_one ((S.erase x).erase y) q
    have e1 := Finset.add_sum_erase S (A G S) hx
    have e2 := Finset.add_sum_erase (S.erase x) (A G (S.erase x)) hy'
    have c1 := Finset.card_erase_of_mem hx
    have c2 := Finset.card_erase_of_mem hy'
    have hS2 : 2 ≤ S.card := by
      have : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨y, hy'⟩
      omega
    omega
  -- core
  have n1 : NC1 G S := by
    intro s hs p
    by_contra h
    exact c1 ⟨s, hs, p, fun x hx hsx => by_contra fun hxp => h ⟨x, hx, hsx, hxp⟩⟩
  have n4 : NC4 G S := by
    intro x hx y hy hxy p q
    by_contra h
    simp only [not_or] at h
    exact c4 ⟨x, hx, y, hy, hxy, p, q,
      fun z hz hxz => by
        by_contra hz'
        simp only [not_or] at hz'
        exact h.1 ⟨z, hz, hxz, hz'.1, hz'.2⟩,
      fun z hz hyz => by
        by_contra hz'
        simp only [not_or] at hz'
        exact h.2 ⟨z, hz, hyz, hz'.1, hz'.2⟩⟩
  have hA3 : ∀ v ∈ S, A G S v ≤ 3 := by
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
    exact core7_A4 hC4 hP7 hT n1 n4 hv (hIS hu1) (hIS m2) (hIS m3) (hIS m4)
      (hIv u1 hu1) (hIv u2 m2) (hIv u3 m3) (hIv u4 m4)
      (hind u1 hu1 u2 m2) (hind u1 hu1 u3 m3) (hind u1 hu1 u4 m4) (hind u2 m2 u3 m3)
      (hind u2 m2 u4 m4) (hind u3 m3 u4 m4)
      (Finset.ne_of_mem_erase h2).symm (Finset.ne_of_mem_erase h3').symm
      (Finset.ne_of_mem_erase h4').symm d23 d24 d34
  have := Finset.sum_le_card_nsmul S (A G S) 3 hA3
  rw [smul_eq_mul] at this
  linarith

omit [DecidableRel G.Adj] in
/-- **`l(G) ≤ 3` for triangle-free `C4`-free graphs without an induced `P7`.** -/
theorem l_le_three_of_P7 (hC4 : C4free G)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False)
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
      _ ≤ 3 * (Finset.univ : Finset α).card := sum_A_le_three_of_P7 hC4 hT hP7 _
      _ = 3 * Fintype.card α := by rw [Finset.card_univ]
  have h' : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤ ((3 * Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

omit [DecidableRel G.Adj] in
/-- A triangle-free `C4`-free graph with `l(G) > 3` has an induced path on 7 vertices. -/
theorem seven_le_path (hC4 : C4free G)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) (hl : 3 < l G) :
    7 ≤ path G := by
  by_contra h
  push Not at h
  have hP7 : ∀ L, IP G L → L.length ≤ 6 := fun L hL => by
    have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL)
    omega
  have := l_le_three_of_P7 hC4 hT hP7
  linarith

/-- **WOWII 133 (upstream real-valued form) holds for every connected triangle-free graph with
`l(G) ≤ 4` and `rad(G) ≠ 4`.** -/
theorem conjecture133_triangleFree_of_l_le_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) (hl : l G ≤ 4)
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
  have h7 := seven_le_path hC hT hl3
  have : G.radius.toNat + 4 ≤ path G := by omega
  have h' : (G.radius.toNat : ℝ) + 4 ≤ path G := by exact_mod_cast this
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- The floor form for connected triangle-free graphs with `l(G) < 5` and `rad(G) ≠ 4`. -/
theorem conjecture133_floor_triangleFree_of_l_lt_five [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected)
    (hT : ∀ {a b c : α}, G.Adj a b → G.Adj a c → G.Adj b c → False) (hl : l G < 5)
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
  have h7 := seven_le_path hC hT (by linarith)
  have : G.radius.toNat + 4 ≤ path G := by omega
  have h' : (G.radius.toNat : ℝ) + 4 ≤ path G := by exact_mod_cast this
  have hfl : ⌊l G⌋ ≤ 4 := by
    have := Int.floor_lt.mpr (show l G < ((5 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 4 := by exact_mod_cast hfl
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

end OpenMath.P7Count

#print axioms OpenMath.P7Count.l_le_three_of_P7
#print axioms OpenMath.P7Count.conjecture133_triangleFree_of_l_le_four
#print axioms OpenMath.P7Count.conjecture133_floor_triangleFree_of_l_lt_five
