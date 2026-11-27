import OpenMath.P6Core
import OpenMath.WOWII133L3

/-!
# C4-free graphs without an induced P6 have `l(G) ≤ 3`

If `G` has no `C4` subgraph and no induced path on 6 vertices, then `∑_v α(G[N(v)]) ≤ 3 |V|`.
The Petersen graph shows this is tight.

Proof: strong induction on a vertex set `S`, with `A G S v = α(G[N(v) ∩ S])`. A vertex `s` is
*cheap* if deleting it lowers the sum by at most `3`:
* `s` has at most one `S`-neighbour, or
* `s` lies in a triangle `s a b` and has at most one more `S`-neighbour, or
* `s` lies in two triangles `s a b`, `s c d` and has no other `S`-neighbour.
If there is no cheap vertex, the generated case analyses in `P6Core.lean` show that `G[S]` has
no triangle and every `A G S v ≤ 3`.

Consequence: WOWII 133 holds for every connected graph with `l(G) ≤ 4` and `rad(G) ∉ {3, 4}`.
-/

namespace OpenMath.P6Count

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free OpenMath.P6Core

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

lemma A_erase_of_nadj {S : Finset α} {s v : α} (h : ¬ G.Adj v s) :
    A G S v = A G (S.erase s) v := by
  apply A_congr
  ext w
  simp only [Finset.mem_filter, Finset.mem_erase]
  constructor
  · rintro ⟨hw, hvw⟩
    exact ⟨⟨fun e => h (e ▸ hvw), hw⟩, hvw⟩
  · rintro ⟨⟨_, hw⟩, hvw⟩
    exact ⟨hw, hvw⟩

lemma step {S : Finset α} {s : α} (hs : s ∈ S)
    (ih : ∑ v ∈ S.erase s, A G (S.erase s) v ≤ 3 * (S.erase s).card) (k : ℕ)
    (hk : A G S s + k ≤ 3)
    (hle : ∑ v ∈ S.erase s, A G S v ≤ ∑ v ∈ S.erase s, A G (S.erase s) v + k) :
    ∑ v ∈ S, A G S v ≤ 3 * S.card := by
  rw [← Finset.add_sum_erase S _ hs]
  have hcard := Finset.card_erase_of_mem hs
  have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
  have : (S.erase s).card + 1 = S.card := by omega
  nlinarith

lemma card_le_two_of_sub3 {I : Finset α} {a b c : α} (hI : I ⊆ {a, b, c})
    (hab : ¬ (a ∈ I ∧ b ∈ I)) : I.card ≤ 2 := by
  by_cases ha : a ∈ I
  · have hb : b ∉ I := fun hb => hab ⟨ha, hb⟩
    have : I ⊆ {a, c} := by
      intro x hx
      have := hI hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact absurd hx hb
      · exact Or.inr rfl
    exact (Finset.card_le_card this).trans Finset.card_le_two
  · have : I ⊆ {b, c} := by
      intro x hx
      have := hI hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl
      · exact absurd hx ha
      · exact Or.inl rfl
      · exact Or.inr rfl
    exact (Finset.card_le_card this).trans Finset.card_le_two

lemma card_le_two_of_sub4 {I : Finset α} {a b c d : α} (hI : I ⊆ {a, b, c, d})
    (hab : ¬ (a ∈ I ∧ b ∈ I)) (hcd : ¬ (c ∈ I ∧ d ∈ I)) : I.card ≤ 2 := by
  have key : ∀ x y : α, x ∈ ({a, b} : Finset α) → y ∈ ({c, d} : Finset α) →
      (a ∈ I → x = a) → (b ∈ I → x = b) → (c ∈ I → y = c) → (d ∈ I → y = d) → I.card ≤ 2 := by
    intro x y _ _ hxa hxb hyc hyd
    have : I ⊆ {x, y} := by
      intro z hz
      have := hI hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl
      · exact Or.inl (hxa hz).symm
      · exact Or.inl (hxb hz).symm
      · exact Or.inr (hyc hz).symm
      · exact Or.inr (hyd hz).symm
    exact (Finset.card_le_card this).trans Finset.card_le_two
  by_cases ha : a ∈ I
  · have hb : b ∉ I := fun hb => hab ⟨ha, hb⟩
    by_cases hc : c ∈ I
    · have hd : d ∉ I := fun hd => hcd ⟨hc, hd⟩
      exact key a c (by simp) (by simp) (fun _ => rfl) (fun h => absurd h hb) (fun _ => rfl)
        (fun h => absurd h hd)
    · exact key a d (by simp) (by simp) (fun _ => rfl) (fun h => absurd h hb)
        (fun h => absurd h hc) (fun _ => rfl)
  · by_cases hc : c ∈ I
    · have hd : d ∉ I := fun hd => hcd ⟨hc, hd⟩
      exact key b c (by simp) (by simp) (fun h => absurd h ha) (fun _ => rfl) (fun _ => rfl)
        (fun h => absurd h hd)
    · exact key b d (by simp) (by simp) (fun h => absurd h ha) (fun _ => rfl)
        (fun h => absurd h hc) (fun _ => rfl)

theorem sum_A_le_three (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5) (S : Finset α) :
    ∑ v ∈ S, A G S v ≤ 3 * S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
  -- cheap vertex of the first kind
  by_cases c1 : ∃ s ∈ S, ∃ p : α, ∀ x ∈ S, G.Adj s x → x = p
  · obtain ⟨s, hs, p, hp⟩ := c1
    have hAs : A G S s ≤ 1 := by
      refine (A_le_card_filter S s).trans ?_
      have : S.filter (G.Adj s) ⊆ {p} := by
        intro x hx
        rw [Finset.mem_filter] at hx
        simp [hp x hx.1 hx.2]
      exact (Finset.card_le_card this).trans (by simp)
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
    have h2 : ∑ v ∈ S.erase s, (if v = p then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp
    omega
  -- cheap vertex of the second kind
  by_cases c2 : ∃ s ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c : α, G.Adj s a ∧ G.Adj s b ∧ G.Adj a b ∧
      ∀ x ∈ S, G.Adj s x → x = a ∨ x = b ∨ x = c
  · obtain ⟨s, hs, a, ha, b, hb, c, hsa, hsb, hab, hN⟩ := c2
    have hAs : A G S s ≤ 2 := by
      obtain ⟨I, hIS, hIv, hind, hc⟩ := exists_A (G := G) S s
      rw [← hc]
      apply card_le_two_of_sub3 (a := a) (b := b) (c := c)
      · intro x hx
        rcases hN x (hIS hx) (hIv x hx) with rfl | rfl | rfl <;> simp
      · rintro ⟨h1, h2⟩
        exact hind a h1 b h2 hab
    refine step hs (ih _ (Finset.erase_ssubset hs)) 1 (by omega) ?_
    have hle : ∀ v ∈ S.erase s,
        A G S v ≤ A G (S.erase s) v + (if v = c then 1 else 0) := by
      intro v hv
      have hvS := Finset.mem_of_mem_erase hv
      by_cases hsv : G.Adj s v
      · rcases hN v hvS hsv with rfl | rfl | rfl
        · exact (A_erase_le_swap hC4 hb hsb.ne.symm hsv hab.symm hsb).trans (Nat.le_add_right _ _)
        · exact (A_erase_le_swap hC4 ha hsa.ne.symm hsv hab hsa).trans (Nat.le_add_right _ _)
        · rw [if_pos rfl]; exact A_erase_le S s v
      · exact (le_of_eq (A_erase_of_nadj fun h => hsv h.symm)).trans (Nat.le_add_right _ _)
    have h1 := Finset.sum_le_sum hle
    rw [Finset.sum_add_distrib] at h1
    have h2 : ∑ v ∈ S.erase s, (if v = c then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']
      split_ifs <;> simp
    omega
  -- cheap vertex of the third kind
  by_cases c3 : ∃ s ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, G.Adj s a ∧ G.Adj s b ∧
      G.Adj a b ∧ G.Adj s c ∧ G.Adj s d ∧ G.Adj c d ∧
      ∀ x ∈ S, G.Adj s x → x = a ∨ x = b ∨ x = c ∨ x = d
  · obtain ⟨s, hs, a, ha, b, hb, c, hc, d, hd, hsa, hsb, hab, hsc, hsd, hcd, hN⟩ := c3
    have hAs : A G S s ≤ 2 := by
      obtain ⟨I, hIS, hIv, hind, hcI⟩ := exists_A (G := G) S s
      rw [← hcI]
      apply card_le_two_of_sub4 (a := a) (b := b) (c := c) (d := d)
      · intro x hx
        rcases hN x (hIS hx) (hIv x hx) with rfl | rfl | rfl | rfl <;> simp
      · rintro ⟨h1, h2⟩
        exact hind a h1 b h2 hab
      · rintro ⟨h1, h2⟩
        exact hind c h1 d h2 hcd
    refine step hs (ih _ (Finset.erase_ssubset hs)) 0 (by omega) ?_
    have hle : ∀ v ∈ S.erase s, A G S v ≤ A G (S.erase s) v := by
      intro v hv
      have hvS := Finset.mem_of_mem_erase hv
      by_cases hsv : G.Adj s v
      · rcases hN v hvS hsv with rfl | rfl | rfl | rfl
        · exact A_erase_le_swap hC4 hb hsb.ne.symm hsv hab.symm hsb
        · exact A_erase_le_swap hC4 ha hsa.ne.symm hsv hab hsa
        · exact A_erase_le_swap hC4 hd hsd.ne.symm hsv hcd.symm hsd
        · exact A_erase_le_swap hC4 hc hsc.ne.symm hsv hcd hsc
      · exact le_of_eq (A_erase_of_nadj fun h => hsv h.symm)
    have := Finset.sum_le_sum hle
    omega
  -- no cheap vertex: the core lemmas apply
  have n1 : NC1 G S := by
    intro s hs p
    by_contra h
    exact c1 ⟨s, hs, p, fun x hx hsx => by_contra fun hxp => h ⟨x, hx, hsx, hxp⟩⟩
  have n2 : NC2 G S := by
    intro s hs a ha b hb c hsa hsb hab
    by_contra h
    exact c2 ⟨s, hs, a, ha, b, hb, c, hsa, hsb, hab, fun x hx hsx => by
      by_contra hx'
      simp only [not_or] at hx'
      exact h ⟨x, hx, hsx, hx'.1, hx'.2.1, hx'.2.2⟩⟩
  have n3 : NC3 G S := by
    intro s hs a ha b hb c hc d hd hsa hsb hab hsc hsd hcd
    by_contra h
    exact c3 ⟨s, hs, a, ha, b, hb, c, hc, d, hd, hsa, hsb, hab, hsc, hsd, hcd, fun x hx hsx => by
      by_contra hx'
      simp only [not_or] at hx'
      exact h ⟨x, hx, hsx, hx'.1, hx'.2.1, hx'.2.2.1, hx'.2.2.2⟩⟩
  have noTri : ∀ {a b c : α}, a ∈ S → b ∈ S → c ∈ S → G.Adj a b → G.Adj a c → G.Adj b c →
      False := fun ma mb mc hab hac hbc => core_tri hC4 hP6 n1 n2 n3 ma mb mc hab hac hbc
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
    exact core_A4 hC4 hP6 n1 n2 n3 noTri hv (hIS hu1) (hIS m2) (hIS m3) (hIS m4)
      (hIv u1 hu1) (hIv u2 m2) (hIv u3 m3) (hIv u4 m4)
      (hind u1 hu1 u2 m2) (hind u1 hu1 u3 m3) (hind u1 hu1 u4 m4) (hind u2 m2 u3 m3)
      (hind u2 m2 u4 m4) (hind u3 m3 u4 m4)
      (Finset.ne_of_mem_erase h2).symm (Finset.ne_of_mem_erase h3').symm
      (Finset.ne_of_mem_erase h4').symm d23 d24 d34
  have := Finset.sum_le_card_nsmul S (A G S) 3 hA3
  rw [smul_eq_mul] at this
  linarith

omit [DecidableRel G.Adj] in
/-- **A `C4`-free graph with no induced `P6` has `∑_v α(N(v)) ≤ 3n`.** -/
theorem sum_indepNeighborsCard_le_three (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5) :
    ∑ v, indepNeighborsCard G v ≤ 3 * Fintype.card α := by
  classical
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
    _ ≤ 3 * (Finset.univ : Finset α).card := sum_A_le_three hC4 hP6 _
    _ = 3 * Fintype.card α := by rw [Finset.card_univ]

omit [DecidableRel G.Adj] in
/-- **`l(G) ≤ 3` for `C4`-free graphs without an induced `P6`** (tight for the Petersen graph). -/
theorem l_le_three (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5) : l G ≤ 3 := by
  simp only [l, averageIndepNeighbors, indepNeighbors]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  have h := sum_indepNeighborsCard_le_three hC4 hP6
  have h' : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤ ((3 * Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

omit [DecidableRel G.Adj] in
/-- Contrapositive: a `C4`-free graph with `l(G) > 3` has an induced path on 6 vertices. -/
theorem six_le_path_of_three_lt_l (hC4 : C4free G) (hl : 3 < l G) : 6 ≤ path G := by
  by_contra h
  push Not at h
  have hP6 : ∀ L, IP G L → L.length ≤ 5 := fun L hL => by
    have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL)
    omega
  have := l_le_three hC4 hP6
  linarith

end OpenMath.P6Count

#print axioms OpenMath.P6Count.l_le_three
#print axioms OpenMath.P6Count.six_le_path_of_three_lt_l
