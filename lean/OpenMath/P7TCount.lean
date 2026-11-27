import OpenMath.P7Count

/-!
# Counting with triangles: the reduction for C4-free graphs without an induced P7

Cheap configurations (deleting them lowers `∑ A` by at most 3 per deleted vertex):
* NC1..NC3 as in `P6Count.lean` (single vertices),
* NC4 as in `P7Count.lean` (two adjacent vertices with two `S`-neighbours each),
* NC5 (new): a vertex `w` whose `S`-neighbours are `a, b, c, d` with `c ~ d`, where `a` and `b` have
  only one `S`-neighbour besides `w`. Deleting `a`, `b`, `w` costs at most `4 + 4 + 1 = 9`.

`sum_A_le_three_of_core` reduces `∑_v A ≤ 3 |S|` to a core lemma: in a set with no cheap
configuration every `A ≤ 3`. (The core lemma for C4-free P7-free graphs with triangles is open;
see NOTES.md.)
-/

namespace OpenMath.P7TCount

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free OpenMath.P6Core OpenMath.P7Core
  OpenMath.P6Count OpenMath.P7Count

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

def NC5 (G : SimpleGraph α) (S : Finset α) : Prop :=
  ∀ w ∈ S, ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, c ≠ a → c ≠ b → d ≠ a → d ≠ b →
    G.Adj w a → G.Adj w b → G.Adj w c → G.Adj w d → G.Adj c d → ∀ p q : α,
    (∃ z ∈ S, G.Adj w z ∧ z ≠ a ∧ z ≠ b ∧ z ≠ c ∧ z ≠ d) ∨
    (∃ z ∈ S, G.Adj a z ∧ z ≠ w ∧ z ≠ p) ∨ (∃ z ∈ S, G.Adj b z ∧ z ≠ w ∧ z ≠ q)

/-- One deletion step with an explicit bound on the loss of the other vertices. -/
lemma del_step {S : Finset α} {s : α} (hs : s ∈ S) (B : α → ℕ) (k : ℕ)
    (hle : ∀ v ∈ S.erase s, A G S v ≤ A G (S.erase s) v + B v)
    (hk : A G S s + ∑ v ∈ S.erase s, B v ≤ k) :
    ∑ v ∈ S, A G S v ≤ ∑ v ∈ S.erase s, A G (S.erase s) v + k := by
  rw [← Finset.add_sum_erase S _ hs]
  have h1 := Finset.sum_le_sum hle
  rw [Finset.sum_add_distrib] at h1
  omega

/-- Deleting a vertex `s` whose `S`-neighbours lie in `{y, p}` costs at most 4. -/
lemma del_two {S : Finset α} {s y p : α} (hs : s ∈ S)
    (h : ∀ z ∈ S, G.Adj s z → z = y ∨ z = p) :
    ∑ v ∈ S, A G S v ≤ ∑ v ∈ S.erase s, A G (S.erase s) v + 4 := by
  have hAs : A G S s ≤ 2 := A_le_of_nbrs2 h
  refine del_step hs (fun v => (if v = y then 1 else 0) + (if v = p then 1 else 0)) 4 ?_ ?_
  · intro v hv
    by_cases hsv : G.Adj v s
    · have h0 := A_erase_le (G := G) S s v
      have h1 : 1 ≤ (if v = y then 1 else 0) + (if v = p then 1 else 0) := by
        rcases h v (Finset.mem_of_mem_erase hv) hsv.symm with h | h <;> simp [h]
      omega
    · have := A_erase_of_nadj (S := S) hsv
      omega
  · rw [Finset.sum_add_distrib]
    have i1 := sum_ind_le_one (S.erase s) y
    have i2 := sum_ind_le_one (S.erase s) p
    omega

/-- Deleting a vertex `w` whose `S`-neighbours lie in `{c, d}` with `c ~ d`, both in `S`,
costs at most 1. -/
lemma del_tri (hC4 : C4free G) {S : Finset α} {w c d : α} (hw : w ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hwc : G.Adj w c) (hwd : G.Adj w d) (hcd : G.Adj c d)
    (h : ∀ z ∈ S, G.Adj w z → z = c ∨ z = d) :
    ∑ v ∈ S, A G S v ≤ ∑ v ∈ S.erase w, A G (S.erase w) v + 1 := by
  have hAw : A G S w ≤ 1 := by
    obtain ⟨I, hIS, hIv, hind, hcI⟩ := exists_A (G := G) S w
    rw [← hcI]
    have hsub : I ⊆ {c, d} := by
      intro x hx
      rcases h x (hIS hx) (hIv x hx) with rfl | rfl <;> simp
    by_contra hlt
    push Not at hlt
    have hcard : I = {c, d} := Finset.eq_of_subset_of_card_le hsub
      ((Finset.card_le_two).trans hlt)
    have hcI' : c ∈ I := by rw [hcard]; simp
    have hdI' : d ∈ I := by rw [hcard]; simp
    exact hind c hcI' d hdI' hcd
  refine del_step hw (fun _ => 0) 1 ?_ (by simp; omega)
  intro v hv
  have hvS := Finset.mem_of_mem_erase hv
  by_cases hwv : G.Adj w v
  · rcases h v hvS hwv with rfl | rfl
    · simpa using A_erase_le_swap hC4 hd hwd.ne.symm hwv hcd.symm hwd
    · simpa using A_erase_le_swap hC4 hc hwc.ne.symm hwv hcd hwc
  · simpa using (le_of_eq (A_erase_of_nadj (S := S) fun h => hwv h.symm))

omit [Fintype α] in
lemma mem_erase_of {S : Finset α} {x y : α} (hx : x ∈ S) (h : x ≠ y) : x ∈ S.erase y :=
  Finset.mem_erase.mpr ⟨h, hx⟩

theorem sum_A_le_three_of_core (hC4 : C4free G)
    (core : ∀ S : Finset α, NC1 G S → NC2 G S → NC3 G S → NC4 G S → NC5 G S →
      ∀ v ∈ S, A G S v ≤ 3) (S : Finset α) :
    ∑ v ∈ S, A G S v ≤ 3 * S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
  -- NC1
  by_cases c1 : ∃ s ∈ S, ∃ p : α, ∀ x ∈ S, G.Adj s x → x = p
  · obtain ⟨s, hs, p, hp⟩ := c1
    have h := del_two (G := G) hs (y := p) (p := p) (fun z hz hsz => Or.inl (hp z hz hsz))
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
  -- NC2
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
    have h2 := sum_ind_le_one (S.erase s) c
    omega
  -- NC3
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
  -- NC4
  by_cases c4 : ∃ x ∈ S, ∃ y ∈ S, G.Adj x y ∧ ∃ p q : α,
      (∀ z ∈ S, G.Adj x z → z = y ∨ z = p) ∧ (∀ z ∈ S, G.Adj y z → z = x ∨ z = q)
  · obtain ⟨x, hx, y, hy, hxy, p, q, hpx, hqy⟩ := c4
    have hy' : y ∈ S.erase x := mem_erase_of hy hxy.ne.symm
    have hsub : (S.erase x).erase y ⊂ S :=
      (Finset.erase_ssubset hy').trans_le (Finset.erase_subset x S)
    have ih' := ih _ hsub
    have s1 := del_two (G := G) hx hpx
    have s2 := del_two (G := G) (S := S.erase x) hy' (y := q) (p := q) (fun z hz hyz => by
      rcases hqy z (Finset.mem_of_mem_erase hz) hyz with rfl | h
      · exact absurd rfl (Finset.ne_of_mem_erase hz)
      · exact Or.inl h)
    have c1 := Finset.card_erase_of_mem hx
    have c2 := Finset.card_erase_of_mem hy'
    have : 0 < (S.erase x).card := Finset.card_pos.mpr ⟨y, hy'⟩
    -- second step costs at most 2, but 4 is enough? we need total <= 6
    have hAy : A G (S.erase x) y ≤ 1 := by
      apply A_le_of_nbrs1 (p := q)
      intro z hz hyz
      rcases hqy z (Finset.mem_of_mem_erase hz) hyz with rfl | h
      · exact absurd rfl (Finset.ne_of_mem_erase hz)
      · exact h
    have s2' : ∑ v ∈ S.erase x, A G (S.erase x) v ≤
        ∑ v ∈ (S.erase x).erase y, A G ((S.erase x).erase y) v + 2 := by
      refine del_step hy' (fun v => if v = q then 1 else 0) 2 ?_ ?_
      · intro v hv
        by_cases hyv : G.Adj v y
        · rcases hqy v (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hv)) hyv.symm with
            rfl | rfl
          · exact absurd rfl (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hv))
          · rw [if_pos rfl]; exact A_erase_le _ y v
        · rw [A_erase_of_nadj (S := S.erase x) hyv]; omega
      · have := sum_ind_le_one ((S.erase x).erase y) q
        omega
    omega
  -- NC5
  by_cases c5 : ∃ w ∈ S, ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧
      G.Adj w a ∧ G.Adj w b ∧ G.Adj w c ∧ G.Adj w d ∧ G.Adj c d ∧ ∃ p q : α,
      (∀ z ∈ S, G.Adj w z → z = a ∨ z = b ∨ z = c ∨ z = d) ∧
      (∀ z ∈ S, G.Adj a z → z = w ∨ z = p) ∧ (∀ z ∈ S, G.Adj b z → z = w ∨ z = q)
  · obtain ⟨w, hw, a, ha, b, hb, c, hc, d, hd, hca, hcb, hda, hdb, hwa, hwb, hwc, hwd, hcd,
      p, q, hNw, hNa, hNb⟩ := c5
    by_cases hab : a = b
    · subst hab
      exact absurd ⟨w, hw, c, hc, d, hd, a, hwc, hwd, hcd, fun x hx hwx => by
        rcases hNw x hx hwx with h | h | h | h
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inr h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h)⟩ c2
    have hb1 : b ∈ S.erase a := mem_erase_of hb (Ne.symm hab)
    have hw1 : w ∈ S.erase a := mem_erase_of hw hwa.ne
    have hw2 : w ∈ (S.erase a).erase b := mem_erase_of hw1 hwb.ne
    have hc2 : c ∈ (S.erase a).erase b := mem_erase_of (mem_erase_of hc hca) hcb
    have hd2 : d ∈ (S.erase a).erase b := mem_erase_of (mem_erase_of hd hda) hdb
    have s1 := del_two (G := G) ha (y := w) (p := p) hNa
    have s2 := del_two (G := G) (S := S.erase a) hb1 (y := w) (p := q)
      (fun z hz hbz => hNb z (Finset.mem_of_mem_erase hz) hbz)
    have s3 := del_tri (G := G) hC4 hw2 hc2 hd2 hwc hwd hcd (fun z hz hwz => by
      have hz1 := Finset.ne_of_mem_erase hz
      have hz2 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz)
      rcases hNw z (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)) hwz with h | h | h | h
      · exact absurd h hz2
      · exact absurd h hz1
      · exact Or.inl h
      · exact Or.inr h)
    have hsub : ((S.erase a).erase b).erase w ⊂ S :=
      ((Finset.erase_ssubset hw2).trans_le (Finset.erase_subset _ _)).trans_le
        (Finset.erase_subset _ _)
    have ih' := ih _ hsub
    have k1 := Finset.card_erase_of_mem ha
    have k2 := Finset.card_erase_of_mem hb1
    have k3 := Finset.card_erase_of_mem hw2
    have : 0 < ((S.erase a).erase b).card := Finset.card_pos.mpr ⟨w, hw2⟩
    omega
  -- core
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
  have n5 : NC5 G S := by
    intro w hw a ha b hb c hc d hd hca hcb hda hdb hwa hwb hwc hwd hcd p q
    by_contra h
    simp only [not_or] at h
    obtain ⟨h1, h2, h3⟩ := h
    exact c5 ⟨w, hw, a, ha, b, hb, c, hc, d, hd, hca, hcb, hda, hdb, hwa, hwb, hwc, hwd, hcd, p, q,
      fun z hz hwz => by
        by_contra hz'
        simp only [not_or] at hz'
        exact h1 ⟨z, hz, hwz, hz'.1, hz'.2.1, hz'.2.2.1, hz'.2.2.2⟩,
      fun z hz haz => by
        by_contra hz'
        simp only [not_or] at hz'
        exact h2 ⟨z, hz, haz, hz'.1, hz'.2⟩,
      fun z hz hbz => by
        by_contra hz'
        simp only [not_or] at hz'
        exact h3 ⟨z, hz, hbz, hz'.1, hz'.2⟩⟩
  have hA3 := core S n1 n2 n3 n4 n5
  have := Finset.sum_le_card_nsmul S (A G S) 3 hA3
  rw [smul_eq_mul] at this
  linarith

end OpenMath.P7TCount

#print axioms OpenMath.P7TCount.sum_A_le_three_of_core
