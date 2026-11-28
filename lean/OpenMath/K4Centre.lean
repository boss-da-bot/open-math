import OpenMath.K4Ecc4

/-!
# (K4) at a centre (eccentricity 4)

Setting: `G` connected, `C4`-free, `path G < 8`, `ecc(v) = 4`, every vertex has eccentricity `≥ 4`, `I` a
(K4) set at `v`. Proof outline found with Gemini (gemini-4-neon) and checked here step by step: along a
shortest path `v x1 x2 x3 y` take `z` far from `x1`. If `d(v,z) = 3` there is an induced hexagon
`v x1 x2 x3 q p` (`hex_false` uses a vertex far from `q`); if `d(v,z) = 4` then `x2 ~ q` (`x2q_false`) or
`x3 ~ r` (`x3r_false`), both refuted using a vertex far from `x2`. Every refutation is an explicit induced
`P8` or a `C4`.
-/

namespace OpenMath.K4Centre

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8 OpenMath.TwoGeodesics
  OpenMath.K4Reduction OpenMath.K4Ecc5 OpenMath.K4Ecc4

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

set_option hygiene false in
macro "nd" : tactic => `(tactic| first
  | assumption
  | exact fun h => absurd h.symm (by assumption)
  | exact nadj_le hG (c := v) (by omega)
  | exact fun h => nadj_le hG (c := v) (by omega) h.symm)

omit [Fintype α] [DecidableEq α] in
lemma nf (hG : G.Connected) {c a b : α} {k m : ℕ} (ha : G.dist c a ≤ k) (hb : m ≤ G.dist c b)
    (h : k + 2 ≤ m) : ¬ G.Adj a b := fun h' => by have := dle hG h' ha; omega

omit [Fintype α] [DecidableEq α] in
lemma nf' (hG : G.Connected) {c a b : α} {k m : ℕ} (ha : G.dist c a ≤ k) (hb : m ≤ G.dist c b)
    (h : k + 2 ≤ m) : ¬ G.Adj b a := fun h' => nf hG ha hb h h'.symm

omit [Fintype α] [DecidableEq α] in
/-- `b` has the unique neighbour `c` next to `v`, so it is not adjacent to another neighbour `a`. -/
lemma nF3 (hC4 : C4free G) {v a b c : α} (hva : G.Adj v a) (hvc : G.Adj v c) (hcb : G.Adj c b)
    (hvb : v ≠ b) (hac : a ≠ c) : ¬ G.Adj a b := fun h => c4 hC4 hva h hcb.symm hvc.symm hvb hac

omit [Fintype α] [DecidableEq α] in
lemma lb (hG : G.Connected) {c a b : α} {m : ℕ} (h : G.Adj a b) (hb : m ≤ G.dist c b) :
    m - 1 ≤ G.dist c a := by have := dle hG (c := c) h (le_refl _); omega

omit [Fintype α] in
/-- A member of `I` good for three given neighbours of `v`. -/
lemma good3 (hC4 : C4free G) {v a b c : α} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (I : Finset α) (hI4 : 4 ≤ I.card) (hIv : ∀ x ∈ I, G.Adj v x)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    ∃ u ∈ I, (u ≠ a ∧ ¬ G.Adj u a) ∧ (u ≠ b ∧ ¬ G.Adj u b) ∧ (u ≠ c ∧ ¬ G.Adj u c) := by
  classical
  have bd : ∀ t, G.Adj v t → (I.filter (fun x => x = t ∨ G.Adj x t)).card ≤ 1 := fun t ht =>
    Finset.card_le_one.mpr fun x hx y hy => by
      rw [Finset.mem_filter] at hx hy
      exact bad_unique hC4 ht (hIv x hx.1) (hIv y hy.1) (hind x hx.1 y hy.1) hx.2 hy.2
  set T := I.filter (fun x => (x ≠ a ∧ ¬ G.Adj x a) ∧ (x ≠ b ∧ ¬ G.Adj x b) ∧
    (x ≠ c ∧ ¬ G.Adj x c)) with hT
  have hsub : I ⊆ T ∪ I.filter (fun x => x = a ∨ G.Adj x a) ∪
      I.filter (fun x => x = b ∨ G.Adj x b) ∪ I.filter (fun x => x = c ∨ G.Adj x c) := by
    intro x hx
    simp only [hT, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : x = a ∨ G.Adj x a
    · exact Or.inl (Or.inl (Or.inr ⟨hx, h1⟩))
    by_cases h2 : x = b ∨ G.Adj x b
    · exact Or.inl (Or.inr ⟨hx, h2⟩)
    by_cases h3 : x = c ∨ G.Adj x c
    · exact Or.inr ⟨hx, h3⟩
    exact Or.inl (Or.inl (Or.inl ⟨hx, not_or.mp h1, not_or.mp h2, not_or.mp h3⟩))
  have h := Finset.card_le_card hsub
  have u1 := Finset.card_union_le (T ∪ I.filter (fun x => x = a ∨ G.Adj x a) ∪
      I.filter (fun x => x = b ∨ G.Adj x b)) (I.filter (fun x => x = c ∨ G.Adj x c))
  have u2 := Finset.card_union_le (T ∪ I.filter (fun x => x = a ∨ G.Adj x a))
      (I.filter (fun x => x = b ∨ G.Adj x b))
  have u3 := Finset.card_union_le T (I.filter (fun x => x = a ∨ G.Adj x a))
  have := bd a ha; have := bd b hb; have := bd c hc
  have hT1 : 0 < T.card := by omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hT1
  rw [hT, Finset.mem_filter] at hu
  exact ⟨u, hu.1, hu.2⟩

set_option hygiene false in
macro "nev" : term => `(ne_d (G := G) (c := v) (by omega))

set_option hygiene false in
/-- Close the goal by an induced `P8` along the seven given edges; non-adjacencies by `nd`. -/
macro "p8" e1:term:max e2:term:max e3:term:max e4:term:max e5:term:max e6:term:max e7:term:max :
    tactic => `(tactic| exact absurd (ip8 $e1 $e2 $e3 $e4 $e5 $e6 $e7 (by nd) (by nd) (by nd)
      (by nd) (by nd) (by nd) (by nd) (by nd) (by nd) (by nd) (by nd) (by nd) (by nd) (by nd)
      (by nd) (by nd) (by nd) (by nd) (by nd) (by nd) (by nd)) (not_le.mpr hP))

omit [Fintype α] in
/-- Two members of `I` good for `x1` and `p`, each with a leg to some `w` adjacent to both `x3` and
`q`, give a `C4`. -/
lemma two_legs_false (hG : G.Connected) (hC4 : C4free G) {v x1 p x3 q : α} (e01 : G.Adj v x1)
    (ep : G.Adj v p) (hx3q : x3 ≠ q) (I : Finset α) (hI4 : 4 ≤ I.card)
    (hIv : ∀ x ∈ I, G.Adj v x) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hL : ∀ x ∈ I, ¬ CliqueLike G x)
    (K : ∀ u ∈ I, (u ≠ x1 ∧ ¬ G.Adj u x1) → (u ≠ p ∧ ¬ G.Adj u p) → ∀ u' ∈ I, u' ≠ u →
      (u' ≠ x1 ∧ ¬ G.Adj u' x1) → (u' ≠ p ∧ ¬ G.Adj u' p) → ∀ w, G.Adj u w → G.dist v w = 2 →
      G.Adj w x3 ∧ G.Adj w q) : False := by
  obtain ⟨a, haI, b, hbI, hab, ha1, hap, hb1, hbp⟩ := two_good hC4 e01 ep I hI4 hIv hind
  obtain ⟨w, haw, dw⟩ := exists_far_nbr hG hC4 (hIv a haI) (hL a haI)
  obtain ⟨w', hbw, dw'⟩ := exists_far_nbr hG hC4 (hIv b hbI) (hL b hbI)
  have h1 := K a haI ha1 hap b hbI (Ne.symm hab) hb1 hbp w haw dw
  have h2 := K b hbI hb1 hbp a haI hab ha1 hap w' hbw dw'
  exact c4 hC4 h1.1 h2.1.symm h2.2 h1.2.symm (w_ne hC4 (hIv a haI) (hIv b hbI) hab haw hbw dw) hx3q

/-- **Hexagon case.** With `z` far from `x1` at distance `3` from `v` (shortest path `v p q z`), a
vertex `s` far from `q` gives an induced `P8` or a `C4`. -/
theorem hex_false (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    (hrad : ∀ t, ∃ s, 4 ≤ G.dist t s) {v : α} (hecc : ∀ t, G.dist v t ≤ 4) (I : Finset α)
    (hI4 : 4 ≤ I.card) (hIv : ∀ x ∈ I, G.Adj v x) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hL : ∀ x ∈ I, ¬ CliqueLike G x) {x1 x2 x3 y z p q : α}
    (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v y = 4)
    (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 y)
    (hz : 4 ≤ G.dist x1 z) (dp : G.dist v p = 1) (dq : G.dist v q = 2) (dz : G.dist v z = 3)
    (ep : G.Adj v p) (epq : G.Adj p q) (eqz : G.Adj q z) : False := by
  classical
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  obtain ⟨u0, hu0I, ⟨hu01, nu01⟩, ⟨hu0p, -⟩, -⟩ := good3 hC4 e01 ep ep I hI4 hIv hind
  have h3q := adj_x3_q_of_far_x1_three hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dz ep epq eqz
    (hIv _ hu0I) hu01 nu01 hu0p
  -- distances from `x1` and from `q`
  have x11 : G.dist x1 x1 ≤ 0 := by simp
  have x12 : G.dist x1 x2 ≤ 1 := dle hG e12 x11
  have x13 : G.dist x1 x3 ≤ 2 := dle hG e23 x12
  have x1q : 3 ≤ G.dist x1 q := lb hG eqz hz
  have x1p : 2 ≤ G.dist x1 p := lb hG epq x1q
  have n1p : ¬ G.Adj x1 p := nf hG x11 x1p (by omega)
  have n1q : ¬ G.Adj x1 q := nf hG x11 x1q (by omega)
  have n2q : ¬ G.Adj x2 q := nf hG x12 x1q (by omega)
  have n2z : ¬ G.Adj x2 z := nf hG x12 hz (by omega)
  have n1z : ¬ G.Adj x1 z := nf hG x11 hz (by omega)
  have n3z : ¬ G.Adj x3 z := nf hG x13 hz (by omega)
  have h1p : x1 ≠ p := ne_d (G := G) (c := x1) (by rw [SimpleGraph.dist_self]; omega)
  have h3z : x3 ≠ z := ne_d (G := G) (c := x1) (by omega)
  have h2q : x2 ≠ q := ne_d (G := G) (c := x1) (by omega)
  have nyz : ¬ G.Adj y z := fun h => c4 hC4 e34 h eqz.symm h3q.symm h3z nev
  have q0 : G.dist q q ≤ 0 := by simp
  have qp : G.dist q p ≤ 1 := dle hG epq.symm q0
  have q3 : G.dist q x3 ≤ 1 := dle hG h3q.symm q0
  have qz : G.dist q z ≤ 1 := dle hG eqz q0
  have q2 : G.dist q x2 ≤ 2 := dle hG e23.symm q3
  have h3q' : x3 ≠ q := nev
  obtain ⟨s, qs⟩ := hrad q
  have dsv : 2 ≤ G.dist v s := by
    have := hG.dist_triangle (u := q) (v := v) (w := s)
    have := dle hG ep.symm qp; omega
  have nqs : ¬ G.Adj q s := nf hG q0 qs (by omega)
  have n3s : ¬ G.Adj x3 s := nf hG q3 qs (by omega)
  have nzs : ¬ G.Adj z s := nf hG qz qs (by omega)
  have n2s : ¬ G.Adj x2 s := nf hG q2 qs (by omega)
  -- facts about a member `u` of `I` good for `p`
  have nuqF : ∀ u, G.Adj v u → u ≠ p → ¬ G.Adj u q := fun u hu hup => nF3 hC4 hu ep epq nev hup
  have hs := hecc s
  rcases (show G.dist v s = 2 ∨ G.dist v s = 3 ∨ G.dist v s = 4 by omega) with ds | ds | ds
  · ---------------- `d(v,s) = 2`
    obtain ⟨a, eva, has, da⟩ := geo2 hG ds
    have hap : a ≠ p := fun h => by rw [h] at has; have := dle hG has qp; omega
    have naq : ¬ G.Adj a q := nF3 hC4 eva ep epq nev hap
    by_cases hA : a = x1 ∨ G.Adj a x1
    · apply two_legs_false hG hC4 e01 ep h3q' I hI4 hIv hind hL
      intro u huI ⟨hu1, nu1⟩ ⟨hup, nup⟩ u' hu'I hu'u ⟨hu'1, nu'1⟩ ⟨hu'p, nu'p⟩ w huw dw
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have hua : u ≠ a ∧ ¬ G.Adj u a := by
        rcases hA with h | h
        · exact h ▸ ⟨hu1, nu1⟩
        · exact ⟨fun h' => nu1 (h' ▸ h), fun h' => c4 hC4 e01 h.symm h'.symm hu.symm nev
            (Ne.symm hu1)⟩
      obtain ⟨hua, nua⟩ := hua
      have leg := leg_attach_of_hex hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dz ep epq eqz h3q
        hu hu1 nu1 hup (hIv u' hu'I) hu'1 hu'p (Ne.symm hu'u) (hind u huI u' hu'I) huw dw
      have nuq := nuqF u hu hup
      have hwq : w ≠ q := fun h => nuq (h ▸ huw)
      have qw : G.dist q w ≤ 2 := by
        rcases leg with h | h | h
        · exact (dle hG h.symm q3).trans (by omega)
        · exact (dle hG h.symm q0).trans (by omega)
        · exact (dle hG h.symm qz).trans (by omega)
      have nws : ¬ G.Adj w s := nf hG qw qs (by omega)
      have nsu : ¬ G.Adj u s := nF3 hC4 hu eva has nev hua
      have naw : ¬ G.Adj a w := nF3 hC4 eva hu huw nev (Ne.symm hua)
      by_contra hne
      by_cases hwq' : G.Adj w q
      · have nw3 : ¬ G.Adj w x3 := fun h' => hne ⟨h', hwq'⟩
        p8 has.symm eva.symm hu huw hwq' h3q.symm e34
      rcases leg with h | h | h
      · have nwz : ¬ G.Adj w z := fun h' => c4 hC4 h h3q eqz h'.symm hwq h3z
        p8 has.symm eva.symm hu huw h h3q eqz
      · exact hwq' h
      · have nw3 : ¬ G.Adj w x3 := fun h' => c4 hC4 h' h3q eqz h.symm hwq h3z
        p8 has.symm eva.symm hu huw h eqz.symm h3q.symm
    · push Not at hA
      obtain ⟨ha1, na1⟩ := hA
      have na2 : ¬ G.Adj a x2 := nF3 hC4 eva e01 e12 nev ha1
      have ns1 : ¬ G.Adj x1 s := nF3 hC4 e01 eva has nev (Ne.symm ha1)
      p8 has.symm eva.symm e01 e12 e23 h3q eqz
  · ---------------- `d(v,s) = 3`
    obtain ⟨a, b, eva, hab, hbs, da, db⟩ := geo3 hG ds
    have qb : 3 ≤ G.dist q b := lb hG hbs qs
    have qa : 2 ≤ G.dist q a := lb hG hab qb
    have hap : a ≠ p := fun h => by rw [h] at qa; omega
    have nqb : ¬ G.Adj q b := nf hG q0 qb (by omega)
    have n3b : ¬ G.Adj x3 b := nf hG q3 qb (by omega)
    have npb : ¬ G.Adj p b := nF3 hC4 ep eva hab nev (Ne.symm hap)
    have naq : ¬ G.Adj a q := nF3 hC4 eva ep epq nev hap
    obtain ⟨u, huI, ⟨hup, nup⟩, ⟨hua, nua⟩, -⟩ := good3 hC4 ep eva eva I hI4 hIv hind
    have hu := hIv u huI
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
    have nuq := nuqF u hu hup
    have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
    by_cases hys : G.Adj y s
    · p8 hu.symm ep epq h3q.symm e34 hys hbs.symm
    by_cases hpa : G.Adj a p
    swap
    · p8 hbs.symm hab.symm eva.symm ep epq h3q.symm e34
    have ha1 : a ≠ x1 := fun h => n1p (h ▸ hpa)
    have na1 : ¬ G.Adj a x1 := fun h => c4 hC4 h e01.symm ep hpa.symm nev h1p
    obtain ⟨u, huI, ⟨hup, nup⟩, ⟨hu1, nu1⟩, ⟨hua, nua⟩⟩ := good3 hC4 ep e01 eva I hI4 hIv hind
    have hu := hIv u huI
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
    have nuq := nuqF u hu hup
    have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
    have nux2 : ¬ G.Adj u x2 := nF3 hC4 hu e01 e12 nev hu1
    have npx2 : ¬ G.Adj p x2 := nF3 hC4 ep e01 e12 nev (Ne.symm h1p)
    by_cases h2b : G.Adj x2 b
    · p8 hu.symm ep epq h3q.symm e23.symm h2b hbs
    have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
    have na2 : ¬ G.Adj a x2 := nF3 hC4 eva e01 e12 nev ha1
    p8 hbs.symm hab.symm eva.symm e01 e12 e23 e34
  · ---------------- `d(v,s) = 4`
    obtain ⟨a, b, c, eva, hab, hbc, hcs, da, db, dc⟩ := geo4 hG ds
    have qc : 3 ≤ G.dist q c := lb hG hcs qs
    have qb : 2 ≤ G.dist q b := lb hG hbc qc
    have nqb : ¬ G.Adj q b := nf hG q0 qb (by omega)
    have nqc : ¬ G.Adj q c := nf hG q0 qc (by omega)
    have n3c : ¬ G.Adj x3 c := nf hG q3 qc (by omega)
    have nzc : ¬ G.Adj z c := nf hG qz qc (by omega)
    by_cases hap : a ≠ p
    · have npb : ¬ G.Adj p b := nF3 hC4 ep eva hab nev (Ne.symm hap)
      have naq : ¬ G.Adj a q := nF3 hC4 eva ep epq nev hap
      obtain ⟨u, huI, ⟨hup, nup⟩, ⟨hua, nua⟩, -⟩ := good3 hC4 ep eva eva I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nuq := nuqF u hu hup
      have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
      by_cases h3b : G.Adj x3 b
      · p8 hu.symm ep epq h3q.symm h3b hbc hcs
      by_cases hyc : G.Adj y c
      · p8 hu.symm eva hab hbc hyc.symm e34.symm h3q
      by_cases hys : G.Adj y s
      · p8 hu.symm eva hab hbc hcs hys.symm e34.symm
      by_cases hpa : G.Adj a p
      · p8 hcs.symm hbc.symm hab.symm hpa epq h3q.symm e34
      · p8 hbc.symm hab.symm eva.symm ep epq h3q.symm e34
    push Not at hap
    have hpb : G.Adj p b := hap ▸ hab
    have hbq : b ≠ q := ne_d (G := G) (c := q) (by rw [SimpleGraph.dist_self]; omega)
    have npx2 : ¬ G.Adj p x2 := nF3 hC4 ep e01 e12 nev (Ne.symm h1p)
    by_cases h2c : G.Adj x2 c
    · obtain ⟨u, huI, ⟨hup, nup⟩, ⟨hu1, nu1⟩, -⟩ := good3 hC4 ep e01 e01 I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nuq := nuqF u hu hup
      have nux2 : ¬ G.Adj u x2 := nF3 hC4 hu e01 e12 nev hu1
      p8 hu.symm ep epq h3q.symm e23.symm h2c hcs
    have n3b : ¬ G.Adj x3 b := fun h => c4 hC4 h.symm h3q epq.symm hpb hbq nev
    have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 ep hpb nev h1p
    by_cases h2b : G.Adj x2 b
    swap
    · p8 hcs.symm hbc.symm hpb.symm ep.symm e01 e12 e23
    have nbz : ¬ G.Adj b z := fun h => c4 hC4 h eqz.symm epq.symm hpb hbq nev
    apply two_legs_false hG hC4 e01 ep h3q' I hI4 hIv hind hL
    intro u huI ⟨hu1, nu1⟩ ⟨hup, nup⟩ u' hu'I hu'u ⟨hu'1, nu'1⟩ ⟨hu'p, nu'p⟩ w huw dw
    have hu := hIv u huI
    have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
    have hu' := hIv u' hu'I
    have du' : G.dist v u' = 1 := dist_eq_one_iff_adj.mpr hu'
    have leg := leg_attach_of_hex hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dz ep epq eqz h3q
      hu hu1 nu1 hup hu' hu'1 hu'p (Ne.symm hu'u) (hind u huI u' hu'I) huw dw
    have nuq := nuqF u hu hup
    have nux2 : ¬ G.Adj u x2 := nF3 hC4 hu e01 e12 nev hu1
    have nub : ¬ G.Adj u b := nF3 hC4 hu ep hpb nev hup
    have nu'x2 : ¬ G.Adj u' x2 := nF3 hC4 hu' e01 e12 nev hu'1
    have nu'b : ¬ G.Adj u' b := nF3 hC4 hu' ep hpb nev hu'p
    have nwp : ¬ G.Adj p w := nF3 hC4 ep hu huw nev (Ne.symm hup)
    have nw1 : ¬ G.Adj x1 w := nF3 hC4 e01 hu huw nev (Ne.symm hu1)
    have hwq : w ≠ q := fun h => nuq (h ▸ huw)
    have hwx2 : w ≠ x2 := fun h => nux2 (h ▸ huw)
    have hwb : w ≠ b := fun h => nub (h ▸ huw)
    have nuu' : ¬ G.Adj u u' := hind u huI u' hu'I
    have nwu' : ¬ G.Adj w u' := fun h => c4 hC4 huw h hu'.symm hu (Ne.symm hu'u) nev
    by_contra hne
    by_cases hwq' : G.Adj w q
    · have nw3 : ¬ G.Adj w x3 := fun h' => hne ⟨h', hwq'⟩
      have qw1 : G.dist q w ≤ 1 := dle hG hwq'.symm q0
      have nwc : ¬ G.Adj w c := nf hG qw1 qc (by omega)
      have nwb : ¬ G.Adj w b := fun h' => c4 hC4 h' hpb.symm epq hwq'.symm nev hbq
      have nwx2 : ¬ G.Adj w x2 := fun h' => c4 hC4 h' e23 h3q hwq'.symm nev h2q
      p8 hcs.symm hbc.symm h2b.symm e23 h3q hwq'.symm huw.symm
    rcases leg with h | h | h
    · have nwz : ¬ G.Adj w z := fun h' => c4 hC4 h h3q eqz h'.symm hwq h3z
      have nwb : ¬ G.Adj w b := fun h' => c4 hC4 h' h2b.symm e23 h.symm hwx2 nev
      by_cases hcw : G.Adj c w
      · p8 hcs.symm hcw huw.symm hu.symm ep epq eqz
      · p8 hcs.symm hbc.symm hpb.symm epq h3q.symm h.symm huw.symm
    · exact hwq' h
    · have nw3 : ¬ G.Adj w x3 := fun h' => c4 hC4 h' h3q eqz h.symm hwq h3z
      by_cases hcw : G.Adj c w
      · have nwx2 : ¬ G.Adj w x2 := fun h' => c4 hC4 hcw.symm hbc.symm h2b.symm h'.symm hwb nev
        p8 hcs.symm hcw huw.symm hu.symm e01 e12 e23
      by_cases hys : G.Adj y s
      · p8 huw.symm hu.symm ep epq h3q.symm e34 hys
      by_cases hyc : G.Adj y c
      · p8 hu.symm ep epq h3q.symm e34 hyc hcs
      by_cases hbw : G.Adj b w
      · p8 hcs.symm hbc.symm hbw h eqz.symm h3q.symm e34
      by_cases hx2w : G.Adj x2 w
      · p8 hcs.symm hbc.symm h2b.symm hx2w huw.symm hu.symm hu'
      · p8 hcs.symm hbc.symm h2b.symm e23 h3q eqz h.symm

/-- **Distance-4 case, `x2 ~ q`.** A vertex `s` far from `x2` gives an induced `P8`. -/
theorem x2q_false (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    (hrad : ∀ t, ∃ s, 4 ≤ G.dist t s) {v : α} (hecc : ∀ t, G.dist v t ≤ 4) (I : Finset α)
    (hI4 : 4 ≤ I.card) (hIv : ∀ x ∈ I, G.Adj v x) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {x1 x2 x3 y z p q r : α}
    (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v y = 4)
    (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 y)
    (hz : 4 ≤ G.dist x1 z) (dp : G.dist v p = 1) (dq : G.dist v q = 2) (dr : G.dist v r = 3)
    (dz : G.dist v z = 4) (ep : G.Adj v p) (epq : G.Adj p q) (eqr : G.Adj q r) (erz : G.Adj r z)
    (h2q : G.Adj x2 q) : False := by
  classical
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  obtain ⟨hp1, n1q, n1r, n1z, n2r, n2z, n3z, n2p⟩ :=
    far4_facts hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
  have n1p : ¬ G.Adj x1 p := fun h => c4 hC4 h epq h2q.symm e12.symm nev nev
  have x20 : G.dist x2 x2 ≤ 0 := by simp
  have x21 : G.dist x2 x1 ≤ 1 := dle hG e12.symm x20
  have x23 : G.dist x2 x3 ≤ 1 := dle hG e23 x20
  have x2q : G.dist x2 q ≤ 1 := dle hG h2q x20
  have x2r : G.dist x2 r ≤ 2 := dle hG eqr x2q
  have x2p : G.dist x2 p ≤ 2 := dle hG epq.symm x2q
  obtain ⟨s, x2s⟩ := hrad x2
  have dsv : 2 ≤ G.dist v s := by
    have := hG.dist_triangle (u := x2) (v := v) (w := s)
    have := dle hG e01.symm x21; omega
  have n2s : ¬ G.Adj x2 s := nf hG x20 x2s (by omega)
  have n3s : ¬ G.Adj x3 s := nf hG x23 x2s (by omega)
  have nqs : ¬ G.Adj q s := nf hG x2q x2s (by omega)
  have nrs : ¬ G.Adj r s := nf hG x2r x2s (by omega)
  have nuqF : ∀ u, G.Adj v u → u ≠ p → ¬ G.Adj u q := fun u hu hup => nF3 hC4 hu ep epq nev hup
  have nu2F : ∀ u, G.Adj v u → u ≠ x1 → ¬ G.Adj u x2 := fun u hu hu1 => nF3 hC4 hu e01 e12 nev hu1
  have hs := hecc s
  rcases (show G.dist v s = 2 ∨ G.dist v s = 3 ∨ G.dist v s = 4 by omega) with ds | ds | ds
  · obtain ⟨a, eva, has, da⟩ := geo2 hG ds
    have x2a : 3 ≤ G.dist x2 a := lb hG has x2s
    have ha1 : a ≠ x1 := ne_d (G := G) (c := x2) (by omega)
    have hap : a ≠ p := ne_d (G := G) (c := x2) (by omega)
    have na1 : ¬ G.Adj x1 a := nf hG x21 x2a (by omega)
    have na2 := nu2F a eva ha1
    have naq := nuqF a eva hap
    have ns1 : ¬ G.Adj x1 s := nF3 hC4 e01 eva has nev (Ne.symm ha1)
    p8 has.symm eva.symm e01 e12 h2q eqr erz
  · obtain ⟨a, b, eva, hab, hbs, da, db⟩ := geo3 hG ds
    have x2b : 3 ≤ G.dist x2 b := lb hG hbs x2s
    have x2a : 2 ≤ G.dist x2 a := lb hG hab x2b
    have ha1 : a ≠ x1 := ne_d (G := G) (c := x2) (by omega)
    have hbq : b ≠ q := ne_d (G := G) (c := x2) (by omega)
    have n2b : ¬ G.Adj x2 b := nf hG x20 x2b (by omega)
    have n3b : ¬ G.Adj x3 b := nf hG x23 x2b (by omega)
    have nqb : ¬ G.Adj q b := nf hG x2q x2b (by omega)
    have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
    have na2 := nu2F a eva ha1
    by_cases hrb : G.Adj r b
    · have hap : a ≠ p := fun h => c4 hC4 hrb.symm eqr.symm epq.symm (h ▸ hab) hbq nev
      obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hup, nup⟩, ⟨hua, nua⟩⟩ := good3 hC4 e01 ep eva I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u hu hu1
      have nuq := nuqF u hu hup
      have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
      p8 hu.symm e01 e12 h2q eqr hrb hbs
    by_cases hap : a = p
    · have hpb : G.Adj p b := hap ▸ hab
      have n1b' : ¬ G.Adj x1 b := nF3 hC4 e01 ep hpb nev hp1
      by_cases hys : G.Adj y s
      · obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hup, nup⟩, -⟩ := good3 hC4 e01 ep ep I hI4 hIv hind
        have hu := hIv u huI
        have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
        have nux2 := nu2F u hu hu1
        have nub : ¬ G.Adj u b := nF3 hC4 hu ep hpb nev hup
        p8 hu.symm e01 e12 e23 e34 hys hbs.symm
      · p8 hbs.symm hpb.symm ep.symm e01 e12 e23 e34
    have naq := nuqF a eva hap
    by_cases ha1' : G.Adj a x1
    · by_cases hzs : G.Adj z s
      · obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hup, nup⟩, -⟩ := good3 hC4 e01 ep ep I hI4 hIv hind
        have hu := hIv u huI
        have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
        have nux2 := nu2F u hu hu1
        have nuq := nuqF u hu hup
        p8 hu.symm e01 e12 h2q eqr erz hzs
      · p8 hbs.symm hab.symm ha1' e12 h2q eqr erz
    · p8 hbs.symm hab.symm eva.symm e01 e12 h2q eqr
  · obtain ⟨a, b, c, eva, hab, hbc, hcs, da, db, dc⟩ := geo4 hG ds
    have x2c : 3 ≤ G.dist x2 c := lb hG hcs x2s
    have x2b : 2 ≤ G.dist x2 b := lb hG hbc x2c
    have hb2 : b ≠ x2 := ne_d (G := G) (c := x2) (by rw [SimpleGraph.dist_self]; omega)
    have n2c : ¬ G.Adj x2 c := nf hG x20 x2c (by omega)
    have n3c : ¬ G.Adj x3 c := nf hG x23 x2c (by omega)
    have nqc : ¬ G.Adj q c := nf hG x2q x2c (by omega)
    have n2b : ¬ G.Adj x2 b := nf hG x20 x2b (by omega)
    by_cases hqb : G.Adj q b
    · have ha1 : a ≠ x1 := fun h => c4 hC4 (h ▸ hab) hqb.symm h2q.symm e12.symm nev hb2
      obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hup, nup⟩, ⟨hua, nua⟩⟩ := good3 hC4 e01 ep eva I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u hu hu1
      have nuq := nuqF u hu hup
      have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
      have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
      p8 hu.symm e01 e12 h2q hqb hbc hcs
    by_cases hrc : G.Adj r c
    · obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hup, nup⟩, -⟩ := good3 hC4 e01 ep ep I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u hu hu1
      have nuq := nuqF u hu hup
      p8 hu.symm e01 e12 h2q eqr hrc hcs
    by_cases hb3 : G.Adj b x3
    · have ha1 : a ≠ x1 := fun h => c4 hC4 (h ▸ hab) hb3 e23.symm e12.symm nev hb2
      obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hua, nua⟩, -⟩ := good3 hC4 e01 eva eva I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u hu hu1
      have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
      have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
      p8 hcs.symm hbc.symm hb3 e23.symm e12.symm e01.symm hu
    by_cases hbr : G.Adj b r
    · have ha1 : a ≠ x1 := fun h => by
        rw [h] at hab; have := dle hG erz (dle hG hbr (dle hG hab (by simp : G.dist x1 x1 ≤ 0)))
        omega
      have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
      p8 hcs.symm hbc.symm hbr eqr.symm h2q.symm e12.symm e01.symm
    by_cases ha1 : a = x1
    · have hx1b : G.Adj x1 b := ha1 ▸ hab
      have npb : ¬ G.Adj p b := nF3 hC4 ep e01 hx1b nev (Ne.symm hp1)
      p8 hcs.symm hbc.symm hx1b.symm e01.symm ep epq eqr
    have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
    have na2 := nu2F a eva ha1
    by_cases ha1' : G.Adj a x1
    · have hap : a ≠ p := fun h => n1p (h ▸ ha1'.symm)
      have naq := nuqF a eva hap
      p8 hcs.symm hbc.symm hab.symm ha1' e12 h2q eqr
    · p8 hcs.symm hbc.symm hab.symm eva.symm e01 e12 e23

/-- **Distance-4 case, `x3 ~ r`** (and `x2 ≁ q`): a vertex `s` far from `x2` gives an induced
`P8`, or reduces to `x2q_false` along the shortest path `v x1 b c s`. -/
theorem x3r_false (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    (hrad : ∀ t, ∃ s, 4 ≤ G.dist t s) {v : α} (hecc : ∀ t, G.dist v t ≤ 4) (I : Finset α)
    (hI4 : 4 ≤ I.card) (hIv : ∀ x ∈ I, G.Adj v x) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    {x1 x2 x3 y z p q r : α}
    (d1 : G.dist v x1 = 1) (d2 : G.dist v x2 = 2) (d3 : G.dist v x3 = 3) (d4 : G.dist v y = 4)
    (e01 : G.Adj v x1) (e12 : G.Adj x1 x2) (e23 : G.Adj x2 x3) (e34 : G.Adj x3 y)
    (hz : 4 ≤ G.dist x1 z) (dp : G.dist v p = 1) (dq : G.dist v q = 2) (dr : G.dist v r = 3)
    (dz : G.dist v z = 4) (ep : G.Adj v p) (epq : G.Adj p q) (eqr : G.Adj q r) (erz : G.Adj r z)
    (h3r : G.Adj x3 r) : False := by
  classical
  have d0 : G.dist v v = 0 := SimpleGraph.dist_self
  obtain ⟨hp1, n1q, n1r, n1z, n2r, n2z, n3z, n2p⟩ :=
    far4_facts hG hC4 hP d1 d2 d3 d4 e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
  have x20 : G.dist x2 x2 ≤ 0 := by simp
  have x21 : G.dist x2 x1 ≤ 1 := dle hG e12.symm x20
  have x23 : G.dist x2 x3 ≤ 1 := dle hG e23 x20
  have x2r : G.dist x2 r ≤ 2 := dle hG h3r x23
  obtain ⟨s, x2s⟩ := hrad x2
  have dsv : 2 ≤ G.dist v s := by
    have := hG.dist_triangle (u := x2) (v := v) (w := s)
    have := dle hG e01.symm x21; omega
  have n2s : ¬ G.Adj x2 s := nf hG x20 x2s (by omega)
  have n3s : ¬ G.Adj x3 s := nf hG x23 x2s (by omega)
  have nrs : ¬ G.Adj r s := nf hG x2r x2s (by omega)
  have nu2F : ∀ u, G.Adj v u → u ≠ x1 → ¬ G.Adj u x2 := fun u hu hu1 => nF3 hC4 hu e01 e12 nev hu1
  have hs := hecc s
  rcases (show G.dist v s = 2 ∨ G.dist v s = 3 ∨ G.dist v s = 4 by omega) with ds | ds | ds
  · obtain ⟨a, eva, has, da⟩ := geo2 hG ds
    have x2a : 3 ≤ G.dist x2 a := lb hG has x2s
    have ha1 : a ≠ x1 := ne_d (G := G) (c := x2) (by omega)
    have na1 : ¬ G.Adj x1 a := nf hG x21 x2a (by omega)
    have na2 := nu2F a eva ha1
    have ns1 : ¬ G.Adj x1 s := nF3 hC4 e01 eva has nev (Ne.symm ha1)
    p8 has.symm eva.symm e01 e12 e23 h3r erz
  · obtain ⟨a, b, eva, hab, hbs, da, db⟩ := geo3 hG ds
    have x2b : 3 ≤ G.dist x2 b := lb hG hbs x2s
    have x2a : 2 ≤ G.dist x2 a := lb hG hab x2b
    have ha1 : a ≠ x1 := ne_d (G := G) (c := x2) (by omega)
    have n2b : ¬ G.Adj x2 b := nf hG x20 x2b (by omega)
    have n3b : ¬ G.Adj x3 b := nf hG x23 x2b (by omega)
    have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
    have na2 := nu2F a eva ha1
    by_cases hrb : G.Adj r b
    · obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hua, nua⟩, -⟩ := good3 hC4 e01 eva eva I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u hu hu1
      have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
      p8 hu.symm e01 e12 e23 h3r hrb hbs
    by_cases ha1' : G.Adj a x1
    · by_cases hzs : G.Adj z s
      · obtain ⟨u, huI, ⟨hu1, nu1⟩, -, -⟩ := good3 hC4 e01 e01 e01 I hI4 hIv hind
        have hu := hIv u huI
        have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
        have nux2 := nu2F u hu hu1
        p8 hu.symm e01 e12 e23 h3r erz hzs
      · p8 hbs.symm hab.symm ha1' e12 e23 h3r erz
    · p8 hbs.symm hab.symm eva.symm e01 e12 e23 h3r
  · obtain ⟨a, b, c, eva, hab, hbc, hcs, da, db, dc⟩ := geo4 hG ds
    have x2c : 3 ≤ G.dist x2 c := lb hG hcs x2s
    have x2b : 2 ≤ G.dist x2 b := lb hG hbc x2c
    have hb2 : b ≠ x2 := ne_d (G := G) (c := x2) (by rw [SimpleGraph.dist_self]; omega)
    have n2c : ¬ G.Adj x2 c := nf hG x20 x2c (by omega)
    have n3c : ¬ G.Adj x3 c := nf hG x23 x2c (by omega)
    have n2b : ¬ G.Adj x2 b := nf hG x20 x2b (by omega)
    obtain ⟨u0, hu0I, ⟨hu01, nu01⟩, ⟨hu0p, nu0p⟩, -⟩ := good3 hC4 e01 ep ep I hI4 hIv hind
    by_cases hrc : G.Adj r c
    · have hu := hIv u0 hu0I
      have du : G.dist v u0 = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u0 hu hu01
      p8 hu.symm e01 e12 e23 h3r hrc hcs
    by_cases hb3 : G.Adj b x3
    · have ha1 : a ≠ x1 := fun h => c4 hC4 (h ▸ hab) hb3 e23.symm e12.symm nev hb2
      obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hua, nua⟩, -⟩ := good3 hC4 e01 eva eva I hI4 hIv hind
      have hu := hIv u huI
      have du : G.dist v u = 1 := dist_eq_one_iff_adj.mpr hu
      have nux2 := nu2F u hu hu1
      have nub : ¬ G.Adj u b := nF3 hC4 hu eva hab nev hua
      have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
      p8 hcs.symm hbc.symm hb3 e23.symm e12.symm e01.symm hu
    by_cases hbr : G.Adj b r
    · have ha1 : a ≠ x1 := fun h => by
        rw [h] at hab; have := dle hG erz (dle hG hbr (dle hG hab (by simp : G.dist x1 x1 ≤ 0)))
        omega
      have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
      p8 hcs.symm hbc.symm hbr h3r.symm e23.symm e12.symm e01.symm
    by_cases ha1 : a = x1
    · have hx1b : G.Adj x1 b := ha1 ▸ hab
      rcases x2q_or_x3r hG hC4 hP d1 db dc ds e01 hx1b hbc hcs hz dp dq dr dz ep epq eqr erz
        (hIv u0 hu0I) hu01 nu01 hu0p nu0p with h | h
      · exact x2q_false hG hC4 hP hrad hecc I hI4 hIv hind d1 db dc ds e01 hx1b hbc hcs hz dp dq dr
          dz ep epq eqr erz h
      · exact hrc h.symm
    have n1b : ¬ G.Adj x1 b := nF3 hC4 e01 eva hab nev (Ne.symm ha1)
    have na2 := nu2F a eva ha1
    by_cases ha1' : G.Adj a x1
    · p8 hcs.symm hbc.symm hab.symm ha1' e12 e23 h3r
    · p8 hcs.symm hbc.symm hab.symm eva.symm e01 e12 e23

/-- **(K4) cannot fail at an eccentricity-4 centre**: in a connected, `C4`-free, `P8`-free graph
where every vertex has eccentricity `≥ 4`, no vertex `v` with `ecc(v) = 4` has four pairwise
non-adjacent, non-clique-like neighbours. -/
theorem false_of_K4_ecc_four (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    (hrad : ∀ t, ∃ s, 4 ≤ G.dist t s) {v : α} (hecc : ∀ t, G.dist v t ≤ 4) (I : Finset α)
    (hI4 : 4 ≤ I.card) (hIv : ∀ x ∈ I, G.Adj v x) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hL : ∀ x ∈ I, ¬ CliqueLike G x) {y : α} (hy : G.dist v y = 4) : False := by
  classical
  obtain ⟨x1, x2, x3, e01, e12, e23, e34, d1, d2, d3⟩ := geo4 hG hy
  obtain ⟨z, hz⟩ := hrad x1
  have dz3 : 3 ≤ G.dist v z := by
    have := hG.dist_triangle (u := x1) (v := v) (w := z)
    have : G.dist x1 v = 1 := by rw [SimpleGraph.dist_comm]; exact d1
    omega
  have := hecc z
  rcases (show G.dist v z = 3 ∨ G.dist v z = 4 by omega) with dz | dz
  · obtain ⟨p, q, ep, epq, eqz, dp, dq⟩ := geo3 hG dz
    exact hex_false hG hC4 hP hrad hecc I hI4 hIv hind hL d1 d2 d3 hy e01 e12 e23 e34 hz dp dq dz
      ep epq eqz
  · obtain ⟨p, q, r, ep, epq, eqr, erz, dp, dq, dr⟩ := geo4 hG dz
    obtain ⟨u, huI, ⟨hu1, nu1⟩, ⟨hup, nup⟩, -⟩ := good3 hC4 e01 ep ep I hI4 hIv hind
    rcases x2q_or_x3r hG hC4 hP d1 d2 d3 hy e01 e12 e23 e34 hz dp dq dr dz ep epq eqr erz
      (hIv u huI) hu1 nu1 hup nup with h | h
    · exact x2q_false hG hC4 hP hrad hecc I hI4 hIv hind d1 d2 d3 hy e01 e12 e23 e34 hz dp dq dr dz
        ep epq eqr erz h
    · exact x3r_false hG hC4 hP hrad hecc I hI4 hIv hind d1 d2 d3 hy e01 e12 e23 e34 hz dp dq dr dz
        ep epq eqr erz h

/-- **(K4) holds** in every connected, `C4`-free, `P8`-free graph in which every vertex has
eccentricity `≥ 4` (with `false_of_K4_ecc_ge_five` for centres of eccentricity `≥ 5`). -/
theorem k4Prop_of_ecc_ge_four (hG : G.Connected) (hC4 : C4free G) (hP : path G < 8)
    (hrad : ∀ t, ∃ s, 4 ≤ G.dist t s) : K4Prop G := by
  intro v I hIv hind hL
  by_contra hI
  have hI4 : 4 ≤ I.card := by omega
  by_cases h5 : ∃ y, 5 ≤ G.dist v y
  · obtain ⟨y, hy⟩ := h5
    exact false_of_K4_ecc_ge_five hG hC4 hP hrad I hI4 hIv hind hL hy
  · push Not at h5
    obtain ⟨y, hy⟩ := hrad v
    have := h5 y
    exact false_of_K4_ecc_four hG hC4 hP hrad (fun t => by have := h5 t; omega) I hI4 hIv hind hL
      (y := y) (by omega)

end OpenMath.K4Centre

namespace OpenMath.K4Centre

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.K4Reduction

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 for radius 4 and `l ≤ 4`** (every minimum degree). If `G` has a `C4` this is
`conjecture133_of_hasC4`; if `path G ≥ 8` then `rad + l ≤ 4 + 4 ≤ path`; otherwise `G` is `C4`-free
and `P8`-free with every eccentricity `≥ 4`, so (K4) holds and `conjecture133_of_K4` applies. -/
theorem conjecture133_of_radius_four_l_le_four [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hr : G.radius.toNat = 4) (hl : l G ≤ 4) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  by_cases hP : path G < 8
  · have hrad : ∀ t, ∃ s, 4 ≤ G.dist t s := fun t => by
      obtain ⟨s, hs⟩ := OpenMath.WOWII133.exists_dist_eq_eccent G h t
      have := ENat.toNat_le_toNat G.radius_le_eccent (OpenMath.WOWII133.eccent_ne_top G h t)
      exact ⟨s, by omega⟩
    exact conjecture133_of_K4 G h (k4Prop_of_ecc_ge_four h hC hP hrad)
  · have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
    have h8 : (8 : ℝ) ≤ path G := by exact_mod_cast not_lt.mp hP
    have hr' : (rad : ℝ) = 4 := by show ((G.radius.toNat : ℕ) : ℝ) = 4; rw [hr]; norm_num
    rw [hc, pow_one, hr']
    linarith

end OpenMath.K4Centre

#print axioms OpenMath.K4Centre.hex_false
#print axioms OpenMath.K4Centre.x2q_false
#print axioms OpenMath.K4Centre.x3r_false
#print axioms OpenMath.K4Centre.false_of_K4_ecc_four
#print axioms OpenMath.K4Centre.k4Prop_of_ecc_ge_four
#print axioms OpenMath.K4Centre.conjecture133_of_radius_four_l_le_four
