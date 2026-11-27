import OpenMath.P6FreeCore

/-!
# Radius 3: an induced P6 or l(G) ≤ 2

Main result: a connected `C4`-free graph with `rad(G) ≥ 3` and `l(G) > 2` has an induced path
on 6 vertices. Proof: otherwise Chung's induced `P5` plus Step A (`stepA_core`, a generated
case analysis) gives an induced `C6`; every outside vertex attaches to an antipodal pair, and if
there is one, `rad(G) ≤ 2`; so `G = C6` and `l(G) = 2`.
-/

namespace OpenMath.P6Free

open SimpleGraph OpenMath.Chung OpenMath.P5Free

set_option linter.unusedSectionVars false

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

omit [Fintype α] [DecidableEq α] in
lemma IC6.ne {c0 c1 c2 c3 c4 c5 : α} (h : IC6 G c0 c1 c2 c3 c4 c5) :
    c0 ≠ c1 ∧ c0 ≠ c2 ∧ c0 ≠ c3 ∧ c0 ≠ c4 ∧ c0 ≠ c5 ∧ c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧
      c1 ≠ c5 ∧ c2 ≠ c3 ∧ c2 ≠ c4 ∧ c2 ≠ c5 ∧ c3 ≠ c4 ∧ c3 ≠ c5 ∧ c4 ≠ c5 := by
  refine ⟨h.h01.ne, fun e => h.n03 (by rw [e]; exact h.h23),
    fun e => h.n02 (by rw [e]; exact h.h23.symm), fun e => h.n03 (by rw [e]; exact h.h34.symm),
    h.h50.ne.symm, h.h12.ne, fun e => h.n03 (by rw [← e]; exact h.h01),
    fun e => h.n04 (by rw [← e]; exact h.h01), fun e => h.n25 (by rw [← e]; exact h.h12.symm),
    h.h23.ne, fun e => h.n14 (by rw [← e]; exact h.h12),
    fun e => h.n15 (by rw [← e]; exact h.h12), h.h34.ne,
    fun e => h.n25 (by rw [← e]; exact h.h23), h.h45.ne⟩

omit [Fintype α] [DecidableEq α] in
/-- Step B: a vertex outside an induced `C6` adjacent to `c0` is adjacent to `c3` and to no
other cycle vertex. -/
lemma IC6.attach (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5)
    {c0 c1 c2 c3 c4 c5 : α} (h : IC6 G c0 c1 c2 c3 c4 c5) {w : α} (w0 : w ≠ c0) (w1 : w ≠ c1)
    (w2 : w ≠ c2) (w3 : w ≠ c3) (w4 : w ≠ c4) (w5 : w ≠ c5) (hw : G.Adj w c0) :
    G.Adj w c3 ∧ ¬ G.Adj w c1 ∧ ¬ G.Adj w c2 ∧ ¬ G.Adj w c4 ∧ ¬ G.Adj w c5 := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := h.ne
  have nw2 : ¬ G.Adj w c2 := fun e =>
    hC4 ⟨w, c0, c1, c2, w0, w1, w2, d01, d02, d12, hw, h.h01, h.h12, e.symm⟩
  have nw4 : ¬ G.Adj w c4 := fun e =>
    hC4 ⟨w, c0, c5, c4, w0, w5, w4, d05, d04, d45.symm, hw, h.h50.symm, h.h45.symm, e.symm⟩
  have nw1 : ¬ G.Adj w c1 := by
    intro e
    have nw3 : ¬ G.Adj w c3 := fun e' =>
      hC4 ⟨w, c1, c2, c3, w1, w2, w3, d12, d13, d23, e, h.h12, h.h23, e'.symm⟩
    have nw5 : ¬ G.Adj w c5 := fun e' =>
      hC4 ⟨w, c1, c0, c5, w1, w0, w5, d01.symm, d15, d05, e, h.h01.symm, h.h50.symm, e'.symm⟩
    have := hP6 _ (IP_six e h.h12 h.h23 h.h34 h.h45 nw2 nw3 nw4 nw5 h.n13 h.n14 h.n15 h.n24
      h.n25 h.n35)
    simp at this
  have nw5 : ¬ G.Adj w c5 := by
    intro e
    have nw3 : ¬ G.Adj w c3 := fun e' =>
      hC4 ⟨w, c5, c4, c3, w5, w4, w3, d45.symm, d35.symm, d34.symm, e, h.h45.symm, h.h34.symm,
        e'.symm⟩
    have := hP6 _ (IP_six e h.h45.symm h.h34.symm h.h23.symm h.h12.symm nw4 nw3 nw2 nw1
      (fun x => h.n35 x.symm) (fun x => h.n25 x.symm) (fun x => h.n15 x.symm)
      (fun x => h.n24 x.symm) (fun x => h.n14 x.symm) (fun x => h.n13 x.symm))
    simp at this
  refine ⟨?_, nw1, nw2, nw4, nw5⟩
  by_contra nw3
  have := hP6 _ (IP_six hw h.h01 h.h12 h.h23 h.h34 nw1 nw2 nw3 nw4 h.n02 h.n03 h.n04 h.n13
    h.n14 h.n24)
  simp at this

lemma exists_geo3_of_far (hG : G.Connected) {c v : α} (h : 3 ≤ G.dist c v) :
    ∃ A B z : α, G.Adj c A ∧ G.Adj A B ∧ G.Adj B z ∧ G.dist c A = 1 ∧ G.dist c B = 2 ∧
      G.dist c z = 3 := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c v
  have hlen : 3 ≤ p.length := by omega
  have d := fun {j} (hj : j ≤ p.length) =>
    OpenMath.Chung.dist_start_getVert_of_shortest hG p hp hj
  have a01 := p.adj_getVert_succ (i := 0) (by omega)
  have a12 := p.adj_getVert_succ (i := 1) (by omega)
  have a23 := p.adj_getVert_succ (i := 2) (by omega)
  rw [Walk.getVert_zero] at a01
  exact ⟨p.getVert 1, p.getVert 2, p.getVert 3, a01, a12, a23, d (by omega), d (by omega),
    d (by omega)⟩

/-- Step C: if a vertex outside an induced `C6` is adjacent to `c0`, then every vertex is
within distance `2` of `c0`. -/
lemma IC6.dist_le_two (hG : G.Connected) (hC4 : C4free G) (hP6 : ∀ L, IP G L → L.length ≤ 5)
    {c0 c1 c2 c3 c4 c5 : α} (h : IC6 G c0 c1 c2 c3 c4 c5) {w : α} (w0 : w ≠ c0) (w1 : w ≠ c1)
    (w2 : w ≠ c2) (w3 : w ≠ c3) (w4 : w ≠ c4) (w5 : w ≠ c5) (hw : G.Adj w c0) :
    ∀ v, G.dist c0 v ≤ 2 := by
  obtain ⟨d01, d02, d03, d04, d05, d12, d13, d14, d15, d23, d24, d25, d34, d35, d45⟩ := h.ne
  obtain ⟨hw3, nw1, nw2, nw4, nw5⟩ := h.attach hC4 hP6 w0 w1 w2 w3 w4 w5 hw
  have h1 := h.rot
  have h2 := h1.rot
  have h3 := h2.rot
  have h4 := h3.rot
  have h5 := h4.rot
  intro v
  by_contra hv
  push Not at hv
  obtain ⟨g1, g2, y, a01, a12, a23, e1, e2, e3⟩ := exists_geo3_of_far hG (c := c0) (v := v)
    (by omega)
  -- distances from `c0`
  have D0 : G.dist c0 c0 = 0 := dist_self_eq c0
  have D1 : G.dist c0 c1 = 1 := dist_eq_one_iff_adj.mpr h.h01
  have D5 : G.dist c0 c5 = 1 := dist_eq_one_iff_adj.mpr h.h50.symm
  have Dw : G.dist c0 w = 1 := dist_eq_one_iff_adj.mpr hw.symm
  have D2 : G.dist c0 c2 = 2 := dist_two hG d02 h.n02 h.h01 h.h12
  have D4 : G.dist c0 c4 = 2 := dist_two hG d04 h.n04 h.h50.symm h.h45.symm
  have D3 : G.dist c0 c3 = 2 := dist_two hG d03 h.n03 hw.symm hw3
  -- `y` is far from the cycle
  have yc0 : ¬ G.Adj y c0 := fun e => nadj_of_dist hG D0 e3 (by norm_num) e.symm
  have yc1 : ¬ G.Adj y c1 := fun e => nadj_of_dist hG D1 e3 (by norm_num) e.symm
  have yc5 : ¬ G.Adj y c5 := fun e => nadj_of_dist hG D5 e3 (by norm_num) e.symm
  have yw : ¬ G.Adj y w := fun e => nadj_of_dist hG Dw e3 (by norm_num) e.symm
  have y0 : y ≠ c0 := ne_of_dist e3 D0 (by norm_num)
  have y1 : y ≠ c1 := ne_of_dist e3 D1 (by norm_num)
  have y2 : y ≠ c2 := ne_of_dist e3 D2 (by norm_num)
  have y3 : y ≠ c3 := ne_of_dist e3 D3 (by norm_num)
  have y4 : y ≠ c4 := ne_of_dist e3 D4 (by norm_num)
  have y5 : y ≠ c5 := ne_of_dist e3 D5 (by norm_num)
  have yc2 : ¬ G.Adj y c2 := fun e =>
    yc5 (h2.attach hC4 hP6 y2 y3 y4 y5 y0 y1 e).1
  have yc3 : ¬ G.Adj y c3 := fun e =>
    yc0 (h3.attach hC4 hP6 y3 y4 y5 y0 y1 y2 e).1
  have yc4 : ¬ G.Adj y c4 := fun e =>
    yc1 (h4.attach hC4 hP6 y4 y5 y0 y1 y2 y3 e).1
  -- `g2`
  have g2c0 : ¬ G.Adj g2 c0 := fun e => nadj_of_dist hG D0 e2 (by norm_num) e.symm
  have g2_0 : g2 ≠ c0 := fun e => yc0 (e ▸ a23.symm)
  have g2_1 : g2 ≠ c1 := fun e => yc1 (e ▸ a23.symm)
  have g2_2 : g2 ≠ c2 := fun e => yc2 (e ▸ a23.symm)
  have g2_3 : g2 ≠ c3 := fun e => yc3 (e ▸ a23.symm)
  have g2_4 : g2 ≠ c4 := fun e => yc4 (e ▸ a23.symm)
  have g2_5 : g2 ≠ c5 := fun e => yc5 (e ▸ a23.symm)
  have key1 : ¬ G.Adj g2 c1 := by
    intro e
    obtain ⟨a4, n2, n3, n5, n0⟩ := h1.attach hC4 hP6 g2_1 g2_2 g2_3 g2_4 g2_5 g2_0 e
    have nww : ¬ G.Adj g2 w := fun e' =>
      hC4 ⟨g2, c1, c0, w, g2_1, g2_0, (ne_of_dist e2 Dw (by norm_num)), d01.symm, w1.symm,
        w0.symm, e, h.h01.symm, hw.symm, e'.symm⟩
    have := hP6 _ (IP_six a23.symm a4 h.h45 h.h50 hw.symm yc4 yc5 yc0 yw n5 n0 nww
      (fun x => h.n04 x.symm) (fun x => nw4 x.symm) (fun x => nw5 x.symm))
    simp at this
  have key5 : ¬ G.Adj g2 c5 := by
    intro e
    obtain ⟨a2, n0, n1, n3, n4⟩ := h5.attach hC4 hP6 g2_5 g2_0 g2_1 g2_2 g2_3 g2_4 e
    have nww : ¬ G.Adj g2 w := fun e' =>
      hC4 ⟨g2, c5, c0, w, g2_5, g2_0, (ne_of_dist e2 Dw (by norm_num)), d05.symm, w5.symm,
        w0.symm, e, h.h50, hw.symm, e'.symm⟩
    have := hP6 _ (IP_six a23.symm a2 h.h12.symm h.h01.symm hw.symm yc2 yc1 yc0 yw n1 n0 nww
      (fun x => h.n02 x.symm) (fun x => nw2 x.symm) (fun x => nw1 x.symm))
    simp at this
  have g2c2 : ¬ G.Adj g2 c2 := fun e =>
    key5 (h2.attach hC4 hP6 g2_2 g2_3 g2_4 g2_5 g2_0 g2_1 e).1
  have g2c4 : ¬ G.Adj g2 c4 := fun e =>
    key1 (h4.attach hC4 hP6 g2_4 g2_5 g2_0 g2_1 g2_2 g2_3 e).1
  have g2c3 : ¬ G.Adj g2 c3 := fun e =>
    g2c0 (h3.attach hC4 hP6 g2_3 g2_4 g2_5 g2_0 g2_1 g2_2 e).1
  -- `g1`
  have g1_0 : g1 ≠ c0 := a01.ne.symm
  have g1_1 : g1 ≠ c1 := fun e => key1 (by rw [← e]; exact a12.symm)
  have g1_5 : g1 ≠ c5 := fun e => key5 (by rw [← e]; exact a12.symm)
  have g1_2 : g1 ≠ c2 := ne_of_dist e1 D2 (by norm_num)
  have g1_3 : g1 ≠ c3 := ne_of_dist e1 D3 (by norm_num)
  have g1_4 : g1 ≠ c4 := ne_of_dist e1 D4 (by norm_num)
  obtain ⟨_, m1, m2, _, _⟩ := h.attach hC4 hP6 g1_0 g1_1 g1_2 g1_3 g1_4 g1_5 a01.symm
  have := hP6 _ (IP_six a23.symm a12.symm a01.symm h.h01 h.h12
    (fun x => nadj_of_dist hG e1 e3 (by norm_num) x.symm) yc0 yc1 yc2 g2c0 key1 g2c2 m1 m2 h.n02)
  simp at this

lemma IC6.degree_le_two [DecidableRel G.Adj] {c0 c1 c2 c3 c4 c5 : α}
    (h : IC6 G c0 c1 c2 c3 c4 c5)
    (hall : ∀ v, v = c0 ∨ v = c1 ∨ v = c2 ∨ v = c3 ∨ v = c4 ∨ v = c5) : G.degree c0 ≤ 2 := by
  have hsub : G.neighborFinset c0 ⊆ {c1, c5} := by
    intro u hu
    rw [mem_neighborFinset] at hu
    rcases hall u with e | e | e | e | e | e <;> rw [e] at hu ⊢
    · exact absurd hu (G.irrefl)
    · simp
    · exact absurd hu h.n02
    · exact absurd hu h.n03
    · exact absurd hu h.n04
    · simp
  rw [← card_neighborFinset_eq_degree]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

lemma radius_le_two_of (hG : G.Connected) {c : α} (h : ∀ v, G.dist c v ≤ 2) :
    G.radius.toNat ≤ 2 := by
  have he : G.eccent c ≤ 2 := by
    rw [eccent_le_iff]
    intro v
    rw [← (hG.preconnected c v).coe_dist_eq_edist]
    exact_mod_cast h v
  have hr : G.radius ≤ 2 := radius_le_eccent.trans he
  have := ENat.toNat_le_toNat hr (by simp)
  simpa using this

/-- **Radius 3**: a connected `C4`-free graph with `rad(G) ≥ 3` and `l(G) > 2` has an induced
path on 6 vertices. -/
theorem six_le_path (hG : G.Connected) (hC4 : C4free G) (hr : 3 ≤ G.radius.toNat)
    (hl : 2 < l G) : 6 ≤ path G := by
  classical
  by_contra hp
  push Not at hp
  have hP6 : ∀ L, IP G L → L.length ≤ 5 := fun L hL => by
    have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL)
    omega
  have geo := exists_geo3 hG hr
  obtain ⟨L, hL, hlen⟩ := OpenMath.Chung.chung_aux _ G rfl hG
  have h5 : 5 ≤ L.length := by omega
  have q : ∀ i j (hi : i < L.length) (hj : j < L.length), i ≠ j → L[i] ≠ L[j] :=
    fun i j hi hj hij e => hij ((hL.1.getElem_inj_iff).mp e)
  obtain ⟨c0, c1, c2, c3, c4, c5, hc⟩ := stepA_core hG hC4 hP6 geo L[0] L[1] L[2] L[3] L[4]
    (IP.adj_of hL 0 1 (by omega) (by omega) rfl) (IP.adj_of hL 1 2 (by omega) (by omega) rfl)
    (IP.adj_of hL 2 3 (by omega) (by omega) rfl) (IP.adj_of hL 3 4 (by omega) (by omega) rfl)
    (IP.nadj_of hL 0 2 (by omega) (by omega) (by omega) (by omega))
    (IP.nadj_of hL 0 3 (by omega) (by omega) (by omega) (by omega))
    (IP.nadj_of hL 0 4 (by omega) (by omega) (by omega) (by omega))
    (IP.nadj_of hL 1 3 (by omega) (by omega) (by omega) (by omega))
    (IP.nadj_of hL 1 4 (by omega) (by omega) (by omega) (by omega))
    (IP.nadj_of hL 2 4 (by omega) (by omega) (by omega) (by omega))
    (q 0 2 _ _ (by omega)) (q 0 3 _ _ (by omega)) (q 0 4 _ _ (by omega))
    (q 1 3 _ _ (by omega)) (q 1 4 _ _ (by omega)) (q 2 4 _ _ (by omega))
  have h1 := hc.rot
  have h2 := h1.rot
  have h3 := h2.rot
  have h4 := h3.rot
  have h5' := h4.rot
  by_cases hall : ∀ v, v = c0 ∨ v = c1 ∨ v = c2 ∨ v = c3 ∨ v = c4 ∨ v = c5
  · -- `G = C6`: every degree is at most 2, so `l(G) ≤ 2`
    have hdeg : ∀ v, G.degree v ≤ 2 := by
      intro v
      have r1 : ∀ x, x = c1 ∨ x = c2 ∨ x = c3 ∨ x = c4 ∨ x = c5 ∨ x = c0 := by
        intro x; rcases hall x with e | e | e | e | e | e <;> simp [e]
      have r2 : ∀ x, x = c2 ∨ x = c3 ∨ x = c4 ∨ x = c5 ∨ x = c0 ∨ x = c1 := by
        intro x; rcases hall x with e | e | e | e | e | e <;> simp [e]
      have r3 : ∀ x, x = c3 ∨ x = c4 ∨ x = c5 ∨ x = c0 ∨ x = c1 ∨ x = c2 := by
        intro x; rcases hall x with e | e | e | e | e | e <;> simp [e]
      have r4 : ∀ x, x = c4 ∨ x = c5 ∨ x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3 := by
        intro x; rcases hall x with e | e | e | e | e | e <;> simp [e]
      have r5 : ∀ x, x = c5 ∨ x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3 ∨ x = c4 := by
        intro x; rcases hall x with e | e | e | e | e | e <;> simp [e]
      rcases hall v with e | e | e | e | e | e <;> rw [e]
      · exact hc.degree_le_two hall
      · exact h1.degree_le_two r1
      · exact h2.degree_le_two r2
      · exact h3.degree_le_two r3
      · exact h4.degree_le_two r4
      · exact h5'.degree_le_two r5
    have hl2 : l G ≤ 2 := by
      simp only [l, averageIndepNeighbors, indepNeighbors]
      have : Nonempty α := ⟨c0⟩
      have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
      rw [div_le_iff₀ hn]
      have hs : ∑ v, indepNeighborsCard G v ≤ ∑ _v : α, 2 :=
        Finset.sum_le_sum fun v _ => (indepNeighborsCard_le_degree G v).trans (hdeg v)
      have hs' : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤ ((∑ _v : α, 2 : ℕ) : ℝ) := by
        exact_mod_cast hs
      push_cast at hs'
      simp at hs'
      linarith
    linarith
  · -- an outside vertex adjacent to the cycle forces `rad(G) ≤ 2`
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    let S : Set α := {x | x = c0 ∨ x = c1 ∨ x = c2 ∨ x = c3 ∨ x = c4 ∨ x = c5}
    obtain ⟨p, _⟩ := (hG.preconnected c0 v).exists_isPath
    obtain ⟨d, _, hd1, hd2⟩ := p.exists_boundary_dart S (by simp [S]) (by simp [S]; tauto)
    have hadj := d.adj
    simp only [S, Set.mem_ofPred_eq, not_or] at hd1 hd2
    obtain ⟨w0, w1, w2, w3, w4, w5⟩ := hd2
    have key : ∃ c, ∀ u, G.dist c u ≤ 2 := by
      rcases hd1 with e | e | e | e | e | e <;> rw [e] at hadj
      · exact ⟨c0, hc.dist_le_two hG hC4 hP6 w0 w1 w2 w3 w4 w5 hadj.symm⟩
      · exact ⟨c1, h1.dist_le_two hG hC4 hP6 w1 w2 w3 w4 w5 w0 hadj.symm⟩
      · exact ⟨c2, h2.dist_le_two hG hC4 hP6 w2 w3 w4 w5 w0 w1 hadj.symm⟩
      · exact ⟨c3, h3.dist_le_two hG hC4 hP6 w3 w4 w5 w0 w1 w2 hadj.symm⟩
      · exact ⟨c4, h4.dist_le_two hG hC4 hP6 w4 w5 w0 w1 w2 w3 hadj.symm⟩
      · exact ⟨c5, h5'.dist_le_two hG hC4 hP6 w5 w0 w1 w2 w3 w4 hadj.symm⟩
    obtain ⟨c, hcd⟩ := key
    have := radius_le_two_of hG hcd
    omega

end OpenMath.P6Free

#print axioms OpenMath.P6Free.six_le_path
