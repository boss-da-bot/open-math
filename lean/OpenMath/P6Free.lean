import OpenMath.P5Free

/-!
# C4-free graphs without an induced P6 and radius at least 3

Helper lemmas for the radius-3 case of WOWII 133: induced six-cycles, how outside vertices
attach to them, and distance bookkeeping.
-/

namespace OpenMath.P6Free

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} {G : SimpleGraph α}

/-- `c0 … c5` is an induced six-cycle. -/
structure IC6 (G : SimpleGraph α) (c0 c1 c2 c3 c4 c5 : α) : Prop where
  h01 : G.Adj c0 c1
  h12 : G.Adj c1 c2
  h23 : G.Adj c2 c3
  h34 : G.Adj c3 c4
  h45 : G.Adj c4 c5
  h50 : G.Adj c5 c0
  n02 : ¬ G.Adj c0 c2
  n03 : ¬ G.Adj c0 c3
  n04 : ¬ G.Adj c0 c4
  n13 : ¬ G.Adj c1 c3
  n14 : ¬ G.Adj c1 c4
  n15 : ¬ G.Adj c1 c5
  n24 : ¬ G.Adj c2 c4
  n25 : ¬ G.Adj c2 c5
  n35 : ¬ G.Adj c3 c5

lemma IC6.rot {c0 c1 c2 c3 c4 c5 : α} (h : IC6 G c0 c1 c2 c3 c4 c5) :
    IC6 G c1 c2 c3 c4 c5 c0 :=
  ⟨h.h12, h.h23, h.h34, h.h45, h.h50, h.h01, h.n13, h.n14, h.n15, h.n24, h.n25,
    fun e => h.n02 e.symm, h.n35, fun e => h.n03 e.symm, fun e => h.n04 e.symm⟩

lemma IP_six {a b c d e f : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hef : G.Adj e f)
    (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hae : ¬ G.Adj a e) (haf : ¬ G.Adj a f)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hbf : ¬ G.Adj b f)
    (hce : ¬ G.Adj c e) (hcf : ¬ G.Adj c f) (hdf : ¬ G.Adj d f) :
    IP G [a, b, c, d, e, f] := by
  have n1 : a ≠ b := hab.ne
  have n2 : b ≠ c := hbc.ne
  have n3 : c ≠ d := hcd.ne
  have n4 : d ≠ e := hde.ne
  have n5 : e ≠ f := hef.ne
  have n6 : a ≠ c := fun h => had (by rw [h]; exact hcd)
  have n7 : a ≠ d := fun h => hac (by rw [h]; exact hcd.symm)
  have n8 : a ≠ e := fun h => had (by rw [h]; exact hde.symm)
  have n9 : a ≠ f := fun h => hae (by rw [h]; exact hef.symm)
  have n10 : b ≠ d := fun h => hbe (by rw [h]; exact hde)
  have n11 : b ≠ e := fun h => hbd (by rw [h]; exact hde.symm)
  have n12 : b ≠ f := fun h => hbe (by rw [h]; exact hef.symm)
  have n13 : c ≠ e := fun h => hcf (by rw [h]; exact hef)
  have n14 : c ≠ f := fun h => hce (by rw [h]; exact hef.symm)
  have n15 : d ≠ f := fun h => hcf (by rw [← h]; exact hcd)
  have hac' : ¬ G.Adj c a := fun h => hac h.symm
  have had' : ¬ G.Adj d a := fun h => had h.symm
  have hae' : ¬ G.Adj e a := fun h => hae h.symm
  have haf' : ¬ G.Adj f a := fun h => haf h.symm
  have hbd' : ¬ G.Adj d b := fun h => hbd h.symm
  have hbe' : ¬ G.Adj e b := fun h => hbe h.symm
  have hbf' : ¬ G.Adj f b := fun h => hbf h.symm
  have hce' : ¬ G.Adj e c := fun h => hce h.symm
  have hcf' : ¬ G.Adj f c := fun h => hcf h.symm
  have hdf' : ¬ G.Adj f d := fun h => hdf h.symm
  refine ⟨by simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, n12, n13, n14, n15], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [hab, hbc, hcd, hde, hef, hab.symm, hbc.symm, hcd.symm, hde.symm, hef.symm,
      hac, had, hae, haf, hbd, hbe, hbf, hce, hcf, hdf,
      hac', had', hae', haf', hbd', hbe', hbf', hce', hcf', hdf']

/-! ### Distance bookkeeping -/

variable [Fintype α] [DecidableEq α]

lemma dist_self_eq (c : α) : G.dist c c = 0 := SimpleGraph.dist_self

lemma nadj_of_dist (hG : G.Connected) {c u v : α} {a b : ℕ} (hu : G.dist c u = a)
    (hv : G.dist c v = b) (h : a + 2 ≤ b ∨ b + 2 ≤ a) : ¬ G.Adj u v := by
  intro huv
  have t1 : G.dist c v ≤ G.dist c u + G.dist u v := hG.dist_triangle
  have t2 : G.dist c u ≤ G.dist c v + G.dist v u := hG.dist_triangle
  have e1 : G.dist u v = 1 := dist_eq_one_iff_adj.mpr huv
  have e2 : G.dist v u = 1 := dist_eq_one_iff_adj.mpr huv.symm
  omega

omit [Fintype α] [DecidableEq α] in
lemma ne_of_dist {c u v : α} {a b : ℕ} (hu : G.dist c u = a) (hv : G.dist c v = b)
    (h : a ≠ b) : u ≠ v := by
  rintro rfl; exact h (hu.symm.trans hv)

lemma dist_two (hG : G.Connected) {u v w : α} (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (h1 : G.Adj u w) (h2 : G.Adj w v) : G.dist u v = 2 := by
  have hle : G.dist u v ≤ 2 := by
    have := (h1.toWalk.append h2.toWalk).length
    exact (dist_le (h1.toWalk.append h2.toWalk)).trans (by simp)
  have h0 : G.dist u v ≠ 0 := fun h0 => hne ((hG.preconnected u v).dist_eq_zero_iff.mp h0)
  have h1' : G.dist u v ≠ 1 := fun h => hn (dist_eq_one_iff_adj.mp h)
  omega

lemma exists_geo3 (hG : G.Connected) (hr : 3 ≤ G.radius.toNat) (c : α) :
    ∃ A B z : α, G.Adj c A ∧ G.Adj A B ∧ G.Adj B z ∧ G.dist c A = 1 ∧ G.dist c B = 2 ∧
      G.dist c z = 3 := by
  obtain ⟨w, hw⟩ := OpenMath.Chung.exists_dist_eq_eccent hG c
  have h1 := OpenMath.Chung.radius_toNat_le_eccent_toNat hG c
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist c w
  have hlen : 3 ≤ p.length := by omega
  have d := fun {j} (hj : j ≤ p.length) => OpenMath.Chung.dist_start_getVert_of_shortest hG p hp hj
  have a01 := p.adj_getVert_succ (i := 0) (by omega)
  have a12 := p.adj_getVert_succ (i := 1) (by omega)
  have a23 := p.adj_getVert_succ (i := 2) (by omega)
  rw [Walk.getVert_zero] at a01
  refine ⟨p.getVert 1, p.getVert 2, p.getVert 3, a01, a12, a23, d (by omega), d (by omega),
    d (by omega)⟩

end OpenMath.P6Free
