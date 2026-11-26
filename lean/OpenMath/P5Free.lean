import FormalConjectures.WrittenOnTheWallII.GraphConjecture133
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.InducedTreeNeighborhood
import OpenMath.Chung
import OpenMath.WOWII133

/-!
# C4-free graphs without an induced P5 have `l(G) ≤ 2`

If `G` is a finite simple graph with no `C4` subgraph (not necessarily induced) and no
induced path on 5 vertices, then `∑_v α(G[N(v)]) ≤ 2 |V|`, i.e. `l(G) ≤ 2`.

Proof (strong induction on a vertex set `S`, everything measured inside `G[S]`):
* if `G[S]` contains an induced `C5`, no other vertex of `S` touches it (a touching vertex
  creates a `C4` or an induced `P5`); each cycle vertex contributes exactly `≤ 2`; remove it.
* otherwise take a longest induced path `p₁ … p_k` (`k ≤ 4`) in `G[S]`. Every neighbour of
  `p₁` other than `p₂` is adjacent to `p₂` (else a longer induced path, a `C4` or an induced
  `C5`), and `p₂, p₁` have at most one common neighbour. Removing `p₁` lowers the sum by
  at most `2`.
-/

namespace OpenMath.P5Free

open SimpleGraph OpenMath.Chung

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj]

/-- Independence number of `N(v) ∩ S`. -/
def A (S : Finset α) (v : α) : ℕ :=
  ((S.filter (G.Adj v)).powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)).sup
    Finset.card

variable {G}

lemma card_le_A {S : Finset α} {v : α} {I : Finset α} (hIS : I ⊆ S)
    (hIv : ∀ x ∈ I, G.Adj v x) (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
    I.card ≤ A G S v := by
  apply Finset.le_sup (f := Finset.card)
  simp only [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨?_, hind⟩
  intro x hx
  exact Finset.mem_filter.mpr ⟨hIS hx, hIv x hx⟩

lemma exists_A (S : Finset α) (v : α) : ∃ I : Finset α, I ⊆ S ∧ (∀ x ∈ I, G.Adj v x) ∧
    (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) ∧ I.card = A G S v := by
  obtain ⟨I, hI, h⟩ := Finset.exists_mem_eq_sup
    ((S.filter (G.Adj v)).powerset.filter (fun I => ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y))
    ⟨∅, by simp⟩ Finset.card
  simp only [Finset.mem_filter, Finset.mem_powerset] at hI
  refine ⟨I, fun x hx => (Finset.mem_filter.mp (hI.1 hx)).1,
    fun x hx => (Finset.mem_filter.mp (hI.1 hx)).2, hI.2, ?_⟩
  unfold A; rw [h]

lemma A_le_card_filter (S : Finset α) (v : α) : A G S v ≤ (S.filter (G.Adj v)).card := by
  apply Finset.sup_le
  intro I hI
  exact Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1)

lemma A_congr {S T : Finset α} {v : α} (h : S.filter (G.Adj v) = T.filter (G.Adj v)) :
    A G S v = A G T v := by
  unfold A; rw [h]

lemma A_erase_le (S : Finset α) (s v : α) : A G S v ≤ A G (S.erase s) v + 1 := by
  obtain ⟨I, hIS, hIv, hind, hc⟩ := exists_A (G := G) S v
  have h1 : (I.erase s).card ≤ A G (S.erase s) v :=
    card_le_A (Finset.erase_subset_erase s hIS) (fun x hx => hIv x (Finset.mem_of_mem_erase hx))
      (fun x hx y hy => hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
  have h2 : I.card - 1 ≤ (I.erase s).card := Finset.pred_card_le_card_erase
  omega

abbrev C4free (G : SimpleGraph α) : Prop :=
  ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
    G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a

/-- Swapping: if `t` is a common neighbour of `s` and `v` adjacent to `s`, deleting `s`
does not lower the independence number of `N(v)`. -/
lemma A_erase_le_swap (hC4 : C4free G) {S : Finset α} {s t v : α} (ht : t ∈ S)
    (hts : t ≠ s) (hsv : G.Adj s v) (htv : G.Adj t v) (hst : G.Adj s t) :
    A G S v ≤ A G (S.erase s) v := by
  obtain ⟨I, hIS, hIv, hind, hc⟩ := exists_A (G := G) S v
  by_cases hsI : s ∈ I
  · have htI : t ∉ I.erase s := fun h => hind s hsI t (Finset.mem_of_mem_erase h) hst
    have hcard : (insert t (I.erase s)).card = I.card := by
      rw [Finset.card_insert_of_notMem htI, Finset.card_erase_of_mem hsI]
      have : 0 < I.card := Finset.card_pos.mpr ⟨s, hsI⟩
      omega
    rw [← hc, ← hcard]
    apply card_le_A
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact Finset.mem_erase.mpr ⟨hts, ht⟩
      · exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hx,
          hIS (Finset.mem_of_mem_erase hx)⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact htv.symm
      · exact hIv x (Finset.mem_of_mem_erase hx)
    · have key : ∀ w ∈ I.erase s, ¬ G.Adj t w := by
        intro w hw htw
        have hws := Finset.ne_of_mem_erase hw
        have hvw := hIv w (Finset.mem_of_mem_erase hw)
        exact hC4 ⟨t, s, v, w, hts, htv.ne, htw.ne, hsv.ne, hws.symm, hvw.ne,
          hst.symm, hsv, hvw, htw.symm⟩
      intro x hx y hy
      rcases Finset.mem_insert.mp hx with hx' | hx' <;>
        rcases Finset.mem_insert.mp hy with hy' | hy'
      · rw [hx', hy']; exact G.irrefl
      · rw [hx']; exact key y hy'
      · rw [hy']; exact fun h => key x hx' h.symm
      · exact hind x (Finset.mem_of_mem_erase hx') y (Finset.mem_of_mem_erase hy')
  · rw [← hc]
    apply card_le_A _ hIv hind
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => hsI (h ▸ hx), hIS hx⟩

/- ### Explicit induced paths -/

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IP.adj_of {l : List α} (h : IP G l) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (hij : i + 1 = j) : G.Adj l[i] l[j] := (h.2 i j hi hj).mpr (Or.inl hij)

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IP.nadj_of {l : List α} (h : IP G l) (i j : ℕ) (hi : i < l.length) (hj : j < l.length)
    (h1 : i + 1 ≠ j) (h2 : j + 1 ≠ i) : ¬ G.Adj l[i] l[j] := fun ha => by
  rcases (h.2 i j hi hj).mp ha with h | h <;> omega

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IP_two {a b : α} (hab : G.Adj a b) : IP G [a, b] := by
  refine ⟨by simp [hab.ne], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp [hab, hab.symm]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IP_three {a b c : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : ¬ G.Adj a c)
    (h3 : a ≠ c) : IP G [a, b, c] := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have hca : ¬ G.Adj c a := fun h => hac h.symm
  refine ⟨by simp [h1, h2, h3], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;> simp [hab, hbc, hac, hca, hab.symm, hbc.symm]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IP_four' {a b c d : α} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d) :
    IP G [a, b, c, d] := by
  have h1 : a ≠ b := hab.ne
  have h2 : b ≠ c := hbc.ne
  have h3 : c ≠ d := hcd.ne
  have h4 : a ≠ c := fun h => had (by rw [h]; exact hcd)
  have h5 : a ≠ d := fun h => hac (by rw [h]; exact hcd.symm)
  have h6 : b ≠ d := fun h => had (by rw [← h]; exact hab)
  have hac' : ¬ G.Adj c a := fun h => hac h.symm
  have had' : ¬ G.Adj d a := fun h => had h.symm
  have hbd' : ¬ G.Adj d b := fun h => hbd h.symm
  refine ⟨by simp [h1, h2, h3, h4, h5, h6], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [hab, hbc, hcd, hac, had, hbd, hab.symm, hbc.symm, hcd.symm, hac', had', hbd']

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IP_five {a b c d e : α} (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (hde : G.Adj d e) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hae : ¬ G.Adj a e)
    (hbd : ¬ G.Adj b d) (hbe : ¬ G.Adj b e) (hce : ¬ G.Adj c e) :
    IP G [a, b, c, d, e] := by
  have n1 : a ≠ b := hab.ne
  have n2 : b ≠ c := hbc.ne
  have n3 : c ≠ d := hcd.ne
  have n4 : d ≠ e := hde.ne
  have n5 : a ≠ c := fun h => had (by rw [h]; exact hcd)
  have n6 : a ≠ d := fun h => hac (by rw [h]; exact hcd.symm)
  have n7 : a ≠ e := fun h => had (by rw [h]; exact hde.symm)
  have n8 : b ≠ d := fun h => had (by rw [← h]; exact hab)
  have n9 : b ≠ e := fun h => hae (by rw [← h]; exact hab)
  have n10 : c ≠ e := fun h => hbe (by rw [← h]; exact hbc)
  have hac' : ¬ G.Adj c a := fun h => hac h.symm
  have had' : ¬ G.Adj d a := fun h => had h.symm
  have hae' : ¬ G.Adj e a := fun h => hae h.symm
  have hbd' : ¬ G.Adj d b := fun h => hbd h.symm
  have hbe' : ¬ G.Adj e b := fun h => hbe h.symm
  have hce' : ¬ G.Adj e c := fun h => hce h.symm
  refine ⟨by simp [n1, n2, n3, n4, n5, n6, n7, n8, n9, n10], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [hab, hbc, hcd, hde, hac, had, hae, hbd, hbe, hce, hab.symm, hbc.symm, hcd.symm,
      hde.symm, hac', had', hae', hbd', hbe', hce']

/- ### Induced five-cycles -/

/-- `c0 c1 c2 c3 c4` is an induced `C5` inside `S`. -/
structure IC5 (G : SimpleGraph α) (S : Finset α) (c0 c1 c2 c3 c4 : α) : Prop where
  m0 : c0 ∈ S
  m1 : c1 ∈ S
  m2 : c2 ∈ S
  m3 : c3 ∈ S
  m4 : c4 ∈ S
  h01 : G.Adj c0 c1
  h12 : G.Adj c1 c2
  h23 : G.Adj c2 c3
  h34 : G.Adj c3 c4
  h40 : G.Adj c4 c0
  n02 : ¬ G.Adj c0 c2
  n03 : ¬ G.Adj c0 c3
  n13 : ¬ G.Adj c1 c3
  n14 : ¬ G.Adj c1 c4
  n24 : ¬ G.Adj c2 c4

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma IC5.rot {S : Finset α} {c0 c1 c2 c3 c4 : α} (h : IC5 G S c0 c1 c2 c3 c4) :
    IC5 G S c1 c2 c3 c4 c0 :=
  ⟨h.m1, h.m2, h.m3, h.m4, h.m0, h.h12, h.h23, h.h34, h.h40, h.h01, h.n13, h.n14,
    h.n24, fun e => h.n02 e.symm, fun e => h.n03 e.symm⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- No vertex outside an induced `C5` is adjacent to `c0`. -/
lemma IC5.not_adj_out (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) {S : Finset α}
    {c0 c1 c2 c3 c4 : α} (h : IC5 G S c0 c1 c2 c3 c4) {v : α} (hv0 : v ≠ c0) (hv1 : v ≠ c1)
    (hv2 : v ≠ c2) (hv3 : v ≠ c3) (hv4 : v ≠ c4) : ¬ G.Adj v c0 := by
  intro hv
  have d01 : c0 ≠ c1 := h.h01.ne
  have d12 : c1 ≠ c2 := h.h12.ne
  have d23 : c2 ≠ c3 := h.h23.ne
  have d34 : c3 ≠ c4 := h.h34.ne
  have d40 : c4 ≠ c0 := h.h40.ne
  have d02 : c0 ≠ c2 := fun e => h.n03 (by rw [e]; exact h.h23)
  have d03 : c0 ≠ c3 := fun e => h.n02 (by rw [e]; exact h.h23.symm)
  have d13 : c1 ≠ c3 := fun e => h.n03 (by rw [← e]; exact h.h01)
  have d14 : c1 ≠ c4 := fun e => h.n24 (by rw [← e]; exact h.h12.symm)
  have d24 : c2 ≠ c4 := fun e => h.n14 (by rw [← e]; exact h.h12)
  have nv2 : ¬ G.Adj v c2 := fun e =>
    hC4 ⟨v, c0, c1, c2, hv0, hv1, hv2, d01, d02, d12, hv, h.h01, h.h12, e.symm⟩
  have nv3 : ¬ G.Adj v c3 := fun e =>
    hC4 ⟨v, c0, c4, c3, hv0, hv4, hv3, d40.symm, d03, d34.symm, hv, h.h40.symm, h.h34.symm,
      e.symm⟩
  by_cases hv1' : G.Adj v c1
  · have nv4 : ¬ G.Adj v c4 := fun e =>
      hC4 ⟨v, c1, c0, c4, hv1, hv0, hv4, d01.symm, d14, d40.symm, hv1', h.h01.symm,
        h.h40.symm, e.symm⟩
    have := hP5 _ (IP_five hv1' h.h12 h.h23 h.h34 nv2 nv3 nv4 h.n13 h.n14 h.n24)
    simp at this
  by_cases hv4' : G.Adj v c4
  · have := hP5 _ (IP_five hv4' h.h34.symm h.h23.symm h.h12.symm nv3 nv2 hv1'
      (fun e => h.n24 e.symm) (fun e => h.n14 e.symm) (fun e => h.n13 e.symm))
    simp at this
  have := hP5 _ (IP_five hv h.h01 h.h12 h.h23 hv1' nv2 nv3 h.n02 h.n03 h.n13)
  simp at this

omit [Fintype α] [DecidableRel G.Adj] in
lemma IC5.nbr (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) {S : Finset α}
    {c0 c1 c2 c3 c4 : α} (h : IC5 G S c0 c1 c2 c3 c4) {w : α} (hw : G.Adj c0 w) :
    w = c1 ∨ w = c4 := by
  by_contra hcon
  push Not at hcon
  have hw0 : w ≠ c0 := hw.ne.symm
  have hw2 : w ≠ c2 := fun e => h.n02 (e ▸ hw)
  have hw3 : w ≠ c3 := fun e => h.n03 (e ▸ hw)
  exact h.not_adj_out hC4 hP5 hw0 hcon.1 hw2 hw3 hcon.2 hw.symm

lemma IC5.A_le_two (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) {S : Finset α}
    {c0 c1 c2 c3 c4 : α} (h : IC5 G S c0 c1 c2 c3 c4) : A G S c0 ≤ 2 := by
  refine (A_le_card_filter S c0).trans ?_
  have hsub : S.filter (G.Adj c0) ⊆ {c1, c4} := by
    intro w hw
    rcases h.nbr hC4 hP5 (Finset.mem_filter.mp hw).2 with e | e <;> simp [e]
  exact (Finset.card_le_card hsub).trans Finset.card_le_two

/- ### A good vertex when there is no induced `C5` -/

omit [Fintype α] [DecidableRel G.Adj] in
lemma exists_good (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) (S : Finset α)
    (hne : S.Nonempty) (hno5 : ¬ ∃ c0 c1 c2 c3 c4, IC5 G S c0 c1 c2 c3 c4) :
    ∃ s ∈ S, (∀ x ∈ S, ¬ G.Adj x s) ∨
      ∃ p ∈ S, G.Adj p s ∧ ∀ x ∈ S, G.Adj x s → x = p ∨ G.Adj x p := by
  classical
  let P : ℕ → Prop := fun k => ∃ L : List α, IP G L ∧ (∀ x ∈ L, x ∈ S) ∧ L.length = k
  obtain ⟨v, hv⟩ := hne
  have hP1 : P 1 := ⟨[v], IP.singleton v, by simp [hv], rfl⟩
  have hm1 : 1 ≤ Nat.findGreatest P 4 := Nat.le_findGreatest (by norm_num) hP1
  have hPm : P (Nat.findGreatest P 4) := Nat.findGreatest_spec (by norm_num) hP1
  have hmax : ∀ k, Nat.findGreatest P 4 < k → k ≤ 4 → ¬ P k :=
    fun k h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hm4 : Nat.findGreatest P 4 ≤ 4 := Nat.findGreatest_le 4
  generalize Nat.findGreatest P 4 = m at hm1 hPm hmax hm4
  obtain ⟨L, hL, hLS, hlen⟩ := hPm
  rcases L with _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨p5, L⟩⟩⟩⟩⟩
  · simp at hlen; omega
  · -- `[p1]`: `p1` is isolated in `S`
    simp at hlen
    refine ⟨p1, hLS p1 (by simp), Or.inl ?_⟩
    intro x hx hadj
    exact hmax 2 (by omega) (by omega) ⟨[x, p1], IP_two hadj, by simp [hx, hLS p1], rfl⟩
  · simp at hlen
    have h12 : G.Adj p1 p2 := IP.adj_of hL 0 1 (by simp) (by simp) rfl
    refine ⟨p1, hLS p1 (by simp), Or.inr ⟨p2, hLS p2 (by simp), h12.symm, ?_⟩⟩
    intro x hx hadj
    by_contra hcon
    push Not at hcon
    exact hmax 3 (by omega) (by omega) ⟨[x, p1, p2], IP_three hadj h12 hcon.2 hcon.1,
      by simp [hx, hLS p1, hLS p2], rfl⟩
  · simp at hlen
    have h12 : G.Adj p1 p2 := IP.adj_of hL 0 1 (by simp) (by simp) rfl
    have h23 : G.Adj p2 p3 := IP.adj_of hL 1 2 (by simp) (by simp) rfl
    have n13 : ¬ G.Adj p1 p3 := IP.nadj_of hL 0 2 (by simp) (by simp) (by omega) (by omega)
    have hnd := hL.1
    simp at hnd
    refine ⟨p1, hLS p1 (by simp), Or.inr ⟨p2, hLS p2 (by simp), h12.symm, ?_⟩⟩
    intro x hx hadj
    by_contra hcon
    push Not at hcon
    by_cases hx3 : G.Adj x p3
    · exact hC4 ⟨x, p1, p2, p3, hadj.ne, hcon.1, hx3.ne, h12.ne, hnd.1.2, h23.ne,
        hadj, h12, h23, hx3.symm⟩
    · exact hmax 4 (by omega) le_rfl ⟨[x, p1, p2, p3], IP_four' hadj h12 h23 hcon.2 hx3 n13,
        by simp [hx, hLS p1, hLS p2, hLS p3], rfl⟩
  · simp at hlen
    have h12 : G.Adj p1 p2 := IP.adj_of hL 0 1 (by simp) (by simp) rfl
    have h23 : G.Adj p2 p3 := IP.adj_of hL 1 2 (by simp) (by simp) rfl
    have h34 : G.Adj p3 p4 := IP.adj_of hL 2 3 (by simp) (by simp) rfl
    have n13 : ¬ G.Adj p1 p3 := IP.nadj_of hL 0 2 (by simp) (by simp) (by omega) (by omega)
    have n14 : ¬ G.Adj p1 p4 := IP.nadj_of hL 0 3 (by simp) (by simp) (by omega) (by omega)
    have n24 : ¬ G.Adj p2 p4 := IP.nadj_of hL 1 3 (by simp) (by simp) (by omega) (by omega)
    have hnd := hL.1
    simp at hnd
    refine ⟨p1, hLS p1 (by simp), Or.inr ⟨p2, hLS p2 (by simp), h12.symm, ?_⟩⟩
    intro x hx hadj
    by_contra hcon
    push Not at hcon
    by_cases hx3 : G.Adj x p3
    · exact hC4 ⟨x, p1, p2, p3, hadj.ne, hcon.1, hx3.ne, h12.ne, hnd.1.2.1, h23.ne,
        hadj, h12, h23, hx3.symm⟩
    by_cases hx4 : G.Adj x p4
    · exact hno5 ⟨x, p1, p2, p3, p4, ⟨hx, hLS p1 (by simp), hLS p2 (by simp),
        hLS p3 (by simp), hLS p4 (by simp), hadj, h12, h23, h34, hx4.symm, hcon.2, hx3,
        n13, n14, n24⟩⟩
    · have := hP5 _ (IP_five hadj h12 h23 h34 hcon.2 hx3 hx4 n13 n14 n24)
      simp at this
  · simp at hlen; omega

/- ### The main counting bound -/

theorem sum_A_le (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) (S : Finset α) :
    ∑ v ∈ S, A G S v ≤ 2 * S.card := by
  induction S using Finset.strongInduction with
  | H S ih =>
  rcases S.eq_empty_or_nonempty with hS | hne
  · simp [hS]
  by_cases h5 : ∃ c0 c1 c2 c3 c4, IC5 G S c0 c1 c2 c3 c4
  · obtain ⟨c0, c1, c2, c3, c4, hc⟩ := h5
    have hc1 := hc.rot
    have hc2 := hc1.rot
    have hc3 := hc2.rot
    have hc4 := hc3.rot
    let C : Finset α := {c0, c1, c2, c3, c4}
    have hCS : C ⊆ S := by
      intro x hx
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [hc.m0, hc.m1, hc.m2, hc.m3, hc.m4]
    have hout : ∀ v, v ∉ C → ∀ c ∈ C, ¬ G.Adj v c := by
      intro v hv c hcC
      simp only [C, Finset.mem_insert, Finset.mem_singleton, not_or] at hv hcC
      obtain ⟨v0, v1, v2, v3, v4⟩ := hv
      rcases hcC with rfl | rfl | rfl | rfl | rfl
      · exact hc.not_adj_out hC4 hP5 v0 v1 v2 v3 v4
      · exact hc1.not_adj_out hC4 hP5 v1 v2 v3 v4 v0
      · exact hc2.not_adj_out hC4 hP5 v2 v3 v4 v0 v1
      · exact hc3.not_adj_out hC4 hP5 v3 v4 v0 v1 v2
      · exact hc4.not_adj_out hC4 hP5 v4 v0 v1 v2 v3
    have hA2 : ∀ c ∈ C, A G S c ≤ 2 := by
      intro c hcC
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hcC
      rcases hcC with rfl | rfl | rfl | rfl | rfl
      · exact hc.A_le_two hC4 hP5
      · exact hc1.A_le_two hC4 hP5
      · exact hc2.A_le_two hC4 hP5
      · exact hc3.A_le_two hC4 hP5
      · exact hc4.A_le_two hC4 hP5
    have hssub : S \ C ⊂ S := Finset.sdiff_ssubset hCS ⟨c0, by simp [C]⟩
    have heq : ∀ v ∈ S \ C, A G S v = A G (S \ C) v := by
      intro v hv
      apply A_congr
      ext w
      simp only [Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨hw, hvw⟩
        exact ⟨⟨hw, fun hwC => hout v (Finset.mem_sdiff.mp hv).2 w hwC hvw⟩, hvw⟩
      · rintro ⟨⟨hw, _⟩, hvw⟩
        exact ⟨hw, hvw⟩
    rw [← Finset.sum_sdiff hCS]
    have h1 : ∑ v ∈ S \ C, A G S v ≤ 2 * (S \ C).card := by
      rw [Finset.sum_congr rfl heq]; exact ih _ hssub
    have h2 : ∑ v ∈ C, A G S v ≤ C.card • 2 := Finset.sum_le_card_nsmul _ _ _ hA2
    have h3 := Finset.card_sdiff_add_card_eq_card hCS
    rw [smul_eq_mul] at h2
    omega
  · obtain ⟨s, hs, hstr⟩ := exists_good hC4 hP5 S hne h5
    have ih' := ih (S.erase s) (Finset.erase_ssubset hs)
    rw [← Finset.add_sum_erase S _ hs]
    have hcard := Finset.card_erase_of_mem hs
    have hSpos : 0 < S.card := Finset.card_pos.mpr ⟨s, hs⟩
    rcases hstr with hiso | ⟨p, hp, hps, hnb⟩
    · have h0 : A G S s = 0 := by
        have h' := A_le_card_filter (G := G) S s
        have hf : S.filter (G.Adj s) = ∅ :=
          Finset.filter_eq_empty_iff.mpr (fun x hx h => hiso x hx h.symm)
        rw [hf] at h'
        simpa using h'
      have heq : ∀ v ∈ S.erase s, A G S v = A G (S.erase s) v := by
        intro v hv
        apply A_congr
        ext w
        simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hw, hvw⟩
          exact ⟨⟨fun e => hiso v (Finset.mem_of_mem_erase hv) (e ▸ hvw), hw⟩, hvw⟩
        · rintro ⟨⟨_, hw⟩, hvw⟩
          exact ⟨hw, hvw⟩
      rw [h0, Finset.sum_congr rfl heq]
      have : (S.erase s).sum (A G (S.erase s)) = ∑ v ∈ S.erase s, A G (S.erase s) v := rfl
      omega
    · have hAs : A G S s ≤ 1 := by
        obtain ⟨I, hIS, hIv, hind, hc⟩ := exists_A (G := G) S s
        rw [← hc, Finset.card_le_one]
        intro a ha b hb
        by_contra hab
        rcases hnb a (hIS ha) (hIv a ha).symm with hap | hap <;>
          rcases hnb b (hIS hb) (hIv b hb).symm with hbp | hbp
        · exact hab (hap.trans hbp.symm)
        · exact hind b hb a ha (hap ▸ hbp)
        · exact hind a ha b hb (hbp ▸ hap)
        · exact hC4 ⟨a, s, b, p, (hIv a ha).ne.symm, hab, hap.ne, (hIv b hb).ne, hps.ne.symm,
            hbp.ne, (hIv a ha).symm, hIv b hb, hbp, hap.symm⟩
      by_cases hd : ∃ t ∈ S, G.Adj t s ∧ t ≠ p
      · obtain ⟨t, ht, hts, htp⟩ := hd
        have htp' : G.Adj t p := (hnb t ht hts).resolve_left htp
        have hle : ∀ v ∈ S.erase s, A G S v ≤ A G (S.erase s) v := by
          intro v hv
          have hvS := Finset.mem_of_mem_erase hv
          by_cases hsv : G.Adj s v
          · rcases hnb v hvS hsv.symm with hvp | hvp
            · rw [hvp] at hsv ⊢
              exact A_erase_le_swap hC4 ht hts.ne hsv htp' hts.symm
            · exact A_erase_le_swap hC4 hp hps.ne hsv hvp.symm hps.symm
          · apply le_of_eq
            apply A_congr
            ext w
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hw, hvw⟩
              exact ⟨⟨fun e => hsv (e ▸ hvw).symm, hw⟩, hvw⟩
            · rintro ⟨⟨_, hw⟩, hvw⟩
              exact ⟨hw, hvw⟩
        have := Finset.sum_le_sum hle
        omega
      · push Not at hd
        have hle : ∀ v ∈ S.erase s,
            A G S v ≤ A G (S.erase s) v + (if v = p then 1 else 0) := by
          intro v hv
          have hvS := Finset.mem_of_mem_erase hv
          by_cases hvp : v = p
          · rw [if_pos hvp]; exact A_erase_le S s v
          · rw [if_neg hvp, add_zero]
            apply le_of_eq
            apply A_congr
            ext w
            simp only [Finset.mem_filter, Finset.mem_erase]
            constructor
            · rintro ⟨hw, hvw⟩
              exact ⟨⟨fun e => hvp (hd v hvS (e ▸ hvw)), hw⟩, hvw⟩
            · rintro ⟨⟨_, hw⟩, hvw⟩
              exact ⟨hw, hvw⟩
        have h1 := Finset.sum_le_sum hle
        rw [Finset.sum_add_distrib] at h1
        have h2 : ∑ v ∈ S.erase s, (if v = p then 1 else 0) ≤ 1 := by
          rw [Finset.sum_ite_eq']
          split_ifs <;> simp
        omega

omit [DecidableRel G.Adj] in
/-- **A `C4`-free graph with no induced `P5` has `∑_v α(N(v)) ≤ 2n`.** -/
theorem sum_indepNeighborsCard_le (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) :
    ∑ v, indepNeighborsCard G v ≤ 2 * Fintype.card α := by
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
    _ ≤ 2 * (Finset.univ : Finset α).card := sum_A_le hC4 hP5 _
    _ = 2 * Fintype.card α := by rw [Finset.card_univ]

omit [DecidableRel G.Adj] in
/-- **`l(G) ≤ 2` for `C4`-free graphs without an induced `P5`.** -/
theorem l_le_two (hC4 : C4free G) (hP5 : ∀ L, IP G L → L.length ≤ 4) : l G ≤ 2 := by
  simp only [l, averageIndepNeighbors, indepNeighbors]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  have h := sum_indepNeighborsCard_le hC4 hP5
  have h' : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤ ((2 * Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

omit [DecidableRel G.Adj] in
/-- Contrapositive: a `C4`-free graph with `l(G) > 2` has an induced path on 5 vertices. -/
theorem five_le_path (hC4 : C4free G) (hl : 2 < l G) : 5 ≤ path G := by
  by_contra h
  push Not at h
  have hP5 : ∀ L, IP G L → L.length ≤ 4 := fun L hL => by
    have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL)
    omega
  have := l_le_two hC4 hP5
  linarith

/- ### Consequences for WOWII 133 -/

omit [DecidableRel G.Adj] in
/-- In a connected `C4`-free graph with `l(G) > 2` and `rad(G) ≠ 3`,
`path(G) ≥ rad(G) + 3`. -/
theorem radius_add_three_le_path [Nontrivial α] (h : G.Connected) (hC4 : C4free G)
    (hl : 2 < l G) (hr : G.radius.toNat ≠ 3) : G.radius.toNat + 3 ≤ path G := by
  have hch := OpenMath.Chung.two_mul_radius_le_path_add_one h
  have h5 := five_le_path hC4 hl
  omega

/-- **WOWII 133 (upstream real-valued form) holds whenever `l(G) ≤ 3` and `rad(G) ≠ 3`.** -/
theorem conjecture133_of_l_le_three [Nontrivial α] (h : G.Connected) (hl : l G ≤ 3)
    (hr : G.radius.toNat ≠ 3) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hl2 : l G ≤ 2
  · exact OpenMath.WOWII133.conjecture133_of_l_le_two G h hl2
  push Not at hl2
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have := radius_add_three_le_path h hC hl2 hr
  have h' : (G.radius.toNat : ℝ) + 3 ≤ path G := by exact_mod_cast this
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

/-- **The floor form `rad(G) + ⌊l(G)⌋^{cC4} ≤ path(G)` holds whenever `l(G) < 4` and
`rad(G) ≠ 3`.** -/
theorem conjecture133_floor_of_l_lt_four [Nontrivial α] (h : G.Connected) (hl : l G < 4)
    (hr : G.radius.toNat ≠ 3) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + (⌊l G⌋ : ℝ) ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hl3 : l G < 3
  · exact OpenMath.WOWII133.conjecture133_floor_of_l_lt_three G h hl3
  push Not at hl3
  by_cases hC : hasC4
  · have hc : cC4 = 0 := if_pos hC
    rw [hc, pow_zero]
    have hpr := OpenMath.WOWII133.radius_toNat_add_one_le_path G h
    have hpr' : (G.radius.toNat : ℝ) + 1 ≤ path G := by exact_mod_cast hpr
    have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
    linarith
  have hc : cC4 = 1 := if_neg hC
  rw [hc, pow_one]
  have := radius_add_three_le_path h hC (by linarith) hr
  have h' : (G.radius.toNat : ℝ) + 3 ≤ path G := by exact_mod_cast this
  have hfl : ⌊l G⌋ ≤ 3 := by
    have := Int.floor_lt.mpr (show l G < ((4 : ℤ) : ℝ) by exact_mod_cast hl); omega
  have hfl' : (⌊l G⌋ : ℝ) ≤ 3 := by exact_mod_cast hfl
  have : (rad : ℝ) = (G.radius.toNat : ℝ) := rfl
  linarith

end OpenMath.P5Free

#print axioms OpenMath.P5Free.l_le_two
#print axioms OpenMath.P5Free.conjecture133_of_l_le_three
#print axioms OpenMath.P5Free.conjecture133_floor_of_l_lt_four
