import OpenMath.K4Ecc5

/-!
# Greedy induced paths in `C4`-free graphs

* `succ_le_path_of_minDegree`: a `C4`-free graph with minimum degree `d ≥ 3` has an induced path on
  `d + 1` vertices. Greedy: extend an induced path `p_1 ... p_m` at its end `e`. A neighbour of `e`
  is blocked if it is `p_{m-1}`, or a common neighbour of `e` and some `p_j`. Two vertices have at most
  one common neighbour (no `C4`), `p_{m-2}` and `e` already have `p_{m-1}`, so at most `m - 1`
  neighbours are blocked and `deg e ≥ m` lets the path grow.
* `conjecture133_of_radius_add_l_le_minDegree_add_one`: WOWII 133 (real form) holds for every connected
  graph with `rad + l ≤ δ + 1` and `δ ≥ 3`.
-/

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

set_option linter.unusedSectionVars false

omit [Fintype α] in
lemma IP.cons' {w e : α} {rest : List α} (h : IP G (e :: rest)) (hwe : G.Adj w e)
    (hn : ∀ x ∈ rest, ¬ G.Adj w x) (hw : w ∉ rest) : IP G (w :: e :: rest) := by
  have H := IP.append (l₁ := [w]) (l₂ := e :: rest) (IP.singleton w) h ?_ ?_
  · simpa using H
  · intro i j hi hj
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    cases j with
    | zero => simpa using hwe.ne
    | succ j =>
      simp only [List.getElem_singleton, List.getElem_cons_succ]
      intro h'
      exact hw (by rw [h']; exact List.getElem_mem _)
  · intro i j hi hj
    simp only [List.length_singleton] at hi
    obtain rfl : i = 0 := by omega
    cases j with
    | zero => simpa using hwe
    | succ j =>
      simp only [List.getElem_singleton, List.getElem_cons_succ]
      constructor
      · intro h'; exact absurd h' (hn _ (List.getElem_mem _))
      · rintro ⟨-, h'⟩; omega

omit [Fintype α] [DecidableEq α] in
lemma IP.head_nadj {e p : α} {l : List α} (h : IP G (e :: p :: l)) : ∀ y ∈ l, ¬ G.Adj e y := by
  intro y hy hadj
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
  have H := (h.2 0 (k + 2) (by simp) (by simp; omega)).mp hadj
  omega

omit [Fintype α] [DecidableEq α] in
lemma IP.adj01 {e p : α} {l : List α} (h : IP G (e :: p :: l)) : G.Adj e p := by
  exact (h.2 0 1 (by simp) (by simp)).mpr (Or.inl rfl)

lemma common_card_le_one [DecidableRel G.Adj] (hC4 : C4free G) {a b : α} (hab : a ≠ b) :
    (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun x hx y hy => ?_
  simp only [Finset.mem_inter, mem_neighborFinset] at hx hy
  by_contra hxy
  exact c4 hC4 hx.1 hx.2.symm hy.2 hy.1.symm hab hxy

/-- One greedy step: an induced path `e p q ...` on `m` vertices with `deg e ≥ m` extends at `e`. -/
lemma extend [DecidableRel G.Adj] (hC4 : C4free G) {e p q : α} {rest : List α}
    (h : IP G (e :: p :: q :: rest)) (hdeg : rest.length + 3 ≤ G.degree e) :
    ∃ w, IP G (w :: e :: p :: q :: rest) := by
  have hep : G.Adj e p := IP.adj01 h
  have hpq : G.Adj p q := (IP.adj01 (G := G) (by
    have := h.reverse
    exact ⟨(List.nodup_cons.mp h.1).2, fun i j hi hj => by
      have := h.2 (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega)
      simpa using this⟩))
  have hnd := h.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hep', heq', her⟩, ⟨hpq', hpr⟩, hqr, -⟩ := hnd
  have neq : ¬ G.Adj e q := IP.head_nadj h q (by simp)
  have ner : ∀ y ∈ rest, ¬ G.Adj e y := fun y hy => IP.head_nadj h y (by simp [hy])
  set A := G.neighborFinset e ∩ G.neighborFinset p
  set Bu := rest.toFinset.biUnion (fun y => G.neighborFinset e ∩ G.neighborFinset y)
  have hA : A.card ≤ 1 := common_card_le_one hC4 hep'
  have hBu : Bu.card ≤ rest.length := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ y ∈ rest.toFinset, (G.neighborFinset e ∩ G.neighborFinset y).card
        ≤ ∑ y ∈ rest.toFinset, 1 := Finset.sum_le_sum fun y hy =>
          common_card_le_one hC4 (fun h' => her (h' ▸ List.mem_toFinset.mp hy))
      _ = rest.toFinset.card := by simp
      _ ≤ rest.length := List.toFinset_card_le rest
  have hB : (insert p (A ∪ Bu)).card ≤ rest.length + 2 := by
    have := Finset.card_insert_le p (A ∪ Bu)
    have := Finset.card_union_le A Bu
    omega
  have hN : (G.neighborFinset e).card = G.degree e := card_neighborFinset_eq_degree G e
  obtain ⟨w, hwN, hwB⟩ : ∃ w ∈ G.neighborFinset e, w ∉ insert p (A ∪ Bu) := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun x hx => hc x hx)
    omega
  rw [mem_neighborFinset] at hwN
  simp only [Finset.mem_insert, Finset.mem_union, not_or, A, Bu, Finset.mem_inter,
    mem_neighborFinset, Finset.mem_biUnion, List.mem_toFinset, not_exists, not_and] at hwB
  obtain ⟨hwp, hwA, hwBu⟩ := hwB
  have nwp : ¬ G.Adj w p := fun h' => hwA hwN h'.symm
  have nwq : ¬ G.Adj w q := fun h' => hwp (by
    by_contra hne
    exact c4 hC4 hwN h' hpq.symm hep.symm heq' hne)
  have nwr : ∀ y ∈ rest, ¬ G.Adj w y := fun y hy h' => hwBu y hy hwN h'.symm
  refine ⟨w, IP.cons' h hwN.symm ?_ ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact nwp
    · exact nwq
    · exact nwr x hx
  · simp only [List.mem_cons, not_or]
    refine ⟨hwp, fun h' => neq (h' ▸ hwN), fun h' => ner w h' hwN⟩

/-- **A `C4`-free graph with minimum degree `d ≥ 3` has an induced path on `d + 1` vertices.** -/
theorem succ_le_path_of_minDegree [DecidableRel G.Adj] [Nonempty α] (hC4 : C4free G) {d : ℕ}
    (hd3 : 3 ≤ d) (hd : ∀ v, d ≤ G.degree v) : d + 1 ≤ path G := by
  -- base: an induced path on three vertices
  have base : ∃ e p q : α, ∃ rest : List α, IP G (e :: p :: q :: rest) ∧ rest.length + 3 = 3 := by
    let v : α := Classical.arbitrary α
    obtain ⟨a, ha⟩ : ∃ a, a ∈ G.neighborFinset v := Finset.card_pos.mp (by
      rw [card_neighborFinset_eq_degree]; have := hd v; omega)
    rw [mem_neighborFinset] at ha
    obtain ⟨b, hb, hbv, nbv⟩ : ∃ b, G.Adj a b ∧ b ≠ v ∧ ¬ G.Adj b v := by
      have hc := common_card_le_one hC4 (G := G) ha.ne.symm
      have h1 : ((G.neighborFinset a).erase v).card ≥ 2 := by
        rw [Finset.card_erase_of_mem (by simpa using ha.symm), card_neighborFinset_eq_degree]
        have := hd a; omega
      by_contra hcon
      push Not at hcon
      have hsub : (G.neighborFinset a).erase v ⊆ G.neighborFinset a ∩ G.neighborFinset v := by
        intro x hx
        simp only [Finset.mem_erase, mem_neighborFinset] at hx
        simp only [Finset.mem_inter, mem_neighborFinset]
        exact ⟨hx.2, (hcon x hx.2 hx.1).symm⟩
      have := Finset.card_le_card hsub
      omega
    have h2 : IP G [a, v] := IP.cons' (IP.singleton v) ha.symm (by simp) (by simp)
    have h3 : IP G [b, a, v] := IP.cons' h2 hb.symm (by simpa using nbv) (by simpa using hbv)
    exact ⟨b, a, v, [], h3, rfl⟩
  have step : ∀ m, 3 ≤ m → m ≤ d + 1 →
      ∃ e p q : α, ∃ rest : List α, IP G (e :: p :: q :: rest) ∧ rest.length + 3 = m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact base
    | succ m hm ih =>
      intro hmd
      obtain ⟨e, p, q, rest, hIP, hlen⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := extend hC4 hIP (by have := hd e; omega)
      exact ⟨w, e, p, q :: rest, hw, by simp; omega⟩
  obtain ⟨e, p, q, rest, hIP, hlen⟩ := step (d + 1) (by omega) le_rfl
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP hIP)
  simp at this
  omega

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 (real form) when `rad + l ≤ δ + 1`** (and `δ ≥ 3`): the greedy induced path has
`δ + 1` vertices. Together with Chung (`path ≥ 2 rad - 1`) the conjecture holds whenever
`l ≤ max (rad - 1) (δ + 1 - rad)`. -/
theorem conjecture133_of_radius_add_l_le_minDegree_add_one [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : 3 ≤ G.minDegree)
    (hl : (G.radius.toNat : ℝ) + l G ≤ G.minDegree + 1) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := succ_le_path_of_minDegree (G := G) hC hδ (fun v => G.minDegree_le_degree v)
  have hp' : ((G.minDegree : ℕ) : ℝ) + 1 ≤ path G := by exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- Greedy step where only the path vertices in `N` can block a neighbour of the end `e`. -/
lemma extend_near [DecidableRel G.Adj] (hC4 : C4free G) {e p q : α} {rest : List α}
    (h : IP G (e :: p :: q :: rest)) (N : Finset α)
    (hfar : ∀ z ∈ rest, z ∉ N → ∀ w, G.Adj e w → ¬ G.Adj w z)
    (hdeg : N.card + 3 ≤ G.degree e) :
    ∃ w, G.Adj e w ∧ IP G (w :: e :: p :: q :: rest) := by
  have hep : G.Adj e p := IP.adj01 h
  have hpq : G.Adj p q := (IP.adj01 (G := G) (by
    exact ⟨(List.nodup_cons.mp h.1).2, fun i j hi hj => by
      have := h.2 (i + 1) (j + 1) (by simp at hi ⊢; omega) (by simp at hj ⊢; omega)
      simpa using this⟩))
  have hnd := h.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hep', heq', her⟩, ⟨hpq', hpr⟩, hqr, -⟩ := hnd
  have neq : ¬ G.Adj e q := IP.head_nadj h q (by simp)
  have ner : ∀ y ∈ rest, ¬ G.Adj e y := fun y hy => IP.head_nadj h y (by simp [hy])
  set A := G.neighborFinset e ∩ G.neighborFinset p
  set Bu := (N.filter (· ≠ e)).biUnion (fun y => G.neighborFinset e ∩ G.neighborFinset y)
  have hA : A.card ≤ 1 := common_card_le_one hC4 hep'
  have hBu : Bu.card ≤ N.card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ y ∈ N.filter (· ≠ e), (G.neighborFinset e ∩ G.neighborFinset y).card
        ≤ ∑ y ∈ N.filter (· ≠ e), 1 := Finset.sum_le_sum fun y hy =>
          common_card_le_one hC4 (fun h' => (Finset.mem_filter.mp hy).2 h'.symm)
      _ = (N.filter (· ≠ e)).card := by simp
      _ ≤ N.card := Finset.card_filter_le _ _
  have hB : (insert p (A ∪ Bu)).card ≤ N.card + 2 := by
    have := Finset.card_insert_le p (A ∪ Bu)
    have := Finset.card_union_le A Bu
    omega
  have hN : (G.neighborFinset e).card = G.degree e := card_neighborFinset_eq_degree G e
  obtain ⟨w, hwN, hwB⟩ : ∃ w ∈ G.neighborFinset e, w ∉ insert p (A ∪ Bu) := by
    by_contra hc
    push Not at hc
    have := Finset.card_le_card (fun x hx => hc x hx)
    omega
  rw [mem_neighborFinset] at hwN
  simp only [Finset.mem_insert, Finset.mem_union, not_or, A, Bu, Finset.mem_inter,
    mem_neighborFinset, Finset.mem_biUnion, Finset.mem_filter, not_exists, not_and] at hwB
  obtain ⟨hwp, hwA, hwBu⟩ := hwB
  have nwp : ¬ G.Adj w p := fun h' => hwA hwN h'.symm
  have nwq : ¬ G.Adj w q := fun h' => hwp (by
    by_contra hne
    exact c4 hC4 hwN h' hpq.symm hep.symm heq' hne)
  have nwr : ∀ y ∈ rest, ¬ G.Adj w y := by
    intro y hy h'
    by_cases hyN : y ∈ N
    · exact hwBu y ⟨hyN, fun h'' => her (h'' ▸ hy)⟩ hwN h'.symm
    · exact hfar y hy hyN w hwN h'
  refine ⟨w, hwN, IP.cons' h hwN.symm ?_ ?_⟩
  · intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact nwp
    · exact nwq
    · exact nwr x hx
  · simp only [List.mem_cons, not_or]
    refine ⟨hwp, fun h' => neq (h' ▸ hwN), fun h' => ner w h' hwN⟩

/-- One step of the greedy extension of a geodesic from `y`, after `a` extension steps. Invariant:
the end is within distance `a` of `y`, and the vertex at position `t` is at distance `≥ t - a`
from `y`. So only the positions `3 .. 2a+2` can block, and degree `≥ 2a + 3` lets the path grow. -/
lemma geo_step [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {y e p q : α}
    {rest : List α} {a : ℕ} (h : IP G (e :: p :: q :: rest)) (hy : G.dist y e ≤ a)
    (hinv : ∀ t (ht : t < (e :: p :: q :: rest).length),
      t ≤ a + G.dist y (e :: p :: q :: rest)[t])
    (hdeg : 2 * a + 3 ≤ G.degree e) :
    ∃ w, G.Adj e w ∧ IP G (w :: e :: p :: q :: rest) := by
  refine extend_near hC4 h ((rest.take (2 * a)).toFinset) ?_ ?_
  · intro z hz hzN w hew hwz
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hz
    have hs2 : 2 * a ≤ s := by
      by_contra hlt
      apply hzN
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨s, by simp; omega, by simp⟩
    have hI := hinv (s + 3) (by simp; omega)
    simp only [List.getElem_cons_succ] at hI
    have h1 : G.dist e rest[s] ≤ 2 := by
      have := hG.dist_triangle (u := e) (v := w) (w := rest[s])
      rw [dist_eq_one_iff_adj.mpr hew, dist_eq_one_iff_adj.mpr hwz] at this
      exact this
    have h2 := hG.dist_triangle (u := y) (v := e) (w := rest[s])
    omega
  · have h1 := List.toFinset_card_le (rest.take (2 * a))
    have h2 := List.length_take_le (2 * a) rest
    omega

/-- Extending a geodesic `y = P_0, ..., P_D = x` (`D ≥ 2`) greedily at `y` for `a` steps,
as long as `2a + 1 ≤ d` (the minimum degree). -/
lemma geo_greedy [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) {y x : α} (P : G.Walk y x) (hP : P.length = G.dist y x)
    (hD : 2 ≤ P.length) : ∀ a, (a = 0 ∨ 2 * a + 1 ≤ d) →
      ∃ L : List α, IP G L ∧ L.length = P.length + 1 + a ∧
        (∀ h0 : 0 < L.length, G.dist y L[0] ≤ a) ∧
        ∀ t (ht : t < L.length), t ≤ a + G.dist y L[t] := by
  intro a
  induction a with
  | zero =>
    intro _
    refine ⟨P.support, IP_support_of_shortest hG P hP, by simp [Walk.length_support], ?_, ?_⟩
    · intro h0
      rw [Walk.support_getElem_eq_getVert, Walk.getVert_zero, SimpleGraph.dist_self]
    · intro t ht
      rw [Walk.length_support] at ht
      rw [Walk.support_getElem_eq_getVert, dist_start_getVert_of_shortest hG P hP (by omega)]
      omega
  | succ a ih =>
    intro ha
    have ha' : 2 * a + 3 ≤ d := by omega
    obtain ⟨L, hIP, hlen, h0, hinv⟩ := ih (Or.inr (by omega))
    rcases L with _ | ⟨e, _ | ⟨p, _ | ⟨q, rest⟩⟩⟩
    · simp at hlen; omega
    · simp at hlen; omega
    · simp at hlen; omega
    · have hy : G.dist y e ≤ a := h0 (by simp)
      obtain ⟨w, hew, hw⟩ := geo_step hG hC4 hIP hy hinv (by have := hd e; omega)
      refine ⟨w :: e :: p :: q :: rest, hw, by simp at hlen ⊢; omega, ?_, ?_⟩
      · intro _
        have := hG.dist_triangle (u := y) (v := e) (w := w)
        rw [dist_eq_one_iff_adj.mpr hew] at this
        simp only [List.getElem_cons_zero]
        omega
      · intro t ht
        cases t with
        | zero => omega
        | succ t =>
          have := hinv t (by simp at ht ⊢; omega)
          simp only [List.getElem_cons_succ] at this ⊢
          omega

/-- **Geodesic plus greedy.** In a connected `C4`-free graph with minimum degree `≥ d`, two vertices
at distance `D ≥ 2` give an induced path on `D + 1 + a` vertices whenever `2a + 1 ≤ d`,
i.e. `path ≥ D + ⌈d/2⌉`. -/
theorem dist_add_le_path [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) {y x : α} (hD : 2 ≤ G.dist y x) {a : ℕ} (ha : 2 * a + 1 ≤ d) :
    G.dist y x + 1 + a ≤ path G := by
  obtain ⟨P, hP⟩ := hG.exists_walk_length_eq_dist y x
  obtain ⟨L, hIP, hlen, -, -⟩ := geo_greedy hG hC4 hd P hP (by omega) a (Or.inr ha)
  have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hIP)
  omega

/-- `path ≥ rad + ⌈δ/2⌉` for connected `C4`-free graphs with `rad ≥ 2`. -/
theorem radius_add_le_path [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) (hr : 2 ≤ G.radius.toNat) {a : ℕ} (ha : 2 * a + 1 ≤ d) :
    G.radius.toNat + 1 + a ≤ path G := by
  have : Nonempty α := hG.nonempty
  let v : α := Classical.arbitrary α
  obtain ⟨y, hy⟩ := exists_dist_eq_eccent hG v
  have hre := radius_toNat_le_eccent_toNat hG v
  have := dist_add_le_path hG hC4 hd (y := v) (x := y) (by omega) ha
  omega

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 (real form) when `rad ≥ 2` and `l ≤ ⌈δ/2⌉`** (`⌈δ/2⌉ = (δ - 1)/2 + 1` for `δ ≥ 1`). -/
theorem conjecture133_of_l_le_half_minDegree [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : 1 ≤ G.minDegree) (hr : 2 ≤ G.radius.toNat)
    (hl : l G ≤ (((G.minDegree - 1) / 2 + 1 : ℕ) : ℝ)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := radius_add_le_path (G := G) h hC (fun v => G.minDegree_le_degree v) hr
    (a := (G.minDegree - 1) / 2) (by omega)
  have hp' : ((rad + 1 + (G.minDegree - 1) / 2 : ℕ) : ℝ) ≤ path G := by exact_mod_cast hp
  rw [hc, pow_one]
  push_cast at hp' hl ⊢
  linarith

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

omit [Fintype α] [DecidableEq α] in
lemma exists_cons3 (L : List α) (h : 3 ≤ L.length) : ∃ e p q rest, L = e :: p :: q :: rest := by
  rcases L with _ | ⟨e, _ | ⟨p, _ | ⟨q, rest⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨e, p, q, rest, rfl⟩

/-- Greedy step where the distance invariant holds only on the first `K` positions; the last
`len - K` positions may block freely. -/
lemma geo_step2 [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {y e p q : α}
    {rest : List α} {b K : ℕ} (hK : 3 ≤ K) (h : IP G (e :: p :: q :: rest)) (hy : G.dist y e ≤ b)
    (hinv : ∀ t (ht : t < (e :: p :: q :: rest).length), t < K →
      t ≤ b + G.dist y (e :: p :: q :: rest)[t])
    (hdeg : 2 * b + (rest.length + 3 - K) + 3 ≤ G.degree e) :
    ∃ w, G.Adj e w ∧ IP G (w :: e :: p :: q :: rest) := by
  refine extend_near hC4 h ((rest.take (2 * b)).toFinset ∪ (rest.drop (K - 3)).toFinset) ?_ ?_
  · intro z hz hzN w hew hwz
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hz
    have hs2 : 2 * b ≤ s := by
      by_contra hlt
      apply hzN
      refine Finset.mem_union_left _ ?_
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨s, by simp; omega, by simp⟩
    have hsK : s + 3 < K := by
      by_contra hge
      apply hzN
      refine Finset.mem_union_right _ ?_
      rw [List.mem_toFinset, List.mem_iff_getElem]
      exact ⟨s - (K - 3), by simp; omega, by simp; congr 1; omega⟩
    have hI := hinv (s + 3) (by simp; omega) hsK
    simp only [List.getElem_cons_succ] at hI
    have h1 : G.dist e rest[s] ≤ 2 := by
      have := hG.dist_triangle (u := e) (v := w) (w := rest[s])
      rw [dist_eq_one_iff_adj.mpr hew, dist_eq_one_iff_adj.mpr hwz] at this
      exact this
    have h2 := hG.dist_triangle (u := y) (v := e) (w := rest[s])
    omega
  · have h1 := Finset.card_union_le (rest.take (2 * b)).toFinset (rest.drop (K - 3)).toFinset
    have h2 := List.toFinset_card_le (rest.take (2 * b))
    have h3 := List.length_take_le (2 * b) rest
    have h4 := List.toFinset_card_le (rest.drop (K - 3))
    have h5 : (rest.drop (K - 3)).length = rest.length - (K - 3) := List.length_drop
    omega

/-- Phase 2: greedy extension at the head `y` of a list whose first `K₀` positions satisfy
`dist y L[t] ≥ t` and whose remaining `a` positions are arbitrary. -/
lemma geo_greedy2 [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) (y : α) {K₀ a : ℕ} (hK : 3 ≤ K₀) (L₀ : List α) (hIP : IP G L₀)
    (hlen : L₀.length = K₀ + a) (h0 : ∀ h0 : 0 < L₀.length, G.dist y L₀[0] = 0)
    (hinv : ∀ t (ht : t < L₀.length), t < K₀ → t ≤ G.dist y L₀[t]) :
    ∀ b, (b = 0 ∨ 2 * b + 1 + a ≤ d) →
      ∃ L : List α, IP G L ∧ L.length = K₀ + a + b ∧
        (∀ h0 : 0 < L.length, G.dist y L[0] ≤ b) ∧
        ∀ t (ht : t < L.length), t < K₀ + b → t ≤ b + G.dist y L[t] := by
  intro b
  induction b with
  | zero =>
    intro _
    refine ⟨L₀, hIP, by omega, fun h => by rw [h0 h], fun t ht htK => ?_⟩
    have := hinv t ht (by omega)
    omega
  | succ b ih =>
    intro hb
    obtain ⟨L, hL, hlenL, hy0, hinvL⟩ := ih (Or.inr (by omega))
    obtain ⟨e, p, q, rest, rfl⟩ := exists_cons3 L (by omega)
    have hy : G.dist y e ≤ b := hy0 (by simp)
    have hrl : rest.length + 3 = K₀ + a + b := by simpa using hlenL
    obtain ⟨w, hew, hw⟩ := geo_step2 (K := K₀ + b) hG hC4 (by omega) hL hy hinvL
      (by have := hd e; omega)
    refine ⟨w :: e :: p :: q :: rest, hw, by simp; omega, ?_, ?_⟩
    · intro _
      have := hG.dist_triangle (u := y) (v := e) (w := w)
      rw [dist_eq_one_iff_adj.mpr hew] at this
      simp only [List.getElem_cons_zero]
      omega
    · intro t ht htK
      cases t with
      | zero => omega
      | succ t =>
        have := hinvL t (by simp at ht ⊢; omega) (by omega)
        simp only [List.getElem_cons_succ] at this ⊢
        omega

/-- Phase 1: plain greedy extension at the head, keeping the original list as a suffix. -/
lemma greedy_prefix [DecidableRel G.Adj] (hC4 : C4free G) {d : ℕ} (hd : ∀ v, d ≤ G.degree v)
    (S : List α) (hS : IP G S) (h3 : 3 ≤ S.length) :
    ∀ k, S.length + k ≤ d + 1 → ∃ U : List α, U.length = k ∧ IP G (U ++ S) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨[], rfl, by simpa using hS⟩
  | succ k ih =>
    intro hk
    obtain ⟨U, hU, hIP⟩ := ih (by omega)
    obtain ⟨e, p, q, rest, hL⟩ := exists_cons3 (U ++ S) (by simp; omega)
    rw [hL] at hIP
    have hrl : rest.length + 3 = U.length + S.length := by
      have := congrArg List.length hL; simp at this; omega
    obtain ⟨w, hw⟩ := extend hC4 hIP (by have := hd e; omega)
    refine ⟨w :: U, by simp [hU], ?_⟩
    rw [List.cons_append, hL]
    exact hw

/-- **Two-phase greedy.** Connected, `C4`-free, minimum degree `≥ d`, `dist y x = D` with
`2 ≤ D ≤ d`: first grow the geodesic greedily at `x` to `d + 1` vertices, then at `y` for `b`
steps with `2b + 1 ≤ D`. So `path ≥ d + ⌈D/2⌉`. -/
theorem minDegree_add_le_path [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) {y x : α} (hD2 : 2 ≤ G.dist y x) (hDd : G.dist y x ≤ d) {b : ℕ}
    (hb : 2 * b + 1 ≤ G.dist y x) : d + 1 + b ≤ path G := by
  obtain ⟨Q, hQ⟩ := hG.exists_walk_length_eq_dist y x
  have hQS : IP G Q.support := IP_support_of_shortest hG Q hQ
  have hSlen : Q.support.reverse.length = G.dist y x + 1 := by simp [Walk.length_support, hQ]
  obtain ⟨U, hU, hIP⟩ := greedy_prefix hC4 hd Q.support.reverse hQS.reverse (by omega)
    (d - G.dist y x) (by omega)
  have hL0 : (U ++ Q.support.reverse).reverse = Q.support ++ U.reverse := by simp
  have hIP0 : IP G (Q.support ++ U.reverse) := hL0 ▸ hIP.reverse
  have hlen0 : (Q.support ++ U.reverse).length = (G.dist y x + 1) + (d - G.dist y x) := by
    simp [Walk.length_support, hQ, hU]
  have key : ∀ t (ht : t < (Q.support ++ U.reverse).length), t < G.dist y x + 1 →
      (Q.support ++ U.reverse)[t] = Q.getVert t := by
    intro t ht htK
    rw [List.getElem_append_left (by simp [Walk.length_support, hQ]; omega),
      Walk.support_getElem_eq_getVert]
  obtain ⟨L, hL, hlenL, -, -⟩ := geo_greedy2 hG hC4 hd y (K₀ := G.dist y x + 1)
    (a := d - G.dist y x) (by omega) _ hIP0 hlen0
    (fun h0 => by rw [key 0 h0 (by omega), Walk.getVert_zero, SimpleGraph.dist_self])
    (fun t ht htK => by
      rw [key t ht htK, dist_start_getVert_of_shortest hG Q hQ (by omega)])
    b (Or.inr (by omega))
  have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL)
  omega

/-- `path ≥ δ + ⌈rad/2⌉` when `2 ≤ rad ≤ δ` (use a centre and a vertex farthest from it). -/
theorem minDegree_add_half_radius_le_path [DecidableRel G.Adj] (hG : G.Connected)
    (hC4 : C4free G) {d : ℕ} (hd : ∀ v, d ≤ G.degree v) (hr2 : 2 ≤ G.radius.toNat)
    (hrd : G.radius.toNat ≤ d) {b : ℕ} (hb : 2 * b + 1 ≤ G.radius.toNat) : d + 1 + b ≤ path G := by
  have : Nonempty α := hG.nonempty
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  obtain ⟨y, hy⟩ := exists_dist_eq_eccent hG c
  rw [hc] at hy
  exact minDegree_add_le_path hG hC4 hd (y := c) (x := y) (by omega) (by omega) (by omega)

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 (real form) when `2 ≤ rad ≤ δ` and `rad + l ≤ δ + ⌈rad/2⌉`**
(`⌈rad/2⌉ = (rad - 1)/2 + 1`), i.e. `l ≤ δ - ⌊rad/2⌋`. -/
theorem conjecture133_of_l_le_minDegree_sub_half_radius [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hr2 : 2 ≤ G.radius.toNat)
    (hrd : G.radius.toNat ≤ G.minDegree)
    (hl : (G.radius.toNat : ℝ) + l G ≤ ((G.minDegree + 1 + (G.radius.toNat - 1) / 2 : ℕ) : ℝ)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := minDegree_add_half_radius_le_path (G := G) h hC (fun v => G.minDegree_le_degree v)
    hr2 hrd (b := (G.radius.toNat - 1) / 2) (by omega)
  have hp' : ((G.minDegree + 1 + (G.radius.toNat - 1) / 2 : ℕ) : ℝ) ≤ path G := by
    exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.Girth5P8

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

omit [Fintype α] [DecidableEq α] in
lemma IP.tail' {e : α} {l : List α} (h : IP G (e :: l)) : IP G l :=
  ⟨(List.nodup_cons.mp h.1).2, fun i j hi hj => by
    have := h.2 (i + 1) (j + 1) (by simp; omega) (by simp; omega)
    simpa using this⟩

/-- The greedy induced path on `d + 1` vertices, as a list. -/
lemma exists_IP_succ [DecidableRel G.Adj] [Nonempty α] (hC4 : C4free G) {d : ℕ}
    (hd3 : 3 ≤ d) (hd : ∀ v, d ≤ G.degree v) :
    ∃ e p q : α, ∃ rest : List α, IP G (e :: p :: q :: rest) ∧ rest.length + 3 = d + 1 := by
  let v : α := Classical.arbitrary α
  obtain ⟨a, ha⟩ : ∃ a, a ∈ G.neighborFinset v := Finset.card_pos.mp (by
    rw [card_neighborFinset_eq_degree]; have := hd v; omega)
  rw [mem_neighborFinset] at ha
  obtain ⟨b, hb, hbv, nbv⟩ : ∃ b, G.Adj a b ∧ b ≠ v ∧ ¬ G.Adj b v := by
    have hc := common_card_le_one hC4 (G := G) ha.ne.symm
    have h1 : ((G.neighborFinset a).erase v).card ≥ 2 := by
      rw [Finset.card_erase_of_mem (by simpa using ha.symm), card_neighborFinset_eq_degree]
      have := hd a; omega
    by_contra hcon
    push Not at hcon
    have hsub : (G.neighborFinset a).erase v ⊆ G.neighborFinset a ∩ G.neighborFinset v := by
      intro x hx
      simp only [Finset.mem_erase, mem_neighborFinset] at hx
      simp only [Finset.mem_inter, mem_neighborFinset]
      exact ⟨hx.2, (hcon x hx.2 hx.1).symm⟩
    have := Finset.card_le_card hsub
    omega
  have h2 : IP G [a, v] := IP.cons' (IP.singleton v) ha.symm (by simp) (by simp)
  have h3 : IP G [b, a, v] := IP.cons' h2 hb.symm (by simpa using nbv) (by simpa using hbv)
  have step : ∀ m, 3 ≤ m → m ≤ d + 1 →
      ∃ e p q : α, ∃ rest : List α, IP G (e :: p :: q :: rest) ∧ rest.length + 3 = m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => intro _; exact ⟨b, a, v, [], h3, rfl⟩
    | succ m hm ih =>
      intro hmd
      obtain ⟨e, p, q, rest, hIP, hlen⟩ := ih (by omega)
      obtain ⟨w, hw⟩ := extend hC4 hIP (by have := hd e; omega)
      exact ⟨w, e, p, q :: rest, hw, by simp; omega⟩
  exact step (d + 1) (by omega) le_rfl

/-- **End structure of a longest induced path.** If no induced path has more than `m` vertices,
`e p q rest` is induced on `m` vertices and `deg e ≥ m - 1`, then adjacency is a bijection between
`N(e) \ {p}` and `S = {p} ∪ rest`: no `v₀ ∈ S` has its neighbours in `N(e) \ {p}` covered by the
other members of `S`. -/
lemma end_key [DecidableRel G.Adj] (hC4 : C4free G) {m : ℕ}
    (hmax : ∀ L, IP G L → L.length ≤ m) {e p q : α} {rest : List α}
    (h : IP G (e :: p :: q :: rest)) (hlen : rest.length + 3 = m) (hdeg : m ≤ G.degree e + 1)
    {v₀ : α} (hv₀ : v₀ ∈ p :: rest)
    (hsub : ((G.neighborFinset e).erase p ∩ G.neighborFinset v₀) ⊆
      (((p :: rest).toFinset.erase v₀).biUnion
        fun v => (G.neighborFinset e).erase p ∩ G.neighborFinset v)) : False := by
  have hep : G.Adj e p := IP.adj01 h
  have hnd := h.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hep', heq', her⟩, ⟨hpq', hpr⟩, hqr, -⟩ := hnd
  have hpq : G.Adj p q := IP.adj01 (IP.tail' h)
  have neq : ¬ G.Adj e q := IP.head_nadj h q (by simp)
  have ner : ∀ y ∈ rest, ¬ G.Adj e y := fun y hy => IP.head_nadj h y (by simp [hy])
  set N' := (G.neighborFinset e).erase p
  set S := (p :: rest).toFinset
  -- every `u ∈ N'` has a neighbour in `S`
  have block : N' ⊆ S.biUnion fun v => N' ∩ G.neighborFinset v := by
    intro u hu
    have hu' := hu
    simp only [N', Finset.mem_erase, mem_neighborFinset] at hu'
    obtain ⟨hup, heu⟩ := hu'
    by_contra hno
    have nS : ∀ v ∈ p :: rest, ¬ G.Adj u v := by
      intro v hv huv
      apply hno
      simp only [Finset.mem_biUnion, Finset.mem_inter, mem_neighborFinset, S, List.mem_toFinset]
      exact ⟨v, hv, hu, huv.symm⟩
    have nq : ¬ G.Adj u q := fun huq => c4 hC4 heu huq hpq.symm hep.symm heq' hup
    have hIP := IP.cons' h heu.symm (by
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · exact nS _ (by simp)
      · exact nq
      · exact nS x (by simp [hx])) (by
      simp only [List.mem_cons, not_or]
      exact ⟨hup, fun h' => neq (h' ▸ heu), fun h' => ner u h' heu⟩)
    have := hmax _ hIP
    simp at this
    omega
  have hcov : N' ⊆ (S.erase v₀).biUnion fun v => N' ∩ G.neighborFinset v := by
    intro u hu
    have := block hu
    simp only [Finset.mem_biUnion] at this
    obtain ⟨v, hvS, huv⟩ := this
    by_cases hv : v = v₀
    · subst hv; exact hsub huv
    · simp only [Finset.mem_biUnion]
      exact ⟨v, Finset.mem_erase.mpr ⟨hv, hvS⟩, huv⟩
  have hc1 : ((S.erase v₀).biUnion fun v => N' ∩ G.neighborFinset v).card ≤ (S.erase v₀).card := by
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ v ∈ S.erase v₀, (N' ∩ G.neighborFinset v).card
        ≤ ∑ v ∈ S.erase v₀, 1 := Finset.sum_le_sum fun v hv => by
          have hvS := (Finset.mem_erase.mp hv).2
          have hve : e ≠ v := by
            intro h'
            subst h'
            simp only [S, List.mem_toFinset, List.mem_cons] at hvS
            rcases hvS with h'' | h''
            · exact hep' h''
            · exact her h''
          refine (Finset.card_le_card ?_).trans (common_card_le_one hC4 hve)
          intro x hx
          simp only [N', Finset.mem_inter, Finset.mem_erase] at hx ⊢
          exact ⟨hx.1.2, hx.2⟩
      _ = (S.erase v₀).card := by simp
  have hS : S.card ≤ rest.length + 1 := by
    have := List.toFinset_card_le (p :: rest)
    simp only [List.length_cons] at this
    exact this
  have hv₀S : v₀ ∈ S := by simpa [S] using hv₀
  have hSe := Finset.card_erase_of_mem hv₀S
  have hN' : N'.card = G.degree e - 1 := by
    rw [Finset.card_erase_of_mem (by simpa using hep), card_neighborFinset_eq_degree]
  have := Finset.card_le_card hcov
  omega

/-- Surjectivity: every `v ∈ {p} ∪ rest` has a neighbour in `N(e) \ {p}`. -/
lemma end_surj [DecidableRel G.Adj] (hC4 : C4free G) {m : ℕ}
    (hmax : ∀ L, IP G L → L.length ≤ m) {e p q : α} {rest : List α}
    (h : IP G (e :: p :: q :: rest)) (hlen : rest.length + 3 = m) (hdeg : m ≤ G.degree e + 1)
    {v : α} (hv : v ∈ p :: rest) : ∃ u, G.Adj e u ∧ u ≠ p ∧ G.Adj u v := by
  by_contra hno
  push Not at hno
  refine end_key hC4 hmax h hlen hdeg hv ?_
  intro u hu
  simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset] at hu
  exact absurd hu.2.symm (hno u hu.1.2 hu.1.1)

/-- Injectivity: a vertex of `N(e) \ {p}` has only one neighbour in `{p} ∪ rest`. -/
lemma end_uniq [DecidableRel G.Adj] (hC4 : C4free G) {m : ℕ}
    (hmax : ∀ L, IP G L → L.length ≤ m) {e p q : α} {rest : List α}
    (h : IP G (e :: p :: q :: rest)) (hlen : rest.length + 3 = m) (hdeg : m ≤ G.degree e + 1)
    {u : α} (heu : G.Adj e u) (hup : u ≠ p) {v₁ v₂ : α} (hv₁ : v₁ ∈ p :: rest)
    (hv₂ : v₂ ∈ p :: rest) (h₁ : G.Adj u v₁) (h₂ : G.Adj u v₂) : v₁ = v₂ := by
  by_contra hne
  have hev₂ : e ≠ v₂ := by
    intro h'
    subst h'
    have hnd := h.1
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.mem_cons] at hv₂
    rcases hv₂ with h'' | h''
    · exact hnd.1.1 h''
    · exact hnd.1.2.2 h''
  refine end_key hC4 hmax h hlen hdeg hv₂ ?_
  intro u' hu'
  have hu'' := hu'
  simp only [Finset.mem_inter, Finset.mem_erase, mem_neighborFinset] at hu''
  -- `u'` and `u` are both common neighbours of `e` and `v₂`
  have huu : u' = u := by
    by_contra hne'
    exact c4 hC4 hu''.1.2 hu''.2.symm h₂.symm heu.symm hev₂ hne'
  subst huu
  simp only [Finset.mem_biUnion, Finset.mem_inter, Finset.mem_erase, mem_neighborFinset,
    List.mem_toFinset]
  exact ⟨v₁, ⟨hne, hv₁⟩, ⟨hup, heu⟩, h₁.symm⟩

/-- **Exchange argument: a `C4`-free graph with minimum degree `d ≥ 3` has an induced path on
`d + 2` vertices.** If every induced path had `≤ d + 1` vertices, take one `p₁ … p_m` with
`m = d + 1`. At `p₁` the neighbours biject with `{p₂, p₄, …, p_m}`, so a triangle `p₁ p₂ t` exists
and `t p₂ … p_m` is again longest. At `t` some `x ∈ N(t) \ {p₂}` is adjacent to `p_m` and to
nothing else of `p₂ … p_{m-1}`. As `p_m` is stuck, `x ∼ p₁`, and `t p₂ p₁ x` is a `C4`.
(Proof idea from Gemini rd3, checked and formalised.) -/
theorem add_two_le_path [DecidableRel G.Adj] [Nonempty α] (hC4 : C4free G) {d : ℕ}
    (hd3 : 3 ≤ d) (hd : ∀ v, d ≤ G.degree v) : d + 2 ≤ path G := by
  by_contra hlt
  have hmax : ∀ L, IP G L → L.length ≤ d + 1 := fun L hL => by
    have := length_le_path_of_isInducedPath G L (isInducedPath_of_IP hL); omega
  obtain ⟨p1, p2, p3, rest, hP, hlen⟩ := exists_IP_succ hC4 hd3 hd
  have hne : rest ≠ [] := by intro h'; subst h'; simp at hlen; omega
  set pm := rest.getLast hne with hpm_def
  have hpm : pm ∈ rest := List.getLast_mem hne
  have hnd := hP.1
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨h12, h13, h1r⟩, ⟨h23, h2r⟩, h3r, hrnd⟩ := hnd
  have a12 : G.Adj p1 p2 := IP.adj01 hP
  have a23 : G.Adj p2 p3 := IP.adj01 (IP.tail' hP)
  have n13 : ¬ G.Adj p1 p3 := IP.head_nadj hP p3 (by simp)
  have n1r : ∀ y ∈ rest, ¬ G.Adj p1 y := fun y hy => IP.head_nadj hP y (by simp [hy])
  -- step 1: the triangle vertex `t`
  obtain ⟨t, a1t, ht2, at2⟩ := end_surj hC4 hmax hP hlen (by have := hd p1; omega)
    (v := p2) (by simp)
  have nt3 : ¬ G.Adj t p3 := fun h' => c4 hC4 a1t h' a23.symm a12.symm h13 ht2
  have ntr : ∀ y ∈ rest, ¬ G.Adj t y := by
    intro y hy hty
    have := end_uniq hC4 hmax hP hlen (by have := hd p1; omega) a1t ht2 (v₁ := p2) (v₂ := y)
      (by simp) (by simp [hy]) at2 hty
    exact h2r (this ▸ hy)
  have ht3 : t ≠ p3 := fun h' => n13 (h' ▸ a1t)
  have htr : t ∉ rest := fun h' => n1r t h' a1t
  have hP' : IP G (t :: p2 :: p3 :: rest) := by
    refine IP.cons' (IP.tail' hP) at2 ?_ ?_
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact nt3
      · exact ntr x hx
    · simp only [List.mem_cons, not_or]; exact ⟨ht3, htr⟩
  -- step 2: `x ∈ N(t) \ {p₂}` adjacent to `p_m`
  obtain ⟨x, atx, hx2, axm⟩ := end_surj hC4 hmax hP' hlen (by have := hd t; omega)
    (v := pm) (by simp [hpm])
  have nx2 : ¬ G.Adj x p2 := by
    intro h'
    have := end_uniq hC4 hmax hP' hlen (by have := hd t; omega) atx hx2 (v₁ := p2) (v₂ := pm)
      (by simp) (by simp [hpm]) h' axm
    exact h2r (this ▸ hpm)
  have nx3 : ¬ G.Adj x p3 := fun h' => c4 hC4 at2 a23 h'.symm atx.symm ht3 hx2.symm
  have nxr : ∀ y ∈ rest, y ≠ pm → ¬ G.Adj x y := by
    intro y hy hym h'
    have := end_uniq hC4 hmax hP' hlen (by have := hd t; omega) atx hx2 (v₁ := y) (v₂ := pm)
      (by simp [hy]) (by simp [hpm]) h' axm
    exact hym this
  -- `x` is adjacent to `p₁`, else `x` extends the path at `p_m`
  by_cases ax1 : G.Adj x p1
  · exact c4 hC4 at2 a12.symm ax1.symm atx.symm (fun h' => a1t.ne h'.symm) hx2.symm
  · have hsplit : p1 :: p2 :: p3 :: rest = (p1 :: p2 :: p3 :: rest.dropLast) ++ [pm] := by
      rw [hpm_def]
      simp [List.dropLast_append_getLast hne]
    have hrev : IP G (pm :: (p1 :: p2 :: p3 :: rest.dropLast).reverse) := by
      have := hP.reverse
      rw [hsplit] at this
      simpa using this
    have hpmR : pm ∉ (p1 :: p2 :: p3 :: rest.dropLast).reverse := (List.nodup_cons.mp hrev.1).1
    have memR : ∀ y ∈ (p1 :: p2 :: p3 :: rest.dropLast).reverse,
        y = p1 ∨ y = p2 ∨ y = p3 ∨ (y ∈ rest ∧ y ≠ pm) := by
      intro y hy
      have hy' := hy
      simp only [List.mem_reverse, List.mem_cons] at hy'
      rcases hy' with rfl | rfl | rfl | hy'
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨List.dropLast_subset _ hy', fun h' => hpmR (h' ▸ hy)⟩))
    have hx1 : x ≠ p1 := fun h' => n1r pm hpm (h' ▸ axm)
    have hIP := IP.cons' hrev axm (by
      intro y hy
      rcases memR y hy with h' | h' | h' | ⟨hy1, hy2⟩
      · rw [h']; exact ax1
      · rw [h']; exact nx2
      · rw [h']; exact nx3
      · exact nxr y hy1 hy2) (by
      intro hx
      rcases memR x hx with h' | h' | h' | ⟨hy1, -⟩
      · exact hx1 h'
      · exact hx2 h'
      · exact nt3 (h' ▸ atx)
      · exact ntr x hy1 atx)
    have := hmax _ hIP
    simp at this
    omega

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **WOWII 133 (real form) when `rad + l ≤ δ + 2`** (and `δ ≥ 3`). -/
theorem conjecture133_of_radius_add_l_le_minDegree_add_two [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hδ : 3 ≤ G.minDegree)
    (hl : (G.radius.toNat : ℝ) + l G ≤ G.minDegree + 2) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := add_two_le_path (G := G) hC hδ (fun v => G.minDegree_le_degree v)
  have hp' : ((G.minDegree : ℕ) : ℝ) + 2 ≤ path G := by exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

lemma IP_of_isInducedPath {l : List α} (h : G.isInducedPath l) : IP G l :=
  ⟨h.1, fun i j hi hj => by simpa using h.2 ⟨i, hi⟩ ⟨j, hj⟩⟩

/-- An induced subgraph has no longer induced path than the whole graph. -/
lemma path_induce_le (s : Finset α) : path (G.induce (s : Set α)) ≤ path G := by
  classical
  apply path_le_of_isInducedPath_length_le
  intro L hL
  have hIP : IP G (L.map Subtype.val) :=
    (IP_of_isInducedPath hL).map Subtype.val_injective (fun _ _ => Iff.rfl)
  have := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP hIP)
  simpa using this

/-- **Core version of `path ≥ δ + 2`.** If a C4-free graph has a nonempty vertex set `s`
in which every vertex has at least `d ≥ 3` neighbours inside `s`, then `path G ≥ d + 2`.
(So `path G ≥ degeneracy + 2` whenever the degeneracy is at least 3.) -/
theorem add_two_le_path_of_core [DecidableRel G.Adj] (hC4 : C4free G) {d : ℕ} (hd3 : 3 ≤ d) (s : Finset α)
    (hs : s.Nonempty) (hdeg : ∀ v ∈ s, d ≤ (G.neighborFinset v ∩ s).card) :
    d + 2 ≤ path G := by
  classical
  obtain ⟨v0, hv0⟩ := hs
  have : Nonempty (s : Set α) := ⟨⟨v0, hv0⟩⟩
  have hC4H : C4free (G.induce (s : Set α)) := by
    rintro ⟨a, b, c, e, hab, hac, hae, hbc, hbe, hce, h1, h2, h3, h4⟩
    exact hC4 ⟨a.1, b.1, c.1, e.1, fun h => hab (Subtype.ext h), fun h => hac (Subtype.ext h),
      fun h => hae (Subtype.ext h), fun h => hbc (Subtype.ext h), fun h => hbe (Subtype.ext h),
      fun h => hce (Subtype.ext h), h1, h2, h3, h4⟩
  have hdegH : ∀ v, d ≤ (G.induce (s : Set α)).degree v := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset v.1 ∩ s ⊆
        ((G.induce (s : Set α)).neighborFinset v).map (Function.Embedding.subtype _) := by
      intro x hx
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hx
      rw [Finset.mem_map]
      refine ⟨⟨x, hx.2⟩, ?_, rfl⟩
      rw [SimpleGraph.mem_neighborFinset]
      exact hx.1
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map] at h1
    exact (hdeg v.1 v.2).trans h1
  have hp := add_two_le_path (G := G.induce (s : Set α)) hC4H hd3 hdegH
  exact hp.trans (path_induce_le s)

/-- **WOWII 133 (real form) when `rad + l ≤ d + 2` for some `d ≥ 3` and a nonempty set
in which every vertex has at least `d` neighbours** (e.g. `d` = degeneracy). -/
theorem conjecture133_of_radius_add_l_le_core_add_two [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) {d : ℕ} (hd3 : 3 ≤ d) (s : Finset α)
    (hs : s.Nonempty) (hdeg : ∀ v ∈ s, d ≤ (G.neighborFinset v ∩ s).card)
    (hl : (G.radius.toNat : ℝ) + l G ≤ d + 2) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := add_two_le_path_of_core (G := G) hC hd3 s hs hdeg
  have hp' : ((d : ℕ) : ℝ) + 2 ≤ path G := by exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- On a geodesic from `y` to `x`, every distance `D ≤ dist y x` is realised from `y`. -/
lemma exists_dist_eq_of_le (hG : G.Connected) {y x : α} {D : ℕ} (hD : D ≤ G.dist y x) :
    ∃ w, G.dist y w = D := by
  obtain ⟨Q, hQ⟩ := hG.exists_walk_length_eq_dist y x
  exact ⟨Q.getVert D, dist_start_getVert_of_shortest hG Q hQ (by omega)⟩

/-- `path ≥ diam + ⌈δ/2⌉` (C4-free, `diam ≥ 2`). -/
theorem diam_add_le_path [DecidableRel G.Adj] (hG : G.Connected) (hC4 : C4free G) {d : ℕ}
    (hd : ∀ v, d ≤ G.degree v) (hD : 2 ≤ G.diam) {a : ℕ} (ha : 2 * a + 1 ≤ d) :
    G.diam + 1 + a ≤ path G := by
  have : Nonempty α := hG.nonempty
  obtain ⟨y, x, hyx⟩ := G.exists_dist_eq_diam
  have := dist_add_le_path hG hC4 hd (y := y) (x := x) (by omega) ha
  omega

/-- `path ≥ δ + ⌈D/2⌉` with `D = min(diam, δ) ≥ 2` (C4-free). -/
theorem minDegree_add_half_diam_le_path [DecidableRel G.Adj] (hG : G.Connected)
    (hC4 : C4free G) {d : ℕ} (hd : ∀ v, d ≤ G.degree v) {D : ℕ} (hD2 : 2 ≤ D)
    (hDdiam : D ≤ G.diam) (hDd : D ≤ d) {b : ℕ} (hb : 2 * b + 1 ≤ D) : d + 1 + b ≤ path G := by
  have : Nonempty α := hG.nonempty
  obtain ⟨y, x, hyx⟩ := G.exists_dist_eq_diam
  obtain ⟨w, hw⟩ := exists_dist_eq_of_le hG (y := y) (x := x) (D := D) (by omega)
  exact minDegree_add_le_path hG hC4 hd (y := y) (x := w) (by omega) (by omega) (by omega)

/-- **WOWII 133 (real form) when `rad + l ≤ diam + ⌈δ/2⌉`** (`diam ≥ 2`). -/
theorem conjecture133_of_radius_add_l_le_diam_add_half_minDegree [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) (hD : 2 ≤ G.diam)
    (hl : (G.radius.toNat : ℝ) + l G ≤ ((G.diam + 1 + (G.minDegree - 1) / 2 : ℕ) : ℝ)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  by_cases hδ : G.minDegree = 0
  · have hp := length_le_path_of_isInducedPath G _ (isInducedPath_of_IP
      (IP_of_isInducedPath (G := G) (l := []) ⟨List.nodup_nil, fun i => i.elim0⟩))
    -- a geodesic of length `diam` is an induced path on `diam + 1` vertices
    have : Nonempty α := h.nonempty
    obtain ⟨y, x, hyx⟩ := G.exists_dist_eq_diam
    obtain ⟨Q, hQ⟩ := h.exists_walk_length_eq_dist y x
    have hq := length_le_path_of_isInducedPath G _
      (isInducedPath_of_IP (IP_support_of_shortest h Q hQ))
    rw [Walk.length_support, hQ, hyx] at hq
    have hp' : ((G.diam + 1 + (G.minDegree - 1) / 2 : ℕ) : ℝ) ≤ path G := by
      rw [hδ]; exact_mod_cast (by omega : G.diam + 1 + (0 - 1) / 2 ≤ path G)
    rw [hc, pow_one]
    exact hl.trans hp'
  have hp := diam_add_le_path (G := G) h hC (fun v => G.minDegree_le_degree v) hD
    (a := (G.minDegree - 1) / 2) (by omega)
  have hp' : ((G.diam + 1 + (G.minDegree - 1) / 2 : ℕ) : ℝ) ≤ path G := by exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

/-- **WOWII 133 (real form) when `rad + l ≤ δ + ⌈D/2⌉` with `D = min(diam, δ) ≥ 2`.** -/
theorem conjecture133_of_radius_add_l_le_minDegree_add_half_diam [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hD2 : 2 ≤ min G.diam G.minDegree)
    (hl : (G.radius.toNat : ℝ) + l G ≤
      ((G.minDegree + 1 + (min G.diam G.minDegree - 1) / 2 : ℕ) : ℝ)) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := minDegree_add_half_diam_le_path (G := G) h hC (fun v => G.minDegree_le_degree v)
    (D := min G.diam G.minDegree) hD2 (min_le_left _ _) (min_le_right _ _)
    (b := (min G.diam G.minDegree - 1) / 2) (by omega)
  have hp' : ((G.minDegree + 1 + (min G.diam G.minDegree - 1) / 2 : ℕ) : ℝ) ≤ path G := by
    exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

/-- Twice the number of edges inside `s`. -/
def e2 (G : SimpleGraph α) [DecidableRel G.Adj] (s : Finset α) : ℕ :=
  ∑ u ∈ s, (G.neighborFinset u ∩ s).card

lemma e2_erase {s : Finset α} {v : α} (hv : v ∈ s) :
    e2 G (s.erase v) + 2 * (G.neighborFinset v ∩ s).card = e2 G s := by
  unfold e2
  rw [← Finset.add_sum_erase s _ hv]
  have h1 : ∀ u ∈ s.erase v, (G.neighborFinset u ∩ s).card =
      (G.neighborFinset u ∩ s.erase v).card + (if G.Adj u v then 1 else 0) := by
    intro u hu
    rw [Finset.inter_erase]
    by_cases ha : G.Adj u v
    · have hm : v ∈ G.neighborFinset u ∩ s := by
        rw [Finset.mem_inter, mem_neighborFinset]; exact ⟨ha, hv⟩
      rw [Finset.card_erase_of_mem hm, if_pos ha]
      have := Finset.card_pos.mpr ⟨v, hm⟩
      omega
    · have hm : v ∉ G.neighborFinset u ∩ s := by
        rw [Finset.mem_inter, mem_neighborFinset]; exact fun h => ha h.1
      rw [Finset.erase_eq_of_notMem hm, if_neg ha]; rfl
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_boole]
  have h2 : ((s.erase v).filter (fun u => G.Adj u v)).card = (G.neighborFinset v ∩ s).card := by
    congr 1
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_inter, mem_neighborFinset]
    constructor
    · rintro ⟨⟨-, hu⟩, ha⟩; exact ⟨ha.symm, hu⟩
    · rintro ⟨ha, hu⟩; exact ⟨⟨ha.ne.symm, hu⟩, ha.symm⟩
  simp only [Nat.cast_id] at h2 ⊢
  rw [h2]
  ring

/-- **Dense core.** Some nonempty `s` has every vertex with at least `D / (2n)` neighbours in `s`,
where `D = ∑ deg` (so `D / n` is the average degree). -/
lemma exists_dense_core [Nonempty α] :
    ∃ s : Finset α, s.Nonempty ∧ ∀ v ∈ s,
      (∑ u, G.degree u) ≤ 2 * Fintype.card α * (G.neighborFinset v ∩ s).card := by
  set D := ∑ u, G.degree u
  set n := Fintype.card α
  let φ : Finset α → ℤ := fun s => (n : ℤ) * e2 G s - (D : ℤ) * s.card
  have huniv : φ Finset.univ = 0 := by
    have : e2 G Finset.univ = D := by
      unfold e2; apply Finset.sum_congr rfl; intro u _
      rw [Finset.inter_univ, card_neighborFinset_eq_degree]
    simp only [φ, this, Finset.card_univ, n]; ring
  obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image
    ((Finset.univ : Finset α).powerset.filter (fun t => t.Nonempty)) φ
    ⟨Finset.univ, by simp⟩
  simp only [Finset.mem_filter, Finset.mem_powerset] at hs hmax
  refine ⟨s, hs.2, fun v hv => ?_⟩
  by_contra hlt
  push Not at hlt
  have he := e2_erase (G := G) hv
  have hc := Finset.card_erase_of_mem hv
  have hcpos : 1 ≤ s.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hφ : φ (s.erase v) = φ s - 2 * n * (G.neighborFinset v ∩ s).card + D := by
    simp only [φ]; rw [hc, ← he]; push_cast [Nat.cast_sub hcpos]; ring
  have hlt' : (2 * n * (G.neighborFinset v ∩ s).card : ℤ) < D := by exact_mod_cast hlt
  by_cases hne : (s.erase v).Nonempty
  · have := hmax (s.erase v) ⟨Finset.subset_univ _, hne⟩
    omega
  · have hemp : s.erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have h0 : φ (s.erase v) = 0 := by simp [φ, hemp, e2]
    have := hmax Finset.univ ⟨Finset.subset_univ _, Finset.univ_nonempty⟩
    omega

/-- **Average-degree bound.** C4-free, `d ≥ 3`, `2n(d - 1) < ∑ deg` (i.e. `d - 1 < avgdeg / 2`)
gives `path ≥ d + 2`; so `path ≥ ⌊avgdeg/2⌋ + 3` once `avgdeg ≥ 4`. -/
theorem add_two_le_path_of_avgDegree (hC4 : C4free G) {d : ℕ} (hd3 : 3 ≤ d)
    (havg : 2 * Fintype.card α * (d - 1) < ∑ u, G.degree u) : d + 2 ≤ path G := by
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at havg
  obtain ⟨s, hs, hcore⟩ := exists_dense_core (G := G)
  refine add_two_le_path_of_core hC4 hd3 s hs (fun v hv => ?_)
  have h1 := hcore v hv
  have hn : 0 < 2 * Fintype.card α := by have := Fintype.card_pos (α := α); omega
  by_contra hlt
  push Not at hlt
  have : 2 * Fintype.card α * (G.neighborFinset v ∩ s).card ≤ 2 * Fintype.card α * (d - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

end OpenMath.GreedyPath

namespace OpenMath.GreedyPath

open SimpleGraph OpenMath.Chung OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- **Reduction of an average-degree bound to a core bound.** If every nonempty vertex set `s`
in which all vertices have `≥ d` neighbours inside `s` forces `path G ≥ f d`, then
`path G ≥ f d` for every `d` with `2n(d - 1) < ∑ deg`. (With `f d = 2d - c`, a min-degree bound
`path ≥ 2δ - c` would give `path ≥ avgdeg - c`.) -/
theorem path_ge_of_core_bound (G : SimpleGraph α) [DecidableRel G.Adj] (f : ℕ → ℕ)
    (hf : ∀ d (s : Finset α), s.Nonempty → (∀ v ∈ s, d ≤ (G.neighborFinset v ∩ s).card) →
      f d ≤ path G)
    {d : ℕ} (havg : 2 * Fintype.card α * (d - 1) < ∑ u, G.degree u) : f d ≤ path G := by
  have : Nonempty α := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at havg
  obtain ⟨s, hs, hcore⟩ := exists_dense_core (G := G)
  refine hf d s hs (fun v hv => ?_)
  have h1 := hcore v hv
  by_contra hlt
  push Not at hlt
  have : 2 * Fintype.card α * (G.neighborFinset v ∩ s).card ≤ 2 * Fintype.card α * (d - 1) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-- **WOWII 133 (real form) when `rad + l ≤ d + 2` for some `d ≥ 3` with `d - 1 < avgdeg/2`**
(i.e. `rad + l ≤ ⌊avgdeg/2⌋ + 3`). -/
theorem conjecture133_of_radius_add_l_le_half_avgDegree [Nontrivial α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) {d : ℕ} (hd3 : 3 ≤ d)
    (havg : 2 * Fintype.card α * (d - 1) < ∑ u, G.degree u)
    (hl : (G.radius.toNat : ℝ) + l G ≤ d + 2) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  intro rad hasC4 cC4
  by_cases hC : hasC4
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  have hc : cC4 = 1 := by show (if hasC4 then 0 else 1) = 1; exact if_neg hC
  have hp := add_two_le_path_of_avgDegree (G := G) hC hd3 havg
  have hp' : ((d : ℕ) : ℝ) + 2 ≤ path G := by exact_mod_cast hp
  rw [hc, pow_one]
  exact hl.trans hp'

end OpenMath.GreedyPath

#print axioms OpenMath.GreedyPath.succ_le_path_of_minDegree
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_one
#print axioms OpenMath.GreedyPath.dist_add_le_path
#print axioms OpenMath.GreedyPath.conjecture133_of_l_le_half_minDegree
#print axioms OpenMath.GreedyPath.minDegree_add_le_path
#print axioms OpenMath.GreedyPath.conjecture133_of_l_le_minDegree_sub_half_radius
#print axioms OpenMath.GreedyPath.add_two_le_path
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_two
#print axioms OpenMath.GreedyPath.path_induce_le
#print axioms OpenMath.GreedyPath.add_two_le_path_of_core
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_core_add_two
#print axioms OpenMath.GreedyPath.diam_add_le_path
#print axioms OpenMath.GreedyPath.minDegree_add_half_diam_le_path
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_diam_add_half_minDegree
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_half_diam
#print axioms OpenMath.GreedyPath.exists_dense_core
#print axioms OpenMath.GreedyPath.add_two_le_path_of_avgDegree
#print axioms OpenMath.GreedyPath.path_ge_of_core_bound
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_half_avgDegree
