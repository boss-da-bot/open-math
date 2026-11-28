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

#print axioms OpenMath.GreedyPath.succ_le_path_of_minDegree
#print axioms OpenMath.GreedyPath.conjecture133_of_radius_add_l_le_minDegree_add_one
