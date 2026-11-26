import FormalConjectures.WrittenOnTheWallII.GraphConjecture133

/-!
# Chung's induced path theorem

Every connected finite graph `G` has an induced path on at least `2 rad(G) - 1` vertices
(Erdős–Saks–Sós 1986, Theorem 2.2; proof by F. Chung).
-/

namespace OpenMath.Chung

open SimpleGraph

section Lists

variable {α : Type*} (G : SimpleGraph α)

/-- Index-based induced path predicate on lists. -/
def IP (l : List α) : Prop :=
  l.Nodup ∧ ∀ i j (hi : i < l.length) (hj : j < l.length),
    (G.Adj l[i] l[j] ↔ (i + 1 = j ∨ j + 1 = i))

variable {G}

lemma IP.reverse {l : List α} (h : IP G l) : IP G l.reverse := by
  refine ⟨List.nodup_reverse.mpr h.1, ?_⟩
  intro i j hi hj
  simp only [List.length_reverse] at hi hj
  simp only [List.getElem_reverse]
  rw [h.2 _ _ (by omega) (by omega)]
  omega

lemma IP.append {l₁ l₂ : List α} (h₁ : IP G l₁) (h₂ : IP G l₂)
    (hdisj : ∀ i j (hi : i < l₁.length) (hj : j < l₂.length), l₁[i] ≠ l₂[j])
    (hcross : ∀ i j (hi : i < l₁.length) (hj : j < l₂.length),
      (G.Adj l₁[i] l₂[j] ↔ (i + 1 = l₁.length ∧ j = 0))) :
    IP G (l₁ ++ l₂) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨h₁.1, h₂.1, ?_⟩
    intro a ha b hb hab
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact hdisj i j hi hj hab
  · intro i j hi hj
    simp only [List.length_append] at hi hj
    by_cases hi1 : i < l₁.length <;> by_cases hj1 : j < l₁.length
    · rw [List.getElem_append_left hi1, List.getElem_append_left hj1]
      exact h₁.2 i j hi1 hj1
    · rw [List.getElem_append_left hi1, List.getElem_append_right (by omega)]
      rw [hcross i (j - l₁.length) hi1 (by omega)]
      omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_left hj1]
      rw [G.adj_comm, hcross j (i - l₁.length) hj1 (by omega)]
      omega
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      rw [h₂.2 _ _ (by omega) (by omega)]
      omega

lemma IP.map {β : Type*} {H : SimpleGraph β} {f : α → β} (hf : Function.Injective f)
    (hadj : ∀ a b, H.Adj (f a) (f b) ↔ G.Adj a b) {l : List α} (h : IP G l) :
    IP H (l.map f) := by
  refine ⟨h.1.map hf, ?_⟩
  intro i j hi hj
  simp only [List.length_map] at hi hj
  simp only [List.getElem_map, hadj]
  exact h.2 i j hi hj

lemma IP.singleton (a : α) : IP G [a] := by
  refine ⟨List.nodup_singleton a, ?_⟩
  intro i j hi hj
  simp only [List.length_singleton] at hi hj
  have : i = 0 := by omega
  have : j = 0 := by omega
  subst i; subst j
  simp

lemma isInducedPath_of_IP [Fintype α] [DecidableEq α] {l : List α} (h : IP G l) :
    G.isInducedPath l := by
  refine ⟨h.1, ?_⟩
  intro i j
  simpa using h.2 i.val j.val i.isLt j.isLt

end Lists

section Walks

variable {α : Type*} {G : SimpleGraph α}

lemma getVert_congr {u v : α} (p : G.Walk u v) {i j : ℕ} (h : i = j) :
    p.getVert i = p.getVert j := by rw [h]

/-- On a shortest walk, distances between positions are differences of indices. -/
lemma dist_getVert_of_shortest (hG : G.Connected) {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    G.dist (p.getVert i) (p.getVert j) = j - i := by
  apply le_antisymm
  · have h := G.dist_le ((p.drop i).take (j - i))
    have hl : ((p.drop i).take (j - i)).length ≤ j - i := by
      rw [Walk.take_length]; omega
    have he : (p.drop i).getVert (j - i) = p.getVert j := by
      rw [Walk.drop_getVert]; exact getVert_congr p (by omega)
    have h' := h.trans hl
    rw [he] at h'
    exact h'
  · have h1 := hG.dist_triangle (u := u) (v := p.getVert i) (w := v)
    have h2 := hG.dist_triangle (u := p.getVert i) (v := p.getVert j) (w := v)
    have h3 : G.dist u (p.getVert i) ≤ i := by
      have h := G.dist_le (p.take i)
      have hl : (p.take i).length ≤ i := by rw [Walk.take_length]; omega
      omega
    have h4 : G.dist (p.getVert j) v ≤ p.length - j := by
      have h := G.dist_le (p.drop j)
      rw [Walk.drop_length] at h
      exact h
    omega

lemma dist_start_getVert_of_shortest (hG : G.Connected) {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {j : ℕ} (hj : j ≤ p.length) :
    G.dist u (p.getVert j) = j := by
  have := dist_getVert_of_shortest hG p hp (Nat.zero_le j) hj
  rwa [Walk.getVert_zero] at this

lemma dist_getVert_end_of_shortest (hG : G.Connected) {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) v = p.length - i := by
  have := dist_getVert_of_shortest hG p hp hi le_rfl
  rwa [Walk.getVert_length] at this

/-- The vertices of a shortest walk form an induced path. -/
lemma IP_support_of_shortest (hG : G.Connected) {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) : IP G p.support := by
  refine ⟨(p.isPath_of_length_eq_dist hp).support_nodup, ?_⟩
  intro i j hi hj
  rw [Walk.length_support] at hi hj
  simp only [Walk.support_getElem_eq_getVert]
  constructor
  · intro hadj
    have hd : G.dist (p.getVert i) (p.getVert j) = 1 := dist_eq_one_iff_adj.mpr hadj
    rcases le_total i j with hij | hij
    · rw [dist_getVert_of_shortest hG p hp hij (by omega)] at hd
      omega
    · rw [dist_comm, dist_getVert_of_shortest hG p hp hij (by omega)] at hd
      omega
  · rintro (h | h)
    · rw [← h]; exact p.adj_getVert_succ (by omega)
    · rw [← h]; exact (p.adj_getVert_succ (by omega)).symm

lemma shortest_drop (hG : G.Connected) {u v : α} (p : G.Walk u v)
    (hp : p.length = G.dist u v) (s : ℕ) (hs : s ≤ p.length) :
    (p.drop s).length = G.dist (p.getVert s) v := by
  rw [Walk.drop_length, dist_getVert_end_of_shortest hG p hp hs]

/-- Gluing step of Lemma 4: a reversed tail of `P` followed by `S` minus its start. -/
lemma assemble (hG : G.Connected) {v₀ vt z : α} (S : G.Walk v₀ vt)
    (hS : S.length = G.dist v₀ vt) (ht : 2 ≤ S.length) (P : G.Walk v₀ z)
    (hP : P.length = G.dist v₀ z)
    (claim : ∀ k, k ≤ P.length → ∀ i, 2 ≤ i → i ≤ S.length →
      2 ≤ G.dist (P.getVert k) (S.getVert i))
    (s : ℕ) (hs : s ≤ P.length)
    (hadj : ∀ m, s ≤ m → m ≤ P.length → (G.Adj (P.getVert m) (S.getVert 1) ↔ m = s)) :
    ∃ l : List α, IP G l ∧ l.length = (P.length - s + 1) + S.length := by
  let l₁ := (P.drop s).support.reverse
  let l₂ := (S.drop 1).support
  have hl₁len : l₁.length = P.length - s + 1 := by
    simp [l₁, Walk.length_support]; omega
  have hl₂len : l₂.length = S.length := by
    simp [l₂, Walk.length_support]; omega
  have hl₁ : ∀ i (hi : i < l₁.length), l₁[i] = P.getVert (P.length - i) := by
    intro i hi
    simp only [l₁, List.getElem_reverse, Walk.support_getElem_eq_getVert, Walk.drop_getVert,
      Walk.length_support, Walk.drop_length]
    exact getVert_congr P (by rw [hl₁len] at hi; omega)
  have hl₂ : ∀ j (hj : j < l₂.length), l₂[j] = S.getVert (1 + j) := by
    intro j hj
    simp only [l₂, Walk.support_getElem_eq_getVert, Walk.drop_getVert]
  have hS12 : G.dist (S.getVert 1) (S.getVert 2) = 1 := by
    rw [dist_getVert_of_shortest hG S hS (by omega) (by omega)]
  refine ⟨l₁ ++ l₂, ?_, by rw [List.length_append, hl₁len, hl₂len]⟩
  apply IP.append
  · exact (IP_support_of_shortest hG (P.drop s) (shortest_drop hG P hP s hs)).reverse
  · exact IP_support_of_shortest hG (S.drop 1) (shortest_drop hG S hS 1 (by omega))
  · intro i j hi hj heq
    rw [hl₁ i hi, hl₂ j hj] at heq
    rw [hl₁len] at hi
    rw [hl₂len] at hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      have := claim (P.length - i) (by omega) 2 le_rfl ht
      rw [heq, hS12] at this
      omega
    · have := claim (P.length - i) (by omega) (1 + j) (by omega) (by omega)
      rw [heq, SimpleGraph.dist_self] at this
      omega
  · intro i j hi hj
    rw [hl₁ i hi, hl₂ j hj, hl₁len]
    rw [hl₁len] at hi
    rw [hl₂len] at hj
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · subst hj0
      rw [hadj (P.length - i) (by omega) (by omega)]
      omega
    · have hc := claim (P.length - i) (by omega) (1 + j) (by omega) (by omega)
      constructor
      · intro hadj'
        rw [dist_eq_one_iff_adj.mpr hadj'] at hc
        omega
      · rintro ⟨_, h⟩
        omega

/-- Lemma 4 of "Induced paths in twin-free graphs" (after Chung): with a shortest
`v₀`–`vt` walk `S` of length `t ≥ 2` and a vertex `z` with `d(v₀, z) ≤ t - 1` and
`d(S₂, z) ≥ t`, there is an induced path on at least `2t - 1` vertices. -/
theorem lemma4 (hG : G.Connected) {v₀ vt z : α} (S : G.Walk v₀ vt)
    (hS : S.length = G.dist v₀ vt) (ht : 2 ≤ S.length)
    (h1 : G.dist v₀ z + 1 ≤ S.length) (h2 : S.length ≤ G.dist (S.getVert 2) z) :
    ∃ l : List α, IP G l ∧ 2 * S.length ≤ l.length + 1 := by
  obtain ⟨P, hP⟩ := hG.exists_walk_length_eq_dist v₀ z
  have dS := fun {i j} (hij : i ≤ j) (hj : j ≤ S.length) => dist_getVert_of_shortest hG S hS hij hj
  have dP := fun {i j} (hij : i ≤ j) (hj : j ≤ P.length) => dist_getVert_of_shortest hG P hP hij hj
  have dS0 := fun {j} (hj : j ≤ S.length) => dist_start_getVert_of_shortest hG S hS hj
  have dPz := fun {i} (hi : i ≤ P.length) => dist_getVert_end_of_shortest hG P hP hi
  have hS2v0 : G.dist (S.getVert 2) v₀ = 2 := by rw [dist_comm, dS0 ht]
  have hS21 : G.dist (S.getVert 2) (S.getVert 1) = 1 := by
    rw [dist_comm, dS (by omega) ht]
  -- `P` is long: `d(v₀, z) ≥ t - 2`.
  have hPlong : S.length ≤ 2 + P.length := by
    have : G.dist (S.getVert 2) z ≤ G.dist (S.getVert 2) v₀ + G.dist v₀ z := hG.dist_triangle
    omega
  have claim : ∀ k, k ≤ P.length → ∀ i, 2 ≤ i → i ≤ S.length →
      2 ≤ G.dist (P.getVert k) (S.getVert i) := by
    intro k hk i hi2 hit
    by_contra hcon
    push Not at hcon
    have t1 : G.dist v₀ (S.getVert i) ≤ G.dist v₀ (P.getVert k) +
        G.dist (P.getVert k) (S.getVert i) := hG.dist_triangle
    have t2 : G.dist (S.getVert 2) z ≤ G.dist (S.getVert 2) (S.getVert i) +
        G.dist (S.getVert i) z := hG.dist_triangle
    have t3 : G.dist (S.getVert i) z ≤ G.dist (S.getVert i) (P.getVert k) +
        G.dist (P.getVert k) z := hG.dist_triangle
    have e1 := dS0 hit
    have e2 := dist_start_getVert_of_shortest hG P hP hk
    have e3 := dS hi2 hit
    have e4 := dPz hk
    have e5 : G.dist (S.getVert i) (P.getVert k) = G.dist (P.getVert k) (S.getVert i) := dist_comm
    omega
  have hgen : ∀ m, m ≤ P.length → G.Adj (P.getVert m) (S.getVert 1) →
      S.length ≤ 2 + (P.length - m) := by
    intro m hm hadj
    have t1 : G.dist (S.getVert 2) z ≤ G.dist (S.getVert 2) (S.getVert 1) +
        G.dist (S.getVert 1) z := hG.dist_triangle
    have t2 : G.dist (S.getVert 1) z ≤ G.dist (S.getVert 1) (P.getVert m) +
        G.dist (P.getVert m) z := hG.dist_triangle
    have e1 : G.dist (S.getVert 1) (P.getVert m) = 1 := dist_eq_one_iff_adj.mpr hadj.symm
    have e2 := dPz hm
    omega
  by_cases hex : ∃ k, 1 ≤ k ∧ k ≤ P.length ∧ G.Adj (P.getVert k) (S.getVert 1)
  · obtain ⟨k, hk1, hkP, hk⟩ := hex
    have hk' := hgen k hkP hk
    have hk1' : k = 1 := by omega
    subst hk1'
    obtain ⟨l, hl, hlen⟩ := assemble hG S hS ht P hP claim 1 hkP (by
      intro m hm1 hmP
      constructor
      · intro h; have := hgen m hmP h; omega
      · rintro rfl; exact hk)
    exact ⟨l, hl, by omega⟩
  · push Not at hex
    obtain ⟨l, hl, hlen⟩ := assemble hG S hS ht P hP claim 0 (Nat.zero_le _) (by
      intro m _ hmP
      constructor
      · intro h
        by_contra hm0
        exact hex m (by omega) hmP h
      · rintro rfl
        have := S.adj_getVert_succ (i := 0) (by omega)
        rw [Walk.getVert_zero] at this
        rw [Walk.getVert_zero]
        exact this)
    exact ⟨l, hl, by omega⟩

end Walks

end OpenMath.Chung
