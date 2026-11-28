import OpenMath.WOWII133L3

/-!
# WOWII 133 from the local condition (K₄)

Call a vertex `x` *clique-like* if its neighbourhood is a clique (equivalently `α(N(x)) ≤ 1`).
Condition (K₄): no vertex `v` has `4` pairwise non-adjacent neighbours none of which is clique-like
(i.e. each has two non-adjacent neighbours, `α(N(x)) ≥ 2`).

* `sum_indepNeighborsCard_le_three_mul`: a `C4`-free graph with (K₄) has `∑_v α(N(v)) ≤ 3 |V|`.
* `l_le_three_of_K4`: hence `l(G) ≤ 3`.
* `conjecture133_of_K4`: hence WOWII 133 holds for every connected graph with (K₄) (any radius).

Proof (discharging): a clique-like vertex `u` has degree `≤ 2` in a `C4`-free graph and
`α(N(u)) ≤ 1`. For every `v`, a maximum independent set of `N(v)` has at most `3` non-clique-like
members, so `α(N(v)) ≤ 3 + #(clique-like neighbours of v)`; summing and double counting gives
`∑ α(N(v)) + 2 #L ≤ 3n + ∑_{u ∈ L} deg u ≤ 3n + 2 #L`.
-/

namespace OpenMath.K4Reduction

open SimpleGraph OpenMath.P5Free

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α}

/-- `N(u)` is a clique. -/
def CliqueLike (G : SimpleGraph α) (u : α) : Prop :=
  ∀ x y, G.Adj u x → G.Adj u y → x ≠ y → G.Adj x y

/-- Condition (K₄). -/
def K4Prop (G : SimpleGraph α) : Prop :=
  ∀ v : α, ∀ I : Finset α, (∀ x ∈ I, G.Adj v x) → (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
    (∀ x ∈ I, ¬ CliqueLike G x) → I.card ≤ 3

omit [DecidableEq α] in
lemma degree_le_two_of_cliqueLike [DecidableRel G.Adj] (hC4 : C4free G) {u : α}
    (hL : CliqueLike G u) : G.degree u ≤ 2 := by
  by_contra hd
  push Not at hd
  rw [← G.card_neighborFinset_eq_degree] at hd
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hd
  rw [mem_neighborFinset] at ha hb hc
  apply hC4
  refine ⟨u, a, b, c, G.ne_of_adj ha, G.ne_of_adj hb, G.ne_of_adj hc, hab, hac, hbc,
    ha, hL a b ha hb hab, hL b c hb hc hbc, hc.symm⟩

omit [Fintype α] in
lemma indepNeighborsCard_le_one_of_cliqueLike {v : α} (hL : CliqueLike G v) :
    indepNeighborsCard G v ≤ 1 := by
  obtain ⟨S, hadj, hind, hc⟩ := exists_indepSet_finset_neighbors G v
  rw [← hc]
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  by_contra hab
  exact hind (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
    (hL a b (hadj a ha) (hadj b hb) hab)

open Classical in
lemma indepNeighborsCard_le_per_vertex (hK : K4Prop G) (v : α) :
    indepNeighborsCard G v ≤
      3 + (Finset.univ.filter (fun u => G.Adj v u ∧ CliqueLike G u)).card := by
  obtain ⟨S, hadj, hind, hc⟩ := exists_indepSet_finset_neighbors G v
  rw [← hc, ← Finset.card_filter_add_card_filter_not (fun u => CliqueLike G u)]
  have h1 : (S.filter (fun u => ¬ CliqueLike G u)).card ≤ 3 := by
    apply hK v
    · intro x hx; exact hadj x (Finset.mem_filter.mp hx).1
    · intro x hx y hy
      by_cases hxy : x = y
      · rw [hxy]; exact G.irrefl
      · exact hind (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy
    · intro x hx; exact (Finset.mem_filter.mp hx).2
  have h2 : (S.filter (fun u => CliqueLike G u)).card ≤
      (Finset.univ.filter (fun u => G.Adj v u ∧ CliqueLike G u)).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hxS, hxL⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj x hxS, hxL⟩
  omega

open Classical in
/-- **A `C4`-free graph with (K₄) has `∑_v α(N(v)) ≤ 3n`.** -/
theorem sum_indepNeighborsCard_le_three_mul (hC4 : C4free G) (hK : K4Prop G) :
    ∑ v, indepNeighborsCard G v ≤ 3 * Fintype.card α := by
  -- per vertex: α(N(v)) + 2·[v ∈ L] ≤ 3 + #(N(v) ∩ L)
  have hv : ∀ v, indepNeighborsCard G v + 2 * (if CliqueLike G v then 1 else 0) ≤
      3 + ∑ u, (if G.Adj v u ∧ CliqueLike G u then 1 else 0) := by
    intro v
    have hp := indepNeighborsCard_le_per_vertex hK v
    rw [Finset.card_filter] at hp
    by_cases hL : CliqueLike G v
    · have := indepNeighborsCard_le_one_of_cliqueLike hL
      simp only [hL, if_true]
      omega
    · simp only [hL, if_false]
      omega
  -- per vertex u: #{v : v ~ u, u ∈ L} ≤ 2·[u ∈ L]
  have hu : ∀ u, ∑ v, (if G.Adj v u ∧ CliqueLike G u then 1 else 0) ≤
      2 * (if CliqueLike G u then 1 else 0) := by
    intro u
    by_cases hL : CliqueLike G u
    · simp only [hL, and_true, if_true, mul_one]
      rw [← Finset.card_filter]
      calc (Finset.univ.filter (fun v => G.Adj v u)).card ≤ (G.neighborFinset u).card := by
            apply Finset.card_le_card
            intro x hx
            rw [mem_neighborFinset]
            exact (Finset.mem_filter.mp hx).2.symm
        _ = G.degree u := G.card_neighborFinset_eq_degree u
        _ ≤ 2 := degree_le_two_of_cliqueLike hC4 hL
    · simp [hL]
  have hsum := Finset.sum_le_sum (fun v (_ : v ∈ Finset.univ) => hv v)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm] at hsum
  have hsum2 := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => hu u)
  rw [← Finset.mul_sum] at hsum2
  rw [← Finset.mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hsum
  omega

/-- **`l(G) ≤ 3` for `C4`-free graphs with (K₄).** -/
theorem l_le_three_of_K4 (hC4 : C4free G) (hK : K4Prop G) : l G ≤ 3 := by
  simp only [l, averageIndepNeighbors, indepNeighbors]
  rcases isEmpty_or_nonempty α with hα | hα
  · simp
  have hn : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  rw [div_le_iff₀ hn]
  have h := sum_indepNeighborsCard_le_three_mul hC4 hK
  have h' : ((∑ v, indepNeighborsCard G v : ℕ) : ℝ) ≤ ((3 * Fintype.card α : ℕ) : ℝ) := by
    exact_mod_cast h
  push_cast at h'
  linarith

/-- **WOWII 133 holds for every connected graph satisfying (K₄)** (any radius, any `l`). -/
theorem conjecture133_of_K4 [Nontrivial α] (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hK : K4Prop G) :
    let rad := G.radius.toNat
    let hasC4 := ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
    let cC4 : ℕ := if hasC4 then 0 else 1
    (rad : ℝ) + l G ^ cC4 ≤ (path G : ℝ) := by
  by_cases hC : ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a
  · exact OpenMath.WOWII133.conjecture133_of_hasC4 G h hC
  · exact OpenMath.WOWII133L3.conjecture133_of_l_le_three G h (l_le_three_of_K4 hC hK)

end OpenMath.K4Reduction

#print axioms OpenMath.K4Reduction.l_le_three_of_K4
#print axioms OpenMath.K4Reduction.conjecture133_of_K4
