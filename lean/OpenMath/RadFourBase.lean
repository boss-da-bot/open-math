import OpenMath.EndTriP8

/-!
# Helpers for `RadFourP8` (case analysis with distance labels)
-/

namespace OpenMath.RadFourBase

open SimpleGraph OpenMath.Chung OpenMath.P5Free OpenMath.P6Free OpenMath.Girth5P8

variable {α : Type*} [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- A vertex at positive distance from `c` has a neighbour one step closer to `c`. -/
lemma exists_parent (hG : G.Connected) {c x : α} (h : 0 < G.dist c x) :
    ∃ y, G.Adj x y ∧ G.dist c y + 1 = G.dist c x := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x c
  cases p with
  | nil => simp at h
  | @cons _ y _ hadj q =>
    refine ⟨y, hadj, ?_⟩
    have h1 := SimpleGraph.dist_le q
    simp only [Walk.length_cons] at hp
    have h2 := hG.dist_triangle (u := c) (v := y) (w := x)
    rw [dist_eq_one_iff_adj.mpr hadj.symm] at h2
    rw [SimpleGraph.dist_comm (u := y)] at h1
    rw [SimpleGraph.dist_comm (u := x)] at hp
    omega

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma lip (hG : G.Connected) {u v : α} (h : G.Adj u v) (c : α) :
    G.dist c v ≤ G.dist c u + 1 ∧ G.dist c u ≤ G.dist c v + 1 :=
  ⟨dist_adj_le hG (c := c) h, dist_adj_le hG (c := c) h.symm⟩

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
lemma pos (hG : G.Connected) {c v : α} (h : c ≠ v) : 1 ≤ G.dist c v :=
  hG.pos_dist_of_ne h

omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- Triangle inequalities between two centres `a`, `b` and a vertex `v`. -/
lemma tri (hG : G.Connected) (a b v : α) :
    G.dist a v ≤ G.dist a b + G.dist b v ∧ G.dist a b ≤ G.dist a v + G.dist b v := by
  refine ⟨hG.dist_triangle, ?_⟩
  have := hG.dist_triangle (u := a) (v := v) (w := b)
  rw [SimpleGraph.dist_comm (u := v)] at this
  exact this

end OpenMath.RadFourBase
