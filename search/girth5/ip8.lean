omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in
/-- Eight vertices with the seven path edges and no other edges form an induced path. -/
lemma IP_eight {v0 v1 v2 v3 v4 v5 v6 v7 : α} (e01 : G.Adj v0 v1) (e12 : G.Adj v1 v2) (e23 : G.Adj v2 v3) (e34 : G.Adj v3 v4) (e45 : G.Adj v4 v5) (e56 : G.Adj v5 v6) (e67 : G.Adj v6 v7) (n02 : ¬ G.Adj v0 v2) (n03 : ¬ G.Adj v0 v3) (n04 : ¬ G.Adj v0 v4) (n05 : ¬ G.Adj v0 v5) (n06 : ¬ G.Adj v0 v6) (n07 : ¬ G.Adj v0 v7) (n13 : ¬ G.Adj v1 v3) (n14 : ¬ G.Adj v1 v4) (n15 : ¬ G.Adj v1 v5) (n16 : ¬ G.Adj v1 v6) (n17 : ¬ G.Adj v1 v7) (n24 : ¬ G.Adj v2 v4) (n25 : ¬ G.Adj v2 v5) (n26 : ¬ G.Adj v2 v6) (n27 : ¬ G.Adj v2 v7) (n35 : ¬ G.Adj v3 v5) (n36 : ¬ G.Adj v3 v6) (n37 : ¬ G.Adj v3 v7) (n46 : ¬ G.Adj v4 v6) (n47 : ¬ G.Adj v4 v7) (n57 : ¬ G.Adj v5 v7) :
    IP G [v0, v1, v2, v3, v4, v5, v6, v7] := by
  have d02 : v0 ≠ v2 := fun h => n03 (by rw [h]; exact e23)
  have d03 : v0 ≠ v3 := fun h => n04 (by rw [h]; exact e34)
  have d04 : v0 ≠ v4 := fun h => n05 (by rw [h]; exact e45)
  have d05 : v0 ≠ v5 := fun h => n06 (by rw [h]; exact e56)
  have d06 : v0 ≠ v6 := fun h => n07 (by rw [h]; exact e67)
  have d07 : v0 ≠ v7 := fun h => n17 (by rw [← h]; exact e01.symm)
  have d13 : v1 ≠ v3 := fun h => n14 (by rw [h]; exact e34)
  have d14 : v1 ≠ v4 := fun h => n15 (by rw [h]; exact e45)
  have d15 : v1 ≠ v5 := fun h => n16 (by rw [h]; exact e56)
  have d16 : v1 ≠ v6 := fun h => n17 (by rw [h]; exact e67)
  have d17 : v1 ≠ v7 := fun h => n07 (by rw [← h]; exact e01)
  have d24 : v2 ≠ v4 := fun h => n25 (by rw [h]; exact e45)
  have d25 : v2 ≠ v5 := fun h => n26 (by rw [h]; exact e56)
  have d26 : v2 ≠ v6 := fun h => n27 (by rw [h]; exact e67)
  have d27 : v2 ≠ v7 := fun h => n17 (by rw [← h]; exact e12)
  have d35 : v3 ≠ v5 := fun h => n36 (by rw [h]; exact e56)
  have d36 : v3 ≠ v6 := fun h => n37 (by rw [h]; exact e67)
  have d37 : v3 ≠ v7 := fun h => n27 (by rw [← h]; exact e23)
  have d46 : v4 ≠ v6 := fun h => n47 (by rw [h]; exact e67)
  have d47 : v4 ≠ v7 := fun h => n37 (by rw [← h]; exact e34)
  have d57 : v5 ≠ v7 := fun h => n47 (by rw [← h]; exact e45)
  have d01 : v0 ≠ v1 := e01.ne
  have d12 : v1 ≠ v2 := e12.ne
  have d23 : v2 ≠ v3 := e23.ne
  have d34 : v3 ≠ v4 := e34.ne
  have d45 : v4 ≠ v5 := e45.ne
  have d56 : v5 ≠ v6 := e56.ne
  have d67 : v6 ≠ v7 := e67.ne
  have n02' : ¬ G.Adj v2 v0 := fun h => n02 h.symm
  have n03' : ¬ G.Adj v3 v0 := fun h => n03 h.symm
  have n04' : ¬ G.Adj v4 v0 := fun h => n04 h.symm
  have n05' : ¬ G.Adj v5 v0 := fun h => n05 h.symm
  have n06' : ¬ G.Adj v6 v0 := fun h => n06 h.symm
  have n07' : ¬ G.Adj v7 v0 := fun h => n07 h.symm
  have n13' : ¬ G.Adj v3 v1 := fun h => n13 h.symm
  have n14' : ¬ G.Adj v4 v1 := fun h => n14 h.symm
  have n15' : ¬ G.Adj v5 v1 := fun h => n15 h.symm
  have n16' : ¬ G.Adj v6 v1 := fun h => n16 h.symm
  have n17' : ¬ G.Adj v7 v1 := fun h => n17 h.symm
  have n24' : ¬ G.Adj v4 v2 := fun h => n24 h.symm
  have n25' : ¬ G.Adj v5 v2 := fun h => n25 h.symm
  have n26' : ¬ G.Adj v6 v2 := fun h => n26 h.symm
  have n27' : ¬ G.Adj v7 v2 := fun h => n27 h.symm
  have n35' : ¬ G.Adj v5 v3 := fun h => n35 h.symm
  have n36' : ¬ G.Adj v6 v3 := fun h => n36 h.symm
  have n37' : ¬ G.Adj v7 v3 := fun h => n37 h.symm
  have n46' : ¬ G.Adj v6 v4 := fun h => n46 h.symm
  have n47' : ¬ G.Adj v7 v4 := fun h => n47 h.symm
  have n57' : ¬ G.Adj v7 v5 := fun h => n57 h.symm
  refine ⟨by simp [d01, d02, d03, d04, d05, d06, d07, d12, d13, d14, d15, d16, d17, d23, d24, d25, d26, d27, d34, d35, d36, d37, d45, d46, d47, d56, d57, d67], ?_⟩
  intro i j hi hj
  simp only [List.length_cons, List.length_nil] at hi hj
  interval_cases i <;> interval_cases j <;>
    simp [e01, e12, e23, e34, e45, e56, e67, e01.symm, e12.symm, e23.symm, e34.symm, e45.symm, e56.symm, e67.symm, n02, n03, n04, n05, n06, n07, n13, n14, n15, n16, n17, n24, n25, n26, n27, n35, n36, n37, n46, n47, n57, n02', n03', n04', n05', n06', n07', n13', n14', n15', n16', n17', n24', n25', n26', n27', n35', n36', n37', n46', n47', n57']
