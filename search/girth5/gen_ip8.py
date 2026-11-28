n=8
V=[f"v{i}" for i in range(n)]
E=[(i,i+1) for i in range(n-1)]
N=[(i,j) for i in range(n) for j in range(i+2,n)]
L=[]
L.append("omit [Fintype α] [DecidableEq α] [DecidableRel G.Adj] in")
L.append("/-- Eight vertices with the seven path edges and no other edges form an induced path. -/")
args=" ".join(f"(e{i}{j} : G.Adj v{i} v{j})" for i,j in E)+" "+" ".join(f"(n{i}{j} : ¬ G.Adj v{i} v{j})" for i,j in N)
L.append(f"lemma IP_eight {{{' '.join(V)} : α}} {args} :")
L.append(f"    IP G [{', '.join(V)}] := by")
for i,j in N:
    if j<=n-2: L.append(f"  have d{i}{j} : v{i} ≠ v{j} := fun h => n{i}{j+1} (by rw [h]; exact e{j}{j+1})")
    elif i>=1: L.append(f"  have d{i}{j} : v{i} ≠ v{j} := fun h => n{i-1}{j} (by rw [← h]; exact e{i-1}{i})")
    else: L.append(f"  have d{i}{j} : v{i} ≠ v{j} := fun h => n1{j} (by rw [← h]; exact e01.symm)")
for i,j in E: L.append(f"  have d{i}{j} : v{i} ≠ v{j} := e{i}{j}.ne")
for i,j in N: L.append(f"  have n{i}{j}' : ¬ G.Adj v{j} v{i} := fun h => n{i}{j} h.symm")
ds=", ".join(f"d{i}{j}" for i in range(n) for j in range(i+1,n))
L.append(f"  refine ⟨by simp [{ds}], ?_⟩")
L.append("  intro i j hi hj")
L.append("  simp only [List.length_cons, List.length_nil] at hi hj")
facts=[f"e{i}{j}" for i,j in E]+[f"e{i}{j}.symm" for i,j in E]+[f"n{i}{j}" for i,j in N]+[f"n{i}{j}'" for i,j in N]
L.append("  interval_cases i <;> interval_cases j <;>")
L.append(f"    simp [{', '.join(facts)}]")
open("ip8.lean","w").write("\n".join(L)+"\n")
