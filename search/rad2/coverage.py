# Which theorem covers each rad-2 family graph (paper proofs in search/rgplus):
# centre shortcut needs: girth >= 5, min degree >= 2, a vertex c with ecc(c) <= 2 and deg(c) >= D = ceil(avgdeg);
# then RG+(D) restricted to ecc(root) <= 2 gives G5 (path >= avgdeg + 2) and hence WOWII 133 (l = avgdeg here).
#   D <= 6: RG+(6) (rgplus6_proof.md);  D = 7: e2_rgplus7_proof.md;  D = 8: e2_rgplus8_proof.md.
import glob, math, networkx as nx
for f in sorted(glob.glob('t_*.txt')):
    L = open(f).read().split(); n, m = int(L[0]), int(L[1]); G = nx.Graph()
    G.add_edges_from((int(L[2 + 2 * i]), int(L[3 + 2 * i])) for i in range(m))
    avg = 2 * m / n; D = math.ceil(avg); ecc = nx.eccentricity(G)
    tri = sum(nx.triangles(G).values()) // 3
    cs = [c for c in G if ecc[c] <= 2 and G.degree(c) >= D]
    ok = nx.girth(G) >= 5 and min(d for _, d in G.degree()) >= 2 and cs
    thm = None
    if ok: thm = 'RG+(D), D <= 6' if D <= 6 else ('E2-RG+(7)' if D == 7 else ('E2-RG+(8)' if D == 8 else None))
    # double extension (double_extension.md): E2-RG+(8), 7 < avgdeg <= 9, deg(c) >= 8, neighbours of c of degree >= 9
    if not thm and 7 < avg <= 9 and nx.girth(G) >= 5:
        for c in G:
            if ecc[c] == 2 and G.degree(c) >= 8 and min(G.degree(z) for z in G[c]) >= 9:
                thm = 'E2-RG+(8) + double extension'; break
    print(f"{f:12s} n {n:3d} avgdeg {avg:.3f} D {D} rad {min(ecc.values())} girth {nx.girth(G)} triangles {tri} "
          f"good centres {len(cs)}  covered by: {thm or 'NOT COVERED'}")
