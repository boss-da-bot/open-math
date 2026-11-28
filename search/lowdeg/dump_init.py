# Dump the gameH4 initial states (fixed version) for the C port: one line per state:
# k NU cen0..cen3 cap0..cap3 adj_0..adj_{k-1} lab_0_0..lab_{k-1}_3
import os, sys
import gameH4 as g
out = open(sys.argv[1], 'w'); c = 0
for s in g.initial_states():
    k = len(s.adj)
    out.write(" ".join(map(str, [k, g.NU, *s.cen, *s.cap, *s.adj, *[x for L in s.lab for x in L]])) + "\n"); c += 1
print(c)
