# pipeline test for e2k9/cert.sh: rooted 4-path h p w u forced, LH = 4 => UNSAT (trivially true; tests the plumbing)
LP, LH = 99, 4
SLOTMIN = 5
UBALL = 2
PARENTS = True
KMAX = 4
LABELLED = ['h', 'p', 'w', 'u']
EDGES = [('h', 'p'), ('p', 'w'), ('w', 'u')]
MINDEG = {'u': 3}
LAYERS = {'h': 0, 'p': 1, 'w': 2, 'u': 2}
SLOTDEPTH = {}
