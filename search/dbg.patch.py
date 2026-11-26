s=open('wow.c').read()
s=s.replace('    int forest=maxsize(isforest);','    int forest=maxsize(isforest);\n    if(getenv("DBG")){ printf("%d %d %d %d %d %d %d\\n",forest,maxsize(isbip),maxsize(istree),pathcover(),kappa(),residue(),hampath()); continue; }')
open('wowdbg.c','w').write(s)
