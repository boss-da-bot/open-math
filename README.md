# open-math

Attempts at open problems from google-deepmind/formal-conjectures, done on the Grok Bot box.
See NOTES.md. Lean files are in `lean/OpenMath/`. They import upstream formal-conjectures @ 9097e2f90e66.
Brute-force search code is in `search/`.

Reproduce:
```
git clone https://github.com/google-deepmind/formal-conjectures fc && cd fc && git checkout 9097e2f90e66
lake exe cache get
lake build FormalConjectures.WrittenOnTheWallII.GraphConjecture84 FormalConjectures.WrittenOnTheWallII.GraphConjecture133
mkdir -p OpenMath && cp ../lean/OpenMath/*.lean OpenMath/
lake env lean OpenMath/WOWII84.lean && lake env lean OpenMath/WOWII133.lean
```
