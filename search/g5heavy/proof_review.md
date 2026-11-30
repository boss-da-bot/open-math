# Review log for proof.md and Lemma B

## Independent reviewer models: NOT RUN (2026-11-30 07:50 CET)
- claude CLI (~/.npm-global/bin/claude): "Not logged in. Please run /login".
- codex CLI (~/.npm-global/bin/codex): 401 Unauthorized (no credentials configured).
- Gemini: banned by the owner, not used.
No credentials were read, created or copied. A reviewer needs the owner to log in one of the CLIs, or a cloud
agent launched from outside this box. Prompt to give each reviewer, in a fresh context with only proof.md:
"You are a hostile referee. Find every error in proof.md, especially in Lemma B (a)-(c) and Corollary B'. For
each claimed proof step say CORRECT / WRONG / UNCLEAR with a counterexample if WRONG."

## Internal checks so far (not independent)
- Lemma B (a)-(c): brute-force test on random girth >= 5 graphs, 22,670 rooted k-vertex paths, 0 failures
  (general/check_lemmaB.py, lb_*.log).
- Proof of B re-derived once by the author; each girth argument names its C3/C4.
