/-
# Simp attributes for quantum routing (`@[qroute_simps]`) and hybrid step evaluation (`@[hprog_simps]`)

Pre-indexed discrimination trees built once at import time so `qroute` and `hprog_simp` never
re-elaborate dozens of lemma names on every branch of a `cases` split.
-/
import Lean

/-- Pre-indexed simp set for `qroute` (`ACQuantum.Route`). -/
register_simp_attr qroute_simps

/-- Pre-indexed simp set for `hprog_simp` (`ACQuantum.Route`). -/
register_simp_attr hprog_simps
