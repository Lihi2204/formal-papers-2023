module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huacheng Yu, Wei Zhan, "Randomized vs.
   Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions",
   arXiv:2306.15817, https://arxiv.org/abs/2306.15817. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_15817.Defs
public import Papers.arxiv_2306_15817.PromiseSampling
public import Papers.arxiv_2306_15817.DeterministicLower
public import Papers.arxiv_2306_15817.Separation
public import Papers.arxiv_2306_15817.PointerChasingCount
public import Papers.arxiv_2306_15817.PointerChasingLower
public import Papers.arxiv_2306_15817.PointerChasing
public import Papers.arxiv_2306_15817.ListCollision
public import Papers.arxiv_2306_15817.ParallelCollisionDefs
public import Papers.arxiv_2306_15817.ParallelCollision
public import Papers.arxiv_2306_15817.Collision
public import Papers.arxiv_2306_15817.NCollision

/-!
# Randomized vs. Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions

Complete Lean 4 formalization of Huacheng Yu and Wei Zhan, *"Randomized vs. Deterministic
Separation in Time-Space Tradeoffs of Multi-Output Functions"* (`arXiv:2306.15817`, 2023), verified
with zero `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module overview

* `Papers.arxiv_2306_15817.Defs`: all computational problems (`(n, p)`-NOE, Non-Occurring
  Elements, Open Problem `⋆`, 2-Step Pointer Chasing and its adaptive `O(log n)`-space `O(n)`-time
  algorithm, `(k, a)`-expanders, `(α, n, k)`-ExpanderMatching, Element Distinctness, Set Collision,
  List Distinctness, `k`-ListCollision, and relational `n`-Collision) and coordinate-decision to
  multi-output branching program conversion.
* `Papers.arxiv_2306_15817.PromiseSampling`: Lemma 3.1 (`lemma_promise`, one-way randomized
  linear streaming verification of the frequency-divisibility promise) and Lemma 3.2 (`lemma_noe`,
  one-way randomized coupon-collector sampling for Non-Occurring Elements).
* `Papers.arxiv_2306_15817.DeterministicLower`: Lemma 3.3 (`det_oblivious_lower_bound_npNOE`,
  Borodin–Cook deterministic oblivious lower bound `T² · S ≥ Ω̃(n³ / p)` for `(n, p)`-NOE).
* `Papers.arxiv_2306_15817.Separation`: Main Theorem 1.1 (`thm_main`), the `T² · S = Õ(n^(2.5))`
  vs. `T² · S = Ω̃(n^(2.5))` vs. `T² · S = Õ(n²)` prime-square separation
  (`thm_main_prime_sq_separation`), and non-vacuity witness (`thm_main_nonvacuity`).
* `Papers.arxiv_2306_15817.PointerChasingCount` &
  `Papers.arxiv_2306_15817.PointerChasingLower`: Proposition 4.1 (`prop_2pc`, Borodin–Cook
  randomized oblivious lower bound `T² · S ≥ Ω̃(n³)` for 2-Step Pointer Chasing).
* `Papers.arxiv_2306_15817.PointerChasing`: Theorem 4.1 (`thm_guv`, explicit
  Guruswami–Umans–Vadhan unbalanced `(k, 1)`-expanders), Algorithm 1, Theorem 4.2 (`thm_2pc`,
  deterministic oblivious reduction from `2-PC` to `(α, n, k)`-ExpanderMatching), separation
  barrier corollary (`thm_2pc_separation_barrier`), and witness (`thm_2pc_nonvacuity`).
* `Papers.arxiv_2306_15817.ListCollision`, `Papers.arxiv_2306_15817.ParallelCollisionDefs`,
  `Papers.arxiv_2306_15817.ParallelCollision`, `Papers.arxiv_2306_15817.Collision`, &
  `Papers.arxiv_2306_15817.NCollision`: Algorithms 2 and
  3, output-sensitive `k`-ListCollision reductions, Theorem 4.3 (`thm_ed`, `SetCollision` to
  `ElementDistinctness`), Theorem 4.4 (`thm_ld`, `n`-Collision to `ListDistinctness`), and
  non-vacuity witness (`thm_ed_ld_nonvacuity`).

## References

* Huacheng Yu and Wei Zhan, *Randomized vs. Deterministic Separation in Time-Space Tradeoffs of
  Multi-Output Functions*, `arXiv:2306.15817`, 2023.
-/

public section

namespace Papers.arxiv_2306_15817

end Papers.arxiv_2306_15817
