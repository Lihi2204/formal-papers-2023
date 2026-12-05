module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minchan Kang, "Integral periodic orbits on
   affine spaces", arXiv:2310.07404 (v1), https://arxiv.org/abs/2310.07404v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2310_07404.AffineDynamics
public import Papers.arxiv_2310_07404.AffinePlaneBound
public import Papers.arxiv_2310_07404.BaseChangeConjugacy
public import Papers.arxiv_2310_07404.FakhruddinLocalAlgebra
public import Papers.arxiv_2310_07404.JacobianCongruence
public import Papers.arxiv_2310_07404.LocalGlobalPeriod
public import Papers.arxiv_2310_07404.MatrixLemma
public import Papers.arxiv_2310_07404.OrbitCotangent
public import Papers.arxiv_2310_07404.PrimeFactorBound
public import Papers.arxiv_2310_07404.TwoAdicPeriodBound
public import Papers.arxiv_2310_07404.TwoAdicPlaneExclusion

/-!
# Integral Periodic Orbits on Affine Spaces (`arXiv:2310.07404v1`)

Lean 4 formalization of Minchan Kang, *Integral periodic orbits on affine spaces*
(`arXiv:2310.07404v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Module overview

* `Papers.arxiv_2310_07404.MatrixLemma`: finite-field matrix order bound `g(A) ≤ q^N - 1`.
* `Papers.arxiv_2310_07404.FakhruddinLocalAlgebra`: Fakhruddin's rank bound for local
  `ℤ_p`-subalgebras of `(ℤ_p)^{p^n}` with trivial cyclic cotangent action.
* `Papers.arxiv_2310_07404.AffineDynamics`, `Papers.arxiv_2310_07404.BaseChangeConjugacy`,
  `Papers.arxiv_2310_07404.JacobianCongruence`: dynamical periodicity on `𝔸^N`, base change to
  `𝔽_p` and `ℤ_p`, translation conjugacy, Taylor congruences, and the `N = 1` bound `n ≤ 2`.
* `Papers.arxiv_2310_07404.LocalGlobalPeriod`: local-global period decomposition `n = m d p^e` and
  the effective uniform bound `C(N) = 2^N (2^N - 1) · 3^N (3^N - 1)`.
* `Papers.arxiv_2310_07404.OrbitCotangent`, `Papers.arxiv_2310_07404.TwoAdicPlaneExclusion`,
  `Papers.arxiv_2310_07404.TwoAdicPeriodBound`, `Papers.arxiv_2310_07404.PrimeFactorBound`,
  `Papers.arxiv_2310_07404.AffinePlaneBound`: `2`-adic orbit coordinate algebra, cotangent space
  intertwining, unconditional prime-factor divisibility across all `N ≥ 1`,
  unconditional affine plane bound `n ≤ 24`, and the `N = 1` cotangent
  order witness.
-/

@[expose] public section

namespace Papers.arxiv_2310_07404

end Papers.arxiv_2310_07404
