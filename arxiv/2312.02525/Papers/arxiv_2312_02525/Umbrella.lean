module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ikuya Kaneko, "On a Finite Field Analogue of van der Corput Differencing", arXiv:2312.02525 (v1),
https://arxiv.org/abs/2312.02525. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2312_02525.Norms
public import Papers.arxiv_2312_02525.Differencing
public import Papers.arxiv_2312_02525.BilinearForm
public import Papers.arxiv_2312_02525.SingleStep
public import Papers.arxiv_2312_02525.Iteration
public import Papers.arxiv_2312_02525.MainTheorem
public import Papers.arxiv_2312_02525.ErrataAndWitnesses

/-!
# On a Finite Field Analogue of van der Corput Differencing (`arXiv:2312.02525v1`)

Complete Lean 4 formalization of Ikuya Kaneko, *"On a Finite Field Analogue of van der Corput
Differencing"* (`arXiv:2312.02525v1`), proved unconditionally under standard Lean axioms.

## Module Architecture

- `Papers.arxiv_2312_02525.Norms`: two-variable `c`-periodicity (`IsBiperiodic`), normalized
  dyadic `ℓ²` norm (`dyadicL2Norm`), and coprime-restricted (`coprimeRowNorm`) and unrestricted
  (`fullRowNorm`) row `(2, ∞)` norms modulo `c`.
- `Papers.arxiv_2312_02525.Differencing`: finite-field shift-correlation differencing operator
  `shiftCorr` (`Λ_ℓ K`), its `k`-fold tuple iteration `iterShiftCorr`, Parseval identity modulo
  `c`, and biperiodicity preservation.
- `Papers.arxiv_2312_02525.BilinearForm`: dyadic bilinear forms `dyadicBilinearForm`, diagonal and
  off-diagonal decompositions, Fouvry–Kowalski–Michel periodic Poisson summation bridges, and
  Poisson-smoothed trivial bounds.
- `Papers.arxiv_2312_02525.SingleStep`: smoothed second-moment Fourier dual bound and single-step
  finite-field van der Corput differencing inequalities.
- `Papers.arxiv_2312_02525.Iteration`: two-step and `k`-step iterated differencing inequalities.
- `Papers.arxiv_2312_02525.MainTheorem`: modulus-explicit (`main_theorem_coprime_exact`,
  `main_theorem_full_exact`) and asymptotic (`main_theorem_coprime`, `main_theorem_full`)
  versions of Theorem 1.1.
- `Papers.arxiv_2312_02525.ErrataAndWitnesses`: non-degenerate intended-domain witness on an
  additive character kernel and compiling counterexamples for the source discrepancies documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2312_02525

end Papers.arxiv_2312_02525

end
