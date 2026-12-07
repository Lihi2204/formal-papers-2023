# Symmetric Stair Preconditioning of Linear Systems for Parallel Trajectory Optimization

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Xueyi Bu and Brian Plancher, *Symmetric Stair Preconditioning of Linear
Systems for Parallel Trajectory Optimization* (`arXiv:2309.06427v2`), in **Lean with standard axioms**
(`propext`, `Classical.choice`, `Quot.sound`) — no external axiomatized pillars or open-conjecture
hypotheses.

## Formalization Notes

All notes below apply to `arXiv:2309.06427v2` (updated 2024-03-03; compiled LaTeX source under
the source archive).

### 1. Printed Theorem 4.2 omits the nonzero-eigenvalue hypothesis (`\lambda \neq 0`)

- **Source location**: `tex/5_symstair.tex`, lines 58–61
  (Theorem 4.2 in Section 4, *The Symmetric Stair Preconditioner*, `main.tex` line 45).
- **Note**: Printed Theorem 4.2 states without restriction:
  > If $(\lambda, v = v_e + v_o)$ is an eigenpair of $\Psi_l^{-1} P_l$, then $(1-\lambda, v_o)$ and
  > $(1-\lambda, v_e)$ are eigenpairs of $\Phi_{sym}^{-1} S$.

  However, its proof (line 65) relies on the splitting decompositions (`eq:split_1` and
  `eq:split_2` in `tex/4_stair.tex`, lines 142–148), which explicitly assume `\lambda \neq 0`
  (and divide by `\lambda`). Whenever `(0, v)` is a type-1 zero eigenpair of `\Psi_l^{-1} P_l` (so
  `v = v_o ≠ 0` and `v_e = 0`), two conclusions fail simultaneously:
  1. `v_e = 0`, so `v_e` cannot be an eigenvector of `\Phi_{sym}^{-1} S` (eigenvectors must be
     nonzero);
  2. in general `\Phi_{sym}^{-1} S v_o ≠ (1 - 0) v_o = v_o` whenever `S` has nonzero off-diagonal
     blocks on `v_o`.
- **Lean counterexample**: `Papers/arxiv_2309_06427/Errata.lean` (`Papers.arxiv_2309_06427.thm42_zero_eigenvalue_counterexample`)
  constructs an explicit `3 × 3` (`n = 3`, `m = 1`) symmetric positive-definite tridiagonal matrix
  `S = erratumCounterexampleS` (diagonal blocks `1`, off-diagonal blocks `1/2`) and nonzero type-1
  null eigenvector `v = (1, 0, 1)^T`, and verifies in Lean that `S.PosDef`, `IsBlockTridiagonal S`,
  `IsEigenpair (stairLeftIter S) 0 v`, `evenBlockVec v = 0`, `oddBlockVec v = v`, and
  `\Phi_{sym}^{-1} S v_o = (1/2) v_o ≠ v_o`, so neither `(1 - 0, v_e)` nor `(1 - 0, v_o)` is an
  eigenpair of `\Phi_{sym}^{-1} S`.
- **Amended formalization**: `Papers/arxiv_2309_06427/SymStairSpectrum.lean` proves the corrected
  statements with the explicit assumption `\lambda \neq 0` (matching Theorem 3.4 and
  the paper's proof):
  - `Papers.arxiv_2309_06427.IsEigenpair.symStairPrecondInv_mul_even_of_stairLeftIter`
  - `Papers.arxiv_2309_06427.IsEigenpair.symStairPrecondInv_mul_odd_of_stairLeftIter`
  - `Papers.arxiv_2309_06427.IsEigenpair.symStairSplit_even_of_stairLeftIter`
  - `Papers.arxiv_2309_06427.IsEigenpair.symStairSplit_odd_of_stairLeftIter`
  - `Papers.arxiv_2309_06427.IsEigenpair.stairLeftIter_of_symStairSplit` (converse for `\lambda \neq 0`).

### 2. Theorem 4.3(3): `\Phi_{sym}^{-1} S` is not Euclidean-symmetric; PCG admissibility holds in the `S`-inner product

- **Source location**: `tex/5_symstair.tex`, lines 92 and 113
  (Theorem 4.3(3) in Section 4, *The Symmetric Stair Preconditioner*, `main.tex` line 45).
- **Note**: Printed Theorem 4.3(3) states that `\Phi_{sym}^{-1} S` is positive definite and
  `\lambda(\Phi_{sym}^{-1} S) \in (0, 1]`. Because `\Phi_{sym}^{-1}` and `S` do not commute in
  general, the product `\Phi_{sym}^{-1} S` is **not** Euclidean-symmetric
  (`(\Phi_{sym}^{-1} S)^T = S \Phi_{sym}^{-1} ≠ \Phi_{sym}^{-1} S`), hence not positive definite
  in the standard Euclidean sense, and its Euclidean Rayleigh quotient `v^T (\Phi_{sym}^{-1} S) v`
  can even be negative.
- **Lean counterexample**: `Papers/arxiv_2309_06427/Errata.lean`
  (`Papers.arxiv_2309_06427.thm43_nonsymmetric_non_posdef_counterexample`) verifies on the `3 × 3`
  symmetric positive-definite tridiagonal matrix `S = thm43CounterexampleS` (diagonal `(1, 10, 100)`,
  off-diagonals `(2, 20)`) and `v = (1, 0, 1)^T` that `S.PosDef`, `IsBlockTridiagonal S`,
  `¬ (symStairPrecondInv S * S).IsSymm`, `¬ (symStairPrecondInv S * S).PosDef`, and
  `v^T (\Phi_{sym}^{-1} S v) = -71/25 < 0`.
- **Mathematically accurate formalization**: As reflected by the similarity
  `S^{1/2} \Phi_{sym}^{-1} S^{1/2}` (`tex/5_symstair.tex`, line 109) and the symmetry requirement
  for PCG (`tex/3_bgrelated.tex`, line 78), PCG admissibility holds in the `S`-inner product (and
  in the symmetrically preconditioned operator `S^{1/2} \Phi_{sym}^{-1} S^{1/2}`).
  `Papers/arxiv_2309_06427/SymStairSpectrum.lean` proves:
  - `Papers.arxiv_2309_06427.posDef_symStairPrecondInv`: `\Phi_{sym}^{-1}` is symmetric positive
    definite;
  - `Papers.arxiv_2309_06427.posDef_sqrt_mul_symStairPrecondInv_mul_sqrt`:
    `S^{1/2} \Phi_{sym}^{-1} S^{1/2}` is symmetric positive definite;
  - `Papers.arxiv_2309_06427.symStairPrecondInv_pcg_admissible`: bundles both positive-definiteness
    properties together with `S`-inner-product positivity `0 < v^T S (\Phi_{sym}^{-1} S v)` for all
    `v ≠ 0`;
  - `Papers.arxiv_2309_06427.isReal_and_mem_Ioc_of_isEigenpair_symStairPrecondInv_mul` and
    `Papers.arxiv_2309_06427.mem_Ioc_of_real_isEigenpair_symStairPrecondInv_mul`: all eigenvalues of
    `\Phi_{sym}^{-1} S` are real and lie in `(0, 1]`.

### 3. Extremal eigenvalue chain (`eq:max`) and non-degeneracy hypotheses for strict condition-number improvement

- **Source location**: `tex/5_symstair.tex`, lines 99–103 and 118–125
  (`eq:max`, `eq:min`, and `eq:finalVals` in Section 4).
- **Note**:
  1. In `eq:max` (`tex/5_symstair.tex`, line 99), the printed chain writes
     `\lambda_{\max}(\Phi_{sym}^{-1} S) = 1 - \lambda_{\min}(\Psi^{-1} P)` instead of
     `1 - \lambda_{\min}(\Phi_{sym}^{-1} P)`. Whenever `0 < n` and `0 < m`, `0` is always an
     eigenvalue of `\Psi_l^{-1} P_l` (`zero_mem_spectrum_stairLeftIter`), so
     `1 - \lambda_{\min}(\Psi_l^{-1} P_l) = 1`, whereas `\Phi_{sym}^{-1} P = (I - D^{-1} S)^2`
     need not have `0` as an eigenvalue (for example, when `n = 2, m = 1` with diagonal `1` and
     off-diagonal `1/2`, `\Phi_{sym}^{-1} P = (1/4) I_2` and `\lambda_{\max}(\Phi_{sym}^{-1} S) = 3/4 < 1`).
     `Papers.arxiv_2309_06427.symStair_maxEigenvalue_chain_of_isEigenpair_stairLeftIter` proves the
     exact identity `\lambda_{\max}(\Phi_{sym}^{-1} S) = 1 - \lambda_{\min}(\Phi_{sym}^{-1} P) \le 1`
     and the remainder of the `eq:max` chain for any nonzero eigenpair `(\lambda, v)` of
     `\Psi_l^{-1} P_l`.
  2. For the strict spectral and condition-number improvements (`1 < \lambda_{\max}(\Phi_{add}^{-1} S)`,
     `\lambda_{\min}(\Phi_{add}^{-1} S) < \lambda_{\min}(\Phi_{sym}^{-1} S)`, and
     `\kappa_2(\Phi_{sym}^{-1} S) < \kappa_2(\Phi_{add}^{-1} S)`), the dimensions must be
     nontrivial (`0 < n`, `0 < m`) and `S` must not already be block diagonal
     (`S ≠ blockDiagPart S`): when `S = blockDiagPart S`, `\Phi_{sym}^{-1} S = \Phi_{add}^{-1} S = I`,
     `\Psi_l^{-1} P_l = 0` has no nonzero eigenvalue `\lambda^+`, and both condition numbers equal `1`.
     In `Papers/arxiv_2309_06427/SymStairComparison.lean`, `symStair_spectralCond_le_addStair` proves
     the weak inequality `\kappa_2(\Phi_{sym}^{-1} S) \le \kappa_2(\Phi_{add}^{-1} S)` for all
     `0 < n`, `0 < m`, while `symStair_minEigenvalue_chain_of_ne_blockDiagPart` and
     `symStair_lt_addStair_of_ne_blockDiagPart` explicitly require `S ≠ blockDiagPart S`.

## Source & Attribution

- **Title**: Symmetric Stair Preconditioning of Linear Systems for Parallel Trajectory Optimization
- **Authors**: Xueyi Bu, Brian Plancher
- **Copyright**: Copyright © 2023 Xueyi Bu and Brian Plancher (retained under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2309.06427](https://arxiv.org/abs/2309.06427) (`arXiv:2309.06427v2`,
  submitted 2023-09-12, updated 2024-03-03; no separate DOI or peer-reviewed journal reference supplied in source
  metadata; compiled LaTeX source at `main.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of
  Liability*) of CC BY 4.0
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)),
  the source material and this adaptation are provided as-is without warranties of any kind.
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv_2309_06427/`) is an
  AI-generated Lean 4 formalization adapted from the source preprint, translating the mathematical
  definitions, identities, and theorems into formally verified Lean 4 proofs (with the side
  conditions and PCG-admissibility clarifications documented in `## Formalization Notes`). No
  endorsement by or affiliation with the original authors, Columbia University, Barnard College, or
  the licensors is implied.

## Scope & Discrepancy Summary

All formalizable mathematical definitions, block-matrix identities, KKT Schur-complement reductions,
spectral characterizations, convergent-splitting theorems, and condition-number comparisons in the
compiled manuscript (`tex/3_bgrelated.tex`, `tex/4_stair.tex`, `tex/5_symstair.tex`, the `6 × 6`
block identities in `tex/6_results.tex`, and `tex/8_appendix.tex`) are formalized in Lean with
standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Empirical benchmarks in Section 5 excluded**: Section 5 (*Numerical Results*,
  `tex/6_results.tex`, lines 1–22 and figure inclusions
  `img/eigs4.png`, `img/cond2.png`, `img/pcg_iters2.png` guarded by `\iffigs` with image files
  not present in the source archive) presents empirical GPU timings, eigenvalue plots, and PCG
  iteration counts on pendulum, cart-pole, and Kuka LBR IIWA-14 benchmarks, which are empirical
  experiments outside the mathematical theorem formalization scope. The algebraic `6 × 6` block
  sparsity formulas (`eq:lz`–`eq:dpl`) placed in `tex/6_results.tex` and referenced
  by `tex/8_appendix.tex` are formalized in `Papers/arxiv_2309_06427/AppendixIdentities.lean`.
- **Printed Theorem 4.2 (`thm4.2`) repaired with `\lambda \neq 0`**: In Section 4
  (`tex/5_symstair.tex`, lines 58–61), printed Theorem 4.2 omits the hypothesis `\lambda \neq 0`. At
  `\lambda = 0`, type-1 null eigenvectors of `\Psi_l^{-1} P_l` yield a counterexample (formalized
  on a `3 × 3` symmetric positive-definite tridiagonal matrix in `Papers/arxiv_2309_06427/Errata.lean`
  and explained in `## Formalization Notes`). Adding `\lambda \neq 0` (matching the
  paper's own proof invocation of the splitting equations `eq:split_1`–`eq:split_2`) restores the
  full theorem and its converse in `Papers/arxiv_2309_06427/SymStairSpectrum.lean`.
- **Theorem 4.3(3) PCG admissibility formalized in the `S`-inner product**: In Section 4
  (`tex/5_symstair.tex`, lines 92 and 113), the paper informally calls `\Phi_{sym}^{-1} S` positive
  definite; because `\Phi_{sym}^{-1} S` is not Euclidean-symmetric in general (witnessed by
  `thm43_nonsymmetric_non_posdef_counterexample` in `Papers/arxiv_2309_06427/Errata.lean`),
  `Papers/arxiv_2309_06427/SymStairSpectrum.lean` proves the exact PCG-admissibility formulation
  (`PosDef (\Phi_{sym}^{-1})`, `PosDef (S^{1/2} \Phi_{sym}^{-1} S^{1/2})`, `S`-inner-product
  positivity `0 < v^T S \Phi_{sym}^{-1} S v`, and eigenvalues in `(0, 1]`).
- **Extremal eigenvalue chain (`eq:max`) and strict condition-number guards**: In `tex/5_symstair.tex`
  (lines 99–125), `SymStairComparison.lean` repairs the typo `1 - \lambda_{\min}(\Psi^{-1} P)` in
  `eq:max` to `1 - \lambda_{\min}(\Phi_{sym}^{-1} P)` (`symStair_maxEigenvalue_chain_of_isEigenpair_stairLeftIter`)
  and makes explicit the non-degeneracy hypotheses `0 < n`, `0 < m`, and `S ≠ blockDiagPart S` for
  strict spectral and condition-number improvement (`symStair_lt_addStair_of_ne_blockDiagPart`).

## Source-to-Module Mapping

| Manuscript Section (the source archive) | Lean 4 Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2 (`tex/3_bgrelated.tex`, `eq:dynamics`, `eq:cost`, `eq:schur`) | `TrajOpt.lean` | Discrete-time trajectory optimization cost/dynamics, KKT Schur complement equivalence and negative-definiteness (Footnote 1), block-tridiagonal trajectory Schur matrix `trajOptSchurMatrix`, small-timestep integrator invertibility, block-Jacobi splitting, Neumann series |
| Sections 3–4 (`tex/4_stair.tex`, `tex/5_symstair.tex`) | `Defs.lean` | `Matrix (Fin n × Fin m) (Fin n × Fin m) R` block operators, `IsBlockTridiagonal`, `symBlockTridiag`, `stairLeftMatrix`, `stairRightMatrix`, `addStairPrecondInv`, `symStairPrecondInv`, `stairAlternatingSign`, `evenBlockVec`, `oddBlockVec`, `IsEigenpair`, algebraic identities |
| Section 3 (`tex/4_stair.tex`, `eq:schur3x3`, `eq:stair`, `eq:stair_inv`), Section 4 (`tex/5_symstair.tex`), Section 5/Appendix (`tex/6_results.tex`, `tex/8_appendix.tex`, `eq:lz`–`eq:dpl`) | `AppendixIdentities.lean` | Explicit `3 × 3` stair splitting, stair inverse, and `\Phi_{sym}^{-1}` block formulas, plus explicit `6 × 6` sparsity formulas for `\Psi_l^{-1} P_l`, `\Psi_r^{-1} P_r`, `(\Psi_l^{-1} - D^{-1}) P_l`, `D^{-1} P_l`, and `(\Psi_l^{-1} - D^{-1}) \Psi_l` |
| Section 3 (`tex/4_stair.tex`, Lemmas 3.1–3.2, Subsection 3.1 zero-eigenvalue count, Theorems 3.3, 3.4, 3.5) | `StairSpectrum.lean` | Spectrum equality `spectrum_stairLeftIter_eq_stairRightIter`, nonzero eigenpair transport, kernel/rank/nullity formulas `finrank_ker_stairLeftIter` and `rank_stairLeftIter`, additive stair eigenpair lifts, positive definiteness of `\Phi_{add}^{-1}` and positive real spectrum |
| Section 4 (`tex/5_symstair.tex`, Theorems 4.2 and 4.3(3)) | `Errata.lean` | `3 × 3` SPD tridiagonal counterexamples `thm42_zero_eigenvalue_counterexample` (printed Theorem 4.2 at `\lambda = 0`) and `thm43_nonsymmetric_non_posdef_counterexample` (non-symmetry / non-Euclidean-posdef of `\Phi_{sym}^{-1} S`) |
| Section 4 (`tex/5_symstair.tex`, Theorems 4.1, repaired 4.2, 4.3) | `SymStairSpectrum.lean` | Block-Jacobi bridge `\Phi_{sym}^{-1} S = I - (I - D^{-1} S)^2`, zero-eigenvalue lift (`thm4.1`), repaired nonzero eigenpair doubling and converse (`thm4.2` with `\lambda \neq 0`), real spectrum `(0, 1]`, `\rho(\Phi_{sym}^{-1} P) < 1`, PCG admissibility (`thm4.3`) |
| Section 4 (`tex/5_symstair.tex`, `eq:max`, `eq:min`, `eq:finalVals`) | `SymStairComparison.lean` | Spectrum bounds `[0, 1)` and `(0, 9/8]`, full extremal eigenvalue inequalities (`eq:max` and `eq:min`), condition-number reduction `\kappa_2(\Phi_{sym}^{-1} S) \le \kappa_2(\Phi_{add}^{-1} S)` (strict when `S ≠ blockDiagPart S`), and `N = 2` trajectory witness `trajOpt_symStair_nonvacuity_witness` |
