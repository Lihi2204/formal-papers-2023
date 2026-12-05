# Symmetric Stair Preconditioning of Linear Systems for Parallel Trajectory Optimization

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
- **Lean counterexample**: `Papers/arxiv-2309.06427/Errata.lean` (`Papers.«arxiv-2309.06427».thm42_zero_eigenvalue_counterexample`)
  constructs an explicit `3 × 3` (`n = 3`, `m = 1`) symmetric positive-definite tridiagonal matrix
  `S = erratumCounterexampleS` (diagonal blocks `1`, off-diagonal blocks `1/2`) and nonzero type-1
  null eigenvector `v = (1, 0, 1)^T`, and verifies in Lean that `S.PosDef`, `IsBlockTridiagonal S`,
  `IsEigenpair (stairLeftIter S) 0 v`, `evenBlockVec v = 0`, `oddBlockVec v = v`, and
  `\Phi_{sym}^{-1} S v_o = (1/2) v_o ≠ v_o`, so neither `(1 - 0, v_e)` nor `(1 - 0, v_o)` is an
  eigenpair of `\Phi_{sym}^{-1} S`.
- **Amended formalization**: `Papers/arxiv-2309.06427/SymStairSpectrum.lean` proves the corrected
  statements with the explicit assumption `\lambda \neq 0` (matching Theorem 3.4 and
  the paper's proof):
  - `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_even_of_stairLeftIter`
  - `Papers.«arxiv-2309.06427».IsEigenpair.symStairPrecondInv_mul_odd_of_stairLeftIter`
  - `Papers.«arxiv-2309.06427».IsEigenpair.symStairSplit_even_of_stairLeftIter`
  - `Papers.«arxiv-2309.06427».IsEigenpair.symStairSplit_odd_of_stairLeftIter`
  - `Papers.«arxiv-2309.06427».IsEigenpair.stairLeftIter_of_symStairSplit` (converse for `\lambda \neq 0`).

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
- **Modifications / Adaptation Notice**: This directory (`Papers/arxiv-2309.06427/` and
  `Papers/arxiv-2309.06427.lean`) is an AI-generated Lean 4 formalization adapted from the source
  preprint, translating the mathematical definitions, identities, and theorems into formally verified
  Lean 4 proofs (with the `\lambda \neq 0` side condition made explicit in Theorem 4.2 as documented
  in `## Formalization Notes`). No endorsement by or affiliation with the original
  authors, Columbia University, Barnard College, or the licensors is implied.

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
  by `tex/8_appendix.tex` are formalized in `Papers/arxiv-2309.06427/AppendixIdentities.lean`.
- **Printed Theorem 4.2 (`thm4.2`) repaired with `\lambda \neq 0`**: In Section 4
  (`tex/5_symstair.tex`, lines 58–61), printed Theorem 4.2 omits the hypothesis `\lambda \neq 0`. At
  `\lambda = 0`, type-1 null eigenvectors of `\Psi_l^{-1} P_l` yield a counterexample (formalized
  on a `3 × 3` symmetric positive-definite tridiagonal matrix in `Papers/arxiv-2309.06427/Errata.lean`
  and explained in `## Formalization Notes`). Adding `\lambda \neq 0` (matching the
  paper's own proof invocation of the splitting equations `eq:split_1`–`eq:split_2`) restores the
  full theorem and its converse in `Papers/arxiv-2309.06427/SymStairSpectrum.lean`.

## Source-to-Module Mapping

| Manuscript Section (the source archive) | Lean 4 Module | Key Formalized Content |
|:--- |:--- |:--- |
| Section 2 (`tex/3_bgrelated.tex`, `eq:dynamics`, `eq:cost`, `eq:schur`) | `TrajOpt.lean` | Discrete-time trajectory optimization cost/dynamics, KKT Schur complement equivalence and negative-definiteness (Footnote 1), block-tridiagonal trajectory Schur matrix `trajOptSchurMatrix`, small-timestep integrator invertibility, block-Jacobi splitting, Neumann series |
| Sections 3–4 (`tex/4_stair.tex`, `tex/5_symstair.tex`) | `Defs.lean` | `Matrix (Fin n × Fin m) (Fin n × Fin m) R` block operators, `IsBlockTridiagonal`, `symBlockTridiag`, `stairLeftMatrix`, `stairRightMatrix`, `addStairPrecondInv`, `symStairPrecondInv`, `stairAlternatingSign`, `evenBlockVec`, `oddBlockVec`, `IsEigenpair`, algebraic identities |
| Section 3 (`tex/4_stair.tex`, `eq:schur3x3`, `eq:stair`, `eq:stair_inv`), Section 4 (`tex/5_symstair.tex`), Section 5/Appendix (`tex/6_results.tex`, `tex/8_appendix.tex`, `eq:lz`–`eq:dpl`) | `AppendixIdentities.lean` | Explicit `3 × 3` stair splitting, stair inverse, and `\Phi_{sym}^{-1}` block formulas, plus explicit `6 × 6` sparsity formulas for `\Psi_l^{-1} P_l`, `\Psi_r^{-1} P_r`, `(\Psi_l^{-1} - D^{-1}) P_l`, `D^{-1} P_l`, and `(\Psi_l^{-1} - D^{-1}) \Psi_l` |
| Section 3 (`tex/4_stair.tex`, Lemmas 3.1–3.2, Subsection 3.1 zero-eigenvalue count, Theorems 3.3, 3.4, 3.5) | `StairSpectrum.lean` | Spectrum equality `spectrum_stairLeftIter_eq_stairRightIter`, nonzero eigenpair transport, kernel/rank/nullity formulas `finrank_ker_stairLeftIter` and `rank_stairLeftIter`, additive stair eigenpair lifts, positive definiteness of `\Phi_{add}^{-1}` and positive real spectrum |
| Section 4 (`tex/5_symstair.tex`, Theorem 4.2 `thm4.2`) | `Errata.lean` | `3 × 3` symmetric positive-definite tridiagonal witness `thm42_zero_eigenvalue_counterexample` refuting printed Theorem 4.2 at `\lambda = 0` |
| Section 4 (`tex/5_symstair.tex`, Theorems 4.1, repaired 4.2, 4.3) | `SymStairSpectrum.lean` | Block-Jacobi bridge `\Phi_{sym}^{-1} S = I - (I - D^{-1} S)^2`, zero-eigenvalue lift (`thm4.1`), repaired nonzero eigenpair doubling and converse (`thm4.2` with `\lambda \neq 0`), real spectrum `(0, 1]`, `\rho(\Phi_{sym}^{-1} P) < 1`, PCG admissibility (`thm4.3`) |
| Section 4 (`tex/5_symstair.tex`, `eq:max`, `eq:min`, `eq:finalVals`) | `SymStairComparison.lean` | Spectrum bounds `[0, 1)` and `(0, 9/8]`, full extremal eigenvalue inequalities (`eq:max` and `eq:min`), condition-number reduction `\kappa_2(\Phi_{sym}^{-1} S) \le \kappa_2(\Phi_{add}^{-1} S)` (strict when `S ≠ blockDiagPart S`), and `N = 2` trajectory witness `trajOpt_symStair_nonvacuity_witness` |
| Umbrella export | `../arxiv-2309.06427.lean` | Re-exports all seven modules |
