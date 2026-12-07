# Formalization of `arXiv:2304.14074v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, discrete spatial/temporal operators, linear and nonlinear Parareal methods, stability and Gander–Vandewalle convergence theorems, and repaired analytical results (Sections 2–3) of Gobinda Garai and Bankim C. Mandal, *"Linear and Nonlinear Parareal Methods for the Cahn-Hilliard Equation"* (`arXiv:2304.14074v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`, with zero additional axioms or external axiom pillars).

## Formalization Notes

Statement discrepancies identified while formalizing Gobinda Garai and Bankim C. Mandal, *"Linear and Nonlinear Parareal Methods for the Cahn-Hilliard Equation"* (`arXiv:2304.14074v1`, submitted 2023-04-27; `Parareal_for_CH.tex`). Every item below documents a discrepancy in the compiled `arXiv:2304.14074v1` source along with its formal Lean counterexample on genuine multi-node discrete carriers and amended statement, proved under standard Lean axioms.

### Summary of Statement Discrepancies

1. **Missing discrete Laplacian `D_h` in Eq. (2.5)** (`Parareal_for_CH.tex`, Section 2.1, line 113).
2. **Omitted `\varepsilon^2` factor in Eq. (3.19)** (`Parareal_for_CH.tex`, Section 3, line 515).
3. **Missing `1 \le m` hypothesis in Lemma 3.18** (`Parareal_for_CH.tex`, Section 3, lines 525–532).
4. **First-order $O(\Delta T)$ vs. quadratic $O(\Delta T^2)$ LTE, stability, and convergence in `NPA-I`** (Lemma 3.14, Theorem 3.15, and Theorem 3.16, `Parareal_for_CH.tex:430–504`).
5. **First-order $O(\Delta T)$ vs. quadratic $O(\Delta T^2)$ LTE, stability, and convergence in `NPA-II`, and non-nonexpansiveness of the unlinearized coarse scheme** (Lemma 3.19, Theorem 3.20, and Theorem 3.21, `Parareal_for_CH.tex:533–556`).
6. **Binomial product indices and finite-step sweep count in Remark item 4** (`Parareal_for_CH.tex`, Section 3, lines 564–566).

---

### Detailed Notes, Counterexamples, and Repairs

#### 1. Missing `D_h` Factor on `+ 2 Δt u_j^{n+1}` in Eq. (2.5)

- **Source location**: `Parareal_for_CH.tex` (`arXiv:2304.14074v1`), Section 2.1, lines 112–114 (Eq. (2.5)).
- **Printed equation**:
  $$u_j^{n+1} - u_j^n = \Delta t D_h (u_j^n)^3 - 3\Delta t D_h u_j^n - \epsilon^2\Delta t D_h^2 u_j^{n+1} + 2\Delta t u_j^{n+1}.$$
- **Note**: For the Cahn–Hilliard convex-concave splitting $F(u) = (u^2 + \frac{1}{4}) + (\frac{u^4}{4} - \frac{3u^2}{2})$ under $\partial_t u = \Delta(\delta \mathcal{E}/\delta u)$, the implicit contribution from $2u$ carries a spatial Laplacian factor $D_h$, i.e., $+ 2\Delta t D_h u_j^{n+1}$. Without $D_h$, the literal left-hand-side matrix $(1 - 2\Delta t) I + \varepsilon^2 \Delta t D_h^2$ (`unlinApprox3LitMat`) can have nontrivial kernel and fail to be invertible, and away-from-interface linearization $(u_j^n)^3 \approx u_j^n$ does not match Eqs. (3.4a)–(3.4b) (`Parareal_for_CH.tex:154–158`, `(I - 2\Delta t D_h + \varepsilon^2 \Delta t D_h^2)^{-1}(I - 2\Delta t D_h)`).
- **Lean counterexamples**: `Papers.arxiv_2304_14074.not_isUnit_unlinApprox3LitMat_fin2` (`¬ IsUnit (unlinApprox3LitMat 4 1 (4 / 7) (1 / 2))` on the `Nx = 4`, `2 × 2` tridiagonal grid with `h = 1`, `Δt = 4 / 7 > 0`, `ε = 1 / 2 ∈ (0, 1)`) and `Papers.arxiv_2304_14074.not_isUnit_unlinApprox3LitMat` (`Nx = 3`, `h = 1`, `Δt = 1`, `ε = 1 / 2`) in [DiscreteCahnHilliard.lean](Papers/arxiv_2304_14074/DiscreteCahnHilliard.lean).
- **Amended formalization**: `unlinApprox3Step`, `unlinApprox3Step_spec`, and `unlinApprox3Step_linearized` in [DiscreteCahnHilliard.lean](Papers/arxiv_2304_14074/DiscreteCahnHilliard.lean) formalize the corrected IMEX step with `+ 2 Δt D_h u^{n+1}`, whose system matrix `polyDenomMatrix Nx h Δt ε 2` is invertible for all `0 ≤ Δt` (`isUnit_polyDenomMatrix`) and reduces to `coarseAmplification Nx h Δt ε 2` (`P_2`) when `entryCube u = u`.

#### 2. Omitted `\varepsilon^2` Factor in Eq. (3.19)

- **Source location**: `Parareal_for_CH.tex` (`arXiv:2304.14074v1`), Section 3, lines 514–516 (Eq. (3.19)).
- **Printed equation**:
  $$\mathcal{G}(T_{n+1}, T_n, U) = \left[(I + \Delta T D_h^2 - 3\Delta T D_h)^{-1}(I - 3\Delta T D_h)\right]^m U.$$
- **Note**: When substituting $\diag(Y_m^2) \approx I$ into the Newton iteration Eq. (3.18) (`Parareal_for_CH.tex:510–512`), the coefficient $\epsilon^2$ on $\Delta T D_h^2$ is dropped in Eq. (3.19). The literal printed operator `coOpNpa2Lit Nx h ΔT m` (`npaIICoarseOpLit`) corresponds to setting $\varepsilon = 1$ in `coOpNpa2 Nx h ΔT ε m = P_3^m` (`npaIICoarseOp`), differs from `P_3^m` whenever $\varepsilon \in (0, 1)$, and violates the `‖P_3‖`-Lipschitz bound of Lemma 3.18 (`Parareal_for_CH.tex:525–532`) when $\varepsilon > 1$.
- **Lean counterexamples**: `coOpNpa2Lit_ne_coOpNpa2_fin2` (`coOpNpa2Lit 4 1 1 1 ≠ coOpNpa2 4 1 1 (1 / 4) 1` at `Nx = 4`, `h = 1`, `ΔT = 1`, `ε = 1 / 4`, `m = 1`) and `npaIICoarseOpLit_not_lipschitz_P3_fin2` (counterexample to `‖npaIICoarseOpLit 4 1 1 1 u₁ - npaIICoarseOpLit 4 1 1 1 u₂‖ ≤ ‖coarseAmplification 4 1 1 2 3‖ * ‖u₁ - u₂‖` at `ε = 2 > 0`) in [NonlinearPararealCounterexamples.lean](Papers/arxiv_2304_14074/NonlinearPararealCounterexamples.lean), alongside `coOpNpa2Lit_eq_coOpNpa2_one` ([DiscreteCahnHilliard.lean](Papers/arxiv_2304_14074/DiscreteCahnHilliard.lean)) and `npaIICoarseOpLit_eq_npaIICoarseOp_one` ([NonlinearPararealDefs.lean](Papers/arxiv_2304_14074/NonlinearPararealDefs.lean)).
- **Amended formalization**: Both the literal printed operator (`npaIICoarseOpLit`, `npaIIGrowthLit`, `npaIILipschitzLit`, `npaII_lit_stability_repaired`, `npaII_lit_not_quadratic_lte`) and the $\varepsilon^2$-retaining operator `P_3^m` (`npaIICoarseOp`, `npaIIGrowth`, `npaIILipschitz`) are formalized.

#### 3. Missing `1 \le m` Hypothesis in Lemma 3.18

- **Source location**: `Parareal_for_CH.tex` (`arXiv:2304.14074v1`), Section 3, lines 525–532 (Lemma 3.18).
- **Printed statement**: Claims $\|\mathcal{G}(U_1) - \mathcal{G}(U_2)\| \le \|P_3\|\,\|U_1 - U_2\|$ for the $m$-step operator `P_3^m` without constraining $m \ge 1$ ("for some Newton iteration $m$").
- **Note**: Whereas Lemma 3.17 (`Parareal_for_CH.tex:518–524`, $\|P_3^m U\| \le \|U\|$) holds for every $m \in \mathbb{N}$ including $m = 0$, at $m = 0$ the operator $P_3^0 = I$ has norm $1$, while $\|P_3\| < 1$ (`l2_opNorm_coarseAmplification_lt_one`) whenever `3 ≤ Nx`, `h ≠ 0`, `0 < ΔT`, and `0 < ε`. Thus `‖P_3^0 u₁ - P_3^0 u₂‖ ≤ ‖P_3‖ * ‖u₁ - u₂‖` fails for every nonzero $u_1 - u_2$.
- **Lean counterexample**: `Papers.arxiv_2304_14074.npaII_lip_m_zero_false` (for all `3 ≤ Nx`, `h ≠ 0`, `0 < ΔT`, `0 < ε`) in [NonlinearPararealDefs.lean](Papers/arxiv_2304_14074/NonlinearPararealDefs.lean).
- **Amended formalization**: `npaIILipschitz`, `npaIILipschitzLit`, `npaIIGrowth_strict`, `npaII_convergence_repaired`, and `npaII_convergence_of_lte_bound` explicitly assume `1 ≤ m` (while `npaIIGrowth` and `npaIIGrowthLit` hold for all `m : ℕ`).

#### 4. `NPA-I` LTE, Stability, and Convergence (`O(ΔT)` vs. `O(ΔT²)`)

- **Source location**: `Parareal_for_CH.tex` (`arXiv:2304.14074v1`), Section 3, lines 430–504 (Lemma 3.14, Theorem 3.15, and Theorem 3.16).
- **Printed statements**: Lemma 3.14 asserts $\mathcal{F}(U) - \mathcal{G}(U) = c_2(U)\Delta T^2 + c_3(U)\Delta T^3 + \cdots$ between the nonlinear Eyre fine propagator Eq. (2.3) (`Parareal_for_CH.tex:104–106`) and the linearized coarse propagator `P_1` (Eq. (3.3b), `Parareal_for_CH.tex:149`); Theorem 3.15 and Theorem 3.16 use that expansion to conclude uniform $O(\Delta T^2)$ stability and $O(\Delta T^2)$ Gander–Vandewalle contraction.
- **Note**: In `NPA-I`, $\mathcal{G}$ replaces the nonlinear cubic step `(u^{n+1})^3` by the linear approximation `P_1`, which introduces an $O(\Delta T)$ local error whenever $u^{\circ 3} \ne u$ (even on smooth states). Consequently, $\mathcal{F}(u) - \mathcal{G}(u)$ is only $O(\Delta T)$ in general, not $O(\Delta T^2)$, and the $\Delta T$-uniform $O(\Delta T^2)$ bounds in Theorem 3.15 and Theorem 3.16 do not hold uniformly in $\Delta T$ on the discrete system. Additionally, Eq. (3.16) (`Parareal_for_CH.tex:497–499`) writes $e^{k+1} = C_1 \Delta T^2 \mathbb{T}(\beta) e^k$ with equality in place of componentwise inequality $\le$.
- **Lean counterexamples** (on the multi-node `Nx = 4`, `2 × 2` tridiagonal grid with `h = 1`, `ε = 1 / 4`, for every `1 ≤ J` including `2 ≤ J`, in [NonlinearPararealCounterexamples.lean](Papers/arxiv_2304_14074/NonlinearPararealCounterexamples.lean)):
  - `npaI_not_quadratic_lte`: no $C \ge 0$ satisfies $\|F u - P_1 u\| \le C \Delta T^2 \|u\|$ uniformly for $0 < \Delta T \le 1/8$.
  - `npaI_not_uniform_quadratic_stab`: refutes the $\Delta T$-uniform $O(\Delta T^2)$ stability inequality at $n = 0$, $k = 0$.
  - `npaI_not_uniform_quadratic_conv`: refutes the $\Delta T$-uniform $O(\Delta T^2)$ Gander–Vandewalle contraction inequality at $N = 2$, $k = 0$.
- **Amended formalization**:
  - Uniform-in-$(\Delta T, J)$ discrete $H^{-1}$ energy estimates give `npaI_lte_order_one` (`‖F u - G u‖ ≤ C * ΔT * (‖u‖^3 + ‖u‖)` for $0 < \Delta T \le h^2 / 8$, $1 \le J$) in [NonlinearPararealLTE.lean](Papers/arxiv_2304_14074/NonlinearPararealLTE.lean).
  - Fixed-$\Delta T$ stability (`npaI_stability_repaired`), uniform-in-$(\Delta T, J)$ first-order stability on bounded trajectories (`npaI_stability_order_one_of_bounded`), fixed-$\Delta T$ Gander–Vandewalle contraction (`npaI_convergence_repaired`), exact finite-step termination (`npaI_finite_step_convergence`), and conditional $O(\Delta T^2)$ bounds under an explicit quadratic-defect hypothesis (`npaI_stability_of_lte_bound`, `npaI_convergence_of_lte_bound`) are proved in [NonlinearPararealConvergence.lean](Papers/arxiv_2304_14074/NonlinearPararealConvergence.lean).

#### 5. `NPA-II` Linearized vs. Unlinearized Coarse Propagator (`O(ΔT)` vs. `O(ΔT²)` and Nonexpansiveness)

- **Source location**: `Parareal_for_CH.tex` (`arXiv:2304.14074v1`), Section 3, lines 533–556 (Lemma 3.19, Theorem 3.20, and Theorem 3.21).
- **Printed statements**: Lemma 3.19 asserts $\mathcal{F}(U) - \mathcal{G}(U) = O(\Delta T^2)$ when both $\mathcal{F}$ and $\mathcal{G}$ are generated by Eq. (2.3) (`Parareal_for_CH.tex:104–106`); Theorem 3.20 (Stability of `NPA-II`) and Theorem 3.21 then claim $O(\Delta T^2)$ stability and $O(\Delta T^2)$ convergence with $\beta = \|P_3\|$ from Lemma 3.18 (`Parareal_for_CH.tex:525–532`, which applies to the Newton-linearized operator `P_3^m` in Eq. (3.19)).
- **Note**: The proof conflates two distinct coarse propagators:
  1. For the Newton-linearized coarse propagators `npaIICoarseOp` (`P_3^m`) and `npaIICoarseOpLit` used in Lemma 3.17 and Lemma 3.18 (`Parareal_for_CH.tex:518–532`), the LTE difference against the nonlinear fine solver is only $O(\Delta T)$, not $O(\Delta T^2)$, and the $\Delta T$-uniform $O(\Delta T^2)$ stability and contraction statements fail.
  2. For the unlinearized nonlinear coarse scheme `npaIIPureCoarseOp` (`nonlinApprox1Step` with step $\Delta T$), the LTE difference against the nonlinear fine solver truly is $O(\Delta T^2)$, **however** `npaIIPureCoarseOp` is not globally nonexpansive ($\|G u - G v\| \le \|u - v\|$), so the contraction/nonexpansiveness assumptions ($\|G u\| \le \|u\|$ and Lipschitz constant $\beta = \|P_3\| < 1$) do not hold globally for `npaIIPureCoarseOp`.
- **Lean counterexamples** (on the multi-node `Nx = 4`, `2 × 2` tridiagonal grid with `h = 1`, `ε = 1 / 4`, for every `1 ≤ J` including `2 ≤ J`, in [NonlinearPararealCounterexamples.lean](Papers/arxiv_2304_14074/NonlinearPararealCounterexamples.lean)):
  - `npaII_not_quadratic_lte`, `npaII_lit_not_quadratic_lte`: refutations of $O(\Delta T^2)$ LTE for `npaIICoarseOp` and `npaIICoarseOpLit`.
  - `not_npaIIPureCoarseOp_nonexpansive`: explicit violation of `‖npaIIPureCoarseOp u - npaIIPureCoarseOp v‖ ≤ ‖u - v‖` at `Nx = 4`, `h = 1`, `ΔT = 1 / 32`, `ε = 1 / 4`.
  - `npaII_not_uniform_quadratic_stab`, `npaII_not_uniform_quadratic_conv`: refutations of $\Delta T$-uniform $O(\Delta T^2)$ stability and Gander–Vandewalle contraction for `npaIICoarseOp`.
- **Amended formalization**:
  - `npaII_pure_lte_quadratic` proves the genuine uniform $O(\Delta T^2)$ bound `‖F u - npaIIPureCoarseOp u‖ ≤ C * ΔT^2 * (‖u‖^5 + ‖u‖)` for `0 < ΔT ≤ h^2 / 8` and `1 ≤ J`.
  - `npaII_lte_order_one` proves the uniform $O(\Delta T)$ LTE bound for `npaIICoarseOp`; `npaII_stability_repaired`, `npaII_lit_stability_repaired`, `npaII_stability_order_one_of_bounded`, `npaII_convergence_repaired` (`1 ≤ m`), `npaII_finite_step_convergence`, and conditional $O(\Delta T^2)$ theorems `npaII_stability_of_lte_bound` and `npaII_convergence_of_lte_bound` complete the `NPA-II` theory.

#### 6. Binomial Product Formula and Finite-Step Sweep Count in Remark Item 4

- **Source location**: `Parareal_for_CH.tex` (`arXiv:2304.14074v1`), Section 3, lines 564–566 (Remark item 4).
- **Printed statement**:
  $$\binom{N-1}{k+1} = \frac{1}{(k+1)!}\prod_{j=0}^{k-1}(N-j),$$
  concluding convergence in at most $N + 1$ iterations.
- **Note**:
  1. For $1 \le N$, the falling-factorial expansion of $\binom{N-1}{k+1}$ has $k + 1$ factors starting from $N - 1$, namely $\frac{1}{(k+1)!}\prod_{j=0}^{k}(N - 1 - j)$, whereas the printed product has only $k$ factors and shifts the numerator indices by $+1$.
  2. When $k + 1 = N$ (i.e., after $N$ Parareal correction sweeps, corresponding to sweep index $k = N$ in zero-indexed iteration `U_n^k`), $\binom{N-1}{k+1} = \binom{N-1}{N} = 0$, and exact finite-step termination already holds for all slices $n \le N$ at sweep $k = N$ (not $N + 1$).
- **Lean counterexample & repaired formalization**:
  - `not_remark4_binomial_formula` ([NonlinearPararealCounterexamples.lean](Papers/arxiv_2304_14074/NonlinearPararealCounterexamples.lean)) shows at `N = 3`, `k = 1` that `((Nat.choose (3 - 1) (1 + 1) : ℕ) : ℝ) = 1 ≠ 3 / 2 = ((Nat.factorial 2 : ℕ) : ℝ)⁻¹ * ∏ j ∈ Finset.range 1, (3 - j)`.
  - `choose_pred_eq_prod` (`1 ≤ N`), `choose_pred_eq_zero_of_le` (`N ≤ k + 1`), `npaI_finite_step_convergence`, `npaII_finite_step_convergence` ([NonlinearPararealConvergence.lean](Papers/arxiv_2304_14074/NonlinearPararealConvergence.lean)), and `paIError_eq_zero_of_le` / `paIIError_eq_zero_of_le` / `paIIIError_eq_zero_of_le` ([LinearParareal.lean](Papers/arxiv_2304_14074/LinearParareal.lean)) formalize the corrected identity and exact $N$-step termination.

## Source & Attribution

- **Title**: *Linear and Nonlinear Parareal Methods for the Cahn-Hilliard Equation*
- **Author(s)**: Gobinda Garai, Bankim C. Mandal
- **Copyright**: Copyright © 2023 Gobinda Garai, Bankim C. Mandal (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2304.14074 (`arXiv:2304.14074v1`, submitted 2023-04-27); arXiv math.NA (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Map

- **Shared Upstream Infrastructure**:
  - `PaperLib.NumericalAnalysis.FiniteDifference.DirichletLaplacian`: 1D Dirichlet Laplacian `Matrix.dirichletLaplacian1D`, tridiagonal matrix `Matrix.poissonTridiag`, eigenvalues `Matrix.poissonTridiagEig`, discrete sine transform matrix `Matrix.dstOneMatrix`, positive definiteness, and spectral diagonalization.
  - `TauCeti.Analysis.Matrix.EuclideanLin`: `Matrix.toEuclideanLin` and Euclidean operator-norm spectral identities on `EuclideanSpace ℝ (Fin n)`.
  - `PaperLib.NumericalAnalysis.TimeIntegration.Parareal` & `PaperLib.NumericalAnalysis.LinearAlgebra.BlockBidiagonal`: general sequential rollout `seqTraj`, Parareal sweep `pararealStep` / `pararealIter`, exact finite-step convergence `pararealIter_seqTraj_eq_seqTraj_of_le`, and lower-bidiagonal matrices `Matrix.blockBidiagNeg` / `Matrix.blockBidiagPosInv` with two-sided inverses.
  - `PaperLib.NumericalAnalysis.TimeIntegration.PararealContraction`: Parareal error sequence (`NumericalAnalysis.Parareal.pararealError`), constant-subdiagonal specialization of `Matrix.blockBidiagNeg` / `Matrix.blockBidiagPosInv`, strictly lower-triangular Toeplitz matrix powers and $\ell^\infty$ norm bounds (`strictLowerToeplitz`), finite-step error vanishing, growth stability, and Gander–Vandewalle contraction bounds.
- **Paper Modules (`Papers.arxiv_2304_14074`)**:
  - [DiscreteCahnHilliard.lean](Papers/arxiv_2304_14074/DiscreteCahnHilliard.lean): discrete 1D Dirichlet Laplacian `D_h`, spectral diagonalization, amplification factors `g_i` and matrices `P_i`, `P_{J_i}`, unlinearized/repaired IMEX schemes Eq. (2.4) (`Parareal_for_CH.tex:108–110`) and Eq. (2.5) (`Parareal_for_CH.tex:112–114`), existence/uniqueness and global Lipschitz continuity of the nonlinear Eyre scheme Eq. (2.3) (`Parareal_for_CH.tex:104–106`), and Newton-linearized `NPA-II` coarse matrices `coOpNpa2` and `coOpNpa2Lit`.
  - [LinearParareal.lean](Papers/arxiv_2304_14074/LinearParareal.lean): auxiliary amplification and Toeplitz lemmas (Lemmas 3.1–3.5, `Parareal_for_CH.tex:187–292`), linear Parareal methods `PA-I`, `PA-II`, `PA-III`, Theorems 3.6–3.11 (`Parareal_for_CH.tex:296–410`), finite-step error vanishing, and intended-domain witness `paI_intended_domain_witness`.
  - [NonlinearPararealDefs.lean](Papers/arxiv_2304_14074/NonlinearPararealDefs.lean): `NPA-I` and `NPA-II` propagators, nonlinear residual Eq. (3.17) (`Parareal_for_CH.tex:506–508`), Newton iteration Eq. (3.18) (`Parareal_for_CH.tex:510–512`), linearized and unlinearized coarse operators, and coarse growth/Lipschitz lemmas (Lemmas 3.12, 3.13, 3.17, 3.18, `Parareal_for_CH.tex:413–532`, plus `npaII_lip_m_zero_false`).
  - [NonlinearPararealLTE.lean](Papers/arxiv_2304_14074/NonlinearPararealLTE.lean): discrete $H^{-1}$ energy estimates for the nonlinear Eyre fine propagator and repaired uniform $O(\Delta T)$ LTE difference bounds (`npaI_lte_order_one`, `npaII_lte_order_one`).
  - [NonlinearPararealConvergence.lean](Papers/arxiv_2304_14074/NonlinearPararealConvergence.lean): quadratic $O(\Delta T^2)$ LTE difference bound for the unlinearized coarse step (`npaII_pure_lte_quadratic`), repaired fixed-$\Delta T$, bounded-trajectory $O(\Delta T)$, and conditional $O(\Delta T^2)$ stability/convergence theorems for `NPA-I` and `NPA-II`, finite-step termination, and corrected Remark item 4 binomial identities (`choose_pred_eq_prod`, `choose_pred_eq_zero_of_le`).
  - [NonlinearPararealCounterexamples.lean](Papers/arxiv_2304_14074/NonlinearPararealCounterexamples.lean): explicit multi-node `Nx = 4` (`2 × 2` tridiagonal, `h = 1`) counterexamples for all `1 ≤ J` (including `2 ≤ J`) refuting uniform $O(\Delta T^2)$ LTE/stability/convergence for the linearized coarse operators, giving a counterexample to `‖P_3‖`-Lipschitzness of `coOpNpa2Lit`, and giving a counterexample to global nonexpansiveness of `npaIIPureCoarseOp`, together with `not_remark4_binomial_formula` and the multi-mode witness `npaI_npaII_fin2_witness`.
  - `## Formalization Notes`: detailed documentation of six mathematical and notational discrepancies discovered during formalization, with exact Lean counterexamples and amended formulations.

## Source Correspondence

All compiled mathematical statements from `Parareal_for_CH.tex` (`arXiv:2304.14074v1`, lines 1–705 up to `\end{document}`) are formalized as follows:

| Source reference | Content | Lean declaration(s) |
|:--- |:--- |:--- |
| Section 2.1, Eq. (2.3) (`Parareal_for_CH.tex:104–106`) | Nonlinear Eyre scheme | `exists_unique_nonlinApprox1Step`, `nonlinApprox1Step`, `nonlinApprox1Step_spec`, `nonlinApprox1Step_lipschitz`, `nonlinApprox1FineOp` |
| Section 2.1, Eq. (2.4) (`Parareal_for_CH.tex:108–110`) | First linear-splitting IMEX step | `unlinApprox2Mat`, `isUnit_unlinApprox2Mat`, `unlinApprox2Step`, `unlinApprox2Step_spec` |
| Section 2.1, Eq. (2.5) (`Parareal_for_CH.tex:112–114`) | Second linear-splitting IMEX step (repaired & literal singularity) | `unlinApprox3Step`, `unlinApprox3Step_spec`, `unlinApprox3Step_linearized`, `unlinApprox3LitMat`, `not_isUnit_unlinApprox3LitMat`, `not_isUnit_unlinApprox3LitMat_fin2` |
| Section 3, Eq. (3.2) & Eqs. (3.3a)–(3.4b) (`Parareal_for_CH.tex:132–166`) | Discrete Laplacian `D_h`, eigenvalues, `P_i`, `P_{J_i}` | `discreteLaplacian`, `laplacianEig`, `polyDenomMatrix`, `coarseAmplification`, `fineAmplification` |
| Section 3, Lemma 3.1 (`Parareal_for_CH.tex:187–202`) | Amplification factors `g_i(y) ∈ (0, 1)` | `contra_lemma` |
| Section 3, Lemma 3.2 (`Parareal_for_CH.tex:213–221`) | Contraction differences `\|(g_i(y/J))^J - g_k(y)\| < 1` | `contra_lemma2`, `abs_gFun_div_pow_sub_lt_one`, `abs_gFun_step_pow_sub_lt_one` |
| Section 3, Lemma 3.3 (`Parareal_for_CH.tex:226–246`) | Inverse of lower bidiagonal shift matrix | `mat_inv` |
| Section 3, Lemma 3.4 (`Parareal_for_CH.tex:267–284`) | Entrywise formula for Toeplitz powers | `mat_power`, `mat_power_firstCol` |
| Section 3, Lemma 3.5 (`Parareal_for_CH.tex:288–292`) | Infinity operator-norm bound for `T_N(β)^k` | `mat_row_sum`, `mat_norm` |
| Section 3, Theorem 3.6 (`Parareal_for_CH.tex:296–298`) | Stability of `PA-I` | `thm1_paI_stability` |
| Section 3, Theorem 3.7 (`Parareal_for_CH.tex:315–317`) | Convergence of `PA-I` & finite-step vanishing | `thm2_paI_convergence`, `paIError_eq_zero_of_le` |
| Section 3, Theorem 3.8 (`Parareal_for_CH.tex:386–388`) | Stability of `PA-II` | `thm3_paII_stability` |
| Section 3, Theorem 3.9 (`Parareal_for_CH.tex:392–394`) | Convergence of `PA-II` & finite-step vanishing | `thm4_paII_convergence`, `paIIError_eq_zero_of_le` |
| Section 3, Theorem 3.10 (`Parareal_for_CH.tex:399–401`) | Stability of `PA-III` | `thm5_paIII_stability` |
| Section 3, Theorem 3.11 (`Parareal_for_CH.tex:405–407`) | Convergence of `PA-III` & finite-step vanishing | `thm6_paIII_convergence`, `paIIIError_eq_zero_of_le` |
| Section 3, Lemma 3.12 (`Parareal_for_CH.tex:413–416`) | Coarse growth bound for `NPA-I` | `npaIGrowth`, `npaIGrowth_strict` |
| Section 3, Lemma 3.13 (`Parareal_for_CH.tex:421–426`) | Coarse Lipschitz bound for `NPA-I` | `npaILipschitz` |
| Section 3, Lemma 3.14 (`Parareal_for_CH.tex:430–435`) | LTE difference for `NPA-I` (repaired $O(\Delta T)$ & refutation) | `npaI_lte_order_one`, `npaI_not_quadratic_lte` |
| Section 3, Theorem 3.15 (`Parareal_for_CH.tex:449–452`) | Stability of `NPA-I` (repaired, conditional & refutation) | `npaI_stability_repaired`, `npaI_stability_order_one_of_bounded`, `npaI_stability_of_lte_bound`, `npaI_not_uniform_quadratic_stab` |
| Section 3, Theorem 3.16 (`Parareal_for_CH.tex:467–471`) | Convergence of `NPA-I` (repaired, conditional & refutation) | `npaI_convergence_repaired`, `npaI_convergence_of_lte_bound`, `npaI_finite_step_convergence`, `npaI_not_uniform_quadratic_conv` |
| Section 3, Eqs. (3.17)–(3.19) (`Parareal_for_CH.tex:506–516`) | Nonlinear residual, Newton iteration, `NPA-II` coarse operator | `npaIINonlinearRes`, `npaIINonlinearRes_eq_zero_iff`, `npaIINewtonMat`, `npaIINewtonStep`, `npaIINewtonStep_spec`, `npaIINewtonStep_fixed_point_iff`, `npaIICoarseOp`, `npaIICoarseOpLit`, `coOpNpa2Lit_ne_coOpNpa2_fin2` |
| Section 3, Lemma 3.17 (`Parareal_for_CH.tex:518–521`) | Coarse growth bound for `NPA-II` | `npaIIGrowth`, `npaIIGrowth_strict`, `npaIIGrowthLit` |
| Section 3, Lemma 3.18 (`Parareal_for_CH.tex:525–530`) | Coarse Lipschitz bound for `NPA-II` (`1 ≤ m`, `m = 0` & literal `ε > 1` refutations) | `npaIILipschitz`, `npaIILipschitzLit`, `npaII_lip_m_zero_false`, `npaIICoarseOpLit_not_lipschitz_P3_fin2` |
| Section 3, Lemma 3.19 (`Parareal_for_CH.tex:533–538`) | LTE difference for `NPA-II` (pure $O(\Delta T^2)$, linearized $O(\Delta T)$ & refutations) | `npaII_pure_lte_quadratic`, `npaII_lte_order_one`, `npaII_not_quadratic_lte`, `npaII_lit_not_quadratic_lte`, `not_npaIIPureCoarseOp_nonexpansive` |
| Section 3, Theorem 3.20 (`Parareal_for_CH.tex:542–545`) | Stability of `NPA-II` (repaired, conditional & refutation) | `npaII_stability_repaired`, `npaII_lit_stability_repaired`, `npaII_stability_order_one_of_bounded`, `npaII_stability_of_lte_bound`, `npaII_not_uniform_quadratic_stab` |
| Section 3, Theorem 3.21 (`Parareal_for_CH.tex:549–553`) | Convergence of `NPA-II` (repaired, conditional & refutation) | `npaII_convergence_repaired`, `npaII_convergence_of_lte_bound`, `npaII_finite_step_convergence`, `npaII_not_uniform_quadratic_conv` |
| Section 3, Remark item 4 (`Parareal_for_CH.tex:564–566`) | Binomial coefficient identity and finite-step sweep bound | `choose_pred_eq_prod`, `choose_pred_eq_zero_of_le`, `not_remark4_binomial_formula` |

## Formalization Scope Notes

- **Notation in Lemma 3.2 (`g_i(y/J)` vs fine step `\Delta t = \Delta T / J`)**: In Lemma 3.2 (`Parareal_for_CH.tex:213–224`), the paper writes `g_i(y/J)` where the amplification eigenvalue of the fine solver `P_{J_i}` uses step size `\Delta t = \Delta T / J` in `(1 + i \Delta t y) / (1 + i \Delta t y + \epsilon^2 \Delta t y^2)` (which differs from evaluating `g_i` at `y/J` because `y^2` scales quadratically in `y`). Both forms satisfy the strict `(0, 1)` difference bound and are formalized explicitly: `contra_lemma2` and `abs_gFun_div_pow_sub_lt_one` formalize the literal `g_i(y/J)` statement, while `abs_gFun_step_pow_sub_lt_one` formalizes the `\Delta t = \Delta T / J` bound used to establish `‖P_{J_i} - P_k‖ < 1` in Theorem 3.7, Theorem 3.9, and Theorem 3.11 (`Parareal_for_CH.tex:315–410`).
- **Expository remarks and numerical plots**: Remark items 1–3 (`Parareal_for_CH.tex:559–563`, qualitative remarks on semi-discrete and 2D/3D extensions) and Section 4 (`Parareal_for_CH.tex:568–690`, including the empirical plot subsections `numerics_{paI,paII,paIII,npaI,npaII}.tex` and the numerical experiments using the Neumann–Neumann domain decomposition solver Eqs. (4.1)–(4.2), `Parareal_for_CH.tex:582–663`) present empirical simulations and qualitative remarks without formal theorems or proofs.
- **Discrepancies and repairs**: Six statement discrepancies discovered between the printed source and the formalized 1D discrete operators are documented with explicit Lean counterexamples and amended formulations in `## Formalization Notes`.
