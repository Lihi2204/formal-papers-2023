module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathanael Bosch, Philipp Hennig, Filip
   Tronarp, "Probabilistic Exponential Integrators", arXiv:2305.14978,
   https://arxiv.org/abs/2305.14978v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import PaperLib.NumericalAnalysis.Quadrature.GaussLegendreLobatto
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import Papers.arxiv_2305_14978.GaussMarkovFilter

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.Analysis.Matrix.Normed

/-!
# Integrated Ornstein–Uhlenbeck Priors, $\varphi$-Function Transitions, and `EKL` Linearization

Complete formalization in Lean with standard axioms of the probabilistic exponential integrator
prior, transition structure, quadrature covariance square-root, and `EKL` linearization in Bosch,
Hennig, and Tronarp (*Probabilistic Exponential Integrators*, `arXiv:2305.14978v2`): semilinear
vector fields, entrywise matrix $\varphi$-integrals and their exact bridge to
`NumericalAnalysis.phiSeries`, variation-of-constants $\varphi$-series expansions, the $q$-times
integrated Ornstein–Uhlenbeck process (IOUP) and exact linear-ODE mean characterization, the block
transition matrix decomposition into integrated Wiener blocks and $\varphi$-functions together with
Van Loan's integral representation, quadrature-QR process-noise covariance square-roots on scaled
Gauss–Legendre nodes, and the `EKL` probabilistic exponential integrator step and filter recursion.

## Main declarations

- `Papers.arxiv_2305_14978.semilinearField`, `Papers.arxiv_2305_14978.phiIntegral`,
  `Papers.arxiv_2305_14978.phiIntegral_eq_phiSeries`,
  `Papers.arxiv_2305_14978.mul_phiSeries_succ_real`,
  `Papers.arxiv_2305_14978.hasDerivAt_pow_smul_phiSeries_succ`,
  `Papers.arxiv_2305_14978.integral_pow_smul_phiSeries`,
  `Papers.arxiv_2305_14978.semilinear_variation_of_constants_poly`,
  `Papers.arxiv_2305_14978.semilinear_variation_of_constants_phiSeries_tsum`,
  `Papers.arxiv_2305_14978.semilinear_variation_of_constants_phiIntegral_tsum`: semilinear ODE
  vector field $L y + N(y, t)$, entrywise $\varphi_k$ integral and power-series bridge, real matrix
  recurrence, derivative/integral laws for $\tau^j \varphi_j(\tau L)$, and finite/infinite
  variation-of-constants expansions.
- `Papers.arxiv_2305_14978.ioupDrift`, `Papers.arxiv_2305_14978.ioupDiffusion`,
  `Papers.arxiv_2305_14978.ioupSplitEquiv`,
  `Papers.arxiv_2305_14978.ioupDrift_succ_reindex_eq_fromBlocks`,
  `Papers.arxiv_2305_14978.ioupJetLift`,
  `Papers.arxiv_2305_14978.ltiTransition_ioupDrift_mulVec_ioupJetLift`,
  `Papers.arxiv_2305_14978.ioupMeanZero`,
  `Papers.arxiv_2305_14978.ioupMeanZero_solves_linear_ode_iff`: $q$-times integrated
  Ornstein–Uhlenbeck system matrices, block decomposition, linear-ODE jet lift, exponential
  intertwining, and full `iff` characterization of exact linear-ODE mean trajectories.
- `Papers.arxiv_2305_14978.extractBlock_ioupDrift_pow`,
  `Papers.arxiv_2305_14978.extractBlock_ltiTransition_ioupDrift_lt_lt`,
  `Papers.arxiv_2305_14978.extractBlock_ltiTransition_ioupDrift_lt_last`,
  `Papers.arxiv_2305_14978.extractBlock_ltiTransition_ioupDrift_last_lt`,
  `Papers.arxiv_2305_14978.extractBlock_ltiTransition_ioupDrift_last_last`,
  `Papers.arxiv_2305_14978.ioupPhi12`,
  `Papers.arxiv_2305_14978.ltiTransition_ioupDrift_succ_eq_fromBlocks`,
  `Papers.arxiv_2305_14978.ltiTransition_ioupDrift_eq_fromBlocks`,
  `Papers.arxiv_2305_14978.ioupPhi12_block_eq_vanLoan_integral`,
  `Papers.arxiv_2305_14978.ioupPhi12_eq_vanLoan_matrix_integral`: closed-form block structure of
  the IOUP transition matrix $\Phi(h)$ in terms of `iwpDrift` and $\varphi$-functions, plus Van
  Loan's blockwise and matrix-level upper-right integral representations.
- `Papers.arxiv_2305_14978.quadCovSummand`, `Papers.arxiv_2305_14978.quadCovApprox`,
  `Papers.arxiv_2305_14978.quadCovSqrtSummand`,
  `Papers.arxiv_2305_14978.quadCovStackedFactor`,
  `Papers.arxiv_2305_14978.isCovSqrt_quadCovApprox_of_qr`,
  `Papers.arxiv_2305_14978.exists_quadCovApprox_qr_sqrt`,
  `Papers.arxiv_2305_14978.gaussLegendreScaledNodes`,
  `Papers.arxiv_2305_14978.gaussLegendreScaledWeights`,
  `Papers.arxiv_2305_14978.exists_ioup_gaussLegendre_qr_sqrt`: quadrature-QR covariance
  square-root factorization and $q$-node Gauss–Legendre instantiation on $[0, h]$.
- `Papers.arxiv_2305_14978.eklJacobian`, `Papers.arxiv_2305_14978.peiObsMatrix`,
  `Papers.arxiv_2305_14978.peiStep`, `Papers.arxiv_2305_14978.peiFilterRun`,
  `Papers.arxiv_2305_14978.peiEklStep`, `Papers.arxiv_2305_14978.peiEklFilterRun`,
  `Papers.arxiv_2305_14978.exists_peiEkl_step_witness`: `EKL` Jacobian approximation $F_y = L$,
  probabilistic exponential integrator step and filter run, and non-degenerate intended-domain
  step witness.

## Source correspondence

- `paper.tex` (`arXiv:2305.14978v2`):
  - `\label{sec:method}`, `\label{eq:phi-functions}`:
    `semilinearField`, `phiIntegral`, `phiIntegral_eq_phiSeries`,
    `semilinear_variation_of_constants_poly`,
    `semilinear_variation_of_constants_phiSeries_tsum`,
    `semilinear_variation_of_constants_phiIntegral_tsum`.
  - `\label{eq:ioup-matrices}`, `\label{eq:ltisde:mean}`:
    `ioupDrift`, `ioupDiffusion`, `ioupJetLift`, `ltiTransition_ioupDrift_mulVec_ioupJetLift`,
    `ioupMeanZero`, `ioupMeanZero_ioupJetLift`, `hasDerivAt_ioupMeanZero_ioupJetLift`,
    `ioupMeanZero_solves_linear_ode_iff`.
  - `\label{prop:transition-matrix-structure}`, `\label{eq:ioup-transition-matrix}`:
    `extractBlock_ltiTransition_ioupDrift_lt_lt`,
    `extractBlock_ltiTransition_ioupDrift_lt_last`,
    `extractBlock_ltiTransition_ioupDrift_last_lt`,
    `extractBlock_ltiTransition_ioupDrift_last_last`, `ioupPhi12`,
    `ltiTransition_ioupDrift_succ_eq_fromBlocks`, `ltiTransition_ioupDrift_eq_fromBlocks`.
  - `\label{sec:quadrature-trick}`: `quadCovSummand`, `quadCovApprox`, `quadCovSqrtSummand`,
    `quadCovStackedFactor`, `isCovSqrt_quadCovApprox_of_qr`, `exists_quadCovApprox_qr_sqrt`,
    `gaussLegendreScaledNodes`, `gaussLegendreScaledWeights`,
    `exists_ioup_gaussLegendre_qr_sqrt`.
  - `\label{sec:expint:linearization}`: `eklJacobian`, `peiObsMatrix`, `peiStep`, `peiFilterRun`,
    `peiEklStep`, `peiEklFilterRun`, `exists_peiEkl_step_witness`.
- `appendix.tex` (`arXiv:2305.14978v2`):
  - `\label{proof:prop:transition-matrix-structure}`, `\label{eq:Aioup-block-structure}`:
    `ioupSplitEquiv`, `ioupDrift_succ_reindex_eq_fromBlocks`, `ioupPhi12_block_eq_vanLoan_integral`,
    `ioupPhi12_eq_vanLoan_matrix_integral`, `mul_phiSeries_succ_real`,
    `hasDerivAt_pow_smul_phiSeries_succ`, `integral_pow_smul_phiSeries`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory NormedSpace
open scoped Matrix Topology

namespace Papers.arxiv_2305_14978

/-! ### 1. Semilinear Vector Fields, $\varphi$-Integrals, Recurrence, and Duhamel Series -/

section SemilinearAndPhi

section SemilinearField

variable {ι : Type*} [Fintype ι]

/-- Semilinear ODE right-hand side $f(y, t) = L y + N(y, t)$ splitting a known linear rate matrix
$L$ from the nonlinear remainder $N$. -/
def semilinearField (L : Matrix ι ι ℝ) (N : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) : ι → ℝ :=
  L *ᵥ y + N y t

/-- Definitional unfolding of `semilinearField`. -/
theorem semilinearField_def (L : Matrix ι ι ℝ) (N : (ι → ℝ) → ℝ → (ι → ℝ)) (y : ι → ℝ) (t : ℝ) :
    semilinearField L N y t = L *ᵥ y + N y t := rfl

@[simp, grind =]
theorem semilinearField_apply (L : Matrix ι ι ℝ) (N : (ι → ℝ) → ℝ → (ι → ℝ))
    (y : ι → ℝ) (t : ℝ) (i : ι) :
    semilinearField L N y t i = (L *ᵥ y) i + N y t i := rfl

end SemilinearField

section PhiIntegralAndRecurrence

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Entrywise matrix $\varphi$-integral representation: $\varphi_0(Z) = \exp(Z)$ and, for $k \ge 1$,
$\varphi_k(Z)_{i, j} = \int_0^1 \frac{\tau^{k-1}}{(k-1)!} \exp((1 - \tau) Z)_{i, j}\, d\tau$. -/
noncomputable def phiIntegral (k : ℕ) (Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  if k = 0 then NormedSpace.exp Z
  else Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..1,
    (τ ^ (k - 1) / ((k - 1).factorial : ℝ)) * NormedSpace.exp ((1 - τ) • Z) i j

/-- Definitional unfolding of `phiIntegral`. -/
theorem phiIntegral_def (k : ℕ) (Z : Matrix ι ι ℝ) :
    phiIntegral k Z = if k = 0 then NormedSpace.exp Z
      else Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..1,
        (τ ^ (k - 1) / ((k - 1).factorial : ℝ)) * NormedSpace.exp ((1 - τ) • Z) i j := rfl

/-- At index $k = 0$, `phiIntegral 0 Z` equals the matrix exponential $\exp(Z)$. -/
@[simp, grind =]
theorem phiIntegral_zero (Z : Matrix ι ι ℝ) : phiIntegral 0 Z = NormedSpace.exp Z := rfl

/-- For $k + 1 \ge 1$, `phiIntegral (k + 1) Z` is given entrywise by the integral
$\int_0^1 \frac{\tau^k}{k!} \exp((1 - \tau) Z)_{i, j}\, d\tau$. -/
theorem phiIntegral_succ (k : ℕ) (Z : Matrix ι ι ℝ) :
    phiIntegral (k + 1) Z = Matrix.of fun i j ↦ ∫ τ in (0 : ℝ)..1,
      (τ ^ k / (k.factorial : ℝ)) * NormedSpace.exp ((1 - τ) • Z) i j := by
  simp [phiIntegral_def]

/-- Exact agreement between the entrywise integral `phiIntegral k Z` and the entire power series
`NumericalAnalysis.phiSeries k Z` for all $k \in \mathbb{N}$ and
$Z \in \mathbb{R}^{\iota \times \iota}$. -/
theorem phiIntegral_eq_phiSeries (k : ℕ) (Z : Matrix ι ι ℝ) :
    phiIntegral k Z = NumericalAnalysis.phiSeries k Z := by
  cases k with
  | zero => rw [phiIntegral_zero, NumericalAnalysis.matrix_phiSeries_zero]
  | succ k =>
    ext i j
    have hvec := congr_fun
      (NumericalAnalysis.matrix_phiSeries_succ_mulVec_eq_integral k Z (Pi.single j 1)) i
    simp only [Matrix.mulVec_single_one, Matrix.col_apply] at hvec
    rw [phiIntegral_succ, Matrix.of_apply, hvec]
    let eval_i : (ι → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj i
    have hint : IntervalIntegrable (fun τ : ℝ ↦ (τ ^ k / (k.factorial : ℝ)) •
        (fun l ↦ NormedSpace.exp ((1 - τ) • Z) l j)) volume 0 1 := by
      open scoped Matrix.Norms.Operator in
      have hexp : Continuous fun τ : ℝ ↦ NormedSpace.exp ((1 - τ) • Z) :=
        (differentiable_exp_smul_const ℝ Z).continuous.comp (continuous_const.sub continuous_id)
      exact (((continuous_pow k).div_const _).smul
        (continuous_pi fun l ↦ hexp.matrix_elem l j)).intervalIntegrable 0 1
    exact eval_i.intervalIntegral_comp_comm hint

/-- Real-scalar left matrix $\varphi$-recurrence:
$Z \varphi_{j+1}(Z) = \varphi_j(Z) - (j!)^{-1} I$. -/
theorem mul_phiSeries_succ_real (j : ℕ) (Z : Matrix ι ι ℝ) :
    Z * NumericalAnalysis.phiSeries (j + 1) Z =
      NumericalAnalysis.phiSeries j Z - ((j.factorial : ℝ)⁻¹) • (1 : Matrix ι ι ℝ) := by
  rw [NumericalAnalysis.matrix_mul_phiSeries_succ]
  exact congr_arg _ (inv_natCast_smul_eq ℝ ℚ j.factorial (1 : Matrix ι ι ℝ)).symm

/-- Real-scalar right matrix $\varphi$-recurrence:
$\varphi_{j+1}(Z) Z = \varphi_j(Z) - (j!)^{-1} I$. -/
theorem phiSeries_succ_mul_real (j : ℕ) (Z : Matrix ι ι ℝ) :
    NumericalAnalysis.phiSeries (j + 1) Z * Z =
      NumericalAnalysis.phiSeries j Z - ((j.factorial : ℝ)⁻¹) • (1 : Matrix ι ι ℝ) := by
  rw [NumericalAnalysis.matrix_phiSeries_succ_mul]
  exact congr_arg _ (inv_natCast_smul_eq ℝ ℚ j.factorial (1 : Matrix ι ι ℝ)).symm

/-- First-order left recurrence $Z \varphi_1(Z) = \exp(Z) - I$. -/
theorem mul_phiSeries_one (Z : Matrix ι ι ℝ) :
    Z * NumericalAnalysis.phiSeries 1 Z = NormedSpace.exp Z - 1 := by
  simpa using mul_phiSeries_succ_real 0 Z

/-- First-order right recurrence $\varphi_1(Z) Z = \exp(Z) - I$. -/
theorem phiSeries_one_mul (Z : Matrix ι ι ℝ) :
    NumericalAnalysis.phiSeries 1 Z * Z = NormedSpace.exp Z - 1 := by
  simpa using phiSeries_succ_mul_real 0 Z

/-- Second-order left recurrence $Z \varphi_2(Z) = \varphi_1(Z) - I$. -/
theorem mul_phiSeries_two (Z : Matrix ι ι ℝ) :
    Z * NumericalAnalysis.phiSeries 2 Z = NumericalAnalysis.phiSeries 1 Z - 1 := by
  simpa using mul_phiSeries_succ_real 1 Z

/-- Second-order right recurrence $\varphi_2(Z) Z = \varphi_1(Z) - I$. -/
theorem phiSeries_two_mul (Z : Matrix ι ι ℝ) :
    NumericalAnalysis.phiSeries 2 Z * Z = NumericalAnalysis.phiSeries 1 Z - 1 := by
  simpa using phiSeries_succ_mul_real 1 Z

/-- Entrywise derivative law $\frac{d}{ds}[s^{j+1} \varphi_{j+1}(s L)]_{i, l} =
[s^j \varphi_j(s L)]_{i, l}$ at every $s = \tau \in \mathbb{R}$. -/
theorem hasDerivAt_pow_smul_phiSeries_succ (j : ℕ) (L : Matrix ι ι ℝ) (i l : ι) (τ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s ^ (j + 1) • NumericalAnalysis.phiSeries (j + 1) (s • L)) i l)
      ((τ ^ j • NumericalAnalysis.phiSeries j (τ • L)) i l) τ := by
  let A := NumericalAnalysis.augmentedBlockMatrix (p := j + 1) L
  let cLast : Fin ((j + 1) + 1) := Fin.last (j + 1)
  let cPrev : Fin ((j + 1) + 1) := ⟨j, by omega⟩
  have hfun : (fun s : ℝ ↦ (s ^ (j + 1) • NumericalAnalysis.phiSeries (j + 1) (s • L)) i l) =
      fun s : ℝ ↦ NormedSpace.exp (s • A) (0, i) (cLast, l) := by
    ext s
    have hblk :=
      NumericalAnalysis.extractBlock_exp_smul_augmentedBlockMatrix_zero_col (j + 1) s L cLast
    simpa [A, cLast, NumericalAnalysis.extractBlock_apply] using
      (congr_fun (congr_fun hblk i) l).symm
  rw [hfun]
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A) (0, i) (cLast, l))
      ((NormedSpace.exp (τ • A) * A) (0, i) (cLast, l)) τ := by
    open scoped Matrix.Norms.Operator in
    have hA : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A))
        (NormedSpace.exp (τ • A) * A) τ := by
      rw [← (((Commute.refl A).smul_right τ).exp_right : A * _ = _)]
      exact hasDerivAt_exp_smul_const' A τ
    open scoped Matrix.Norms.Operator in
    let e : Matrix (Fin ((j + 1) + 1) × ι) (Fin ((j + 1) + 1) × ι) ℝ →L[ℝ] ℝ :=
      { toLinearMap := { toFun := fun M ↦ M (0, i) (cLast, l), map_add' := fun _ _ ↦ rfl,
                         map_smul' := fun _ _ ↦ rfl }
        cont := continuous_id.matrix_elem (0, i) (cLast, l) }
    exact e.hasFDerivAt.comp_hasDerivAt τ hA
  refine hderiv.congr_deriv ?_
  change NumericalAnalysis.extractBlock (NormedSpace.exp (τ • A) * A) 0 cLast i l = _
  have hmul : NumericalAnalysis.extractBlock (NormedSpace.exp (τ • A) * A) 0 cLast =
      τ ^ j • NumericalAnalysis.phiSeries j (τ • L) := by
    rw [NumericalAnalysis.extractBlock_mul, Finset.sum_eq_single cPrev]
    · rw [NumericalAnalysis.extractBlock_augmentedBlockMatrix,
        ite_eq_right (fun h ↦ Fin.last_pos.ne' h.2),
        ite_eq_left (show (cPrev : ℕ) + 1 = (cLast : ℕ) by dsimp [cPrev, cLast]), Matrix.mul_one,
        NumericalAnalysis.extractBlock_exp_smul_augmentedBlockMatrix_zero_col]
    · intro m _ hm
      have hne : ¬ (m : ℕ) + 1 = (cLast : ℕ) := fun heq ↦
        hm (Fin.ext (by dsimp [cPrev, cLast] at heq ⊢; omega))
      rw [NumericalAnalysis.extractBlock_augmentedBlockMatrix,
        ite_eq_right (fun h ↦ Fin.last_pos.ne' h.2), ite_eq_right hne, Matrix.mul_zero]
    · intro hc; exact (hc (Finset.mem_univ _)).elim
  rw [hmul]

/-- Entrywise continuity of $s \mapsto s^j \varphi_j(s L)$. -/
theorem continuous_pow_smul_phiSeries (j : ℕ) (L : Matrix ι ι ℝ) (i l : ι) :
    Continuous fun s : ℝ ↦ (s ^ j • NumericalAnalysis.phiSeries j (s • L)) i l := by
  let A := NumericalAnalysis.augmentedBlockMatrix (p := j) L
  have hfun : (fun s : ℝ ↦ (s ^ j • NumericalAnalysis.phiSeries j (s • L)) i l) =
      fun s : ℝ ↦ NormedSpace.exp (s • A) (0, i) (Fin.last j, l) := by
    ext s
    have hblk :=
      NumericalAnalysis.extractBlock_exp_smul_augmentedBlockMatrix_zero_col j s L (Fin.last j)
    simpa [A, NumericalAnalysis.extractBlock_apply] using (congr_fun (congr_fun hblk i) l).symm
  rw [hfun]
  open scoped Matrix.Norms.Operator in
  exact (differentiable_exp_smul_const ℝ A).continuous.matrix_elem (0, i) (Fin.last j, l)

/-- Exact entrywise integral identity
$\int_0^h [\tau^j \varphi_j(\tau L)]_{i, l}\, d\tau = [h^{j+1} \varphi_{j+1}(h L)]_{i, l}$ for
every $j \in \mathbb{N}$ and $h \in \mathbb{R}$. -/
theorem integral_pow_smul_phiSeries (j : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) (i l : ι) :
    (∫ τ in (0 : ℝ)..h, (τ ^ j • NumericalAnalysis.phiSeries j (τ • L)) i l) =
      (h ^ (j + 1) • NumericalAnalysis.phiSeries (j + 1) (h • L)) i l := by
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun τ _ ↦ hasDerivAt_pow_smul_phiSeries_succ j L i l τ)
    ((continuous_pow_smul_phiSeries j L i l).intervalIntegrable 0 h)
  rw [hftc, zero_pow (Nat.succ_ne_zero j), zero_smul, Matrix.zero_apply, sub_zero]

/-- Variation-of-constants $\varphi$-expansion for a semilinear ODE under finite polynomial Taylor
forcing of degree $< m$ over $[0, h]$. -/
theorem semilinear_variation_of_constants_poly {L : Matrix ι ι ℝ}
    {N : (ι → ℝ) → ℝ → (ι → ℝ)} {y : ℝ → ι → ℝ}
    (hy : ∀ s : ℝ, HasDerivAt y (semilinearField L N (y s) s) s)
    (hg : Continuous fun s : ℝ ↦ N (y s) s) (m : ℕ) (t h : ℝ) (c : Fin m → ι → ℝ)
    (hpoly : ∀ s ∈ Set.uIcc (0 : ℝ) h,
      N (y (t + s)) (t + s) = ∑ k : Fin m, (s ^ (k : ℕ) / ((k : ℕ).factorial : ℝ)) • c k) :
    y (t + h) = NormedSpace.exp (h • L) *ᵥ y t +
      ∑ k : Fin m, (h ^ ((k : ℕ) + 1)) •
        (NumericalAnalysis.phiSeries ((k : ℕ) + 1) (h • L) *ᵥ c k) := by
  have hsol : NumericalAnalysis.IsSemilinearMatrixODESolution L (fun s u ↦ N u s) y := hy
  rw [((NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel hg).mp hsol).2 t h,
    ← NumericalAnalysis.duhamelPolyForcing_eq L m h c]
  exact congr_arg _ (intervalIntegral.integral_congr fun s hs ↦ by rw [hpoly s hs])

/-- Infinite variation-of-constants $\varphi$-series expansion: when
$y'(s) = L y(s) + N(y(s), s)$ and the Taylor series of $g(r) = N(y(r), r)$ around $t$ converges
pointwise with summable uniform norm bounds on `Set.uIcc 0 h`, the exact step update is given by the
convergent $\varphi$-function series. -/
theorem semilinear_variation_of_constants_phiSeries_tsum {L : Matrix ι ι ℝ}
    {N : (ι → ℝ) → ℝ → (ι → ℝ)} {y : ℝ → ι → ℝ}
    (hy : ∀ s : ℝ, HasDerivAt y (semilinearField L N (y s) s) s)
    (hg : Continuous fun s : ℝ ↦ N (y s) s) (t h : ℝ)
    (hnorm : Summable fun k : ℕ ↦ (|h| ^ k / (k.factorial : ℝ)) *
      ‖fun i : ι ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t‖)
    (htaylor : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasSum (fun k : ℕ ↦ (s ^ k / (k.factorial : ℝ)) •
      (fun i : ι ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t)) (N (y (t + s)) (t + s))) :
    y (t + h) = NormedSpace.exp (h • L) *ᵥ y t + ∑' k : ℕ, (h ^ (k + 1)) •
      (NumericalAnalysis.phiSeries (k + 1) (h • L) *ᵥ
        (fun i : ι ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t)) := by
  let c : ℕ → ι → ℝ := fun k i ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t
  have hsol : NumericalAnalysis.IsSemilinearMatrixODESolution L (fun s u ↦ N u s) y := hy
  have hduh := ((NumericalAnalysis.isSemilinearMatrixODESolution_iff_duhamel hg).mp hsol).2 t h
  have hexp_cont : Continuous fun s : ℝ ↦ NormedSpace.exp ((h - s) • L) := by
    open scoped Matrix.Norms.Operator in
    exact (differentiable_exp_smul_const ℝ L).continuous.comp (continuous_const.sub continuous_id)
  let K : TopologicalSpace.Compacts ℝ := ⟨Set.uIcc (0 : ℝ) h, isCompact_uIcc⟩
  let φ : ℝ → ℝ := fun s ↦ ∑ i : ι, ∑ l : ι, |NormedSpace.exp ((h - s) • L) i l|
  have hφ_cont : Continuous φ := continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun l _ ↦ (hexp_cont.matrix_elem i l).abs
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := Set.uIcc (0 : ℝ) h)
    hφ_cont.continuousOn
  let C : ℝ := max B 0
  have hC_nn : 0 ≤ C := le_max_right B 0
  let F : ℕ → C(ℝ, ι → ℝ) := fun k ↦
    ⟨fun s ↦ NormedSpace.exp ((h - s) • L) *ᵥ ((s ^ k / (k.factorial : ℝ)) • c k),
      continuous_pi fun i ↦ continuous_finsetSum _ fun l _ ↦
        (hexp_cont.matrix_elem i l).mul (((continuous_pow k).div_const _).mul continuous_const)⟩
  have hF_sum : Summable fun k : ℕ ↦ ‖(F k).restrict K‖ := by
    refine (hnorm.mul_left C).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
    refine (ContinuousMap.norm_le _ (mul_nonneg hC_nn
      (mul_nonneg (div_nonneg (pow_nonneg (abs_nonneg h) k) (Nat.cast_nonneg _))
        (norm_nonneg _)))).2 fun s ↦ ?_
    have hs_abs : |(s : ℝ)| ≤ |h| := by
      rcases Set.mem_uIcc.mp s.property with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact abs_le.mpr ⟨by linarith [abs_nonneg h], by linarith [le_abs_self h]⟩
      · exact abs_le.mpr ⟨by linarith [neg_abs_le h], by linarith [abs_nonneg h]⟩
    have hvec_bound (v : ι → ℝ) : ‖NormedSpace.exp ((h - (s : ℝ)) • L) *ᵥ v‖ ≤ C * ‖v‖ := by
      refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC_nn (norm_nonneg v))).2 fun i ↦ ?_
      calc ‖(NormedSpace.exp ((h - (s : ℝ)) • L) *ᵥ v) i‖
          = |∑ l : ι, NormedSpace.exp ((h - (s : ℝ)) • L) i l * v l| := rfl
        _ ≤ ∑ l : ι, |NormedSpace.exp ((h - (s : ℝ)) • L) i l| * ‖v‖ :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ ↦ by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm v l) (abs_nonneg _))
        _ = (∑ l : ι, |NormedSpace.exp ((h - (s : ℝ)) • L) i l|) * ‖v‖ :=
            (Finset.sum_mul _ _ _).symm
        _ ≤ φ s * ‖v‖ := mul_le_mul_of_nonneg_right
            (Finset.single_le_sum (f := fun m ↦ ∑ l : ι, |NormedSpace.exp ((h - (s : ℝ)) • L) m l|)
              (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i))
            (norm_nonneg v)
        _ ≤ C * ‖v‖ := mul_le_mul_of_nonneg_right
            ((le_abs_self (φ s)).trans ((hB s s.property).trans (le_max_left B 0)))
            (norm_nonneg v)
    calc ‖(F k).restrict K s‖
        = ‖NormedSpace.exp ((h - (s : ℝ)) • L) *ᵥ (((s : ℝ) ^ k / (k.factorial : ℝ)) • c k)‖ := rfl
      _ ≤ C * ‖((s : ℝ) ^ k / (k.factorial : ℝ)) • c k‖ := hvec_bound _
      _ = C * ((|(s : ℝ)| ^ k / (k.factorial : ℝ)) * ‖c k‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_div, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg k.factorial : (0 : ℝ) ≤ k.factorial)]
      _ ≤ C * ((|h| ^ k / (k.factorial : ℝ)) * ‖c k‖) := by gcongr
  rw [hduh]
  congr 1
  have htsum_int := (intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hF_sum).symm
  have hcongr_lhs : ∫ s in (0 : ℝ)..h, NormedSpace.exp ((h - s) • L) *ᵥ N (y (t + s)) (t + s) =
      ∫ s in (0 : ℝ)..h, ∑' k : ℕ, F k s := intervalIntegral.integral_congr fun s hs ↦ by
    let T : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
      (Matrix.mulVecLin (NormedSpace.exp ((h - s) • L))).toContinuousLinearMap
    simpa only [Function.comp_def, T, LinearMap.coe_toContinuousLinearMap',
      Matrix.mulVecLin_apply, F, ContinuousMap.coe_mk] using
      ((htaylor s hs).map T T.continuous).tsum_eq.symm
  rw [hcongr_lhs, htsum_int]
  exact tsum_congr fun k ↦ by
    simpa only [F, ContinuousMap.coe_mk, c] using
      NumericalAnalysis.duhamelMonomialIntegral_eq L k h (c k)

/-- Integral-$\varphi$ form of the variation-of-constants expansion, expressed directly via
`phiIntegral (k + 1) (h • L)`. -/
theorem semilinear_variation_of_constants_phiIntegral_tsum {L : Matrix ι ι ℝ}
    {N : (ι → ℝ) → ℝ → (ι → ℝ)} {y : ℝ → ι → ℝ}
    (hy : ∀ s : ℝ, HasDerivAt y (semilinearField L N (y s) s) s)
    (hg : Continuous fun s : ℝ ↦ N (y s) s) (t h : ℝ)
    (hnorm : Summable fun k : ℕ ↦ (|h| ^ k / (k.factorial : ℝ)) *
      ‖fun i : ι ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t‖)
    (htaylor : ∀ s ∈ Set.uIcc (0 : ℝ) h, HasSum (fun k : ℕ ↦ (s ^ k / (k.factorial : ℝ)) •
      (fun i : ι ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t)) (N (y (t + s)) (t + s))) :
    y (t + h) = NormedSpace.exp (h • L) *ᵥ y t + ∑' k : ℕ, (h ^ (k + 1)) •
      (phiIntegral (k + 1) (h • L) *ᵥ
        (fun i : ι ↦ iteratedDeriv k (fun r ↦ N (y r) r i) t)) := by
  simp_rw [phiIntegral_eq_phiSeries]
  exact semilinear_variation_of_constants_phiSeries_tsum hy hg t h hnorm htaylor

end PhiIntegralAndRecurrence

end SemilinearAndPhi

/-! ### 2. Integrated Ornstein–Uhlenbeck Process, Jet Lift, and Exact Linear-ODE Mean -/

section IOUPDefsAndJetLift

section IOUPMatrices

variable {ι : Type*} [DecidableEq ι]

/-- Drift matrix $A_{\mathrm{IOUP}(d, q)}$ of the $q$-times integrated Ornstein–Uhlenbeck process
with rate parameter $L \in \mathbb{R}^{\iota \times \iota}$: identity blocks on the first block
superdiagonal, $L$ in the bottom-right block `(Fin.last q, Fin.last q)`, and zeros elsewhere. -/
def ioupDrift (q : ℕ) (L : Matrix ι ι ℝ) : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  Matrix.of fun x y ↦
    if x.1 = Fin.last q ∧ y.1 = Fin.last q then L x.2 y.2
    else if (x.1 : ℕ) + 1 = (y.1 : ℕ) ∧ x.2 = y.2 then 1 else 0

/-- Definitional unfolding of `ioupDrift`. -/
theorem ioupDrift_def (q : ℕ) (L : Matrix ι ι ℝ) :
    ioupDrift q L = Matrix.of fun x y ↦
      if x.1 = Fin.last q ∧ y.1 = Fin.last q then L x.2 y.2
      else if (x.1 : ℕ) + 1 = (y.1 : ℕ) ∧ x.2 = y.2 then 1 else 0 := rfl

@[simp, grind =]
theorem ioupDrift_apply (q : ℕ) (L : Matrix ι ι ℝ) (x y : Fin (q + 1) × ι) :
    ioupDrift q L x y =
      if x.1 = Fin.last q ∧ y.1 = Fin.last q then L x.2 y.2
      else if (x.1 : ℕ) + 1 = (y.1 : ℕ) ∧ x.2 = y.2 then 1 else 0 := rfl

/-- Diffusion matrix $B_{\mathrm{IOUP}(d, q)} = E_q^\top$ of the $q$-times integrated
Ornstein–Uhlenbeck process. -/
def ioupDiffusion (q : ℕ) : Matrix (Fin (q + 1) × ι) ι ℝ := iwpDiffusion q

/-- Definitional unfolding of `ioupDiffusion`. -/
theorem ioupDiffusion_def (q : ℕ) : ioupDiffusion (ι := ι) q = iwpDiffusion q := rfl

/-- Block structure of `ioupDrift q L`: block `(r, c)` equals `L` at `(Fin.last q, Fin.last q)`,
`1` on the superdiagonal `r + 1 = c`, and `0` otherwise. -/
theorem extractBlock_ioupDrift (q : ℕ) (L : Matrix ι ι ℝ) (r c : Fin (q + 1)) :
    NumericalAnalysis.extractBlock (ioupDrift q L) r c =
      if r = Fin.last q ∧ c = Fin.last q then L
      else if (r : ℕ) + 1 = (c : ℕ) then 1 else 0 := by
  ext i j
  by_cases hlast : r = Fin.last q ∧ c = Fin.last q
  · simp [hlast]
  · by_cases hsup : (r : ℕ) + 1 = (c : ℕ) <;> simp [hlast, hsup, Matrix.one_apply]

/-- At zero rate parameter $L = 0$, the IOUP drift matrix reduces identically to `iwpDrift q`. -/
@[simp]
theorem ioupDrift_zero_rate (q : ℕ) : ioupDrift (ι := ι) q 0 = iwpDrift q := by
  ext x y
  by_cases hlast : x.1 = Fin.last q ∧ y.1 = Fin.last q
  · rcases hlast with ⟨hx, hy⟩; simp [hx, hy]
  · simp [hlast]

end IOUPMatrices

section IOUPSplit

/-- Canonical block-index equivalence splitting `Fin ((q + 1) + 1) × ι` into its leading `q + 1`
derivative blocks `(Fin (q + 1) × ι)` and its terminal block `ι`. -/
def ioupSplitEquiv {ι : Type*} (q : ℕ) : (Fin (q + 1) × ι) ⊕ ι ≃ Fin ((q + 1) + 1) × ι where
  toFun
    | Sum.inl (r, i) => (r.castSucc, i)
    | Sum.inr i => (Fin.last (q + 1), i)
  invFun x := if h : (x.1 : ℕ) < q + 1 then Sum.inl (⟨x.1, h⟩, x.2) else Sum.inr x.2
  left_inv
    | Sum.inl (r, i) => by simp [Fin.val_castSucc, r.isLt]
    | Sum.inr i => by simp
  right_inv := fun ⟨r, i⟩ ↦ by
    dsimp only; split_ifs with h
    · exact Prod.ext (Fin.ext (Fin.val_castSucc _)) rfl
    · exact Prod.ext (Fin.ext (by dsimp [Fin.last]; omega)) rfl

@[simp, grind =]
theorem ioupSplitEquiv_inl {ι : Type*} (q : ℕ) (x : Fin (q + 1) × ι) :
    ioupSplitEquiv q (Sum.inl x) = (x.1.castSucc, x.2) := rfl

@[simp, grind =]
theorem ioupSplitEquiv_inr {ι : Type*} (q : ℕ) (i : ι) :
    ioupSplitEquiv q (Sum.inr i) = (Fin.last (q + 1), i) := rfl

/-- Block-matrix decomposition of `ioupDrift (q + 1) L` into `iwpDrift q`, `iwpDiffusion q`, `0`,
and `L`. -/
theorem ioupDrift_succ_reindex_eq_fromBlocks {ι : Type*} [DecidableEq ι] (q : ℕ)
    (L : Matrix ι ι ℝ) :
    Matrix.reindex (ioupSplitEquiv q).symm (ioupSplitEquiv q).symm (ioupDrift (q + 1) L) =
      Matrix.fromBlocks (iwpDrift q) (iwpDiffusion q) 0 L := by
  ext (⟨r, i⟩ | i) (⟨c, j⟩ | j)
  · simp [(Fin.castSucc_lt_last r).ne, Fin.val_castSucc]
  · simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, ioupSplitEquiv_inl,
      ioupSplitEquiv_inr, ioupDrift_apply, (Fin.castSucc_lt_last r).ne, false_and, ↓reduceIte,
      Fin.val_castSucc, Fin.val_last, Matrix.fromBlocks_apply₁₂, iwpDiffusion_apply]
    by_cases hlast : r = Fin.last q
    · subst hlast; simp [eq_comm]
    · simp only [hlast, false_and, ↓reduceIte, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro hrq; exact absurd (Fin.ext (by dsimp [Fin.last]; omega)) hlast
  · simp [(Fin.castSucc_lt_last c).ne, Fin.val_castSucc, show ¬ (q + 1) + 1 = (c : ℕ) by omega]
  · simp

end IOUPSplit

section JetLiftAndMean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Linear-ODE jet lift $\mathrm{jet}_q(L, y_0) = [y_0, L y_0, \dots, L^q y_0]$ encoding the exact
initial derivatives of $\dot{y}(t) = L y(t)$ in $\mathbb{R}^{\mathrm{Fin}(q+1) \times \iota}$. -/
def ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) : Fin (q + 1) × ι → ℝ :=
  fun x ↦ ((L ^ (x.1 : ℕ)) *ᵥ y₀) x.2

/-- Definitional unfolding of `ioupJetLift`. -/
theorem ioupJetLift_def (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) :
    ioupJetLift q L y₀ = fun x ↦ ((L ^ (x.1 : ℕ)) *ᵥ y₀) x.2 := rfl

@[simp, grind =]
theorem ioupJetLift_apply (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) (x : Fin (q + 1) × ι) :
    ioupJetLift q L y₀ x = ((L ^ (x.1 : ℕ)) *ᵥ y₀) x.2 := rfl

/-- Extracting the $r$-th spatial block of `ioupJetLift q L y₀` yields $L^r y_0$. -/
@[simp, grind =]
theorem extractBlockVec_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) (r : Fin (q + 1)) :
    NumericalAnalysis.extractBlockVec (ioupJetLift q L y₀) r = (L ^ (r : ℕ)) *ᵥ y₀ := rfl

/-- Selecting block `0` of `ioupJetLift q L y₀` recovers `y₀`. -/
theorem selectMatrix_zero_mulVec_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) :
    selectMatrix q 0 *ᵥ ioupJetLift q L y₀ = y₀ := by simp

/-- For $q \ge 1$, selecting block `1` of `ioupJetLift q L y₀` recovers $L y_0$. -/
theorem selectMatrix_one_mulVec_ioupJetLift {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) :
    selectMatrix q ⟨1, Nat.lt_succ_of_le hq⟩ *ᵥ ioupJetLift q L y₀ = L *ᵥ y₀ := by simp

/-- Generator intertwining: `ioupDrift q L` acts on `ioupJetLift q L y₀` by advancing $y_0$ to
$L y_0$. -/
theorem ioupDrift_mulVec_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) :
    ioupDrift q L *ᵥ ioupJetLift q L y₀ = ioupJetLift q L (L *ᵥ y₀) := by
  ext ⟨r, i⟩
  change NumericalAnalysis.extractBlockVec (ioupDrift q L *ᵥ ioupJetLift q L y₀) r i =
    ((L ^ (r : ℕ)) *ᵥ (L *ᵥ y₀)) i
  rw [NumericalAnalysis.extractBlockVec_mulVec]
  by_cases hlast : r = Fin.last q
  · subst hlast
    rw [Finset.sum_eq_single (Fin.last q)]
    · rw [extractBlock_ioupDrift, ite_eq_left ⟨rfl, rfl⟩, extractBlockVec_ioupJetLift,
        Fin.val_last, Matrix.mulVec_mulVec, ← pow_succ', pow_succ, ← Matrix.mulVec_mulVec]
    · intro c _ hc
      rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hc h.2), Fin.val_last,
        ite_eq_right (show ¬ q + 1 = (c : ℕ) by omega), Matrix.zero_mulVec]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  · have hr_lt : (r : ℕ) < q :=
      Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun heq ↦ hlast (Fin.ext heq))
    let rNext : Fin (q + 1) := ⟨(r : ℕ) + 1, by omega⟩
    rw [Finset.sum_eq_single rNext]
    · rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hlast h.1),
        ite_eq_left (rfl : (r : ℕ) + 1 = (rNext : ℕ)), Matrix.one_mulVec,
        extractBlockVec_ioupJetLift, show (rNext : ℕ) = (r : ℕ) + 1 from rfl, pow_succ,
        Matrix.mulVec_mulVec]
    · intro c _ hc
      rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hlast h.1),
        ite_eq_right (fun heq : (r : ℕ) + 1 = (c : ℕ) ↦ hc (Fin.ext heq.symm)),
        Matrix.zero_mulVec]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim

/-- Power intertwining: `(ioupDrift q L ^ k)` maps `ioupJetLift q L y₀` to
`ioupJetLift q L ((L ^ k) *ᵥ y₀)`. -/
theorem ioupDrift_pow_mulVec_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (k : ℕ) (y₀ : ι → ℝ) :
    (ioupDrift q L ^ k) *ᵥ ioupJetLift q L y₀ = ioupJetLift q L ((L ^ k) *ᵥ y₀) := by
  induction k generalizing y₀ with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, ioupDrift_mulVec_ioupJetLift, ih, Matrix.mulVec_mulVec,
      ← pow_succ]

/-- **Exponential Intertwining of `ioupJetLift`**: evolving `ioupJetLift q L y₀` under the IOUP
transition matrix `ltiTransition (ioupDrift q L) h` equals lifting the exact linear flow
$\exp(h L) y_0$. -/
theorem ltiTransition_ioupDrift_mulVec_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ)
    (y₀ : ι → ℝ) :
    ltiTransition (ioupDrift q L) h *ᵥ ioupJetLift q L y₀ =
      ioupJetLift q L (NormedSpace.exp (h • L) *ᵥ y₀) := by
  have h1 := NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 0
    (h • ioupDrift q L) (ioupJetLift q L y₀)
  simp only [NumericalAnalysis.matrix_phiSeries_zero, add_zero] at h1
  let liftHom : (ι → ℝ) →+ (Fin (q + 1) × ι → ℝ) :=
    { toFun := ioupJetLift q L, map_zero' := by ext x; simp [ioupJetLift],
      map_add' := fun u v ↦ by ext x; simp [ioupJetLift, Matrix.mulVec_add] }
  have hlift_cont : Continuous liftHom := continuous_pi fun x ↦
    continuous_finsetSum _ fun j _ ↦ continuous_const.mul (continuous_apply j)
  have h2 := (NumericalAnalysis.matrix_phiSeries_mulVec_hasSum 0 (h • L) y₀).map liftHom hlift_cont
  simp only [NumericalAnalysis.matrix_phiSeries_zero, add_zero] at h2
  have hcongr : (fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) •
        (((h • ioupDrift q L) ^ k) *ᵥ ioupJetLift q L y₀)) =
      (liftHom ∘ fun k : ℕ ↦ ((k.factorial : ℚ)⁻¹) • (((h • L) ^ k) *ᵥ y₀)) := by
    funext k; ext x
    simp [liftHom, smul_pow, Matrix.smul_mulVec,
      ioupDrift_pow_mulVec_ioupJetLift, ioupJetLift, Matrix.mulVec_smul]
  rw [hcongr] at h1
  exact h1.unique h2

private theorem hasDerivAt_ltiTransition_mulVec {σ : Type*} [Fintype σ] [DecidableEq σ]
    (A : Matrix σ σ ℝ) (μ₀ : σ → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ltiTransition A s *ᵥ μ₀) (A *ᵥ (ltiTransition A t *ᵥ μ₀)) t := by
  open scoped Matrix.Norms.Operator in
  have hA : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • A)) (A * NormedSpace.exp (t • A)) t :=
    hasDerivAt_exp_smul_const' A t
  open scoped Matrix.Norms.Operator in
  let ev : Matrix σ σ ℝ →L[ℝ] (σ → ℝ) :=
    { toLinearMap := { toFun := fun M ↦ M *ᵥ μ₀, map_add' := fun M₁ M₂ ↦ Matrix.add_mulVec M₁ M₂ μ₀,
                       map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
      cont := continuous_pi fun i ↦
        continuous_finsetSum _ fun j _ ↦ (continuous_id.matrix_elem i j).mul continuous_const }
  have hcomp := ev.hasFDerivAt.comp_hasDerivAt t hA
  rw [hasDerivAt_pi] at hcomp ⊢
  intro i
  rw [ltiTransition_def, Matrix.mulVec_mulVec]
  change HasDerivAt (fun s : ℝ ↦ ev (NormedSpace.exp (s • A)) i)
    (ev (A * NormedSpace.exp (t • A)) i) t
  exact hcomp i

/-- Zeroth-component mean trajectory $\mu^{(0)}(t) = E_0 \exp(t A_{\mathrm{IOUP}(d, q)}) \mu_0$ of
the $q$-times integrated Ornstein–Uhlenbeck process starting from initial mean $\mu_0$. -/
noncomputable def ioupMeanZero (q : ℕ) (L : Matrix ι ι ℝ) (μ₀ : Fin (q + 1) × ι → ℝ) (t : ℝ) :
    ι → ℝ :=
  selectMatrix q 0 *ᵥ (ltiTransition (ioupDrift q L) t *ᵥ μ₀)

/-- Definitional unfolding of `ioupMeanZero`. -/
theorem ioupMeanZero_def (q : ℕ) (L : Matrix ι ι ℝ) (μ₀ : Fin (q + 1) × ι → ℝ) (t : ℝ) :
    ioupMeanZero q L μ₀ t = selectMatrix q 0 *ᵥ (ltiTransition (ioupDrift q L) t *ᵥ μ₀) := rfl

/-- At $t = 0$, `ioupMeanZero q L μ₀ 0` equals $E_0 \mu_0$. -/
@[simp, grind =]
theorem ioupMeanZero_zero (q : ℕ) (L : Matrix ι ι ℝ) (μ₀ : Fin (q + 1) × ι → ℝ) :
    ioupMeanZero q L μ₀ 0 = selectMatrix q 0 *ᵥ μ₀ := by simp [ioupMeanZero]

/-- Initialized at `ioupJetLift q L y₀`, the IOUP mean `ioupMeanZero` equals the exact matrix
exponential flow $\exp(t L) y_0$ for all $t \in \mathbb{R}$. -/
theorem ioupMeanZero_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) (t : ℝ) :
    ioupMeanZero q L (ioupJetLift q L y₀) t = NormedSpace.exp (t • L) *ᵥ y₀ := by
  rw [ioupMeanZero_def, ltiTransition_ioupDrift_mulVec_ioupJetLift,
    selectMatrix_zero_mulVec_ioupJetLift]

/-- Initialized at `ioupJetLift q L y₀`, `ioupMeanZero` solves the linear ODE
$\dot{\mu}^{(0)}(t) = L \mu^{(0)}(t)$ everywhere on $\mathbb{R}$. -/
theorem hasDerivAt_ioupMeanZero_ioupJetLift (q : ℕ) (L : Matrix ι ι ℝ) (y₀ : ι → ℝ) (t : ℝ) :
    HasDerivAt (ioupMeanZero q L (ioupJetLift q L y₀))
      (L *ᵥ ioupMeanZero q L (ioupJetLift q L y₀) t) t := by
  have heq : ioupMeanZero q L (ioupJetLift q L y₀) = fun s ↦ ltiTransition L s *ᵥ y₀ := by
    ext s i; rw [ioupMeanZero_ioupJetLift, ltiTransition_def]
  rw [heq]; exact hasDerivAt_ltiTransition_mulVec L y₀ t

/-- **Full `iff` Characterization of Exact Linear-ODE IOUP Means**: the zeroth-block mean curve
`ioupMeanZero q L μ₀` solves $\dot{\mu}^{(0)}(t) = L \mu^{(0)}(t)$ for all $t \in \mathbb{R}$ if
and only if the initial jet mean $\mu_0$ equals `ioupJetLift q L (selectMatrix q 0 *ᵥ μ₀)`. -/
theorem ioupMeanZero_solves_linear_ode_iff (q : ℕ) (L : Matrix ι ι ℝ)
    (μ₀ : Fin (q + 1) × ι → ℝ) :
    (∀ t : ℝ, HasDerivAt (ioupMeanZero q L μ₀) (L *ᵥ ioupMeanZero q L μ₀ t) t) ↔
      μ₀ = ioupJetLift q L (selectMatrix q 0 *ᵥ μ₀) := by
  refine ⟨fun hode ↦ ?_, fun hμ t ↦ hμ ▸ hasDerivAt_ioupMeanZero_ioupJetLift q L _ t⟩
  let Y : ℝ → Fin (q + 1) × ι → ℝ := fun t ↦ ltiTransition (ioupDrift q L) t *ᵥ μ₀
  have hY_deriv (t : ℝ) : HasDerivAt Y (ioupDrift q L *ᵥ Y t) t :=
    hasDerivAt_ltiTransition_mulVec (ioupDrift q L) μ₀ t
  have hblk_step : ∀ (k : ℕ) (hk : k < q) (t : ℝ),
      HasDerivAt (fun s ↦ NumericalAnalysis.extractBlockVec (Y s) ⟨k, by omega⟩)
        (NumericalAnalysis.extractBlockVec (Y t) ⟨k + 1, by omega⟩) t := fun k hk t ↦ by
    let proj_k : (Fin (q + 1) × ι → ℝ) →L[ℝ] (ι → ℝ) :=
      (Matrix.mulVecLin (selectMatrix q ⟨k, by omega⟩)).toContinuousLinearMap
    have hp := proj_k.hasFDerivAt.comp_hasDerivAt t (hY_deriv t)
    have hfun : (proj_k ∘ Y) = fun s ↦ NumericalAnalysis.extractBlockVec (Y s) ⟨k, by omega⟩ := by
      ext s i; simp [proj_k]
    rw [hfun] at hp
    refine hp.congr_deriv ?_
    change (selectMatrix q ⟨k, by omega⟩ *ᵥ (ioupDrift q L *ᵥ Y t)) = _
    have hnot_last : (⟨k, by omega⟩ : Fin (q + 1)) ≠ Fin.last q :=
      Fin.ne_of_lt (show (⟨k, by omega⟩ : Fin (q + 1)) < Fin.last q from hk)
    rw [selectMatrix_mulVec, NumericalAnalysis.extractBlockVec_mulVec,
      Finset.sum_eq_single ⟨k + 1, by omega⟩]
    · rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hnot_last h.1), ite_eq_left rfl,
        Matrix.one_mulVec]
    · intro c _ hc
      rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hnot_last h.1),
        ite_eq_right (fun heq : k + 1 = (c : ℕ) ↦ hc (Fin.ext heq.symm)), Matrix.zero_mulVec]
    · intro h0; exact (h0 (Finset.mem_univ _)).elim
  have hblk_eq : ∀ (k : ℕ) (hk : k ≤ q) (t : ℝ),
      NumericalAnalysis.extractBlockVec (Y t) ⟨k, by omega⟩ =
        (L ^ k) *ᵥ ioupMeanZero q L μ₀ t := by
    intro k; induction k with
    | zero =>
      intro _ t; rw [pow_zero, Matrix.one_mulVec, ioupMeanZero_def, selectMatrix_mulVec]; rfl
    | succ k ih =>
      intro hk t
      have h1 := hblk_step k (by omega) t
      have hfun : (fun s ↦ NumericalAnalysis.extractBlockVec (Y s) ⟨k, by omega⟩) =
          fun s ↦ (L ^ k) *ᵥ ioupMeanZero q L μ₀ s := by ext s i; rw [ih (by omega) s]
      rw [hfun] at h1
      let T : (ι → ℝ) →L[ℝ] (ι → ℝ) := (Matrix.mulVecLin (L ^ k)).toContinuousLinearMap
      have hcomp := T.hasFDerivAt.comp_hasDerivAt t (hode t)
      have h2 : HasDerivAt (fun s ↦ (L ^ k) *ᵥ ioupMeanZero q L μ₀ s)
          ((L ^ (k + 1)) *ᵥ ioupMeanZero q L μ₀ t) t := by
        rw [hasDerivAt_pi] at hcomp ⊢
        intro i
        simpa only [Function.comp_def, T, LinearMap.coe_toContinuousLinearMap',
          Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← pow_succ] using hcomp i
      exact h1.unique h2
  ext ⟨r, i⟩
  simpa only [Y, ltiTransition_zero, Matrix.one_mulVec, NumericalAnalysis.extractBlockVec_apply,
    ioupMeanZero_zero, ioupJetLift_apply] using
    congr_fun (hblk_eq r (Nat.lt_succ_iff.mp r.isLt) 0) i

end JetLiftAndMean

end IOUPDefsAndJetLift

/-! ### 3. Block Structure of the IOUP Transition Matrix and Van Loan Integral Formula -/

section IOUPTransitionStructure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact block-power formula for `(ioupDrift q L) ^ m` across all four quadrants (`c < Fin.last q`
vs `c = Fin.last q`, and `r < Fin.last q` vs `r = Fin.last q`). -/
theorem extractBlock_ioupDrift_pow (q : ℕ) (L : Matrix ι ι ℝ) (m : ℕ) (r c : Fin (q + 1)) :
    NumericalAnalysis.extractBlock ((ioupDrift q L) ^ m) r c =
      if c = Fin.last q then
        if q - (r : ℕ) ≤ m then L ^ (m - (q - (r : ℕ))) else 0
      else
        if (r : ℕ) + m = (c : ℕ) then 1 else 0 := by
  induction m generalizing r with
  | zero =>
    rw [pow_zero, NumericalAnalysis.extractBlock_one, add_zero]
    by_cases hc : c = Fin.last q
    · subst hc
      by_cases hr : r = Fin.last q
      · subst hr; simp
      · have hr_lt : (r : ℕ) < q :=
          Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun heq ↦ hr (Fin.ext heq))
        simp [hr, show ¬ q - (r : ℕ) ≤ 0 by omega]
    · by_cases hrc : r = c
      · subst hrc; simp [hc]
      · simp [hc, hrc, Fin.val_inj.ne.mpr hrc]
  | succ m ih =>
    rw [pow_succ', NumericalAnalysis.extractBlock_mul]
    by_cases hr : r = Fin.last q
    · subst hr
      rw [Finset.sum_eq_single (Fin.last q)]
      · rw [extractBlock_ioupDrift, ite_eq_left ⟨rfl, rfl⟩, ih (Fin.last q)]
        by_cases hc : c = Fin.last q
        · subst hc; simp [← pow_succ']
        · have hc_lt : (c : ℕ) < q :=
            Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp c.isLt) (fun heq ↦ hc (Fin.ext heq))
          simp [hc, show ¬ q + m = (c : ℕ) by omega, show ¬ q + (m + 1) = (c : ℕ) by omega]
      · intro k _ hk
        rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hk h.2), Fin.val_last,
          ite_eq_right (show ¬ q + 1 = (k : ℕ) by omega), zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim
    · have hr_lt : (r : ℕ) < q :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) (fun heq ↦ hr (Fin.ext heq))
      let k₀ : Fin (q + 1) := ⟨(r : ℕ) + 1, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hr h.1),
          ite_eq_left (rfl : (r : ℕ) + 1 = (k₀ : ℕ)), one_mul, ih k₀]
        by_cases hc : c = Fin.last q
        · subst hc; dsimp only [k₀]; rw [ite_eq_left rfl, ite_eq_left rfl]
          by_cases hle : q - (r : ℕ) ≤ m + 1
          · rw [ite_eq_left (by omega), ite_eq_left hle,
              show m - (q - ((r : ℕ) + 1)) = m + 1 - (q - (r : ℕ)) by omega]
          · rw [ite_eq_right (by omega), ite_eq_right hle]
        · simp [hc, k₀, add_assoc, add_comm 1 m]
      · intro k _ hk
        rw [extractBlock_ioupDrift, ite_eq_right (fun h ↦ hr h.1),
          ite_eq_right (fun heq : (r : ℕ) + 1 = (k : ℕ) ↦ hk (Fin.ext heq.symm)), zero_mul]
      · intro h0; exact (h0 (Finset.mem_univ _)).elim

private theorem hasSum_extractBlock_ltiTransition (q : ℕ)
    (A : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (h : ℝ) (r c : Fin (q + 1)) :
    HasSum (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹) •
      NumericalAnalysis.extractBlock ((h • A) ^ m) r c)
      (NumericalAnalysis.extractBlock (ltiTransition A h) r c) := by
  let proj : Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ →+ Matrix ι ι ℝ :=
    { toFun := fun M ↦ NumericalAnalysis.extractBlock M r c
      map_zero' := NumericalAnalysis.extractBlock_zero r c
      map_add' := fun M₁ M₂ ↦ NumericalAnalysis.extractBlock_add M₁ M₂ r c }
  have hproj : Continuous proj := continuous_pi fun i ↦ continuous_pi fun j ↦
    continuous_id.matrix_elem (r, i) (c, j)
  have h0 := NumericalAnalysis.hasSum_matrix_phiSeries 0 (h • A)
  rw [NumericalAnalysis.matrix_phiSeries_zero] at h0
  simpa only [Function.comp_def, proj, AddMonoidHom.coe_mk, ZeroHom.coe_mk, add_zero,
    NumericalAnalysis.extractBlock_smul, ltiTransition_def] using h0.map proj hproj

/-- Upper-left quadrant (`(r : ℕ) < q`, `(c : ℕ) < q`) of `ltiTransition (ioupDrift q L) h`: agrees
blockwise with `ltiTransition (iwpDrift (q - 1)) h`. -/
theorem extractBlock_ltiTransition_ioupDrift_lt_lt (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ)
    {r c : Fin (q + 1)} (hr : (r : ℕ) < q) (hc : (c : ℕ) < q) :
    NumericalAnalysis.extractBlock (ltiTransition (ioupDrift q L) h) r c =
      NumericalAnalysis.extractBlock (ltiTransition (iwpDrift (ι := ι) (q - 1)) h)
        ⟨r, by omega⟩ ⟨c, by omega⟩ := by
  have hc_ne : c ≠ Fin.last q := Fin.ne_of_lt hc
  have h1 := hasSum_extractBlock_ltiTransition q (ioupDrift q L) h r c
  have h2 := hasSum_extractBlock_ltiTransition (q - 1) (iwpDrift (ι := ι) (q - 1)) h
    ⟨r, by omega⟩ ⟨c, by omega⟩
  have hcongr : (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹) •
        NumericalAnalysis.extractBlock ((h • ioupDrift q L) ^ m) r c) =
      fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹) •
        NumericalAnalysis.extractBlock ((h • iwpDrift (ι := ι) (q - 1)) ^ m)
          ⟨r, by omega⟩ ⟨c, by omega⟩ := by
    funext m
    rw [smul_pow, smul_pow, NumericalAnalysis.extractBlock_smul,
      NumericalAnalysis.extractBlock_smul, extractBlock_ioupDrift_pow, ite_eq_right hc_ne,
      extractBlock_iwpDrift_pow]
  rw [hcongr] at h1
  exact h1.unique h2

private theorem extractBlock_ltiTransition_ioupDrift_col_last (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ)
    (r : Fin (q + 1)) :
    NumericalAnalysis.extractBlock (ltiTransition (ioupDrift q L) h) r (Fin.last q) =
      (h ^ (q - (r : ℕ))) • NumericalAnalysis.phiSeries (q - (r : ℕ)) (h • L) := by
  set d := q - (r : ℕ)
  have h1 := hasSum_extractBlock_ltiTransition q (ioupDrift q L) h r (Fin.last q)
  have hprefix : ∑ i ∈ Finset.range d, ((i.factorial : ℚ)⁻¹) •
      NumericalAnalysis.extractBlock ((h • ioupDrift q L) ^ i) r (Fin.last q) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [smul_pow, NumericalAnalysis.extractBlock_smul, extractBlock_ioupDrift_pow,
        ite_eq_left rfl, ite_eq_right (not_le.mpr (Finset.mem_range.mp hi)), smul_zero, smul_zero]
  rw [← add_zero (NumericalAnalysis.extractBlock _ r (Fin.last q)), ← hprefix] at h1
  have hshift := (hasSum_nat_add_iff d).mpr h1
  have hcongr : (fun n : ℕ ↦ (((n + d).factorial : ℚ)⁻¹) •
        NumericalAnalysis.extractBlock ((h • ioupDrift q L) ^ (n + d)) r (Fin.last q)) =
      fun n : ℕ ↦ (h ^ d) • ((((n + d).factorial : ℚ)⁻¹) • (h • L) ^ n) := by
    funext n
    rw [smul_pow, NumericalAnalysis.extractBlock_smul, extractBlock_ioupDrift_pow,
      ite_eq_left rfl, ite_eq_left (Nat.le_add_left d n), Nat.add_sub_cancel, smul_pow, pow_add,
      mul_comm (h ^ n) (h ^ d), mul_smul, smul_comm]
  rw [hcongr] at hshift
  exact hshift.unique ((NumericalAnalysis.hasSum_matrix_phiSeries d (h • L)).const_smul (h ^ d))

/-- Upper-right quadrant (`(r : ℕ) < q`, `c = Fin.last q`) of `ltiTransition (ioupDrift q L) h`:
block `(r, Fin.last q)` equals $h^{q - r} \varphi_{q - r}(h L)$. -/
theorem extractBlock_ltiTransition_ioupDrift_lt_last (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ)
    {r : Fin (q + 1)} (hr : (r : ℕ) < q) :
    NumericalAnalysis.extractBlock (ltiTransition (ioupDrift q L) h) r (Fin.last q) =
      (h ^ (q - (r : ℕ))) • NumericalAnalysis.phiSeries (q - (r : ℕ)) (h • L) := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hr).ne'
  rw [extractBlock_ltiTransition_ioupDrift_col_last, hk]

/-- Lower-left quadrant (`r = Fin.last q`, `(c : ℕ) < q`) of `ltiTransition (ioupDrift q L) h`:
every subdiagonal block in the terminal row vanishes. -/
theorem extractBlock_ltiTransition_ioupDrift_last_lt (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ)
    {c : Fin (q + 1)} (hc : (c : ℕ) < q) :
    NumericalAnalysis.extractBlock (ltiTransition (ioupDrift q L) h) (Fin.last q) c = 0 := by
  have hc_ne : c ≠ Fin.last q := Fin.ne_of_lt hc
  have h1 := hasSum_extractBlock_ltiTransition q (ioupDrift q L) h (Fin.last q) c
  have hzero : (fun m : ℕ ↦ ((m.factorial : ℚ)⁻¹) •
      NumericalAnalysis.extractBlock ((h • ioupDrift q L) ^ m) (Fin.last q) c) = 0 := by
    funext m
    rw [Pi.zero_apply, smul_pow, NumericalAnalysis.extractBlock_smul, extractBlock_ioupDrift_pow,
      ite_eq_right hc_ne, Fin.val_last, ite_eq_right (by omega), smul_zero, smul_zero]
  rw [hzero] at h1
  exact h1.unique hasSum_zero

/-- Lower-right block `(Fin.last q, Fin.last q)` of `ltiTransition (ioupDrift q L) h` equals
$\exp(h L)$. -/
@[simp]
theorem extractBlock_ltiTransition_ioupDrift_last_last (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) :
    NumericalAnalysis.extractBlock (ltiTransition (ioupDrift q L) h) (Fin.last q) (Fin.last q) =
      NormedSpace.exp (h • L) := by
  rw [extractBlock_ltiTransition_ioupDrift_col_last, Fin.val_last, Nat.sub_self, pow_zero,
    one_smul, NumericalAnalysis.matrix_phiSeries_zero]

/-- Upper-right transition column block
$\Phi_{12}(h) \in \mathbb{R}^{(\mathrm{Fin}(q+1) \times \iota) \times \iota}$ of the $(q + 1)$-times
integrated Ornstein–Uhlenbeck process, whose $r$-th spatial block is
$h^{q + 1 - r} \varphi_{q + 1 - r}(h L)$. -/
noncomputable def ioupPhi12 (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) : Matrix (Fin (q + 1) × ι) ι ℝ :=
  Matrix.of fun x j ↦
    ((h ^ (q + 1 - (x.1 : ℕ))) • NumericalAnalysis.phiSeries (q + 1 - (x.1 : ℕ)) (h • L)) x.2 j

/-- Definitional unfolding of `ioupPhi12`. -/
theorem ioupPhi12_def (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) :
    ioupPhi12 q L h = Matrix.of fun x j ↦
      ((h ^ (q + 1 - (x.1 : ℕ))) •
        NumericalAnalysis.phiSeries (q + 1 - (x.1 : ℕ)) (h • L)) x.2 j := rfl

@[simp, grind =]
theorem ioupPhi12_apply (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) (x : Fin (q + 1) × ι) (j : ι) :
    ioupPhi12 q L h x j =
      ((h ^ (q + 1 - (x.1 : ℕ))) • NumericalAnalysis.phiSeries (q + 1 - (x.1 : ℕ)) (h • L)) x.2 j :=
  rfl

/-- Extracting the $r$-th spatial block of `ioupPhi12 q L h` yields
$h^{q + 1 - r} \varphi_{q + 1 - r}(h L)$. -/
theorem ioupPhi12_block (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) (r : Fin (q + 1)) :
    (Matrix.of fun i j ↦ ioupPhi12 q L h (r, i) j) =
      (h ^ (q + 1 - (r : ℕ))) • NumericalAnalysis.phiSeries (q + 1 - (r : ℕ)) (h • L) := by
  ext i j; rfl

/-- **IOUP Transition Matrix Block Structure** at smoothness order $q + 1$: reindexing
`ltiTransition (ioupDrift (q + 1) L) h` along `ioupSplitEquiv q` yields the exact $2 \times 2$
block matrix with `ltiTransition (iwpDrift q) h`, `ioupPhi12 q L h`, `0`, and
`NormedSpace.exp (h • L)`. -/
theorem ltiTransition_ioupDrift_succ_eq_fromBlocks (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) :
    Matrix.reindex (ioupSplitEquiv q).symm (ioupSplitEquiv q).symm
        (ltiTransition (ioupDrift (q + 1) L) h) =
      Matrix.fromBlocks (ltiTransition (iwpDrift q) h) (ioupPhi12 q L h)
        0 (NormedSpace.exp (h • L)) := by
  ext (⟨r, i⟩ | i) (⟨c, j⟩ | j)
  · change NumericalAnalysis.extractBlock (ltiTransition (ioupDrift (q + 1) L) h)
      r.castSucc c.castSucc i j = ltiTransition (iwpDrift q) h (r, i) (c, j)
    have hblk := extractBlock_ltiTransition_ioupDrift_lt_lt (q + 1) L h (r := r.castSucc)
      (c := c.castSucc) (by rw [Fin.val_castSucc]; exact r.isLt)
      (by rw [Fin.val_castSucc]; exact c.isLt)
    simpa [Fin.val_castSucc] using congr_fun (congr_fun hblk i) j
  · change NumericalAnalysis.extractBlock (ltiTransition (ioupDrift (q + 1) L) h)
      r.castSucc (Fin.last (q + 1)) i j = ioupPhi12 q L h (r, i) j
    have hblk := extractBlock_ltiTransition_ioupDrift_lt_last (q + 1) L h
      (r := r.castSucc) (by rw [Fin.val_castSucc]; exact r.isLt)
    simpa [Fin.val_castSucc, ioupPhi12_apply] using congr_fun (congr_fun hblk i) j
  · change NumericalAnalysis.extractBlock (ltiTransition (ioupDrift (q + 1) L) h)
      (Fin.last (q + 1)) c.castSucc i j = 0
    have hblk := extractBlock_ltiTransition_ioupDrift_last_lt (q + 1) L h
      (c := c.castSucc) (by rw [Fin.val_castSucc]; exact c.isLt)
    simpa using congr_fun (congr_fun hblk i) j
  · change NumericalAnalysis.extractBlock (ltiTransition (ioupDrift (q + 1) L) h)
      (Fin.last (q + 1)) (Fin.last (q + 1)) i j = NormedSpace.exp (h • L) i j
    rw [extractBlock_ltiTransition_ioupDrift_last_last]

/-- Block-index equivalence splitting `Fin (q + 1) × ι` into `(Fin ((q - 1) + 1) × ι) ⊕ ι` for
any positive smoothness order $q \ge 1$. -/
def ioupSplitEquivOfPos {ι : Type*} {q : ℕ} (hq : 1 ≤ q) :
    (Fin ((q - 1) + 1) × ι) ⊕ ι ≃ Fin (q + 1) × ι :=
  (ioupSplitEquiv (q - 1)).trans (Equiv.prodCongr (finCongr (by omega)) (Equiv.refl ι))

/-- **IOUP Transition Matrix Block Structure** stated directly for $1 \le q$ in terms of
`iwpDrift (q - 1)` and `ioupPhi12 (q - 1) L h`. -/
theorem ltiTransition_ioupDrift_eq_fromBlocks {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) (h : ℝ) :
    Matrix.reindex (ioupSplitEquivOfPos hq).symm (ioupSplitEquivOfPos hq).symm
        (ltiTransition (ioupDrift q L) h) =
      Matrix.fromBlocks (ltiTransition (iwpDrift (q - 1)) h) (ioupPhi12 (q - 1) L h)
        0 (NormedSpace.exp (h • L)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hq
  exact ltiTransition_ioupDrift_succ_eq_fromBlocks m L h

/-- **Van Loan Integral Representation of `ioupPhi12`**: for every $r \in \mathrm{Fin}(q + 1)$ and
$h \in \mathbb{R}$, the $r$-th spatial block of `ioupPhi12 q L h` equals
$\int_0^h \frac{(h - \tau)^{q - r}}{(q - r)!} \exp(\tau L)\, d\tau$. -/
theorem ioupPhi12_block_eq_vanLoan_integral (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ) (r : Fin (q + 1)) :
    (Matrix.of fun i j ↦ ioupPhi12 q L h (r, i) j) = Matrix.of fun i j ↦
      ∫ τ in (0 : ℝ)..h, ((h - τ) ^ (q - (r : ℕ)) / ((q - (r : ℕ)).factorial : ℝ)) *
        NormedSpace.exp (τ • L) i j := by
  set k := q - (r : ℕ)
  have hsub_idx : q + 1 - (r : ℕ) = k + 1 := by have := r.isLt; omega
  ext i j
  rw [Matrix.of_apply, Matrix.of_apply, ioupPhi12_apply, hsub_idx]; dsimp only
  by_cases hh : h = 0
  · subst hh; simp [zero_pow (Nat.succ_ne_zero k)]
  · rw [← phiIntegral_eq_phiSeries, phiIntegral_succ, Matrix.smul_apply, Matrix.of_apply,
      smul_eq_mul]
    have hflip := intervalIntegral.integral_comp_sub_left
      (fun τ : ℝ ↦ (τ ^ k / (k.factorial : ℝ)) * NormedSpace.exp ((h - τ) • L) i j) h
      (a := (0 : ℝ)) (b := h)
    simp only [sub_self, sub_zero, sub_sub_cancel] at hflip
    have hscale := intervalIntegral.integral_comp_mul_left
      (fun τ : ℝ ↦ (τ ^ k / (k.factorial : ℝ)) * NormedSpace.exp ((h - τ) • L) i j)
      (a := (0 : ℝ)) (b := (1 : ℝ)) (c := h) hh
    simp only [mul_zero, mul_one, smul_eq_mul] at hscale
    rw [hflip, show (∫ τ in (0 : ℝ)..h,
          (τ ^ k / (k.factorial : ℝ)) * NormedSpace.exp ((h - τ) • L) i j) =
        h * ∫ u in (0 : ℝ)..1,
          ((h * u) ^ k / (k.factorial : ℝ)) * NormedSpace.exp ((h - h * u) • L) i j by
      rw [hscale, mul_inv_cancel_left₀ hh],
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [show h - h * u = (1 - u) * h by ring, mul_smul, mul_pow, pow_succ']; ring

/-- **Matrix-Level Van Loan Integral Representation**: for every $q \in \mathbb{N}$, rate matrix
$L$, and step size $h \in \mathbb{R}$,
$\Phi_{12}(h) = \int_0^h \exp((h - \tau) A_{\mathrm{IWP}(d, q)}) E_q \exp(\tau L)\, d\tau$
entrywise. -/
theorem ioupPhi12_eq_vanLoan_matrix_integral (q : ℕ) (L : Matrix ι ι ℝ) (h : ℝ)
    (x : Fin (q + 1) × ι) (j : ι) :
    ioupPhi12 q L h x j =
      ∫ τ in (0 : ℝ)..h,
        (ltiTransition (iwpDrift (ι := ι) q) (h - τ) * iwpDiffusion (ι := ι) q *
          NormedSpace.exp (τ • L)) x j := by
  rcases x with ⟨r, i⟩
  have hblk := congr_fun (congr_fun (ioupPhi12_block_eq_vanLoan_integral q L h r) i) j
  simp only [Matrix.of_apply] at hblk
  rw [hblk]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  have hprod : ∀ k : ι,
      (ltiTransition (iwpDrift (ι := ι) q) (h - τ) * iwpDiffusion (ι := ι) q) (r, i) k =
        ((h - τ) ^ (q - (r : ℕ)) / ((q - (r : ℕ)).factorial : ℝ)) * (1 : Matrix ι ι ℝ) i k := by
    intro k
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.last q, k)]
    · rw [iwpDiffusion_apply, ite_eq_left_iff.mpr (fun h ↦ (h ⟨rfl, rfl⟩).elim), mul_one,
        ltiTransition_def]
      change NumericalAnalysis.extractBlock
        (NormedSpace.exp ((h - τ) • iwpDrift (ι := ι) q)) r (Fin.last q) i k = _
      have hr_le : (r : ℕ) ≤ (Fin.last q : ℕ) := by
        rw [Fin.val_last]; exact Nat.le_of_lt_succ r.isLt
      rw [extractBlock_exp_smul_iwpDrift, ite_eq_left_iff.mpr (fun h ↦ (h hr_le).elim),
        Fin.val_last, Matrix.smul_apply, smul_eq_mul]
    · intro y _ hy
      have hne : ¬ (y.1 = Fin.last q ∧ k = y.2) := fun ⟨h1, h2⟩ ↦ hy (Prod.ext h1 h2.symm)
      rw [iwpDiffusion_apply, ite_eq_right_iff.mpr (fun h ↦ (hne h).elim), mul_zero]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hprod i, Matrix.one_apply_eq, mul_one]
  · intro k _ hki
    rw [hprod k, Matrix.one_apply_ne hki.symm, mul_zero, zero_mul]
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

end IOUPTransitionStructure

/-! ### 4. Quadrature-QR Covariance Square-Roots and Scaled Gauss–Legendre Rules -/

section QuadratureQRSqrt

section GeneralQuadratureQR

variable {σ ν κ : Type*} [Fintype σ] [DecidableEq σ]

/-- Single quadrature summand $M_k = w_k \Phi(h - \tau_k) B B^\top \Phi(h - \tau_k)^\top$ in the
numerical approximation of `ltiNoiseCov A B h`. -/
noncomputable def quadCovSummand [Fintype ν] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h τ w : ℝ) : Matrix σ σ ℝ :=
  w • (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ)

/-- Definitional unfolding of `quadCovSummand`. -/
theorem quadCovSummand_def [Fintype ν] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h τ w : ℝ) :
    quadCovSummand A B h τ w =
      w • (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ) := rfl

@[simp, grind =]
theorem quadCovSummand_apply [Fintype ν] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h τ w : ℝ) (i j : σ) :
    quadCovSummand A B h τ w i j =
      w * (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ) i j := rfl

/-- Quadrature approximation $\widehat{Q}(h) = \sum_k M_k$ of the LTI SDE process noise covariance
`ltiNoiseCov A B h`. -/
noncomputable def quadCovApprox [Fintype ν] [Fintype κ] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h : ℝ) (τ w : κ → ℝ) : Matrix σ σ ℝ :=
  ∑ k : κ, quadCovSummand A B h (τ k) (w k)

/-- Definitional unfolding of `quadCovApprox`. -/
theorem quadCovApprox_def [Fintype ν] [Fintype κ] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h : ℝ) (τ w : κ → ℝ) :
    quadCovApprox A B h τ w = ∑ k : κ, quadCovSummand A B h (τ k) (w k) := rfl

/-- Summand square-root factor $\sqrt{M_k} = \sqrt{w_k} \Phi(h - \tau_k) B$ of shape
$\sigma \times \nu$. -/
noncomputable def quadCovSqrtSummand (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h τ w : ℝ) : Matrix σ ν ℝ :=
  Real.sqrt w • (ltiTransition A (h - τ) * B)

/-- Definitional unfolding of `quadCovSqrtSummand`. -/
theorem quadCovSqrtSummand_def (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h τ w : ℝ) :
    quadCovSqrtSummand A B h τ w = Real.sqrt w • (ltiTransition A (h - τ) * B) := rfl

@[simp, grind =]
theorem quadCovSqrtSummand_apply (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h τ w : ℝ)
    (i : σ) (j : ν) :
    quadCovSqrtSummand A B h τ w i j = Real.sqrt w * (ltiTransition A (h - τ) * B) i j := rfl

/-- For every nonnegative weight $w \ge 0$, `quadCovSqrtSummand A B h τ w` is an exact covariance
square-root of `quadCovSummand A B h τ w`. -/
theorem isCovSqrt_quadCovSqrtSummand [Fintype ν] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h τ : ℝ) {w : ℝ} (hw : 0 ≤ w) :
    IsCovSqrt (quadCovSummand A B h τ w) (quadCovSqrtSummand A B h τ w) :=
  (show IsCovSqrt (ltiTransition A (h - τ) * B * Bᵀ * (ltiTransition A (h - τ))ᵀ)
    (ltiTransition A (h - τ) * B) by
      simp [isCovSqrt_iff, Matrix.transpose_mul, Matrix.mul_assoc]).smul hw

/-- Transposed stacked square-root matrix
$\begin{bmatrix} \sqrt{M_1} & \cdots & \sqrt{M_m} \end{bmatrix}^\top$ of shape
$(\kappa \times \nu) \times \sigma$ passed to QR decomposition. -/
noncomputable def quadCovStackedFactor (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ)
    (h : ℝ) (τ w : κ → ℝ) : Matrix (κ × ν) σ ℝ :=
  Matrix.of fun kj i ↦ quadCovSqrtSummand A B h (τ kj.1) (w kj.1) i kj.2

/-- Definitional unfolding of `quadCovStackedFactor`. -/
theorem quadCovStackedFactor_def (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (τ w : κ → ℝ) :
    quadCovStackedFactor A B h τ w =
      Matrix.of fun kj i ↦ quadCovSqrtSummand A B h (τ kj.1) (w kj.1) i kj.2 := rfl

@[simp, grind =]
theorem quadCovStackedFactor_apply (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (τ w : κ → ℝ)
    (kj : κ × ν) (i : σ) :
    quadCovStackedFactor A B h τ w kj i = quadCovSqrtSummand A B h (τ kj.1) (w kj.1) i kj.2 := rfl

/-- Gram identity $S_{\mathrm{stack}}^\top S_{\mathrm{stack}} = \widehat{Q}(h)$ for nonnegative
quadrature weights. -/
theorem quadCovStackedFactor_transpose_mul_self [Fintype ν] [Fintype κ]
    (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (τ : κ → ℝ) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    (quadCovStackedFactor A B h τ w)ᵀ * quadCovStackedFactor A B h τ w =
      quadCovApprox A B h τ w := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, quadCovStackedFactor_apply,
    Fintype.sum_prod_type, quadCovApprox_def, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simpa only [Matrix.mul_apply, Matrix.transpose_apply] using
    congr_fun (congr_fun (isCovSqrt_quadCovSqrtSummand A B h (τ k) (hw k)) i₁) i₂

/-- **Quadrature-QR Covariance Square-Root Theorem**: if $X$ has orthonormal columns
(`X.IsUnitaryCols`) and $X R = \mathrm{quadCovStackedFactor}\,A\,B\,h\,\tau\,w$ with nonnegative
weights, then $R^\top$ is a covariance square-root of `quadCovApprox A B h τ w` and
`quadCovApprox A B h τ w` is positive semidefinite. -/
theorem isCovSqrt_quadCovApprox_of_qr {ρ : Type*} [Fintype ν] [Fintype κ] [Fintype ρ]
    [DecidableEq ρ] (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (τ : κ → ℝ) {w : κ → ℝ}
    (hw : ∀ k, 0 ≤ w k) {X : Matrix (κ × ν) ρ ℝ} {R : Matrix ρ σ ℝ}
    (hX : X.IsUnitaryCols) (hQR : X * R = quadCovStackedFactor A B h τ w) :
    IsCovSqrt (quadCovApprox A B h τ w) Rᵀ ∧ (quadCovApprox A B h τ w).PosSemidef := by
  have hX' : Xᵀ * X = 1 := by
    simpa [Matrix.isUnitaryCols_iff, Matrix.conjTranspose_eq_transpose_of_trivial] using hX
  have hcov : IsCovSqrt (quadCovApprox A B h τ w) Rᵀ := by
    rw [← quadCovStackedFactor_transpose_mul_self A B h τ hw,
      ← Matrix.transpose_transpose (quadCovStackedFactor A B h τ w)]
    exact isCovSqrt_transpose_of_qr (quadCovStackedFactor A B h τ w)ᵀ X R hX'
      (by rwa [Matrix.transpose_transpose])
  exact ⟨hcov, hcov.posSemidef⟩

/-- **Constructive Existence of Quadrature-QR Covariance Square-Roots**: for any nonnegative
quadrature weights, Householder QR (`Matrix.exists_qr_factorization`) produces an orthogonal factor
$X$ and an upper-trapezoidal factor $R$ with nonnegative diagonal entries (in canonical `Fin`
coordinates) such that $R^\top$ is a covariance square-root of `quadCovApprox A B h τ w`. -/
theorem exists_quadCovApprox_qr_sqrt [Fintype ν] [DecidableEq ν] [Fintype κ] [DecidableEq κ]
    (A : Matrix σ σ ℝ) (B : Matrix σ ν ℝ) (h : ℝ) (τ : κ → ℝ) {w : κ → ℝ} (hw : ∀ k, 0 ≤ w k) :
    ∃ (X : Matrix (κ × ν) (κ × ν) ℝ) (R : Matrix (κ × ν) σ ℝ),
      X.IsUnitaryCols ∧ X * R = quadCovStackedFactor A B h τ w ∧
        (Matrix.reindex (Fintype.equivFin (κ × ν)) (Fintype.equivFin σ) R).IsUpperTrapezoidal ∧
        (∀ i : Fin (Fintype.card (κ × ν)), ∀ j : Fin (Fintype.card σ),
          (i : ℕ) = (j : ℕ) →
            0 ≤ Matrix.reindex (Fintype.equivFin (κ × ν)) (Fintype.equivFin σ) R i j) ∧
        IsCovSqrt (quadCovApprox A B h τ w) Rᵀ ∧ (quadCovApprox A B h τ w).PosSemidef := by
  let e₁ : κ × ν ≃ Fin (Fintype.card (κ × ν)) := Fintype.equivFin (κ × ν)
  let e₂ : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  let M := quadCovStackedFactor A B h τ w
  obtain ⟨Q₀, hQ₀, R₀, hR₀_trap, hR₀_diag, hM₀⟩ :=
    Matrix.exists_qr_factorization (Matrix.reindex e₁ e₂ M)
  let X : Matrix (κ × ν) (κ × ν) ℝ := Matrix.reindex e₁.symm e₁.symm Q₀
  let R : Matrix (κ × ν) σ ℝ := Matrix.reindex e₁.symm e₂.symm R₀
  have hR_eq : Matrix.reindex e₁ e₂ R = R₀ := by ext a b; simp [R]
  have hX : X.IsUnitaryCols := by
    have hQ₀_col : Q₀ᴴ * Q₀ = 1 :=
      Matrix.isUnitaryCols_iff.mp (Matrix.IsUnitaryCols.of_mem_unitaryGroup hQ₀)
    rw [Matrix.isUnitaryCols_iff]
    calc Xᴴ * X = Matrix.reindex e₁.symm e₁.symm Q₀ᴴ * Matrix.reindex e₁.symm e₁.symm Q₀ := by
          rw [Matrix.conjTranspose_reindex]
      _ = Matrix.reindex e₁.symm e₁.symm (Q₀ᴴ * Q₀) := by
          simp [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = 1 := by rw [hQ₀_col]; simp
  have hQR : X * R = M := by
    calc X * R = Matrix.reindex e₁.symm e₂.symm (Q₀ * R₀) := by
          simp [X, R, Matrix.reindex_apply, Matrix.submatrix_mul_equiv]
      _ = Matrix.reindex e₁.symm e₂.symm (Matrix.reindex e₁ e₂ M) := by rw [← hM₀]
      _ = M := by ext x y; simp
  obtain ⟨hcov, hpsd⟩ := isCovSqrt_quadCovApprox_of_qr A B h τ hw hX hQR
  exact ⟨X, R, hX, hQR, hR_eq.symm ▸ hR₀_trap, hR_eq.symm ▸ hR₀_diag, hcov, hpsd⟩

end GeneralQuadratureQR

section ScaledGaussLegendre

/-- Scaled $q$-point Gauss–Legendre quadrature nodes on $[0, h]$ (`1 ≤ q`), obtained from
`Quadrature.gaussLegendreUnitRule (q - 1)`. -/
noncomputable def gaussLegendreScaledNodes {q : ℕ} (hq : 1 ≤ q) (h : ℝ) (k : Fin q) : ℝ :=
  h * (Quadrature.gaussLegendreUnitRule (q - 1)).nodes ⟨k, by omega⟩

/-- Definitional unfolding of `gaussLegendreScaledNodes`. -/
theorem gaussLegendreScaledNodes_def {q : ℕ} (hq : 1 ≤ q) (h : ℝ) (k : Fin q) :
    gaussLegendreScaledNodes hq h k =
      h * (Quadrature.gaussLegendreUnitRule (q - 1)).nodes ⟨k, by omega⟩ := rfl

/-- Scaled $q$-point Gauss–Legendre quadrature weights on $[0, h]$ (`1 ≤ q`). -/
noncomputable def gaussLegendreScaledWeights {q : ℕ} (hq : 1 ≤ q) (h : ℝ) (k : Fin q) : ℝ :=
  h * (Quadrature.gaussLegendreUnitRule (q - 1)).weights ⟨k, by omega⟩

/-- Definitional unfolding of `gaussLegendreScaledWeights`. -/
theorem gaussLegendreScaledWeights_def {q : ℕ} (hq : 1 ≤ q) (h : ℝ) (k : Fin q) :
    gaussLegendreScaledWeights hq h k =
      h * (Quadrature.gaussLegendreUnitRule (q - 1)).weights ⟨k, by omega⟩ := rfl

/-- For every nonnegative step size $h \ge 0$, all scaled $q$-node Gauss–Legendre nodes lie in
$[0, h]$. -/
theorem gaussLegendreScaledNodes_mem_Icc {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 ≤ h) (k : Fin q) :
    gaussLegendreScaledNodes hq h k ∈ Set.Icc 0 h := by
  obtain ⟨h0, h1⟩ := Quadrature.gaussLegendreUnitNodes_mem_Icc (q - 1) ⟨k, by omega⟩
  exact ⟨mul_nonneg hh h0, (mul_le_mul_of_nonneg_left h1 hh).trans_eq (mul_one h)⟩

/-- For every strictly positive step size $h > 0$, all scaled $q$-node Gauss–Legendre weights are
strictly positive. -/
theorem gaussLegendreScaledWeights_pos {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 < h) (k : Fin q) :
    0 < gaussLegendreScaledWeights hq h k :=
  mul_pos hh (Quadrature.isPositive_gaussLegendreUnitRule (q - 1) ⟨k, by omega⟩)

/-- For every nonnegative step size $h \ge 0$, all scaled $q$-node Gauss–Legendre weights are
nonnegative. -/
theorem gaussLegendreScaledWeights_nonneg {q : ℕ} (hq : 1 ≤ q) {h : ℝ} (hh : 0 ≤ h) (k : Fin q) :
    0 ≤ gaussLegendreScaledWeights hq h k :=
  mul_nonneg hh (Quadrature.isPositive_gaussLegendreUnitRule (q - 1) ⟨k, by omega⟩).le

/-- The scaled $q$-node Gauss–Legendre weights sum identically to the step size $h$. -/
@[simp]
theorem sum_gaussLegendreScaledWeights {q : ℕ} (hq : 1 ≤ q) (h : ℝ) :
    ∑ k : Fin q, gaussLegendreScaledWeights hq h k = h := by
  simp only [gaussLegendreScaledWeights_def, ← Finset.mul_sum]
  have hsum : ∑ k : Fin q, (Quadrature.gaussLegendreUnitRule (q - 1)).weights ⟨k, by omega⟩ =
      ∑ j : Fin ((q - 1) + 1), (Quadrature.gaussLegendreUnitRule (q - 1)).weights j :=
    Fintype.sum_equiv (finCongr (by omega)) _ _ fun _ ↦ rfl
  rw [hsum, (Quadrature.isExactOfDegree_gaussLegendreUnitRule (q - 1)).sum_weights, mul_one]

/-- **IOUP Gauss–Legendre Quadrature-QR Square-Root Existence**: for any $q \ge 1$, rate matrix
$L$, and step size $h \ge 0$, the $q$-node Gauss–Legendre quadrature rule on $[0, h]$ admits an
explicit QR covariance square-root $R^\top$ with upper-trapezoidal, nonnegative-diagonal factor $R$
for the IOUP process noise covariance approximation. -/
theorem exists_ioup_gaussLegendre_qr_sqrt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) {h : ℝ} (hh : 0 ≤ h) :
    ∃ (X : Matrix (Fin q × ι) (Fin q × ι) ℝ) (R : Matrix (Fin q × ι) (Fin (q + 1) × ι) ℝ),
      X.IsUnitaryCols ∧
      X * R = quadCovStackedFactor (ioupDrift q L) (ioupDiffusion q) h
        (gaussLegendreScaledNodes hq h) (gaussLegendreScaledWeights hq h) ∧
      (Matrix.reindex (Fintype.equivFin (Fin q × ι))
        (Fintype.equivFin (Fin (q + 1) × ι)) R).IsUpperTrapezoidal ∧
      (∀ i : Fin (Fintype.card (Fin q × ι)), ∀ j : Fin (Fintype.card (Fin (q + 1) × ι)),
        (i : ℕ) = (j : ℕ) →
          0 ≤ Matrix.reindex (Fintype.equivFin (Fin q × ι))
            (Fintype.equivFin (Fin (q + 1) × ι)) R i j) ∧
      IsCovSqrt (quadCovApprox (ioupDrift q L) (ioupDiffusion q) h
        (gaussLegendreScaledNodes hq h) (gaussLegendreScaledWeights hq h)) Rᵀ ∧
      (quadCovApprox (ioupDrift q L) (ioupDiffusion q) h
        (gaussLegendreScaledNodes hq h) (gaussLegendreScaledWeights hq h)).PosSemidef :=
  exists_quadCovApprox_qr_sqrt (ioupDrift q L) (ioupDiffusion q) h
    (gaussLegendreScaledNodes hq h) (gaussLegendreScaledWeights_nonneg hq hh)

end ScaledGaussLegendre

end QuadratureQRSqrt

/-! ### 5. Probabilistic Exponential Integrators and Default `EKL` Linearization -/

section ProbabilisticExponentialIntegrator

/-- Constant spatial Jacobian approximation $F_y(y, t) = L$ defining the `EKL` linearization of a
semilinear ODE. -/
def eklJacobian {ι : Type*} (L : Matrix ι ι ℝ) : (ι → ℝ) → ℝ → Matrix ι ι ℝ := fun _ _ ↦ L

/-- Definitional unfolding of `eklJacobian`. -/
theorem eklJacobian_def {ι : Type*} (L : Matrix ι ι ℝ) : eklJacobian L = fun _ _ ↦ L := rfl

@[simp, grind =]
theorem eklJacobian_apply {ι : Type*} (L : Matrix ι ι ℝ) (y : ι → ℝ) (t : ℝ) :
    eklJacobian L y t = L := rfl

section PEIFilter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Constant linearized observation matrix $H = E_1 - L E_0$ of the `EKL` probabilistic exponential
integrator. -/
def peiObsMatrix {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) : Matrix ι (Fin (q + 1) × ι) ℝ :=
  ekfObsMatrix hq L

/-- Definitional unfolding of `peiObsMatrix`. -/
theorem peiObsMatrix_def {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) :
    peiObsMatrix hq L = ekfObsMatrix hq L := rfl

@[simp, grind =]
theorem peiObsMatrix_mulVec {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ) (Y : Fin (q + 1) × ι → ℝ) :
    peiObsMatrix hq L *ᵥ Y =
      NumericalAnalysis.extractBlockVec Y ⟨1, Nat.lt_succ_of_le hq⟩ -
        L *ᵥ NumericalAnalysis.extractBlockVec Y 0 :=
  ekfObsMatrix_mulVec hq L Y

/-- Single-step probabilistic exponential integrator transition advancing $(\mu_n, P_n)$ across
step size $h$ to `tNext` under the $q$-times IOUP prior with rate $L$, nonlinearity $N$, diffusion
scale $\kappa$, and Jacobian rule `jac`. -/
noncomputable def peiStep {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ h : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  ekfStep hq (semilinearField L N) (ltiTransition (ioupDrift q L) h)
    (ltiNoiseCov (ioupDrift q L) (ioupDiffusion q) h) κ jac tNext state

/-- Definitional unfolding of `peiStep`. -/
theorem peiStep_def {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ h : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiStep hq L N κ h jac tNext state =
      ekfStep hq (semilinearField L N) (ltiTransition (ioupDrift q L) h)
        (ltiNoiseCov (ioupDrift q L) (ioupDiffusion q) h) κ jac tNext state := rfl

/-- Multi-step probabilistic exponential integrator filter pass over a time grid `t : ℕ → ℝ`
starting from `init = (μ₀, P₀)`. -/
noncomputable def peiFilterRun {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ℕ → (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  ekfFilterRun hq (semilinearField L N)
    (fun n ↦ ltiTransition (ioupDrift q L) (t (n + 1) - t n))
    (fun n ↦ ltiNoiseCov (ioupDrift q L) (ioupDiffusion q) (t (n + 1) - t n)) κ jac t init

/-- Definitional unfolding of `peiFilterRun`. -/
theorem peiFilterRun_def {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiFilterRun hq L N κ jac t init =
      ekfFilterRun hq (semilinearField L N)
        (fun n ↦ ltiTransition (ioupDrift q L) (t (n + 1) - t n))
        (fun n ↦ ltiNoiseCov (ioupDrift q L) (ioupDiffusion q) (t (n + 1) - t n)) κ jac t init :=
  rfl

@[simp, grind =]
theorem peiFilterRun_zero {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiFilterRun hq L N κ jac t init 0 = init := rfl

@[simp, grind =]
theorem peiFilterRun_succ {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (jac : (ι → ℝ) → ℝ → Matrix ι ι ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    peiFilterRun hq L N κ jac t init (n + 1) =
      peiStep hq L N κ (t (n + 1) - t n) jac (t (n + 1)) (peiFilterRun hq L N κ jac t init n) :=
  rfl

/-- Default single-step `EKL` probabilistic exponential integrator (`jac = eklJacobian L`). -/
noncomputable def peiEklStep {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ h : ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  peiStep hq L N κ h (eklJacobian L) tNext state

/-- Definitional unfolding of `peiEklStep`. -/
theorem peiEklStep_def {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ h : ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiEklStep hq L N κ h tNext state = peiStep hq L N κ h (eklJacobian L) tNext state := rfl

/-- Explicit state-moment formula for `peiEklStep` using the constant observation matrix
`peiObsMatrix hq L`. -/
theorem peiEklStep_eq {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ h : ℝ) (tNext : ℝ)
    (state : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiEklStep hq L N κ h tNext state =
      let μPred := ekfPredictMean (ltiTransition (ioupDrift q L) h) state.1
      let Ppred := ekfPredictCov (ltiTransition (ioupDrift q L) h)
        (ltiNoiseCov (ioupDrift q L) (ioupDiffusion q) h) κ state.2
      let H := peiObsMatrix hq L
      (ekfCorrectMean hq (semilinearField L N) H μPred Ppred tNext, ekfCorrectCov H Ppred) := rfl

/-- Default multi-step `EKL` probabilistic exponential integrator filter pass
(`jac = eklJacobian L`). -/
noncomputable def peiEklFilterRun {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    ℕ → (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ :=
  peiFilterRun hq L N κ (eklJacobian L) t init

/-- Definitional unfolding of `peiEklFilterRun`. -/
theorem peiEklFilterRun_def {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiEklFilterRun hq L N κ t init = peiFilterRun hq L N κ (eklJacobian L) t init := rfl

@[simp, grind =]
theorem peiEklFilterRun_zero {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) :
    peiEklFilterRun hq L N κ t init 0 = init := rfl

@[simp, grind =]
theorem peiEklFilterRun_succ {q : ℕ} (hq : 1 ≤ q) (L : Matrix ι ι ℝ)
    (N : (ι → ℝ) → ℝ → (ι → ℝ)) (κ : ℝ) (t : ℕ → ℝ)
    (init : (Fin (q + 1) × ι → ℝ) × Matrix (Fin (q + 1) × ι) (Fin (q + 1) × ι) ℝ) (n : ℕ) :
    peiEklFilterRun hq L N κ t init (n + 1) =
      peiEklStep hq L N κ (t (n + 1) - t n) (t (n + 1)) (peiEklFilterRun hq L N κ t init n) := rfl

/-- Non-degenerate intended-domain witness on `Fin 2` ($q = 1$, $d = 2$) with damped rate matrix
$L = -I$, unit step $h = 1$, and positive definite prior covariance $I$: the IOUP transition matrix
is invertible, the IOUP process noise covariance is positive semidefinite, the `EKL` innovation
covariance is invertible, and the `peiEklStep` posterior covariance is positive semidefinite and
annihilates `peiObsMatrix le_rfl L`. -/
theorem exists_peiEkl_step_witness :
    let L : Matrix (Fin 2) (Fin 2) ℝ := -1
    let Φ := ltiTransition (ioupDrift 1 L) 1
    let Q := ltiNoiseCov (ioupDrift 1 L) (ioupDiffusion 1) 1
    let Ppred := ekfPredictCov Φ Q 1 1
    let H := peiObsMatrix le_rfl L
    L ≠ 0 ∧ IsUnit Φ ∧ Q.PosSemidef ∧ IsUnit (ekfInnovCov H Ppred) ∧
      (ekfCorrectCov H Ppred).PosSemidef ∧ H * ekfCorrectCov H Ppred = 0 := by
  intro L Φ Q Ppred H
  have hL : L ≠ 0 := fun h0 ↦ by have h := congr_fun (congr_fun h0 0) 0; norm_num [L] at h
  have hQ : Q.PosSemidef := posSemidef_ltiNoiseCov _ _ zero_le_one
  have hΦ : IsUnit Φ := isUnit_ltiTransition _ 1
  have hPpred_pd : Ppred.PosDef := by
    have hdet : IsUnit Φ.det := (Matrix.isUnit_iff_isUnit_det Φ).mp hΦ
    have hHerm : (Φ * (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) * Φᵀ).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr <| by
        rw [Matrix.IsSymm, Matrix.mul_one, Matrix.transpose_mul, Matrix.transpose_transpose]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_).add_posSemidef
      (hQ.smul (by positivity))
    have hne : Φᵀ *ᵥ x ≠ 0 := fun h0 ↦ hx <| by
      have h1 := congr_arg (Φᵀ⁻¹ *ᵥ ·) h0
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Φᵀ (by simpa using hdet),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have heq : star x ⬝ᵥ ((Φ * 1 * Φᵀ) *ᵥ x) =
        star (Φᵀ *ᵥ x) ⬝ᵥ ((1 : Matrix _ _ ℝ) *ᵥ (Φᵀ *ᵥ x)) := by
      simp only [star_trivial, Matrix.mul_one, Matrix.one_mulVec]
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
    exact heq ▸ Matrix.PosDef.one.dotProduct_mulVec_pos hne
  have hS : IsUnit (ekfInnovCov H Ppred) := by
    have hHermS : (ekfInnovCov H Ppred).IsHermitian := Matrix.isHermitian_iff_isSymm.mpr <| by
      rw [ekfInnovCov_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hPpred_pd.isHermitian.isSymm.eq, Matrix.mul_assoc]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos hHermS fun v hv ↦ ?_).isUnit
    have hv' : Hᵀ *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      have h1 := congr_arg (selectMatrix (ι := Fin 2) 1 1 *ᵥ ·) h0
      have hprod : selectMatrix 1 1 * Hᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
        simp only [H, peiObsMatrix_def, ekfObsMatrix_def, Matrix.transpose_sub,
          Matrix.transpose_mul, Matrix.mul_sub, ← Matrix.mul_assoc, selectMatrix_mul_transpose,
          Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, Matrix.zero_mul, sub_zero]
        rfl
      rwa [Matrix.mulVec_mulVec, hprod, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
    have heq : star v ⬝ᵥ (ekfInnovCov H Ppred *ᵥ v) = star (Hᵀ *ᵥ v) ⬝ᵥ (Ppred *ᵥ (Hᵀ *ᵥ v)) := by
      simp only [ekfInnovCov_def, star_trivial, Matrix.mul_assoc]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.mulVec_transpose]
    exact heq ▸ hPpred_pd.dotProduct_mulVec_pos hv'
  exact ⟨hL, hΦ, hQ, hS, posSemidef_ekfCorrectCov hPpred_pd.posSemidef hS,
    obs_mul_ekfCorrectCov_eq_zero hS⟩

end PEIFilter

end ProbabilisticExponentialIntegrator

end Papers.arxiv_2305_14978
