module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniela Calvetti, Erkki Somersalo,
   "Computationally efficient sampling methods for sparsity promoting hierarchical Bayesian
   models", arXiv:2303.16988, https://arxiv.org/abs/2303.16988. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Basis.Fin
public import Mathlib.LinearAlgebra.Determinant
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import Papers.arxiv_2303_16988.HierarchicalModel

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.MeasureTheory.Measure.PowerBias
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Distributions.Gamma.PowerBias
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# White-Noise Reparametrization, Jacobian Analysis, and pCN Posterior Stationarity

This module formalizes under standard Lean axioms the $(v, \tau)$ white-noise coordinate
reparametrization of sparsity-promoting hierarchical Bayesian models, its $2 \times 2$ block
Jacobian matrix and determinant, the reparametrized Gibbs potential $\Phi(v, \tau)$ and its four
canonical hypermodel specializations ($r = 1, -1, 1/2, -1/2$), the exact measure-theoretic
pushforward from the reparametrized posterior to the scaled hierarchical posterior, and detailed
balance and stationarity of preconditioned Crank–Nicolson (pCN) and general white-noise-reversible
Metropolis–Hastings kernels from Sections 3.3 and 4.3 of Calvetti and Somersalo
(`arXiv:2303.16988`).

## Main declarations

* `Papers.arxiv_2303_16988.reparamCoordLambda`, `Papers.arxiv_2303_16988.reparamCoordXi`,
  `Papers.arxiv_2303_16988.coordReparamMap`, `Papers.arxiv_2303_16988.reparamLambda`,
  `Papers.arxiv_2303_16988.reparamXi`, `Papers.arxiv_2303_16988.reparamMap`: scalar and
  $n$-dimensional $(v, \tau) \mapsto (\xi, \lambda)$ reparametrization maps, inverse-squared
  identities, sign-flip bimodality, and injectivity on each open half-plane $\tau > 0$ and
  $\tau < 0$.
* `Papers.arxiv_2303_16988.reparamPlaneMap`, `Papers.arxiv_2303_16988.reparamJacobianMatrix`,
  `Papers.arxiv_2303_16988.reparamJacobianCLM`,
  `Papers.arxiv_2303_16988.hasFDerivAt_reparamPlaneMap`,
  `Papers.arxiv_2303_16988.det_reparamJacobianCLM`,
  `Papers.arxiv_2303_16988.det_fderiv_reparamPlaneMap`: Fréchet differentiability of the planar
  transformation $(\tau_j, v_j) \mapsto (\lambda_j, \xi_j)$ for $\tau_j \neq 0$, its four partial
  derivatives, and its exact Jacobian determinant
  $(2^{1 - 3 / (2 r)} / r) |\tau_j|^{3 / r} / \tau_j$.
* `Papers.arxiv_2303_16988.displayedJacobianDet`,
  `Papers.arxiv_2303_16988.det_fderiv_reparamPlaneMap_ne_displayedJacobianDet_one_half`:
  comparison with the displayed prefactor $(2^{1 - 3 r / 2} / r) |\tau_j|^{3 / r} / \tau_j$,
  agreement at $r = \pm 1$, and explicit counterexample at $r = 1 / 2$.
* `Papers.arxiv_2303_16988.reparamPotential`,
  `Papers.arxiv_2303_16988.prod_abs_jacobian_mul_scaledPosteriorUnnormPDF_eq`,
  `Papers.arxiv_2303_16988.reparamPotential_one`,
  `Papers.arxiv_2303_16988.reparamPotential_neg_one`,
  `Papers.arxiv_2303_16988.reparamPotential_one_half`,
  `Papers.arxiv_2303_16988.reparamPotential_neg_one_half`: reparametrized potential
  $\Phi(v, \tau)$, pointwise Lebesgue density factorization against the $2n$-dimensional standard
  Gaussian density, and specializations to $r = 1, -1, 1/2, -1/2$ together with physical coordinate
  recovery formulas.
* `Papers.arxiv_2303_16988.whiteNoiseMeasure`,
  `Papers.arxiv_2303_16988.reparametrizedPosteriorMeasure`,
  `Papers.arxiv_2303_16988.integrable_exp_neg_reparamPotential`,
  `Papers.arxiv_2303_16988.isProbabilityMeasure_reparametrizedPosteriorMeasure`,
  `Papers.arxiv_2303_16988.reparametrizedPosteriorMeasure_map_reparamMap`: product standard
  Gaussian reference law on $\mathbb{R}^n \times \mathbb{R}^n$, normalizability of the
  reparametrized Gibbs posterior for $\beta > 0$, and exact measure pushforward onto
  `scaledPosteriorMeasure`.
* `Papers.arxiv_2303_16988.reparamPCNKernel`,
  `Papers.arxiv_2303_16988.isReversible_reparamPCNKernel`,
  `Papers.arxiv_2303_16988.invariant_reparamPCNKernel`,
  `Papers.arxiv_2303_16988.isReversible_acceptRejectKernel_reparamPotential`,
  `Papers.arxiv_2303_16988.invariant_acceptRejectKernel_reparamPotential`: reversibility and
  stationarity of both the standard white-noise pCN kernel and any white-noise-reversible
  Metropolis–Hastings proposal kernel with respect to `reparametrizedPosteriorMeasure`.

## Source correspondence

* Section 3.3 (`UQ_hypermodels_final_Submission_Arxiv2.tex`, lines 327–334, 351–354) and
  Section 4.3 (line 503): `reparamCoordLambda`, `reparamCoordXi`,
  `reparamCoordXi_eq_mul_sqrt_reparamCoordLambda`, `reparamCoordLambda_pos`,
  `sq_reparamCoordXi_div_reparamCoordLambda`, `two_mul_reparamCoordLambda_rpow`,
  `reparamCoordLambda_neg`, `reparamCoordXi_neg`, `injOn_coordReparamMap_pos`,
  `injOn_coordReparamMap_neg`, `reparamLambda`, `reparamXi`, `reparamMap`.
* Section 3.3 (lines 335–341): `reparamPlaneMap`, `reparamJacobianMatrix`, `reparamJacobianCLM`,
  `hasFDerivAt_reparamPlaneMap`, `det_reparamJacobianCLM`, `det_fderiv_reparamPlaneMap`.
* Section 3.3 (lines 343–375) and Section 4.3 (lines 505, 551, 576): `reparamPotential`,
  `prod_abs_jacobian_mul_scaledPosteriorUnnormPDF_eq`,
  `prod_abs_det_fderiv_mul_scaledPosteriorUnnormPDF_eq`, `reparamXi_one`, `reparamPotential_one`,
  `fromNondim_reparamMap_one_fst_apply`, `fromNondim_reparamMap_one_snd_apply`,
  `reparamXi_neg_one_apply`, `reparamPotential_neg_one`, `reparamXi_one_half`,
  `reparamPotential_one_half`, `reparamXi_neg_one_half_apply`, `reparamPotential_neg_one_half`.
* Sections 3.2–3.3 (lines 307–358): `whiteNoiseMeasure`, `reparametrizedPosteriorMeasure`,
  `integrable_exp_neg_reparamPotential`, `gibbsPartition_reparamPotential_pos`,
  `isProbabilityMeasure_reparametrizedPosteriorMeasure`,
  `reparametrizedPosteriorMeasure_map_reparamMap`, `reparamPCNKernel`,
  `isMarkovKernel_reparamPCNKernel`, `isReversible_reparamPCNKernel`,
  `invariant_reparamPCNKernel`, `isMarkovKernel_acceptRejectKernel_reparamPotential`,
  `isReversible_acceptRejectKernel_reparamPotential`,
  `invariant_acceptRejectKernel_reparamPotential`.

## Formalization Notes

* **Exponent of $2$ in the Jacobian determinant prefactor**
  (`UQ_hypermodels_final_Submission_Arxiv2.tex`, `arXiv:2303.16988`, Section 3.3, line 340):
  Multiplying the diagonal entries $(2 / (r \, 2^{1/r})) |\tau_j|^{2/r} / \tau_j$ and
  $|\tau_j|^{1/r} / 2^{1/(2r)}$ of the lower-triangular $2 \times 2$ Jacobian matrix gives the
  constant factor $2^{1 - 1/r - 1/(2r)} / r = 2^{1 - 3/(2r)} / r$ rather than the displayed
  expression $2^{1 - 3r/2} / r$. The two prefactors coincide when $r = \pm 1$
  (`displayedJacobianDet_one`, `displayedJacobianDet_neg_one`), and because the $r, \beta$-dependent
  prefactor is a constant multiplicative factor in $(v, \tau)$, the proportionality relation for the
  posterior density and potential $\Phi(v, \tau)$ in lines 349–357 is unaffected. For $r = 1/2$,
  $\tau_j = 1$, $v_j = 0$, the exact determinant equals $1/2$
  (`det_fderiv_reparamPlaneMap_one_half`) whereas the displayed formula evaluates to
  $2 \cdot 2^{1/4} \neq 1/2$ (`det_fderiv_reparamPlaneMap_ne_displayedJacobianDet_one_half`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal RealInnerProductSpace Matrix

namespace Papers.arxiv_2303_16988

/-! ### Section 3.3: Scalar and vector $(v, \tau)$ reparametrization -/

/-- Scalar variance reparametrization $\lambda(\tau) = (\tau^2 / 2)^{1/r}$. -/
def reparamCoordLambda (r τ : ℝ) : ℝ := (τ ^ 2 / 2) ^ (1 / r)

/-- Defining formula for `reparamCoordLambda`. -/
theorem reparamCoordLambda_def (r : ℝ) :
    reparamCoordLambda r = fun τ ↦ (τ ^ 2 / 2) ^ (1 / r) := by rfl

/-- Pointwise evaluation of `reparamCoordLambda`. -/
@[simp, grind =]
theorem reparamCoordLambda_apply (r τ : ℝ) :
    reparamCoordLambda r τ = (τ ^ 2 / 2) ^ (1 / r) := by rfl

/-- Nonnegativity of `reparamCoordLambda` for all $r, \tau \in \mathbb{R}$. -/
theorem reparamCoordLambda_nonneg (r τ : ℝ) : 0 ≤ reparamCoordLambda r τ :=
  Real.rpow_nonneg (by positivity) _

/-- Strict positivity of `reparamCoordLambda` whenever $\tau \neq 0$. -/
theorem reparamCoordLambda_pos {r τ : ℝ} (hτ : τ ≠ 0) : 0 < reparamCoordLambda r τ :=
  Real.rpow_pos_of_pos (div_pos (sq_pos_of_ne_zero hτ) two_pos) _

/-- Representation of `reparamCoordLambda` as $|\tau|^{2/r} / 2^{1/r}$ for $\tau \neq 0$. -/
theorem reparamCoordLambda_eq_abs_rpow_div (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    reparamCoordLambda r τ = |τ| ^ (2 / r) / (2 : ℝ) ^ (1 / r) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  rw [reparamCoordLambda_apply, ← sq_abs, Real.div_rpow (sq_nonneg |τ|) two_pos.le,
    ← Real.rpow_natCast |τ| 2, ← Real.rpow_mul habs.le]
  congr 2; ring

/-- Logarithm of `reparamCoordLambda` for $\tau \neq 0$. -/
theorem log_reparamCoordLambda (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    Real.log (reparamCoordLambda r τ) = (2 / r) * Real.log |τ| - (1 / r) * Real.log 2 := by
  have hdiv_pos : 0 < τ ^ 2 / 2 := div_pos (sq_pos_of_ne_zero hτ) two_pos
  rw [reparamCoordLambda_apply, Real.log_rpow hdiv_pos,
    Real.log_div (sq_pos_of_ne_zero hτ).ne' two_pos.ne', ← sq_abs, Real.log_pow]
  push_cast; ring

/-- Measurability of `reparamCoordLambda r`. -/
@[fun_prop]
theorem measurable_reparamCoordLambda (r : ℝ) : Measurable (reparamCoordLambda r) :=
  ((measurable_id.pow_const 2).div_const 2).pow_const (1 / r)

/-- Scalar signal reparametrization $\xi(v, \tau) = v |\tau|^{1/r} / 2^{1/(2r)}$. -/
def reparamCoordXi (r v τ : ℝ) : ℝ := v * |τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r))

/-- Defining formula for `reparamCoordXi`. -/
theorem reparamCoordXi_def (r : ℝ) :
    reparamCoordXi r = fun v τ ↦ v * |τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r)) := by rfl

/-- Pointwise evaluation of `reparamCoordXi`. -/
@[simp, grind =]
theorem reparamCoordXi_apply (r v τ : ℝ) :
    reparamCoordXi r v τ = v * |τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r)) := by rfl

/-- `reparamCoordXi` vanishes at $v = 0$. -/
theorem reparamCoordXi_zero_left (r τ : ℝ) : reparamCoordXi r 0 τ = 0 := by simp

/-- Joint measurability of `(v, τ) ↦ reparamCoordXi r v τ`. -/
@[fun_prop]
theorem measurable_reparamCoordXi (r : ℝ) :
    Measurable (fun p : ℝ × ℝ ↦ reparamCoordXi r p.1 p.2) :=
  (measurable_fst.mul ((continuous_abs.measurable.comp measurable_snd).pow_const
    (1 / r))).div_const _

/-- Square-root factorization $\xi(v, \tau) = v \sqrt{\lambda(\tau)}$ for $\tau \neq 0$. -/
theorem reparamCoordXi_eq_mul_sqrt_reparamCoordLambda {r τ : ℝ} (v : ℝ) (hτ : τ ≠ 0) :
    reparamCoordXi r v τ = v * √(reparamCoordLambda r τ) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  have hexp : (2 : ℝ) * (1 / (2 * r)) = 1 / r := by
    by_cases hr : r = 0
    · simp [hr]
    · field_simp
  rw [reparamCoordXi_apply, reparamCoordLambda_apply, ← sq_abs, Real.sqrt_eq_rpow,
    ← Real.rpow_mul (by positivity), show (1 / r) * (1 / 2) = 1 / (2 * r) by ring,
    Real.div_rpow (sq_nonneg |τ|) two_pos.le, ← Real.rpow_natCast |τ| 2,
    ← Real.rpow_mul habs.le, Nat.cast_two, hexp, mul_div_assoc]

/-- Inverse ratio identity $\xi(v, \tau)^2 / \lambda(\tau) = v^2$ for $\tau \neq 0$. -/
theorem sq_reparamCoordXi_div_reparamCoordLambda {r τ : ℝ} (v : ℝ) (hτ : τ ≠ 0) :
    (reparamCoordXi r v τ) ^ 2 / reparamCoordLambda r τ = v ^ 2 := by
  have hlam : 0 < reparamCoordLambda r τ := reparamCoordLambda_pos hτ
  rw [reparamCoordXi_eq_mul_sqrt_reparamCoordLambda v hτ, mul_pow, Real.sq_sqrt hlam.le,
    mul_div_cancel_right₀ _ hlam.ne']

/-- Inverse power identity $2 \lambda(\tau)^r = \tau^2$ for $r \neq 0$. -/
theorem two_mul_reparamCoordLambda_rpow {r : ℝ} (hr : r ≠ 0) (τ : ℝ) :
    2 * (reparamCoordLambda r τ) ^ r = τ ^ 2 := by
  rw [reparamCoordLambda_apply, one_div, Real.rpow_inv_rpow (by positivity) hr]; ring

/-- Combined inverse squared relations $\lambda > 0$, $\xi^2 / \lambda = v^2$, and
$2 \lambda^r = \tau^2$ for $r \neq 0$ and $\tau \neq 0$. -/
theorem reparamCoord_inverse_relations {r τ : ℝ} (v : ℝ) (hr : r ≠ 0) (hτ : τ ≠ 0) :
    0 < reparamCoordLambda r τ ∧
      (reparamCoordXi r v τ) ^ 2 / reparamCoordLambda r τ = v ^ 2 ∧
      2 * (reparamCoordLambda r τ) ^ r = τ ^ 2 :=
  ⟨reparamCoordLambda_pos hτ, sq_reparamCoordXi_div_reparamCoordLambda v hτ,
    two_mul_reparamCoordLambda_rpow hr τ⟩

/-- Sign-flip symmetry $\lambda(-\tau) = \lambda(\tau)$ causing coordinate bimodality in $\tau$. -/
@[grind =]
theorem reparamCoordLambda_neg (r τ : ℝ) :
    reparamCoordLambda r (-τ) = reparamCoordLambda r τ := by simp [reparamCoordLambda_apply]

/-- Sign-flip symmetry $\xi(v, -\tau) = \xi(v, \tau)$ in the auxiliary scale variable $\tau$. -/
@[grind =]
theorem reparamCoordXi_neg (r v τ : ℝ) :
    reparamCoordXi r v (-τ) = reparamCoordXi r v τ := by simp [reparamCoordXi_apply]

/-- Single-coordinate pair reparametrization $(v, \tau) \mapsto (\xi(v, \tau), \lambda(\tau))$. -/
def coordReparamMap (r : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (reparamCoordXi r p.1 p.2, reparamCoordLambda r p.2)

/-- Defining formula for `coordReparamMap`. -/
theorem coordReparamMap_def (r : ℝ) :
    coordReparamMap r = fun p ↦ (reparamCoordXi r p.1 p.2, reparamCoordLambda r p.2) := by rfl

/-- Pointwise evaluation of `coordReparamMap`. -/
@[simp, grind =]
theorem coordReparamMap_apply (r : ℝ) (p : ℝ × ℝ) :
    coordReparamMap r p = (reparamCoordXi r p.1 p.2, reparamCoordLambda r p.2) := by rfl

/-- Measurability of `coordReparamMap r`. -/
@[fun_prop]
theorem measurable_coordReparamMap (r : ℝ) : Measurable (coordReparamMap r) :=
  (measurable_reparamCoordXi r).prodMk ((measurable_reparamCoordLambda r).comp measurable_snd)

/-- Sign-flip invariance `coordReparamMap r (v, -τ) = coordReparamMap r (v, τ)`. -/
theorem coordReparamMap_neg_snd (r v τ : ℝ) :
    coordReparamMap r (v, -τ) = coordReparamMap r (v, τ) := by simp

/-- Positive-branch inverse $(\xi, \lambda) \mapsto (\xi / \sqrt{\lambda}, \sqrt{2 \lambda^r})$. -/
def coordReparamInvPos (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ := (q.1 / √q.2, √(2 * q.2 ^ r))

/-- Defining formula for `coordReparamInvPos`. -/
theorem coordReparamInvPos_def (r : ℝ) :
    coordReparamInvPos r = fun q ↦ (q.1 / √q.2, √(2 * q.2 ^ r)) := by rfl

/-- Pointwise evaluation of `coordReparamInvPos`. -/
@[simp, grind =]
theorem coordReparamInvPos_apply (r : ℝ) (q : ℝ × ℝ) :
    coordReparamInvPos r q = (q.1 / √q.2, √(2 * q.2 ^ r)) := by rfl

/-- Left inverse of `coordReparamMap r` on the open upper half-plane $\tau > 0$ when $r \neq 0$. -/
theorem coordReparamInvPos_coordReparamMap {r : ℝ} (hr : r ≠ 0) {p : ℝ × ℝ} (hp : 0 < p.2) :
    coordReparamInvPos r (coordReparamMap r p) = p := by
  rcases p with ⟨v, τ⟩
  dsimp at hp
  have hlam : 0 < reparamCoordLambda r τ := reparamCoordLambda_pos hp.ne'
  refine Prod.ext ?_ ?_
  · simp only [coordReparamInvPos_apply, coordReparamMap_apply]
    rw [reparamCoordXi_eq_mul_sqrt_reparamCoordLambda v hp.ne',
      mul_div_cancel_right₀ v (Real.sqrt_ne_zero'.mpr hlam)]
  · simp only [coordReparamInvPos_apply, coordReparamMap_apply]
    rw [two_mul_reparamCoordLambda_rpow hr τ, Real.sqrt_sq hp.le]

/-- Injectivity of `(v, τ) ↦ (ξ, λ)` on $\{p \in \mathbb{R}^2 \mid p_2 > 0\}$ when $r \neq 0$. -/
theorem injOn_coordReparamMap_pos {r : ℝ} (hr : r ≠ 0) :
    InjOn (coordReparamMap r) {p : ℝ × ℝ | 0 < p.2} := fun p hp q hq hpq ↦ by
  rw [← coordReparamInvPos_coordReparamMap hr hp, hpq, coordReparamInvPos_coordReparamMap hr hq]

/-- Injectivity of `(v, τ) ↦ (ξ, λ)` on $\{p \in \mathbb{R}^2 \mid p_2 < 0\}$ when $r \neq 0$. -/
theorem injOn_coordReparamMap_neg {r : ℝ} (hr : r ≠ 0) :
    InjOn (coordReparamMap r) {p : ℝ × ℝ | p.2 < 0} := by
  intro ⟨v₁, τ₁⟩ h₁ ⟨v₂, τ₂⟩ h₂ h12
  dsimp at h₁ h₂
  have heq : coordReparamMap r (v₁, -τ₁) = coordReparamMap r (v₂, -τ₂) := by simpa using h12
  have hpos := injOn_coordReparamMap_pos hr
    (show 0 < -τ₁ by linarith) (show 0 < -τ₂ by linarith) heq
  obtain ⟨rfl, hτ⟩ := Prod.mk.inj hpos
  exact Prod.ext rfl (neg_inj.mp hτ)

private lemma measurable_coord {n : ℕ} (j : Fin n) :
    Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x j) :=
  (PiLp.continuous_apply 2 _ j).measurable

/-- Vector variance reparametrization $\lambda(\tau)_j = (\tau_j^2 / 2)^{1/r}$. -/
def reparamLambda {n : ℕ} (r : ℝ) (τ : EuclideanSpace ℝ (Fin n)) : Fin n → ℝ :=
  fun j ↦ reparamCoordLambda r (τ j)

/-- Defining formula for `reparamLambda`. -/
theorem reparamLambda_def {n : ℕ} (r : ℝ) :
    reparamLambda (n := n) r = fun τ j ↦ reparamCoordLambda r (τ j) := by rfl

/-- Coordinatewise evaluation of `reparamLambda`. -/
@[simp, grind =]
theorem reparamLambda_apply {n : ℕ} (r : ℝ) (τ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    reparamLambda r τ j = reparamCoordLambda r (τ j) := by rfl

/-- Sign-flip invariance `reparamLambda r (-τ) = reparamLambda r τ`. -/
@[simp]
theorem reparamLambda_neg {n : ℕ} (r : ℝ) (τ : EuclideanSpace ℝ (Fin n)) :
    reparamLambda r (-τ) = reparamLambda r τ := by ext j; simp

/-- Coordinatewise positivity of `reparamLambda` when all coordinates of $\tau$ are nonzero. -/
theorem reparamLambda_pos {n : ℕ} (r : ℝ) {τ : EuclideanSpace ℝ (Fin n)}
    (hτ : ∀ j, τ j ≠ 0) (j : Fin n) : 0 < reparamLambda r τ j :=
  reparamCoordLambda_pos (hτ j)

/-- Measurability of `reparamLambda r`. -/
@[fun_prop]
theorem measurable_reparamLambda {n : ℕ} (r : ℝ) : Measurable (reparamLambda (n := n) r) :=
  measurable_pi_iff.mpr fun j ↦ (measurable_reparamCoordLambda r).comp (measurable_coord j)

/-- Vector signal reparametrization $\xi(v, \tau)_j = v_j |\tau_j|^{1/r} / 2^{1/(2r)}$ in
`EuclideanSpace ℝ (Fin n)`. -/
def reparamXi {n : ℕ} (r : ℝ) (v τ : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ reparamCoordXi r (v j) (τ j))

/-- Defining formula for `reparamXi`. -/
theorem reparamXi_def {n : ℕ} (r : ℝ) :
    reparamXi (n := n) r = fun v τ ↦ WithLp.toLp 2 (fun j ↦ reparamCoordXi r (v j) (τ j)) := by rfl

/-- Coordinatewise evaluation of `reparamXi`. -/
@[simp, grind =]
theorem reparamXi_apply {n : ℕ} (r : ℝ) (v τ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    reparamXi r v τ j = reparamCoordXi r (v j) (τ j) := by rfl

/-- Sign-flip invariance `reparamXi r v (-τ) = reparamXi r v τ`. -/
@[simp]
theorem reparamXi_neg_right {n : ℕ} (r : ℝ) (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamXi r v (-τ) = reparamXi r v τ := by ext j; simp

/-- Joint measurability of `(v, τ) ↦ reparamXi r v τ`. -/
@[fun_prop]
theorem measurable_reparamXi {n : ℕ} (r : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      reparamXi r p.1 p.2) :=
  (MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp <|
    measurable_pi_iff.mpr fun j ↦ (measurable_reparamCoordXi r).comp
      (((measurable_coord j).comp measurable_fst).prodMk
        ((measurable_coord j).comp measurable_snd))

/-- Full $2n$-dimensional reparametrization map
$(v, \tau) \mapsto (\xi(v, \tau), \lambda(\tau))$. -/
def reparamMap {n : ℕ} (r : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) :=
  (reparamXi r p.1 p.2, reparamLambda r p.2)

/-- Defining formula for `reparamMap`. -/
theorem reparamMap_def {n : ℕ} (r : ℝ) :
    reparamMap (n := n) r = fun p ↦ (reparamXi r p.1 p.2, reparamLambda r p.2) := by rfl

/-- Pair evaluation of `reparamMap`. -/
@[simp, grind =]
theorem reparamMap_apply {n : ℕ} (r : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    reparamMap r p = (reparamXi r p.1 p.2, reparamLambda r p.2) := by rfl

/-- Sign-flip invariance `reparamMap r (v, -τ) = reparamMap r (v, τ)`. -/
theorem reparamMap_neg_snd {n : ℕ} (r : ℝ) (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamMap r (v, -τ) = reparamMap r (v, τ) := by simp

/-- Measurability of `reparamMap r`. -/
@[fun_prop]
theorem measurable_reparamMap {n : ℕ} (r : ℝ) : Measurable (reparamMap (n := n) r) :=
  (measurable_reparamXi r).prodMk ((measurable_reparamLambda r).comp measurable_snd)

/-! ### Section 3.3: Planar $2 \times 2$ Jacobian, determinant, and prefactor counterexample -/

/-- Planar reparametrization $(\tau, v) \mapsto (\lambda(\tau), \xi(v, \tau))$ ordered to match the
$2 \times 2$ Jacobian block $[\partial(\lambda, \xi) / \partial(\tau, v)]$. -/
def reparamPlaneMap (r : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (reparamCoordLambda r q.1, reparamCoordXi r q.2 q.1)

/-- Defining formula for `reparamPlaneMap`. -/
theorem reparamPlaneMap_def (r : ℝ) :
    reparamPlaneMap r = fun q ↦ (reparamCoordLambda r q.1, reparamCoordXi r q.2 q.1) := by rfl

/-- Pointwise evaluation of `reparamPlaneMap`. -/
@[simp, grind =]
theorem reparamPlaneMap_apply (r : ℝ) (q : ℝ × ℝ) :
    reparamPlaneMap r q = (reparamCoordLambda r q.1, reparamCoordXi r q.2 q.1) := by rfl

/-- The $2 \times 2$ Jacobian matrix of $(\tau, v) \mapsto (\lambda, \xi)$ with entries
$\partial\lambda / \partial\tau$, $\partial\lambda / \partial v$,
$\partial\xi / \partial\tau$, and $\partial\xi / \partial v$. -/
def reparamJacobianMatrix (r τ v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ), 0;
     (1 / (r * (2 : ℝ) ^ (1 / (2 * r)))) * (v * |τ| ^ (1 / r) / τ),
     |τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r))]

/-- Defining formula for `reparamJacobianMatrix`. -/
theorem reparamJacobianMatrix_def (r τ v : ℝ) :
    reparamJacobianMatrix r τ v =
      !![(2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ), 0;
         (1 / (r * (2 : ℝ) ^ (1 / (2 * r)))) * (v * |τ| ^ (1 / r) / τ),
         |τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r))] := by rfl

/-- Continuous linear map representing the Fréchet derivative of `reparamPlaneMap r` at
$(\tau, v)$. -/
def reparamJacobianCLM (r τ v : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (((2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    (((1 / (r * (2 : ℝ) ^ (1 / (2 * r)))) * (v * |τ| ^ (1 / r) / τ)) •
        ContinuousLinearMap.fst ℝ ℝ ℝ +
      (|τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r))) • ContinuousLinearMap.snd ℝ ℝ ℝ)

/-- Defining formula for `reparamJacobianCLM`. -/
theorem reparamJacobianCLM_def (r τ v : ℝ) :
    reparamJacobianCLM r τ v =
      (((2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ)) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (((1 / (r * (2 : ℝ) ^ (1 / (2 * r)))) * (v * |τ| ^ (1 / r) / τ)) •
            ContinuousLinearMap.fst ℝ ℝ ℝ +
          (|τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r))) • ContinuousLinearMap.snd ℝ ℝ ℝ) := by rfl

/-- Pointwise evaluation of `reparamJacobianCLM` on a tangent vector $(d\tau, dv)$. -/
@[simp, grind =]
theorem reparamJacobianCLM_apply (r τ v : ℝ) (d : ℝ × ℝ) :
    reparamJacobianCLM r τ v d =
      (((2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ)) * d.1,
       ((1 / (r * (2 : ℝ) ^ (1 / (2 * r)))) * (v * |τ| ^ (1 / r) / τ)) * d.1 +
         (|τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r))) * d.2) := by simp [reparamJacobianCLM_def]

/-- Partial derivative entry $\partial\lambda / \partial\tau$ of `reparamJacobianCLM`. -/
theorem reparamJacobianCLM_partial_lambda_tau (r τ v : ℝ) :
    (reparamJacobianCLM r τ v (1, 0)).1 = (2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ) := by
  simp

/-- Partial derivative entry $\partial\lambda / \partial v = 0$ of `reparamJacobianCLM`. -/
theorem reparamJacobianCLM_partial_lambda_v (r τ v : ℝ) :
    (reparamJacobianCLM r τ v (0, 1)).1 = 0 := by simp

/-- Partial derivative entry $\partial\xi / \partial\tau$ of `reparamJacobianCLM`. -/
theorem reparamJacobianCLM_partial_xi_tau (r τ v : ℝ) :
    (reparamJacobianCLM r τ v (1, 0)).2 =
      (1 / (r * (2 : ℝ) ^ (1 / (2 * r)))) * (v * |τ| ^ (1 / r) / τ) := by simp

/-- Partial derivative entry $\partial\xi / \partial v$ of `reparamJacobianCLM`. -/
theorem reparamJacobianCLM_partial_xi_v (r τ v : ℝ) :
    (reparamJacobianCLM r τ v (0, 1)).2 = |τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r)) := by simp

/-- Matrix representation of `reparamJacobianCLM` in the standard basis `Basis.finTwoProd ℝ` equals
`reparamJacobianMatrix`. -/
theorem toMatrix_reparamJacobianCLM (r τ v : ℝ) :
    LinearMap.toMatrix (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
        (reparamJacobianCLM r τ v).toLinearMap = reparamJacobianMatrix r τ v := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, reparamJacobianMatrix_def]

private lemma hasDerivAt_abs_rpow {τ : ℝ} (hτ : τ ≠ 0) (α : ℝ) :
    HasDerivAt (fun t : ℝ ↦ |t| ^ α) (α * |τ| ^ α / τ) τ := by
  rcases lt_trichotomy τ 0 with hneg | rfl | hpos
  · have hpos_neg : 0 < -τ := neg_pos.mpr hneg
    have hd : HasDerivAt (fun t : ℝ ↦ (-t) ^ α) ((α * (-τ) ^ (α - 1)) * (-1)) τ :=
      HasDerivAt.comp τ (Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos_neg.ne'))
        (hasDerivAt_neg τ)
    have hcongr : (fun t : ℝ ↦ (-t) ^ α) =ᶠ[nhds τ] (fun t : ℝ ↦ |t| ^ α) :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hneg) fun t ht ↦ by
        dsimp only; rw [abs_of_neg ht]
    refine (hd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    rw [abs_of_neg hneg, Real.rpow_sub_one hpos_neg.ne' α]; field_simp [hτ, hpos_neg.ne']
  · exact (hτ rfl).elim
  · have hd : HasDerivAt (fun t : ℝ ↦ t ^ α) (α * τ ^ (α - 1)) τ :=
      Real.hasDerivAt_rpow_const (p := α) (Or.inl hpos.ne')
    have hcongr : (fun t : ℝ ↦ t ^ α) =ᶠ[nhds τ] (fun t : ℝ ↦ |t| ^ α) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) fun t ht ↦ by
        dsimp only; rw [abs_of_pos ht]
    refine (hd.congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
    rw [abs_of_pos hpos, Real.rpow_sub_one hpos.ne' α]; field_simp [hpos.ne']

/-- Scalar derivative of `reparamCoordLambda r` at $\tau \neq 0$. -/
theorem hasDerivAt_reparamCoordLambda (r : ℝ) {τ : ℝ} (hτ : τ ≠ 0) :
    HasDerivAt (reparamCoordLambda r)
      ((2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ)) τ := by
  have hcongr : (fun t : ℝ ↦ |t| ^ (2 / r) / (2 : ℝ) ^ (1 / r)) =ᶠ[nhds τ] reparamCoordLambda r :=
    Filter.eventually_of_mem (isOpen_compl_singleton.mem_nhds hτ) fun t ht ↦
      (reparamCoordLambda_eq_abs_rpow_div r ht).symm
  refine (((hasDerivAt_abs_rpow hτ (2 / r)).div_const
    ((2 : ℝ) ^ (1 / r))).congr_of_eventuallyEq hcongr.symm).congr_deriv ?_
  ring

/-- Fréchet differentiability of `reparamPlaneMap r` at $(\tau, v)$ with derivative
`reparamJacobianCLM r τ v` whenever $r \neq 0$ and $\tau \neq 0$. -/
theorem hasFDerivAt_reparamPlaneMap {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (v : ℝ) :
    HasFDerivAt (reparamPlaneMap r) (reparamJacobianCLM r τ v) (τ, v) := by
  have hfst : HasFDerivAt Prod.fst (ContinuousLinearMap.fst ℝ ℝ ℝ) (τ, v) := hasFDerivAt_fst
  have hlam := (hasDerivAt_reparamCoordLambda r hτ).comp_hasFDerivAt (τ, v) hfst
  have habs_q := (hasDerivAt_abs_rpow hτ (1 / r)).comp_hasFDerivAt (τ, v) hfst
  have hmul := hasFDerivAt_snd.mul habs_q
  have hxi : HasFDerivAt (fun q : ℝ × ℝ ↦ reparamCoordXi r q.2 q.1)
      (((2 : ℝ) ^ (1 / (2 * r)))⁻¹ •
        (v • (((1 / r) * |τ| ^ (1 / r) / τ) • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          (|τ| ^ (1 / r)) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (τ, v) := by
    have h1 := hmul.const_mul ((2 : ℝ) ^ (1 / (2 * r)))⁻¹
    exact h1.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq (by
      ext q; simp [reparamCoordXi_apply, div_eq_inv_mul]))
  have hprod : HasFDerivAt (reparamPlaneMap r) _ (τ, v) := hlam.prodMk hxi
  refine hprod.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun ⟨dτ, dv⟩ ↦ Prod.ext ?_ ?_
  · simp [reparamJacobianCLM_apply]
  · simp only [ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      reparamJacobianCLM_apply]
    field_simp [hr]

/-- Evaluation of `fderiv ℝ (reparamPlaneMap r) (τ, v)` for $r \neq 0$ and $\tau \neq 0$. -/
theorem fderiv_reparamPlaneMap {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (v : ℝ) :
    fderiv ℝ (reparamPlaneMap r) (τ, v) = reparamJacobianCLM r τ v :=
  (hasFDerivAt_reparamPlaneMap hr hτ v).fderiv

/-- Exact determinant of `reparamJacobianMatrix r τ v` for $r \neq 0$ and $\tau \neq 0$. -/
theorem det_reparamJacobianMatrix {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (v : ℝ) :
    (reparamJacobianMatrix r τ v).det =
      ((2 : ℝ) ^ (1 - 3 / (2 * r)) / r) * (|τ| ^ (3 / r) / τ) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  have h2_combine :
      (2 : ℝ) / ((2 : ℝ) ^ (1 / r) * (2 : ℝ) ^ (1 / (2 * r))) =
        (2 : ℝ) ^ (1 - 3 / (2 * r)) := by
    calc (2 : ℝ) / ((2 : ℝ) ^ (1 / r) * (2 : ℝ) ^ (1 / (2 * r)))
        = (2 : ℝ) ^ (1 : ℝ) / (2 : ℝ) ^ (1 / r + 1 / (2 * r)) := by
          rw [Real.rpow_one, Real.rpow_add two_pos]
      _ = (2 : ℝ) ^ (1 - (1 / r + 1 / (2 * r))) := (Real.rpow_sub two_pos _ _).symm
      _ = (2 : ℝ) ^ (1 - 3 / (2 * r)) := by congr 1; field_simp [hr]; ring
  have hτ_combine : |τ| ^ (2 / r) * |τ| ^ (1 / r) = |τ| ^ (3 / r) := by
    rw [← Real.rpow_add habs]; congr 1; ring
  rw [reparamJacobianMatrix_def, Matrix.det_fin_two_of, zero_mul, sub_zero]
  calc ((2 / (r * (2 : ℝ) ^ (1 / r))) * (|τ| ^ (2 / r) / τ)) *
        (|τ| ^ (1 / r) / (2 : ℝ) ^ (1 / (2 * r)))
      = ((2 : ℝ) / ((2 : ℝ) ^ (1 / r) * (2 : ℝ) ^ (1 / (2 * r))) / r) *
          ((|τ| ^ (2 / r) * |τ| ^ (1 / r)) / τ) := by ring
    _ = ((2 : ℝ) ^ (1 - 3 / (2 * r)) / r) * (|τ| ^ (3 / r) / τ) := by rw [h2_combine, hτ_combine]

/-- Exact determinant of `reparamJacobianCLM r τ v` for $r \neq 0$ and $\tau \neq 0$. -/
theorem det_reparamJacobianCLM {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (v : ℝ) :
    LinearMap.det (reparamJacobianCLM r τ v).toLinearMap =
      ((2 : ℝ) ^ (1 - 3 / (2 * r)) / r) * (|τ| ^ (3 / r) / τ) := by
  rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), toMatrix_reparamJacobianCLM,
    det_reparamJacobianMatrix hr hτ v]

/-- Exact Fréchet Jacobian determinant of `reparamPlaneMap r` at $(\tau, v)$ for $r \neq 0$ and
$\tau \neq 0$. -/
theorem det_fderiv_reparamPlaneMap {r τ : ℝ} (hr : r ≠ 0) (hτ : τ ≠ 0) (v : ℝ) :
    LinearMap.det (fderiv ℝ (reparamPlaneMap r) (τ, v)).toLinearMap =
      ((2 : ℝ) ^ (1 - 3 / (2 * r)) / r) * (|τ| ^ (3 / r) / τ) := by
  rw [fderiv_reparamPlaneMap hr hτ v, det_reparamJacobianCLM hr hτ v]

/-- Displayed Jacobian prefactor formula $(2^{1 - 3 r / 2} / r) (|\tau|^{3/r} / \tau)$. -/
def displayedJacobianDet (r τ : ℝ) : ℝ :=
  ((2 : ℝ) ^ (1 - 3 * r / 2) / r) * (|τ| ^ (3 / r) / τ)

/-- Defining formula for `displayedJacobianDet`. -/
theorem displayedJacobianDet_def (r : ℝ) :
    displayedJacobianDet r = fun τ ↦ ((2 : ℝ) ^ (1 - 3 * r / 2) / r) * (|τ| ^ (3 / r) / τ) := by
  rfl

/-- Pointwise evaluation of `displayedJacobianDet`. -/
@[simp, grind =]
theorem displayedJacobianDet_apply (r τ : ℝ) :
    displayedJacobianDet r τ = ((2 : ℝ) ^ (1 - 3 * r / 2) / r) * (|τ| ^ (3 / r) / τ) := by rfl

/-- At $r = 1$, `displayedJacobianDet` agrees with the exact Jacobian determinant. -/
theorem displayedJacobianDet_one {τ : ℝ} (hτ : τ ≠ 0) (v : ℝ) :
    displayedJacobianDet 1 τ =
      LinearMap.det (fderiv ℝ (reparamPlaneMap 1) (τ, v)).toLinearMap := by
  rw [det_fderiv_reparamPlaneMap one_ne_zero hτ v, displayedJacobianDet_apply]; norm_num

/-- At $r = -1$, `displayedJacobianDet` agrees with the exact Jacobian determinant. -/
theorem displayedJacobianDet_neg_one {τ : ℝ} (hτ : τ ≠ 0) (v : ℝ) :
    displayedJacobianDet (-1) τ =
      LinearMap.det (fderiv ℝ (reparamPlaneMap (-1)) (τ, v)).toLinearMap := by
  rw [det_fderiv_reparamPlaneMap (by norm_num) hτ v, displayedJacobianDet_apply]; norm_num

/-- At the hypermodel parameter $r = 1/2$ and $(\tau, v) = (1, 0)$, the exact Jacobian determinant
equals $1/2$. -/
theorem det_fderiv_reparamPlaneMap_one_half :
    LinearMap.det (fderiv ℝ (reparamPlaneMap (1 / 2)) (1, 0)).toLinearMap = 1 / 2 := by
  rw [det_fderiv_reparamPlaneMap (by norm_num) one_ne_zero 0]; norm_num

/-- At $r = 1/2$ and $\tau = 1$, `displayedJacobianDet (1 / 2) 1` does not equal $1/2$. -/
theorem displayedJacobianDet_one_half_ne : displayedJacobianDet (1 / 2) 1 ≠ 1 / 2 := by
  have hexp : (1 : ℝ) - 3 * (1 / 2) / 2 = 1 / 4 := by norm_num
  have hgt : (1 : ℝ) < (2 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
  rw [displayedJacobianDet_apply, hexp, abs_one, Real.one_rpow]
  linarith

/-- Concrete counterexample showing that at $r = 1/2$, $\tau = 1$, $v = 0$, the exact Jacobian
determinant differs from `displayedJacobianDet`. -/
theorem det_fderiv_reparamPlaneMap_ne_displayedJacobianDet_one_half :
    LinearMap.det (fderiv ℝ (reparamPlaneMap (1 / 2)) (1, 0)).toLinearMap ≠
      displayedJacobianDet (1 / 2) 1 := by
  rw [det_fderiv_reparamPlaneMap_one_half]; exact displayedJacobianDet_one_half_ne.symm

/-- For $r \neq 0$ and $\tau \neq 0$, the exact Jacobian determinant equals `displayedJacobianDet`
if and only if $r = 1$ or $r = -1$. -/
theorem det_fderiv_reparamPlaneMap_eq_displayedJacobianDet_iff {r τ : ℝ}
    (hr : r ≠ 0) (hτ : τ ≠ 0) (v : ℝ) :
    LinearMap.det (fderiv ℝ (reparamPlaneMap r) (τ, v)).toLinearMap = displayedJacobianDet r τ ↔
      r = 1 ∨ r = -1 := by
  rw [det_fderiv_reparamPlaneMap hr hτ v, displayedJacobianDet_apply]
  have hfac : |τ| ^ (3 / r) / τ ≠ 0 :=
    div_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hτ) _).ne' hτ
  rw [mul_eq_mul_right_iff, or_iff_left hfac, div_left_inj₀ hr,
    Real.rpow_right_inj two_pos (by norm_num)]
  refine ⟨fun hexp ↦ sq_eq_one_iff.mp (by field_simp [hr] at hexp; nlinarith), ?_⟩
  rintro (rfl | rfl) <;> norm_num

/-! ### Section 3.3 & Section 4.3: Potential $\Phi(v, \tau)$, density, and hypermodels -/

/-- Reparametrized potential function
$\Phi(v, \tau) = \frac{1}{2} \|b - f(D_\vartheta^{1/2} \xi(v, \tau))\|^2
- (2\beta - 1) \sum_j \log |\tau_j|$. -/
def reparamPotential {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2 -
    (2 * β - 1) * ∑ j, Real.log |p.2 j|

/-- Defining formula for `reparamPotential`. -/
theorem reparamPotential_def {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    reparamPotential f ϑ β r b =
      fun p ↦ (1 / 2) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2 -
        (2 * β - 1) * ∑ j, Real.log |p.2 j| := by rfl

/-- Pointwise evaluation of `reparamPotential`. -/
@[simp, grind =]
theorem reparamPotential_apply {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    reparamPotential f ϑ β r b p =
      (1 / 2) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2 -
        (2 * β - 1) * ∑ j, Real.log |p.2 j| := by rfl

/-- Sign-flip invariance
`reparamPotential f ϑ β r b (v, -τ) = reparamPotential f ϑ β r b (v, τ)`. -/
theorem reparamPotential_neg_snd {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamPotential f ϑ β r b (v, -τ) = reparamPotential f ϑ β r b (v, τ) := by simp

/-- Measurability of `reparamPotential` whenever the forward map $f$ is measurable. -/
@[fun_prop]
theorem measurable_reparamPotential {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Measurable (reparamPotential f ϑ β r b) := by
  have hcomp : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))) :=
    hf.comp ((measurable_scaleDiagSqrt ϑ).comp (measurable_reparamXi r))
  have hmisfit : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2) :=
    measurable_const.mul (((measurable_const.sub hcomp).norm).pow_const 2)
  have hlog : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (2 * β - 1) * ∑ j : Fin n, Real.log |p.2 j|) :=
    measurable_const.mul <| Finset.measurable_sum Finset.univ fun j _ ↦
      Real.measurable_log.comp (continuous_abs.measurable.comp
        ((measurable_coord j).comp measurable_snd))
  rw [reparamPotential_def]
  exact hmisfit.sub hlog

private lemma multivariateGaussianPDFReal_zero_one_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.Probability.multivariateGaussianPDFReal (0 : EuclideanSpace ℝ (Fin n)) 1 x =
      (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-(1 / 2) * ‖x‖ ^ 2) := by
  have h1 := obsGaussianLikelihoodPDF_one_eq
    (fun _ : EuclideanSpace ℝ (Fin 0) ↦ (0 : EuclideanSpace ℝ (Fin n))) x 0
  rw [obsGaussianLikelihoodPDF_apply, whitenedLikelihood_apply, sub_zero] at h1
  rw [h1]; congr 2; ring

/-- **Pointwise Lebesgue density identity under $(v, \tau)$ reparametrization**: for $r \neq 0$ and
$\tau_j \neq 0$ for all $j$, multiplying `scaledPosteriorUnnormPDF` at $(\xi(v, \tau),
\lambda(\tau))$ by the product of absolute coordinate Jacobian determinants yields an explicit
constant times $\exp(-\Phi(v, \tau))$ times the standard Gaussian density on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem prod_abs_jacobian_mul_scaledPosteriorUnnormPDF_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) {r : ℝ} (hr : r ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hτ : ∀ j, p.2 j ≠ 0) :
    (∏ j, |(2 : ℝ) ^ (1 - 3 / (2 * r)) / r * (|p.2 j| ^ (3 / r) / p.2 j)|) *
        scaledPosteriorUnnormPDF f ϑ β r b (reparamXi r p.1 p.2) (reparamLambda r p.2) =
      ((2 : ℝ) ^ (1 - 3 / (2 * r)) / |r|) ^ n * (2 : ℝ) ^ (-n * (r * β - 3 / 2) / r) *
        (2 * Real.pi) ^ n * Real.exp (-reparamPotential f ϑ β r b p) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 1 p.1 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 p.2) := by
  have hlam_pos : ∀ j, 0 < reparamLambda r p.2 j := reparamLambda_pos r hτ
  have hjac_term : ∀ j : Fin n,
      |(2 : ℝ) ^ (1 - 3 / (2 * r)) / r * (|p.2 j| ^ (3 / r) / p.2 j)| =
        ((2 : ℝ) ^ (1 - 3 / (2 * r)) / |r|) *
          Real.exp ((3 / r - 1) * Real.log |p.2 j|) := fun j ↦ by
    have habs_pos : 0 < |p.2 j| := abs_pos.mpr (hτ j)
    have hc_pos : 0 < (2 : ℝ) ^ (1 - 3 / (2 * r)) := Real.rpow_pos_of_pos two_pos _
    rw [abs_mul, abs_div, abs_of_pos hc_pos, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos habs_pos _)]
    congr 1; rw [← Real.rpow_sub_one habs_pos.ne', Real.rpow_def_of_pos habs_pos]; congr 1; ring
  have hjac_prod :
      (∏ j : Fin n, |(2 : ℝ) ^ (1 - 3 / (2 * r)) / r * (|p.2 j| ^ (3 / r) / p.2 j)|) =
        ((2 : ℝ) ^ (1 - 3 / (2 * r)) / |r|) ^ n *
          Real.exp ((3 / r - 1) * ∑ j : Fin n, Real.log |p.2 j|) := by
    simp_rw [hjac_term]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  have hxi_sum : ∑ j : Fin n, (reparamXi r p.1 p.2 j) ^ 2 / reparamLambda r p.2 j = ‖p.1‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reparamXi_apply, reparamLambda_apply, sq_reparamCoordXi_div_reparamCoordLambda _ (hτ j),
      Real.norm_eq_abs, sq_abs]
  have hlam_sum : ∑ j : Fin n, (reparamLambda r p.2 j) ^ r = (1 / 2) * ‖p.2‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h2 := two_mul_reparamCoordLambda_rpow hr (p.2 j)
    rw [reparamLambda_apply, Real.norm_eq_abs, sq_abs]; linarith
  have hlog_sum :
      (r * β - 3 / 2) * ∑ j : Fin n, Real.log (reparamLambda r p.2 j) =
        ((r * β - 3 / 2) * (2 / r)) * (∑ j : Fin n, Real.log |p.2 j|) +
          (-((n : ℝ) * (r * β - 3 / 2) / r)) * Real.log 2 := by
    have h1 : ∑ j : Fin n, Real.log (reparamLambda r p.2 j) =
        (2 / r) * (∑ j : Fin n, Real.log |p.2 j|) - (n : ℝ) * ((1 / r) * Real.log 2) := by
      simp_rw [reparamLambda_apply, log_reparamCoordLambda r (hτ _)]
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
    rw [h1]; ring
  have h2_pow : (2 : ℝ) ^ (-(n : ℝ) * (r * β - 3 / 2) / r) =
      Real.exp ((-((n : ℝ) * (r * β - 3 / 2) / r)) * Real.log 2) := by
    rw [Real.rpow_def_of_pos two_pos]; congr 1; ring
  have h2pi_cancel :
      (2 * Real.pi) ^ n * ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) = 1 :=
    by
      have h2pi : 0 < 2 * Real.pi := by positivity
      rw [← Real.rpow_add h2pi, ← Real.rpow_natCast (2 * Real.pi) n, ← Real.rpow_add h2pi]
      convert Real.rpow_zero (2 * Real.pi); ring
  rw [hjac_prod, scaledPosteriorUnnormPDF_of_pos f ϑ β r b _ hlam_pos, hxi_sum, hlam_sum,
    hlog_sum, multivariateGaussianPDFReal_zero_one_eq p.1,
    multivariateGaussianPDFReal_zero_one_eq p.2, h2_pow, reparamPotential_apply]
  set C₁ := ((2 : ℝ) ^ (1 - 3 / (2 * r)) / |r|) ^ n
  set E_mis := -(1 / 2) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2
  set L_sum := ∑ j : Fin n, Real.log |p.2 j|
  set E_2 := (-((n : ℝ) * (r * β - 3 / 2) / r)) * Real.log 2
  have hexp_eq :
      Real.exp ((3 / r - 1) * L_sum) *
          Real.exp (E_mis - (1 / 2) * ‖p.1‖ ^ 2 - (1 / 2) * ‖p.2‖ ^ 2 +
            (((r * β - 3 / 2) * (2 / r)) * L_sum + E_2)) =
        Real.exp E_2 *
          Real.exp (-((1 / 2) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2 -
            (2 * β - 1) * L_sum)) *
          Real.exp (-(1 / 2) * ‖p.1‖ ^ 2) * Real.exp (-(1 / 2) * ‖p.2‖ ^ 2) := by
    simp only [← Real.exp_add]
    congr 1; dsimp [E_mis]; field_simp [hr]; ring
  rw [mul_assoc C₁, hexp_eq]
  linear_combination -C₁ * Real.exp E_2 *
    Real.exp (-((1 / 2) * ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖ ^ 2 -
      (2 * β - 1) * L_sum)) *
    Real.exp (-(1 / 2) * ‖p.1‖ ^ 2) * Real.exp (-(1 / 2) * ‖p.2‖ ^ 2) * h2pi_cancel

/-- Pointwise Lebesgue density identity expressed directly via the Fréchet Jacobian determinant
`LinearMap.det (fderiv ℝ (reparamPlaneMap r) (p.2 j, p.1 j)).toLinearMap`. -/
theorem prod_abs_det_fderiv_mul_scaledPosteriorUnnormPDF_eq {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) {r : ℝ} (hr : r ≠ 0) (b : EuclideanSpace ℝ (Fin m))
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hτ : ∀ j, p.2 j ≠ 0) :
    (∏ j, |LinearMap.det (fderiv ℝ (reparamPlaneMap r) (p.2 j, p.1 j)).toLinearMap|) *
        scaledPosteriorUnnormPDF f ϑ β r b (reparamXi r p.1 p.2) (reparamLambda r p.2) =
      ((2 : ℝ) ^ (1 - 3 / (2 * r)) / |r|) ^ n * (2 : ℝ) ^ (-n * (r * β - 3 / 2) / r) *
        (2 * Real.pi) ^ n * Real.exp (-reparamPotential f ϑ β r b p) *
        (TauCeti.Probability.multivariateGaussianPDFReal 0 1 p.1 *
          TauCeti.Probability.multivariateGaussianPDFReal 0 1 p.2) := by
  simp_rw [det_fderiv_reparamPlaneMap hr (hτ _)]
  exact prod_abs_jacobian_mul_scaledPosteriorUnnormPDF_eq f ϑ β hr b hτ

private lemma scaleDiagSqrt_smul {n : ℕ} (ϑ : Fin n → ℝ) (c : ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    scaleDiagSqrt ϑ (c • ξ) = c • scaleDiagSqrt ϑ ξ := by
  ext j; simp only [scaleDiagSqrt_apply, PiLp.smul_apply, smul_eq_mul]; ring

/-! #### Four canonical hypermodel specializations ($r = 1, -1, 1/2, -1/2$) -/

/-- Gamma hypermodel ($r = 1$): $\xi(v, \tau) = \frac{1}{\sqrt{2}} (v \odot |\tau|)$. -/
theorem reparamXi_one {n : ℕ} (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamXi 1 v τ = (1 / √2) • WithLp.toLp 2 (fun j ↦ v j * |τ j|) := by
  ext j; rw [reparamXi_apply, reparamCoordXi_apply, PiLp.smul_apply, smul_eq_mul]
  simp only [div_one, Real.rpow_one, mul_one, ← Real.sqrt_eq_rpow]; ring

/-- Gamma hypermodel ($r = 1$): potential
$\Phi(v, \tau) = \frac{1}{2} \|b - f(\frac{1}{\sqrt{2}} D_\vartheta^{1/2}(v |\tau|))\|^2
- (2\beta - 1) \sum_j \log |\tau_j|$. -/
theorem reparamPotential_one {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamPotential f ϑ β 1 b (v, τ) =
      (1 / 2) * ‖b - f ((1 / √2) • scaleDiagSqrt ϑ (WithLp.toLp 2 fun j ↦ v j * |τ j|))‖ ^ 2 -
        (2 * β - 1) * ∑ j, Real.log |τ j| := by
  rw [reparamPotential_apply, reparamXi_one, scaleDiagSqrt_smul]

/-- Gamma hypermodel ($r = 1$) physical signal recovery
$x_j = \sqrt{\vartheta_0} \frac{1}{\sqrt{2}} v_j |\tau_j|$ for constant scale $\vartheta_0$. -/
theorem fromNondim_reparamMap_one_fst_apply {n : ℕ} (ϑ₀ : ℝ)
    (v τ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (fromNondim (fun _ ↦ ϑ₀) (reparamMap 1 (v, τ))).1 j = √ϑ₀ * (1 / √2) * v j * |τ j| := by
  rw [fromNondim_fst, reparamMap_apply, reparamXi_one, scaleDiagSqrt_smul, PiLp.smul_apply,
    scaleDiagSqrt_apply, smul_eq_mul]; ring

/-- Gamma hypermodel ($r = 1$) physical variance recovery
$\theta_j = \frac{1}{2} \vartheta_0 \tau_j^2$ for constant scale $\vartheta_0$. -/
theorem fromNondim_reparamMap_one_snd_apply {n : ℕ} (ϑ₀ : ℝ)
    (v τ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    (fromNondim (fun _ ↦ ϑ₀) (reparamMap 1 (v, τ))).2 j = (1 / 2) * ϑ₀ * (τ j) ^ 2 := by
  rw [fromNondim_snd_apply, reparamMap_apply]; dsimp only
  rw [reparamLambda_apply, reparamCoordLambda_apply, div_one, Real.rpow_one]; ring

/-- Inverse-gamma hypermodel ($r = -1$): vector identity
$\xi(v, \tau) = \sqrt{2} (v / |\tau|)$. -/
theorem reparamXi_neg_one {n : ℕ} (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamXi (-1) v τ = √2 • WithLp.toLp 2 (fun j ↦ v j / |τ j|) := by
  ext j; rw [reparamXi_apply, reparamCoordXi_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (1 : ℝ) / (-1 : ℝ) = -1 := by ring
  have h2 : (1 : ℝ) / (2 * (-1 : ℝ)) = -(1 / 2 : ℝ) := by ring
  rw [h1, h2, Real.rpow_neg_one, Real.rpow_neg two_pos.le, ← Real.sqrt_eq_rpow]
  simp only [div_eq_mul_inv, inv_inv]; ring

/-- Inverse-gamma hypermodel ($r = -1$): coordinate formula
$\xi_j = \sqrt{2} (v_j / |\tau_j|)$. -/
theorem reparamXi_neg_one_apply {n : ℕ} (v τ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    reparamXi (-1) v τ j = √2 * (v j / |τ j|) := by
  rw [reparamXi_neg_one, PiLp.smul_apply, smul_eq_mul]

/-- Inverse-gamma hypermodel ($r = -1$): ray-slope invariance
$\xi(c \cdot v, c \cdot \tau) = \xi(v, \tau)$ along rays through the origin ($c > 0$). -/
theorem reparamXi_neg_one_ray_smul {n : ℕ} {c : ℝ} (hc : 0 < c)
    (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamXi (-1) (c • v) (c • τ) = reparamXi (-1) v τ := by
  ext j
  rw [reparamXi_neg_one_apply, reparamXi_neg_one_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul, abs_mul, abs_of_pos hc, mul_div_mul_left _ _ hc.ne']

/-- Inverse-gamma hypermodel ($r = -1$): potential
$\Phi(v, \tau) = \frac{1}{2} \|b - f(\sqrt{2} D_\vartheta^{1/2}(v / |\tau|))\|^2
- (2\beta - 1) \sum_j \log |\tau_j|$. -/
theorem reparamPotential_neg_one {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamPotential f ϑ β (-1) b (v, τ) =
      (1 / 2) * ‖b - f (√2 • scaleDiagSqrt ϑ (WithLp.toLp 2 fun j ↦ v j / |τ j|))‖ ^ 2 -
        (2 * β - 1) * ∑ j, Real.log |τ j| := by
  rw [reparamPotential_apply, reparamXi_neg_one, scaleDiagSqrt_smul]

/-- Hypermodel $r = 1/2$: vector identity $\xi(v, \tau) = \frac{1}{2} (v \odot \tau^2)$. -/
theorem reparamXi_one_half {n : ℕ} (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamXi (1 / 2) v τ = (1 / 2 : ℝ) • WithLp.toLp 2 (fun j ↦ v j * (τ j) ^ 2) := by
  ext j; rw [reparamXi_apply, reparamCoordXi_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (1 : ℝ) / (1 / 2 : ℝ) = 2 := by ring
  have h2 : (1 : ℝ) / (2 * (1 / 2 : ℝ)) = 1 := by ring
  rw [h1, h2, Real.rpow_two, sq_abs, Real.rpow_one]; ring

/-- Hypermodel $r = 1/2$: potential
$\Phi(v, \tau) = \frac{1}{2} \|b - f(\frac{1}{2} D_\vartheta^{1/2}(v \tau^2))\|^2
- (2\beta - 1) \sum_j \log |\tau_j|$. -/
theorem reparamPotential_one_half {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamPotential f ϑ β (1 / 2) b (v, τ) =
      (1 / 2) *
          ‖b - f ((1 / 2 : ℝ) • scaleDiagSqrt ϑ (WithLp.toLp 2 fun j ↦ v j * (τ j) ^ 2))‖ ^ 2 -
        (2 * β - 1) * ∑ j, Real.log |τ j| := by
  rw [reparamPotential_apply, reparamXi_one_half, scaleDiagSqrt_smul]

/-- Hypermodel $r = -1/2$: vector identity $\xi(v, \tau) = 2 (v / \tau^2)$. -/
theorem reparamXi_neg_one_half {n : ℕ} (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamXi (-1 / 2) v τ = (2 : ℝ) • WithLp.toLp 2 (fun j ↦ v j / (τ j) ^ 2) := by
  ext j; rw [reparamXi_apply, reparamCoordXi_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (1 : ℝ) / (-1 / 2 : ℝ) = -2 := by ring
  have h2 : (1 : ℝ) / (2 * (-1 / 2 : ℝ)) = -1 := by ring
  rw [h1, h2, Real.rpow_neg (abs_nonneg _), Real.rpow_two, sq_abs, Real.rpow_neg_one]
  simp only [div_eq_mul_inv, inv_inv]; ring

/-- Hypermodel $r = -1/2$: parabolic coordinate curve $\xi_j = 2 (v_j / \tau_j^2)$. -/
theorem reparamXi_neg_one_half_apply {n : ℕ} (v τ : EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    reparamXi (-1 / 2) v τ j = 2 * (v j / (τ j) ^ 2) := by
  rw [reparamXi_neg_one_half, PiLp.smul_apply, smul_eq_mul]

/-- Hypermodel $r = -1/2$: potential
$\Phi(v, \tau) = \frac{1}{2} \|b - f(2 D_\vartheta^{1/2}(v / \tau^2))\|^2
- (2\beta - 1) \sum_j \log |\tau_j|$. -/
theorem reparamPotential_neg_one_half {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β : ℝ) (b : EuclideanSpace ℝ (Fin m))
    (v τ : EuclideanSpace ℝ (Fin n)) :
    reparamPotential f ϑ β (-1 / 2) b (v, τ) =
      (1 / 2) * ‖b - f ((2 : ℝ) • scaleDiagSqrt ϑ (WithLp.toLp 2 fun j ↦ v j / (τ j) ^ 2))‖ ^ 2 -
        (2 * β - 1) * ∑ j, Real.log |τ j| := by
  rw [reparamPotential_apply, reparamXi_neg_one_half, scaleDiagSqrt_smul]

/-! ### Section 3.3: Measure-theoretic posterior pushforward and white-noise pCN stationarity -/

/-- Standard $2n$-dimensional Gaussian white-noise measure
$\mathcal{N}(0, I_n) \otimes \mathcal{N}(0, I_n)$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`. -/
def whiteNoiseMeasure (n : ℕ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
    (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n)))

/-- Defining formula for `whiteNoiseMeasure`. -/
theorem whiteNoiseMeasure_def (n : ℕ) :
    whiteNoiseMeasure n =
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by rfl

/-- `whiteNoiseMeasure n` is a probability measure. -/
instance isProbabilityMeasure_whiteNoiseMeasure (n : ℕ) :
    IsProbabilityMeasure (whiteNoiseMeasure n) := by
  rw [whiteNoiseMeasure_def]; infer_instance

/-- `whiteNoiseMeasure n` is a centered Banach-space Gaussian measure. -/
instance isGaussian_whiteNoiseMeasure (n : ℕ) :
    IsGaussian (whiteNoiseMeasure n) := by
  rw [whiteNoiseMeasure_def]; infer_instance

/-- `whiteNoiseMeasure n` has zero Bochner mean. -/
@[simp]
theorem integral_id_whiteNoiseMeasure (n : ℕ) :
    ∫ p, p ∂whiteNoiseMeasure n = 0 := by
  let E := EuclideanSpace ℝ (Fin n)
  have hint : Integrable (id : E × E → E × E) (whiteNoiseMeasure n) := IsGaussian.integrable_id
  refine Prod.ext ?_ ?_
  · have hfst := (ContinuousLinearMap.fst ℝ E E).integral_comp_comm hint
    simp only [id_eq, ContinuousLinearMap.coe_fst'] at hfst
    rw [← hfst, whiteNoiseMeasure_def,
      ← integral_map (f := fun y : E ↦ y) measurable_fst.aemeasurable aestronglyMeasurable_id,
      Measure.map_fst_prod, measure_univ, one_smul, integral_id_stdGaussian]; rfl
  · have hsnd := (ContinuousLinearMap.snd ℝ E E).integral_comp_comm hint
    simp only [id_eq, ContinuousLinearMap.coe_snd'] at hsnd
    rw [← hsnd, whiteNoiseMeasure_def,
      ← integral_map (f := fun y : E ↦ y) measurable_snd.aemeasurable aestronglyMeasurable_id,
      Measure.map_snd_prod, measure_univ, one_smul, integral_id_stdGaussian]; rfl

/-- Normalized reparametrized Gibbs posterior measure on $(v, \tau) \in \mathbb{R}^n \times
\mathbb{R}^n$ with reference measure `whiteNoiseMeasure n` and potential `reparamPotential`. -/
def reparametrizedPosteriorMeasure {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.gibbsPosterior (whiteNoiseMeasure n) (reparamPotential f ϑ β r b)

/-- Defining formula for `reparametrizedPosteriorMeasure`. -/
theorem reparametrizedPosteriorMeasure_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    reparametrizedPosteriorMeasure f ϑ β r b =
      ProbabilityTheory.gibbsPosterior (whiteNoiseMeasure n) (reparamPotential f ϑ β r b) := by rfl

private lemma gaussianReal_map_sq_div_two :
    (gaussianReal 0 1).map (fun τ : ℝ ↦ τ ^ 2 / 2) = gammaMeasure (1 / 2) 1 := by
  have hcomp : (fun τ : ℝ ↦ τ ^ 2 / 2) = ((1 / 2 : ℝ) * ·) ∘ (fun τ : ℝ ↦ τ ^ 2) := by
    ext τ; dsimp; ring
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.gaussianReal_map_sq,
    TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure zero_lt_one,
    TauCeti.Probability.gammaMeasure_map_const_mul (by norm_num : (0 : ℝ) < 1 / 2)]
  norm_num

private lemma ae_ne_zero_gaussianReal_zero_one :
    ∀ᵐ τ ∂gaussianReal 0 1, τ ≠ 0 := by
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact (gaussianReal 0 1).ae_ne 0

private lemma exp_log_abs_eq_rpow_sq_div_two {β τ : ℝ} (hτ : τ ≠ 0) :
    Real.exp ((2 * β - 1) * Real.log |τ|) =
      (2 : ℝ) ^ (β - 1 / 2) * (τ ^ 2 / 2) ^ (β - 1 / 2) := by
  have habs : 0 < |τ| := abs_pos.mpr hτ
  have hdiv_nn : 0 ≤ |τ| ^ 2 / 2 := by positivity
  rw [show (2 * β - 1) * Real.log |τ| = Real.log |τ| * (2 * β - 1) by ring,
    ← Real.rpow_def_of_pos habs, ← sq_abs, ← Real.mul_rpow two_pos.le hdiv_nn,
    show (2 : ℝ) * (|τ| ^ 2 / 2) = |τ| ^ 2 by ring, ← Real.rpow_natCast |τ| 2,
    ← Real.rpow_mul habs.le]
  congr 1; ring

/-- Exact integrability threshold: $\exp((2\beta - 1) \log |\tau|)$ is integrable under
`gaussianReal 0 1` if and only if $\beta > 0$. -/
theorem integrable_exp_log_abs_gaussianReal_iff {β : ℝ} :
    Integrable (fun τ : ℝ ↦ Real.exp ((2 * β - 1) * Real.log |τ|)) (gaussianReal 0 1) ↔
      0 < β := by
  have hae : (fun τ : ℝ ↦ Real.exp ((2 * β - 1) * Real.log |τ|)) =ᵐ[gaussianReal 0 1]
      fun τ : ℝ ↦ (2 : ℝ) ^ (β - 1 / 2) * (τ ^ 2 / 2) ^ (β - 1 / 2) :=
    ae_ne_zero_gaussianReal_zero_one.mono fun τ hτ ↦ exp_log_abs_eq_rpow_sq_div_two hτ
  have hmeas_g : Measurable (fun g : ℝ ↦ (2 : ℝ) ^ (β - 1 / 2) * g ^ (β - 1 / 2)) :=
    measurable_const.mul (measurable_id.pow_const _)
  rw [integrable_congr hae,
    show (fun τ : ℝ ↦ (2 : ℝ) ^ (β - 1 / 2) * (τ ^ 2 / 2) ^ (β - 1 / 2)) =
      (fun g : ℝ ↦ (2 : ℝ) ^ (β - 1 / 2) * g ^ (β - 1 / 2)) ∘ (fun τ : ℝ ↦ τ ^ 2 / 2) from rfl,
    ← integrable_map_measure hmeas_g.aestronglyMeasurable (by fun_prop),
    gaussianReal_map_sq_div_two,
    integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (Real.rpow_pos_of_pos two_pos _).ne'),
    TauCeti.Probability.integrable_rpow_gammaMeasure_iff (by norm_num) zero_lt_one]
  constructor <;> intro h <;> linarith

private lemma integrable_prod_exp_log_abs_stdGaussian {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    Integrable (fun τ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((2 * β - 1) * ∑ j : Fin n, Real.log |τ j|))
      (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  have h1d : Integrable (fun t : ℝ ↦ Real.exp ((2 * β - 1) * Real.log |t|)) (gaussianReal 0 1) :=
    integrable_exp_log_abs_gaussianReal_iff.mpr hβ
  have hpi : Integrable
      (fun x : Fin n → ℝ ↦ ∏ j : Fin n, Real.exp ((2 * β - 1) * Real.log |x j|))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) :=
    Integrable.fintype_prod (f := fun (_ : Fin n) (t : ℝ) ↦
      Real.exp ((2 * β - 1) * Real.log |t|)) fun _ ↦ h1d
  have hmeas_sum : Measurable (fun τ : EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((2 * β - 1) * ∑ j : Fin n, Real.log |τ j|)) :=
    Real.measurable_exp.comp <| measurable_const.mul <|
      Finset.measurable_sum Finset.univ fun j _ ↦
        Real.measurable_log.comp (continuous_abs.measurable.comp (measurable_coord j))
  rw [← map_pi_eq_stdGaussian, integrable_map_measure hmeas_sum.aestronglyMeasurable (by fun_prop)]
  refine hpi.congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [Function.comp_def, WithLp.ofLp_toLp]; rw [← Real.exp_sum, ← Finset.mul_sum]

/-- Integrability of the unnormalized Boltzmann–Gibbs weight $\exp(-\Phi(v, \tau))$ under
`whiteNoiseMeasure n` for $\beta > 0$ and measurable $f$. -/
theorem integrable_exp_neg_reparamPotential {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) (r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    Integrable (fun p ↦ Real.exp (-reparamPotential f ϑ β r b p)) (whiteNoiseMeasure n) := by
  have hdom_snd : Integrable
      (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp ((2 * β - 1) * ∑ j : Fin n, Real.log |p.2 j|)) (whiteNoiseMeasure n) := by
    rw [whiteNoiseMeasure_def]
    simpa [one_mul] using
      (integrable_const (1 : ℝ)).mul_prod (integrable_prod_exp_log_abs_stdGaussian (n := n) hβ)
  have hmeas : Measurable (fun p ↦ Real.exp (-reparamPotential f ϑ β r b p)) :=
    Real.measurable_exp.comp (measurable_reparamPotential hf ϑ β r b).neg
  refine hdom_snd.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun p ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp, reparamPotential_apply]
  linarith [sq_nonneg ‖b - f (scaleDiagSqrt ϑ (reparamXi r p.1 p.2))‖]

/-- Strict positivity of the Gibbs partition function of `reparamPotential` under
`whiteNoiseMeasure n` for $\beta > 0$ and measurable $f$. -/
theorem gibbsPartition_reparamPotential_pos {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) (r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    0 < ProbabilityTheory.gibbsPartition (whiteNoiseMeasure n) (reparamPotential f ϑ β r b) :=
  ProbabilityTheory.gibbsPartition_pos (integrable_exp_neg_reparamPotential hf ϑ hβ r b)

/-- `reparametrizedPosteriorMeasure` is a probability measure whenever $f$ is measurable and
$\beta > 0$. -/
theorem isProbabilityMeasure_reparametrizedPosteriorMeasure {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) {β : ℝ} (hβ : 0 < β) (r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsProbabilityMeasure (reparametrizedPosteriorMeasure f ϑ β r b) :=
  ProbabilityTheory.isProbabilityMeasure_gibbsPosterior
    (integrable_exp_neg_reparamPotential hf ϑ hβ r b)

private lemma eq_of_smul_eq_of_isProbabilityMeasure {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : ℝ≥0∞} (h : μ = c • ν) : μ = ν := by
  have hc : c = 1 := by simpa using (congrArg (fun m : Measure α ↦ m univ) h).symm
  rw [h, hc, one_smul]

private def priorCoordPot (β τ : ℝ) : ℝ := -((2 * β - 1) * Real.log |τ|)

private lemma measurable_priorCoordPot (β : ℝ) : Measurable (priorCoordPot β) :=
  (measurable_const.mul (Real.measurable_log.comp continuous_abs.measurable)).neg

private lemma integrable_exp_neg_priorCoordPot {β : ℝ} (hβ : 0 < β) :
    Integrable (fun τ : ℝ ↦ Real.exp (-priorCoordPot β τ)) (gaussianReal 0 1) := by
  simp_rw [priorCoordPot, neg_neg]; exact integrable_exp_log_abs_gaussianReal_iff.mpr hβ

private def coordTauMeasure (β : ℝ) : Measure ℝ :=
  ProbabilityTheory.gibbsPosterior (gaussianReal 0 1) (priorCoordPot β)

private lemma isProbabilityMeasure_coordTauMeasure {β : ℝ} (hβ : 0 < β) :
    IsProbabilityMeasure (coordTauMeasure β) :=
  ProbabilityTheory.isProbabilityMeasure_gibbsPosterior (integrable_exp_neg_priorCoordPot hβ)

private lemma ae_ne_zero_coordTauMeasure (β : ℝ) : ∀ᵐ τ ∂coordTauMeasure β, τ ≠ 0 := by
  rw [coordTauMeasure, ProbabilityTheory.gibbsPosterior_def,
    ProbabilityTheory.weightedGibbsPosterior_def]
  exact (withDensity_absolutelyContinuous _ _).ae_le ae_ne_zero_gaussianReal_zero_one

private lemma coordTauMeasure_map_sq_div_two {β : ℝ} (hβ : 0 < β) :
    (coordTauMeasure β).map (fun τ : ℝ ↦ τ ^ 2 / 2) = gammaMeasure β 1 := by
  let _ : IsProbabilityMeasure (coordTauMeasure β) := isProbabilityMeasure_coordTauMeasure hβ
  let _ : IsProbabilityMeasure ((coordTauMeasure β).map (fun τ : ℝ ↦ τ ^ 2 / 2)) :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance
  let _ : IsProbabilityMeasure (gammaMeasure β 1) :=
    isProbabilityMeasure_gammaMeasure hβ zero_lt_one
  set q : ℝ := β - 1 / 2
  have hw_meas : Measurable (fun g : ℝ ↦ ENNReal.ofReal (g ^ q)) :=
    (measurable_id.pow_const q).ennreal_ofReal
  have hae_w : (fun τ : ℝ ↦ ENNReal.ofReal (Real.exp (-priorCoordPot β τ))) =ᵐ[gaussianReal 0 1]
      fun τ : ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal ((τ ^ 2 / 2) ^ q) :=
    ae_ne_zero_gaussianReal_zero_one.mono fun τ hτ ↦ by
      dsimp only [priorCoordPot]
      rw [neg_neg, exp_log_abs_eq_rpow_sq_div_two hτ,
        ENNReal.ofReal_mul (Real.rpow_nonneg two_pos.le q)]
  have hmap_lhs : (coordTauMeasure β).map (fun τ : ℝ ↦ τ ^ 2 / 2) =
      (ENNReal.ofReal (ProbabilityTheory.gibbsPartition (gaussianReal 0 1) (priorCoordPot β))⁻¹ *
          ENNReal.ofReal ((2 : ℝ) ^ q)) •
        (gammaMeasure (1 / 2) 1).withDensity (fun g : ℝ ↦ ENNReal.ofReal (g ^ q)) := by
    rw [coordTauMeasure,
      ProbabilityTheory.gibbsPosterior_eq_smul_withDensity _ (measurable_priorCoordPot β),
      withDensity_congr_ae hae_w,
      show (fun τ : ℝ ↦ ENNReal.ofReal ((2 : ℝ) ^ q) * ENNReal.ofReal ((τ ^ 2 / 2) ^ q)) =
        ENNReal.ofReal ((2 : ℝ) ^ q) • ((fun g : ℝ ↦ ENNReal.ofReal (g ^ q)) ∘
          (fun τ : ℝ ↦ τ ^ 2 / 2)) from rfl,
      withDensity_smul _ (hw_meas.comp (by fun_prop)), smul_smul,
      Measure.map_smul _ (by fun_prop),
      Measure.map_withDensity_comp (by fun_prop) hw_meas, gaussianReal_map_sq_div_two]
  have hpb : gammaMeasure β 1 = (gammaMeasure (1 / 2) 1).powerBias q := by
    rw [TauCeti.Probability.powerBias_gammaMeasure (by norm_num) zero_lt_one
      (by dsimp [q]; linarith)]
    congr 1; dsimp [q]; ring
  set Zq : ℝ≥0∞ := ∫⁻ g, ENNReal.ofReal (g ^ q) ∂gammaMeasure (1 / 2) 1
  have hZq_eq : gammaMeasure β 1 = Zq⁻¹ •
      (gammaMeasure (1 / 2) 1).withDensity (fun g : ℝ ↦ ENNReal.ofReal (g ^ q)) := by
    rw [hpb, Measure.powerBias_eq_smul_withDensity]
  have hZq_ne_top : Zq ≠ ⊤ := fun htop ↦ by
    have hu := congrArg (fun m : Measure ℝ ↦ m univ) hZq_eq
    rw [measure_univ, ENNReal.inv_eq_zero.mpr htop, zero_smul] at hu
    simp at hu
  have hZq_ne_zero : Zq ≠ 0 := fun hz ↦ by
    have hu := congrArg (fun m : Measure ℝ ↦ m univ) hZq_eq
    rw [measure_univ, smul_apply, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, show (∫⁻ g, ENNReal.ofReal (g ^ q) ∂gammaMeasure (1 / 2) 1) = Zq
        from rfl, hz, smul_eq_mul, mul_zero] at hu
    exact one_ne_zero hu
  have hwd_eq : (gammaMeasure (1 / 2) 1).withDensity (fun g : ℝ ↦ ENNReal.ofReal (g ^ q)) =
      Zq • gammaMeasure β 1 := by
    rw [hZq_eq, smul_smul, ENNReal.mul_inv_cancel hZq_ne_zero hZq_ne_top, one_smul]
  rw [hwd_eq, smul_smul] at hmap_lhs
  exact eq_of_smul_eq_of_isProbabilityMeasure hmap_lhs

private lemma coordTauMeasure_map_reparamCoordLambda {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) :
    (coordTauMeasure β).map (reparamCoordLambda r) =
      TauCeti.Probability.generalizedGammaMeasure β r 1 := by
  have hcomp : reparamCoordLambda r = (fun g : ℝ ↦ 1 * g ^ r⁻¹) ∘ (fun τ : ℝ ↦ τ ^ 2 / 2) := by
    ext τ; simp [reparamCoordLambda_apply]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), coordTauMeasure_map_sq_div_two hβ,
    ← TauCeti.Probability.generalizedGammaMeasure_of_valid hβ hr zero_lt_one]

private lemma prod_coordTauMeasure_map_coordReparamMap {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) :
    ((gaussianReal 0 1).prod (coordTauMeasure β)).map (coordReparamMap r) =
      coordScaledPriorMeasure β r := by
  let _ : IsProbabilityMeasure (coordTauMeasure β) := isProbabilityMeasure_coordTauMeasure hβ
  let κ : Kernel ℝ ℝ :=
    Kernel.mk (fun t : ℝ ↦ ProbabilityTheory.gaussianReal 0 t.toNNReal) (by fun_prop)
  have _ : IsMarkovKernel κ := ⟨fun t ↦ by dsimp [κ]; infer_instance⟩
  have hgauss_scale : ∀ {lam : ℝ}, 0 < lam →
      (gaussianReal 0 1).map (√lam * ·) = κ lam := fun {lam} hlam ↦ by
    dsimp [κ]; rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1; apply NNReal.eq; simp [Real.sq_sqrt hlam.le, hlam.le]
  ext s hs
  rw [coordScaledPriorMeasure_def, coordPriorMeasure_def,
    Measure.map_apply (measurable_coordReparamMap r) hs,
    Measure.map_apply measurable_swap hs,
    Measure.compProd_apply (hs.preimage measurable_swap),
    Measure.prod_apply_symm (hs.preimage (measurable_coordReparamMap r))]
  have hae_inner : ∀ᵐ τ ∂coordTauMeasure β,
      gaussianReal 0 1 ((fun v ↦ (v, τ)) ⁻¹' (coordReparamMap r ⁻¹' s)) =
        κ (reparamCoordLambda r τ) (Prod.mk (reparamCoordLambda r τ) ⁻¹' (Prod.swap ⁻¹' s)) := by
    filter_upwards [ae_ne_zero_coordTauMeasure β] with τ hτ
    have hlam : 0 < reparamCoordLambda r τ := reparamCoordLambda_pos hτ
    rw [← hgauss_scale hlam,
      Measure.map_apply (measurable_const_mul _)
        ((hs.preimage measurable_swap).preimage measurable_prodMk_left)]
    congr 1; ext v
    simp only [mem_preimage, coordReparamMap_apply, Prod.swap_prod_mk]
    rw [reparamCoordXi_eq_mul_sqrt_reparamCoordLambda v hτ, mul_comm v]
  rw [lintegral_congr_ae hae_inner, ← coordTauMeasure_map_reparamCoordLambda hβ hr,
    lintegral_map (Kernel.measurable_kernel_prodMk_left (hs.preimage measurable_swap))
      (measurable_reparamCoordLambda r)]

private def vecPairEquiv (n : ℕ) :
    (Fin n → ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).trans
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr (MeasurableEquiv.toLp 2 (Fin n → ℝ)))

private lemma whiteNoiseMeasure_eq_map_vecPairEquiv (n : ℕ) :
    (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1).prod (gaussianReal 0 1)).map
      (vecPairEquiv n) = whiteNoiseMeasure n := by
  rw [vecPairEquiv, MeasurableEquiv.coe_trans, ← Measure.map_map
    ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).prodCongr
      (MeasurableEquiv.toLp 2 (Fin n → ℝ))).measurable
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin n)).measurable,
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin n)
      (fun _ ↦ gaussianReal 0 1) (fun _ ↦ gaussianReal 0 1)).map_eq]
  change ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)).map
      (Prod.map (WithLp.toLp 2) (WithLp.toLp 2)) = whiteNoiseMeasure n
  rw [← Measure.map_prod_map _ _ (f := WithLp.toLp 2) (g := WithLp.toLp 2)
    (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian, whiteNoiseMeasure_def]

/-- **Exact measure-theoretic pushforward**: for $\beta > 0$, $r \neq 0$, and measurable $f$,
pushing `reparametrizedPosteriorMeasure f ϑ β r b` forward along `reparamMap r` yields
`scaledPosteriorMeasure f ϑ β r b`. -/
theorem reparametrizedPosteriorMeasure_map_reparamMap {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) {β r : ℝ} (hβ : 0 < β) (hr : r ≠ 0) (b : EuclideanSpace ℝ (Fin m)) :
    (reparametrizedPosteriorMeasure f ϑ β r b).map (reparamMap r) =
      scaledPosteriorMeasure f ϑ β r b := by
  let _ : IsProbabilityMeasure (coordTauMeasure β) := isProbabilityMeasure_coordTauMeasure hβ
  let _ : IsProbabilityMeasure (reparametrizedPosteriorMeasure f ϑ β r b) :=
    isProbabilityMeasure_reparametrizedPosteriorMeasure hf ϑ hβ r b
  let _ : IsProbabilityMeasure ((reparametrizedPosteriorMeasure f ϑ β r b).map (reparamMap r)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_reparamMap r).aemeasurable).mpr inferInstance
  let _ : IsProbabilityMeasure (scaledPosteriorMeasure f ϑ β r b) :=
    isProbabilityMeasure_scaledPosteriorMeasure hf ϑ hβ hr b
  set g₁ : ℝ → ℝ := ProbabilityTheory.gibbsDensity (gaussianReal 0 1) (priorCoordPot β)
  have hg₁_meas : Measurable g₁ :=
    ProbabilityTheory.measurable_gibbsDensity _ (measurable_priorCoordPot β)
  have hcoord_wd : (gaussianReal 0 1).prod (coordTauMeasure β) =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (g₁ q.2)) := by
    rw [coordTauMeasure, ProbabilityTheory.gibbsPosterior_def,
      ProbabilityTheory.weightedGibbsPosterior_def]
    simp_rw [← ProbabilityTheory.gibbsDensity_def]
    exact MeasureTheory.prod_withDensity_right hg₁_meas.ennreal_ofReal
  let _ : IsProbabilityMeasure (((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal (g₁ q.2))) := by rw [← hcoord_wd]; infer_instance
  have hpi_wd :
      (Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1).prod (coordTauMeasure β)).map
        (vecPairEquiv n) =
        (whiteNoiseMeasure n).withDensity (fun p ↦ ∏ j : Fin n, ENNReal.ofReal (g₁ (p.2 j))) := by
    rw [show (fun _ : Fin n ↦ (gaussianReal 0 1).prod (coordTauMeasure β)) =
        fun _ : Fin n ↦ ((gaussianReal 0 1).prod (gaussianReal 0 1)).withDensity
          (fun q : ℝ × ℝ ↦ ENNReal.ofReal (g₁ q.2)) from funext fun _ ↦ hcoord_wd,
      TauCeti.pi_withDensity (fun _ : Fin n ↦ (gaussianReal 0 1).prod (gaussianReal 0 1))
        (f := fun _ (q : ℝ × ℝ) ↦ ENNReal.ofReal (g₁ q.2))
        (fun _ ↦ (hg₁_meas.comp measurable_snd).ennreal_ofReal),
      MeasurableEquiv.map_withDensity, whiteNoiseMeasure_eq_map_vecPairEquiv]; rfl
  set Z₁ : ℝ := ProbabilityTheory.gibbsPartition (gaussianReal 0 1) (priorCoordPot β)
  have hZ₁_pos : 0 < Z₁ :=
    ProbabilityTheory.gibbsPartition_pos (integrable_exp_neg_priorCoordPot hβ)
  set wPrior : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun p ↦ ENNReal.ofReal (Real.exp ((2 * β - 1) * ∑ j : Fin n, Real.log |p.2 j|))
  have hwPrior_meas : Measurable wPrior :=
    (Real.measurable_exp.comp <| measurable_const.mul <|
      Finset.measurable_sum Finset.univ fun j _ ↦ Real.measurable_log.comp
        (continuous_abs.measurable.comp ((measurable_coord j).comp measurable_snd))).ennreal_ofReal
  have hprod_g₁ : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      (∏ j : Fin n, ENNReal.ofReal (g₁ (p.2 j))) =
        ENNReal.ofReal ((Z₁⁻¹) ^ n) * wPrior p := fun p ↦ by
    have hg₁_nn : ∀ j : Fin n, 0 ≤ g₁ (p.2 j) := fun j ↦ by
      dsimp [g₁]; rw [ProbabilityTheory.gibbsDensity_apply]
      exact mul_nonneg (inv_nonneg.mpr hZ₁_pos.le) (Real.exp_nonneg _)
    rw [← ENNReal.ofReal_prod_of_nonneg fun j _ ↦ hg₁_nn j,
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hZ₁_pos.le) n)]
    congr 1; simp only [g₁, ProbabilityTheory.gibbsDensity_apply, priorCoordPot, neg_neg]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← Real.exp_sum, ← Finset.mul_sum]
  have hcomm_map : reparamMap (n := n) r ∘ vecPairEquiv n =
      pairPiEquiv n ∘ fun (z : Fin n → ℝ × ℝ) j ↦ coordReparamMap r (z j) := by
    ext z j <;> simp [vecPairEquiv, MeasurableEquiv.prodCongr, MeasurableEquiv.toLp,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]
  have hprior_push :
      (ENNReal.ofReal ((Z₁⁻¹) ^ n)) •
          ((whiteNoiseMeasure n).withDensity wPrior).map (reparamMap r) =
        scaledPriorMeasure n β r := by
    have hstep :
        ((Measure.pi fun _ : Fin n ↦ (gaussianReal 0 1).prod (coordTauMeasure β)).map
          (vecPairEquiv n)).map (reparamMap r) = scaledPriorMeasure n β r := by
      rw [Measure.map_map (measurable_reparamMap r) (vecPairEquiv n).measurable, hcomm_map,
        ← Measure.map_map (pairPiEquiv n).measurable (by fun_prop),
        Measure.pi_map_pi fun _ ↦ (measurable_coordReparamMap r).aemeasurable]
      simp_rw [prod_coordTauMeasure_map_coordReparamMap hβ hr]
      rw [scaledPriorMeasure_def]
    rw [hpi_wd, show (fun p ↦ ∏ j : Fin n, ENNReal.ofReal (g₁ (p.2 j))) =
        ENNReal.ofReal ((Z₁⁻¹) ^ n) • wPrior from funext hprod_g₁,
      withDensity_smul _ hwPrior_meas,
      Measure.map_smul _ (measurable_reparamMap r).aemeasurable] at hstep
    exact hstep
  have hZ₁_inv_ne_zero : ENNReal.ofReal ((Z₁⁻¹) ^ n) ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (pow_pos (inv_pos.mpr hZ₁_pos) n)
  have hwPrior_map : ((whiteNoiseMeasure n).withDensity wPrior).map (reparamMap r) =
      (ENNReal.ofReal ((Z₁⁻¹) ^ n))⁻¹ • scaledPriorMeasure n β r := by
    rw [← hprior_push, smul_smul,
      ENNReal.inv_mul_cancel hZ₁_inv_ne_zero ENNReal.ofReal_ne_top, one_smul]
  set Φmis : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ :=
    fun q ↦ ‖b - f (scaleDiagSqrt ϑ q.1)‖ ^ 2 / 2
  have hΦmis_meas : Measurable Φmis := by
    have hcomp : Measurable (fun q : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) ↦
        f (scaleDiagSqrt ϑ q.1)) := hf.comp ((measurable_scaleDiagSqrt ϑ).comp measurable_fst)
    exact (((measurable_const.sub hcomp).norm).pow_const 2).div_const 2
  set wMis : EuclideanSpace ℝ (Fin n) × (Fin n → ℝ) → ℝ≥0∞ :=
    fun q ↦ ENNReal.ofReal (Real.exp (-Φmis q))
  have hwMis_meas : Measurable wMis := (Real.measurable_exp.comp hΦmis_meas.neg).ennreal_ofReal
  have hw_factor :
      (fun p ↦ ENNReal.ofReal (Real.exp (-reparamPotential f ϑ β r b p))) =
        wPrior * (wMis ∘ reparamMap r) := by
    ext p; dsimp [wPrior, wMis, Φmis]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add, reparamPotential_apply,
      reparamMap_apply]
    dsimp only; congr 2; ring
  have hlhs_smul :
      (reparametrizedPosteriorMeasure f ϑ β r b).map (reparamMap r) =
        (ENNReal.ofReal (ProbabilityTheory.gibbsPartition (whiteNoiseMeasure n)
            (reparamPotential f ϑ β r b))⁻¹ * (ENNReal.ofReal ((Z₁⁻¹) ^ n))⁻¹) •
          (scaledPriorMeasure n β r).withDensity wMis := by
    rw [reparametrizedPosteriorMeasure_def,
      ProbabilityTheory.gibbsPosterior_eq_smul_withDensity _
        (measurable_reparamPotential hf ϑ β r b),
      hw_factor, withDensity_mul (whiteNoiseMeasure n) hwPrior_meas
        (hwMis_meas.comp (measurable_reparamMap r)),
      Measure.map_smul _ (measurable_reparamMap r).aemeasurable,
      Measure.map_withDensity_comp (measurable_reparamMap r) hwMis_meas,
      hwPrior_map, withDensity_smul_measure, smul_smul]
  have hrhs_smul :
      scaledPosteriorMeasure f ϑ β r b =
        ENNReal.ofReal (ProbabilityTheory.gibbsPartition (scaledPriorMeasure n β r) Φmis)⁻¹ •
          (scaledPriorMeasure n β r).withDensity wMis := by
    rw [scaledPosteriorMeasure_def,
      ProbabilityTheory.gibbsPosterior_eq_smul_withDensity _ hΦmis_meas]
  have hZscaled_pos : 0 < ProbabilityTheory.gibbsPartition (scaledPriorMeasure n β r) Φmis := by
    let _ : IsProbabilityMeasure (scaledPriorMeasure n β r) :=
      isProbabilityMeasure_scaledPriorMeasure n hβ hr
    refine ProbabilityTheory.gibbsPartition_pos ?_
    simpa [ProbabilityTheory.weightedGibbsLikelihood_def] using
      ProbabilityTheory.integrable_weightedGibbsLikelihood
        (integrable_const (1 : ℝ)) hΦmis_meas.aestronglyMeasurable
        (ae_of_all _ fun _ ↦ by dsimp [Φmis]; positivity)
  have hc_ne_zero :
      ENNReal.ofReal (ProbabilityTheory.gibbsPartition (scaledPriorMeasure n β r) Φmis)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr hZscaled_pos)
  have hwd_mis :
      (scaledPriorMeasure n β r).withDensity wMis =
        (ENNReal.ofReal (ProbabilityTheory.gibbsPartition (scaledPriorMeasure n β r) Φmis)⁻¹)⁻¹ •
          scaledPosteriorMeasure f ϑ β r b := by
    rw [hrhs_smul, smul_smul, ENNReal.inv_mul_cancel hc_ne_zero ENNReal.ofReal_ne_top, one_smul]
  rw [hwd_mis, smul_smul] at hlhs_smul
  exact eq_of_smul_eq_of_isProbabilityMeasure hlhs_smul

/-! ### Section 3.2 & Section 3.3: Standard white-noise pCN kernel and general proposal bridge -/

/-- Centered preconditioned Crank–Nicolson (pCN) Metropolis–Hastings kernel targeting
`reparametrizedPosteriorMeasure f ϑ β r b` with step-size control parameter $h$. -/
def reparamPCNKernel {m n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ProbabilityTheory.pcnKernel (whiteNoiseMeasure n) h 0 (reparamPotential f ϑ β r b)

/-- Defining formula for `reparamPCNKernel`. -/
theorem reparamPCNKernel_def {m n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    reparamPCNKernel f ϑ β r b h =
      ProbabilityTheory.pcnKernel (whiteNoiseMeasure n) h 0 (reparamPotential f ϑ β r b) := by rfl

/-- `reparamPCNKernel` is a Markov kernel whenever the forward map $f$ is measurable. -/
theorem isMarkovKernel_reparamPCNKernel {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) (h : ℝ) :
    IsMarkovKernel (reparamPCNKernel f ϑ β r b h) := by
  rw [reparamPCNKernel_def]
  exact ProbabilityTheory.isMarkovKernel_pcnKernel (whiteNoiseMeasure n) h 0
    (measurable_reparamPotential hf ϑ β r b)

/-- Detailed balance (`Kernel.IsReversible`) of `reparamPCNKernel` with respect to
`reparametrizedPosteriorMeasure` for measurable $f$ and $|h| \le 1$. -/
theorem isReversible_reparamPCNKernel {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : |h| ≤ 1) :
    (reparamPCNKernel f ϑ β r b h).IsReversible (reparametrizedPosteriorMeasure f ϑ β r b) := by
  rw [reparamPCNKernel_def, reparametrizedPosteriorMeasure_def]
  exact ProbabilityTheory.isReversible_pcnKernel_zero_gibbsPosterior
    (integral_id_whiteNoiseMeasure n) hh (measurable_reparamPotential hf ϑ β r b)

/-- Stationarity (`Kernel.Invariant`) of `reparametrizedPosteriorMeasure` under `reparamPCNKernel`
for measurable $f$ and $|h| \le 1$. -/
theorem invariant_reparamPCNKernel {m n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) {h : ℝ} (hh : |h| ≤ 1) :
    (reparamPCNKernel f ϑ β r b h).Invariant (reparametrizedPosteriorMeasure f ϑ β r b) := by
  rw [reparamPCNKernel_def, reparametrizedPosteriorMeasure_def]
  exact ProbabilityTheory.invariant_pcnKernel_zero_gibbsPosterior
    (integral_id_whiteNoiseMeasure n) hh (measurable_reparamPotential hf ϑ β r b)

/-- **General white-noise-reversible proposal Markov property**: for any Markov kernel $Q$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` and measurable $f$, the Metropolis–Hastings
accept–reject kernel with `gibbsAcceptProb (reparamPotential f ϑ β r b)` is a Markov kernel. -/
theorem isMarkovKernel_acceptRejectKernel_reparamPotential {m n : ℕ}
    (Q : Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) [IsMarkovKernel Q]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    IsMarkovKernel (ProbabilityTheory.acceptRejectKernel Q
      (ProbabilityTheory.gibbsAcceptProb (reparamPotential f ϑ β r b))) :=
  ProbabilityTheory.isMarkovKernel_acceptRejectKernel Q
    (ProbabilityTheory.measurable_uncurry_gibbsAcceptProb
      (measurable_reparamPotential hf ϑ β r b))
    (ProbabilityTheory.gibbsAcceptProb_le_one _)

/-- **General white-noise-reversible proposal detailed balance**: for any Markov kernel $Q$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` reversible with respect to
`whiteNoiseMeasure n` and measurable $f$, the Metropolis–Hastings accept–reject kernel with
`gibbsAcceptProb (reparamPotential f ϑ β r b)` is reversible with respect to
`reparametrizedPosteriorMeasure f ϑ β r b`. -/
theorem isReversible_acceptRejectKernel_reparamPotential {m n : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [IsMarkovKernel Q]
    (hQ : Q.IsReversible (whiteNoiseMeasure n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (ProbabilityTheory.acceptRejectKernel Q
      (ProbabilityTheory.gibbsAcceptProb (reparamPotential f ϑ β r b))).IsReversible
      (reparametrizedPosteriorMeasure f ϑ β r b) := by
  rw [reparametrizedPosteriorMeasure_def]
  exact ProbabilityTheory.isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    hQ (measurable_reparamPotential hf ϑ β r b)

/-- **General white-noise-reversible proposal stationarity**: for any Markov kernel $Q$ on
`EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)` reversible with respect to
`whiteNoiseMeasure n` and measurable $f$, `reparametrizedPosteriorMeasure f ϑ β r b` is invariant
under `acceptRejectKernel Q (gibbsAcceptProb (reparamPotential f ϑ β r b))`. -/
theorem invariant_acceptRejectKernel_reparamPotential {m n : ℕ}
    {Q : Kernel (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} [IsMarkovKernel Q]
    (hQ : Q.IsReversible (whiteNoiseMeasure n))
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hf : Measurable f)
    (ϑ : Fin n → ℝ) (β r : ℝ) (b : EuclideanSpace ℝ (Fin m)) :
    (ProbabilityTheory.acceptRejectKernel Q
      (ProbabilityTheory.gibbsAcceptProb (reparamPotential f ϑ β r b))).Invariant
      (reparametrizedPosteriorMeasure f ϑ β r b) := by
  rw [reparametrizedPosteriorMeasure_def]
  exact ProbabilityTheory.invariant_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    hQ (measurable_reparamPotential hf ϑ β r b)

end Papers.arxiv_2303_16988
