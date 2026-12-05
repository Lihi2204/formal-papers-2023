module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duc Hoan Nguyen, Werner Zellinger, Sergei
   V. Pereverzyev, "On regularized Radon-Nikodym differentiation", arXiv:2308.07887,
   https://arxiv.org/abs/2308.07887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PositiveDefinite.HilbertKernelRidge
public import PaperLib.Analysis.PositiveOperator.Cordes
public import TauCeti.Analysis.InnerProductSpace.ContinuousFunctionalCalculus

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order

/-!
# Core Definitions for Regularized Radon-Nikodym Differentiation

This module defines the shared mathematical objects, operators, capacity measures, regularization
filters, and general source conditions for `arXiv:2308.07887v1` (*On regularized Radon-Nikodym
differentiation*, Nguyen, Zellinger, and Pereverzyev):

1. **RKHS operators and regularized estimators**: population covariance operator `popCovOp`
   (`J_p^* J_p`), empirical covariance operator `empCovOp` (`S_{X_p}^* S_{X_p}`), empirical
   target-kernel vector `empRHS` (`S_{X_q}^* S_{X_q} 1`), Lavrentiev/KuLSIF estimator
   `lavrentievEstimator`, general spectral-filter estimator `genRegEstimator`, and noise-free
   regularized approximation `approxBar`.
2. **Capacity measures and perturbation quantities**: regularized Christoffel function
   `christoffelFun` (`C_λ(x)`), uniform Christoffel bound `supChristoffelFun` (`N_∞(λ)`),
   concentration rate function `bnAux` (`B_{n,λ}`), stability factor `upsilonAux` (`Υ(λ)`), and
   resolvent operator norm ratio `xiRatioOpNorm` (`Ξ`).
3. **Regularization schemes and general source conditions**: filter axioms `IsRegularizationFilter`,
   qualification `HasQualification`, index-function covering `CoversIndexFun`, residual
   `regResidual`, operator monotonicity `IsOperatorMonotoneOn`, operator concavity
   `IsOperatorConcaveOn`, operator Lipschitzness `IsOperatorLipschitzOn`, split source-condition
   class `ClassFIndexFun` (`F(0, c)`), and kernel source condition `KernelSourceCondition`.

## Main declarations

* `Papers.arxiv_2308_07887.popCovOp`, `Papers.arxiv_2308_07887.empCovOp`,
  `Papers.arxiv_2308_07887.empRHS`
* `Papers.arxiv_2308_07887.lavrentievEstimator`, `Papers.arxiv_2308_07887.genRegEstimator`,
  `Papers.arxiv_2308_07887.approxBar`
* `Papers.arxiv_2308_07887.christoffelFun`, `Papers.arxiv_2308_07887.supChristoffelFun`,
  `Papers.arxiv_2308_07887.bnAux`, `Papers.arxiv_2308_07887.upsilonAux`,
  `Papers.arxiv_2308_07887.xiRatioOpNorm`
* `Papers.arxiv_2308_07887.IsRegularizationFilter`, `Papers.arxiv_2308_07887.HasQualification`,
  `Papers.arxiv_2308_07887.CoversIndexFun`, `Papers.arxiv_2308_07887.regResidual`
* `Papers.arxiv_2308_07887.IsOperatorMonotoneOn`,
  `Papers.arxiv_2308_07887.IsOperatorConcaveOn`,
  `Papers.arxiv_2308_07887.IsOperatorLipschitzOn`,
  `Papers.arxiv_2308_07887.ClassFIndexFun`, `Papers.arxiv_2308_07887.KernelSourceCondition`

## Source correspondence

`arXiv:2308.07887v1`:
* Section 2 (`sec_2_assum.tex`, equations `(2.1)`–`(2.5)`): `popCovOp`, `empCovOp`, `empRHS`,
  `lavrentievEstimator`,
  `christoffelFun`, `supChristoffelFun`.
* Section 3 (`sec_3_gen_reg.tex`):
  `genRegEstimator`, `IsRegularizationFilter`, `HasQualification`, `CoversIndexFun`,
  `regResidual`, `IsOperatorMonotoneOn`, `IsOperatorConcaveOn`, `ClassFIndexFun`,
  `KernelSourceCondition`.
* Section 4 (`sec_4_error_es.tex`): `approxBar`, `bnAux`, `upsilonAux`,
  `xiRatioOpNorm`.

## Formalization Notes

None in definitions (see `README.md#formalization-notes` for `Lemma 2.1` variance-exponent
and `Proposition 4.1`/`5.1` operator-Lipschitz notes).
-/

public section

noncomputable section

open ContinuousLinearMap InnerProductSpace MeasureTheory
open scoped InnerProductSpace

namespace Papers.arxiv_2308_07887

/-! ### 1. Empirical Operators and Regularized Estimators -/

section EmpiricalOperators

variable {X : Type*}
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Empirical covariance operator `S_{X_p}^* S_{X_p} : H →L[ℝ] H` for sample `x : Fin n → X`. -/
def empCovOp {n : ℕ} (x : Fin n → X) : H →L[ℝ] H :=
  RKHS.empiricalCovOp H x

/-- Unfolding formula for `empCovOp`. -/
theorem empCovOp_def {n : ℕ} (x : Fin n → X) :
    empCovOp H x = RKHS.empiricalCovOp H x := by rfl

/-- Action of `empCovOp` on `f : H`. -/
@[simp, grind =]
theorem empCovOp_apply {n : ℕ} (x : Fin n → X) (f : H) :
    empCovOp H x f = (n : ℝ)⁻¹ • ∑ i : Fin n, RKHS.kerFun H (x i) (f (x i)) :=
  RKHS.empiricalCovOp_apply x f

/-- `empCovOp H x` is a positive bounded operator on `H`. -/
theorem isPositive_empCovOp {n : ℕ} (x : Fin n → X) :
    (empCovOp H x).IsPositive :=
  RKHS.isPositive_empiricalCovOp H x

/-- `empCovOp H x` is self-adjoint on `H`. -/
theorem isSelfAdjoint_empCovOp {n : ℕ} (x : Fin n → X) :
    IsSelfAdjoint (empCovOp H x) :=
  RKHS.isSelfAdjoint_empiricalCovOp H x

/-- `0 ≤ empCovOp H x` in the C*-algebraic / operator order on `H →L[ℝ] H`. -/
theorem nonneg_empCovOp {n : ℕ} (x : Fin n → X) :
    0 ≤ empCovOp H x :=
  nonneg_iff_isPositive.mpr (isPositive_empCovOp H x)

/-- Empirical right-hand side `S_{X_q}^* S_{X_q} 1 = m⁻¹ • ∑ j, kerFun H (y j) 1 : H`. -/
def empRHS {m : ℕ} (y : Fin m → X) : H :=
  RKHS.empiricalRHS H y (fun _ ↦ (1 : ℝ))

/-- Unfolding formula for `empRHS`. -/
theorem empRHS_def {m : ℕ} (y : Fin m → X) :
    empRHS H y = (m : ℝ)⁻¹ • ∑ j : Fin m, RKHS.kerFun H (y j) 1 :=
  RKHS.empiricalRHS_def H y (fun _ ↦ (1 : ℝ))

/-- Lavrentiev / KuLSIF regularized Radon-Nikodym estimator
`β_X^λ = (λ I + S_{X_p}^* S_{X_p})⁻¹ S_{X_q}^* S_{X_q} 1`. -/
def lavrentievEstimator {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) : H :=
  (RKHS.empiricalResolvent H x hlam).symm (empRHS H y)

/-- Unfolding formula for `lavrentievEstimator`. -/
theorem lavrentievEstimator_def {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    {lam : ℝ} (hlam : 0 < lam) :
    lavrentievEstimator H x y hlam =
      (RKHS.empiricalResolvent H x hlam).symm (empRHS H y) := by rfl

/-- General spectral-filter regularized estimator
`β_X^λ = g_λ(S_{X_p}^* S_{X_p}) S_{X_q}^* S_{X_q} 1`. -/
def genRegEstimator {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    (g : ℝ → ℝ → ℝ) (lam : ℝ) : H :=
  cfc (g lam) (empCovOp H x) (empRHS H y)

/-- Unfolding formula for `genRegEstimator`. -/
theorem genRegEstimator_def {n m : ℕ} (x : Fin n → X) (y : Fin m → X)
    (g : ℝ → ℝ → ℝ) (lam : ℝ) :
    genRegEstimator H x y g lam =
      cfc (g lam) (empCovOp H x) (empRHS H y) := by rfl

/-- Auxiliary noise-free regularized approximation
`β̄^λ = g_λ(S_{X_p}^* S_{X_p}) S_{X_p}^* S_{X_p} β`. -/
def approxBar {n : ℕ} (x : Fin n → X) (g : ℝ → ℝ → ℝ) (lam : ℝ) (β : H) : H :=
  cfc (g lam) (empCovOp H x) (empCovOp H x β)

/-- Unfolding formula for `approxBar`. -/
theorem approxBar_def {n : ℕ} (x : Fin n → X) (g : ℝ → ℝ → ℝ) (lam : ℝ) (β : H) :
    approxBar H x g lam β = cfc (g lam) (empCovOp H x) (empCovOp H x β) := by rfl

end EmpiricalOperators

/-! ### 2. Population Covariance, Regularized Christoffel Function, and Perturbation Quantities -/

section PopOperatorsAndCapacity

variable {X : Type*} [MeasurableSpace X]
variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]

/-- Population covariance operator `T_p = J_p^* J_p : H →L[ℝ] H` defined as the Bochner integral
`∫ x, (kerFun H x).comp (eval H x) ∂p`. -/
def popCovOp (p : Measure X) : H →L[ℝ] H :=
  RKHS.covOp H p

/-- Unfolding formula for `popCovOp`. -/
theorem popCovOp_def (p : Measure X) :
    popCovOp H p = RKHS.covOp H p := by rfl

/-- Regularized Christoffel function
`C_λ(x) = ⟪K(·, x), (λ I + T_p)⁻¹ K(·, x)⟫_H` for positive `T_p = popCovOp H p` and `λ > 0`. -/
def christoffelFun (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : X) : ℝ :=
  ⟪RKHS.kerFun H x 1,
    (ContinuousLinearMap.posAddSmulEquiv (popCovOp H p) hTp hlam).symm (RKHS.kerFun H x 1)⟫_ℝ

/-- Unfolding formula for `christoffelFun`. -/
theorem christoffelFun_def (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) (x : X) :
    christoffelFun H p hTp hlam x =
      ⟪RKHS.kerFun H x 1,
        (ContinuousLinearMap.posAddSmulEquiv (popCovOp H p) hTp hlam).symm
          (RKHS.kerFun H x 1)⟫_ℝ := by rfl

/-- Uniform Christoffel capacity `N_∞(λ) = sup_{x ∈ X} C_λ(x)`. -/
def supChristoffelFun (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  sSup (Set.range (christoffelFun H p hTp hlam))

/-- Unfolding formula for `supChristoffelFun`. -/
theorem supChristoffelFun_def (p : Measure X) (hTp : (popCovOp H p).IsPositive)
    {lam : ℝ} (hlam : 0 < lam) :
    supChristoffelFun H p hTp hlam = sSup (Set.range (christoffelFun H p hTp hlam)) := by rfl

/-- Operator norm ratio `Ξ = ‖(λ I + T_p)(λ I + S_{X_p}^* S_{X_p})⁻¹‖`. -/
def xiRatioOpNorm {n : ℕ} (p : Measure X) (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) : ℝ :=
  ‖(popCovOp H p + lam • (1 : H →L[ℝ] H)).comp
    (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap‖

/-- Unfolding formula for `xiRatioOpNorm`. -/
theorem xiRatioOpNorm_def {n : ℕ} (p : Measure X) (x : Fin n → X) {lam : ℝ} (hlam : 0 < lam) :
    xiRatioOpNorm H p x hlam =
      ‖(popCovOp H p + lam • (1 : H →L[ℝ] H)).comp
        (RKHS.empiricalResolvent H x hlam).symm.toContinuousLinearMap‖ := by rfl

end PopOperatorsAndCapacity

section ScalarScales

/-- Covariance concentration scale
`B_{n,λ} = (2 κ_0 / √n) * (κ_0 / √(n λ) + √N(λ))`. -/
def bnAux (κ₀ : ℝ) (n : ℕ) (lam effDim : ℝ) : ℝ :=
  (2 * κ₀ / Real.sqrt (n : ℝ)) * (κ₀ / Real.sqrt ((n : ℝ) * lam) + Real.sqrt effDim)

/-- Unfolding formula for `bnAux`. -/
theorem bnAux_def (κ₀ : ℝ) (n : ℕ) (lam effDim : ℝ) :
    bnAux κ₀ n lam effDim =
      (2 * κ₀ / Real.sqrt (n : ℝ)) * (κ₀ / Real.sqrt ((n : ℝ) * lam) + Real.sqrt effDim) := by
  rfl

/-- Resolvent stability quantity `Υ(λ) = (B_{n,λ} / √λ)^2 + 1`. -/
def upsilonAux (κ₀ : ℝ) (n : ℕ) (lam effDim : ℝ) : ℝ :=
  (bnAux κ₀ n lam effDim / Real.sqrt lam) ^ 2 + 1

/-- Unfolding formula for `upsilonAux`. -/
theorem upsilonAux_def (κ₀ : ℝ) (n : ℕ) (lam effDim : ℝ) :
    upsilonAux κ₀ n lam effDim = (bnAux κ₀ n lam effDim / Real.sqrt lam) ^ 2 + 1 := by rfl

end ScalarScales

/-! ### 3. Regularization Filters and General Source Conditions -/

section FiltersAndSources

/-- Residual function `r_λ(t) = 1 - t * g_λ(t)` of a spectral regularization filter `g`. -/
def regResidual (g : ℝ → ℝ → ℝ) (lam t : ℝ) : ℝ :=
  1 - t * g lam t

/-- Unfolding formula for `regResidual`. -/
theorem regResidual_def (g : ℝ → ℝ → ℝ) (lam t : ℝ) :
    regResidual g lam t = 1 - t * g lam t := by rfl

/-- Evaluation lemma for `regResidual`. -/
@[simp, grind =]
theorem regResidual_apply (g : ℝ → ℝ → ℝ) (lam t : ℝ) :
    regResidual g lam t = 1 - t * g lam t := by rfl

/-- A parametrized family `g_λ : ℝ → ℝ` (`λ > 0`) is a **general regularization scheme** on `[0, c]`
with constants `γ_0, γ_{-1/2}, γ_{-1} > 0` if on `(0, c]` it satisfies `|1 - t g_λ(t)| ≤ γ_0`,
`√t |g_λ(t)| ≤ γ_{-1/2} / √λ`, and `|g_λ(t)| ≤ γ_{-1} / λ`. -/
structure IsRegularizationFilter (c γ₀ γ_half γ_neg1 : ℝ) (g : ℝ → ℝ → ℝ) : Prop where
  /-- Positivity of the filter constants `γ_0, γ_{-1/2}, γ_{-1}`. -/
  constants_pos : 0 < γ₀ ∧ 0 < γ_half ∧ 0 < γ_neg1
  /-- Residual uniform bound `sup_{0 < t ≤ c} |1 - t g_λ(t)| ≤ γ_0`. -/
  residual_bound : ∀ {lam t : ℝ}, 0 < lam → t ∈ Set.Ioc 0 c → |1 - t * g lam t| ≤ γ₀
  /-- Half-power filter bound `sup_{0 < t ≤ c} √t |g_λ(t)| ≤ γ_{-1/2} / √λ`. -/
  sqrt_filter_bound : ∀ {lam t : ℝ}, 0 < lam → t ∈ Set.Ioc 0 c →
    Real.sqrt t * |g lam t| ≤ γ_half / Real.sqrt lam
  /-- Filter sup-norm bound `sup_{0 < t ≤ c} |g_λ(t)| ≤ γ_{-1} / λ`. -/
  filter_bound : ∀ {lam t : ℝ}, 0 < lam → t ∈ Set.Ioc 0 c → |g lam t| ≤ γ_neg1 / lam

/-- A regularization filter `g` has **qualification** `s > 0` with constant `γ_s > 0` on `[0, c]`
if `t^s |1 - t g_λ(t)| ≤ γ_s λ^s` for all `λ > 0` and `t ∈ (0, c]`. -/
def HasQualification (c s γ_s : ℝ) (g : ℝ → ℝ → ℝ) : Prop :=
  0 < s ∧ 0 < γ_s ∧ ∀ {lam t : ℝ}, 0 < lam → t ∈ Set.Ioc 0 c →
    t ^ s * |1 - t * g lam t| ≤ γ_s * lam ^ s

/-- Characterization of `HasQualification`. -/
@[simp, grind =]
theorem hasQualification_iff (c s γ_s : ℝ) (g : ℝ → ℝ → ℝ) :
    HasQualification c s γ_s g ↔
      0 < s ∧ 0 < γ_s ∧ ∀ {lam t : ℝ}, 0 < lam → t ∈ Set.Ioc 0 c →
        t ^ s * |1 - t * g lam t| ≤ γ_s * lam ^ s :=
  Iff.rfl

/-- Qualification `s` **covers** an index function `φ` on `(0, c]` if `t ↦ t^s / φ(t)` is
monotone non-decreasing on `(0, c]` and `0 < φ(t)` on `(0, c]`. -/
def CoversIndexFun (c s : ℝ) (φ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ioc 0 c, 0 < φ t) ∧ MonotoneOn (fun t ↦ t ^ s / φ t) (Set.Ioc 0 c)

/-- Characterization of `CoversIndexFun`. -/
@[simp, grind =]
theorem coversIndexFun_iff (c s : ℝ) (φ : ℝ → ℝ) :
    CoversIndexFun c s φ ↔
      (∀ t ∈ Set.Ioc 0 c, 0 < φ t) ∧ MonotoneOn (fun t ↦ t ^ s / φ t) (Set.Ioc 0 c) :=
  Iff.rfl

/-- A continuous function `ψ : ℝ → ℝ` is **operator monotone** on `[0, c]` if for every real
Hilbert space `H` and self-adjoint operators `U, V : H →L[ℝ] H` with spectra in `[0, c]`,
`U ≤ V` implies `cfc ψ U ≤ cfc ψ V`. -/
def IsOperatorMonotoneOn.{u} (c : ℝ) (ψ : ℝ → ℝ) : Prop :=
  ContinuousOn ψ (Set.Icc 0 c) ∧
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V : H →L[ℝ] H), IsSelfAdjoint U → IsSelfAdjoint V →
    spectrum ℝ U ⊆ Set.Icc 0 c → spectrum ℝ V ⊆ Set.Icc 0 c → U ≤ V → cfc ψ U ≤ cfc ψ V

/-- Characterization of `IsOperatorMonotoneOn`. -/
@[simp, grind =]
theorem isOperatorMonotoneOn_iff.{u} (c : ℝ) (ψ : ℝ → ℝ) :
    IsOperatorMonotoneOn.{u} c ψ ↔
      ContinuousOn ψ (Set.Icc 0 c) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (U V : H →L[ℝ] H), IsSelfAdjoint U → IsSelfAdjoint V →
        spectrum ℝ U ⊆ Set.Icc 0 c → spectrum ℝ V ⊆ Set.Icc 0 c → U ≤ V → cfc ψ U ≤ cfc ψ V :=
  Iff.rfl

/-- A continuous function `ξ : ℝ → ℝ` is **operator concave** on `[0, c]` if for every real
Hilbert space `H`, self-adjoint operators `U, V : H →L[ℝ] H` with spectra in `[0, c]`, and
`θ ∈ [0, 1]`, `(1 - θ) • cfc ξ U + θ • cfc ξ V ≤ cfc ξ ((1 - θ) • U + θ • V)`. -/
def IsOperatorConcaveOn.{u} (c : ℝ) (ξ : ℝ → ℝ) : Prop :=
  ContinuousOn ξ (Set.Icc 0 c) ∧
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V : H →L[ℝ] H), IsSelfAdjoint U → IsSelfAdjoint V →
    spectrum ℝ U ⊆ Set.Icc 0 c → spectrum ℝ V ⊆ Set.Icc 0 c →
    ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 →
    (1 - θ) • cfc ξ U + θ • cfc ξ V ≤ cfc ξ ((1 - θ) • U + θ • V)

/-- Characterization of `IsOperatorConcaveOn`. -/
@[simp, grind =]
theorem isOperatorConcaveOn_iff.{u} (c : ℝ) (ξ : ℝ → ℝ) :
    IsOperatorConcaveOn.{u} c ξ ↔
      ContinuousOn ξ (Set.Icc 0 c) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (U V : H →L[ℝ] H), IsSelfAdjoint U → IsSelfAdjoint V →
        spectrum ℝ U ⊆ Set.Icc 0 c → spectrum ℝ V ⊆ Set.Icc 0 c →
        ∀ {θ : ℝ}, θ ∈ Set.Icc (0 : ℝ) 1 →
        (1 - θ) • cfc ξ U + θ • cfc ξ V ≤ cfc ξ ((1 - θ) • U + θ • V) :=
  Iff.rfl

/-- A function `ϑ : ℝ → ℝ` is **operator Lipschitz** on `[0, c]` with constant `L_ϑ ≥ 0` if
`‖cfc ϑ U - cfc ϑ V‖ ≤ L_ϑ * ‖U - V‖` for all self-adjoint operators `U, V` with spectra in
`[0, c]`. -/
def IsOperatorLipschitzOn.{u} (c L_ϑ : ℝ) (ϑ : ℝ → ℝ) : Prop :=
  0 ≤ L_ϑ ∧ ContinuousOn ϑ (Set.Icc 0 c) ∧
  ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (U V : H →L[ℝ] H), IsSelfAdjoint U → IsSelfAdjoint V →
    spectrum ℝ U ⊆ Set.Icc 0 c → spectrum ℝ V ⊆ Set.Icc 0 c →
    ‖cfc ϑ U - cfc ϑ V‖ ≤ L_ϑ * ‖U - V‖

/-- Characterization of `IsOperatorLipschitzOn`. -/
@[simp, grind =]
theorem isOperatorLipschitzOn_iff.{u} (c L_ϑ : ℝ) (ϑ : ℝ → ℝ) :
    IsOperatorLipschitzOn.{u} c L_ϑ ϑ ↔
      0 ≤ L_ϑ ∧ ContinuousOn ϑ (Set.Icc 0 c) ∧
      ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
        (U V : H →L[ℝ] H), IsSelfAdjoint U → IsSelfAdjoint V →
        spectrum ℝ U ⊆ Set.Icc 0 c → spectrum ℝ V ⊆ Set.Icc 0 c →
        ‖cfc ϑ U - cfc ϑ V‖ ≤ L_ϑ * ‖U - V‖ :=
  Iff.rfl

/-- Split index-function class `F(0, c)`: `φ(t) = ϑ(t) * ψ(t)` where `ϑ` is non-decreasing and
operator Lipschitz with `ϑ(0) = 0`, and `ψ` is operator monotone with `ψ(0) = 0`. -/
structure ClassFIndexFun.{u} (c L_ϑ : ℝ) (φ ϑ ψ : ℝ → ℝ) : Prop where
  /-- Product splitting `φ(t) = ϑ(t) * ψ(t)`. -/
  split_eq : ∀ t, φ t = ϑ t * ψ t
  /-- Vanishing of `ϑ` at `0`. -/
  theta_zero : ϑ 0 = 0
  /-- Monotonicity of `ϑ` on `[0, c]`. -/
  theta_mono : MonotoneOn ϑ (Set.Icc 0 c)
  /-- Operator Lipschitz regularity of `ϑ` on `[0, c]`. -/
  theta_opLip : IsOperatorLipschitzOn.{u} c L_ϑ ϑ
  /-- Vanishing of `ψ` at `0`. -/
  psi_zero : ψ 0 = 0
  /-- Operator monotonicity of `ψ` on `[0, c]`. -/
  psi_opMono : IsOperatorMonotoneOn.{u} c ψ

/-- General source condition for the reproducing kernel sections `K(·, x)` (Assumption 3.2):
`K(·, x) = ξ(T_p) v_x` with `‖v_x‖ ≤ c_ker`, where `ξ` is an operator-concave index function on
`[0, ‖T_p‖]` and `ξ^2` is covered by qualification `s = 1`. -/
structure KernelSourceCondition.{u, v} {X : Type v} [MeasurableSpace X]
    (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H X ℝ] (p : Measure X) (c_ker : ℝ) (ξ : ℝ → ℝ) : Prop where
  /-- Nonnegativity of the uniform source norm bound `c_ker`. -/
  c_nonneg : 0 ≤ c_ker
  /-- Operator concavity of `ξ` on `[0, ‖T_p‖]`. -/
  xi_opConcave : IsOperatorConcaveOn.{u} ‖popCovOp H p‖ ξ
  /-- Vanishing of `ξ` at `0`. -/
  xi_zero : ξ 0 = 0
  /-- Nonnegativity of `ξ` on `[0, ‖T_p‖]`. -/
  xi_nonneg : ∀ t ∈ Set.Icc 0 ‖popCovOp H p‖, 0 ≤ ξ t
  /-- Qualification `s = 1` covers `ξ^2` on `(0, ‖T_p‖]`. -/
  xi_sq_covered : CoversIndexFun ‖popCovOp H p‖ 1 (fun t ↦ ξ t ^ 2)
  /-- Uniformly bounded source representatives `v_x` for every kernel section `K(·, x)`. -/
  section_source : ∀ x : X, ∃ v : H, ‖v‖ ≤ c_ker ∧
    RKHS.kerFun H x 1 = cfc ξ (popCovOp H p) v

end FiltersAndSources

end Papers.arxiv_2308_07887

end
