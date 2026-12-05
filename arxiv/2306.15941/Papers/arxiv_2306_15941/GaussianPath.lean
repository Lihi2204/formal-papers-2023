module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raashid Altaf, Pravesh Biyani, "Stochastic
   Trip Planning in High Dimensional Public Transit Network", arXiv:2306.15941v1,
   https://arxiv.org/abs/2306.15941v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Correlation
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Filter.Extr
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance

import PaperLib.Analysis.PositiveDefinite.AnalyticClosure
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Process Path Modeling, Likelihood, Correlation, and Optimality Index

This module formalizes the Gaussian-process edge-density, likelihood, path-sum, correlation, and
optimality-index results from Sections 4.1, 4.2, 4.3, and 4.5 of Raashid Altaf and Pravesh Biyani,
*Stochastic Trip Planning in High Dimensional Public Transit Network* (`arXiv:2306.15941`), proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* **Section 4.1 (Squared-exponential kernel & Gaussian marginal likelihood)**:
  * `Papers.«arxiv-2306.15941».rbfKernel`, `rbfKernel_def`, `rbfKernel_symm`, `rbfKernel_nonneg`,
    `rbfKernel_self`, `posSemidef_rbfKernel`: squared-exponential covariance kernel and its positive
    semidefiniteness via `TauCeti.posSemidef_real_exp_mul`.
  * `Papers.«arxiv-2306.15941».gaussianMarginalLikelihood`, `gaussianNegLogLikelihood`,
    `gaussianMarginalLikelihood_pos`, `neg_log_gaussianMarginalLikelihood`,
    `isMaxOn_gaussianMarginalLikelihood_iff_isMinOn_nll`: Gaussian marginal likelihood, negative
    log-likelihood identity, and equivalence of maximization and NLL minimization.
* **Section 4.2 (Path sum as a Gaussian process & Note 1)**:
  * `Papers.«arxiv-2306.15941».isGaussianProcess_sum`, `integral_sum_process`,
    `covariance_sum_process`, `covariance_sum_process_self`, `variance_sum_process_self`: closure
    of jointly Gaussian processes under finite summation, mean additivity, two-time covariance,
    and equal-time variance decomposition.
  * `Papers.«arxiv-2306.15941».exists_jointGaussianProcess_cov_eq_I_counterexample`: counterexample
    showing the two-time formula requires `cov[w j t, w j' t'] + cov[w j' t, w j t']` rather than
    `2 * cov[w j t, w j' t']` when `t ≠ t'`.
* **Section 4.3 (Pearson correlation scaling)**:
  * `Papers.«arxiv-2306.15941».covariance_eq_pearsonCorr_mul_sqrt`,
    `abs_pearsonCorr_le_one_of_hasGaussianLaw`, `pearsonCorr_mem_Icc_of_hasGaussianLaw`.
* **Section 4.5 (Optimality index integral & Note 2)**:
  * `Papers.«arxiv-2306.15941».stdNormalCDF`, `hasLaw_strict_gt_gaussianReal`,
    `optimalityIndex_eq_integral_of_iIndepFun_gaussian`: repaired optimality-index integral under
    mutual independence (`ProbabilityTheory.iIndepFun`).
  * `Papers.«arxiv-2306.15941».exists_pairwiseIndep_gaussian_optimalityIndex_ne_integral`: explicit
    pairwise-independent Gaussian family whose optimality index differs from the product integral.

## Source correspondence

* Section 4.1 (`eq:kernel` and marginal likelihood): `rbfKernel`, `posSemidef_rbfKernel`,
  `gaussianMarginalLikelihood`, `gaussianNegLogLikelihood`,
  `isMaxOn_gaussianMarginalLikelihood_iff_isMinOn_nll`.
* Section 4.2 (s-t path as a Gaussian process): `isGaussianProcess_sum`, `integral_sum_process`,
  `covariance_sum_process`, `covariance_sum_process_self`,
  `exists_jointGaussianProcess_cov_eq_I_counterexample`.
* Section 4.3 (`eq:cov`): `covariance_eq_pearsonCorr_mul_sqrt`,
  `abs_pearsonCorr_le_one_of_hasGaussianLaw`.
* Section 4.5 (stochastic shortest path optimality index): `stdNormalCDF`,
  `hasLaw_strict_gt_gaussianReal`, `optimalityIndex_eq_integral_of_iIndepFun_gaussian`,
  `exists_pairwiseIndep_gaussian_optimalityIndex_ne_integral`.

## Formalization notes

* **Note 1 (Section 4.2, Eq. (I))**: At distinct times `t ≠ t^*`, expanding
  `cov(∑ j, w j t, ∑ j', w j' t^*)` produces `cov(w j t, w j' t^*) + cov(w j' t, w j t^*)` for
  `j < j'`, not `2 * cov(w j t, w j' t^*)`. The rotated bivariate Gaussian process in
  `exists_jointGaussianProcess_cov_eq_I_counterexample` yields `0` on the left and `2` in Eq. (I).
* **Note 2 (Section 4.5)**: Pairwise independence of Gaussian path lengths does not imply
  conditional factorization given one path length;
  `optimalityIndex_eq_integral_of_iIndepFun_gaussian` holds under mutual independence (`iIndepFun`),
  and `exists_pairwiseIndep_gaussian_optimalityIndex_ne_integral` constructs a
  pairwise-independent triple of Gaussians violating the integral formula.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal

namespace Papers.arxiv_2306_15941

/-! ### Section 4.1: Squared-Exponential Kernel & Gaussian Marginal Likelihood -/

section Section41

/-- The squared-exponential (RBF) covariance kernel with signal amplitude `σ` and length scale
`l`, given by `σ ^ 2 * exp (-((x - y) ^ 2) / (2 * l ^ 2))`. -/
noncomputable def rbfKernel (σ l x y : ℝ) : ℝ :=
  σ ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * l ^ 2))

/-- Definitional unfolding of `rbfKernel`. -/
theorem rbfKernel_def (σ l x y : ℝ) :
    rbfKernel σ l x y = σ ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * l ^ 2)) :=
  rfl

/-- Symmetry of the squared-exponential kernel in its spatial arguments. -/
theorem rbfKernel_symm (σ l x y : ℝ) : rbfKernel σ l x y = rbfKernel σ l y x := by
  simp only [rbfKernel_def, sub_sq]
  ring_nf

/-- Nonnegativity of the squared-exponential kernel. -/
theorem rbfKernel_nonneg (σ l x y : ℝ) : 0 ≤ rbfKernel σ l x y := by
  rw [rbfKernel_def]
  positivity

/-- Value of the squared-exponential kernel on the diagonal `x = y`. -/
@[simp, grind =]
theorem rbfKernel_self (σ l x : ℝ) : rbfKernel σ l x x = σ ^ 2 := by
  simp [rbfKernel_def]

/-- When the length scale `l` is `0`, `rbfKernel` evaluates to the constant `σ ^ 2`. -/
@[simp, grind =]
theorem rbfKernel_zero_length (σ x y : ℝ) : rbfKernel σ 0 x y = σ ^ 2 := by
  simp [rbfKernel_def]

/-- The squared-exponential kernel `rbfKernel σ l` is positive semidefinite on `ℝ` for every
`σ, l : ℝ`. -/
theorem posSemidef_rbfKernel (σ l : ℝ) : Matrix.PosSemidef (rbfKernel σ l) := by
  by_cases hl : l = 0
  · subst hl
    have heq : rbfKernel σ 0 = fun _ _ : ℝ ↦ σ ^ 2 := by
      ext x y
      exact rbfKernel_zero_length σ x y
    rw [heq]
    exact TauCeti.posSemidef_const_of_nonneg (sq_nonneg σ)
  · let φ : ℝ → ℝ := fun x ↦ σ * Real.exp (-(x ^ 2) / (2 * l ^ 2))
    have hrank : Matrix.PosSemidef (fun x y : ℝ ↦ star (φ x) * φ y) :=
      TauCeti.posSemidef_rankOne φ
    have hexp :
        Matrix.PosSemidef
          ((Matrix.of fun x y : ℝ ↦ Real.exp (x * y)).submatrix
            (fun x : ℝ ↦ x / l) (fun x : ℝ ↦ x / l)) :=
      TauCeti.posSemidef_real_exp_mul.submatrix (fun x : ℝ ↦ x / l)
    have hhad := hrank.hadamard hexp
    have heq : ((Matrix.of fun x y : ℝ ↦ star (φ x) * φ y) ⊙
        ((Matrix.of fun x y : ℝ ↦ Real.exp (x * y)).submatrix
          (fun x : ℝ ↦ x / l) (fun x : ℝ ↦ x / l))) = rbfKernel σ l := by
      ext x y
      simp only [Matrix.hadamard_apply, Matrix.submatrix_apply, Matrix.of_apply, star_trivial,
        φ, rbfKernel_def]
      calc
        (σ * Real.exp (-(x ^ 2) / (2 * l ^ 2)) * (σ * Real.exp (-(y ^ 2) / (2 * l ^ 2)))) *
            Real.exp (x / l * (y / l))
          = σ ^ 2 * (Real.exp (-(x ^ 2) / (2 * l ^ 2)) *
              Real.exp (-(y ^ 2) / (2 * l ^ 2)) * Real.exp (x / l * (y / l))) := by ring
        _ = σ ^ 2 * Real.exp (-(x ^ 2) / (2 * l ^ 2) + -(y ^ 2) / (2 * l ^ 2) +
              x / l * (y / l)) := by rw [← Real.exp_add, ← Real.exp_add]
        _ = σ ^ 2 * Real.exp (-((x - y) ^ 2) / (2 * l ^ 2)) := by
            congr 2
            field_simp [hl]
            ring
    exact heq ▸ hhad

/-- Multivariate Gaussian marginal likelihood of observation vector `y : Fin d → ℝ` under mean `μ`
and covariance matrix `S`. -/
noncomputable def gaussianMarginalLikelihood {d : ℕ} (y μ : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (Real.sqrt ((2 * Real.pi) ^ d * S.det))⁻¹ *
    Real.exp (-((y - μ) ⬝ᵥ (S⁻¹ *ᵥ (y - μ))) / 2)

/-- Definitional unfolding of `gaussianMarginalLikelihood`. -/
theorem gaussianMarginalLikelihood_def {d : ℕ} (y μ : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianMarginalLikelihood y μ S =
      (Real.sqrt ((2 * Real.pi) ^ d * S.det))⁻¹ *
        Real.exp (-((y - μ) ⬝ᵥ (S⁻¹ *ᵥ (y - μ))) / 2) :=
  rfl

/-- Multivariate Gaussian negative marginal log-likelihood of observation vector `y : Fin d → ℝ`
under mean `μ` and covariance matrix `S`. -/
noncomputable def gaussianNegLogLikelihood {d : ℕ} (y μ : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ((y - μ) ⬝ᵥ (S⁻¹ *ᵥ (y - μ)) + Real.log S.det + (d : ℝ) * Real.log (2 * Real.pi)) / 2

/-- Definitional unfolding of `gaussianNegLogLikelihood`. -/
theorem gaussianNegLogLikelihood_def {d : ℕ} (y μ : Fin d → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) :
    gaussianNegLogLikelihood y μ S =
      ((y - μ) ⬝ᵥ (S⁻¹ *ᵥ (y - μ)) + Real.log S.det + (d : ℝ) * Real.log (2 * Real.pi)) / 2 :=
  rfl

/-- The multivariate Gaussian marginal likelihood is strictly positive whenever the covariance
matrix `S` is positive definite. -/
theorem gaussianMarginalLikelihood_pos {d : ℕ} {y μ : Fin d → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    0 < gaussianMarginalLikelihood y μ S := by
  have hdet : 0 < S.det := hS.det_pos
  have hden : 0 < (2 * Real.pi) ^ d * S.det := by positivity
  rw [gaussianMarginalLikelihood_def]
  positivity

/-- Exact identity relating `-log` of `gaussianMarginalLikelihood` to
`gaussianNegLogLikelihood` for any positive definite covariance matrix `S`. -/
theorem neg_log_gaussianMarginalLikelihood {d : ℕ} (y μ : Fin d → ℝ)
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) :
    -Real.log (gaussianMarginalLikelihood y μ S) = gaussianNegLogLikelihood y μ S := by
  have hdet : 0 < S.det := hS.det_pos
  have hpi : 0 < (2 * Real.pi) ^ d := by positivity
  have hden : 0 < (2 * Real.pi) ^ d * S.det := mul_pos hpi hdet
  have hsqrt : 0 < Real.sqrt ((2 * Real.pi) ^ d * S.det) := Real.sqrt_pos.mpr hden
  rw [gaussianMarginalLikelihood_def, gaussianNegLogLikelihood_def,
    Real.log_mul (inv_ne_zero hsqrt.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp,
    Real.log_sqrt hden.le, Real.log_mul hpi.ne' hdet.ne', Real.log_pow]
  ring

/-- Maximizing the Gaussian marginal likelihood over a parameter set `s` is equivalent to
minimizing the negative marginal log-likelihood over `s`, provided the covariance matrices are
positive definite on `s`. -/
theorem isMaxOn_gaussianMarginalLikelihood_iff_isMinOn_nll
    {Θ : Type*} {d : ℕ} (s : Set Θ) (y : Fin d → ℝ)
    (μ : Θ → Fin d → ℝ) (S : Θ → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ θ ∈ s, (S θ).PosDef) {θ' : Θ} (hθ' : θ' ∈ s) :
    IsMaxOn (fun θ ↦ gaussianMarginalLikelihood y (μ θ) (S θ)) s θ' ↔
      IsMinOn (fun θ ↦ gaussianNegLogLikelihood y (μ θ) (S θ)) s θ' := by
  simp only [isMaxOn_iff, isMinOn_iff]
  refine ⟨fun h θ hθ ↦ ?_, fun h θ hθ ↦ ?_⟩
  · have hle := h θ hθ
    rw [← Real.log_le_log_iff (gaussianMarginalLikelihood_pos (hS θ hθ))
      (gaussianMarginalLikelihood_pos (hS θ' hθ'))] at hle
    rw [← neg_log_gaussianMarginalLikelihood y (μ θ') (hS θ' hθ'),
      ← neg_log_gaussianMarginalLikelihood y (μ θ) (hS θ hθ)]
    linarith
  · have hle := h θ hθ
    rw [← neg_log_gaussianMarginalLikelihood y (μ θ') (hS θ' hθ'),
      ← neg_log_gaussianMarginalLikelihood y (μ θ) (hS θ hθ)] at hle
    exact (Real.log_le_log_iff (gaussianMarginalLikelihood_pos (hS θ hθ))
      (gaussianMarginalLikelihood_pos (hS θ' hθ'))).mp (by linarith)

end Section41

/-! ### Section 4.2: Path Sum as a Gaussian Process & Erratum 1 -/

section Section42

private lemma sum_prod_diag_add_lt {ι : Type*} [LinearOrder ι] (s : Finset ι)
    (f : ι → ι → ℝ) :
    (∑ j ∈ s, ∑ j' ∈ s, f j j') =
      ∑ j ∈ s, f j j + ∑ j ∈ s, ∑ j' ∈ s with j < j', (f j j' + f j' j) := by
  classical
  have hsplit (j : ι) (hj : j ∈ s) :
      ∑ j' ∈ s, f j j' =
        f j j + (∑ j' ∈ s with j < j', f j j') + ∑ j' ∈ s with j' < j, f j j' := by
    have h1 : ∑ j' ∈ s, f j j' = f j j + ∑ j' ∈ s.erase j, f j j' :=
      (Finset.add_sum_erase s (f j) hj).symm
    have h2 : ∑ j' ∈ s.erase j, f j j' =
        (∑ j' ∈ s.erase j with j < j', f j j') + ∑ j' ∈ s.erase j with ¬ j < j', f j j' :=
      (Finset.sum_filter_add_sum_filter_not (s.erase j) (fun j' ↦ j < j') (f j)).symm
    have hf1 : (s.erase j).filter (fun j' ↦ j < j') = s.filter (fun j' ↦ j < j') := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨⟨_, hj'⟩, hlt⟩ ↦ ⟨hj', hlt⟩, fun ⟨hj', hlt⟩ ↦ ⟨⟨hlt.ne', hj'⟩, hlt⟩⟩
    have hf2 : (s.erase j).filter (fun j' ↦ ¬ j < j') = s.filter (fun j' ↦ j' < j) := by
      ext j'
      simp only [Finset.mem_filter, Finset.mem_erase]
      refine ⟨fun ⟨⟨hne, hj'⟩, hnlt⟩ ↦ ⟨hj', lt_of_le_of_ne (not_lt.mp hnlt) hne⟩,
        fun ⟨hj', hlt⟩ ↦ ⟨⟨hlt.ne, hj'⟩, not_lt.mpr hlt.le⟩⟩
    rw [h1, h2, hf1, hf2, add_assoc]
  have hswap :
      (∑ j ∈ s, ∑ j' ∈ s with j' < j, f j j') =
        ∑ j ∈ s, ∑ j' ∈ s with j < j', f j' j := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
  calc
    ∑ j ∈ s, ∑ j' ∈ s, f j j'
      = ∑ j ∈ s, ((f j j + ∑ j' ∈ s with j < j', f j j') +
          ∑ j' ∈ s with j' < j, f j j') := Finset.sum_congr rfl hsplit
    _ = (∑ j ∈ s, f j j + ∑ j ∈ s, ∑ j' ∈ s with j < j', f j j') +
          ∑ j ∈ s, ∑ j' ∈ s with j' < j, f j j' := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ j ∈ s, f j j +
          (∑ j ∈ s, ∑ j' ∈ s with j < j', f j j' +
            ∑ j ∈ s, ∑ j' ∈ s with j < j', f j' j) := by
        rw [hswap, add_assoc]
    _ = ∑ j ∈ s, f j j + ∑ j ∈ s, ∑ j' ∈ s with j < j', (f j j' + f j' j) := by
        simp_rw [← Finset.sum_add_distrib]

/-- Any finite sum of components of a jointly Gaussian process is again a Gaussian process. -/
theorem isGaussianProcess_sum {ι T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {w : ι → T → Ω → ℝ}
    (hw : ProbabilityTheory.IsGaussianProcess (fun p : ι × T ↦ w p.1 p.2) P)
    (s : Finset ι) :
    ProbabilityTheory.IsGaussianProcess (fun t ω ↦ ∑ j ∈ s, w j t ω) P := by
  classical
  refine hw.of_isGaussianProcess fun t ↦ ?_
  let I : Finset (ι × T) := s ×ˢ {t}
  let L : (I → ℝ) →L[ℝ] ℝ :=
    { toFun := fun x ↦ ∑ j ∈ s.attach, x ⟨(j.1, t), Finset.mem_product.mpr ⟨j.2, by simp⟩⟩
      map_add' := fun x y ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by simp [Finset.mul_sum]
      cont := by fun_prop }
  refine ⟨I, L, fun ω ↦ ?_⟩
  simp only [L, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk, Finset.restrict_def]
  exact (Finset.sum_attach s (fun j ↦ w j t ω)).symm

/-- Expectation of a finite path sum of a jointly Gaussian process equals the sum of the edge
expectations. -/
theorem integral_sum_process {ι T Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {w : ι → T → Ω → ℝ}
    (hw : ProbabilityTheory.IsGaussianProcess (fun p : ι × T ↦ w p.1 p.2) P)
    (s : Finset ι) (t : T) :
    ∫ ω, (∑ j ∈ s, w j t ω) ∂P = ∑ j ∈ s, ∫ ω, w j t ω ∂P :=
  integral_finsetSum s fun j _ ↦ (hw.hasGaussianLaw_eval (j, t)).integrable

/-- General two-time covariance decomposition for a finite sum of square-integrable processes. -/
theorem covariance_sum_process_of_memLp {ι T Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P] {w : ι → T → Ω → ℝ}
    (s : Finset ι) (t t' : T)
    (ht : ∀ j ∈ s, MemLp (w j t) 2 P) (ht' : ∀ j ∈ s, MemLp (w j t') 2 P) :
    cov[fun ω ↦ ∑ j ∈ s, w j t ω, fun ω ↦ ∑ j' ∈ s, w j' t' ω; P] =
      ∑ j ∈ s, cov[w j t, w j t'; P] +
        ∑ j ∈ s, ∑ j' ∈ s with j < j', (cov[w j t, w j' t'; P] + cov[w j' t, w j t'; P]) := by
  rw [covariance_fun_sum_fun_sum' ht ht']
  exact sum_prod_diag_add_lt s (fun j j' ↦ cov[w j t, w j' t'; P])

/-- General two-time covariance decomposition for a finite sum of a jointly Gaussian process. -/
theorem covariance_sum_process {ι T Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {w : ι → T → Ω → ℝ}
    (hw : ProbabilityTheory.IsGaussianProcess (fun p : ι × T ↦ w p.1 p.2) P)
    (s : Finset ι) (t t' : T) :
    cov[fun ω ↦ ∑ j ∈ s, w j t ω, fun ω ↦ ∑ j' ∈ s, w j' t' ω; P] =
      ∑ j ∈ s, cov[w j t, w j t'; P] +
        ∑ j ∈ s, ∑ j' ∈ s with j < j', (cov[w j t, w j' t'; P] + cov[w j' t, w j t'; P]) := by
  have hprob : IsProbabilityMeasure P := hw.isProbabilityMeasure
  exact covariance_sum_process_of_memLp s t t'
    (fun j _ ↦ (hw.hasGaussianLaw_eval (j, t)).memLp_two)
    (fun j _ ↦ (hw.hasGaussianLaw_eval (j, t')).memLp_two)

/-- Equal-time covariance decomposition for a finite sum of a jointly Gaussian process. -/
theorem covariance_sum_process_self {ι T Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {w : ι → T → Ω → ℝ}
    (hw : ProbabilityTheory.IsGaussianProcess (fun p : ι × T ↦ w p.1 p.2) P)
    (s : Finset ι) (t : T) :
    cov[fun ω ↦ ∑ j ∈ s, w j t ω, fun ω ↦ ∑ j' ∈ s, w j' t ω; P] =
      ∑ j ∈ s, Var[w j t; P] +
        2 * ∑ j ∈ s, ∑ j' ∈ s with j < j', cov[w j t, w j' t; P] := by
  rw [covariance_sum_process hw s t t]
  have hdiag : ∑ j ∈ s, cov[w j t, w j t; P] = ∑ j ∈ s, Var[w j t; P] := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact covariance_self (hw.aemeasurable (j, t))
  have hoff :
      (∑ j ∈ s, ∑ j' ∈ s with j < j', (cov[w j t, w j' t; P] + cov[w j' t, w j t; P])) =
        2 * ∑ j ∈ s, ∑ j' ∈ s with j < j', cov[w j t, w j' t; P] := by
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [covariance_comm (w j' t) (w j t), two_mul]
  rw [hdiag, hoff]

/-- Equal-time variance of a finite sum of a jointly Gaussian process. -/
theorem variance_sum_process_self {ι T Ω : Type*} [LinearOrder ι]
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {w : ι → T → Ω → ℝ}
    (hw : ProbabilityTheory.IsGaussianProcess (fun p : ι × T ↦ w p.1 p.2) P)
    (s : Finset ι) (t : T) :
    Var[fun ω ↦ ∑ j ∈ s, w j t ω; P] =
      ∑ j ∈ s, Var[w j t; P] +
        2 * ∑ j ∈ s, ∑ j' ∈ s with j < j', cov[w j t, w j' t; P] := by
  have hm : AEMeasurable (fun ω ↦ ∑ j ∈ s, w j t ω) P :=
    (isGaussianProcess_sum hw s).aemeasurable t
  rw [← covariance_self hm]
  exact covariance_sum_process_self hw s t

private noncomputable abbrev erratum1Measure : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (gaussianReal 0 1)

private noncomputable def erratum1Weight (i : Fin 2) (t : ℝ) (ω : ℝ × ℝ) : ℝ :=
  if i = 0 then ω.1 * Real.cos t + ω.2 * Real.sin t else ω.1 * Real.sin t - ω.2 * Real.cos t

private lemma erratum1_isGaussianProcess :
    ProbabilityTheory.IsGaussianProcess
      (fun p : Fin 2 × ℝ ↦ erratum1Weight p.1 p.2) erratum1Measure := by
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) erratum1Measure :=
    measurePreserving_fst.hasLaw
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 1) erratum1Measure :=
    measurePreserving_snd.hasLaw
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd erratum1Measure :=
    indepFun_prod measurable_id measurable_id
  have hid : HasGaussianLaw (id : ℝ × ℝ → ℝ × ℝ) erratum1Measure :=
    hind.hasGaussianLaw h1.hasGaussianLaw h2.hasGaussianLaw
  let L (p : Fin 2 × ℝ) : (ℝ × ℝ) →L[ℝ] ℝ :=
    if p.1 = 0 then
      Real.cos p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        Real.sin p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
    else
      Real.sin p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ -
        Real.cos p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ
  refine ⟨fun I ↦ ?_⟩
  let K : (ℝ × ℝ) →L[ℝ] (I → ℝ) :=
    { toFun := fun x p ↦ L p.1 x
      map_add' := fun x y ↦ by ext p; simp
      map_smul' := fun c x ↦ by ext p; simp
      cont := continuous_pi fun p ↦ (L p.1).continuous }
  have heq : (fun ω ↦ I.restrict (fun p : Fin 2 × ℝ ↦ erratum1Weight p.1 p.2 ω)) =
      K ∘ (id : ℝ × ℝ → ℝ × ℝ) := by
    ext ω p
    by_cases hp : p.1.1 = 0 <;> simp [K, L, erratum1Weight, hp] <;> ring
  rw [heq]
  exact hid.map K

/-- **Two-time cross-covariance counterexample**: a jointly Gaussian bivariate process `w` on
`ℝ × ℝ` with standard normal independent coordinates satisfies
`cov[w 0 0 + w 1 0, w 0 (π/2) + w 1 (π/2); P] = 0`, whereas replacing
`cov[w j t, w j' t'] + cov[w j' t, w j t']` by `2 * cov[w j t, w j' t']` evaluates to `2 ≠ 0`. -/
theorem exists_jointGaussianProcess_cov_eq_I_counterexample :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (w : Fin 2 → ℝ → Ω → ℝ) (t t' : ℝ),
      IsProbabilityMeasure P ∧
      ProbabilityTheory.IsGaussianProcess (fun p : Fin 2 × ℝ ↦ w p.1 p.2) P ∧
      cov[fun ω ↦ ∑ j : Fin 2, w j t ω, fun ω ↦ ∑ j' : Fin 2, w j' t' ω; P] ≠
        (∑ j : Fin 2, cov[w j t, w j t'; P]) +
          2 * ∑ j : Fin 2, ∑ j' : Fin 2 with j < j', cov[w j t, w j' t'; P] := by
  refine ⟨ℝ × ℝ, inferInstance, erratum1Measure, erratum1Weight, 0, Real.pi / 2,
    inferInstance, erratum1_isGaussianProcess, ?_⟩
  have hm1 : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 erratum1Measure :=
    (memLp_id_gaussianReal 2).comp_fst (gaussianReal 0 1)
  have hm2 : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 erratum1Measure :=
    (memLp_id_gaussianReal 2).comp_snd (gaussianReal 0 1)
  have hv1 : Var[Prod.fst; erratum1Measure] = 1 := by
    rw [(measurePreserving_fst.hasLaw :
      HasLaw Prod.fst (gaussianReal 0 1) erratum1Measure).variance_eq, variance_id_gaussianReal]
    simp
  have hv2 : Var[Prod.snd; erratum1Measure] = 1 := by
    rw [(measurePreserving_snd.hasLaw :
      HasLaw Prod.snd (gaussianReal 0 1) erratum1Measure).variance_eq, variance_id_gaussianReal]
    simp
  have h11 : cov[Prod.fst, Prod.fst; erratum1Measure] = 1 := by
    rw [covariance_self measurable_fst.aemeasurable, hv1]
  have h22 : cov[Prod.snd, Prod.snd; erratum1Measure] = 1 := by
    rw [covariance_self measurable_snd.aemeasurable, hv2]
  have h12 : cov[Prod.fst, Prod.snd; erratum1Measure] = 0 :=
    covariance_fst_snd_prod (memLp_id_gaussianReal 2) (memLp_id_gaussianReal 2)
  have h21 : cov[Prod.snd, Prod.fst; erratum1Measure] = 0 := by
    rw [covariance_comm, h12]
  have hw00 : erratum1Weight 0 0 = Prod.fst := by ext ω; simp [erratum1Weight]
  have hw10 : erratum1Weight 1 0 = -Prod.snd := by ext ω; simp [erratum1Weight]
  have hw0pi : erratum1Weight 0 (Real.pi / 2) = Prod.snd := by ext ω; simp [erratum1Weight]
  have hw1pi : erratum1Weight 1 (Real.pi / 2) = Prod.fst := by ext ω; simp [erratum1Weight]
  have hlhs :
      cov[fun ω ↦ ∑ j : Fin 2, erratum1Weight j 0 ω,
        fun ω ↦ ∑ j' : Fin 2, erratum1Weight j' (Real.pi / 2) ω; erratum1Measure] = 0 := by
    simp_rw [Fin.sum_univ_two, hw00, hw10, hw0pi, hw1pi]
    change cov[Prod.fst - Prod.snd, Prod.snd + Prod.fst; erratum1Measure] = 0
    rw [covariance_sub_left hm1 hm2 (hm2.add hm1),
      covariance_add_right hm1 hm2 hm1, covariance_add_right hm2 hm2 hm1,
      h12, h11, h22, h21]
    ring
  have hrhs :
      (∑ j : Fin 2, cov[erratum1Weight j 0, erratum1Weight j (Real.pi / 2); erratum1Measure]) +
        2 * ∑ j : Fin 2, ∑ j' : Fin 2 with j < j',
          cov[erratum1Weight j 0, erratum1Weight j' (Real.pi / 2); erratum1Measure] = 2 := by
    have hcross :
        (∑ j : Fin 2, ∑ j' : Fin 2 with j < j',
          cov[erratum1Weight j 0, erratum1Weight j' (Real.pi / 2); erratum1Measure]) =
          cov[erratum1Weight 0 0, erratum1Weight 1 (Real.pi / 2); erratum1Measure] := by
      simp_rw [Finset.sum_filter, Fin.sum_univ_two]
      norm_num
    rw [Fin.sum_univ_two, hcross, hw00, hw10, hw0pi, hw1pi, h12, covariance_neg_left, h21, h11]
    ring
  rw [hlhs, hrhs]
  norm_num

end Section42

/-! ### Section 4.3: Pearson Correlation Scaling -/

section Section43

/-- Covariance written as Pearson correlation scaled by the product of standard deviations,
whenever both random variables have strictly positive variance. -/
theorem covariance_eq_pearsonCorr_mul_sqrt {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : Ω → ℝ} {P : Measure Ω} (hVX : 0 < Var[X; P]) (hVY : 0 < Var[Y; P]) :
    cov[X, Y; P] = ProbabilityTheory.pearsonCorr X Y P * (√Var[X; P] * √Var[Y; P]) := by
  have hdenom : 0 < √Var[X; P] * √Var[Y; P] :=
    mul_pos (Real.sqrt_pos.mpr hVX) (Real.sqrt_pos.mpr hVY)
  rw [ProbabilityTheory.pearsonCorr_def, div_mul_cancel₀ _ hdenom.ne']

/-- Absolute value of Pearson correlation is bounded by `1` for any pair of random variables
having Gaussian laws under `P`. -/
theorem abs_pearsonCorr_le_one_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : Ω → ℝ} {P : Measure Ω} (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) :
    |ProbabilityTheory.pearsonCorr X Y P| ≤ 1 := by
  have hprob : IsProbabilityMeasure P := hX.isProbabilityMeasure
  exact ProbabilityTheory.abs_pearsonCorr_le_one hX.memLp_two hY.memLp_two

/-- Pearson correlation lies in `[-1, 1]` for any pair of Gaussian random variables under `P`. -/
theorem pearsonCorr_mem_Icc_of_hasGaussianLaw {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X Y : Ω → ℝ} {P : Measure Ω} (hX : HasGaussianLaw X P) (hY : HasGaussianLaw Y P) :
    ProbabilityTheory.pearsonCorr X Y P ∈ Set.Icc (-1) 1 :=
  abs_le.mp (abs_pearsonCorr_le_one_of_hasGaussianLaw hX hY)

end Section43

/-! ### Section 4.5: Optimality Index Integral Under Mutual Independence & Erratum 2 -/

section Section45

/-- The standard normal cumulative distribution function `Φ(x) = cdf (gaussianReal 0 1) x`. -/
noncomputable def stdNormalCDF (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x

/-- Definitional unfolding of `stdNormalCDF`. -/
theorem stdNormalCDF_def (x : ℝ) :
    stdNormalCDF x = ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) x :=
  rfl

/-- Upper-tail probability for a nondegenerate real Gaussian random variable in terms of the
standard normal cumulative distribution function. -/
theorem hasLaw_strict_gt_gaussianReal {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {X : Ω → ℝ} {μ σ : ℝ} (hσ : 0 < σ)
    (hX : ProbabilityTheory.HasLaw X
      (ProbabilityTheory.gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) P) (x : ℝ) :
    P.real {ω | x < X ω} = 1 - stdNormalCDF ((x - μ) / σ) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := fun h ↦ pow_ne_zero 2 hσ.ne' (congrArg Subtype.val h)
  have hvcoe : (v : ℝ) = σ ^ 2 := rfl
  rw [hX.measureReal_eq (p := fun y ↦ x < y) measurableSet_Ioi, Set.Ioi_def,
    TauCeti.Probability.measureReal_Ioi_gaussianReal_eq_cdf μ hv x, hvcoe,
    Real.sqrt_sq hσ.le, show (μ - x) / σ = -((x - μ) / σ) by ring,
    TauCeti.Probability.cdf_gaussianReal_zero_one_neg, stdNormalCDF_def]

/-- **Repaired optimality-index integral**: if `L : Fin k → Ω → ℝ` are mutually independent
nondegenerate Gaussian random variables with means `μ i` and standard deviations `σ i > 0`, then
the probability that `L j` is strictly less than `L i` for all `i ≠ j` equals the integral of
`∏ i ≠ j, (1 - stdNormalCDF ((x - μ i) / σ i))` against the Gaussian density of `L j`. -/
theorem optimalityIndex_eq_integral_of_iIndepFun_gaussian {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} {k : ℕ} (j : Fin k)
    (L : Fin k → Ω → ℝ) (μ σ : Fin k → ℝ) (hσ : ∀ i, 0 < σ i)
    (hL : ∀ i, ProbabilityTheory.HasLaw (L i)
      (ProbabilityTheory.gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩) P)
    (hindep : ProbabilityTheory.iIndepFun L P) :
    P.real {ω | ∀ i, i ≠ j → L j ω < L i ω} =
      ∫ x : ℝ, (∏ i ∈ Finset.univ.erase j, (1 - stdNormalCDF ((x - μ i) / σ i))) *
        ProbabilityTheory.gaussianPDFReal (μ j) ⟨(σ j) ^ 2, sq_nonneg (σ j)⟩ x := by
  cases k with
  | zero => exact Fin.elim0 j
  | succ n =>
    let ν : Fin (n + 1) → Measure ℝ :=
      fun i ↦ ProbabilityTheory.gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩
    have (i : Fin (n + 1)) : IsProbabilityMeasure (ν i) :=
      ProbabilityTheory.instIsProbabilityMeasureGaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩
    have hpi : HasLaw (fun ω i ↦ L i ω) (Measure.pi ν) P := hindep.hasLaw_pi hL
    have hE : MeasurableSet {y : Fin (n + 1) → ℝ | ∀ i, i ≠ j → y j < y i} := by
      have heq : {y : Fin (n + 1) → ℝ | ∀ i, i ≠ j → y j < y i} =
          ⋂ i ∈ Finset.univ.erase j, {y : Fin (n + 1) → ℝ | y j < y i} := by
        ext y; simp
      rw [heq]
      refine MeasurableSet.biInter (Finset.univ.erase j).countable_toSet fun i _ ↦ ?_
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    rw [hpi.measureReal_eq hE]
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
    let ρ : Measure (Fin n → ℝ) := Measure.pi fun i : Fin n ↦ ν (j.succAbove i)
    let S : Set (ℝ × (Fin n → ℝ)) := {p | ∀ i : Fin n, p.1 < p.2 i}
    have hS : MeasurableSet S := by
      have heq : S = ⋂ i : Fin n, {p : ℝ × (Fin n → ℝ) | p.1 < p.2 i} := by
        ext p; simp [S]
      rw [heq]
      exact MeasurableSet.iInter fun i ↦
        measurableSet_lt measurable_fst ((measurable_pi_apply i).comp measurable_snd)
    have hmp := measurePreserving_piFinSuccAbove ν j
    have hpre : e ⁻¹' S = {y : Fin (n + 1) → ℝ | ∀ i, i ≠ j → y j < y i} := by
      ext y
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, e,
        MeasurableEquiv.piFinSuccAbove_apply]
      constructor
      · intro h i hi
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
        exact h k
      · intro h i
        exact h (j.succAbove i) (j.succAbove_ne i)
    have hprod_eq : (Measure.pi ν).real {y : Fin (n + 1) → ℝ | ∀ i, i ≠ j → y j < y i} =
        ((ν j).prod ρ).real S := by
      rw [← hpre, ← hmp.map_eq, map_measureReal_apply e.measurable hS]
    rw [hprod_eq, ← integral_indicator_one hS,
      integral_prod (S.indicator 1) ((integrable_const (1 : ℝ)).indicator hS)]
    have hslice (x : ℝ) :
        (∫ z, S.indicator 1 (x, z) ∂ρ) =
          ∏ i ∈ Finset.univ.erase j, (1 - stdNormalCDF ((x - μ i) / σ i)) := by
      let T : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Ioi x
      have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
      have hind_eq : (fun z ↦ S.indicator (1 : ℝ × (Fin n → ℝ) → ℝ) (x, z)) = T.indicator 1 := by
        ext z; simp [S, T, Set.indicator]
      rw [hind_eq, integral_indicator_one hT, measureReal_def,
        show ρ T = ∏ i : Fin n, ν (j.succAbove i) (Set.Ioi x) from Measure.pi_pi _ _,
        ENNReal.toReal_prod]
      have htail (i : Fin n) :
          (ν (j.succAbove i) (Set.Ioi x)).toReal =
            1 - stdNormalCDF ((x - μ (j.succAbove i)) / σ (j.succAbove i)) := by
        rw [← measureReal_def]
        exact hasLaw_strict_gt_gaussianReal (hσ (j.succAbove i)) HasLaw.id x
      simp_rw [htail]
      refine Finset.prod_bij (fun i _ ↦ j.succAbove i)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨j.succAbove_ne i, Finset.mem_univ _⟩)
        (fun a _ b _ h ↦ Fin.succAbove_right_injective h)
        (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
      obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq (Finset.mem_erase.mp hb).1
      exact ⟨i, Finset.mem_univ i, rfl⟩
    simp_rw [hslice]
    have hvj : (⟨(σ j) ^ 2, sq_nonneg (σ j)⟩ : ℝ≥0) ≠ 0 :=
      fun h ↦ pow_ne_zero 2 (hσ j).ne' (congrArg Subtype.val h)
    dsimp only [ν]
    rw [integral_gaussianReal_eq_integral_smul hvj]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, mul_comm]

private noncomputable abbrev stdNorm : Measure ℝ := ProbabilityTheory.gaussianReal 0 1

private noncomputable abbrev erratum2Measure : Measure (ℝ × ℝ × ℝ) :=
  stdNorm.prod (stdNorm.prod stdNorm)

private noncomputable def signStep (x : ℝ) : ℝ := if 0 ≤ x then 1 else -1

private lemma measurable_signStep : Measurable signStep :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private noncomputable abbrev erratum2X1 (ω : ℝ × ℝ × ℝ) : ℝ := ω.1

private noncomputable abbrev erratum2X2 (ω : ℝ × ℝ × ℝ) : ℝ := ω.2.1

private noncomputable abbrev erratum2V (ω : ℝ × ℝ × ℝ) : ℝ :=
  signStep ω.1 * signStep ω.2.1 * |ω.2.2|

private noncomputable abbrev erratum2Plus (ω : ℝ × ℝ × ℝ) : ℝ := 1 + erratum2V ω

private noncomputable abbrev erratum2Minus (ω : ℝ × ℝ × ℝ) : ℝ := 1 - erratum2V ω

private lemma stdNorm_nullSingleton : NullSingletonClass stdNorm :=
  nullSingletonClass_gaussianReal one_ne_zero

private lemma stdNorm_map_neg : stdNorm.map (fun x ↦ -x) = stdNorm := by
  simpa [stdNorm] using gaussianReal_map_neg (μ := 0) (v := 1)

private lemma stdNorm_Iio_zero : stdNorm (Set.Iio 0) = 2⁻¹ := by
  have hcdf : stdNorm.real (Set.Iic 0) = 1 / 2 := by
    rw [← cdf_eq_real]
    exact TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hIic : stdNorm (Set.Iic 0) = 2⁻¹ := by
    rw [measureReal_def] at hcdf
    have hne : stdNorm (Set.Iic 0) ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne, hcdf, show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have h0 : stdNorm {0} = 0 := @measure_singleton _ _ _ stdNorm_nullSingleton 0
  have hun : Set.Iio (0 : ℝ) ∪ {0} = Set.Iic 0 := Set.Iio_union_right
  have hdisj : Disjoint (Set.Iio (0 : ℝ)) {0} := by simp
  rw [← hun, measure_union hdisj (measurableSet_singleton 0), h0, add_zero] at hIic
  exact hIic

private lemma stdNorm_Ici_zero : stdNorm (Set.Ici 0) = 2⁻¹ := by
  rw [← Set.compl_Iio, measure_compl measurableSet_Iio (measure_ne_top _ _), measure_univ,
    stdNorm_Iio_zero]
  exact ENNReal.sub_eq_of_eq_add (by norm_num) ENNReal.inv_two_add_inv_two.symm

private lemma lintegral_signStep {f : ℝ → ℝ≥0∞} :
    ∫⁻ x, f (signStep x) ∂stdNorm = 2⁻¹ * (f 1 + f (-1)) := by
  have hadd : ∫⁻ x, f (signStep x) ∂stdNorm =
      (∫⁻ x in Set.Ici 0, f (signStep x) ∂stdNorm) +
        ∫⁻ x in (Set.Ici 0)ᶜ, f (signStep x) ∂stdNorm :=
    (lintegral_add_compl (fun x ↦ f (signStep x)) measurableSet_Ici).symm
  rw [hadd]
  have hpos : ∫⁻ x in Set.Ici 0, f (signStep x) ∂stdNorm = 2⁻¹ * f 1 := by
    have hcon : Set.EqOn (fun x ↦ f (signStep x)) (fun _ ↦ f 1) (Set.Ici 0) :=
      fun x hx ↦ by simp [signStep, Set.mem_Ici.mp hx]
    rw [setLIntegral_congr_fun measurableSet_Ici hcon, setLIntegral_const, stdNorm_Ici_zero,
      mul_comm]
  have hneg : ∫⁻ x in (Set.Ici 0)ᶜ, f (signStep x) ∂stdNorm = 2⁻¹ * f (-1) := by
    have hcon : Set.EqOn (fun x ↦ f (signStep x)) (fun _ ↦ f (-1)) (Set.Ici 0)ᶜ := by
      intro x hx
      have hx' : x < 0 := by simpa using hx
      simp [signStep, hx'.not_ge]
    rw [setLIntegral_congr_fun measurableSet_Ici.compl hcon, setLIntegral_const, Set.compl_Ici,
      stdNorm_Iio_zero, mul_comm]
  rw [hpos, hneg, ← mul_add]

private lemma lintegral_abs_add_neg_abs {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, (g |z| + g (-|z|)) ∂stdNorm = 2 * ∫⁻ z, g z ∂stdNorm := by
  have heq : (fun z : ℝ ↦ g |z| + g (-|z|)) = fun z : ℝ ↦ g z + g (-z) := by
    ext z
    rcases le_total 0 z with hz | hz
    · simp [abs_of_nonneg hz]
    · simp [abs_of_nonpos hz, add_comm]
  rw [heq, lintegral_add_left hg]
  have hneg : ∫⁻ z, g (-z) ∂stdNorm = ∫⁻ z, g z ∂stdNorm := by
    rw [← lintegral_map hg measurable_neg, stdNorm_map_neg]
  rw [hneg, two_mul]

private lemma lintegral_sign_sign_abs {s : ℝ} (hs : s = 1 ∨ s = -1)
    {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ y, ∫⁻ z, g (s * signStep y * |z|) ∂stdNorm ∂stdNorm = ∫⁻ z, g z ∂stdNorm := by
  have hswap : ∫⁻ y, ∫⁻ z, g (s * signStep y * |z|) ∂stdNorm ∂stdNorm =
      ∫⁻ z, ∫⁻ y, g (s * signStep y * |z|) ∂stdNorm ∂stdNorm :=
    lintegral_lintegral_swap
      (hg.comp ((measurable_const.mul (measurable_signStep.comp measurable_fst)).mul
        (continuous_abs.measurable.comp measurable_snd))).aemeasurable
  rw [hswap]
  have hinner (z : ℝ) :
      ∫⁻ y, g (s * signStep y * |z|) ∂stdNorm = 2⁻¹ * (g |z| + g (-|z|)) := by
    rw [lintegral_signStep (f := fun u ↦ g (s * u * |z|))]
    rcases hs with rfl | rfl
    · simp
    · simp [add_comm]
  simp_rw [hinner]
  calc
    ∫⁻ z, 2⁻¹ * (g |z| + g (-|z|)) ∂stdNorm
      = 2⁻¹ * ∫⁻ z, (g |z| + g (-|z|)) ∂stdNorm :=
        lintegral_const_mul _ ((hg.comp continuous_abs.measurable).add
          (hg.comp continuous_abs.measurable.neg))
    _ = 2⁻¹ * (2 * ∫⁻ z, g z ∂stdNorm) := by rw [lintegral_abs_add_neg_abs hg]
    _ = ∫⁻ z, g z ∂stdNorm := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]

private lemma erratum2_hasLaw_signed_V (c : ℝ) (hc : c = 1 ∨ c = -1) :
    HasLaw (fun ω ↦ c * erratum2V ω) stdNorm erratum2Measure := by
  have hmeas : Measurable (fun ω : ℝ × ℝ × ℝ ↦ c * erratum2V ω) :=
    measurable_const.mul (((measurable_signStep.comp measurable_fst).mul
      (measurable_signStep.comp (measurable_fst.comp measurable_snd))).mul
      (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)))
  refine ⟨hmeas.aemeasurable, Measure.ext fun A hA ↦ ?_⟩
  rw [Measure.map_apply hmeas hA, ← lintegral_indicator_one (hmeas hA)]
  have hind : ((fun ω : ℝ × ℝ × ℝ ↦ c * erratum2V ω) ⁻¹' A).indicator
      (1 : ℝ × ℝ × ℝ → ℝ≥0∞) = fun ω ↦ A.indicator (1 : ℝ → ℝ≥0∞) (c * erratum2V ω) := by
    ext ω
    by_cases hω : c * erratum2V ω ∈ A <;> simp [Set.indicator, hω]
  rw [hind, lintegral_prod]
  · have houter (x : ℝ) :
        ∫⁻ p : ℝ × ℝ, A.indicator (1 : ℝ → ℝ≥0∞) (c * (signStep x * signStep p.1 * |p.2|))
          ∂(stdNorm.prod stdNorm) = stdNorm A := by
      have hm_yz : Measurable fun p : ℝ × ℝ ↦
          A.indicator (1 : ℝ → ℝ≥0∞) (c * (signStep x * signStep p.1 * |p.2|)) :=
        (measurable_const.indicator hA).comp
          (measurable_const.mul
            ((measurable_const.mul (measurable_signStep.comp measurable_fst)).mul
              (continuous_abs.measurable.comp measurable_snd)))
      rw [lintegral_prod _ hm_yz.aemeasurable]
      have hcs : c * signStep x = 1 ∨ c * signStep x = -1 := by
        rcases hc with rfl | rfl <;> by_cases hx : 0 ≤ x <;> simp [signStep, hx]
      calc
        ∫⁻ y, ∫⁻ z, A.indicator (1 : ℝ → ℝ≥0∞)
            (c * (signStep x * signStep y * |z|)) ∂stdNorm ∂stdNorm
          = ∫⁻ y, ∫⁻ z, A.indicator (1 : ℝ → ℝ≥0∞)
              ((c * signStep x) * signStep y * |z|) ∂stdNorm ∂stdNorm := by
            congr 1 with y; congr 1 with z; ring_nf
        _ = ∫⁻ z, A.indicator (1 : ℝ → ℝ≥0∞) z ∂stdNorm :=
            lintegral_sign_sign_abs hcs (measurable_const.indicator hA)
        _ = stdNorm A := lintegral_indicator_one hA
    simp_rw [houter, lintegral_const, measure_univ, mul_one]
  · exact ((measurable_const.indicator hA).comp hmeas).aemeasurable

private lemma erratum2_indep_X1_signed_V (c : ℝ) (hc : c = 1 ∨ c = -1) :
    IndepFun erratum2X1 (fun ω ↦ c * erratum2V ω) erratum2Measure := by
  have hmeasV : Measurable (fun ω : ℝ × ℝ × ℝ ↦ c * erratum2V ω) :=
    measurable_const.mul (((measurable_signStep.comp measurable_fst).mul
      (measurable_signStep.comp (measurable_fst.comp measurable_snd))).mul
      (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)))
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hpreA : MeasurableSet (erratum2X1 ⁻¹' A) := measurable_fst hA
  have hpreB : MeasurableSet ((fun ω ↦ c * erratum2V ω) ⁻¹' B) := hmeasV hB
  rw [← lintegral_indicator_one (hpreA.inter hpreB), ← lintegral_indicator_one hpreA,
    ← lintegral_indicator_one hpreB]
  have hind : (erratum2X1 ⁻¹' A ∩ (fun ω ↦ c * erratum2V ω) ⁻¹' B).indicator
      (1 : ℝ × ℝ × ℝ → ℝ≥0∞) =
      fun ω ↦ A.indicator (1 : ℝ → ℝ≥0∞) ω.1 * B.indicator (1 : ℝ → ℝ≥0∞) (c * erratum2V ω) := by
    ext ω
    by_cases ha : ω.1 ∈ A <;> by_cases hb : c * erratum2V ω ∈ B <;>
      simp [Set.indicator, ha, hb]
  rw [hind, lintegral_prod]
  · have hinner (x : ℝ) :
        ∫⁻ p : ℝ × ℝ, A.indicator (1 : ℝ → ℝ≥0∞) x *
          B.indicator (1 : ℝ → ℝ≥0∞) (c * (signStep x * signStep p.1 * |p.2|))
          ∂(stdNorm.prod stdNorm) = A.indicator (1 : ℝ → ℝ≥0∞) x * stdNorm B := by
      have hm_yz : Measurable fun p : ℝ × ℝ ↦
          B.indicator (1 : ℝ → ℝ≥0∞) (c * (signStep x * signStep p.1 * |p.2|)) :=
        (measurable_const.indicator hB).comp
          (measurable_const.mul
            ((measurable_const.mul (measurable_signStep.comp measurable_fst)).mul
              (continuous_abs.measurable.comp measurable_snd)))
      rw [lintegral_const_mul _ hm_yz, lintegral_prod _ hm_yz.aemeasurable]
      have hcs : c * signStep x = 1 ∨ c * signStep x = -1 := by
        rcases hc with rfl | rfl <;> by_cases hx : 0 ≤ x <;> simp [signStep, hx]
      congr 1
      calc
        ∫⁻ y, ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞)
            (c * (signStep x * signStep y * |z|)) ∂stdNorm ∂stdNorm
          = ∫⁻ y, ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞)
              ((c * signStep x) * signStep y * |z|) ∂stdNorm ∂stdNorm := by
            congr 1 with y; congr 1 with z; ring_nf
        _ = ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞) z ∂stdNorm :=
            lintegral_sign_sign_abs hcs (measurable_const.indicator hB)
        _ = stdNorm B := lintegral_indicator_one hB
    have hlhs : (∫⁻ x, ∫⁻ p : ℝ × ℝ, A.indicator (1 : ℝ → ℝ≥0∞) x *
        B.indicator (1 : ℝ → ℝ≥0∞) (c * erratum2V (x, p)) ∂(stdNorm.prod stdNorm) ∂stdNorm) =
        stdNorm A * stdNorm B := by
      simp_rw [hinner]
      calc
        ∫⁻ x, A.indicator (1 : ℝ → ℝ≥0∞) x * stdNorm B ∂stdNorm
          = (∫⁻ x, A.indicator (1 : ℝ → ℝ≥0∞) x ∂stdNorm) * stdNorm B :=
            lintegral_mul_const _ (measurable_const.indicator hA)
        _ = stdNorm A * stdNorm B := by rw [lintegral_indicator_one hA]
    have hlawA : ∫⁻ ω, (erratum2X1 ⁻¹' A).indicator 1 ω ∂erratum2Measure = stdNorm A := by
      rw [lintegral_indicator_one hpreA,
        ← (measurePreserving_fst :
          MeasurePreserving Prod.fst erratum2Measure stdNorm).measure_preimage hA.nullMeasurableSet]
    have hlawB : ∫⁻ ω, ((fun ω ↦ c * erratum2V ω) ⁻¹' B).indicator 1 ω
        ∂erratum2Measure = stdNorm B := by
      rw [lintegral_indicator_one hpreB, ← Measure.map_apply hmeasV hB,
        (erratum2_hasLaw_signed_V c hc).map_eq]
    rw [hlhs, hlawA, hlawB]
  · exact (((measurable_const.indicator hA).comp measurable_fst).mul
      ((measurable_const.indicator hB).comp hmeasV)).aemeasurable

private lemma erratum2_indep_X2_signed_V (c : ℝ) (hc : c = 1 ∨ c = -1) :
    IndepFun erratum2X2 (fun ω ↦ c * erratum2V ω) erratum2Measure := by
  have hmeasV : Measurable (fun ω : ℝ × ℝ × ℝ ↦ c * erratum2V ω) :=
    measurable_const.mul (((measurable_signStep.comp measurable_fst).mul
      (measurable_signStep.comp (measurable_fst.comp measurable_snd))).mul
      (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd)))
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro A B hA hB
  have hpreA : MeasurableSet (erratum2X2 ⁻¹' A) := (measurable_fst.comp measurable_snd) hA
  have hpreB : MeasurableSet ((fun ω ↦ c * erratum2V ω) ⁻¹' B) := hmeasV hB
  rw [← lintegral_indicator_one (hpreA.inter hpreB), ← lintegral_indicator_one hpreA,
    ← lintegral_indicator_one hpreB]
  have hind : (erratum2X2 ⁻¹' A ∩ (fun ω ↦ c * erratum2V ω) ⁻¹' B).indicator
      (1 : ℝ × ℝ × ℝ → ℝ≥0∞) =
      fun ω ↦ A.indicator (1 : ℝ → ℝ≥0∞) ω.2.1 * B.indicator (1 : ℝ → ℝ≥0∞) (c * erratum2V ω) := by
    ext ω
    by_cases ha : ω.2.1 ∈ A <;> by_cases hb : c * erratum2V ω ∈ B <;>
      simp [Set.indicator, ha, hb]
  rw [hind]
  have hm_prod : Measurable fun ω : ℝ × ℝ × ℝ ↦
      A.indicator (1 : ℝ → ℝ≥0∞) ω.2.1 * B.indicator (1 : ℝ → ℝ≥0∞) (c * erratum2V ω) :=
    ((measurable_const.indicator hA).comp (measurable_fst.comp measurable_snd)).mul
      ((measurable_const.indicator hB).comp hmeasV)
  rw [lintegral_prod_symm _ hm_prod.aemeasurable]
  have hinner (p : ℝ × ℝ) :
      ∫⁻ x, A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
        B.indicator (1 : ℝ → ℝ≥0∞) (c * (signStep x * signStep p.1 * |p.2|)) ∂stdNorm =
        A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
          (2⁻¹ * (B.indicator (1 : ℝ → ℝ≥0∞) |p.2| + B.indicator (1 : ℝ → ℝ≥0∞) (-|p.2|))) := by
    have hm_x : Measurable fun x ↦
        B.indicator (1 : ℝ → ℝ≥0∞) (c * (signStep x * signStep p.1 * |p.2|)) :=
      (measurable_const.indicator hB).comp
        (measurable_const.mul ((measurable_signStep.mul measurable_const).mul measurable_const))
    rw [lintegral_const_mul _ hm_x,
      lintegral_signStep (f := fun u ↦ B.indicator (1 : ℝ → ℝ≥0∞) (c * (u * signStep p.1 * |p.2|)))]
    have hcs : c * signStep p.1 = 1 ∨ c * signStep p.1 = -1 := by
      rcases hc with rfl | rfl <;> by_cases hy : 0 ≤ p.1 <;> simp [signStep, hy]
    congr 1
    rcases hcs with h1 | h1
    · rw [show c * (1 * signStep p.1 * |p.2|) = |p.2| by
          calc c * (1 * signStep p.1 * |p.2|) = (c * signStep p.1) * |p.2| := by ring
            _ = |p.2| := by rw [h1, one_mul],
        show c * (-1 * signStep p.1 * |p.2|) = -|p.2| by
          calc c * (-1 * signStep p.1 * |p.2|) = -(c * signStep p.1) * |p.2| := by ring
            _ = -|p.2| := by rw [h1]; ring]
    · rw [show c * (1 * signStep p.1 * |p.2|) = -|p.2| by
          calc c * (1 * signStep p.1 * |p.2|) = (c * signStep p.1) * |p.2| := by ring
            _ = -|p.2| := by rw [h1]; ring,
        show c * (-1 * signStep p.1 * |p.2|) = |p.2| by
          calc c * (-1 * signStep p.1 * |p.2|) = -(c * signStep p.1) * |p.2| := by ring
            _ = |p.2| := by rw [h1]; ring,
        add_comm]
  have hlhs :
      (∫⁻ p : ℝ × ℝ, ∫⁻ x, A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
        B.indicator (1 : ℝ → ℝ≥0∞) (c * erratum2V (x, p)) ∂stdNorm ∂(stdNorm.prod stdNorm)) =
      stdNorm A * stdNorm B := by
    simp_rw [hinner]
    let gB : ℝ → ℝ≥0∞ :=
      fun z ↦ 2⁻¹ * (B.indicator (1 : ℝ → ℝ≥0∞) |z| + B.indicator (1 : ℝ → ℝ≥0∞) (-|z|))
    have hgB_m : Measurable gB :=
      Measurable.const_mul (((measurable_const.indicator hB).comp continuous_abs.measurable).add
        ((measurable_const.indicator hB).comp continuous_abs.measurable.neg)) _
    have hmul_prod :
        ∫⁻ p : ℝ × ℝ, A.indicator (1 : ℝ → ℝ≥0∞) p.1 *
            (2⁻¹ * (B.indicator (1 : ℝ → ℝ≥0∞) |p.2| + B.indicator (1 : ℝ → ℝ≥0∞) (-|p.2|)))
            ∂(stdNorm.prod stdNorm) =
          (∫⁻ x, A.indicator (1 : ℝ → ℝ≥0∞) x ∂stdNorm) * ∫⁻ z, gB z ∂stdNorm :=
      lintegral_prod_mul (measurable_const.indicator hA).aemeasurable hgB_m.aemeasurable
    have hinnerB :
        ∫⁻ z, gB z ∂stdNorm =
          2⁻¹ * ∫⁻ z, (B.indicator (1 : ℝ → ℝ≥0∞) |z| + B.indicator (1 : ℝ → ℝ≥0∞) (-|z|))
            ∂stdNorm :=
      lintegral_const_mul _ (((measurable_const.indicator hB).comp continuous_abs.measurable).add
        ((measurable_const.indicator hB).comp continuous_abs.measurable.neg))
    have habsB :
        ∫⁻ z, (B.indicator (1 : ℝ → ℝ≥0∞) |z| + B.indicator (1 : ℝ → ℝ≥0∞) (-|z|)) ∂stdNorm =
          2 * ∫⁻ z, B.indicator (1 : ℝ → ℝ≥0∞) z ∂stdNorm :=
      lintegral_abs_add_neg_abs (measurable_const.indicator hB)
    rw [hmul_prod, lintegral_indicator_one hA, hinnerB, habsB, lintegral_indicator_one hB,
      ← mul_assoc (2⁻¹ : ℝ≥0∞) 2 (stdNorm B),
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
  have hlawA : ∫⁻ ω, (erratum2X2 ⁻¹' A).indicator 1 ω ∂erratum2Measure = stdNorm A := by
    rw [lintegral_indicator_one hpreA]
    have hmp : MeasurePreserving erratum2X2 erratum2Measure stdNorm :=
      measurePreserving_fst.comp measurePreserving_snd
    rw [← hmp.measure_preimage hA.nullMeasurableSet]
  have hlawB : ∫⁻ ω, ((fun ω ↦ c * erratum2V ω) ⁻¹' B).indicator 1 ω
      ∂erratum2Measure = stdNorm B := by
    rw [lintegral_indicator_one hpreB, ← Measure.map_apply hmeasV hB,
      (erratum2_hasLaw_signed_V c hc).map_eq]
  rw [hlhs, hlawA, hlawB]

private lemma stdNorm_real_Ioi (u : ℝ) : stdNorm.real (Set.Ioi u) = 1 - stdNormalCDF u := by
  have h1 : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := Subtype.ext (by norm_num)
  have hid : HasLaw id (ProbabilityTheory.gaussianReal 0 ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩) stdNorm := by
    rw [h1]
    exact HasLaw.id
  have h := hasLaw_strict_gt_gaussianReal one_pos hid u
  simpa [Set.Ioi_def, div_one, sub_zero] using h

private lemma integral_signStep_mul_indicator_Ioi (t : ℝ) :
    ∫ x, signStep x * (Set.Ioi t).indicator (1 : ℝ → ℝ) x ∂stdNorm =
      1 - stdNormalCDF |t| := by
  have := stdNorm_nullSingleton
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    have heq : (fun x ↦ signStep x * (Set.Ioi t).indicator (1 : ℝ → ℝ) x) =
        (Set.Ioi t).indicator 1 := by
      ext x
      by_cases hx : t < x
      · simp [Set.indicator, signStep, ht.trans hx.le, hx]
      · simp [hx]
    rw [heq, integral_indicator_one measurableSet_Ioi, stdNorm_real_Ioi t]
  · rcases lt_or_eq_of_le ht with hlt | rfl
    · rw [abs_of_neg hlt]
      have heq : (fun x ↦ signStep x * (Set.Ioi t).indicator (1 : ℝ → ℝ) x) =
          fun x ↦ (Set.Ici 0).indicator (1 : ℝ → ℝ) x - (Set.Ioo t 0).indicator 1 x := by
        ext x
        by_cases hx0 : 0 ≤ x
        · simp [Set.indicator, signStep, hx0, hlt.trans_le hx0, not_lt_of_ge hx0]
        · have hx0' : x < 0 := not_le.mp hx0
          by_cases hxt : t < x <;> simp [Set.indicator, signStep, hx0, hx0', hxt]
      have hint1 : Integrable ((Set.Ici (0 : ℝ)).indicator (1 : ℝ → ℝ)) stdNorm :=
        (integrable_const 1).indicator measurableSet_Ici
      have hint2 : Integrable ((Set.Ioo t 0).indicator (1 : ℝ → ℝ)) stdNorm :=
        (integrable_const 1).indicator measurableSet_Ioo
      rw [heq, integral_sub hint1 hint2, integral_indicator_one measurableSet_Ici,
        integral_indicator_one measurableSet_Ioo]
      have hneg_pre : (fun x : ℝ ↦ -x) ⁻¹' Set.Ioo t 0 = Set.Ioo 0 (-t) := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
      have hsymm : stdNorm.real (Set.Ioo t 0) = stdNorm.real (Set.Ioo 0 (-t)) := by
        calc
          stdNorm.real (Set.Ioo t 0)
            = (stdNorm.map (fun x ↦ -x)).real (Set.Ioo t 0) := by rw [stdNorm_map_neg]
          _ = stdNorm.real ((fun x ↦ -x) ⁻¹' Set.Ioo t 0) :=
              map_measureReal_apply measurable_neg measurableSet_Ioo
          _ = stdNorm.real (Set.Ioo 0 (-t)) := by rw [hneg_pre]
      have hIci_split : Set.Ici (0 : ℝ) = Set.Ico 0 (-t) ∪ Set.Ici (-t) := by
        ext x
        simp only [Set.mem_Ici, Set.mem_union, Set.mem_Ico]
        exact ⟨fun hx ↦ (lt_or_ge x (-t)).elim (fun h ↦ Or.inl ⟨hx, h⟩) Or.inr,
          fun h ↦ h.elim And.left ((neg_pos.mpr hlt).le.trans)⟩
      have hdisj2 : Disjoint (Set.Ico 0 (-t)) (Set.Ici (-t)) :=
        Set.disjoint_iff.mpr fun x ⟨hx1, hx2⟩ ↦ not_lt_of_ge hx2 hx1.2
      have hIco_eq : stdNorm.real (Set.Ico 0 (-t)) = stdNorm.real (Set.Ioo 0 (-t)) := by
        have hun2 : Set.Ico 0 (-t) = {0} ∪ Set.Ioo 0 (-t) := by
          ext x
          simp only [Set.mem_Ico, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioo]
          exact ⟨fun ⟨h0, ht0⟩ ↦ (eq_or_lt_of_le h0).elim (Or.inl ∘ Eq.symm)
              (fun h0' ↦ Or.inr ⟨h0', ht0⟩),
            fun h ↦ h.elim (fun h0 ↦ by subst h0; exact ⟨le_rfl, neg_pos.mpr hlt⟩)
              (fun ⟨h0, ht0⟩ ↦ ⟨h0.le, ht0⟩)⟩
        rw [hun2, measureReal_union (by simp) measurableSet_Ioo,
          show stdNorm.real {0} = 0 by simp [measureReal_def, measure_singleton], zero_add]
      have hIci_eq : stdNorm.real (Set.Ici (-t)) = stdNorm.real (Set.Ioi (-t)) := by
        have hun3 : Set.Ici (-t) = {-t} ∪ Set.Ioi (-t) := by
          ext x; simp [le_iff_eq_or_lt, eq_comm]
        rw [hun3, measureReal_union (by simp) measurableSet_Ioi,
          show stdNorm.real {-t} = 0 by simp [measureReal_def, measure_singleton], zero_add]
      rw [hsymm, hIci_split, measureReal_union hdisj2 measurableSet_Ici, hIco_eq, hIci_eq,
        stdNorm_real_Ioi (-t)]
      ring
    · rw [abs_zero]
      have heq : (fun x ↦ signStep x * (Set.Ioi (0 : ℝ)).indicator (1 : ℝ → ℝ) x) =
          (Set.Ioi (0 : ℝ)).indicator 1 := by
        ext x
        by_cases hx : 0 < x
        · simp [Set.indicator, signStep, hx.le, hx]
        · simp [hx]
      rw [heq, integral_indicator_one measurableSet_Ioi, stdNorm_real_Ioi 0]

private lemma integrable_erratum2_indicator_product {h : ℝ → ℝ} (hmh : Measurable h) :
    Integrable (fun ω : ℝ × ℝ × ℝ ↦
      (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.1 *
        (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.2.1) erratum2Measure := by
  have hm1 : MeasurableSet {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.1} :=
    measurableSet_lt (hmh.comp (measurable_snd.comp measurable_snd)) measurable_fst
  have hm2 : MeasurableSet {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.2.1} :=
    measurableSet_lt (hmh.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp measurable_snd)
  have heq : (fun ω : ℝ × ℝ × ℝ ↦
      (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.1 *
        (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.2.1) =
      fun ω ↦ {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.1}.indicator 1 ω *
        {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.2.1}.indicator 1 ω := by
    ext ω; simp [Set.indicator]
  refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun ω ↦ ?_)
  · rw [heq]
    exact ((measurable_one.indicator hm1).mul (measurable_one.indicator hm2)).aestronglyMeasurable
  · have hb (t u : ℝ) : ‖(Set.Ioi t).indicator (1 : ℝ → ℝ) u‖ ≤ 1 := by
      by_cases hu : t < u <;> simp [hu]
    simpa [norm_mul] using mul_le_mul (hb (h ω.2.2) ω.1) (hb (h ω.2.2) ω.2.1)
      (norm_nonneg _) zero_le_one

private lemma integrable_erratum2_sign_indicator_product {h : ℝ → ℝ} (hmh : Measurable h) :
    Integrable (fun ω : ℝ × ℝ × ℝ ↦
      (signStep ω.1 * (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.1) *
        (signStep ω.2.1 * (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.2.1))
      erratum2Measure := by
  have hm1 : MeasurableSet {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.1} :=
    measurableSet_lt (hmh.comp (measurable_snd.comp measurable_snd)) measurable_fst
  have hm2 : MeasurableSet {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.2.1} :=
    measurableSet_lt (hmh.comp (measurable_snd.comp measurable_snd))
      (measurable_fst.comp measurable_snd)
  have heq : (fun ω : ℝ × ℝ × ℝ ↦
      (signStep ω.1 * (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.1) *
        (signStep ω.2.1 * (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.2.1)) =
      fun ω ↦ (signStep ω.1 * {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.1}.indicator 1 ω) *
        (signStep ω.2.1 * {ω : ℝ × ℝ × ℝ | h ω.2.2 < ω.2.1}.indicator 1 ω) := by
    ext ω; simp [Set.indicator]
  refine (integrable_const (1 : ℝ)).mono' ?_ (.of_forall fun ω ↦ ?_)
  · rw [heq]
    exact (((measurable_signStep.comp measurable_fst).mul (measurable_one.indicator hm1)).mul
      ((measurable_signStep.comp (measurable_fst.comp measurable_snd)).mul
        (measurable_one.indicator hm2))).aestronglyMeasurable
  · have hb (x t : ℝ) : ‖signStep x * (Set.Ioi t).indicator (1 : ℝ → ℝ) x‖ ≤ 1 := by
      by_cases hx0 : 0 ≤ x <;> by_cases hxt : t < x <;> simp [signStep, hx0, hxt]
    simpa [norm_mul] using mul_le_mul (hb ω.1 (h ω.2.2)) (hb ω.2.1 (h ω.2.2))
      (norm_nonneg _) zero_le_one

private lemma integral_erratum2_indicator_product (h : ℝ → ℝ) (hmh : Measurable h) :
    ∫ ω : ℝ × ℝ × ℝ,
      (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.1 *
        (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.2.1 ∂erratum2Measure =
      ∫ z, (1 - stdNormalCDF (h z)) ^ 2 ∂stdNorm := by
  have hf_int := integrable_erratum2_indicator_product hmh
  rw [integral_prod_symm _ hf_int, integral_prod_symm _ hf_int.integral_prod_right]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have hinner (y : ℝ) :
      ∫ x, (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) x *
          (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) y ∂stdNorm =
        (1 - stdNormalCDF (h z)) * (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) y := by
    rw [integral_mul_const]
    change (∫ x, (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) x ∂stdNorm) * _ = _
    rw [integral_indicator_one measurableSet_Ioi, stdNorm_real_Ioi (h z)]
  simp_rw [hinner]
  rw [integral_const_mul]
  change (1 - stdNormalCDF (h z)) * (∫ y, (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) y ∂stdNorm) = _
  rw [integral_indicator_one measurableSet_Ioi, stdNorm_real_Ioi (h z), sq]

private lemma integral_erratum2_sign_indicator_product (h : ℝ → ℝ) (hmh : Measurable h) :
    ∫ ω : ℝ × ℝ × ℝ,
      (signStep ω.1 * (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.1) *
        (signStep ω.2.1 * (Set.Ioi (h ω.2.2)).indicator (1 : ℝ → ℝ) ω.2.1)
      ∂erratum2Measure =
      ∫ z, (1 - stdNormalCDF |h z|) ^ 2 ∂stdNorm := by
  have hf_int := integrable_erratum2_sign_indicator_product hmh
  rw [integral_prod_symm _ hf_int, integral_prod_symm _ hf_int.integral_prod_right]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  have hinner (y : ℝ) :
      ∫ x, (signStep x * (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) x) *
          (signStep y * (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) y) ∂stdNorm =
        (1 - stdNormalCDF |h z|) *
          (signStep y * (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) y) := by
    rw [integral_mul_const]
    change (∫ x, signStep x * (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) x ∂stdNorm) * _ = _
    rw [integral_signStep_mul_indicator_Ioi (h z)]
  simp_rw [hinner]
  rw [integral_const_mul]
  change (1 - stdNormalCDF |h z|) *
      (∫ y, signStep y * (Set.Ioi (h z)).indicator (1 : ℝ → ℝ) y ∂stdNorm) = _
  rw [integral_signStep_mul_indicator_Ioi (h z), sq]

private lemma integrable_one_sub_cdf_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {h : ℝ → ℝ} (hmh : Measurable h) :
    Integrable (fun z : ℝ ↦ (1 - stdNormalCDF (h z)) ^ 2) μ := by
  have hm : Measurable (fun z : ℝ ↦ (1 - stdNormalCDF (h z)) ^ 2) :=
    (measurable_const.sub ((ProbabilityTheory.monotone_cdf stdNorm).measurable.comp hmh)).pow_const
      2
  refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
  have h0 : 0 ≤ stdNormalCDF (h z) := ProbabilityTheory.cdf_nonneg stdNorm (h z)
  have h1 : stdNormalCDF (h z) ≤ 1 := ProbabilityTheory.cdf_le_one stdNorm (h z)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  nlinarith

private lemma erratum2_sum_diff_indicators (ω : ℝ × ℝ × ℝ) :
    (({ω | erratum2Plus ω < erratum2X1 ω ∧ erratum2Plus ω < erratum2X2 ω}.indicator
        (1 : ℝ × ℝ × ℝ → ℝ) ω +
      {ω | erratum2Minus ω < erratum2X1 ω ∧ erratum2Minus ω < erratum2X2 ω}.indicator
        (1 : ℝ × ℝ × ℝ → ℝ) ω) =
      (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1 *
        (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1 +
      (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1 *
        (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1) ∧
    (({ω | erratum2Minus ω < erratum2X1 ω ∧ erratum2Minus ω < erratum2X2 ω}.indicator
        (1 : ℝ × ℝ × ℝ → ℝ) ω -
      {ω | erratum2Plus ω < erratum2X1 ω ∧ erratum2Plus ω < erratum2X2 ω}.indicator
        (1 : ℝ × ℝ × ℝ → ℝ) ω) =
      (signStep ω.1 * (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1) *
        (signStep ω.2.1 * (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1) -
      (signStep ω.1 * (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1) *
        (signStep ω.2.1 * (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1)) := by
  dsimp only [erratum2Plus, erratum2Minus, erratum2V, erratum2X1, erratum2X2]
  simp only [Set.indicator, Set.mem_ofPred_eq, Set.mem_Ioi, Pi.one_apply]
  by_cases h1 : 0 ≤ ω.1 <;> by_cases h2 : 0 ≤ ω.2.1
  · have hs : signStep ω.1 * signStep ω.2.1 = 1 := by simp [signStep, h1, h2]
    rw [hs, one_mul]
    simp only [signStep, h1, h2, ↓reduceIte]
    by_cases ha1 : 1 + |ω.2.2| < ω.1 <;> by_cases ha2 : 1 + |ω.2.2| < ω.2.1 <;>
      by_cases hb1 : 1 - |ω.2.2| < ω.1 <;> by_cases hb2 : 1 - |ω.2.2| < ω.2.1 <;>
      simp [ha1, ha2, hb1, hb2]
  · have hs : signStep ω.1 * signStep ω.2.1 = -1 := by simp [signStep, h1, h2]
    rw [hs, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    simp only [signStep, h1, h2, ↓reduceIte]
    by_cases ha1 : 1 + |ω.2.2| < ω.1 <;> by_cases ha2 : 1 + |ω.2.2| < ω.2.1 <;>
      by_cases hb1 : 1 - |ω.2.2| < ω.1 <;> by_cases hb2 : 1 - |ω.2.2| < ω.2.1 <;>
      simp [ha1, ha2, hb1, hb2]
  · have hs : signStep ω.1 * signStep ω.2.1 = -1 := by simp [signStep, h1, h2]
    rw [hs, neg_one_mul, ← sub_eq_add_neg, sub_neg_eq_add]
    simp only [signStep, h1, h2, ↓reduceIte]
    by_cases ha1 : 1 + |ω.2.2| < ω.1 <;> by_cases ha2 : 1 + |ω.2.2| < ω.2.1 <;>
      by_cases hb1 : 1 - |ω.2.2| < ω.1 <;> by_cases hb2 : 1 - |ω.2.2| < ω.2.1 <;>
      simp [ha1, ha2, hb1, hb2]
  · have hs : signStep ω.1 * signStep ω.2.1 = 1 := by simp [signStep, h1, h2]
    rw [hs, one_mul]
    simp only [signStep, h1, h2, ↓reduceIte]
    by_cases ha1 : 1 + |ω.2.2| < ω.1 <;> by_cases ha2 : 1 + |ω.2.2| < ω.2.1 <;>
      by_cases hb1 : 1 - |ω.2.2| < ω.1 <;> by_cases hb2 : 1 - |ω.2.2| < ω.2.1 <;>
      simp [ha1, ha2, hb1, hb2]

/-- **Pairwise-independent Gaussian counterexample**: there exists a probability space carrying
three pairwise-independent Gaussian random variables `L 0, L 1, L 2` (with positive standard
deviations) for which the optimality index of `L 2` does not equal the product integral formula
obtained under mutual independence. -/
theorem exists_pairwiseIndep_gaussian_optimalityIndex_ne_integral :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (L : Fin 3 → Ω → ℝ) (μ σ : Fin 3 → ℝ),
      IsProbabilityMeasure P ∧
      (∀ i, 0 < σ i) ∧
      (∀ i, ProbabilityTheory.HasLaw (L i)
        (ProbabilityTheory.gaussianReal (μ i) ⟨(σ i) ^ 2, sq_nonneg (σ i)⟩) P) ∧
      (∀ i j, i ≠ j → ProbabilityTheory.IndepFun (L i) (L j) P) ∧
      P.real {ω | ∀ i : Fin 3, i ≠ 2 → L 2 ω < L i ω} ≠
        ∫ x : ℝ, (∏ i ∈ Finset.univ.erase (2 : Fin 3),
          (1 - stdNormalCDF ((x - μ i) / σ i))) *
          ProbabilityTheory.gaussianPDFReal (μ 2) ⟨(σ 2) ^ 2, sq_nonneg (σ 2)⟩ x := by
  have := stdNorm_nullSingleton
  let L : Fin 3 → ℝ × ℝ × ℝ → ℝ := ![erratum2X1, erratum2X2, erratum2Plus]
  let μ : Fin 3 → ℝ := ![0, 0, 1]
  let σ : Fin 3 → ℝ := ![1, 1, 1]
  refine ⟨ℝ × ℝ × ℝ, inferInstance, erratum2Measure, L, μ, σ, inferInstance, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [σ]
  · intro i
    have hi : (⟨(σ i) ^ 2, sq_nonneg (σ i)⟩ : ℝ≥0) = 1 := by
      fin_cases i <;> exact Subtype.ext (by simp [σ])
    rw [hi]
    fin_cases i
    · exact (measurePreserving_fst.hasLaw : HasLaw Prod.fst stdNorm erratum2Measure)
    · exact ((measurePreserving_fst.comp measurePreserving_snd).hasLaw :
        HasLaw (fun ω : ℝ × ℝ × ℝ ↦ ω.2.1) stdNorm erratum2Measure)
    · have hV : HasLaw erratum2V stdNorm erratum2Measure := by
        convert erratum2_hasLaw_signed_V 1 (Or.inl rfl) using 1
        ext ω; simp [erratum2V]
      convert gaussianReal_const_add hV 1 using 1
      · ext ω; simp [L]
      · simp [μ]
        rfl
  · intro i j hij
    have h12 : IndepFun erratum2X1 erratum2X2 erratum2Measure :=
      (indepFun_prod measurable_id measurable_fst).comp measurable_id measurable_id
    have h13 : IndepFun erratum2X1 erratum2Plus erratum2Measure := by
      convert (erratum2_indep_X1_signed_V 1 (Or.inl rfl)).comp measurable_id
        (measurable_const_add 1) using 1 <;> ext ω <;> simp
    have h23 : IndepFun erratum2X2 erratum2Plus erratum2Measure := by
      convert (erratum2_indep_X2_signed_V 1 (Or.inl rfl)).comp measurable_id
        (measurable_const_add 1) using 1 <;> ext ω <;> simp
    fin_cases i <;> fin_cases j <;> simp_all [L, IndepFun.symm]
  · let Eplus : Set (ℝ × ℝ × ℝ) :=
      {ω | erratum2Plus ω < erratum2X1 ω ∧ erratum2Plus ω < erratum2X2 ω}
    let Eminus : Set (ℝ × ℝ × ℝ) :=
      {ω | erratum2Minus ω < erratum2X1 ω ∧ erratum2Minus ω < erratum2X2 ω}
    have hmeasV : Measurable erratum2V :=
      ((measurable_signStep.comp measurable_fst).mul
        (measurable_signStep.comp (measurable_fst.comp measurable_snd))).mul
        (continuous_abs.measurable.comp (measurable_snd.comp measurable_snd))
    have hmeasP : Measurable erratum2Plus := (measurable_const_add 1).comp hmeasV
    have hmeasM : Measurable erratum2Minus := (measurable_const_sub 1).comp hmeasV
    have hEplus_m : MeasurableSet Eplus :=
      (measurableSet_lt hmeasP measurable_fst).inter
        (measurableSet_lt hmeasP (measurable_fst.comp measurable_snd))
    have hEminus_m : MeasurableSet Eminus :=
      (measurableSet_lt hmeasM measurable_fst).inter
        (measurableSet_lt hmeasM (measurable_fst.comp measurable_snd))
    have hEset : {ω | ∀ i : Fin 3, i ≠ 2 → L 2 ω < L i ω} = Eplus := by
      ext ω; simp [Eplus, L, Fin.forall_fin_succ, and_comm]
    have h2sq : (⟨(σ 2) ^ 2, sq_nonneg (σ 2)⟩ : ℝ≥0) = 1 := Subtype.ext (by simp [σ])
    have hIeq : (∫ x : ℝ, (∏ i ∈ Finset.univ.erase (2 : Fin 3),
        (1 - stdNormalCDF ((x - μ i) / σ i))) *
        gaussianPDFReal (μ 2) ⟨(σ 2) ^ 2, sq_nonneg (σ 2)⟩ x) =
        ∫ x : ℝ, (1 - stdNormalCDF x) ^ 2 * gaussianPDFReal 1 1 x := by
      rw [h2sq]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      have herase : Finset.univ.erase (2 : Fin 3) = {0, 1} := by decide
      rw [herase, Finset.prod_pair (by decide : (0 : Fin 3) ≠ 1)]
      simp only [μ, σ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, sub_zero,
        div_one]
      rw [← sq]
      rfl
    rw [hEset, hIeq]
    let I : ℝ := ∫ x : ℝ, (1 - stdNormalCDF x) ^ 2 * gaussianPDFReal 1 1 x
    let Pplus : ℝ := erratum2Measure.real Eplus
    let Pminus : ℝ := erratum2Measure.real Eminus
    have hsum_ind : (fun ω ↦ Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω +
        Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω) =
        fun ω ↦
          (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1 *
            (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1 +
          (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1 *
            (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1 :=
      funext fun ω ↦ (erratum2_sum_diff_indicators ω).1
    have hdiff_ind : (fun ω ↦ Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω -
        Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω) =
        fun ω ↦
          (signStep ω.1 * (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1) *
            (signStep ω.2.1 * (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1) -
          (signStep ω.1 * (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1) *
            (signStep ω.2.1 * (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1) :=
      funext fun ω ↦ (erratum2_sum_diff_indicators ω).2
    have hintP : Integrable (Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ)) erratum2Measure :=
      (integrable_const 1).indicator hEplus_m
    have hintM : Integrable (Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ)) erratum2Measure :=
      (integrable_const 1).indicator hEminus_m
    have hm_a : Measurable (fun z : ℝ ↦ 1 + |z|) :=
      measurable_const.add continuous_abs.measurable
    have hm_b : Measurable (fun z : ℝ ↦ 1 - |z|) :=
      measurable_const.sub continuous_abs.measurable
    have hsum_eq : Pplus + Pminus = 2 * I := by
      dsimp only [Pplus, Pminus]
      calc
        erratum2Measure.real Eplus + erratum2Measure.real Eminus
          = (∫ ω, Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω ∂erratum2Measure) +
              ∫ ω, Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω ∂erratum2Measure := by
              rw [integral_indicator_one hEplus_m, integral_indicator_one hEminus_m]
        _ = ∫ ω, (Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω +
              Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω) ∂erratum2Measure :=
              (integral_add hintP hintM).symm
        _ = (∫ ω, (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1 *
                (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1 ∂erratum2Measure) +
              ∫ ω, (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1 *
                (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1 ∂erratum2Measure := by
              rw [hsum_ind, integral_add (integrable_erratum2_indicator_product hm_a)
                (integrable_erratum2_indicator_product hm_b)]
        _ = (∫ z, (1 - stdNormalCDF (1 + |z|)) ^ 2 ∂stdNorm) +
              ∫ z, (1 - stdNormalCDF (1 - |z|)) ^ 2 ∂stdNorm := by
              rw [integral_erratum2_indicator_product (fun z ↦ 1 + |z|) hm_a,
                integral_erratum2_indicator_product (fun z ↦ 1 - |z|) hm_b]
        _ = ∫ z, ((1 - stdNormalCDF (1 + |z|)) ^ 2 +
              (1 - stdNormalCDF (1 - |z|)) ^ 2) ∂stdNorm :=
              (integral_add (integrable_one_sub_cdf_sq stdNorm hm_a)
                (integrable_one_sub_cdf_sq stdNorm hm_b)).symm
        _ = ∫ z, ((1 - stdNormalCDF (1 + z)) ^ 2 +
              (1 - stdNormalCDF (1 + (-z))) ^ 2) ∂stdNorm := by
              refine integral_congr_ae (.of_forall fun z ↦ ?_)
              rcases le_total 0 z with hz | hz
              · simp [abs_of_nonneg hz, sub_eq_add_neg]
              · simp [abs_of_nonpos hz, sub_eq_add_neg, add_comm]
        _ = (∫ z, (1 - stdNormalCDF (1 + z)) ^ 2 ∂stdNorm) +
              ∫ z, (1 - stdNormalCDF (1 + (-z))) ^ 2 ∂stdNorm :=
              integral_add (integrable_one_sub_cdf_sq stdNorm (measurable_const_add 1))
                (integrable_one_sub_cdf_sq stdNorm ((measurable_const_add 1).comp measurable_neg))
        _ = 2 * ∫ z, (1 - stdNormalCDF (1 + z)) ^ 2 ∂stdNorm := by
              have hneg : ∫ z, (1 - stdNormalCDF (1 + (-z))) ^ 2 ∂stdNorm =
                  ∫ z, (1 - stdNormalCDF (1 + z)) ^ 2 ∂stdNorm := by
                have hm : AEStronglyMeasurable (fun x : ℝ ↦ (1 - stdNormalCDF (1 + x)) ^ 2)
                    (stdNorm.map (fun z ↦ -z)) := by
                  rw [stdNorm_map_neg]
                  exact (integrable_one_sub_cdf_sq stdNorm
                    (measurable_const_add 1)).aestronglyMeasurable
                rw [← integral_map measurable_neg.aemeasurable hm, stdNorm_map_neg]
              rw [hneg, two_mul]
        _ = 2 * I := by
              congr 1
              have hmap : stdNorm.map (fun z : ℝ ↦ 1 + z) = ProbabilityTheory.gaussianReal 1 1 := by
                simpa [stdNorm] using gaussianReal_map_const_add (μ := 0) (v := 1) 1
              have hm : AEStronglyMeasurable (fun x : ℝ ↦ (1 - stdNormalCDF x) ^ 2)
                  (stdNorm.map (fun z : ℝ ↦ 1 + z)) := by
                rw [hmap]
                exact (integrable_one_sub_cdf_sq (ProbabilityTheory.gaussianReal 1 1)
                  measurable_id).aestronglyMeasurable
              rw [← integral_map (measurable_const_add 1).aemeasurable hm, hmap,
                integral_gaussianReal_eq_integral_smul one_ne_zero]
              refine integral_congr_ae (.of_forall fun x ↦ ?_)
              dsimp only
              rw [smul_eq_mul, mul_comm]
    have hdiff_eq : Pminus - Pplus =
        ∫ z, ((1 - stdNormalCDF |1 - abs z|) ^ 2 -
          (1 - stdNormalCDF |1 + abs z|) ^ 2) ∂stdNorm := by
      dsimp only [Pminus, Pplus]
      calc
        erratum2Measure.real Eminus - erratum2Measure.real Eplus
          = (∫ ω, Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω ∂erratum2Measure) -
              ∫ ω, Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω ∂erratum2Measure := by
              rw [integral_indicator_one hEminus_m, integral_indicator_one hEplus_m]
        _ = ∫ ω, (Eminus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω -
              Eplus.indicator (1 : ℝ × ℝ × ℝ → ℝ) ω) ∂erratum2Measure :=
              (integral_sub hintM hintP).symm
        _ = (∫ ω, (signStep ω.1 * (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1) *
                (signStep ω.2.1 * (Set.Ioi (1 - |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1)
                ∂erratum2Measure) -
              ∫ ω, (signStep ω.1 * (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.1) *
                (signStep ω.2.1 * (Set.Ioi (1 + |ω.2.2|)).indicator (1 : ℝ → ℝ) ω.2.1)
                ∂erratum2Measure := by
              rw [hdiff_ind, integral_sub (integrable_erratum2_sign_indicator_product hm_b)
                (integrable_erratum2_sign_indicator_product hm_a)]
        _ = (∫ z, (1 - stdNormalCDF |1 - abs z|) ^ 2 ∂stdNorm) -
              ∫ z, (1 - stdNormalCDF |1 + abs z|) ^ 2 ∂stdNorm := by
              rw [integral_erratum2_sign_indicator_product (fun z ↦ 1 - |z|) hm_b,
                integral_erratum2_sign_indicator_product (fun z ↦ 1 + |z|) hm_a]
        _ = ∫ z, ((1 - stdNormalCDF |1 - abs z|) ^ 2 -
              (1 - stdNormalCDF |1 + abs z|) ^ 2) ∂stdNorm :=
              (integral_sub
                (integrable_one_sub_cdf_sq stdNorm (continuous_abs.measurable.comp hm_b))
                (integrable_one_sub_cdf_sq stdNorm (continuous_abs.measurable.comp hm_a))).symm
    let diff : ℝ → ℝ := fun z ↦
      (1 - stdNormalCDF |1 - abs z|) ^ 2 - (1 - stdNormalCDF |1 + abs z|) ^ 2
    have hdiff_pos_of_ne (z : ℝ) (hz : z ≠ 0) : 0 < diff z := by
      have hzabs : 0 < abs z := abs_pos.mpr hz
      have hlt_abs : |1 - abs z| < |1 + abs z| := by
        rw [abs_of_pos (by linarith : 0 < 1 + abs z), abs_lt]
        exact ⟨by linarith, by linarith⟩
      have hcdf_lt : stdNormalCDF |1 - abs z| < stdNormalCDF |1 + abs z| :=
        TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hlt_abs
      have hcdf_lt1 : stdNormalCDF |1 + abs z| < 1 :=
        TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero |1 + abs z|
      have h1 : 0 < 1 - stdNormalCDF |1 + abs z| := sub_pos.mpr hcdf_lt1
      have h2 : 1 - stdNormalCDF |1 + abs z| < 1 - stdNormalCDF |1 - abs z| := by linarith
      dsimp [diff]
      nlinarith
    have hdiff_nonneg (z : ℝ) : 0 ≤ diff z := by
      by_cases hz : z = 0
      · subst hz; simp [diff]
      · exact (hdiff_pos_of_ne z hz).le
    have hdiff_int : Integrable diff stdNorm :=
      (integrable_one_sub_cdf_sq stdNorm (continuous_abs.measurable.comp hm_b)).sub
        (integrable_one_sub_cdf_sq stdNorm (continuous_abs.measurable.comp hm_a))
    have hsupp : ({0}ᶜ : Set ℝ) ⊆ Function.support diff := fun z hz ↦
      (hdiff_pos_of_ne z (by simpa using hz)).ne'
    have hsupp_pos : 0 < stdNorm (Function.support diff) := by
      refine pos_iff_ne_zero.mpr fun hzero ↦ ?_
      have hc0 : stdNorm ({0}ᶜ : Set ℝ) = 0 := le_antisymm (hzero ▸ measure_mono hsupp) bot_le
      have htot : stdNorm (Set.univ : Set ℝ) = 0 := by
        rw [← Set.compl_union_self ({0} : Set ℝ),
          measure_union disjoint_compl_left (measurableSet_singleton 0), hc0,
          @measure_singleton _ _ _ stdNorm_nullSingleton 0, add_zero]
      rw [measure_univ] at htot
      exact one_ne_zero htot
    have hdiff_pos : 0 < Pminus - Pplus := by
      rw [hdiff_eq]
      exact (integral_pos_iff_support_of_nonneg hdiff_nonneg hdiff_int).mpr hsupp_pos
    change Pplus ≠ I
    linarith

end Section45

end Papers.arxiv_2306_15941
