module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuzo Maruyama, Takeru Matsuda, "Minimaxity
   under half-Cauchy type priors", arXiv:2308.09339, https://arxiv.org/abs/2308.09339. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Decision.Risk.Defs
public import Mathlib.Probability.Kernel.Basic
public import Papers.arxiv_2308_09339.Defs

import PaperLib.Probability.SteinMethod.MultivariateNormal
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Decision.Risk.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Monotone Correlation Inequality, Gaussian Minimax Risk, and SURE

Monotone/antitone correlation inequalities on `(0, 1)`, the exact minimax risk `p` of the
`p`-dimensional Gaussian location family `N_p(\beta, I_p)` under squared Euclidean loss, and
Stein's Unbiased Risk Estimate (SURE) for spherically symmetric shrinkage estimators and the
generalized Bayes estimator `\hat{\beta}(y)` in Maruyama and Matsuda (`arXiv:2308.09339v1`).

## Main declarations

- `Papers.arxiv_2308_09339.integral_mul_ge_mul_integral_of_monotone`,
  `Papers.arxiv_2308_09339.integral_mul_le_mul_integral_of_monotone_antitone`,
  `Papers.arxiv_2308_09339.integral_mul_ge_mul_integral_of_monotone_prob`: monotone and
  antitone covariance/correlation inequalities on `(0, 1)` and on probability spaces.
- `Papers.arxiv_2308_09339.gaussianLocationKernel`,
  `Papers.arxiv_2308_09339.euclidSqLoss`,
  `Papers.arxiv_2308_09339.quadraticRisk_id`,
  `Papers.arxiv_2308_09339.isMinimaxGaussianMean_id`,
  `Papers.arxiv_2308_09339.minimaxRisk_gaussianLocation_eq`,
  `Papers.arxiv_2308_09339.isMinimaxGaussianMean_iff_minimaxRisk`: decision-theoretic minimax
  risk `ENNReal.ofReal p` of the Gaussian location model `N_p(\beta, I_p)` and equivalence with
  `IsMinimaxGaussianMean`.
- `Papers.arxiv_2308_09339.quadraticRisk_shrinkage_eq`,
  `Papers.arxiv_2308_09339.quadraticRisk_bayesEstimator_eq`,
  `Papers.arxiv_2308_09339.isMinimaxGaussianMean_bayesEstimator_of_sure_nonneg`: Stein's
  Unbiased Risk Estimate for radial shrinkage estimators and for `\hat{\beta}(y)`, and the
  pointwise SURE minimaxity criterion.

## Source correspondence

- `arxiv_half_cauchy.tex` (`arXiv:2308.09339v1`): Lemma 3.1, Section 1 /
  Section 3 minimaxity of `\hat{\beta}(y) = y` with risk `p`, and equation `\eqref{3.4}` in the
  proof of Theorem 3.1.

## Formalization Notes

None for the results in this file.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2308_09339

/-! ### Monotone and antitone correlation inequalities -/

private theorem integral_mul_ge_mul_integral_of_monotone_finite {ν : Measure ℝ}
    [IsFiniteMeasure ν] {s : Set ℝ} (hs : MeasurableSet s) {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f s) (hg_mono : MonotoneOn g s)
    (hf_int : Integrable f ν) (hg_int : Integrable g ν)
    (hfg_int : Integrable (fun x ↦ f x * g x) ν) (hνs : ∀ᵐ x ∂ν, x ∈ s) :
    (∫ x, f x ∂ν) * (∫ x, g x ∂ν) ≤ (∫ x, f x * g x ∂ν) * ν.real Set.univ := by
  have hprod_mem : ∀ᵐ p : ℝ × ℝ ∂(ν.prod ν), p.1 ∈ s ∧ p.2 ∈ s := by
    rw [Measure.ae_prod_iff_ae_ae (hs.prod hs)]
    filter_upwards [hνs] with x hx
    filter_upwards [hνs] with y hy
    exact ⟨hx, hy⟩
  have hdiff_nonneg : 0 ≤ ∫ p : ℝ × ℝ, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(ν.prod ν) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hprod_mem] with p ⟨hx, hy⟩
    rcases le_total p.1 p.2 with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hf_mono hx hy hxy)) (sub_nonpos.mpr (hg_mono hx hy hxy))
    · exact mul_nonneg
        (sub_nonneg.mpr (hf_mono hy hx hyx)) (sub_nonneg.mpr (hg_mono hy hx hyx))
  have h11 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.1) (ν.prod ν) := hfg_int.comp_fst ν
  have h12 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (ν.prod ν) := hf_int.mul_prod hg_int
  have h21 : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g p.1) (ν.prod ν) :=
    (hg_int.mul_prod hf_int).congr (ae_of_all _ fun p ↦ mul_comm _ _)
  have h22 : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g p.2) (ν.prod ν) := hfg_int.comp_snd ν
  have hsub1 : Integrable (fun p : ℝ × ℝ ↦ f p.1 * g p.1 - f p.1 * g p.2) (ν.prod ν) :=
    h11.sub h12
  have hsub2 : Integrable (fun p : ℝ × ℝ ↦ f p.2 * g p.1 - f p.2 * g p.2) (ν.prod ν) :=
    h21.sub h22
  have hexp : (fun p : ℝ × ℝ ↦ (f p.1 - f p.2) * (g p.1 - g p.2)) =
      fun p ↦ (f p.1 * g p.1 - f p.1 * g p.2) - (f p.2 * g p.1 - f p.2 * g p.2) := by
    ext p; ring
  have hint_expand :
      ∫ p : ℝ × ℝ, (f p.1 - f p.2) * (g p.1 - g p.2) ∂(ν.prod ν) =
        2 * ((∫ x, f x * g x ∂ν) * ν.real Set.univ - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)) := by
    rw [hexp, integral_sub hsub1 hsub2, integral_sub h11 h12,
      integral_sub h21 h22, integral_prod_mul,
      show (fun p : ℝ × ℝ ↦ f p.2 * g p.1) = fun p ↦ g p.1 * f p.2 from
        funext fun p ↦ mul_comm _ _,
      integral_prod_mul,
      integral_fun_fst (f := fun x ↦ f x * g x),
      integral_fun_snd (f := fun x ↦ f x * g x)]
    simp only [smul_eq_mul]
    ring
  linarith

/-- Monotone correlation inequality on `(0, 1)` (Lemma 3.1 of Maruyama and Matsuda):
for any measure `μ` finite on `(0, 1)` and functions `f, g` non-decreasing on `(0, 1)` such that
`f`, `g`, and `f * g` are integrable on `(0, 1)`,
`(∫ x in (0, 1), f x ∂μ) * (∫ x in (0, 1), g x ∂μ) ≤ (∫ x in (0, 1), f x * g x ∂μ) * μ.real (0, 1)`.
-/
theorem integral_mul_ge_mul_integral_of_monotone {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))] {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioo 0 1)) (hg_mono : MonotoneOn g (Set.Ioo 0 1))
    (hf_int : IntegrableOn f (Set.Ioo 0 1) μ) (hg_int : IntegrableOn g (Set.Ioo 0 1) μ)
    (hfg_int : IntegrableOn (fun x ↦ f x * g x) (Set.Ioo 0 1) μ) :
    (∫ x in Set.Ioo 0 1, f x ∂μ) * (∫ x in Set.Ioo 0 1, g x ∂μ) ≤
      (∫ x in Set.Ioo 0 1, f x * g x ∂μ) * μ.real (Set.Ioo 0 1) := by
  have h := integral_mul_ge_mul_integral_of_monotone_finite measurableSet_Ioo
    hf_mono hg_mono hf_int hg_int hfg_int (ae_restrict_mem measurableSet_Ioo)
  simpa [measureReal_restrict_apply_univ] using h

/-- Antitone correlation inequality on `(0, 1)`: for any measure `μ` finite on `(0, 1)` with `f`
non-decreasing and `g` non-increasing on `(0, 1)` such that `f`, `g`, and `f * g` are integrable on
`(0, 1)`,
`(∫ x in (0, 1), f x * g x ∂μ) * μ.real (0, 1) ≤ (∫ x in (0, 1), f x ∂μ) * (∫ x in (0, 1), g x ∂μ)`.
-/
theorem integral_mul_le_mul_integral_of_monotone_antitone {μ : Measure ℝ}
    [IsFiniteMeasure (μ.restrict (Set.Ioo (0 : ℝ) 1))] {f g : ℝ → ℝ}
    (hf_mono : MonotoneOn f (Set.Ioo 0 1)) (hg_anti : AntitoneOn g (Set.Ioo 0 1))
    (hf_int : IntegrableOn f (Set.Ioo 0 1) μ) (hg_int : IntegrableOn g (Set.Ioo 0 1) μ)
    (hfg_int : IntegrableOn (fun x ↦ f x * g x) (Set.Ioo 0 1) μ) :
    (∫ x in Set.Ioo 0 1, f x * g x ∂μ) * μ.real (Set.Ioo 0 1) ≤
      (∫ x in Set.Ioo 0 1, f x ∂μ) * (∫ x in Set.Ioo 0 1, g x ∂μ) := by
  have hfg_neg : IntegrableOn (fun x ↦ f x * (-g x)) (Set.Ioo 0 1) μ := by
    have heq : (fun x ↦ f x * (-g x)) = -fun x ↦ f x * g x := by
      ext x; simp [mul_neg]
    rw [heq]
    exact hfg_int.neg
  have h := integral_mul_ge_mul_integral_of_monotone hf_mono hg_anti.neg hf_int hg_int.neg hfg_neg
  simp only [mul_neg, integral_neg] at h
  linarith

/-- Monotone correlation inequality on a probability space `(ℝ, μ)`: for non-decreasing `f, g` with
`f`, `g`, and `f * g` integrable under `μ`, `(∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ`. -/
theorem integral_mul_ge_mul_integral_of_monotone_prob {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {f g : ℝ → ℝ} (hf_mono : Monotone f) (hg_mono : Monotone g)
    (hf_int : Integrable f μ) (hg_int : Integrable g μ)
    (hfg_int : Integrable (fun x ↦ f x * g x) μ) :
    (∫ x, f x ∂μ) * (∫ x, g x ∂μ) ≤ ∫ x, f x * g x ∂μ := by
  have h := integral_mul_ge_mul_integral_of_monotone_finite MeasurableSet.univ
    (hf_mono.monotoneOn _) (hg_mono.monotoneOn _) hf_int hg_int hfg_int
    (ae_of_all _ fun _ ↦ Set.mem_univ _)
  simpa [probReal_univ] using h

/-! ### Minimax risk of `N_p(\beta, I_p)` under quadratic loss -/

/-- The canonical `p`-dimensional Gaussian location observation kernel sending `\beta` to
`N_p(\beta, I_p)`. -/
@[expose] def gaussianLocationKernel (p : ℕ) :
    ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p)) :=
  ProbabilityTheory.Kernel.mk
    (fun β ↦ ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))
    (ProbabilityTheory.measurable_multivariateGaussian.comp
      (measurable_id.prodMk measurable_const))

theorem gaussianLocationKernel_def (p : ℕ) :
    gaussianLocationKernel p =
      ProbabilityTheory.Kernel.mk
        (fun β ↦ ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))
        (ProbabilityTheory.measurable_multivariateGaussian.comp
          (measurable_id.prodMk measurable_const)) :=
  rfl

@[simp]
theorem gaussianLocationKernel_apply (p : ℕ) (β : EuclideanSpace ℝ (Fin p)) :
    gaussianLocationKernel p β =
      ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ) :=
  rfl

instance instIsMarkovKernelGaussianLocationKernel (p : ℕ) :
    ProbabilityTheory.IsMarkovKernel (gaussianLocationKernel p) :=
  ⟨fun β ↦ by rw [gaussianLocationKernel_apply]; infer_instance⟩

/-- Extended-real squared Euclidean loss `‖y - \beta‖^2` on `EuclideanSpace ℝ (Fin p)`. -/
@[expose] def euclidSqLoss (p : ℕ) (β y : EuclideanSpace ℝ (Fin p)) : ℝ≥0∞ :=
  ENNReal.ofReal (‖y - β‖ ^ 2)

theorem euclidSqLoss_def (p : ℕ) :
    euclidSqLoss p = fun β y ↦ ENNReal.ofReal (‖y - β‖ ^ 2) :=
  rfl

@[simp]
theorem euclidSqLoss_apply (p : ℕ) (β y : EuclideanSpace ℝ (Fin p)) :
    euclidSqLoss p β y = ENNReal.ofReal (‖y - β‖ ^ 2) :=
  rfl

private theorem integrable_norm_sub_sq_multivariateGaussian_one (p : ℕ)
    (β : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun y : EuclideanSpace ℝ (Fin p) ↦ ‖y - β‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ)) :=
  (memLp_two_iff_integrable_sq_norm
    (IsGaussian.memLp_two_id.sub (memLp_const β)).aestronglyMeasurable).1
    (IsGaussian.memLp_two_id.sub (memLp_const β))

/-- The identity estimator `\hat{\beta}(y) = y` has constant quadratic risk `p` under
`N_p(\beta, I_p)`. -/
theorem quadraticRisk_id (p : ℕ) (β : EuclideanSpace ℝ (Fin p)) :
    quadraticRisk p id β = p := by
  rw [quadraticRisk_apply]
  simp only [id_eq]
  have hcov := TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix
    (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))
    IsGaussian.memLp_two_id β
  rw [integral_id_multivariateGaussian, sub_self, norm_zero, zero_pow two_ne_zero, zero_add,
    TauCeti.Probability.covMatrix_multivariateGaussian β Matrix.PosSemidef.one, Matrix.trace_one,
    Fintype.card_fin] at hcov
  exact hcov

/-- The identity estimator `\hat{\beta}(y) = y` is minimax under quadratic loss for
`Y \sim N_p(\beta, I_p)`. -/
theorem isMinimaxGaussianMean_id (p : ℕ) : IsMinimaxGaussianMean p id :=
  ⟨integrable_norm_sub_sq_multivariateGaussian_one p,
    fun β ↦ le_of_eq (quadraticRisk_id p β)⟩

private def orthBlockMatrix (p : ℕ) (c s : ℝ) :
    Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | Sum.inl i', Sum.inl j' => if i' = j' then c else 0
    | Sum.inl i', Sum.inr j' => if i' = j' then -s else 0
    | Sum.inr i', Sum.inl j' => if i' = j' then s else 0
    | Sum.inr i', Sum.inr j' => if i' = j' then c else 0

private theorem orthBlockMatrix_mul_transpose (p : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    orthBlockMatrix p c s * (1 : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ) *
      (orthBlockMatrix p c s).transpose = 1 := by
  rw [Matrix.mul_one]
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  cases i with
  | inl i' =>
    cases j with
    | inl j' =>
      simp only [orthBlockMatrix, Matrix.of_apply, Matrix.transpose_apply, Sum.inl.injEq]
      have hs1 : (∑ x : Fin p, (if i' = x then c else 0) * (if j' = x then c else 0)) =
          if i' = j' then c ^ 2 else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm, sq]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      have hs2 : (∑ x : Fin p, (if i' = x then -s else 0) * (if j' = x then -s else 0)) =
          if i' = j' then s ^ 2 else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm, sq]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      rw [hs1, hs2]
      by_cases hij : i' = j' <;> simp [hij, hcs]
    | inr j' =>
      simp only [orthBlockMatrix, Matrix.of_apply, Matrix.transpose_apply, reduceCtorEq, ↓reduceIte]
      have hs1 : (∑ x : Fin p, (if i' = x then c else 0) * (if j' = x then s else 0)) =
          if i' = j' then c * s else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      have hs2 : (∑ x : Fin p, (if i' = x then -s else 0) * (if j' = x then c else 0)) =
          if i' = j' then -(s * c) else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      rw [hs1, hs2]
      by_cases hij : i' = j' <;> simp [hij]; ring
  | inr i' =>
    cases j with
    | inl j' =>
      simp only [orthBlockMatrix, Matrix.of_apply, Matrix.transpose_apply, reduceCtorEq, ↓reduceIte]
      have hs1 : (∑ x : Fin p, (if i' = x then s else 0) * (if j' = x then c else 0)) =
          if i' = j' then s * c else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      have hs2 : (∑ x : Fin p, (if i' = x then c else 0) * (if j' = x then -s else 0)) =
          if i' = j' then -(c * s) else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      rw [hs1, hs2]
      by_cases hij : i' = j' <;> simp [hij]; ring
    | inr j' =>
      simp only [orthBlockMatrix, Matrix.of_apply, Matrix.transpose_apply, Sum.inr.injEq]
      have hs1 : (∑ x : Fin p, (if i' = x then s else 0) * (if j' = x then s else 0)) =
          if i' = j' then s ^ 2 else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm, sq]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      have hs2 : (∑ x : Fin p, (if i' = x then c else 0) * (if j' = x then c else 0)) =
          if i' = j' then c ^ 2 else 0 := by
        rw [Finset.sum_eq_single i']
        · by_cases hij : i' = j' <;> simp [hij, eq_comm, sq]
        · intro b _ hbi; simp [Ne.symm hbi]
        · intro hi; exact absurd (Finset.mem_univ i') hi
      rw [hs1, hs2]
      by_cases hij : i' = j' <;> simp [hij, add_comm, hcs]

private theorem stdGaussian_prod_map_orth_eq (p : ℕ) {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    let E := EuclideanSpace ℝ (Fin p)
    let μ₀ : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)
    μ₀.map (fun z : E × E ↦ (c • z.1 - s • z.2, s • z.1 + c • z.2)) = μ₀ := by
  intro E μ₀
  let π₁ : Measure (Fin p → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let π₂ : Measure (Fin p ⊕ Fin p → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let eSum : (Fin p ⊕ Fin p → ℝ) ≃ᵐ (Fin p → ℝ) × (Fin p → ℝ) :=
    MeasurableEquiv.sumPiEquivProdPi fun _ ↦ ℝ
  let toE₂ : (Fin p → ℝ) × (Fin p → ℝ) → E × E :=
    Prod.map (WithLp.toLp 2) (WithLp.toLp 2)
  have hμ₀_eq : μ₀ = (π₂.map eSum).map toE₂ := by
    have h1 : π₂.map eSum = π₁.prod π₁ :=
      (measurePreserving_sumPiEquivProdPi (fun _ : Fin p ⊕ Fin p ↦ gaussianReal 0 1)).map_eq
    rw [h1]
    dsimp only [μ₀, toE₂, π₁]
    rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), map_pi_eq_stdGaussian]
  let L : Matrix (Fin p ⊕ Fin p) (Fin p ⊕ Fin p) ℝ := orthBlockMatrix p c s
  let T : EuclideanSpace ℝ (Fin p ⊕ Fin p) → EuclideanSpace ℝ (Fin p ⊕ Fin p) :=
    fun w ↦ L.toEuclideanLin w + 0
  have hT_law : (stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin p))).map T =
      stdGaussian (EuclideanSpace ℝ (Fin p ⊕ Fin p)) := by
    have h := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin p ⊕ Fin p)) Matrix.PosSemidef.one L 0
    have hLL : L * L.transpose = 1 := by
      simpa [Matrix.mul_one] using orthBlockMatrix_mul_transpose p hcs
    rw [Matrix.mul_one, hLL, map_zero, add_zero, multivariateGaussian_zero_one] at h
    dsimp only [T]
    exact h
  let Φ : (Fin p ⊕ Fin p → ℝ) → E × E := toE₂ ∘ eSum
  have hΦ_meas : Measurable Φ := (by fun_prop : Measurable toE₂).comp eSum.measurable
  have hμ₀_Φ : μ₀ = π₂.map Φ := by
    rw [hμ₀_eq, Measure.map_map (by fun_prop) eSum.measurable]
  let R : E × E → E × E := fun z ↦ (c • z.1 - s • z.2, s • z.1 + c • z.2)
  have hR_meas : Measurable R := by fun_prop
  have hcomm : R ∘ Φ = (fun w : EuclideanSpace ℝ (Fin p ⊕ Fin p) ↦
      toE₂ (eSum w.ofLp)) ∘ T ∘ (WithLp.toLp 2) := by
    ext x : 1
    simp only [Function.comp_apply, Φ, toE₂, R, T, add_zero]
    ext j
    · simp [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_neg 2, eSum,
        MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, L, orthBlockMatrix,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        sub_eq_add_neg]
    · simp [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, eSum,
        MeasurableEquiv.sumPiEquivProdPi, Equiv.sumPiEquivProdPi, L, orthBlockMatrix,
        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
  rw [hμ₀_Φ, Measure.map_map hR_meas hΦ_meas, hcomm,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    ← Measure.map_map (by fun_prop) (by fun_prop),
    map_pi_eq_stdGaussian, hT_law, ← map_pi_eq_stdGaussian,
    Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

private theorem gaussian_joint_compProd_eq (p : ℕ) (τ : ℝ) :
    let E := EuclideanSpace ℝ (Fin p)
    let μ₀ : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)
    let π : Measure E := (stdGaussian E).map (fun z ↦ τ • z)
    μ₀.map (fun z : E × E ↦ (τ • z.1, τ • z.1 + z.2)) = π ⊗ₘ gaussianLocationKernel p := by
  intro E μ₀ π
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  refine Measure.ext_prod fun {s t} hs ht ↦ ?_
  rw [Measure.map_apply (by fun_prop) (hs.prod ht), Measure.compProd_apply_prod hs ht]
  have hpre : (fun z : E × E ↦ (τ • z.1, τ • z.1 + z.2)) ⁻¹' (s ×ˢ t) =
      ((fun x : E ↦ τ • x) ⁻¹' s) ×ˢ Set.univ ∩
        (fun z : E × E ↦ τ • z.1 + z.2) ⁻¹' t := by
    ext z; simp [Set.mem_prod]
  rw [hpre, Measure.prod_apply (by
    exact ((hs.preimage (by fun_prop : Continuous fun x : E ↦ τ • x).measurable).prod
      MeasurableSet.univ).inter
      ((ht.preimage (by fun_prop : Continuous fun z : E × E ↦ τ • z.1 + z.2).measurable)))]
  have hsec : ∀ x : E,
      stdGaussian E (Prod.mk x ⁻¹'
        (((fun u : E ↦ τ • u) ⁻¹' s) ×ˢ Set.univ ∩
          (fun z : E × E ↦ τ • z.1 + z.2) ⁻¹' t)) =
        ((fun u : E ↦ τ • u) ⁻¹' s).indicator
          (fun x ↦ gaussianLocationKernel p (τ • x) t) x := fun x ↦ by
    by_cases hx : x ∈ (fun u : E ↦ τ • u) ⁻¹' s
    · rw [Set.indicator_of_mem hx, gaussianLocationKernel_apply]
      have hslice : Prod.mk x ⁻¹'
          (((fun u : E ↦ τ • u) ⁻¹' s) ×ˢ Set.univ ∩
            (fun z : E × E ↦ τ • z.1 + z.2) ⁻¹' t) =
          (fun y : E ↦ τ • x + y) ⁻¹' t := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩
      rw [hslice, ← Measure.map_apply (by fun_prop) ht]
      have haff := TauCeti.Probability.map_add_smul_multivariateGaussian
        (0 : E) Matrix.PosSemidef.one (τ • x) 1
      simpa [multivariateGaussian_zero_one] using congrArg (fun ν : Measure E ↦ ν t) haff
    · rw [Set.indicator_of_notMem hx]
      have hslice : Prod.mk x ⁻¹'
          (((fun u : E ↦ τ • u) ⁻¹' s) ×ˢ Set.univ ∩
            (fun z : E × E ↦ τ • z.1 + z.2) ⁻¹' t) =
          ∅ := by
        ext y
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_univ, and_true,
          Set.mem_empty_iff_false, iff_false, not_and]
        exact fun h ↦ absurd h hx
      rw [hslice, measure_empty]
  simp_rw [hsec]
  rw [lintegral_indicator (hs.preimage (by fun_prop : Continuous fun x : E ↦ τ • x).measurable),
    setLIntegral_map hs ((gaussianLocationKernel p).measurable_coe ht) (by fun_prop)]

private theorem bayes_lower_bound_gaussianLocation (p : ℕ)
    (κ : ProbabilityTheory.Kernel (EuclideanSpace ℝ (Fin p)) (EuclideanSpace ℝ (Fin p)))
    [ProbabilityTheory.IsMarkovKernel κ] {τ : ℝ} (hτ : 0 < τ) :
    ENNReal.ofReal ((τ ^ 2 / (τ ^ 2 + 1)) * p) ≤
      ⨆ β, ∫⁻ y, euclidSqLoss p β y ∂((κ ∘ₖ gaussianLocationKernel p) β) := by
  let E := EuclideanSpace ℝ (Fin p)
  let μ₀ : Measure (E × E) := (stdGaussian E).prod (stdGaussian E)
  let π : Measure E := (stdGaussian E).map (fun z ↦ τ • z)
  have hπ_prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (by fun_prop)).2 inferInstance
  have havg_le : ProbabilityTheory.avgRisk (euclidSqLoss p) (gaussianLocationKernel p) κ π ≤
      ⨆ β, ∫⁻ y, euclidSqLoss p β y ∂((κ ∘ₖ gaussianLocationKernel p) β) :=
    ProbabilityTheory.avgRisk_le_iSup_risk (euclidSqLoss p) (gaussianLocationKernel p) κ π
  refine le_trans ?_ havg_le
  by_cases htop :
      ProbabilityTheory.avgRisk (euclidSqLoss p) (gaussianLocationKernel p) κ π = ⊤
  · rw [htop]; exact le_top
  have hloss_meas : Measurable (fun q : (E × E) × E ↦ euclidSqLoss p q.1.1 q.2) := by
    simp only [euclidSqLoss_apply]
    exact ENNReal.measurable_ofReal.comp (by fun_prop)
  have hinner_meas : Measurable (fun q : E × E ↦ ∫⁻ y : E, euclidSqLoss p q.1 y ∂(κ q.2)) :=
    Measurable.lintegral_kernel_prod_right'
      (κ := κ.comap Prod.snd measurable_snd) hloss_meas
  have havg_eq :
      ProbabilityTheory.avgRisk (euclidSqLoss p) (gaussianLocationKernel p) κ π =
        ∫⁻ ω : E × E, ∫⁻ y : E, ENNReal.ofReal (‖y - τ • ω.1‖ ^ 2) ∂(κ (τ • ω.1 + ω.2)) ∂μ₀ := by
    rw [ProbabilityTheory.avgRisk]
    have hcomp : ∀ β : EuclideanSpace ℝ (Fin p),
        ∫⁻ y : EuclideanSpace ℝ (Fin p), euclidSqLoss p β y
            ∂((κ ∘ₖ gaussianLocationKernel p) β) =
          ∫⁻ x : EuclideanSpace ℝ (Fin p), ∫⁻ y : EuclideanSpace ℝ (Fin p),
            euclidSqLoss p β y ∂(κ x) ∂(gaussianLocationKernel p β) := fun β ↦ by
      have hmeas_β : Measurable (euclidSqLoss p β) :=
        ENNReal.measurable_ofReal.comp (by fun_prop)
      rw [ProbabilityTheory.Kernel.comp_apply,
        Measure.lintegral_bind κ.aemeasurable hmeas_β.aemeasurable]
    have hcongr : (∫⁻ β, ∫⁻ y, euclidSqLoss p β y ∂((κ ∘ₖ gaussianLocationKernel p) β) ∂π) =
        ∫⁻ β, ∫⁻ x, ∫⁻ y, euclidSqLoss p β y ∂(κ x) ∂(gaussianLocationKernel p β) ∂π := by
      congr 1 with β
      exact hcomp β
    rw [hcongr, ← Measure.lintegral_compProd hinner_meas,
      ← gaussian_joint_compProd_eq p τ,
      lintegral_map hinner_meas (by fun_prop)]
    rfl
  let r : ℝ := √(τ ^ 2 + 1)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = τ ^ 2 + 1 := Real.sq_sqrt (by positivity)
  let c : ℝ := 1 / r
  let s : ℝ := τ / r
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    dsimp [c, s]
    have hr2_ne : r ^ 2 ≠ 0 := pow_ne_zero 2 hr_pos.ne'
    calc (1 / r) ^ 2 + (τ / r) ^ 2 = (1 + τ ^ 2) / r ^ 2 := by ring
      _ = (τ ^ 2 + 1) / (τ ^ 2 + 1) := by rw [hr_sq]; ring
      _ = 1 := div_self (by positivity)
  let R : E × E → E × E := fun z ↦ (c • z.1 - s • z.2, s • z.1 + c • z.2)
  have hR_meas : Measurable R := by fun_prop
  have hR_inv : ∀ ω : E × E,
      τ • ω.1 = (τ / r) • (R ω).1 + (τ ^ 2 / r) • (R ω).2 ∧
        τ • ω.1 + ω.2 = r • (R ω).2 := fun ω ↦ by
    dsimp [R, c, s]
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have h1 : (τ / r) * (1 / r) + (τ ^ 2 / r) * (τ / r) = τ := by
      have : (τ / r) * (1 / r) + (τ ^ 2 / r) * (τ / r) = τ * (1 + τ ^ 2) / r ^ 2 := by ring
      rw [this, hr_sq]
      field_simp
      ring
    have h2 : (τ / r) * (-(τ / r)) + (τ ^ 2 / r) * (1 / r) = 0 := by ring
    have h3 : r * (τ / r) = τ := mul_div_cancel₀ _ hr_ne
    have h4 : r * (1 / r) = 1 := mul_one_div_cancel hr_ne
    constructor
    · ext i
      simp only [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, WithLp.ofLp_sub 2, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      calc τ * ω.1 i = ((τ / r) * (1 / r) + (τ ^ 2 / r) * (τ / r)) * ω.1 i +
              ((τ / r) * (-(τ / r)) + (τ ^ 2 / r) * (1 / r)) * ω.2 i := by rw [h1, h2]; ring
        _ = τ / r * (1 / r * ω.1 i - τ / r * ω.2 i) +
              τ ^ 2 / r * (τ / r * ω.1 i + 1 / r * ω.2 i) := by ring
    · ext i
      simp only [WithLp.ofLp_add 2, WithLp.ofLp_smul 2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc τ * ω.1 i + ω.2 i = (r * (τ / r)) * ω.1 i + (r * (1 / r)) * ω.2 i := by
              rw [h3, h4]; ring
        _ = r * (τ / r * ω.1 i + 1 / r * ω.2 i) := by ring
  let g : E × E → ℝ≥0∞ := fun u ↦
    ∫⁻ y : E, ENNReal.ofReal (‖y - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2) ∂(κ (r • u.2))
  have hg_unc : Measurable
      (Function.uncurry fun (u : E × E) (y : E) ↦
        ENNReal.ofReal (‖y - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp (by fun_prop)
  have hg_meas : Measurable g :=
    Measurable.lintegral_kernel_prod_right
      (κ := κ.comap (fun u : E × E ↦ r • u.2) (by fun_prop)) hg_unc
  have havg_rot :
      ProbabilityTheory.avgRisk (euclidSqLoss p) (gaussianLocationKernel p) κ π =
        ∫⁻ u : E × E, g u ∂μ₀ := by
    rw [havg_eq]
    have heq : (fun ω : E × E ↦
        ∫⁻ y : E, ENNReal.ofReal (‖y - τ • ω.1‖ ^ 2) ∂(κ (τ • ω.1 + ω.2))) = fun ω ↦ g (R ω) := by
      ext ω
      dsimp [g]
      rw [(hR_inv ω).2, (hR_inv ω).1]
    have hmap_g : ∫⁻ u : E × E, g u ∂(μ₀.map R) = ∫⁻ ω : E × E, g (R ω) ∂μ₀ :=
      lintegral_map hg_meas hR_meas
    rw [heq, ← hmap_g, stdGaussian_prod_map_orth_eq p hcs]
  rw [havg_rot] at htop ⊢
  let G : E × E → ℝ := fun u ↦
    ∫ y : E, ‖y - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2 ∂(κ (r • u.2))
  have hG_meas : StronglyMeasurable G :=
    (by fun_prop : Continuous fun q : (E × E) × E ↦
      ‖q.2 - ((τ / r) • q.1.1 + (τ ^ 2 / r) • q.1.2)‖ ^ 2).stronglyMeasurable
      |>.integral_kernel_prod_right' (κ := κ.comap (fun u : E × E ↦ r • u.2) (by fun_prop))
  have hG_ae_fin : ∀ᵐ u ∂μ₀, g u ≠ ⊤ := (ae_lt_top hg_meas htop).mono fun _ h ↦ h.ne
  have hG_toReal : (∫⁻ u : E × E, g u ∂μ₀).toReal = ∫ u : E × E, G u ∂μ₀ := by
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part]
    · have hneg : (∫⁻ u : E × E, ENNReal.ofReal (-G u) ∂μ₀) = 0 := by
        refine (lintegral_eq_zero_iff'
          (ENNReal.measurable_ofReal.comp hG_meas.measurable.neg).aemeasurable).2 ?_
        refine ae_of_all _ fun u ↦ ?_
        dsimp only [Pi.zero_apply]
        exact ENNReal.ofReal_eq_zero.mpr (neg_nonpos.mpr (integral_nonneg fun _ ↦ sq_nonneg _))
      rw [hneg, ENNReal.toReal_zero, sub_zero]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [hG_ae_fin] with u hu
      have hint_u : Integrable (fun y : E ↦ ‖y - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2)
          (κ (r • u.2)) :=
        ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
            (lt_top_iff_ne_top.mpr hu)⟩
      rw [ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ sq_nonneg _)]
    · refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr htop)
      filter_upwards [hG_ae_fin] with u hu
      have hint_u : Integrable (fun y : E ↦ ‖y - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2)
          (κ (r • u.2)) :=
        ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
          (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
            (lt_top_iff_ne_top.mpr hu)⟩
      have hG_nonneg : 0 ≤ G u := integral_nonneg fun _ ↦ sq_nonneg _
      rw [← ofReal_norm, Real.norm_of_nonneg hG_nonneg]
      exact le_of_eq
        (ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ sq_nonneg _))
  have hG_int : Integrable G μ₀ := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_top_iff_ne_top.mpr htop)
    filter_upwards [hG_ae_fin] with u hu
    have hint_u : Integrable (fun y : E ↦ ‖y - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2)
        (κ (r • u.2)) :=
      ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
          (lt_top_iff_ne_top.mpr hu)⟩
    have hG_nonneg : 0 ≤ G u := integral_nonneg fun _ ↦ sq_nonneg _
    rw [← ofReal_norm, Real.norm_of_nonneg hG_nonneg]
    exact le_of_eq
      (ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ sq_nonneg _))
  let mκ : E → E := fun u₂ ↦ ∫ y : E, y ∂(κ (r • u₂))
  have hmκ_meas : StronglyMeasurable mκ :=
    (by fun_prop : Continuous fun y : E ↦ y).stronglyMeasurable.integral_kernel
      (κ := κ.comap (fun u₂ : E ↦ r • u₂) (by fun_prop))
  have hmκ_int_u2 : ∀ u : E × E, g u ≠ ⊤ → Integrable (fun y : E ↦ y) (κ (r • u.2)) := by
    intro u hu
    let a : E := (τ / r) • u.1 + (τ ^ 2 / r) • u.2
    have hint_sq : Integrable (fun y : E ↦ ‖y - a‖ ^ 2) (κ (r • u.2)) :=
      ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
          (lt_top_iff_ne_top.mpr hu)⟩
    refine ((integrable_const (1 + ‖a‖)).add hint_sq).mono' continuous_id.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.add_apply]
    have htri : ‖y‖ ≤ ‖y - a‖ + ‖a‖ := by
      simpa using norm_add_le (y - a) a
    nlinarith [sq_nonneg (‖y - a‖ - 1), norm_nonneg (y - a), norm_nonneg a]
  have hmκ_bound : ∀ᵐ u ∂μ₀, ‖mκ u.2 - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ ^ 2 ≤ G u := by
    filter_upwards [hG_ae_fin] with u hu
    let a : E := (τ / r) • u.1 + (τ ^ 2 / r) • u.2
    have hy_int := hmκ_int_u2 u hu
    have hint_sq : Integrable (fun y : E ↦ ‖y - a‖ ^ 2) (κ (r • u.2)) :=
      ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
          (lt_top_iff_ne_top.mpr hu)⟩
    have hsub_eq : mκ u.2 - a = ∫ y : E, (y - a) ∂(κ (r • u.2)) := by
      rw [integral_sub hy_int (integrable_const a), integral_const, probReal_univ, one_smul]
    have hnorm_le : ‖mκ u.2 - a‖ ≤ ∫ y : E, ‖y - a‖ ∂(κ (r • u.2)) := by
      rw [hsub_eq]; exact norm_integral_le_integral_norm _
    have hcs : (∫ y : E, ‖y - a‖ ∂(κ (r • u.2))) ^ 2 ≤ ∫ y : E, ‖y - a‖ ^ 2 ∂(κ (r • u.2)) := by
      have hvar : 0 ≤ ∫ y : E, (‖y - a‖ - ∫ z : E, ‖z - a‖ ∂(κ (r • u.2))) ^ 2 ∂(κ (r • u.2)) :=
        integral_nonneg fun _ ↦ sq_nonneg _
      let m1 : ℝ := ∫ z : E, ‖z - a‖ ∂(κ (r • u.2))
      have hint1 : Integrable (fun y : E ↦ ‖y - a‖) (κ (r • u.2)) :=
        (hy_int.sub (integrable_const a)).norm
      have hsub1 : Integrable (fun y : E ↦ ‖y - a‖ ^ 2 - 2 * m1 * ‖y - a‖) (κ (r • u.2)) :=
        hint_sq.sub (hint1.const_mul (2 * m1))
      have hexp1 : (fun y : E ↦ (‖y - a‖ - m1) ^ 2) =
          fun y ↦ ‖y - a‖ ^ 2 - 2 * m1 * ‖y - a‖ + m1 ^ 2 := by
        ext y; ring
      rw [hexp1, integral_add hsub1 (integrable_const (m1 ^ 2)),
        integral_sub hint_sq (hint1.const_mul (2 * m1)), integral_const_mul, integral_const,
        probReal_univ, smul_eq_mul, one_mul] at hvar
      dsimp only [m1] at hvar
      nlinarith
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2).trans hcs
  have hG_lower : ∀ᵐ u ∂μ₀,
      ‖(τ / r) • u.1‖ ^ 2 + 2 * ⟪(τ / r) • u.1, (τ ^ 2 / r) • u.2 - mκ u.2⟫ ≤ G u := by
    filter_upwards [hG_ae_fin] with u hu
    let b : E := (τ / r) • u.1
    let d : E := (τ ^ 2 / r) • u.2
    have hy_int := hmκ_int_u2 u hu
    have hint_sq : Integrable (fun y : E ↦ ‖y - (b + d)‖ ^ 2) (κ (r • u.2)) :=
      ⟨(by fun_prop : Continuous _).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ sq_nonneg _)).2
          (lt_top_iff_ne_top.mpr hu)⟩
    have hpt : ∀ y : E,
        ‖b‖ ^ 2 + 2 * ⟪b, d - y⟫ ≤ ‖y - (b + d)‖ ^ 2 := fun y ↦ by
      have hsplit : y - (b + d) = (y - d) - b := by abel
      have hinner_flip : ⟪y - d, b⟫ = -⟪b, d - y⟫ := by
        rw [real_inner_comm, ← neg_sub d y, inner_neg_right]
      rw [hsplit, norm_sub_sq_real, hinner_flip]
      nlinarith [sq_nonneg ‖y - d‖]
    have hsub_dy : Integrable (fun y : E ↦ d - y) (κ (r • u.2)) :=
      (integrable_const d).sub hy_int
    have hlin_term : Integrable (fun y : E ↦ 2 * ⟪b, d - y⟫) (κ (r • u.2)) :=
      ((innerSL ℝ b).integrable_comp hsub_dy).const_mul 2
    have hlin_int : Integrable (fun y : E ↦ ‖b‖ ^ 2 + 2 * ⟪b, d - y⟫) (κ (r • u.2)) :=
      (integrable_const (‖b‖ ^ 2)).add hlin_term
    have hint_le := integral_mono hlin_int hint_sq hpt
    have hlin_val : ∫ y : E, (‖b‖ ^ 2 + 2 * ⟪b, d - y⟫) ∂(κ (r • u.2)) =
        ‖b‖ ^ 2 + 2 * ⟪b, d - mκ u.2⟫ := by
      have hcomm_inner : ∫ a : E, ⟪b, d - a⟫ ∂(κ (r • u.2)) =
          ⟪b, ∫ a : E, (d - a) ∂(κ (r • u.2))⟫ :=
        (innerSL ℝ b).integral_comp_comm hsub_dy
      rw [integral_add (integrable_const (‖b‖ ^ 2)) hlin_term,
        integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
        hcomm_inner,
        integral_sub (integrable_const d) hy_int, integral_const, probReal_univ, one_smul]
    linarith
  have hu1_sq_int : Integrable (fun u : E × E ↦ ‖(τ / r) • u.1‖ ^ 2) μ₀ := by
    have h1 : Integrable (fun z : E ↦ ‖(τ / r) • z‖ ^ 2) (stdGaussian E) :=
      (memLp_two_iff_integrable_sq_norm
        ((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_smul (τ / r)).aestronglyMeasurable).1
        ((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_smul (τ / r))
    exact h1.comp_fst (stdGaussian E)
  have hu2_sq_int : Integrable (fun u : E × E ↦ ‖(τ ^ 2 / r) • u.2‖ ^ 2) μ₀ := by
    have h2 : Integrable (fun z : E ↦ ‖(τ ^ 2 / r) • z‖ ^ 2) (stdGaussian E) :=
      (memLp_two_iff_integrable_sq_norm
        ((IsGaussian.memLp_two_id
          (μ := stdGaussian E)).const_smul (τ ^ 2 / r)).aestronglyMeasurable).1
        ((IsGaussian.memLp_two_id (μ := stdGaussian E)).const_smul (τ ^ 2 / r))
    exact h2.comp_snd (stdGaussian E)
  have hmκ_diff_sq_int : Integrable (fun u : E × E ↦ ‖(τ ^ 2 / r) • u.2 - mκ u.2‖ ^ 2) μ₀ := by
    have haesm : AEStronglyMeasurable (fun u : E × E ↦ ‖(τ ^ 2 / r) • u.2 - mκ u.2‖ ^ 2) μ₀ :=
      (((by fun_prop : Continuous fun u : E × E ↦ (τ ^ 2 / r) • u.2).aestronglyMeasurable.sub
        (hmκ_meas.comp_measurable measurable_snd).aestronglyMeasurable).norm.pow 2)
    refine ((hG_int.add hu1_sq_int).const_mul 2).mono' haesm ?_
    filter_upwards [hmκ_bound] with u hu
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsplit : (τ ^ 2 / r) • u.2 - mκ u.2 =
        ((τ / r) • u.1 + (τ ^ 2 / r) • u.2 - mκ u.2) - (τ / r) • u.1 := by abel
    have htri : ‖(τ ^ 2 / r) • u.2 - mκ u.2‖ ≤
        ‖mκ u.2 - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ + ‖(τ / r) • u.1‖ := by
      rw [hsplit, norm_sub_rev (mκ u.2)]
      exact norm_sub_le _ _
    nlinarith [sq_nonneg (‖mκ u.2 - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)‖ - ‖(τ / r) • u.1‖),
      norm_nonneg (mκ u.2 - ((τ / r) • u.1 + (τ ^ 2 / r) • u.2)), norm_nonneg ((τ / r) • u.1),
      norm_nonneg ((τ ^ 2 / r) • u.2 - mκ u.2)]
  have hcross_int :
      Integrable (fun u : E × E ↦ 2 * ⟪(τ / r) • u.1, (τ ^ 2 / r) • u.2 - mκ u.2⟫) μ₀ := by
    have haesm : AEStronglyMeasurable
        (fun u : E × E ↦ 2 * ⟪(τ / r) • u.1, (τ ^ 2 / r) • u.2 - mκ u.2⟫) μ₀ :=
      (((by fun_prop : Continuous fun u : E × E ↦ (τ / r) • u.1).aestronglyMeasurable).inner
        (((by fun_prop : Continuous fun u : E × E ↦ (τ ^ 2 / r) • u.2).aestronglyMeasurable).sub
          (hmκ_meas.comp_measurable measurable_snd).aestronglyMeasurable)).const_mul 2
    refine (hu1_sq_int.add hmκ_diff_sq_int).mono' haesm (ae_of_all _ fun u ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos two_pos]
    have hcs : |⟪(τ / r) • u.1, (τ ^ 2 / r) • u.2 - mκ u.2⟫| ≤
        ‖(τ / r) • u.1‖ * ‖(τ ^ 2 / r) • u.2 - mκ u.2‖ := abs_real_inner_le_norm _ _
    nlinarith [sq_nonneg (‖(τ / r) • u.1‖ - ‖(τ ^ 2 / r) • u.2 - mκ u.2‖)]
  have hcross_zero :
      ∫ u : E × E, 2 * ⟪(τ / r) • u.1, (τ ^ 2 / r) • u.2 - mκ u.2⟫ ∂μ₀ = 0 := by
    rw [integral_prod_symm _ hcross_int]
    refine integral_eq_zero_of_ae (ae_of_all _ fun u₂ ↦ ?_)
    dsimp only [Pi.zero_apply]
    let v : E := (τ ^ 2 / r) • u₂ - mκ u₂
    have hrew : (fun u₁ : E ↦ 2 * ⟪(τ / r) • u₁, v⟫) =
        fun u₁ : E ↦ (2 * (τ / r)) * ⟪v, u₁⟫ := by
      ext u₁
      rw [real_inner_smul_left, real_inner_comm]
      ring
    have hcomm_inner : ∫ a : E, ⟪v, a⟫ ∂(stdGaussian E) =
        ⟪v, ∫ a : E, a ∂(stdGaussian E)⟫ :=
      (innerSL ℝ v).integral_comp_comm (IsGaussian.integrable_fun_id (μ := stdGaussian E))
    rw [hrew, integral_const_mul, hcomm_inner, integral_id_stdGaussian, inner_zero_right, mul_zero]
  have hu1_sq_val :
      ∫ u : E × E, ‖(τ / r) • u.1‖ ^ 2 ∂μ₀ = (τ ^ 2 / (τ ^ 2 + 1)) * p := by
    rw [integral_fun_fst (f := fun u₁ : E ↦ ‖(τ / r) • u₁‖ ^ 2), probReal_univ, one_smul]
    have hrew : (fun u₁ : E ↦ ‖(τ / r) • u₁‖ ^ 2) = fun u₁ : E ↦ (τ / r) ^ 2 * ‖u₁‖ ^ 2 := by
      ext u₁
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm0 : ∫ u₁ : E, ‖u₁‖ ^ 2 ∂(stdGaussian E) = p := by
      have hq := quadraticRisk_id p 0
      rw [quadraticRisk_apply, multivariateGaussian_zero_one] at hq
      simpa using hq
    rw [hrew, integral_const_mul, hnorm0, div_pow, hr_sq]
  have hsum_le :
      ∫ u : E × E,
          (‖(τ / r) • u.1‖ ^ 2 + 2 * ⟪(τ / r) • u.1, (τ ^ 2 / r) • u.2 - mκ u.2⟫) ∂μ₀ ≤
        ∫ u : E × E, G u ∂μ₀ :=
    integral_mono_ae (hu1_sq_int.add hcross_int) hG_int hG_lower
  rw [integral_add hu1_sq_int hcross_int, hu1_sq_val, hcross_zero, add_zero] at hsum_le
  rw [← ENNReal.ofReal_toReal htop, hG_toReal]
  exact ENNReal.ofReal_le_ofReal hsum_le

/-- The exact minimax risk of the `p`-dimensional Gaussian location family `N_p(\beta, I_p)`
under squared Euclidean loss equals `ENNReal.ofReal p`. -/
theorem minimaxRisk_gaussianLocation_eq (p : ℕ) :
    ProbabilityTheory.minimaxRisk (euclidSqLoss p) (gaussianLocationKernel p) =
      ENNReal.ofReal p := by
  apply le_antisymm
  · refine iInf₂_le_of_le ProbabilityTheory.Kernel.id inferInstance ?_
    refine iSup_le fun β ↦ ?_
    rw [ProbabilityTheory.Kernel.id_comp, gaussianLocationKernel_apply]
    simp only [euclidSqLoss_apply]
    have hq := quadraticRisk_id p β
    rw [quadraticRisk_apply] at hq
    simp only [id_eq] at hq
    rw [← hq, ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_sub_sq_multivariateGaussian_one p β) (ae_of_all _ fun _ ↦ sq_nonneg _)]
  · refine le_iInf₂ fun κ hκ ↦ ?_
    have hlim_real : Filter.Tendsto
        (fun n : ℕ ↦ (((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + 1)) * (p : ℝ))
        Filter.atTop (nhds (p : ℝ)) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ 2) Filter.atTop Filter.atTop :=
        (Filter.tendsto_pow_atTop two_ne_zero).comp
          (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
      have h2 : Filter.Tendsto (fun t : ℝ ↦ t / (t + 1)) Filter.atTop (nhds 1) := by
        have heq : ∀ᶠ t : ℝ in Filter.atTop, t / (t + 1) = 1 - 1 / (t + 1) := by
          filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with t ht
          have ht1 : t + 1 ≠ 0 := by linarith
          field_simp [ht1]
          ring
        rw [Filter.tendsto_congr' heq]
        have hinv : Filter.Tendsto (fun t : ℝ ↦ 1 / (t + 1)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            (Filter.tendsto_atTop_add_const_right Filter.atTop 1 Filter.tendsto_id)
        simpa using tendsto_const_nhds.sub hinv
      simpa using (h2.comp h1).mul_const (p : ℝ)
    have hlim_enn : Filter.Tendsto
        (fun n : ℕ ↦ ENNReal.ofReal ((((n : ℝ) + 1) ^ 2 / (((n : ℝ) + 1) ^ 2 + 1)) * (p : ℝ)))
        Filter.atTop (nhds (ENNReal.ofReal p)) :=
      ENNReal.tendsto_ofReal hlim_real
    refine le_of_tendsto' hlim_enn fun n ↦ ?_
    exact bayes_lower_bound_gaussianLocation p κ (by positivity : (0 : ℝ) < (n : ℝ) + 1)

/-- For any measurable estimator `\delta : \mathbb{R}^p \to \mathbb{R}^p` with integrable squared
error under `N_p(\beta, I_p)`, `IsMinimaxGaussianMean p \delta` holds if and only if its
worst-case expected squared error is at most
`minimaxRisk (euclidSqLoss p) (gaussianLocationKernel p)`. -/
theorem isMinimaxGaussianMean_iff_minimaxRisk (p : ℕ)
    {δ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hδ : Measurable δ)
    (hint : ∀ β, Integrable (fun y ↦ ‖δ y - β‖ ^ 2)
      (ProbabilityTheory.multivariateGaussian β (1 : Matrix (Fin p) (Fin p) ℝ))) :
    IsMinimaxGaussianMean p δ ↔
      (⨆ β, ∫⁻ y, euclidSqLoss p β y
        ∂((ProbabilityTheory.Kernel.deterministic δ hδ ∘ₖ gaussianLocationKernel p) β)) ≤
        ProbabilityTheory.minimaxRisk (euclidSqLoss p) (gaussianLocationKernel p) := by
  rw [isMinimaxGaussianMean_iff, minimaxRisk_gaussianLocation_eq, iSup_le_iff]
  refine ⟨fun ⟨_, hle⟩ β ↦ ?_, fun hle ↦ ⟨hint, fun β ↦ ?_⟩⟩
  · rw [ProbabilityTheory.Kernel.deterministic_comp_eq_map hδ,
      ProbabilityTheory.Kernel.map_apply _ hδ, gaussianLocationKernel_apply]
    simp only [euclidSqLoss_apply]
    have hmeas_loss :
        Measurable (fun y : EuclideanSpace ℝ (Fin p) ↦ ENNReal.ofReal (‖y - β‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_map hmeas_loss hδ,
      ← ofReal_integral_eq_lintegral_ofReal (hint β) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hle β)
  · have hβ := hle β
    rw [ProbabilityTheory.Kernel.deterministic_comp_eq_map hδ,
      ProbabilityTheory.Kernel.map_apply _ hδ, gaussianLocationKernel_apply] at hβ
    simp only [euclidSqLoss_apply] at hβ
    have hmeas_loss :
        Measurable (fun y : EuclideanSpace ℝ (Fin p) ↦ ENNReal.ofReal (‖y - β‖ ^ 2)) :=
      ENNReal.measurable_ofReal.comp (by fun_prop)
    rw [lintegral_map hmeas_loss hδ,
      ← ofReal_integral_eq_lintegral_ofReal (hint β) (ae_of_all _ fun _ ↦ sq_nonneg _)] at hβ
    exact (ENNReal.ofReal_le_ofReal_iff (Nat.cast_nonneg p)).1 hβ

end Papers.arxiv_2308_09339
