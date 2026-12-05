module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marat V. Burnashev, "On Stein's lemma in
   hypotheses testing in general non-asymptotic case", arXiv:2302.12684 (v1),
   https://arxiv.org/abs/2302.12684v1, DOI: https://doi.org/10.1007/s11203-022-09278-4. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12684.GaussianDiag
import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Gaussian Vector Hypothesis Testing Example

Formalization of Section 3, Example 2 (centered Gaussian vector detection `N(0, Iₙ)` vs
`N(0, Mₙ)` on `ℝⁿ`, equations `\eqref{deGaus3}`–`\eqref{Stein11h}`) of Burnashev (2022),
building on `Papers.arxiv_2302_12684.GaussianDiag`.

## Main declarations

* `Papers.arxiv_2302_12684.equivMeasures_stdGaussianVec_diagGaussianVec` and
  `Papers.arxiv_2302_12684.equivMeasures_stdGaussianVec_covGaussianVec`: Assumption **I** for
  diagonal and general positive-definite Gaussian covariance models.
* `Papers.arxiv_2302_12684.llr_stdGaussianVec_diagGaussianVec_ae`: Closed-form log-likelihood
  ratio `ln(dPₙ/dQₙ)(x) = (1 / 2) ∑ᵢ (ln λᵢ + (λᵢ⁻¹ - 1) xᵢ²)` (`\eqref{deGaus3}`).
* `Papers.arxiv_2302_12684.klDivergence_stdGaussianVec_covGaussianVec`: Closed-form relative
  entropy `D(Pₙ ‖ Qₙ) = (1 / 2) ∑ᵢ (ln λᵢ + λᵢ⁻¹ - 1)` (`\eqref{deGaus4}`).
* `Papers.arxiv_2302_12684.llrStdDev_sq_stdGaussianVec_covGaussianVec`: Closed-form LLR variance
  `r₁²(Pₙ, Qₙ) = (1 / 2) ∑ᵢ (λᵢ⁻¹ - 1)²` (`\eqref{deGaus4a}`).
* `Papers.arxiv_2302_12684.gaussian_stein_nonasymptotic_bounds`: Two-sided non-asymptotic bounds
  on `ln β(α)` under the eigenvalue regularity condition `\eqref{deGaus4b}` (`\eqref{Stein11h}`).
* `Papers.arxiv_2302_12684.gaussian_stein_nonasymptotic_example_nonvacuous`: Intended-domain
  joint satisfiability witness for a non-diagonal `2 × 2` positive-definite equicorrelation matrix.

## Source correspondence

* Section 3, Example 2 (–, `arXiv:2302.12684v1`):
  log-likelihood ratio, KL divergence `D(Pₙ ‖ Qₙ)`, centered second moment `r₁²(Pₙ, Qₙ)`, and
  two-sided non-asymptotic bounds on `ln β(α)`.

## Formalization Notes

None in this module.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2302_12684

section LlrKlAndVariance

/-- Standing equivalence and integrability assumption **I** holds for `stdGaussianVec n` and
`diagGaussianVec lam` whenever `∀ i, 0 < lam i`. -/
theorem equivMeasures_stdGaussianVec_diagGaussianVec {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    EquivMeasures (stdGaussianVec n) (diagGaussianVec lam) where
  isProbP := inferInstance
  isProbQ := inferInstance
  acPQ := InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
    0 0 Matrix.PosDef.one (Matrix.posDef_diagonal_iff.mpr hlam)
  acQP := InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
    0 0 (Matrix.posDef_diagonal_iff.mpr hlam) Matrix.PosDef.one
  integrableLLR := InformationTheory.integrable_llr_multivariateGaussian
    0 0 Matrix.PosDef.one (Matrix.posDef_diagonal_iff.mpr hlam)

/-- Standing equivalence and integrability assumption **I** holds for `stdGaussianVec n` and
`covGaussianVec M` whenever `M.PosDef`. -/
theorem equivMeasures_stdGaussianVec_covGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    EquivMeasures (stdGaussianVec n) (covGaussianVec M) where
  isProbP := inferInstance
  isProbQ := inferInstance
  acPQ := InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
    0 0 Matrix.PosDef.one hM
  acQP := InformationTheory.multivariateGaussian_absolutelyContinuous_multivariateGaussian
    0 0 hM Matrix.PosDef.one
  integrableLLR := InformationTheory.integrable_llr_multivariateGaussian
    0 0 Matrix.PosDef.one hM

/-- Closed-form log-likelihood ratio (`\eqref{deGaus3}`):
`ln(dPₙ/dQₙ)(x) = (1 / 2) ∑ᵢ (ln λᵢ + (λᵢ⁻¹ - 1) xᵢ²)` `Pₙ`-almost everywhere. -/
theorem llr_stdGaussianVec_diagGaussianVec_ae {n : ℕ} {lam : Fin n → ℝ} (hlam : ∀ i, 0 < lam i) :
    llr (stdGaussianVec n) (diagGaussianVec lam) =ᵐ[stdGaussianVec n]
      fun x ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (Real.log (lam i) + ((lam i)⁻¹ - 1) * (x i) ^ 2) := by
  have hdiag : (Matrix.diagonal lam).PosDef := Matrix.posDef_diagonal_iff.mpr hlam
  have hae := InformationTheory.llr_multivariateGaussian_ae 0 0 Matrix.PosDef.one hdiag
  filter_upwards [hae] with x hx
  rw [stdGaussianVec_def, diagGaussianVec_def, hx]
  have hdet : Real.log ((Matrix.diagonal lam).det / (1 : Matrix (Fin n) (Fin n) ℝ).det) =
      ∑ i : Fin n, Real.log (lam i) := by
    rw [Matrix.det_diagonal, Matrix.det_one, div_one,
      Real.log_prod (fun i _ ↦ (hlam i).ne')]
  let u_lam : (Fin n → ℝ)ˣ :=
    { val := lam
      inv := fun i ↦ (lam i)⁻¹
      val_inv := by ext i; exact mul_inv_cancel₀ (hlam i).ne'
      inv_val := by ext i; exact inv_mul_cancel₀ (hlam i).ne' }
  have hinv_lam : Ring.inverse lam = fun i ↦ (lam i)⁻¹ := by
    change Ring.inverse (u_lam : Fin n → ℝ) = ↑u_lam⁻¹
    exact Ring.inverse_unit u_lam
  rw [sub_zero, inv_one, toEuclideanLin_one_apply, Matrix.inv_diagonal, hinv_lam, hdet]
  have hinner1 : ⟪x, x⟫_ℝ = ∑ i : Fin n, (x i) ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [sq]
  have hinner2 :
      ⟪x, (Matrix.diagonal fun i ↦ (lam i)⁻¹).toEuclideanLin x⟫_ℝ =
        ∑ i : Fin n, (lam i)⁻¹ * (x i) ^ 2 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, sq]
    ring
  rw [hinner1, hinner2, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin n, (Real.log (lam i) - (x i) ^ 2 + (lam i)⁻¹ * (x i) ^ 2) =
      ∑ i : Fin n, (Real.log (lam i) + ((lam i)⁻¹ - 1) * (x i) ^ 2) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Closed-form Kullback--Leibler divergence (`\eqref{deGaus4}`) in diagonal form:
`D(Pₙ ‖ Qₙ) = (1 / 2) ∑ᵢ (ln λᵢ + λᵢ⁻¹ - 1)`. -/
theorem klDivergence_stdGaussianVec_diagGaussianVec {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    klDivergence (stdGaussianVec n) (diagGaussianVec lam) =
      (1 / 2 : ℝ) * ∑ i : Fin n, (Real.log (lam i) + (lam i)⁻¹ - 1) := by
  have hdiag : (Matrix.diagonal lam).PosDef := Matrix.posDef_diagonal_iff.mpr hlam
  rw [klDivergence_def, stdGaussianVec_def, diagGaussianVec_def,
    InformationTheory.toReal_klDiv_multivariateGaussian_same_mean 0 Matrix.PosDef.one hdiag]
  have hdet : Real.log ((Matrix.diagonal lam).det / (1 : Matrix (Fin n) (Fin n) ℝ).det) =
      ∑ i : Fin n, Real.log (lam i) := by
    rw [Matrix.det_diagonal, Matrix.det_one, div_one,
      Real.log_prod (fun i _ ↦ (hlam i).ne')]
  let u_lam : (Fin n → ℝ)ˣ :=
    { val := lam
      inv := fun i ↦ (lam i)⁻¹
      val_inv := by ext i; exact mul_inv_cancel₀ (hlam i).ne'
      inv_val := by ext i; exact inv_mul_cancel₀ (hlam i).ne' }
  have hinv_lam : Ring.inverse lam = fun i ↦ (lam i)⁻¹ := by
    change Ring.inverse (u_lam : Fin n → ℝ) = ↑u_lam⁻¹
    exact Ring.inverse_unit u_lam
  have htr : ((Matrix.diagonal lam)⁻¹ * (1 : Matrix (Fin n) (Fin n) ℝ)).trace =
      ∑ i : Fin n, (lam i)⁻¹ := by
    rw [mul_one, Matrix.inv_diagonal, hinv_lam, Matrix.trace_diagonal]
  have hcard : (Fintype.card (Fin n) : ℝ) = ∑ _ : Fin n, (1 : ℝ) := by simp
  rw [hdet, htr, hcard, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hsum : ∑ i : Fin n, (Real.log (lam i) - 1 + (lam i)⁻¹) =
      ∑ i : Fin n, (Real.log (lam i) + (lam i)⁻¹ - 1) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  ring

/-- Closed-form Kullback--Leibler divergence (`\eqref{deGaus4}`) for covariance matrix `M`:
`D(Pₙ ‖ Qₙ) = (1 / 2) ∑ᵢ (ln λᵢ + λᵢ⁻¹ - 1)` in terms of the eigenvalues `λᵢ` of `M`. -/
theorem klDivergence_stdGaussianVec_covGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    klDivergence (stdGaussianVec n) (covGaussianVec M) =
      (1 / 2 : ℝ) *
        ∑ i : Fin n, (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1) := by
  rw [klDivergence_covGaussianVec_eq_diagGaussianVec hM]
  exact klDivergence_stdGaussianVec_diagGaussianVec (eigenCovValues_pos hM)

private lemma integrable_pow_gaussianReal (m : ℝ) (v : ℝ≥0) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k) (gaussianReal m v) := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hmem := memLp_id_gaussianReal' (μ := m) (v := v) k (by simp)
    have hint := hmem.integrable_norm_rpow (Nat.cast_ne_zero.mpr hk) (by simp)
    rw [← integrable_norm_iff (by fun_prop)]
    refine hint.congr (.of_forall fun x ↦ ?_)
    simp [Real.norm_eq_abs, Real.rpow_natCast]

private lemma integrable_sq_sub_one_gaussianReal :
    Integrable (fun t : ℝ ↦ t ^ 2 - 1) (gaussianReal 0 1) :=
  (integrable_pow_gaussianReal 0 1 2).sub (integrable_const 1)

private lemma integrable_sq_sub_one_sq_gaussianReal :
    Integrable (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) (gaussianReal 0 1) := by
  have hexp : (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 := by
    ext t
    ring
  rw [hexp]
  exact ((integrable_pow_gaussianReal 0 1 4).sub
    ((integrable_pow_gaussianReal 0 1 2).const_mul 2)).add (integrable_const 1)

private lemma integral_sq_sub_one_gaussianReal :
    ∫ t : ℝ, (t ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  rw [integral_sub (integrable_pow_gaussianReal 0 1 2) (integrable_const 1),
    TauCeti.Probability.integral_sq_gaussianReal 0 1, integral_const, probReal_univ, one_smul]
  norm_num

private lemma integral_sq_sub_one_sq_gaussianReal :
    ∫ t : ℝ, (t ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have hexp : (fun t : ℝ ↦ (t ^ 2 - 1) ^ 2) = fun t ↦ (t ^ 4 - 2 * t ^ 2) + 1 := by
    ext t
    ring
  have h4 : ∫ t : ℝ, t ^ 4 ∂gaussianReal 0 1 = 3 := by
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  rw [hexp,
    integral_add (f := fun t : ℝ ↦ t ^ 4 - 2 * t ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ))
      ((integrable_pow_gaussianReal 0 1 4).sub
        ((integrable_pow_gaussianReal 0 1 2).const_mul 2)) (integrable_const 1),
    integral_sub (integrable_pow_gaussianReal 0 1 4)
      ((integrable_pow_gaussianReal 0 1 2).const_mul 2),
    integral_const_mul, h4, TauCeti.Probability.integral_sq_gaussianReal 0 1,
    integral_const, probReal_univ, one_smul]
  norm_num

private lemma integrable_finset_sum_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private lemma integral_finset_sum_pi {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h1 : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    have h2 : Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ :=
      integrable_finset_sum_pi s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    rw [integral_add h1 h2, ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_pi_sum_sq_sub_one_sq {n : ℕ} (c : Fin n → ℝ) :
    ∫ ω : Fin n → ℝ, (∑ i : Fin n, c i * ((ω i) ^ 2 - 1)) ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      2 * ∑ i : Fin n, (c i) ^ 2 := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let g : Fin n → ℝ → ℝ := fun i t ↦ c i * (t ^ 2 - 1)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    dsimp [g]
    fun_prop
  have hg_int : ∀ i, Integrable (g i) (gaussianReal 0 1) :=
    fun i ↦ integrable_sq_sub_one_gaussianReal.const_mul (c i)
  have hg_sq_int : ∀ i, Integrable (fun t ↦ (g i t) ^ 2) (gaussianReal 0 1) := by
    intro i
    have hpt : (fun t ↦ (g i t) ^ 2) = fun t ↦ (c i) ^ 2 * (t ^ 2 - 1) ^ 2 := by
      ext t
      dsimp [g]
      ring
    rw [hpt]
    exact integrable_sq_sub_one_sq_gaussianReal.const_mul ((c i) ^ 2)
  have hg_memLp : ∀ i, MemLp (g i) 2 (gaussianReal 0 1) := by
    intro i
    rw [memLp_two_iff_integrable_sq (hg_meas i).aestronglyMeasurable]
    exact hg_sq_int i
  have hcomp_memLp : ∀ i, MemLp (fun ω : Fin n → ℝ ↦ g i (ω i)) 2 μ :=
    fun i ↦ (hg_memLp i).comp_measurePreserving (measurePreserving_eval _ i)
  have hprod_int : ∀ i j : Fin n, Integrable (fun ω : Fin n → ℝ ↦ g i (ω i) * g j (ω j)) μ :=
    fun i j ↦ (hcomp_memLp i).integrable_mul (hcomp_memLp j)
  have hexp :
      (fun ω : Fin n → ℝ ↦ (∑ i : Fin n, c i * ((ω i) ^ 2 - 1)) ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, g i (ω i) * g j (ω j) := by
    ext ω
    simp [g, sq, Finset.sum_mul_sum]
  have hindep_coord : iIndepFun (fun (i : Fin n) (ω : Fin n → ℝ) ↦ ω i) μ :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hdiag : ∀ i : Fin n, ∫ ω : Fin n → ℝ, g i (ω i) * g i (ω i) ∂μ = 2 * (c i) ^ 2 := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) μ (gaussianReal 0 1) :=
      measurePreserving_eval _ i
    have h1d_map :
        ∫ t : ℝ, (g i t) ^ 2 ∂(μ.map (Function.eval i)) =
          ∫ ω : Fin n → ℝ, (g i (ω i)) ^ 2 ∂μ :=
      integral_map (measurable_pi_apply i).aemeasurable
        ((hg_meas i).pow_const 2).aestronglyMeasurable
    have hcomp : ∫ ω : Fin n → ℝ, (g i (ω i)) ^ 2 ∂μ = ∫ t : ℝ, (g i t) ^ 2 ∂gaussianReal 0 1 := by
      rw [← h1d_map, hmp.map_eq]
    have h1d : ∫ t : ℝ, (g i t) ^ 2 ∂gaussianReal 0 1 = 2 * (c i) ^ 2 := by
      have hpt : (fun t ↦ (g i t) ^ 2) = fun t ↦ (c i) ^ 2 * (t ^ 2 - 1) ^ 2 := by
        ext t
        dsimp [g]
        ring
      rw [hpt, integral_const_mul, integral_sq_sub_one_sq_gaussianReal]
      ring
    simpa [sq] using hcomp.trans h1d
  have hoff : ∀ i j : Fin n, i ≠ j → ∫ ω : Fin n → ℝ, g i (ω i) * g j (ω j) ∂μ = 0 := by
    intro i j hij
    have hind : IndepFun (fun ω : Fin n → ℝ ↦ g i (ω i)) (fun ω : Fin n → ℝ ↦ g j (ω j)) μ :=
      (hindep_coord.indepFun hij).comp (hg_meas i) (hg_meas j)
    have h1 : Integrable (fun ω : Fin n → ℝ ↦ g i (ω i)) μ :=
      ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i).integrable_comp
        (hg_meas i).aestronglyMeasurable).mpr (hg_int i)
    have h2 : Integrable (fun ω : Fin n → ℝ ↦ g j (ω j)) μ :=
      ((measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).integrable_comp
        (hg_meas j).aestronglyMeasurable).mpr (hg_int j)
    rw [ProbabilityTheory.IndepFun.integral_fun_mul_eq_mul_integral hind
      h1.aestronglyMeasurable h2.aestronglyMeasurable]
    have hi0 : ∫ ω : Fin n → ℝ, g i (ω i) ∂μ = 0 := by
      have hmp : MeasurePreserving (Function.eval i) μ (gaussianReal 0 1) :=
        measurePreserving_eval _ i
      have h1d_map :
          ∫ t : ℝ, g i t ∂(μ.map (Function.eval i)) = ∫ ω : Fin n → ℝ, g i (ω i) ∂μ :=
        integral_map (measurable_pi_apply i).aemeasurable (hg_meas i).aestronglyMeasurable
      rw [← h1d_map, hmp.map_eq]
      dsimp [g]
      rw [integral_const_mul, integral_sq_sub_one_gaussianReal, mul_zero]
    rw [hi0, zero_mul]
  change ∫ ω : Fin n → ℝ, (∑ i : Fin n, c i * ((ω i) ^ 2 - 1)) ^ 2 ∂μ = 2 * ∑ i : Fin n, (c i) ^ 2
  rw [hexp, integral_finset_sum_pi Finset.univ fun i _ ↦
    integrable_finset_sum_pi Finset.univ fun j _ ↦ hprod_int i j]
  have hinner_sum :
      (∑ i : Fin n, ∫ ω : Fin n → ℝ, ∑ j : Fin n, g i (ω i) * g j (ω j) ∂μ) =
        ∑ i : Fin n, 2 * (c i) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finset_sum_pi Finset.univ fun j _ ↦ hprod_int i j,
      Finset.sum_eq_single i (fun j _ hji ↦ hoff i j hji.symm)
        (fun hi ↦ (hi (Finset.mem_univ i)).elim),
      hdiag i]
  rw [hinner_sum, ← Finset.mul_sum]

private lemma integrable_pi_sum_sq_sub_one_sq {n : ℕ} (c : Fin n → ℝ) :
    Integrable (fun ω : Fin n → ℝ ↦ (∑ i : Fin n, c i * ((ω i) ^ 2 - 1)) ^ 2)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let μ : Measure (Fin n → ℝ) := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let g : Fin n → ℝ → ℝ := fun i t ↦ c i * (t ^ 2 - 1)
  have hg_meas : ∀ i, Measurable (g i) := fun i ↦ by
    dsimp [g]
    fun_prop
  have hg_sq_int : ∀ i, Integrable (fun t ↦ (g i t) ^ 2) (gaussianReal 0 1) := by
    intro i
    have hpt : (fun t ↦ (g i t) ^ 2) = fun t ↦ (c i) ^ 2 * (t ^ 2 - 1) ^ 2 := by
      ext t
      dsimp [g]
      ring
    rw [hpt]
    exact integrable_sq_sub_one_sq_gaussianReal.const_mul ((c i) ^ 2)
  have hg_memLp : ∀ i, MemLp (g i) 2 (gaussianReal 0 1) := by
    intro i
    rw [memLp_two_iff_integrable_sq (hg_meas i).aestronglyMeasurable]
    exact hg_sq_int i
  have hcomp_memLp : ∀ i, MemLp (fun ω : Fin n → ℝ ↦ g i (ω i)) 2 μ :=
    fun i ↦ (hg_memLp i).comp_measurePreserving (measurePreserving_eval _ i)
  have hexp :
      (fun ω : Fin n → ℝ ↦ (∑ i : Fin n, c i * ((ω i) ^ 2 - 1)) ^ 2) =
        fun ω ↦ ∑ i : Fin n, ∑ j : Fin n, g i (ω i) * g j (ω j) := by
    ext ω
    simp [g, sq, Finset.sum_mul_sum]
  change Integrable (fun ω : Fin n → ℝ ↦ (∑ i : Fin n, c i * ((ω i) ^ 2 - 1)) ^ 2) μ
  rw [hexp]
  refine integrable_finset_sum_pi Finset.univ fun i _ ↦ ?_
  refine integrable_finset_sum_pi Finset.univ fun j _ ↦ ?_
  exact (hcomp_memLp i).integrable_mul (hcomp_memLp j)

/-- Square-integrability of the log-likelihood ratio under `stdGaussianVec n` vs
`diagGaussianVec lam`. -/
theorem integrable_llr_sq_stdGaussianVec_diagGaussianVec {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    Integrable (fun x ↦ (llr (stdGaussianVec n) (diagGaussianVec lam) x) ^ 2)
      (stdGaussianVec n) := by
  let P := stdGaussianVec n
  let Q := diagGaussianVec lam
  have heq : EquivMeasures P Q := equivMeasures_stdGaussianVec_diagGaussianVec hlam
  let c : Fin n → ℝ := fun i ↦ (lam i)⁻¹ - 1
  have hdiff_ae :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ klDivergence P Q - llr P Q x) =ᵐ[P]
        fun x ↦ -(1 / 2 : ℝ) * ∑ i : Fin n, c i * ((x i) ^ 2 - 1) := by
    filter_upwards [llr_stdGaussianVec_diagGaussianVec_ae hlam] with x hx
    rw [klDivergence_stdGaussianVec_diagGaussianVec hlam, hx]
    dsimp [c]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum :
        ∑ i : Fin n,
            ((Real.log (lam i) + (lam i)⁻¹ - 1) -
              (Real.log (lam i) + ((lam i)⁻¹ - 1) * (x i) ^ 2)) =
          -∑ i : Fin n, ((lam i)⁻¹ - 1) * ((x i) ^ 2 - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    ring
  have hcent_int : Integrable (fun x ↦ (klDivergence P Q - llr P Q x) ^ 2) P := by
    have hsq_ae :
        (fun x : EuclideanSpace ℝ (Fin n) ↦ (klDivergence P Q - llr P Q x) ^ 2) =ᵐ[P]
          fun x ↦ (1 / 4 : ℝ) * (∑ i : Fin n, c i * ((x i) ^ 2 - 1)) ^ 2 := by
      filter_upwards [hdiff_ae] with x hx
      rw [hx]
      ring
    rw [integrable_congr hsq_ae]
    change Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (1 / 4 : ℝ) * (∑ i : Fin n, c i * ((x i) ^ 2 - 1)) ^ 2) (stdGaussianVec n)
    rw [stdGaussianVec_def, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
    have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
      fun_prop
    have hmeas_fn :
        Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
          (1 / 4 : ℝ) * (∑ i : Fin n, c i * ((x i) ^ 2 - 1)) ^ 2) := by
      fun_prop
    rw [integrable_map_measure hmeas_fn.aestronglyMeasurable hmeas_toLp.aemeasurable]
    simp only [PiLp.zero_apply]
    exact (integrable_pi_sum_sq_sub_one_sq c).const_mul (1 / 4 : ℝ)
  have hexp :
      (fun x ↦ (llr P Q x) ^ 2) =
        fun x ↦ ((klDivergence P Q - llr P Q x) ^ 2 + 2 * klDivergence P Q * llr P Q x) -
          (klDivergence P Q) ^ 2 := by
    ext x
    ring
  rw [hexp]
  exact (hcent_int.add (heq.integrableLLR.const_mul (2 * klDivergence P Q))).sub
    (integrable_const ((klDivergence P Q) ^ 2))

/-- Square-integrability of the log-likelihood ratio under `stdGaussianVec n` vs
`covGaussianVec M`. -/
theorem integrable_llr_sq_stdGaussianVec_covGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    Integrable (fun x ↦ (llr (stdGaussianVec n) (covGaussianVec M) x) ^ 2)
      (stdGaussianVec n) := by
  have hint_diag :
      Integrable (fun y ↦ (llr (stdGaussianVec n) (diagGaussianVec (eigenCovValues hM)) y) ^ 2)
        ((stdGaussianVec n).map (eigenRotationEquiv hM)) := by
    rw [map_eigenRotationEquiv_stdGaussianVec hM]
    exact integrable_llr_sq_stdGaussianVec_diagGaussianVec (eigenCovValues_pos hM)
  have hmeas_sq :
      Measurable (fun y ↦
        (llr (stdGaussianVec n) (diagGaussianVec (eigenCovValues hM)) y) ^ 2) :=
    (measurable_llr _ _).pow_const 2
  have hcomp :=
    (integrable_map_measure hmeas_sq.aestronglyMeasurable
      (measurable_eigenRotationEquiv hM).aemeasurable).mp hint_diag
  refine hcomp.congr ?_
  filter_upwards [llr_diagGaussianVec_comp_eigenRotationEquiv_ae hM] with x hx
  simp [hx]

/-- Closed-form variance `r₁²(Pₙ, Qₙ)` (`\eqref{deGaus4a}`) in diagonal form:
`r₁²(Pₙ, Qₙ) = (1 / 2) ∑ᵢ (λᵢ⁻¹ - 1)²`. -/
theorem llrStdDev_sq_stdGaussianVec_diagGaussianVec {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) :
    (llrStdDev (stdGaussianVec n) (diagGaussianVec lam)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ((lam i)⁻¹ - 1) ^ 2 := by
  let P := stdGaussianVec n
  let Q := diagGaussianVec lam
  have heq : EquivMeasures P Q := equivMeasures_stdGaussianVec_diagGaussianVec hlam
  have hsq : Integrable (fun x ↦ (llr P Q x) ^ 2) P :=
    integrable_llr_sq_stdGaussianVec_diagGaussianVec hlam
  let c : Fin n → ℝ := fun i ↦ (lam i)⁻¹ - 1
  have hsq_ae :
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (klDivergence P Q - llr P Q x) ^ 2) =ᵐ[P]
        fun x ↦ (1 / 4 : ℝ) * (∑ i : Fin n, c i * ((x i) ^ 2 - 1)) ^ 2 := by
    filter_upwards [llr_stdGaussianVec_diagGaussianVec_ae hlam] with x hx
    rw [klDivergence_stdGaussianVec_diagGaussianVec hlam, hx]
    dsimp [c]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    have hsum :
        ∑ i : Fin n,
            ((Real.log (lam i) + (lam i)⁻¹ - 1) -
              (Real.log (lam i) + ((lam i)⁻¹ - 1) * (x i) ^ 2)) =
          -∑ i : Fin n, ((lam i)⁻¹ - 1) * ((x i) ^ 2 - 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    rw [hsum]
    ring
  rw [llrStdDev_sq P Q heq hsq, integral_congr_ae hsq_ae]
  change ∫ x : EuclideanSpace ℝ (Fin n),
      (1 / 4 : ℝ) * (∑ i : Fin n, c i * ((x i) ^ 2 - 1)) ^ 2 ∂(stdGaussianVec n) =
    (1 / 2 : ℝ) * ∑ i : Fin n, (c i) ^ 2
  rw [stdGaussianVec_def, TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0]
  have hmeas_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) := by
    fun_prop
  have hmeas_fn :
      Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦
        (1 / 4 : ℝ) * (∑ i : Fin n, c i * ((x i) ^ 2 - 1)) ^ 2) := by
    fun_prop
  rw [integral_map hmeas_toLp.aemeasurable hmeas_fn.aestronglyMeasurable]
  simp only [PiLp.zero_apply]
  rw [integral_const_mul, integral_pi_sum_sq_sub_one_sq c]
  ring

/-- Closed-form variance `r₁²(Pₙ, Qₙ)` (`\eqref{deGaus4a}`) for covariance matrix `M`:
`r₁²(Pₙ, Qₙ) = (1 / 2) ∑ᵢ (λᵢ⁻¹ - 1)²` in terms of the eigenvalues `λᵢ` of `M`. -/
theorem llrStdDev_sq_stdGaussianVec_covGaussianVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) :
    (llrStdDev (stdGaussianVec n) (covGaussianVec M)) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin n, ((eigenCovValues hM i)⁻¹ - 1) ^ 2 := by
  rw [llrStdDev_covGaussianVec_eq_diagGaussianVec hM]
  exact llrStdDev_sq_stdGaussianVec_diagGaussianVec (eigenCovValues_pos hM)

end LlrKlAndVariance

section ConvergenceRateBounds

/-- Under the eigenvalue regularity condition (`\eqref{deGaus4b}`), `r₁(Pₙ, Qₙ) ≤ C √(D(Pₙ ‖ Qₙ))`
in diagonal form. -/
theorem llrStdDev_le_const_mul_sqrt_klDivergence_diag {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∑ i : Fin n, ((lam i)⁻¹ - 1) ^ 2 ≤
      C ^ 2 * ∑ i : Fin n, (Real.log (lam i) + (lam i)⁻¹ - 1)) :
    llrStdDev (stdGaussianVec n) (diagGaussianVec lam) ≤
      C * Real.sqrt (klDivergence (stdGaussianVec n) (diagGaussianVec lam)) := by
  have hsq_le :
      (llrStdDev (stdGaussianVec n) (diagGaussianVec lam)) ^ 2 ≤
        C ^ 2 * klDivergence (stdGaussianVec n) (diagGaussianVec lam) := by
    rw [llrStdDev_sq_stdGaussianVec_diagGaussianVec hlam,
      klDivergence_stdGaussianVec_diagGaussianVec hlam]
    linarith
  calc
    llrStdDev (stdGaussianVec n) (diagGaussianVec lam)
        = Real.sqrt ((llrStdDev (stdGaussianVec n) (diagGaussianVec lam)) ^ 2) :=
          (Real.sqrt_sq (llrStdDev_nonneg _ _)).symm
    _ ≤ Real.sqrt (C ^ 2 * klDivergence (stdGaussianVec n) (diagGaussianVec lam)) :=
          Real.sqrt_le_sqrt hsq_le
    _ = C * Real.sqrt (klDivergence (stdGaussianVec n) (diagGaussianVec lam)) := by
          rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC]

/-- Under the eigenvalue regularity condition (`\eqref{deGaus4b}`), `r₁(Pₙ, Qₙ) ≤ C √(D(Pₙ ‖ Qₙ))`
for covariance matrix `M`. -/
theorem llrStdDev_le_const_mul_sqrt_klDivergence {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {C : ℝ} (hC : 0 ≤ C)
    (hcond : ∑ i : Fin n, ((eigenCovValues hM i)⁻¹ - 1) ^ 2 ≤
      C ^ 2 * ∑ i : Fin n, (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1)) :
    llrStdDev (stdGaussianVec n) (covGaussianVec M) ≤
      C * Real.sqrt (klDivergence (stdGaussianVec n) (covGaussianVec M)) := by
  rw [llrStdDev_covGaussianVec_eq_diagGaussianVec hM,
    klDivergence_covGaussianVec_eq_diagGaussianVec hM]
  exact llrStdDev_le_const_mul_sqrt_klDivergence_diag (eigenCovValues_pos hM) hC hcond

/-- Non-asymptotic two-sided bounds (`\eqref{Stein11h}`) in diagonal form: for `0 < α < 1`,
`-(D(Pₙ ‖ Qₙ) + 1) / (1 - α) ≤ ln β(α) ≤ -D(Pₙ ‖ Qₙ) + C α^(-1/2) √(D(Pₙ ‖ Qₙ))`. -/
theorem gaussian_stein_nonasymptotic_bounds_diag {n : ℕ} {lam : Fin n → ℝ}
    (hlam : ∀ i, 0 < lam i) {C : ℝ} (hC : 0 < C)
    (hcond : ∑ i : Fin n, ((lam i)⁻¹ - 1) ^ 2 ≤
      C ^ 2 * ∑ i : Fin n, (Real.log (lam i) + (lam i)⁻¹ - 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence (stdGaussianVec n) (diagGaussianVec lam) + 1) / (1 - α) ≤
        Real.log (minTypeIIError (stdGaussianVec n) (diagGaussianVec lam) α) ∧
      Real.log (minTypeIIError (stdGaussianVec n) (diagGaussianVec lam) α) ≤
        -klDivergence (stdGaussianVec n) (diagGaussianVec lam) +
          C * α ^ (-(1 : ℝ) / 2) *
            Real.sqrt (klDivergence (stdGaussianVec n) (diagGaussianVec lam)) := by
  let P := stdGaussianVec n
  let Q := diagGaussianVec lam
  have heq : EquivMeasures P Q := equivMeasures_stdGaussianVec_diagGaussianVec hlam
  have hsq : Integrable (fun x ↦ (llr P Q x) ^ 2) P :=
    integrable_llr_sq_stdGaussianVec_diagGaussianVec hlam
  obtain ⟨hlow, hup⟩ := stein_nonasymptotic_chebyshev_bounds P Q heq hsq hα0 hα1
  have h1m : 0 < 1 - α := sub_pos.mpr hα1
  have hbin : Real.binEntropy α ≤ 1 := binEntropy_le_one α
  have hr_le : llrStdDev P Q ≤ C * Real.sqrt (klDivergence P Q) :=
    llrStdDev_le_const_mul_sqrt_klDivergence_diag hlam (le_of_lt hC) hcond
  have hα_nonneg : 0 ≤ α ^ (-(1 : ℝ) / 2) := Real.rpow_nonneg (le_of_lt hα0) _
  refine ⟨?_, ?_⟩
  · calc
      -(klDivergence P Q + 1) / (1 - α)
          ≤ -(klDivergence P Q + Real.binEntropy α) / (1 - α) := by
            exact div_le_div_of_nonneg_right (by linarith) (le_of_lt h1m)
      _ ≤ Real.log (minTypeIIError P Q α) := hlow
  · calc
      Real.log (minTypeIIError P Q α)
          ≤ -klDivergence P Q + α ^ (-(1 : ℝ) / 2) * llrStdDev P Q := hup
      _ ≤ -klDivergence P Q + α ^ (-(1 : ℝ) / 2) * (C * Real.sqrt (klDivergence P Q)) := by
            gcongr
      _ = -klDivergence P Q + C * α ^ (-(1 : ℝ) / 2) * Real.sqrt (klDivergence P Q) := by
            ring

/-- Non-asymptotic two-sided bounds (`\eqref{Stein11h}`) for general positive-definite covariance
matrix `M`: for `0 < α < 1`,
`-(D(Pₙ ‖ Qₙ) + 1) / (1 - α) ≤ ln β(α) ≤ -D(Pₙ ‖ Qₙ) + C α^(-1/2) √(D(Pₙ ‖ Qₙ))`. -/
theorem gaussian_stein_nonasymptotic_bounds {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.PosDef) {C : ℝ} (hC : 0 < C)
    (hcond : ∑ i : Fin n, ((eigenCovValues hM i)⁻¹ - 1) ^ 2 ≤
      C ^ 2 * ∑ i : Fin n, (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1))
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    -(klDivergence (stdGaussianVec n) (covGaussianVec M) + 1) / (1 - α) ≤
        Real.log (minTypeIIError (stdGaussianVec n) (covGaussianVec M) α) ∧
      Real.log (minTypeIIError (stdGaussianVec n) (covGaussianVec M) α) ≤
        -klDivergence (stdGaussianVec n) (covGaussianVec M) +
          C * α ^ (-(1 : ℝ) / 2) *
            Real.sqrt (klDivergence (stdGaussianVec n) (covGaussianVec M)) := by
  rw [minTypeIIError_covGaussianVec_eq_diagGaussianVec hM α,
    klDivergence_covGaussianVec_eq_diagGaussianVec hM]
  exact gaussian_stein_nonasymptotic_bounds_diag (eigenCovValues_pos hM) hC hcond hα0 hα1

/-- Intended-domain joint satisfiability witness for `gaussian_stein_nonasymptotic_bounds` using
the non-diagonal `2 × 2` positive-definite equicorrelation covariance matrix
`M = Matrix.equicorr (Fin 2) (1 / 2)` at level `α = 1 / 2`. -/
theorem gaussian_stein_nonasymptotic_example_nonvacuous :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.equicorr (Fin 2) (1 / 2)
    M ≠ 1 ∧
      ∃ hM : M.PosDef,
        0 < klDivergence (stdGaussianVec 2) (covGaussianVec M) ∧
          ∃ C : ℝ, 0 < C ∧
            ∑ i : Fin 2, ((eigenCovValues hM i)⁻¹ - 1) ^ 2 ≤
              C ^ 2 * ∑ i : Fin 2,
                (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1) ∧
            -(klDivergence (stdGaussianVec 2) (covGaussianVec M) + 1) / (1 - 1 / 2) ≤
                Real.log (minTypeIIError (stdGaussianVec 2) (covGaussianVec M) (1 / 2)) ∧
              Real.log (minTypeIIError (stdGaussianVec 2) (covGaussianVec M) (1 / 2)) ≤
                -klDivergence (stdGaussianVec 2) (covGaussianVec M) +
                  C * (1 / 2 : ℝ) ^ (-(1 : ℝ) / 2) *
                    Real.sqrt (klDivergence (stdGaussianVec 2) (covGaussianVec M)) := by
  dsimp only
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.equicorr (Fin 2) (1 / 2)
  have hne : M ≠ 1 := by
    intro h
    have h01 := congr_fun (congr_fun h 0) 1
    simp [M, Matrix.equicorr_apply] at h01
  have hM : M.PosDef :=
    Matrix.posDef_equicorr_of_mem_Ioo (by simp) ⟨by norm_num, by norm_num⟩
  have hkl_val :
      klDivergence (stdGaussianVec 2) (covGaussianVec M) =
        2⁻¹ * Real.log (1 - (1 / 2 : ℝ) ^ 2) + (1 / 2 : ℝ) ^ 2 / (1 - (1 / 2 : ℝ) ^ 2) := by
    rw [klDivergence_def, stdGaussianVec_def, covGaussianVec_def]
    exact InformationTheory.toReal_klDiv_multivariateGaussian_one_equicorr_fin_two
      ⟨by norm_num, by norm_num⟩
  have hlog_bd : -(1 / 3 : ℝ) ≤ Real.log (3 / 4 : ℝ) := by
    have hle : Real.log (4 / 3 : ℝ) ≤ 4 / 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have hinv : Real.log (3 / 4 : ℝ) = -Real.log (4 / 3 : ℝ) := by
      rw [← Real.log_inv, inv_div]
    linarith
  have hkl_pos : 0 < klDivergence (stdGaussianVec 2) (covGaussianVec M) := by
    rw [hkl_val]
    norm_num
    linarith
  have hsum_pos :
      0 < ∑ i : Fin 2, (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1) := by
    have hkl_eig := klDivergence_stdGaussianVec_covGaussianVec hM
    linarith
  let q : ℝ :=
    (∑ i : Fin 2, ((eigenCovValues hM i)⁻¹ - 1) ^ 2) /
      (∑ i : Fin 2, (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1))
  have hq_nonneg : 0 ≤ q :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (le_of_lt hsum_pos)
  let C : ℝ := Real.sqrt q + 1
  have hC : 0 < C := by positivity
  have hcond :
      ∑ i : Fin 2, ((eigenCovValues hM i)⁻¹ - 1) ^ 2 ≤
        C ^ 2 * ∑ i : Fin 2, (Real.log (eigenCovValues hM i) + (eigenCovValues hM i)⁻¹ - 1) := by
    have hq_le : q ≤ C ^ 2 := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt q := Real.sqrt_nonneg q
      have hsq : q = (Real.sqrt q) ^ 2 := (Real.sq_sqrt hq_nonneg).symm
      dsimp [C]
      nlinarith
    exact (div_le_iff₀ hsum_pos).mp hq_le
  obtain ⟨hb1, hb2⟩ := gaussian_stein_nonasymptotic_bounds hM hC hcond (α := 1 / 2)
    (by norm_num) (by norm_num)
  exact ⟨hne, hM, hkl_pos, C, hC, hcond, hb1, hb2⟩

end ConvergenceRateBounds

end Papers.arxiv_2302_12684
