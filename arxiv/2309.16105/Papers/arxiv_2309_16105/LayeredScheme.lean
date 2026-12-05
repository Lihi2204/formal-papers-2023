module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viveck R. Cadambe, Ateet Devulapalli,
   Haewon Jeong, Flavio P. Calmon, "Differentially Private Secure Multiplication: Hiding
   Information in the Rubble of Noise", arXiv:2309.16105 (v1), https://arxiv.org/abs/2309.16105.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2309_16105.Defs
public import Papers.arxiv_2309_16105.SNR
public import Mathlib.LinearAlgebra.Vandermonde
public import TauCeti.Probability.Distributions.Laplace.Basic

import PaperLib.InformationTheory.DifferentialPrivacy.LaplaceMechanism
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Layered Achievability Scheme Construction and Covariance Analysis

Scaling sequences, Vandermonde parity matrix satisfying `(C1)` and `(C2)`, linear pushforward
moment formulas, the `layeredScheme` coding scheme, and positive definiteness of its privacy
and accuracy noise covariances (`arXiv:2309.16105v1`, Section 3.1).

## Source correspondence

* `achievable.tex`: Section 3.1 (`sec:coding_scheme`).
-/

public section

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2309_16105


section ScalingSequences

/-- First scaling sequence `α₁⁽ⁿ⁾ = (n + 2)⁻³` (`eq:limits`). -/
noncomputable def seqAlpha1 (n : ℕ) : ℝ := (((n : ℝ) + 2)⁻¹) ^ 3

/-- Second scaling sequence `α₂⁽ⁿ⁾ = (n + 2)⁻²` (`eq:limits`). -/
noncomputable def seqAlpha2 (n : ℕ) : ℝ := (((n : ℝ) + 2)⁻¹) ^ 2

lemma seqAlpha1_def (n : ℕ) : seqAlpha1 n = (((n : ℝ) + 2)⁻¹) ^ 3 := by rfl
lemma seqAlpha2_def (n : ℕ) : seqAlpha2 n = (((n : ℝ) + 2)⁻¹) ^ 2 := by rfl
lemma seqAlpha1_pos (n : ℕ) : 0 < seqAlpha1 n := by rw [seqAlpha1_def]; positivity
lemma seqAlpha2_pos (n : ℕ) : 0 < seqAlpha2 n := by rw [seqAlpha2_def]; positivity

private lemma tendsto_inv_add_two : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

lemma tendsto_seqAlpha1_div_seqAlpha2 :
    Tendsto (fun n ↦ seqAlpha1 n / seqAlpha2 n) atTop (𝓝 0) := by
  have heq : (fun n ↦ seqAlpha1 n / seqAlpha2 n) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ := funext fun n ↦ by
    have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    rw [seqAlpha1_def, seqAlpha2_def]; field_simp [hp.ne']
  rw [heq]; exact tendsto_inv_add_two

lemma tendsto_seqAlpha2 : Tendsto seqAlpha2 atTop (𝓝 0) := by
  rw [show seqAlpha2 = fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹) ^ 2 from funext seqAlpha2_def]
  simpa using tendsto_inv_add_two.pow 2

lemma tendsto_seqAlpha2_sq_div_seqAlpha1 :
    Tendsto (fun n ↦ seqAlpha2 n ^ 2 / seqAlpha1 n) atTop (𝓝 0) := by
  have heq : (fun n ↦ seqAlpha2 n ^ 2 / seqAlpha1 n) = fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹ :=
    funext fun n ↦ by
      have hp : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      rw [seqAlpha1_def, seqAlpha2_def]; field_simp [hp.ne']
  rw [heq]; exact tendsto_inv_add_two

lemma tendsto_seqAlpha1 : Tendsto seqAlpha1 atTop (𝓝 0) := by
  rw [show seqAlpha1 = fun n : ℕ ↦ (((n : ℝ) + 2)⁻¹) ^ 3 from funext seqAlpha1_def]
  simpa using tendsto_inv_add_two.pow 3

end ScalingSequences

/-! ### 2. Vandermonde Parity Matrix Satisfying (C1) and (C2) -/

section VandermondeMatrix

/-- `(t - 1) × t` Vandermonde parity matrix `G` with `(r, j)` entry `(j + 1)^(r + 1)`
(`achievable.tex:26-33`). -/
def vandermondeG (t : ℕ) : Matrix (Fin (t - 1)) (Fin t) ℝ :=
  Matrix.of fun r j ↦ ((j.1 : ℝ) + 1) ^ (r.1 + 1)

@[simp] lemma vandermondeG_apply (t : ℕ) (r : Fin (t - 1)) (j : Fin t) :
    vandermondeG t r j = ((j.1 : ℝ) + 1) ^ (r.1 + 1) := by rfl

/-- Column embedding `Fin (t - 1) → Fin t` skipping index `k`. -/
def colSkip {t : ℕ} (ht : 0 < t) (k : Fin t) (j : Fin (t - 1)) : Fin t :=
  finCongr (Nat.sub_add_cancel ht) ((finCongr (Nat.sub_add_cancel ht).symm k).succAbove j)

lemma colSkip_injective {t : ℕ} (ht : 0 < t) (k : Fin t) : Function.Injective (colSkip ht k) :=
  fun _ _ h ↦ Fin.succAbove_right_injective ((finCongr (Nat.sub_add_cancel ht)).injective h)

lemma colSkip_ne {t : ℕ} (ht : 0 < t) (k : Fin t) (j : Fin (t - 1)) : colSkip ht k j ≠ k :=
  fun h ↦ Fin.succAbove_ne _ _ ((finCongr (Nat.sub_add_cancel ht)).injective
    (h.trans ((finCongr (Nat.sub_add_cancel ht)).apply_symm_apply k).symm))

lemma exists_colSkip_eq {t : ℕ} (ht : 0 < t) {k i : Fin t} (hik : i ≠ k) :
    ∃ j : Fin (t - 1), colSkip ht k j = i := by
  let e : Fin (t - 1 + 1) ≃ Fin t := finCongr (Nat.sub_add_cancel ht)
  obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq (fun h ↦ hik (e.symm.injective h))
  exact ⟨j, by change e ((e.symm k).succAbove j) = i; rw [hj]; exact e.apply_symm_apply i⟩

/-- `(t - 1) × (t - 1)` submatrix of `vandermondeG t` obtained by deleting column `k`. -/
def vandermondeG_sub {t : ℕ} (ht : 0 < t) (k : Fin t) : Matrix (Fin (t - 1)) (Fin (t - 1)) ℝ :=
  (vandermondeG t).submatrix id (colSkip ht k)

@[simp] lemma vandermondeG_sub_apply {t : ℕ} (ht : 0 < t) (k : Fin t) (r j : Fin (t - 1)) :
    vandermondeG_sub ht k r j = (((colSkip ht k j).1 : ℝ) + 1) ^ (r.1 + 1) := by rfl

/-- Condition **(C1)** (`achievable.tex:28`): every `(t - 1) × (t - 1)` submatrix of
`vandermondeG t` is nonsingular. -/
theorem det_vandermondeG_sub_ne_zero {t : ℕ} (ht : 0 < t) (k : Fin t) :
    (vandermondeG_sub ht k).det ≠ 0 := by
  let c : Fin (t - 1) → ℝ := fun j ↦ ((colSkip ht k j).1 : ℝ) + 1
  have hfac : vandermondeG_sub ht k = (Matrix.vandermonde c)ᵀ * Matrix.diagonal c := by
    ext r j; simp only [vandermondeG_sub_apply, Matrix.mul_diagonal, Matrix.transpose_apply,
      Matrix.vandermonde_apply, c, pow_succ]
  rw [hfac, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  refine mul_ne_zero ?_ (Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity)
  rw [Matrix.det_vandermonde_ne_zero_iff]
  exact fun _ _ h ↦ colSkip_injective ht k (Fin.ext (Nat.cast_injective (by linarith :
    ((colSkip ht k _).1 : ℝ) = ((colSkip ht k _).1 : ℝ))))

/-- Uniform positive lower bound `ρ > 0` on `‖G_k v‖₂ / ‖v‖₂` across all `(t - 1) × (t - 1)`
submatrices `G_k` of `vandermondeG t` (`achievable.tex:103-107`). -/
theorem exists_vandermondeG_sub_lower_bound {t : ℕ} (ht : 0 < t) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ (k : Fin t) (v : Fin (t - 1) → ℝ),
      ρ ^ 2 * ∑ j : Fin (t - 1), (v j) ^ 2 ≤
        ∑ r : Fin (t - 1), ((vandermondeG_sub ht k) *ᵥ v) r ^ 2 := by
  let F : Fin t → ℝ := fun k ↦
    (∑ j : Fin (t - 1), ∑ r : Fin (t - 1), ((vandermondeG_sub ht k)⁻¹ j r) ^ 2) + 1
  have hF_ge (k : Fin t) : 1 ≤ F k := by
    have : 0 ≤ ∑ j : Fin (t - 1), ∑ r : Fin (t - 1), ((vandermondeG_sub ht k)⁻¹ j r) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [F]; linarith
  let M : ℝ := ∑ k : Fin t, F k
  have hM_pos : 0 < M := lt_of_lt_of_le (by linarith [hF_ge (Fin.mk 0 ht)])
    (Finset.single_le_sum (fun k _ ↦ by linarith [hF_ge k]) (Finset.mem_univ (Fin.mk 0 ht)))
  refine ⟨(Real.sqrt M)⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr hM_pos), fun k v ↦ ?_⟩
  have hinv : (vandermondeG_sub ht k)⁻¹ *ᵥ ((vandermondeG_sub ht k) *ᵥ v) = v := by
    rw [Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ (det_vandermondeG_sub_ne_zero ht k)),
      Matrix.one_mulVec]
  have hnn : 0 ≤ ∑ r : Fin (t - 1), ((vandermondeG_sub ht k) *ᵥ v) r ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum : ∑ j : Fin (t - 1), (v j) ^ 2 ≤
      F k * ∑ r : Fin (t - 1), ((vandermondeG_sub ht k) *ᵥ v) r ^ 2 := by
    have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) ↦ show (v j) ^ 2 ≤
        (∑ r : Fin (t - 1), ((vandermondeG_sub ht k)⁻¹ j r) ^ 2) *
          (∑ r : Fin (t - 1), ((vandermondeG_sub ht k) *ᵥ v) r ^ 2) from by
      rw [show v j = ∑ r : Fin (t - 1), (vandermondeG_sub ht k)⁻¹ j r *
          ((vandermondeG_sub ht k) *ᵥ v) r by
        simpa [Matrix.mulVec, dotProduct] using (congrFun hinv j).symm]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
    rw [← Finset.sum_mul] at h1; dsimp only [F]; nlinarith [h1, hnn]
  have hFk_le : F k ≤ M :=
    Finset.single_le_sum (fun j _ ↦ by linarith [hF_ge j]) (Finset.mem_univ k)
  rw [inv_pow, Real.sq_sqrt hM_pos.le, inv_mul_le_iff₀ hM_pos]
  exact le_trans hsum (mul_le_mul_of_nonneg_right hFk_le hnn)

/-- Augmented `t × t` matrix `[1; vandermondeG t]` (`achievable.tex:29-32`). -/
def augVandermonde (t : ℕ) : Matrix (Fin t) (Fin t) ℝ :=
  (Matrix.vandermonde (fun j : Fin t ↦ (j.1 : ℝ) + 1))ᵀ

@[simp] lemma augVandermonde_apply (t : ℕ) (i j : Fin t) :
    augVandermonde t i j = ((j.1 : ℝ) + 1) ^ i.1 := by
  simp [augVandermonde, Matrix.vandermonde_apply]

/-- Condition **(C2)** (`achievable.tex:29-32`): `[1; vandermondeG t]` is nonsingular. -/
theorem det_augVandermonde_ne_zero (t : ℕ) : (augVandermonde t).det ≠ 0 := by
  rw [augVandermonde, Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
  intro a b h
  exact Fin.ext (Nat.cast_injective (by linarith : (a.1 : ℝ) = (b.1 : ℝ)))

/-- Null-vector `γ : Fin t → ℝ` of `vandermondeG t` normalized to `∑ j, γ j = 1`
(`achievable.tex:157-159`). -/
noncomputable def vandermondeGamma {t : ℕ} (ht : 0 < t) : Fin t → ℝ :=
  fun j ↦ (augVandermonde t)⁻¹ j ⟨0, ht⟩

lemma sum_vandermondeGamma {t : ℕ} (ht : 0 < t) : ∑ j : Fin t, vandermondeGamma ht j = 1 := by
  have hmul := Matrix.mul_nonsing_inv (augVandermonde t)
    (IsUnit.mk0 _ (det_augVandermonde_ne_zero t))
  simpa [Matrix.mul_apply, vandermondeGamma] using congrFun (congrFun hmul ⟨0, ht⟩) ⟨0, ht⟩

lemma sum_vandermondeGamma_mul_vandermondeG {t : ℕ} (ht : 0 < t) (r : Fin (t - 1)) :
    ∑ j : Fin t, vandermondeGamma ht j * vandermondeG t r j = 0 := by
  have hmul := Matrix.mul_nonsing_inv (augVandermonde t)
    (IsUnit.mk0 _ (det_augVandermonde_ne_zero t))
  let r' : Fin t := ⟨r.1 + 1, by omega⟩
  have hne : r' ≠ ⟨0, ht⟩ := fun h ↦ by have := congrArg Fin.val h; simp [r'] at this
  have hr0 := congrFun (congrFun hmul r') ⟨0, ht⟩
  simp only [Matrix.mul_apply, augVandermonde_apply, Matrix.one_apply, hne, ↓reduceIte] at hr0
  rw [← hr0]
  exact Finset.sum_congr rfl fun j _ ↦ by simp only [vandermondeGamma, vandermondeG_apply, r']; ring

end VandermondeMatrix

/-! ### 3. Linear Pushforward Moments and Layered Coding Scheme -/

section LinearPiMoments

lemma pi_linear_moments {ι κ : Type*} [Fintype κ]
    (ν : κ → Measure ℝ) [∀ k, IsProbabilityMeasure (ν k)] (v : ℝ)
    (hMem : ∀ k, MemLp id 2 (ν k)) (hZero : ∀ k, ∫ y, y ∂(ν k) = 0)
    (hSq : ∀ k, ∫ y, y ^ 2 ∂(ν k) = v) (M : Matrix ι κ ℝ) :
    let μ : Measure (ι → ℝ) := (Measure.pi ν).map (fun r ↦ M *ᵥ r)
    IsProbabilityMeasure μ ∧ (∀ i, MemLp (fun x : ι → ℝ ↦ x i) 2 μ) ∧
    (∀ i, ∫ x : ι → ℝ, x i ∂μ = 0) ∧
    (∀ i j, ∫ x : ι → ℝ, x i * x j ∂μ = v * (M * Mᵀ) i j) := by
  classical
  intro μ
  have hM_meas : Measurable (fun r : κ → ℝ ↦ M *ᵥ r) :=
    Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (measurable_pi_apply k)
  have hlp (k : κ) : MemLp (fun r : κ → ℝ ↦ r k) 2 (Measure.pi ν) :=
    (hMem k).comp_measurePreserving (MeasureTheory.measurePreserving_eval ν k)
  have hmean (k : κ) : ∫ r : κ → ℝ, r k ∂(Measure.pi ν) = 0 := by
    have h := integral_map (measurable_pi_apply k).aemeasurable aestronglyMeasurable_id
      (μ := Measure.pi ν)
    rw [(MeasureTheory.measurePreserving_eval ν k).map_eq] at h; simpa using h.symm.trans (hZero k)
  have hsq (k : κ) : ∫ r : κ → ℝ, r k ^ 2 ∂(Measure.pi ν) = v := by
    have h := integral_map (measurable_pi_apply k).aemeasurable
      (measurable_id.pow_const 2).aestronglyMeasurable (μ := Measure.pi ν)
    rw [(MeasureTheory.measurePreserving_eval ν k).map_eq] at h; simpa using h.symm.trans (hSq k)
  have hcross {k₁ k₂ : κ} (hne : k₁ ≠ k₂) : ∫ r : κ → ℝ, r k₁ * r k₂ ∂(Measure.pi ν) = 0 := by
    have hind := (ProbabilityTheory.iIndepFun_pi (X := fun _ (y : ℝ) ↦ y) (μ := ν)
      (fun _ ↦ aemeasurable_id)).indepFun hne
    rw [hind.integral_fun_mul_eq_mul_integral (hlp k₁).aestronglyMeasurable
      (hlp k₂).aestronglyMeasurable, hmean k₁, zero_mul]
  refine ⟨(Measure.isProbabilityMeasure_map_iff hM_meas.aemeasurable).mpr inferInstance,
    fun i ↦ (memLp_map_measure_iff (measurable_pi_apply i).aestronglyMeasurable
      hM_meas.aemeasurable).mpr (memLp_finsetSum Finset.univ fun k _ ↦ (hlp k).const_mul (M i k)),
    fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [integral_map hM_meas.aemeasurable (measurable_pi_apply i).aestronglyMeasurable]
    change ∫ r : κ → ℝ, (∑ k : κ, M i k * r k) ∂(Measure.pi ν) = 0
    rw [integral_finsetSum Finset.univ fun k _ ↦ ((hlp k).integrable one_le_two).const_mul (M i k)]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [integral_const_mul, hmean k, mul_zero]
  · have hm : Measurable (fun x : ι → ℝ ↦ x i * x j) :=
      (measurable_pi_apply i).mul (measurable_pi_apply j)
    change ∫ x : ι → ℝ, (fun x : ι → ℝ ↦ x i * x j) x ∂((Measure.pi ν).map (fun r ↦ M *ᵥ r)) = _
    rw [integral_map hM_meas.aemeasurable hm.aestronglyMeasurable]
    have hpt : ∀ r : κ → ℝ, (M *ᵥ r) i * (M *ᵥ r) j =
        ∑ k₁ : κ, ∑ k₂ : κ, (M i k₁ * M j k₂) * (r k₁ * r k₂) := fun r ↦ by
      rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k₂ _ ↦ by ring
    simp_rw [hpt]
    rw [integral_finsetSum Finset.univ
      (f := fun k₁ (r : κ → ℝ) ↦ ∑ k₂ : κ, (M i k₁ * M j k₂) * (r k₁ * r k₂))
      fun k₁ _ ↦ integrable_finsetSum Finset.univ fun k₂ _ ↦
        ((hlp k₁).integrable_mul (hlp k₂)).const_mul _]
    have hterm (k₁ : κ) :
        ∫ r : κ → ℝ, (∑ k₂ : κ, (M i k₁ * M j k₂) * (r k₁ * r k₂)) ∂(Measure.pi ν) =
          v * (M i k₁ * M j k₁) := by
      rw [integral_finsetSum Finset.univ
        (f := fun k₂ (r : κ → ℝ) ↦ (M i k₁ * M j k₂) * (r k₁ * r k₂))
        fun k₂ _ ↦ ((hlp k₁).integrable_mul (hlp k₂)).const_mul _]
      rw [Finset.sum_eq_single k₁]
      · rw [integral_const_mul,
          integral_congr_ae (ae_of_all _ fun r : κ → ℝ ↦ show r k₁ * r k₁ = r k₁ ^ 2 by ring),
          hsq k₁]; ring
      · intro k₂ _ hne; rw [integral_const_mul, hcross hne.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ k₁) h
    simp_rw [hterm]; rw [← Finset.mul_sum, Matrix.mul_apply]; rfl

end LinearPiMoments

section LayeredScheme

/-- Zero-mean unit-variance Laplace distribution `Laplace(0, 1 / √2)`. -/
noncomputable def unitLaplace : Measure ℝ :=
  TauCeti.Probability.laplaceMeasure 0 (1 / Real.sqrt 2)

lemma unitLaplace_def :
    unitLaplace = TauCeti.Probability.laplaceMeasure 0 (1 / Real.sqrt 2) := by rfl

private lemma one_div_sqrt_two_pos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity

lemma isProbabilityMeasure_unitLaplace : IsProbabilityMeasure unitLaplace :=
  TauCeti.Probability.isProbabilityMeasure_laplaceMeasure one_div_sqrt_two_pos 0

scoped instance instIsProbabilityMeasureUnitLaplace : IsProbabilityMeasure unitLaplace :=
  isProbabilityMeasure_unitLaplace

lemma memLp_id_unitLaplace : MemLp id 2 unitLaplace := by
  rw [unitLaplace_def, memLp_two_iff_integrable_sq aestronglyMeasurable_id]
  simpa [sub_zero, sq_abs] using
    TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1 / Real.sqrt 2) 0 2

lemma integral_id_unitLaplace : ∫ y : ℝ, y ∂unitLaplace = 0 :=
  TauCeti.Probability.integral_id_laplaceMeasure one_div_sqrt_two_pos 0

lemma integral_sq_unitLaplace : ∫ y : ℝ, y ^ 2 ∂unitLaplace = 1 := by
  rw [unitLaplace_def]
  have h := InformationTheory.integral_sq_sub_laplaceMeasure one_div_sqrt_two_pos 0
  simp only [sub_zero] at h
  rw [h, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

/-- `N × N` noise-mixing matrix `L` of the layered achievability coding scheme
(`achievable.tex:35-42`), padded with identity rows on nodes `i > t`. -/
def layeredMatrix (N t : ℕ) (x α₁ α₂ : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i k ↦
    if hi : i.1 < t then
      if k.1 = 0 then x + α₁
      else if hk : 1 ≤ k.1 ∧ k.1 < t then
        α₂ * vandermondeG t ⟨k.1 - 1, by omega⟩ ⟨i.1, hi⟩
      else 0
    else if i.1 = t then if k.1 = 0 then x else 0
    else if i = k then 1 else 0

lemma layeredMatrix_apply_lt {N t : ℕ} (x α₁ α₂ : ℝ) {i k : Fin N} (hi : i.1 < t) :
    layeredMatrix N t x α₁ α₂ i k =
      if k.1 = 0 then x + α₁
      else if hk : 1 ≤ k.1 ∧ k.1 < t then
        α₂ * vandermondeG t ⟨k.1 - 1, by omega⟩ ⟨i.1, hi⟩
      else 0 := by simp [layeredMatrix, hi]

lemma layeredMatrix_apply_eq {N t : ℕ} (x α₁ α₂ : ℝ) {i k : Fin N} (hi : i.1 = t) :
    layeredMatrix N t x α₁ α₂ i k = if k.1 = 0 then x else 0 := by simp [layeredMatrix, hi]

lemma layeredMatrix_apply_gt {N t : ℕ} (x α₁ α₂ : ℝ) {i k : Fin N} (hi : t < i.1) :
    layeredMatrix N t x α₁ α₂ i k = if i = k then 1 else 0 := by
  simp [layeredMatrix, show ¬ i.1 < t by omega, show i.1 ≠ t by omega]

lemma layeredMatrix_lt_zero {N t : ℕ} (ht : 0 < t) (htN : t < N) (x α₁ α₂ : ℝ)
    (j : Fin t) :
    layeredMatrix N t x α₁ α₂ ⟨j.1, lt_trans j.2 htN⟩ ⟨0, lt_trans ht htN⟩ = x + α₁ := by
  rw [layeredMatrix_apply_lt (N := N) (t := t) x α₁ α₂ (i := ⟨j.1, lt_trans j.2 htN⟩) j.2]; simp

lemma layeredMatrix_lt_mid {N t : ℕ} (htN : t < N) (x α₁ α₂ : ℝ)
    (j : Fin t) (m : Fin (t - 1)) :
    layeredMatrix N t x α₁ α₂ ⟨j.1, lt_trans j.2 htN⟩ ⟨m.1 + 1, by omega⟩ =
      α₂ * vandermondeG t m j := by
  rw [layeredMatrix_apply_lt (N := N) (t := t) x α₁ α₂ (i := ⟨j.1, lt_trans j.2 htN⟩) j.2]
  have hm : 1 ≤ m.1 + 1 ∧ m.1 + 1 < t := ⟨by omega, by omega⟩
  simp only [Nat.succ_ne_zero, hm, and_self, ↓reduceIte, ↓reduceDIte, vandermondeG_apply]; simp

lemma layeredMatrix_le_ge {N t : ℕ} (ht : 0 < t) (x α₁ α₂ : ℝ) {i k : Fin N}
    (hi : i.1 ≤ t) (hk : t ≤ k.1) : layeredMatrix N t x α₁ α₂ i k = 0 := by
  by_cases hlt : i.1 < t
  · rw [layeredMatrix_apply_lt x α₁ α₂ hlt]; simp [show k.1 ≠ 0 by omega, show ¬ k.1 < t by omega]
  · rw [layeredMatrix_apply_eq x α₁ α₂ (by omega)]; simp [show k.1 ≠ 0 by omega]

/-- Product base-noise law on `Fin N → ℝ` placing `μ₁` on coordinate `0` and independent
`unitLaplace` laws on all remaining coordinates. -/
noncomputable def layeredNoisePi (N : ℕ) (μ₁ : Measure ℝ) : Measure (Fin N → ℝ) :=
  Measure.pi fun k : Fin N ↦ if k.1 = 0 then μ₁ else unitLaplace

lemma layeredNoisePi_def (N : ℕ) (μ₁ : Measure ℝ) :
    layeredNoisePi N μ₁ = Measure.pi fun k : Fin N ↦ if k.1 = 0 then μ₁ else unitLaplace := by
  rfl

lemma isProbabilityMeasure_layeredCoord (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁]
    {N : ℕ} (k : Fin N) : IsProbabilityMeasure (if k.1 = 0 then μ₁ else unitLaplace) := by
  split_ifs <;> infer_instance

lemma measurable_layeredMatrix_mulVec (N t : ℕ) (x α₁ α₂ : ℝ) :
    Measurable (fun r : Fin N → ℝ ↦ layeredMatrix N t x α₁ α₂ *ᵥ r) :=
  Measurable.of_eval fun _ ↦ Finset.measurable_sum Finset.univ fun k _ ↦
    measurable_const.mul (measurable_pi_apply k)

/-- Layered achievability coding scheme (`achievable.tex:35-42`) with `N` nodes, security
threshold `t`, noise scale `x`, layer parameters `α₁, α₂`, and base coordinate law `μ₁`. -/
noncomputable def layeredScheme (N t : ℕ) (x α₁ α₂ : ℝ) (μ₁ : Measure ℝ)
    [IsProbabilityMeasure μ₁] : CodingScheme N where
  μR := (layeredNoisePi N μ₁).map (fun r ↦ layeredMatrix N t x α₁ α₂ *ᵥ r)
  μS := (layeredNoisePi N μ₁).map (fun r ↦ layeredMatrix N t x α₁ α₂ *ᵥ r)
  a := fun i ↦ if i.1 ≤ t then 1 else 0
  b := fun i ↦ if i.1 ≤ t then 1 else 0
  w := 0
  w₀ := 0
  isProbR := by
    have : ∀ k : Fin N, IsProbabilityMeasure (if k.1 = 0 then μ₁ else unitLaplace) :=
      isProbabilityMeasure_layeredCoord μ₁
    rw [layeredNoisePi_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_layeredMatrix_mulVec N t x α₁ α₂).aemeasurable).mpr inferInstance
  isProbS := by
    have : ∀ k : Fin N, IsProbabilityMeasure (if k.1 = 0 then μ₁ else unitLaplace) :=
      isProbabilityMeasure_layeredCoord μ₁
    rw [layeredNoisePi_def]
    exact (Measure.isProbabilityMeasure_map_iff
      (measurable_layeredMatrix_mulVec N t x α₁ α₂).aemeasurable).mpr inferInstance

@[simp] lemma layeredScheme_μR (N t : ℕ) (x α₁ α₂ : ℝ) (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁] :
    (layeredScheme N t x α₁ α₂ μ₁).μR =
      (layeredNoisePi N μ₁).map (fun r ↦ layeredMatrix N t x α₁ α₂ *ᵥ r) := by rfl

@[simp] lemma layeredScheme_μS (N t : ℕ) (x α₁ α₂ : ℝ) (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁] :
    (layeredScheme N t x α₁ α₂ μ₁).μS =
      (layeredNoisePi N μ₁).map (fun r ↦ layeredMatrix N t x α₁ α₂ *ᵥ r) := by rfl

@[simp] lemma layeredScheme_a (N t : ℕ) (x α₁ α₂ : ℝ) (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁]
    (i : Fin N) : (layeredScheme N t x α₁ α₂ μ₁).a i = if i.1 ≤ t then 1 else 0 := by rfl

@[simp] lemma layeredScheme_b (N t : ℕ) (x α₁ α₂ : ℝ) (μ₁ : Measure ℝ) [IsProbabilityMeasure μ₁]
    (i : Fin N) : (layeredScheme N t x α₁ α₂ μ₁).b i = if i.1 ≤ t then 1 else 0 := by rfl

private lemma layeredScheme_moments {N t : ℕ} {x α₁ α₂ : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    let C := layeredScheme N t x α₁ α₂ μ₁
    C.HasFiniteSecondMoment ∧ C.IsZeroMean ∧
    C.noiseCovR = layeredMatrix N t x α₁ α₂ * (layeredMatrix N t x α₁ α₂)ᵀ ∧
    C.noiseCovS = C.noiseCovR := by
  intro C
  let ν : Fin N → Measure ℝ := fun k ↦ if k.1 = 0 then μ₁ else unitLaplace
  have : ∀ k : Fin N, IsProbabilityMeasure (ν k) := isProbabilityMeasure_layeredCoord μ₁
  obtain ⟨_, hLp, hMean, hCov⟩ := pi_linear_moments ν 1
    (fun k ↦ by dsimp only [ν]; split_ifs; exacts [hMem, memLp_id_unitLaplace])
    (fun k ↦ by dsimp only [ν]; split_ifs; exacts [hZero, integral_id_unitLaplace])
    (fun k ↦ by dsimp only [ν]; split_ifs; exacts [hSq, integral_sq_unitLaplace])
    (layeredMatrix N t x α₁ α₂)
  have hSm : C.HasFiniteSecondMoment := (CodingScheme.hasFiniteSecondMoment_iff C).mpr ⟨hLp, hLp⟩
  have hZm : C.IsZeroMean := (CodingScheme.isZeroMean_iff C).mpr ⟨hMean, hMean⟩
  have hCovR : C.noiseCovR = layeredMatrix N t x α₁ α₂ * (layeredMatrix N t x α₁ α₂)ᵀ := by
    ext i j; rw [C.noiseCovR_eq_integral_mul hZm hSm i j, layeredScheme_μR, layeredNoisePi_def]
    simpa [ν] using hCov i j
  exact ⟨hSm, hZm, hCovR, by ext i j; simp [C]⟩

lemma layeredScheme_hasFiniteSecondMoment {N t : ℕ} {x α₁ α₂ : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) : (layeredScheme N t x α₁ α₂ μ₁).HasFiniteSecondMoment :=
  (layeredScheme_moments hMem hZero hSq).1

lemma layeredScheme_isZeroMean {N t : ℕ} {x α₁ α₂ : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) : (layeredScheme N t x α₁ α₂ μ₁).IsZeroMean :=
  (layeredScheme_moments hMem hZero hSq).2.1

lemma layeredScheme_noiseCovR_eq {N t : ℕ} {x α₁ α₂ : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    (layeredScheme N t x α₁ α₂ μ₁).noiseCovR =
      layeredMatrix N t x α₁ α₂ * (layeredMatrix N t x α₁ α₂)ᵀ :=
  (layeredScheme_moments hMem hZero hSq).2.2.1

lemma layeredScheme_noiseCovS_eq {N t : ℕ} {x α₁ α₂ : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    (layeredScheme N t x α₁ α₂ μ₁).noiseCovS = (layeredScheme N t x α₁ α₂ μ₁).noiseCovR :=
  (layeredScheme_moments hMem hZero hSq).2.2.2

lemma sum_quad_gram {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → κ → ℝ) :
    ∑ i : ι, ∑ j : ι, ∑ k : κ, f i k * f j k = ∑ k : κ, (∑ i : ι, f i k) ^ 2 := by
  calc ∑ i : ι, ∑ j : ι, ∑ k : κ, f i k * f j k
      = ∑ i : ι, ∑ k : κ, ∑ j : ι, f i k * f j k := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k : κ, ∑ i : ι, ∑ j : ι, f i k * f j k := Finset.sum_comm
    _ = ∑ k : κ, (∑ i : ι, f i k) ^ 2 := Finset.sum_congr rfl fun _ _ ↦ by
        rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm

lemma sum_finN_le_t {N t : ℕ} (htN : t < N) {f : Fin N → ℝ}
    (hgt : ∀ i : Fin N, t < i.1 → f i = 0) :
    ∑ i : Fin N, f i = (∑ j : Fin t, f ⟨j.1, lt_trans j.2 htN⟩) + f ⟨t, htN⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin N ↦ i.1 < t)]
  congr 1
  · exact Finset.sum_bij (fun (i : Fin N) hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (congrArg (fun a : Fin t ↦ a.1) h))
      (fun j _ ↦ ⟨⟨j.1, lt_trans j.2 htN⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩,
        Fin.ext rfl⟩) fun _ _ ↦ rfl
  · rw [Finset.sum_eq_single ⟨t, htN⟩]
    · intro i hi hne; have := (Finset.mem_filter.mp hi).2
      exact hgt i (by have : i.1 ≠ t := fun h ↦ hne (Fin.ext h); omega)
    · intro hnm
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (⟨t, htN⟩ : Fin N), lt_irrefl t⟩) hnm

lemma sum_finN_zero_mid {N t : ℕ} (ht : 0 < t) (htN : t < N) {f : Fin N → ℝ}
    (hge : ∀ k : Fin N, t ≤ k.1 → f k = 0) :
    ∑ k : Fin N, f k = f ⟨0, lt_trans ht htN⟩ + ∑ m : Fin (t - 1), f ⟨m.1 + 1, by omega⟩ := by
  rw [sum_finN_le_t htN (fun k hk ↦ hge k hk.le), hge ⟨t, htN⟩ le_rfl, add_zero,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin t ↦ j.1 = 0)]
  congr 1
  · rw [Finset.sum_eq_single ⟨0, ht⟩]
    · intro j hj hne; exfalso; exact hne (Fin.ext (Finset.mem_filter.mp hj).2)
    · intro hnm
      have hm : (⟨0, ht⟩ : Fin t) ∈ Finset.univ.filter (fun j : Fin t ↦ j.1 = 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      exact absurd hm hnm
  · refine Finset.sum_bij
      (fun (j : Fin t) hj ↦ ⟨j.1 - 1, by have := (Finset.mem_filter.mp hj).2; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a ha b hb h ↦ by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        have hv := congrArg (fun z : Fin (t - 1) ↦ z.1) h; dsimp at hv; exact Fin.ext (by omega))
      (fun m _ ↦ ⟨⟨m.1 + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
        Fin.ext (by simp)⟩)
      fun j hj ↦ by
        have hne := (Finset.mem_filter.mp hj).2; congr 1; exact Fin.ext (by dsimp; omega)

lemma exists_missing_lt_of_card_lt {N t : ℕ} (htN : t < N) {T : Finset (Fin N)}
    (hcard : (T.filter fun i : Fin N ↦ i.1 < t).card < t) :
    ∃ k₀ : Fin t, (⟨k₀.1, lt_trans k₀.2 htN⟩ : Fin N) ∉ T := by
  by_contra hall; push Not at hall
  let emb : Fin t ↪ Fin N := ⟨fun k ↦ ⟨k.1, lt_trans k.2 htN⟩, fun _ _ h ↦
    Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hle := Finset.card_le_card (show Finset.univ.map emb ⊆ T.filter fun i : Fin N ↦ i.1 < t from
    fun i hi ↦ by
      rcases Finset.mem_map.mp hi with ⟨k, _, rfl⟩
      exact Finset.mem_filter.mpr ⟨hall k, k.2⟩)
  simp at hle; omega

lemma subNoiseCovR_quad_eq {N t : ℕ} {x α₁ α₂ : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) (T : Finset (Fin N)) (w : T → ℝ) :
    w ⬝ᵥ ((layeredScheme N t x α₁ α₂ μ₁).subNoiseCovR T *ᵥ w) =
      ∑ k : Fin N, (∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 k) ^ 2 := by
  have hcov := layeredScheme_noiseCovR_eq (N := N) (t := t) (x := x) (α₁ := α₁) (α₂ := α₂)
    hMem hZero hSq
  rw [← sum_quad_gram (fun (i : T) (k : Fin N) ↦ w i * layeredMatrix N t x α₁ α₂ i.1 k)]
  simp only [dotProduct, Matrix.mulVec, CodingScheme.subNoiseCovR_apply, hcov, Matrix.mul_apply,
    Matrix.transpose_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring

lemma sum_sub_lt_eq_colSkip {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {T : Finset (Fin N)} {k₀ : Fin t} (hk₀ : (⟨k₀.1, lt_trans k₀.2 htN⟩ : Fin N) ∉ T)
    (w : T → ℝ) (g : Fin t → ℝ) :
    ∑ i : T, (if hi : i.1.1 < t then w i * g ⟨i.1.1, hi⟩ else 0) =
      ∑ j : Fin (t - 1),
        (if hmem : (⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩ : Fin N) ∈ T then
          w ⟨⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩, hmem⟩ else 0) *
          g (colSkip ht k₀ j) := by
  let emb : Fin (t - 1) → Fin N := fun j ↦ ⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩
  rw [← Finset.sum_filter_of_ne (p := fun i : T ↦ i.1.1 < t)
    (fun i _ h ↦ by by_contra hlt; exact h (by simp [hlt]))]
  symm
  rw [← Finset.sum_filter_of_ne (p := fun j : Fin (t - 1) ↦ emb j ∈ T)
    (fun j _ h ↦ by by_contra hmem; exact h (by simp [emb, hmem]))]
  refine Finset.sum_bij (fun (j : Fin (t - 1)) hj ↦ ⟨emb j, (Finset.mem_filter.mp hj).2⟩)
    (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (colSkip ht k₀ j).2⟩)
    (fun _ _ _ _ h ↦ colSkip_injective ht k₀ (Fin.ext (congrArg (fun a : T ↦ a.1.1) h)))
    (fun i hi ↦ ?_) fun j hj ↦ by
      simp only [emb, (Finset.mem_filter.mp hj).2, (colSkip ht k₀ j).2, ↓reduceDIte]
  have hilt : i.1.1 < t := (Finset.mem_filter.mp hi).2
  have hne : (⟨i.1.1, hilt⟩ : Fin t) ≠ k₀ := fun h ↦
    hk₀ ((Fin.ext (congrArg (fun a : Fin t ↦ a.1) h.symm) :
      (⟨k₀.1, lt_trans k₀.2 htN⟩ : Fin N) = i.1) ▸ i.2)
  obtain ⟨j, hj⟩ := exists_colSkip_eq ht hne
  have hv : emb j = i.1 := Fin.ext (congrArg (fun a : Fin t ↦ a.1) hj)
  exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv ▸ i.2⟩, Subtype.ext hv⟩

lemma sum_T_layeredMatrix_mid {N t : ℕ} (htN : t < N) (x α₁ α₂ : ℝ)
    (T : Finset (Fin N)) (w : T → ℝ) (r : Fin (t - 1)) :
    ∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 ⟨r.1 + 1, by omega⟩ =
      α₂ * ∑ i : T, (if hi : i.1.1 < t then w i * vandermondeG t r ⟨i.1.1, hi⟩ else 0) := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi1 : i.1.1 < t
  · have h := layeredMatrix_lt_mid htN x α₁ α₂ ⟨i.1.1, hi1⟩ r
    simp only [hi1, ↓reduceDIte]
    rw [show (⟨i.1.1, lt_trans hi1 htN⟩ : Fin N) = i.1 from Fin.ext rfl] at h; rw [h]; ring
  · simp only [hi1, ↓reduceDIte, mul_zero]
    by_cases hi2 : i.1.1 = t
    · rw [layeredMatrix_apply_eq x α₁ α₂ hi2]; simp
    · rw [layeredMatrix_apply_gt x α₁ α₂ (by omega)]
      simp [show i.1 ≠ ⟨r.1 + 1, by omega⟩ from fun h ↦ by
        have := congrArg Fin.val h; simp at this; omega]

/-- Every `t × t` noise covariance submatrix of `layeredScheme` is positive definite. -/
theorem layeredScheme_posDef_subNoiseCovR {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) {T : Finset (Fin N)} (hT : T.card = t) :
    ((layeredScheme N t x α₁ α₂ μ₁).subNoiseCovR T).PosDef := by
  let C := layeredScheme N t x α₁ α₂ μ₁
  have hPSD := C.posSemidef_subNoiseCovR (layeredScheme_hasFiniteSecondMoment hMem hZero hSq) T
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian fun w hw ↦
    lt_of_le_of_ne (by simpa using hPSD.dotProduct_mulVec_nonneg w) fun hzero ↦ hw ?_
  rw [star_trivial, subNoiseCovR_quad_eq hMem hZero hSq T w] at hzero
  have hk0 (k : Fin N) : ∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 k = 0 :=
    sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hzero.symm k
      (Finset.mem_univ k))
  have hgt (i : T) (hi : t < i.1.1) : w i = 0 := by
    have h := hk0 i.1
    rw [Finset.sum_eq_single i] at h
    · rw [layeredMatrix_apply_gt x α₁ α₂ hi] at h; simpa using h
    · intro j _ hji
      by_cases hj : j.1.1 ≤ t
      · rw [layeredMatrix_le_ge ht x α₁ α₂ hj hi.le, mul_zero]
      · rw [layeredMatrix_apply_gt x α₁ α₂ (by omega)]
        simp [show j.1 ≠ i.1 from fun h ↦ hji (Subtype.ext h)]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  have hmid (r : Fin (t - 1)) :
      ∑ i : T, (if hi : i.1.1 < t then w i * vandermondeG t r ⟨i.1.1, hi⟩ else 0) = 0 := by
    have h := hk0 ⟨r.1 + 1, by omega⟩
    rw [sum_T_layeredMatrix_mid htN x α₁ α₂ T w r] at h
    exact (mul_eq_zero.mp h).resolve_left hα₂.ne'
  by_cases hcard : (T.filter fun i : Fin N ↦ i.1 < t).card < t
  · obtain ⟨k₀, hk₀⟩ := exists_missing_lt_of_card_lt htN hcard
    let u : Fin (t - 1) → ℝ := fun j ↦
      if hmem : (⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩ : Fin N) ∈ T then
        w ⟨⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩, hmem⟩ else 0
    have hGu : vandermondeG_sub ht k₀ *ᵥ u = 0 := by
      ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      have hsub := sum_sub_lt_eq_colSkip ht htN hk₀ w (fun j ↦ vandermondeG t r j)
      rw [hmid r] at hsub
      exact (Finset.sum_congr rfl fun j _ ↦ by
        simp [vandermondeG_sub_apply, vandermondeG_apply, u, mul_comm]).trans hsub.symm
    have hu0 : u = 0 := by
      have h := congrArg ((vandermondeG_sub ht k₀)⁻¹ *ᵥ ·) hGu
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (IsUnit.mk0 _ (det_vandermondeG_sub_ne_zero ht k₀)),
        Matrix.one_mulVec, Matrix.mulVec_zero] at h
    have hlt0 (i : T) (hi : i.1.1 < t) : w i = 0 := by
      have hne : (⟨i.1.1, hi⟩ : Fin t) ≠ k₀ := fun h ↦
        hk₀ ((Fin.ext (congrArg (fun a : Fin t ↦ a.1) h.symm) :
          (⟨k₀.1, lt_trans k₀.2 htN⟩ : Fin N) = i.1) ▸ i.2)
      obtain ⟨j, hj⟩ := exists_colSkip_eq ht hne
      have hv : (⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩ : Fin N) = i.1 :=
        Fin.ext (congrArg (fun a : Fin t ↦ a.1) hj)
      have hmem : (⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩ : Fin N) ∈ T := hv ▸ i.2
      have huj := congrFun hu0 j; simp only [u, hmem, ↓reduceDIte, Pi.zero_apply] at huj
      rwa [show (⟨⟨(colSkip ht k₀ j).1, lt_trans (colSkip ht k₀ j).2 htN⟩, hmem⟩ : T) = i from
        Subtype.ext hv] at huj
    ext i
    by_cases hi1 : i.1.1 < t
    · exact hlt0 i hi1
    · by_cases hi2 : i.1.1 = t
      · have h0 := hk0 ⟨0, lt_trans ht htN⟩
        rw [Finset.sum_eq_single i] at h0
        · rw [layeredMatrix_apply_eq x α₁ α₂ hi2] at h0; simp only [↓reduceIte] at h0
          exact (mul_eq_zero.mp h0).resolve_right hx.ne'
        · intro j _ hji
          by_cases hj1 : j.1.1 < t
          · rw [hlt0 j hj1, zero_mul]
          · by_cases hj2 : j.1.1 = t
            · exact absurd (Subtype.ext (Fin.ext (hj2.trans hi2.symm))) hji
            · rw [hgt j (by omega), zero_mul]
        · intro hm; exact absurd (Finset.mem_univ i) hm
      · exact hgt i (by omega)
  · have hfeq : T.filter (fun i : Fin N ↦ i.1 < t) = T :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hall_lt : ∀ i : T, i.1.1 < t := fun i ↦
      (Finset.mem_filter.mp (show i.1 ∈ T.filter (fun j : Fin N ↦ j.1 < t) by
        rw [hfeq]; exact i.2)).2
    have hmem_all (j : Fin t) : (⟨j.1, lt_trans j.2 htN⟩ : Fin N) ∈ T := by
      by_contra hnm
      let emb : Fin t ↪ Fin N := ⟨fun k ↦ ⟨k.1, lt_trans k.2 htN⟩, fun _ _ h ↦
        Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hle := Finset.card_le_card (show T ⊆ (Finset.univ.erase j).map emb from fun i hi ↦
        Finset.mem_map.mpr ⟨⟨i.1, hall_lt ⟨i, hi⟩⟩, Finset.mem_erase.mpr ⟨fun heq ↦
          hnm ((Fin.ext (congrArg (fun a : Fin t ↦ a.1) heq.symm) :
            (⟨j.1, lt_trans j.2 htN⟩ : Fin N) = i) ▸ hi), Finset.mem_univ _⟩, Fin.ext rfl⟩)
      simp [hT] at hle; omega
    let u : Fin t → ℝ := fun j ↦ w ⟨⟨j.1, lt_trans j.2 htN⟩, hmem_all j⟩
    have hsum_T (g : Fin t → ℝ) : ∑ i : T, w i * g ⟨i.1.1, hall_lt i⟩ = ∑ j : Fin t, u j * g j :=
      Finset.sum_bij (fun (i : T) _ ↦ ⟨i.1.1, hall_lt i⟩) (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Subtype.ext (Fin.ext (congrArg (fun a : Fin t ↦ a.1) h)))
        (fun j _ ↦ ⟨⟨⟨j.1, lt_trans j.2 htN⟩, hmem_all j⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        fun _ _ ↦ rfl
    have hAu : augVandermonde t *ᵥ u = 0 := by
      ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      by_cases hr0 : r.1 = 0
      · have h0 := hk0 ⟨0, lt_trans ht htN⟩
        have hrew : ∑ i : T, w i * layeredMatrix N t x α₁ α₂ i.1 ⟨0, lt_trans ht htN⟩ =
            (x + α₁) * ∑ j : Fin t, u j := by
          rw [mul_comm, Finset.sum_mul, ← hsum_T (fun _ ↦ x + α₁)]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [layeredMatrix_apply_lt x α₁ α₂ (hall_lt i)]; simp
        rw [hrew] at h0
        simpa [augVandermonde_apply, hr0] using (mul_eq_zero.mp h0).resolve_left (by linarith)
      · have hm := hmid ⟨r.1 - 1, by omega⟩
        rw [show ∑ j : Fin t, augVandermonde t r j * u j =
            ∑ j : Fin t, u j * vandermondeG t ⟨r.1 - 1, by omega⟩ j from
          Finset.sum_congr rfl fun j _ ↦ by
            simp [augVandermonde_apply, vandermondeG_apply, show r.1 - 1 + 1 = r.1 by omega,
              mul_comm],
          ← hsum_T, show ∑ i : T, w i * vandermondeG t ⟨r.1 - 1, by omega⟩ ⟨i.1.1, hall_lt i⟩ =
            ∑ i : T, if hi : i.1.1 < t then w i * vandermondeG t ⟨r.1 - 1, by omega⟩ ⟨i.1.1, hi⟩
            else 0 from Finset.sum_congr rfl fun i _ ↦ by simp [hall_lt i], hm]
    have hu0 : u = 0 := by
      have h := congrArg ((augVandermonde t)⁻¹ *ᵥ ·) hAu
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
        (IsUnit.mk0 _ (det_augVandermonde_ne_zero t)), Matrix.one_mulVec, Matrix.mulVec_zero] at h
    ext i
    simpa [u, show (⟨⟨i.1.1, lt_trans (hall_lt i) htN⟩, hmem_all ⟨i.1.1, hall_lt i⟩⟩ : T) = i from
      Subtype.ext (Fin.ext rfl)] using congrFun hu0 ⟨i.1.1, hall_lt i⟩

theorem layeredScheme_posDef_subNoiseCovS {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) {T : Finset (Fin N)} (hT : T.card = t) :
    ((layeredScheme N t x α₁ α₂ μ₁).subNoiseCovS T).PosDef := by
  have heq : (layeredScheme N t x α₁ α₂ μ₁).subNoiseCovS T =
      (layeredScheme N t x α₁ α₂ μ₁).subNoiseCovR T := by ext i j; simp
  rw [heq]; exact layeredScheme_posDef_subNoiseCovR ht htN hx hα₁ hα₂ hMem hZero hSq hT

lemma accNoiseCov_quad_eq {N t : ℕ} {x α₁ α₂ η : ℝ} {μ₁ : Measure ℝ}
    [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁) (hZero : ∫ y, y ∂μ₁ = 0)
    (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) (w : Fin N → ℝ) :
    w ⬝ᵥ ((layeredScheme N t x α₁ α₂ μ₁).accNoiseCov η *ᵥ w) =
      2 * η * ∑ k : Fin N, (∑ i : Fin N, w i * (layeredScheme N t x α₁ α₂ μ₁).a i *
        layeredMatrix N t x α₁ α₂ i k) ^ 2 +
      ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, w i *
        layeredMatrix N t x α₁ α₂ i p * layeredMatrix N t x α₁ α₂ i q) ^ 2 := by
  let C := layeredScheme N t x α₁ α₂ μ₁; let L := layeredMatrix N t x α₁ α₂
  have hcovR : C.noiseCovR = L * Lᵀ := layeredScheme_noiseCovR_eq hMem hZero hSq
  have hcovS : C.noiseCovS = L * Lᵀ := (layeredScheme_noiseCovS_eq hMem hZero hSq).trans hcovR
  have hterm1 : ∑ i : Fin N, ∑ j : Fin N, w i * (η * (C.a i * C.a j) * (L * Lᵀ) i j * w j) =
      η * ∑ k : Fin N, (∑ i : Fin N, w i * C.a i * L i k) ^ 2 := by
    rw [← sum_quad_gram (fun i k ↦ w i * C.a i * L i k), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hterm2 : ∑ i : Fin N, ∑ j : Fin N, w i * (((L * Lᵀ) i j * (L * Lᵀ) i j) * w j) =
      ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, w i * L i p * L i q) ^ 2 := by
    have hprod := sum_quad_gram (fun (i : Fin N) (pq : Fin N × Fin N) ↦ w i * L i pq.1 * L i pq.2)
    rw [Fintype.sum_prod_type] at hprod; rw [← hprod]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  have hexp : w ⬝ᵥ (C.accNoiseCov η *ᵥ w) =
      (∑ i : Fin N, ∑ j : Fin N, w i * (η * (C.a i * C.a j) * (L * Lᵀ) i j * w j)) +
      (∑ i : Fin N, ∑ j : Fin N, w i * (η * (C.a i * C.a j) * (L * Lᵀ) i j * w j)) +
      (∑ i : Fin N, ∑ j : Fin N, w i * (((L * Lᵀ) i j * (L * Lᵀ) i j) * w j)) := by
    have hab : C.b = C.a := rfl
    simp only [dotProduct, Matrix.mulVec, CodingScheme.accNoiseCov_apply, hcovR, hcovS, hab,
      Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib]
  change w ⬝ᵥ (C.accNoiseCov η *ᵥ w) =
    2 * η * ∑ k : Fin N, (∑ i : Fin N, w i * C.a i * L i k) ^ 2 +
      ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, w i * L i p * L i q) ^ 2
  linarith [hexp, hterm1, hterm2]

/-- For `η > 0`, the accuracy noise covariance matrix of `layeredScheme` is positive definite. -/
theorem layeredScheme_posDef_accNoiseCov {N t : ℕ} (ht : 0 < t) (htN : t < N)
    {x α₁ α₂ η : ℝ} (hx : 0 < x) (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hη : 0 < η)
    {μ₁ : Measure ℝ} [IsProbabilityMeasure μ₁] (hMem : MemLp id 2 μ₁)
    (hZero : ∫ y, y ∂μ₁ = 0) (hSq : ∫ y, y ^ 2 ∂μ₁ = 1) :
    ((layeredScheme N t x α₁ α₂ μ₁).accNoiseCov η).PosDef := by
  let C := layeredScheme N t x α₁ α₂ μ₁; let L := layeredMatrix N t x α₁ α₂
  have hPSD := C.posSemidef_accNoiseCov (layeredScheme_hasFiniteSecondMoment hMem hZero hSq) hη.le
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hPSD.isHermitian fun w hw ↦
    lt_of_le_of_ne (by simpa using hPSD.dotProduct_mulVec_nonneg w) fun hzero ↦ hw ?_
  rw [star_trivial, accNoiseCov_quad_eq hMem hZero hSq w] at hzero
  change 0 = 2 * η * ∑ k : Fin N, (∑ i : Fin N, w i * C.a i * L i k) ^ 2 +
    ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, w i * L i p * L i q) ^ 2 at hzero
  have h1_nn : 0 ≤ 2 * η * ∑ k : Fin N, (∑ i : Fin N, w i * C.a i * L i k) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have h2_nn : 0 ≤ ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, w i * L i p * L i q) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hk1 (k : Fin N) : ∑ i : Fin N, w i * C.a i * L i k = 0 := by
    have hsum1 : 2 * η * ∑ k' : Fin N, (∑ i : Fin N, w i * C.a i * L i k') ^ 2 = 0 := by linarith
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp
      ((mul_eq_zero.mp hsum1).resolve_left (by positivity)) k (Finset.mem_univ k))
  have hpq (p q : Fin N) : ∑ i : Fin N, w i * L i p * L i q = 0 := by
    have hsum2 : ∑ p : Fin N, ∑ q : Fin N, (∑ i : Fin N, w i * L i p * L i q) ^ 2 = 0 := by linarith
    have hp := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg
      fun _ _ ↦ sq_nonneg _)).mp hsum2 p (Finset.mem_univ p)
    exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)).mp hp q
      (Finset.mem_univ q))
  have hgt (j : Fin N) (hj : t < j.1) : w j = 0 := by
    have h := hpq j j; rw [Finset.sum_eq_single j] at h
    · dsimp only [L] at h; rw [layeredMatrix_apply_gt x α₁ α₂ hj] at h; simpa using h
    · intro i _ hij; dsimp only [L]
      by_cases hi : i.1 ≤ t
      · rw [layeredMatrix_le_ge ht x α₁ α₂ hi hj.le]; ring
      · rw [layeredMatrix_apply_gt x α₁ α₂ (by omega)]; simp [hij]
    · intro hm; exact absurd (Finset.mem_univ j) hm
  let S : ℝ := ∑ j : Fin t, w ⟨j.1, lt_trans j.2 htN⟩
  have h0_eq : (x + α₁) * S + x * w ⟨t, htN⟩ = 0 := by
    have h := hk1 ⟨0, lt_trans ht htN⟩
    rw [sum_finN_le_t htN (fun i hi ↦ by rw [hgt i hi]; ring)] at h
    have h1 : ∑ j : Fin t, w ⟨j.1, lt_trans j.2 htN⟩ * C.a ⟨j.1, lt_trans j.2 htN⟩ *
        L ⟨j.1, lt_trans j.2 htN⟩ ⟨0, lt_trans ht htN⟩ = (x + α₁) * S := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [C, L]; rw [layeredScheme_a, layeredMatrix_lt_zero ht htN]; simp [j.2.le]; ring
    have h2 : w ⟨t, htN⟩ * C.a ⟨t, htN⟩ * L ⟨t, htN⟩ ⟨0, lt_trans ht htN⟩ = x * w ⟨t, htN⟩ := by
      dsimp only [C, L]
      rw [layeredScheme_a, layeredMatrix_apply_eq x α₁ α₂ (i := ⟨t, htN⟩) rfl]; simp; ring
    linarith
  have h00_eq : (x + α₁) ^ 2 * S + x ^ 2 * w ⟨t, htN⟩ = 0 := by
    have h := hpq ⟨0, lt_trans ht htN⟩ ⟨0, lt_trans ht htN⟩
    rw [sum_finN_le_t htN (fun i hi ↦ by rw [hgt i hi]; ring)] at h
    have h1 : ∑ j : Fin t, w ⟨j.1, lt_trans j.2 htN⟩ *
        L ⟨j.1, lt_trans j.2 htN⟩ ⟨0, lt_trans ht htN⟩ *
        L ⟨j.1, lt_trans j.2 htN⟩ ⟨0, lt_trans ht htN⟩ = (x + α₁) ^ 2 * S := by
      dsimp only [S]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [L]; rw [layeredMatrix_lt_zero ht htN]; ring
    have h2 : w ⟨t, htN⟩ * L ⟨t, htN⟩ ⟨0, lt_trans ht htN⟩ *
        L ⟨t, htN⟩ ⟨0, lt_trans ht htN⟩ = x ^ 2 * w ⟨t, htN⟩ := by
      dsimp only [L]; rw [layeredMatrix_apply_eq x α₁ α₂ (i := ⟨t, htN⟩) rfl]; simp; ring
    linarith
  have hS0 : S = 0 := (mul_eq_zero.mp (by linear_combination h00_eq - x * h0_eq :
    α₁ * (x + α₁) * S = 0)).resolve_left (by positivity)
  have hwt0 : w ⟨t, htN⟩ = 0 := by
    rw [hS0, mul_zero, zero_add] at h0_eq; exact (mul_eq_zero.mp h0_eq).resolve_left hx.ne'
  let u : Fin t → ℝ := fun j ↦ w ⟨j.1, lt_trans j.2 htN⟩
  have hAu : augVandermonde t *ᵥ u = 0 := by
    ext r; simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    by_cases hr0 : r.1 = 0
    · simpa [augVandermonde_apply, hr0, u, S] using hS0
    · let m : Fin (t - 1) := ⟨r.1 - 1, by omega⟩
      have hk := hk1 ⟨m.1 + 1, by omega⟩
      rw [sum_finN_le_t htN (fun i hi ↦ by rw [hgt i hi]; ring)] at hk
      have h1 : ∑ j : Fin t, w ⟨j.1, lt_trans j.2 htN⟩ * C.a ⟨j.1, lt_trans j.2 htN⟩ *
          L ⟨j.1, lt_trans j.2 htN⟩ ⟨m.1 + 1, by omega⟩ =
            α₂ * ∑ j : Fin t, augVandermonde t r j * u j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        dsimp only [C, L, u]; rw [layeredScheme_a, layeredMatrix_lt_mid htN x α₁ α₂ j m]
        simp only [j.2.le, ↓reduceIte, vandermondeG_apply, augVandermonde_apply, m]
        rw [show r.1 - 1 + 1 = r.1 by omega]; ring
      rw [h1, hwt0, zero_mul, zero_mul, add_zero] at hk
      exact (mul_eq_zero.mp hk).resolve_left hα₂.ne'
  have hu0 : u = 0 := by
    have h := congrArg ((augVandermonde t)⁻¹ *ᵥ ·) hAu
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
      (IsUnit.mk0 _ (det_augVandermonde_ne_zero t)), Matrix.one_mulVec, Matrix.mulVec_zero] at h
  ext i
  by_cases hi1 : i.1 < t
  · exact congrFun hu0 ⟨i.1, hi1⟩
  · by_cases hi2 : i.1 = t
    · convert hwt0
    · exact hgt i (by omega)

end LayeredScheme


end Papers.arxiv_2309_16105
