module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_08431.ZerothOrder

import PaperLib.Probability.Concentration.MatrixBernstein.VectorDilation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Vector Bernstein and Popoviciu Concentration Bounds

This module proves the high-probability vector Bernstein and Popoviciu concentration bounds
(`e₂` and `e₄`) used in Section 6.7 of `arXiv:2303.08431v1`.

## Main declarations

* `measureReal_norm_avg_sub_mean_gt_le`: concentration bound for `e₂`, handling `finrank ℝ E =
  1` via Hoeffding's lemma and `finrank ℝ E ≥ 2` via
  vector Bernstein with centered second moment.
* `Papers.arxiv_2303_08431.measureReal_norm_rollout_centered_gt_le`: conditional rollout
  concentration bound for `e₄` via Popoviciu variance bound.

## Source correspondence

* `arxiv.tex`, Section 6.7 (`\label{eq:e_2}`,
  `arxiv.tex:1282--1304`), `arXiv:2303.08431v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2303_08431

/-! ### 3. Vector Bernstein and Popoviciu Concentration Bounds (`e₂` and `e₄`) -/

section Concentration

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Centered second moment bound in a real inner product space:
`𝔼[‖Y - 𝔼[Y]‖^2] = 𝔼[‖Y‖^2] - ‖𝔼[Y]‖^2 ≤ M^2` whenever `‖Y‖ ≤ M` a.s. -/
private lemma integral_norm_sub_mean_sq_le {Y : Ω → E} (hY_meas : AEMeasurable Y P) {M : ℝ}
    (_hM : 0 ≤ M) (hY_bdd : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ M) :
    ∫ ω, ‖Y ω - ∫ ω', Y ω' ∂P‖ ^ 2 ∂P ≤ M ^ 2 - ‖∫ ω', Y ω' ∂P‖ ^ 2 := by
  set m : E := ∫ ω', Y ω' ∂P
  have hY_int : Integrable Y P := Integrable.of_bound hY_meas.aestronglyMeasurable M hY_bdd
  have hsq_int : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) P :=
    Integrable.of_bound (hY_meas.norm.pow_const 2).aestronglyMeasurable (M ^ 2)
      (hY_bdd.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) hω 2)
  have hlin_int : Integrable (fun ω ↦ 2 * ⟪Y ω, m⟫_ℝ) P :=
    Integrable.of_bound
      ((hY_meas.aestronglyMeasurable.inner aestronglyMeasurable_const).const_mul 2)
      (2 * M * ‖m‖) (hY_bdd.mono fun ω hω ↦ by
        rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        have hcs : ‖⟪Y ω, m⟫_ℝ‖ ≤ M * ‖m‖ :=
          (abs_real_inner_le_norm (Y ω) m).trans (mul_le_mul_of_nonneg_right hω (norm_nonneg _))
        linarith)
  have hexp : ∀ ω, ‖Y ω - m‖ ^ 2 = (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, m⟫_ℝ) + ‖m‖ ^ 2 := fun ω ↦ by
    rw [norm_sub_sq_real]
  have hadd := integral_add (hsq_int.sub hlin_int) (integrable_const (‖m‖ ^ 2) : Integrable
    (fun _ : Ω ↦ ‖m‖ ^ 2) P)
  have hsub := integral_sub hsq_int hlin_int
  have hmul : ∫ ω, 2 * ⟪Y ω, m⟫_ℝ ∂P = 2 * ∫ ω, ⟪Y ω, m⟫_ℝ ∂P := integral_const_mul _ _
  have hconst : ∫ _ : Ω, ‖m‖ ^ 2 ∂P = ‖m‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hcongr : ∫ ω, ‖Y ω - m‖ ^ 2 ∂P =
      (∫ ω, ‖Y ω‖ ^ 2 ∂P - 2 * ∫ ω, ⟪Y ω, m⟫_ℝ ∂P) + ‖m‖ ^ 2 := by
    calc ∫ ω, ‖Y ω - m‖ ^ 2 ∂P
        = ∫ ω, ((‖Y ω‖ ^ 2 - 2 * ⟪Y ω, m⟫_ℝ) + ‖m‖ ^ 2) ∂P :=
          integral_congr_ae (ae_of_all _ hexp)
      _ = (∫ ω, (‖Y ω‖ ^ 2 - 2 * ⟪Y ω, m⟫_ℝ) ∂P) + ∫ _ : Ω, ‖m‖ ^ 2 ∂P := hadd
      _ = (∫ ω, ‖Y ω‖ ^ 2 ∂P - 2 * ∫ ω, ⟪Y ω, m⟫_ℝ ∂P) + ‖m‖ ^ 2 := by
          rw [hsub, hmul, hconst]
  rw [hcongr]
  have hinner : ∫ ω, ⟪Y ω, m⟫_ℝ ∂P = ‖m‖ ^ 2 := by
    have hcomm : (fun ω ↦ ⟪Y ω, m⟫_ℝ) = fun ω ↦ ⟪m, Y ω⟫_ℝ := funext fun ω ↦ real_inner_comm _ _
    rw [hcomm, integral_inner hY_int, real_inner_self_eq_norm_sq]
  have hsq_le : ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ M ^ 2 := by
    calc ∫ ω, ‖Y ω‖ ^ 2 ∂P ≤ ∫ _ : Ω, M ^ 2 ∂P :=
          integral_mono_ae hsq_int (integrable_const _)
            (hY_bdd.mono fun ω hω ↦ pow_le_pow_left₀ (norm_nonneg _) hω 2)
      _ = M ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  rw [hinner]
  linarith

/-- **Popoviciu variance bound** for a bounded scalar random variable `W ∈ [0, C]` a.s.:
`∫ (W - 𝔼[W])^2 ∂μ ≤ (C / 2)^2`. -/
private lemma integral_sub_mean_sq_le_popoviciu {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {W : α → ℝ} (hW_meas : AEMeasurable W μ) {C : ℝ} (_hC : 0 ≤ C)
    (hW0 : ∀ᵐ x ∂μ, 0 ≤ W x) (hWC : ∀ᵐ x ∂μ, W x ≤ C) :
    ∫ x, (W x - ∫ x', W x' ∂μ) ^ 2 ∂μ ≤ (C / 2) ^ 2 := by
  have hW_int : Integrable W μ :=
    Integrable.of_bound hW_meas.aestronglyMeasurable C
      ((hW0.and hWC).mono fun x ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1)
  have hsq_int : Integrable (fun x ↦ (W x - C / 2) ^ 2) μ :=
    Integrable.of_bound (((hW_meas.sub_const (C / 2)).pow_const 2).aestronglyMeasurable)
      ((C / 2) ^ 2) ((hW0.and hWC).mono fun x ⟨h0, h1⟩ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        nlinarith)
  set m : ℝ := ∫ x', W x' ∂μ
  have hlin_int : Integrable (fun x ↦ 2 * (m - C / 2) * (W x - C / 2)) μ :=
    (hW_int.sub (integrable_const _)).const_mul _
  have hid : ∀ x, (W x - m) ^ 2 = ((W x - C / 2) ^ 2 - 2 * (m - C / 2) * (W x - C / 2)) +
      (m - C / 2) ^ 2 := fun x ↦ by ring
  have hadd := integral_add (hsq_int.sub hlin_int) (integrable_const ((m - C / 2) ^ 2) :
    Integrable (fun _ : α ↦ (m - C / 2) ^ 2) μ)
  have hsub := integral_sub hsq_int hlin_int
  have hmul : ∫ x, 2 * (m - C / 2) * (W x - C / 2) ∂μ =
      2 * (m - C / 2) * ∫ x, (W x - C / 2) ∂μ := integral_const_mul _ _
  have hsubW : ∫ x, (W x - C / 2) ∂μ = m - C / 2 := by
    rw [integral_sub hW_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hconst : ∫ _ : α, (m - C / 2) ^ 2 ∂μ = (m - C / 2) ^ 2 := by
    rw [integral_const, probReal_univ, one_smul]
  have heq_int : ∫ x, (W x - m) ^ 2 ∂μ =
      (∫ x, (W x - C / 2) ^ 2 ∂μ - 2 * (m - C / 2) * (m - C / 2)) + (m - C / 2) ^ 2 := by
    calc ∫ x, (W x - m) ^ 2 ∂μ
        = ∫ x, (((W x - C / 2) ^ 2 - 2 * (m - C / 2) * (W x - C / 2)) +
            (m - C / 2) ^ 2) ∂μ := integral_congr_ae (ae_of_all _ hid)
      _ = (∫ x, ((W x - C / 2) ^ 2 - 2 * (m - C / 2) * (W x - C / 2)) ∂μ) +
            ∫ _ : α, (m - C / 2) ^ 2 ∂μ := hadd
      _ = (∫ x, (W x - C / 2) ^ 2 ∂μ - 2 * (m - C / 2) * (m - C / 2)) + (m - C / 2) ^ 2 := by
          rw [hsub, hmul, hsubW, hconst]
  have hpt : ∫ x, (W x - C / 2) ^ 2 ∂μ ≤ (C / 2) ^ 2 := by
    calc ∫ x, (W x - C / 2) ^ 2 ∂μ ≤ ∫ _ : α, (C / 2) ^ 2 ∂μ :=
          integral_mono_ae hsq_int (integrable_const _)
            ((hW0.and hWC).mono fun x ⟨h0, h1⟩ ↦ by nlinarith)
      _ = (C / 2) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  rw [heq_int]
  nlinarith [sq_nonneg (m - C / 2)]

/-- Core dimension-free vector Bernstein tail bound for zero-mean independent vectors `Z j` with
`‖Z j ω‖ ≤ 2 * σ` a.s. and `𝔼[‖Z j‖^2] ≤ σ^2`: when `J ≥ 16 * (σ / t)^2 * log (4 * Dhat / ν)`,
the empirical average exceeds `t` with probability at most `ν / 2`. -/
private lemma measureReal_norm_zeroMean_avg_gt_le {J : ℕ} {Z : Fin J → Ω → E}
    (h_ind : iIndepFun Z P) (h_meas : ∀ j, AEMeasurable (Z j) P) {σ t ν : ℝ} {Dhat : ℕ}
    (hσ : 0 ≤ σ) (ht : 0 < t) (hν : ν ∈ Ioo (0 : ℝ) 1) (hD : 1 ≤ Dhat)
    (hZ_mean : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (hZ_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Z j ω‖ ≤ 2 * σ)
    (hZ_sq : ∀ j, ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ σ ^ 2)
    (hJ_ge : 16 * (σ / t) ^ 2 * Real.log (4 * (Dhat : ℝ) / ν) ≤ (J : ℝ)) (hJ_pos : 0 < J) :
    P.real {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} ≤ ν / 2 := by
  have hJ_real : (0 : ℝ) < J := Nat.cast_pos.2 hJ_pos
  have hD_real : (1 : ℝ) ≤ Dhat := Nat.one_le_cast.2 hD
  by_cases hσ_small : 2 * σ ≤ t
  · have hae : ∀ᵐ ω ∂P, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖ ≤ t := by
      refine (ae_all_iff.2 hZ_bdd).mono fun ω hω ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)]
      calc (J : ℝ)⁻¹ * ‖∑ j : Fin J, Z j ω‖
          ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, ‖Z j ω‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hJ_real.le)
        _ ≤ (J : ℝ)⁻¹ * ∑ _j : Fin J, (2 * σ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hω j)
              (inv_nonneg.2 hJ_real.le)
        _ = 2 * σ := by simp [hJ_real.ne']
        _ ≤ t := hσ_small
    have hzero : P.real {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} = 0 := by
      rw [measureReal_def]
      have hnull : P {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} = 0 :=
        measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω)
          (ae_iff.1 hae)
      simp [hnull]
    rw [hzero]
    linarith [hν.1]
  · push Not at hσ_small
    have hσ_pos : 0 < σ := by linarith
    have hZ_var : ∑ j ∈ (Finset.univ : Finset (Fin J)), ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤
        (J : ℝ) * σ ^ 2 := by
      calc ∑ j : Fin J, ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ ∑ _j : Fin J, σ ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ hZ_sq j
        _ = (J : ℝ) * σ ^ 2 := by simp
    set s : ℝ := (J : ℝ) * t
    have hs_pos : 0 < s := by positivity
    have hsub : {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} ⊆
        {ω | s ≤ ‖∑ j : Fin J, Z j ω‖} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq] at hω ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)] at hω
      have h1 := mul_lt_mul_of_pos_left hω hJ_real
      rw [← mul_assoc, mul_inv_cancel₀ hJ_real.ne', one_mul] at h1
      exact h1.le
    have hbern := probReal_norm_sum_indep_ge_le h_ind h_meas (by positivity : (0 : ℝ) ≤ 2 * σ)
      (by positivity : (0 : ℝ) ≤ (J : ℝ) * σ ^ 2) (fun j _ ↦ hZ_mean j)
      (fun j _ ↦ hZ_bdd j) hZ_var hs_pos.le (Or.inl hs_pos)
    have hmono : P.real {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} ≤
        4 * Real.exp (-(s ^ 2 / 2) / ((J : ℝ) * σ ^ 2 + (2 * σ) * s / 3)) :=
      (measureReal_mono hsub).trans hbern
    have hexp_bound : Real.log (8 / ν) ≤ (s ^ 2 / 2) / ((J : ℝ) * σ ^ 2 + (2 * σ) * s / 3) := by
      have hD_pos : (0 : ℝ) < (Dhat : ℝ) := by positivity
      have hν_pos : 0 < ν := hν.1
      have hL1 : Real.log (4 / ν) ≤ Real.log (4 * (Dhat : ℝ) / ν) :=
        Real.log_le_log (div_pos (by norm_num) hν_pos)
          (div_le_div_of_nonneg_right (by nlinarith) hν.1.le)
      have hlog8 : Real.log (8 / ν) = Real.log 2 + Real.log (4 / ν) := by
        rw [← Real.log_mul (by norm_num) (div_pos (by norm_num) hν_pos).ne']; congr 1; ring
      have hlog4_ge : 2 * Real.log 2 ≤ Real.log (4 / ν) := by
        have h4 : (2 : ℝ) ^ (2 : ℕ) ≤ 4 / ν := by rw [le_div_iff₀ hν.1]; linarith [hν.2]
        simpa [Real.log_pow] using Real.log_le_log (by norm_num) h4
      have hlog8_le : Real.log (8 / ν) ≤ (3 / 2) * Real.log (4 * (Dhat : ℝ) / ν) := by linarith
      have hs_eq : (s ^ 2 / 2) / ((J : ℝ) * σ ^ 2 + (2 * σ) * s / 3) =
          (3 * (J : ℝ) * t ^ 2) / (6 * σ ^ 2 + 4 * σ * t) := by
        have hJ_ne : (J : ℝ) ≠ 0 := hJ_real.ne'
        simp only [s]; field_simp; ring
      rw [hs_eq]
      have hdenom_pos : 0 < 6 * σ ^ 2 + 4 * σ * t := by positivity
      have hdenom_le : 6 * σ ^ 2 + 4 * σ * t ≤ 14 * σ ^ 2 := by nlinarith
      have hJ_t : 16 * σ ^ 2 * Real.log (4 * (Dhat : ℝ) / ν) ≤ (J : ℝ) * t ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_right hJ_ge (sq_nonneg t)
        have hsimp : 16 * (σ / t) ^ 2 * Real.log (4 * (Dhat : ℝ) / ν) * t ^ 2 =
            16 * σ ^ 2 * Real.log (4 * (Dhat : ℝ) / ν) := by
          have ht_ne : t ≠ 0 := ht.ne'; field_simp
        linarith
      have hL_nn : 0 ≤ Real.log (4 * (Dhat : ℝ) / ν) := by
        have h1 : (1 : ℝ) ≤ 4 * (Dhat : ℝ) / ν := by
          rw [le_div_iff₀ hν.1]; nlinarith [hν.2]
        exact Real.log_nonneg h1
      rw [le_div_iff₀ hdenom_pos]
      have h1 : Real.log (8 / ν) * (6 * σ ^ 2 + 4 * σ * t) ≤
          ((3 / 2) * Real.log (4 * (Dhat : ℝ) / ν)) * (14 * σ ^ 2) :=
        mul_le_mul hlog8_le hdenom_le hdenom_pos.le (by positivity)
      nlinarith
    have h4exp : 4 * Real.exp (-(s ^ 2 / 2) / ((J : ℝ) * σ ^ 2 + (2 * σ) * s / 3)) ≤ ν / 2 := by
      have hν_pos : 0 < ν := hν.1
      have h8_pos : 0 < 8 / ν := div_pos (by norm_num) hν_pos
      have hneg : -(s ^ 2 / 2) / ((J : ℝ) * σ ^ 2 + (2 * σ) * s / 3) ≤ -Real.log (8 / ν) := by
        rw [neg_div]; exact neg_le_neg hexp_bound
      calc 4 * Real.exp (-(s ^ 2 / 2) / ((J : ℝ) * σ ^ 2 + (2 * σ) * s / 3))
          ≤ 4 * Real.exp (-Real.log (8 / ν)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hneg) (by norm_num)
        _ = 4 * (8 / ν)⁻¹ := by rw [Real.exp_neg, Real.exp_log h8_pos]
        _ = ν / 2 := by field_simp; ring
    exact hmono.trans h4exp

/-- **Concentration bound for `e₂` (`\label{eq:e_2}`, `arxiv.tex:1282-1285`)**:
for mutually independent random vectors `Y j` with common mean `m` and `‖Y j ω‖ ≤ M` a.s.,
whenever `J ≥ 36 * (M / e_grad)^2 * log (4 * Dhat / ν)` (with `Dhat = Module.finrank ℝ E ≥ 1`,
`0 < J`),
`P.real {ω | e_grad / 3 < ‖(J : ℝ)⁻¹ • ∑ j, Y j ω - (J : ℝ)⁻¹ • ∑ j, 𝔼[Y j]‖} ≤ ν / 2`.
Uses Hoeffding's lemma when `finrank ℝ E = 1` and the centered variance bound
`𝔼[‖Y - m‖^2] ≤ M^2 - ‖m‖^2` with `log (8 / ν) ≤ log (4 * Dhat / ν)` when `finrank ≥ 2`. -/
theorem measureReal_norm_avg_sub_mean_gt_le {J : ℕ} {Y : Fin J → Ω → E}
    (h_ind : iIndepFun Y P) (h_meas : ∀ j, AEMeasurable (Y j) P) {M e_grad ν : ℝ}
    (hM : 0 ≤ M) (he : 0 < e_grad) (hν : ν ∈ Ioo (0 : ℝ) 1) (hD : 1 ≤ Module.finrank ℝ E)
    (hY_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Y j ω‖ ≤ M)
    (h_same : ∀ j₁ j₂, ∫ ω', Y j₁ ω' ∂P = ∫ ω', Y j₂ ω' ∂P)
    (hJ_ge : 36 * (M / e_grad) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) ≤ (J : ℝ))
    (hJ_pos : 0 < J) :
    P.real {ω | e_grad / 3 <
      ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω - (J : ℝ)⁻¹ • ∑ j : Fin J, ∫ ω', Y j ω' ∂P‖} ≤ ν / 2 := by
  let t : ℝ := e_grad / 3
  have ht : 0 < t := by positivity
  have hJ_real : (0 : ℝ) < J := Nat.cast_pos.2 hJ_pos
  let Z : Fin J → Ω → E := fun j ω ↦ Y j ω - ∫ ω', Y j ω' ∂P
  have hZ_ind : iIndepFun Z P :=
    h_ind.comp (fun j y ↦ y - ∫ ω', Y j ω' ∂P) (fun _ ↦ measurable_id.sub measurable_const)
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦ (h_meas j).sub_const _
  have hset : {ω | e_grad / 3 <
      ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Y j ω - (J : ℝ)⁻¹ • ∑ j : Fin J, ∫ ω', Y j ω' ∂P‖} =
      {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} := by
    ext ω; simp [Z, t, smul_sub, Finset.sum_sub_distrib]
  rw [hset]
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂P = 0 := fun j ↦ by
    have hY_int := Integrable.of_bound (h_meas j).aestronglyMeasurable M (hY_bdd j)
    simp only [Z]
    rw [integral_sub hY_int (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
  have hm_bdd : ∀ j, ‖∫ ω', Y j ω' ∂P‖ ≤ M := fun j ↦
    (norm_integral_le_integral_norm _).trans <|
      (integral_mono_ae (Integrable.of_bound (h_meas j).aestronglyMeasurable M (hY_bdd j)).norm
        (integrable_const M) (hY_bdd j)).trans (by simp)
  have hZ_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Z j ω‖ ≤ M + ‖∫ ω', Y j ω' ∂P‖ := fun j ↦
    (hY_bdd j).mono fun ω hω ↦ (norm_sub_le _ _).trans (add_le_add_left hω _)
  by_cases hM_zero : M = 0
  · subst hM_zero
    have hzero_ae : ∀ᵐ ω ∂P, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖ ≤ 0 := by
      refine (ae_all_iff.2 hZ_bdd).mono fun ω hω ↦ ?_
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)]
      refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hJ_real.le) ?_
      calc ‖∑ j : Fin J, Z j ω‖ ≤ ∑ j : Fin J, ‖Z j ω‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin J, (0 + ‖∫ ω', Y j ω' ∂P‖) := Finset.sum_le_sum fun j _ ↦ hω j
        _ ≤ ∑ _j : Fin J, (0 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
            have := hm_bdd j; linarith [norm_nonneg (∫ ω', Y j ω' ∂P)]
        _ = 0 := by simp
    have hnull : P {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} = 0 :=
      measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq, not_le] at hω ⊢; linarith)
        (ae_iff.1 hzero_ae)
    rw [measureReal_def, hnull, ENNReal.toReal_zero]; linarith [hν.1]
  have hM_pos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM_zero)
  have hJ_4 : 4 * (M / t) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) ≤ (J : ℝ) := by
    have : 4 * (M / t) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) =
        36 * (M / e_grad) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) := by
      simp only [t]; ring
    linarith
  rcases eq_or_lt_of_le hD with hD1 | hD2
  · have hD1' : Module.finrank ℝ E = 1 := hD1.symm
    obtain ⟨e, he_pos⟩ : ∃ e : E, e ≠ 0 := by
      have : Nontrivial E := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
      exact exists_ne 0
    let e₀ : E := ‖e‖⁻¹ • e
    have he₀ : ‖e₀‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he_pos)]
    have he₀_ne : e₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [he₀]; exact one_ne_zero)
    have hrep : ∀ v : E, v = ⟪v, e₀⟫_ℝ • e₀ := fun v ↦ by
      obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' e₀ he₀_ne).mp hD1' v
      rw [← hc, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀, one_pow, mul_one]
    have hnorm_eq : ∀ v : E, ‖v‖ = |⟪v, e₀⟫_ℝ| := fun v ↦ by
      conv_lhs => rw [hrep v]
      rw [norm_smul, Real.norm_eq_abs, he₀, mul_one]
    let X : Fin J → Ω → ℝ := fun j ω ↦ ⟪Y j ω, e₀⟫_ℝ
    let Xc : Fin J → Ω → ℝ := fun j ω ↦ ⟪Z j ω, e₀⟫_ℝ
    have hX_meas : ∀ j, AEMeasurable (X j) P := fun j ↦
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable.comp_aemeasurable
        (h_meas j)
    have hXc_eq : ∀ j ω, Xc j ω = X j ω - ∫ ω', X j ω' ∂P := fun j ω ↦ by
      have hY_int := Integrable.of_bound (h_meas j).aestronglyMeasurable M (hY_bdd j)
      have hlin : ∫ ω', ⟪Y j ω', e₀⟫_ℝ ∂P = ⟪∫ ω', Y j ω' ∂P, e₀⟫_ℝ := by
        have hcomm : (fun ω' ↦ ⟪Y j ω', e₀⟫_ℝ) = fun ω' ↦ ⟪e₀, Y j ω'⟫_ℝ :=
          funext fun _ ↦ real_inner_comm _ _
        rw [hcomm, integral_inner hY_int, real_inner_comm]
      simp only [Xc, Z, X, inner_sub_left, hlin]
    have hX_subg : ∀ j, HasSubgaussianMGF (Xc j) (M.toNNReal ^ 2) P := fun j ↦ by
      have hIcc : ∀ᵐ ω ∂P, X j ω ∈ Set.Icc (-M) M := (hY_bdd j).mono fun ω hω ↦ by
        have h1 : |X j ω| ≤ M := (abs_real_inner_le_norm (Y j ω) e₀).trans
          (by rw [he₀, mul_one]; exact hω)
        exact abs_le.mp h1
      have hsub := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (hX_meas j) hIcc
      have h2M : ‖M - -M‖₊ = 2 * M.toNNReal := by
        ext
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ hM, coe_nnNorm,
          sub_neg_eq_add, ← two_mul, Real.norm_of_nonneg (mul_nonneg zero_le_two hM)]
      have hnn : ((‖M - -M‖₊ / 2) ^ 2 : ℝ≥0) = M.toNNReal ^ 2 := by
        rw [h2M, mul_div_cancel_left₀ _ two_ne_zero]
      rw [hnn] at hsub
      exact hsub.congr (ae_of_all _ fun ω ↦ (hXc_eq j ω).symm)
    have hXc_ind : iIndepFun Xc P :=
      hZ_ind.comp (fun _ z ↦ ⟪z, e₀⟫_ℝ)
        (fun _ ↦ (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable)
    have hXneg_ind : iIndepFun (fun j ω ↦ -Xc j ω) P :=
      hXc_ind.comp (fun _ x ↦ -x) (fun _ ↦ measurable_neg)
    have hXneg_subg : ∀ j, HasSubgaussianMGF (fun ω ↦ -Xc j ω) (M.toNNReal ^ 2) P :=
      fun j ↦ (hX_subg j).neg
    set s : ℝ := (J : ℝ) * t
    have hs_nn : 0 ≤ s := by positivity
    have hpos_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXc_ind
      (s := Finset.univ) (fun j _ ↦ hX_subg j) hs_nn
    have hneg_tail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hXneg_ind
      (s := Finset.univ) (fun j _ ↦ hXneg_subg j) hs_nn
    have hexp_le : Real.exp (-s ^ 2 / (2 * ↑(∑ _j : Fin J, M.toNNReal ^ 2))) ≤ ν / 4 := by
      have hL_ge : Real.log (4 / ν) ≤ s ^ 2 / (2 * (J : ℝ) * M ^ 2) := by
        have hJ_t : 4 * M ^ 2 * Real.log (4 / ν) ≤ (J : ℝ) * t ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hJ_4 (sq_nonneg t)
          have hsimp :
              4 * (M / t) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) * t ^ 2 =
                4 * M ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) := by
            have ht_ne : t ≠ 0 := ht.ne'; field_simp
          rw [hD1', Nat.cast_one, mul_one] at hsimp hmul
          linarith
        have hdenom_pos : 0 < 2 * (J : ℝ) * M ^ 2 := by positivity
        rw [le_div_iff₀ hdenom_pos]
        simp only [s]; nlinarith
      have hneg_le : -s ^ 2 / (2 * ↑(∑ _j ∈ (Finset.univ : Finset (Fin J)), M.toNNReal ^ 2)) ≤
          -Real.log (4 / ν) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_natCast,
          NNReal.coe_pow, Real.coe_toNNReal _ hM]
        have heq : -s ^ 2 / (2 * ((J : ℝ) * M ^ 2)) = -(s ^ 2 / (2 * (J : ℝ) * M ^ 2)) := by
          ring
        rw [heq]
        exact neg_le_neg hL_ge
      calc Real.exp (-s ^ 2 / (2 * ↑(∑ _j : Fin J, M.toNNReal ^ 2)))
          ≤ Real.exp (-Real.log (4 / ν)) := Real.exp_le_exp.mpr hneg_le
        _ = ν / 4 := by rw [Real.exp_neg, Real.exp_log (div_pos (by norm_num) hν.1)]; field_simp
    have hsub_union : {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} ⊆
        {ω | s ≤ ∑ j : Fin J, Xc j ω} ∪ {ω | s ≤ ∑ j : Fin J, -Xc j ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)] at hω
      have hsum_gt : s < ‖∑ j : Fin J, Z j ω‖ := by
        have h1 := mul_lt_mul_of_pos_left hω hJ_real
        rw [← mul_assoc, mul_inv_cancel₀ hJ_real.ne', one_mul] at h1
        exact h1
      rw [hnorm_eq] at hsum_gt
      have hlin : ⟪∑ j : Fin J, Z j ω, e₀⟫_ℝ = ∑ j : Fin J, Xc j ω := by
        simp [Xc, sum_inner]
      rw [hlin] at hsum_gt
      rcases le_or_gt 0 (∑ j : Fin J, Xc j ω) with hp | hp
      · rw [abs_of_nonneg hp] at hsum_gt; exact Or.inl hsum_gt.le
      · rw [abs_of_neg hp] at hsum_gt
        refine Or.inr ?_
        simpa [Finset.sum_neg_distrib] using hsum_gt.le
    calc P.real {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖}
        ≤ P.real ({ω | s ≤ ∑ j : Fin J, Xc j ω} ∪ {ω | s ≤ ∑ j : Fin J, -Xc j ω}) :=
          measureReal_mono hsub_union
      _ ≤ P.real {ω | s ≤ ∑ j : Fin J, Xc j ω} + P.real {ω | s ≤ ∑ j : Fin J, -Xc j ω} :=
          measureReal_union_le _ _
      _ ≤ Real.exp (-s ^ 2 / (2 * ↑(∑ _j : Fin J, M.toNNReal ^ 2))) +
            Real.exp (-s ^ 2 / (2 * ↑(∑ _j : Fin J, M.toNNReal ^ 2))) :=
          add_le_add hpos_tail hneg_tail
      _ ≤ ν / 4 + ν / 4 := add_le_add hexp_le hexp_le
      _ = ν / 2 := by ring
  · have hD2_real : (2 : ℝ) ≤ Module.finrank ℝ E := Nat.ofNat_le_cast.mpr hD2
    let j0 : Fin J := ⟨0, hJ_pos⟩
    let m : E := ∫ ω', Y j0 ω' ∂P
    have hm_eq : ∀ j, ∫ ω', Y j ω' ∂P = m := fun j ↦ h_same j j0
    have hm_norm : ‖m‖ ≤ M := hm_bdd j0
    let r : ℝ := ‖m‖ / M
    have hr_nn : 0 ≤ r := div_nonneg (norm_nonneg _) hM
    have hr_le1 : r ≤ 1 := (div_le_one hM_pos).mpr hm_norm
    have hMr : M * r = ‖m‖ := mul_div_cancel₀ _ hM_pos.ne'
    let b : ℝ := M * (1 + r)
    have hb_nn : 0 ≤ b := by positivity
    have hZ_bdd_b : ∀ j, ∀ᵐ ω ∂P, ‖Z j ω‖ ≤ b := fun j ↦
      (hZ_bdd j).mono fun ω hω ↦ by
        rw [hm_eq j, ← hMr] at hω
        linarith
    by_cases ht_ge : b ≤ t
    · have hae : ∀ᵐ ω ∂P, ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖ ≤ t := by
        refine (ae_all_iff.2 hZ_bdd_b).mono fun ω hω ↦ ?_
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)]
        calc (J : ℝ)⁻¹ * ‖∑ j : Fin J, Z j ω‖
            ≤ (J : ℝ)⁻¹ * ∑ j : Fin J, ‖Z j ω‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hJ_real.le)
          _ ≤ (J : ℝ)⁻¹ * ∑ _j : Fin J, b :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ hω j)
                (inv_nonneg.2 hJ_real.le)
          _ = b := by simp [hJ_real.ne']
          _ ≤ t := ht_ge
      have hnull : P {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} = 0 :=
        measure_mono_null (fun ω hω ↦ by simp only [Set.mem_ofPred_eq, not_le] at hω ⊢; exact hω)
          (ae_iff.1 hae)
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; linarith [hν.1]
    · push Not at ht_ge
      let σ_sq : ℝ := M ^ 2 * (1 - r ^ 2)
      have hσ_sq_nn : 0 ≤ σ_sq := by
        dsimp [σ_sq]
        have : r ^ 2 ≤ 1 := by nlinarith
        nlinarith
      have hZ_sq : ∀ j, ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ σ_sq := fun j ↦ by
        refine (integral_norm_sub_mean_sq_le (h_meas j) hM (hY_bdd j)).trans_eq ?_
        rw [hm_eq j, ← hMr]
        simp only [σ_sq]; ring
      have hZ_var : ∑ j ∈ (Finset.univ : Finset (Fin J)), ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤
          (J : ℝ) * σ_sq := by
        calc ∑ j : Fin J, ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ ∑ _j : Fin J, σ_sq :=
              Finset.sum_le_sum fun j _ ↦ hZ_sq j
          _ = (J : ℝ) * σ_sq := by simp
      set s : ℝ := (J : ℝ) * t
      have hs_pos : 0 < s := by positivity
      have hsub : {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} ⊆
          {ω | s ≤ ‖∑ j : Fin J, Z j ω‖} := fun ω hω ↦ by
        simp only [Set.mem_ofPred_eq] at hω ⊢
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hJ_real.le)] at hω
        have h1 := mul_lt_mul_of_pos_left hω hJ_real
        rw [← mul_assoc, mul_inv_cancel₀ hJ_real.ne', one_mul] at h1
        exact h1.le
      have hbern := probReal_norm_sum_indep_ge_le hZ_ind hZ_meas hb_nn
        (by positivity : (0 : ℝ) ≤ (J : ℝ) * σ_sq) (fun j _ ↦ hZ_mean j)
        (fun j _ ↦ hZ_bdd_b j) hZ_var hs_pos.le (Or.inl hs_pos)
      have hmono : P.real {ω | t < ‖(J : ℝ)⁻¹ • ∑ j : Fin J, Z j ω‖} ≤
          4 * Real.exp (-(s ^ 2 / 2) / ((J : ℝ) * σ_sq + b * s / 3)) :=
        (measureReal_mono hsub).trans hbern
      have hexp_bound : Real.log (8 / ν) ≤ (s ^ 2 / 2) / ((J : ℝ) * σ_sq + b * s / 3) := by
        have hL8 : Real.log (8 / ν) ≤ Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) :=
          Real.log_le_log (div_pos (by norm_num) hν.1)
            (div_le_div_of_nonneg_right (by linarith) hν.1.le)
        have hL_nn : 0 ≤ Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) := by
          refine Real.log_nonneg ?_
          rw [one_le_div hν.1]
          nlinarith [hν.2]
        have hb_pos : 0 < b := lt_trans ht ht_ge
        have hdenom_pos : 0 < 6 * σ_sq + 2 * b * t := by positivity
        have hs_eq : (s ^ 2 / 2) / ((J : ℝ) * σ_sq + b * s / 3) =
            (3 * (J : ℝ) * t ^ 2) / (6 * σ_sq + 2 * b * t) := by
          simp only [s]
          rw [div_eq_div_iff (by positivity) hdenom_pos.ne']
          ring
        rw [hs_eq]
        have hdenom_le : 6 * σ_sq + 2 * b * t ≤ 9 * M ^ 2 := by
          have hb_lt : b * t ≤ M ^ 2 * (1 + r) ^ 2 := by
            have : t ≤ M * (1 + r) := ht_ge.le
            have h1 : b * t ≤ b * (M * (1 + r)) := mul_le_mul_of_nonneg_left this hb_nn
            linarith [show b * (M * (1 + r)) = M ^ 2 * (1 + r) ^ 2 by dsimp [b]; ring]
          have hr_quad : 3 * (1 - r ^ 2) + (1 + r) ^ 2 ≤ 9 / 2 := by
            nlinarith [sq_nonneg (r - 1 / 2)]
          have hmul_M : M ^ 2 * (6 * (1 - r ^ 2) + 2 * (1 + r) ^ 2) ≤ 9 * M ^ 2 := by
            nlinarith [sq_nonneg M, hr_quad]
          have hsum_id : 6 * σ_sq + 2 * M ^ 2 * (1 + r) ^ 2 =
              M ^ 2 * (6 * (1 - r ^ 2) + 2 * (1 + r) ^ 2) := by
            simp only [σ_sq]; ring
          linarith
        have hJ_t :
            4 * M ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) ≤ (J : ℝ) * t ^ 2 := by
          have hmul := mul_le_mul_of_nonneg_right hJ_4 (sq_nonneg t)
          have hsimp :
              4 * (M / t) ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) * t ^ 2 =
                4 * M ^ 2 * Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) := by
            have ht_ne : t ≠ 0 := ht.ne'; field_simp
          linarith
        rw [le_div_iff₀ hdenom_pos]
        have h1 : Real.log (8 / ν) * (6 * σ_sq + 2 * b * t) ≤
            Real.log (4 * (Module.finrank ℝ E : ℝ) / ν) * (9 * M ^ 2) :=
          mul_le_mul hL8 hdenom_le hdenom_pos.le hL_nn
        nlinarith
      have h4exp : 4 * Real.exp (-(s ^ 2 / 2) / ((J : ℝ) * σ_sq + b * s / 3)) ≤ ν / 2 := by
        have h8_pos : 0 < 8 / ν := div_pos (by norm_num) hν.1
        have hneg : -(s ^ 2 / 2) / ((J : ℝ) * σ_sq + b * s / 3) ≤ -Real.log (8 / ν) := by
          rw [neg_div]; exact neg_le_neg hexp_bound
        calc 4 * Real.exp (-(s ^ 2 / 2) / ((J : ℝ) * σ_sq + b * s / 3))
            ≤ 4 * Real.exp (-Real.log (8 / ν)) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hneg) (by norm_num)
          _ = 4 * (8 / ν)⁻¹ := by rw [Real.exp_neg, Real.exp_log h8_pos]
          _ = ν / 2 := by field_simp; ring
      exact hmono.trans h4exp

/-- **Concentration bound for `e₄` (`\label{eq:e_4}`, `arxiv.tex:1300-1304`)**:
for mutually independent sample pairs `(U j, X j)` each having product law `μU.prod μX`, a jointly
measurable bounded rollout cost `F : E → α → ℝ` with `0 ≤ F u x ≤ C_max` on the support, and
`‖U j ω‖ ≤ r` a.s., the centered empirical average
`Z j ω = (Dhat / r^2) * (F (U j ω) (X j ω) - ∫ x, F (U j ω) x ∂μX) • U j ω` satisfies
`P.real {ω | e_grad / 6 < ‖(J : ℝ)⁻¹ • ∑ j, Z j ω‖} ≤ ν / 2` whenever
`J ≥ 144 * ((Dhat / r * C_max) / e_grad)^2 * log (4 * Dhat / ν)`. -/
theorem measureReal_norm_rollout_centered_gt_le {α : Type*} [MeasurableSpace α]
    {μU : Measure E} {μX : Measure α} [IsProbabilityMeasure μU] [IsProbabilityMeasure μX]
    {J : ℕ} {U : Fin J → Ω → E} {X : Fin J → Ω → α} {F : E → α → ℝ}
    (h_ind : iIndepFun (fun j ω ↦ (U j ω, X j ω)) P)
    (h_law : ∀ j, HasLaw (fun ω ↦ (U j ω, X j ω)) (μU.prod μX) P)
    (hF_meas : Measurable (Function.uncurry F))
    {C_max r e_grad ν : ℝ} {Dhat : ℕ}
    (hC : 0 ≤ C_max) (hr : 0 < r) (he : 0 < e_grad) (hν : ν ∈ Ioo (0 : ℝ) 1) (hD : 1 ≤ Dhat)
    (hU_bdd : ∀ᵐ u ∂μU, ‖u‖ ≤ r)
    (hF_bdd : ∀ᵐ p ∂μU.prod μX, 0 ≤ F p.1 p.2 ∧ F p.1 p.2 ≤ C_max)
    (hJ_ge : 144 * (((Dhat : ℝ) / r * C_max) / e_grad) ^ 2 *
      Real.log (4 * (Dhat : ℝ) / ν) ≤ (J : ℝ)) (hJ_pos : 0 < J) :
    P.real {ω | e_grad / 6 <
      ‖(J : ℝ)⁻¹ • ∑ j : Fin J,
        (((Dhat : ℝ) / r ^ 2) * (F (U j ω) (X j ω) - ∫ x, F (U j ω) x ∂μX)) • U j ω‖} ≤
      ν / 2 := by
  let g : E → ℝ := fun u ↦ ∫ x, F u x ∂μX
  have hg_meas : Measurable g :=
    (hF_meas.stronglyMeasurable.integral_prod_right).measurable
  let Φ : E × α → E := fun p ↦ (((Dhat : ℝ) / r ^ 2) * (F p.1 p.2 - g p.1)) • p.1
  have hΦ_meas : Measurable Φ :=
    (measurable_const.mul (hF_meas.sub (hg_meas.comp measurable_fst))).smul measurable_fst
  let Z : Fin J → Ω → E := fun j ω ↦ Φ (U j ω, X j ω)
  have hZ_ind : iIndepFun Z P := h_ind.comp (fun _ ↦ Φ) (fun _ ↦ hΦ_meas)
  have hZ_meas : ∀ j, AEMeasurable (Z j) P := fun j ↦
    hΦ_meas.comp_aemeasurable (h_law j).aemeasurable
  have hF_ae_u : ∀ᵐ u ∂μU, ∀ᵐ x ∂μX, 0 ≤ F u x ∧ F u x ≤ C_max :=
    Measure.ae_ae_of_ae_prod hF_bdd
  have hg_ae_bdd : ∀ᵐ u ∂μU, 0 ≤ g u ∧ g u ≤ C_max := by
    refine hF_ae_u.mono fun u hu ↦ ?_
    have hFu_meas : Measurable (F u) := hF_meas.comp (measurable_const.prodMk measurable_id)
    have hFu_int : Integrable (F u) μX :=
      Integrable.of_bound hFu_meas.aestronglyMeasurable C_max
        (hu.mono fun x ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1)
    refine ⟨integral_nonneg_of_ae (hu.mono fun x hx ↦ hx.1), ?_⟩
    calc g u ≤ ∫ _ : α, C_max ∂μX :=
          integral_mono_ae hFu_int (integrable_const _) (hu.mono fun x hx ↦ hx.2)
      _ = C_max := by rw [integral_const, probReal_univ, one_smul]
  set M0 : ℝ := ((Dhat : ℝ) / r) * C_max
  have hM0_nn : 0 ≤ M0 := by positivity
  have hΦ_bdd : ∀ᵐ p ∂μU.prod μX, ‖Φ p‖ ≤ M0 := by
    have h1 : ∀ᵐ p ∂μU.prod μX, ‖p.1‖ ≤ r := by
      have hm1 : MeasurableSet {p : E × α | ‖p.1‖ ≤ r} :=
        measurableSet_le (continuous_norm.measurable.comp measurable_fst) measurable_const
      refine (Measure.ae_prod_iff_ae_ae hm1).2 ?_
      filter_upwards [hU_bdd] with u hu
      exact ae_of_all _ fun _ ↦ hu
    have h2 : ∀ᵐ p ∂μU.prod μX, 0 ≤ g p.1 ∧ g p.1 ≤ C_max := by
      have hm2 : MeasurableSet {p : E × α | 0 ≤ g p.1 ∧ g p.1 ≤ C_max} :=
        (measurableSet_le measurable_const (hg_meas.comp measurable_fst)).inter
          (measurableSet_le (hg_meas.comp measurable_fst) measurable_const)
      refine (Measure.ae_prod_iff_ae_ae hm2).2 ?_
      filter_upwards [hg_ae_bdd] with u hu
      exact ae_of_all _ fun _ ↦ hu
    refine (hF_bdd.and (h1.and h2)).mono fun p ⟨⟨hF0, hFC⟩, hu, ⟨hg0, hgC⟩⟩ ↦ ?_
    simp only [Φ, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity :
      (0 : ℝ) ≤ (Dhat : ℝ) / r ^ 2)]
    have habs : |F p.1 p.2 - g p.1| ≤ C_max := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
    calc ((Dhat : ℝ) / r ^ 2 * |F p.1 p.2 - g p.1|) * ‖p.1‖
        ≤ ((Dhat : ℝ) / r ^ 2 * C_max) * r :=
          mul_le_mul (mul_le_mul_of_nonneg_left habs (by positivity)) hu (norm_nonneg _)
            (by positivity)
      _ = M0 := by simp only [M0]; have hr_ne : r ≠ 0 := hr.ne'; field_simp
  have hΦ_int : Integrable Φ (μU.prod μX) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable M0 hΦ_bdd
  have hZ_mean : ∀ j, ∫ ω, Z j ω ∂P = 0 := fun j ↦ by
    have hlaw_int := (h_law j).integral_comp hΦ_meas.aestronglyMeasurable
    change ∫ ω, (Φ ∘ fun ω ↦ (U j ω, X j ω)) ω ∂P = 0
    rw [hlaw_int, integral_prod _ hΦ_int]
    refine integral_eq_zero_of_ae (hF_ae_u.mono fun u hu ↦ ?_)
    have hFu_meas : Measurable (F u) := hF_meas.comp (measurable_const.prodMk measurable_id)
    have hFu_int : Integrable (F u) μX :=
      Integrable.of_bound hFu_meas.aestronglyMeasurable C_max
        (hu.mono fun x ⟨h0, h1⟩ ↦ by rw [Real.norm_of_nonneg h0]; exact h1)
    have hpull : (fun x : α ↦ Φ (u, x)) =
        fun x ↦ (F u x - g u) • (((Dhat : ℝ) / r ^ 2) • u) := by
      ext x; simp only [Φ, smul_smul]; ring_nf
    change ∫ x : α, Φ (u, x) ∂μX = 0
    rw [hpull, integral_smul_const, integral_sub hFu_int (integrable_const _), integral_const,
      probReal_univ, one_smul]
    simp [g]
  have hZ_bdd : ∀ j, ∀ᵐ ω ∂P, ‖Z j ω‖ ≤ 2 * (M0 / 2) := fun j ↦ by
    have hset : MeasurableSet {p : E × α | ‖Φ p‖ ≤ M0} :=
      measurableSet_le hΦ_meas.norm measurable_const
    have hmap := (ae_map_iff (h_law j).aemeasurable hset).1 (by rwa [(h_law j).map_eq])
    exact hmap.mono fun ω hω ↦ by linarith
  have hZ_sq : ∀ j, ∫ ω, ‖Z j ω‖ ^ 2 ∂P ≤ (M0 / 2) ^ 2 := fun j ↦ by
    have hsq_meas : Measurable (fun p : E × α ↦ ‖Φ p‖ ^ 2) := hΦ_meas.norm.pow_const 2
    have hlaw_sq := (h_law j).integral_comp hsq_meas.aestronglyMeasurable
    change ∫ ω, ((fun p : E × α ↦ ‖Φ p‖ ^ 2) ∘ fun ω ↦ (U j ω, X j ω)) ω ∂P ≤ (M0 / 2) ^ 2
    rw [hlaw_sq]
    have hsq_int : Integrable (fun p : E × α ↦ ‖Φ p‖ ^ 2) (μU.prod μX) :=
      Integrable.of_bound hsq_meas.aestronglyMeasurable (M0 ^ 2)
        (hΦ_bdd.mono fun p hp ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          exact pow_le_pow_left₀ (norm_nonneg _) hp 2)
    rw [integral_prod _ hsq_int]
    calc ∫ u, ∫ x, ‖Φ (u, x)‖ ^ 2 ∂μX ∂μU
        ≤ ∫ _ : E, (M0 / 2) ^ 2 ∂μU := by
          refine integral_mono_ae hsq_int.integral_prod_left (integrable_const _)
            ((hU_bdd.and hF_ae_u).mono fun u ⟨hu, hFu⟩ ↦ ?_)
          have hFu_meas : Measurable (F u) := hF_meas.comp (measurable_const.prodMk measurable_id)
          have hpop := integral_sub_mean_sq_le_popoviciu hFu_meas.aemeasurable hC
            (hFu.mono fun x hx ↦ hx.1) (hFu.mono fun x hx ↦ hx.2)
          have hpt : (fun x : α ↦ ‖Φ (u, x)‖ ^ 2) =
              fun x ↦ (((Dhat : ℝ) / r ^ 2) * ‖u‖) ^ 2 * (F u x - g u) ^ 2 := by
            ext x
            simp only [Φ, norm_smul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Dhat : ℝ) / r ^ 2)]
            have hsq : |F u x - g u| ^ 2 = (F u x - g u) ^ 2 := sq_abs _
            nlinarith
          change (∫ x : α, ‖Φ (u, x)‖ ^ 2 ∂μX) ≤ (M0 / 2) ^ 2
          rw [hpt, integral_const_mul]
          have hu_coeff : (((Dhat : ℝ) / r ^ 2) * ‖u‖) ^ 2 ≤ ((Dhat : ℝ) / r) ^ 2 := by
            refine pow_le_pow_left₀ (by positivity) ?_ 2
            calc ((Dhat : ℝ) / r ^ 2) * ‖u‖ ≤ ((Dhat : ℝ) / r ^ 2) * r :=
                  mul_le_mul_of_nonneg_left hu (by positivity)
              _ = (Dhat : ℝ) / r := by have hr_ne : r ≠ 0 := hr.ne'; field_simp
          calc (((Dhat : ℝ) / r ^ 2) * ‖u‖) ^ 2 * ∫ x, (F u x - g u) ^ 2 ∂μX
              ≤ ((Dhat : ℝ) / r) ^ 2 * (C_max / 2) ^ 2 :=
                mul_le_mul hu_coeff hpop (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
            _ = (M0 / 2) ^ 2 := by simp only [M0]; ring
      _ = (M0 / 2) ^ 2 := by rw [integral_const, probReal_univ, one_smul]
  have hJ' : 16 * ((M0 / 2) / (e_grad / 6)) ^ 2 * Real.log (4 * (Dhat : ℝ) / ν) ≤ (J : ℝ) := by
    convert hJ_ge using 1; simp only [M0]; ring
  exact measureReal_norm_zeroMean_avg_gt_le hZ_ind hZ_meas (by positivity) (by positivity) hν hD
    hZ_mean hZ_bdd hZ_sq hJ' hJ_pos

end Concentration

end Papers.arxiv_2303_08431

end
end
