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

public import Papers.arxiv_2303_08431.Landscape
public import Papers.arxiv_2303_08431.PolicyGradientMeasure
public import Papers.arxiv_2303_08431.ZerothOrderEstimator

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Global Convergence of Zeroth-Order Policy Gradient (Theorem 4.8)

This module formalizes Theorem 4.8 from `arXiv:2303.08431v1` under
standard Lean axioms via measurability of unrolled iterates and the Fubini step-peeling convergence
proof (`thm_conv_of_algo` and `thm_conv_of_algo_zoSampleMeasure`), building on the canonical joint
product probability space `ZOSampleSpace` / `zoSampleMeasure`, `radialRetract`, and one-step
contraction from `PolicyGradientMeasure.lean`.

## Main declarations

* `Papers.arxiv_2303_08431.thm_conv_of_algo`: high-probability global convergence of `zoPgIter`
  for any abstract independent identically distributed sample sequence `(U, x₀)`.
* `Papers.arxiv_2303_08431.thm_conv_of_algo_zoSampleMeasure`: instantiation on the canonical
  product probability space `(ZOSampleSpace p n d J M, zoSampleMeasure μ₀ p d J M r)` (Theorem 4.8).

## Source correspondence

* `arxiv.tex`, Section 4.2 (`\label{thm: conv of algo}`,
  lines 675--730), `arXiv:2303.08431v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Filter
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius Topology

namespace Papers.arxiv_2303_08431

/-! ### 1. Step-Peeling Lemma and Theorem 4.8 (`thm_conv_of_algo`) -/

private abbrev Batch (p n d J : ℕ) :=
  Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n)

private def histK {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (η r : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (J : ℕ) :
    ∀ m : ℕ, (Fin m → Batch p n d J) → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ
  | 0, _ => Klin
  | m + 1, h =>
    let Km := histK A B C Q R φ η r T Klin J m (fun k ↦ h k.castSucc)
    let bm := h (Fin.last m)
    pgStep η Km (zoGradEst A B C Q R φ Km r T (fun j ↦ (bm j).1) (fun j ↦ (bm j).2))

private def histGoodSet {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (gradRet : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (η r δ e_grad : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (J : ℕ) :
    ∀ m : ℕ, Set (Fin m → Batch p n d J)
  | 0 => { _h | ‖Klin - Kstar‖ ≤ δ / 3 }
  | m + 1 =>
    { h | (fun k ↦ h k.castSucc) ∈
        histGoodSet A B C Q R φ gradRet Kstar η r δ e_grad T Klin J m ∧
      ‖zoGradEst A B C Q R φ (histK A B C Q R φ η r T Klin J m (fun k ↦ h k.castSucc)) r T
          (fun j ↦ (h (Fin.last m) j).1) (fun j ↦ (h (Fin.last m) j).2) -
        gradRet (histK A B C Q R φ η r T Klin J m (fun k ↦ h k.castSucc))‖ ≤ e_grad ∧
      ‖histK A B C Q R φ η r T Klin J (m + 1) h - Kstar‖ ≤ δ / 3 }

private lemma measurable_zoGradEst {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ)
    (r : ℝ) (T : ℕ) :
    Measurable (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × Batch p n d J ↦
      zoGradEst A B C Q R φ q.1 r T (fun j ↦ (q.2 j).1) (fun j ↦ (q.2 j).2)) := by
  simp only [zoGradEst_def]
  refine Matrix.measurable_iff.mpr fun i s ↦ ?_
  simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦ ?_)
  have hg : Measurable (fun q : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × Batch p n d J ↦
      (q.1 + (q.2 j).1, (q.2 j).2)) :=
    (Matrix.measurable_iff.mpr fun _ _ ↦ (Matrix.measurable_apply.comp measurable_fst).add
      (Matrix.measurable_apply.comp (measurable_fst.comp
        ((measurable_pi_apply j).comp measurable_snd)))).prodMk
      (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd))
  exact (measurable_const.mul
    ((measurable_truncRolloutCost_pair A B C Q R hφ T).comp hg)).mul
      (Matrix.measurable_apply.comp (measurable_fst.comp
        ((measurable_pi_apply j).comp measurable_snd)))

private lemma measurable_histK {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ)
    (η r : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (J : ℕ) :
    ∀ m : ℕ, Measurable (histK A B C Q R φ η r T Klin J m)
  | 0 => measurable_const
  | m + 1 => by
    have hpre : Measurable (fun h : Fin (m + 1) → Batch p n d J ↦
        fun k : Fin m ↦ h k.castSucc) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
    have hm := (measurable_histK A B C Q R hφ η r T Klin J m).comp hpre
    have hgrad := (measurable_zoGradEst A B C Q R hφ r T).comp
      (hm.prodMk (measurable_pi_apply (Fin.last m)))
    simp only [histK, pgStep_def]
    exact Matrix.measurable_iff.mpr fun _ _ ↦
      (Matrix.measurable_apply.comp hm).sub
        (measurable_const.mul (Matrix.measurable_apply.comp hgrad))

private lemma measurableSet_histGoodSet {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ : Continuous φ)
    {gradRet : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hgrad : Measurable gradRet)
    (Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (η r δ e_grad : ℝ) (T : ℕ)
    (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (J : ℕ) :
    ∀ m : ℕ, MeasurableSet (histGoodSet A B C Q R φ gradRet Kstar η r δ e_grad T Klin J m)
  | 0 => by
    change MeasurableSet { _h : Fin 0 → Batch p n d J | ‖Klin - Kstar‖ ≤ δ / 3 }
    by_cases h : ‖Klin - Kstar‖ ≤ δ / 3 <;> simp [h]
  | m + 1 => by
    have hpre : Measurable (fun h : Fin (m + 1) → Batch p n d J ↦ fun k : Fin m ↦ h k.castSucc) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.castSucc
    have hm := (measurable_histK A B C Q R hφ η r T Klin J m).comp hpre
    have hm1 := measurable_histK A B C Q R hφ η r T Klin J (m + 1)
    have hgrad_est := (measurable_zoGradEst A B C Q R hφ r T).comp
      (hm.prodMk (measurable_pi_apply (Fin.last m)))
    have hdiff1 : Measurable (fun h : Fin (m + 1) → Batch p n d J ↦
        zoGradEst A B C Q R φ (histK A B C Q R φ η r T Klin J m (fun k ↦ h k.castSucc)) r T
          (fun j ↦ (h (Fin.last m) j).1) (fun j ↦ (h (Fin.last m) j).2) -
          gradRet (histK A B C Q R φ η r T Klin J m (fun k ↦ h k.castSucc))) :=
      Matrix.measurable_iff.mpr fun _ _ ↦
        (Matrix.measurable_apply.comp hgrad_est).sub (Matrix.measurable_apply.comp (hgrad.comp hm))
    have hdiff2 : Measurable (fun h : Fin (m + 1) → Batch p n d J ↦
        histK A B C Q R φ η r T Klin J (m + 1) h - Kstar) :=
      Matrix.measurable_iff.mpr fun _ _ ↦ (Matrix.measurable_apply.comp hm1).sub measurable_const
    exact ((measurableSet_histGoodSet A B C Q R hφ hgrad Kstar η r δ e_grad T Klin J m).preimage
        hpre).inter ((measurableSet_le (measurable_frobNorm.comp hdiff1) measurable_const).inter
      (measurableSet_le (measurable_frobNorm.comp hdiff2) measurable_const))

private lemma histK_histMap_eq_zoPgIter {n p d J : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (η r : ℝ) (T : ℕ) (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (U : ℕ → Fin J → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (x₀ : ℕ → Fin J → EuclideanSpace ℝ (Fin n)) :
    ∀ m : ℕ, histK A B C Q R φ η r T Klin J m (fun k j ↦ (U k.val j, x₀ k.val j)) =
      zoPgIter A B C Q R φ η r T Klin U x₀ m
  | 0 => by rw [histK, zoPgIter_zero]
  | m + 1 => by
    have ih := histK_histMap_eq_zoPgIter A B C Q R φ η r T Klin U x₀ m
    simp only [histK, zoPgIter_succ, Fin.val_castSucc, Fin.val_last, ih]

private lemma histGoodSet_mem_norm_le {n p d J : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {gradRet : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {η r δ e_grad : ℝ} {T : ℕ} {Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} :
    ∀ {m : ℕ} {h : Fin m → Batch p n d J},
      h ∈ histGoodSet A B C Q R φ gradRet Kstar η r δ e_grad T Klin J m →
      ‖histK A B C Q R φ η r T Klin J m h - Kstar‖ ≤ δ / 3
  | 0, _, hh => hh
  | _ + 1, _, hh => hh.2.2

private lemma histGoodSet_err_le {n p d J : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ}
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {f : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → ℝ}
    {gradC : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {η r δ e_grad μ h_sm : ℝ} {T : ℕ} {Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hδ : 0 < δ) (hμ : 0 < μ) (hh_pos : 0 < h_sm) (hμh : μ ≤ h_sm)
    (hη_pos : 0 < η) (hη_lt : η < 1 / h_sm)
    (hKstar : Kstar ∈ Lambda Klin (δ / 3)) (hgrad_star : gradC Kstar = 0)
    (hquad : ∀ u ∈ Lambda Klin (3 * δ), ∀ v ∈ Lambda Klin (3 * δ),
      (μ / 2) * ‖v - u‖ ^ 2 ≤ f v - f u - policyInnerCLM (gradC u) (v - u) ∧
        f v - f u - policyInnerCLM (gradC u) (v - u) ≤ (h_sm / 2) * ‖v - u‖ ^ 2)
    (hLip : ∀ K₁ ∈ Lambda Klin δ, ∀ K₂ ∈ Lambda Klin δ, ‖gradC K₁ - gradC K₂‖ ≤ h_sm * ‖K₁ - K₂‖)
    (he_le : e_grad ≤ δ * μ / 6) :
    ∀ {m : ℕ} {h : Fin m → Batch p n d J},
      h ∈ histGoodSet A B C Q R φ (fun K ↦ gradC (radialRetract Klin δ K))
        Kstar η r δ e_grad T Klin J m →
      ‖histK A B C Q R φ η r T Klin J m h - Kstar‖ ≤
        (Real.sqrt (1 - η * μ)) ^ m * ‖Klin - Kstar‖ +
          (η * e_grad) * ∑ k ∈ Finset.range m, (Real.sqrt (1 - η * μ)) ^ k
  | 0, _, _ => by simp [histK]
  | m + 1, h, hh => by
    let α := Real.sqrt (1 - η * μ)
    let h_prev : Fin m → Batch p n d J := fun k ↦ h k.castSucc
    let Km := histK A B C Q R φ η r T Klin J m h_prev
    have hprev_good : h_prev ∈ histGoodSet A B C Q R φ (fun K ↦ gradC (radialRetract Klin δ K))
        Kstar η r δ e_grad T Klin J m := hh.1
    have ih := histGoodSet_err_le hδ hμ hh_pos hμh hη_pos hη_lt hKstar hgrad_star hquad hLip he_le
      hprev_good
    have hKm_err : ‖Km - Kstar‖ ≤ δ / 3 := histGoodSet_mem_norm_le hprev_good
    have hKm_lam : Km ∈ Lambda Klin δ := by
      rw [mem_lambda_iff] at hKstar ⊢
      calc ‖Km - Klin‖ = ‖(Km - Kstar) + (Kstar - Klin)‖ := by abel_nf
        _ ≤ ‖Km - Kstar‖ + ‖Kstar - Klin‖ := norm_add_le _ _
        _ ≤ δ / 3 + δ / 3 := add_le_add hKm_err hKstar
        _ ≤ δ := by linarith
    have hgHat : ‖zoGradEst A B C Q R φ Km r T (fun j ↦ (h (Fin.last m) j).1)
          (fun j ↦ (h (Fin.last m) j).2) - gradC Km‖ ≤ e_grad := by
      have hh21 := hh.2.1
      change ‖zoGradEst A B C Q R φ Km r T (fun j ↦ (h (Fin.last m) j).1)
          (fun j ↦ (h (Fin.last m) j).2) - gradC (radialRetract Klin δ Km)‖ ≤ e_grad at hh21
      rwa [radialRetract_eq_self Klin hδ hKm_lam] at hh21
    have hstep := (noisy_pg_step_bound hδ hμ hh_pos hμh hη_pos hη_lt hKstar hgrad_star hquad hLip
      hKm_err he_le hgHat).1
    have hmul := mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg (1 - η * μ))
    have hsum_eq : α * ((η * e_grad) * ∑ k ∈ Finset.range m, α ^ k) =
        (η * e_grad) * ∑ k ∈ Finset.range m, α ^ (k + 1) := by
      rw [mul_left_comm, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ'])
    rw [Finset.sum_range_succ']
    calc ‖histK A B C Q R φ η r T Klin J (m + 1) h - Kstar‖
        ≤ α * ‖Km - Kstar‖ + η * e_grad := hstep
      _ ≤ α * (α ^ m * ‖Klin - Kstar‖ + (η * e_grad) * ∑ k ∈ Finset.range m, α ^ k) +
            η * e_grad := by linarith
      _ = α * α ^ m * ‖Klin - Kstar‖ + α * ((η * e_grad) * ∑ k ∈ Finset.range m, α ^ k) +
            η * e_grad := by ring
      _ = α ^ (m + 1) * ‖Klin - Kstar‖ +
            (η * e_grad) * (∑ k ∈ Finset.range m, α ^ (k + 1) + α ^ 0) := by
          rw [pow_succ', hsum_eq, pow_zero]; ring

private lemma final_cost_gap_of_good {p n d : ℕ}
    {Klin Kstar KM : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {δ μ h_sm η ε e_grad : ℝ} {M : ℕ}
    {f : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → ℝ}
    {gradC : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hM_pos : 1 ≤ M) (hδ : 0 < δ) (hμ : 0 < μ) (hh_pos : 0 < h_sm) (hμh : μ ≤ h_sm)
    (hη_pos : 0 < η) (hη_lt : η < 1 / h_sm) (hε : 0 < ε)
    (hKstar : Kstar ∈ Lambda Klin (δ / 3)) (hgrad_star : gradC Kstar = 0)
    (hquad : ∀ u ∈ Lambda Klin (3 * δ), ∀ v ∈ Lambda Klin (3 * δ),
      (μ / 2) * ‖v - u‖ ^ 2 ≤ f v - f u - policyInnerCLM (gradC u) (v - u) ∧
        f v - f u - policyInnerCLM (gradC u) (v - u) ≤ (h_sm / 2) * ‖v - u‖ ^ 2)
    (hM : (2 / (η * μ)) * Real.log ((δ / 3) * Real.sqrt (2 * h_sm / ε)) ≤ (M : ℝ))
    (he_nn : 0 ≤ e_grad) (he_le : e_grad ≤ (μ / 2) * Real.sqrt (ε / (2 * h_sm)))
    (hKM_ball : ‖KM - Kstar‖ ≤ δ / 3)
    (hKM_err : ‖KM - Kstar‖ ≤
      (Real.sqrt (1 - η * μ)) ^ M * ‖Klin - Kstar‖ +
        (η * e_grad) * ∑ k ∈ Finset.range M, (Real.sqrt (1 - η * μ)) ^ k) :
    f KM - f Kstar < ε := by
  let α := Real.sqrt (1 - η * μ)
  have hημ_pos : 0 < η * μ := mul_pos hη_pos hμ
  have hημ_lt1 : η * μ < 1 :=
    (mul_le_mul_of_nonneg_left hμh hη_pos.le).trans_lt ((lt_div_iff₀ hh_pos).mp hη_lt)
  have h1m_pos : 0 < 1 - η * μ := sub_pos.mpr hημ_lt1
  have hα_nn : 0 ≤ α := Real.sqrt_nonneg _
  have hα_lt1 : α < 1 := by
    rw [show α = Real.sqrt (1 - η * μ) from rfl, Real.sqrt_lt' zero_lt_one]; linarith
  have hterm1 : α ^ M * ‖Klin - Kstar‖ < Real.sqrt (ε / (2 * h_sm)) := by
    have hKlin_star : ‖Klin - Kstar‖ ≤ δ / 3 := by
      rw [norm_sub_rev]; exact mem_lambda_iff.mp hKstar
    refine (sq_lt_sq₀ (mul_nonneg (pow_nonneg hα_nn M) (norm_nonneg _))
      (Real.sqrt_nonneg _)).mp ?_
    rw [Real.sq_sqrt (by positivity), mul_pow, ← pow_mul, mul_comm M 2, pow_mul,
      show α ^ 2 = 1 - η * μ from Real.sq_sqrt h1m_pos.le]
    have hexp_lt : 1 - η * μ < Real.exp (-(η * μ)) := by
      simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hημ_pos.ne')
    have hpow_lt : (1 - η * μ) ^ M < Real.exp (-((M : ℝ) * (η * μ))) := by
      have h1 := pow_lt_pow_left₀ hexp_lt h1m_pos.le (by omega : M ≠ 0)
      rw [← Real.exp_nat_mul] at h1
      simpa [mul_neg, neg_mul] using h1
    let x : ℝ := (δ / 3) * Real.sqrt (2 * h_sm / ε)
    have hx_pos : 0 < x := by positivity
    have hlog_le : 2 * Real.log x ≤ (M : ℝ) * (η * μ) := by
      have h1 := mul_le_mul_of_nonneg_right hM hημ_pos.le
      calc 2 * Real.log x = (2 / (η * μ)) * Real.log x * (η * μ) := by field_simp [hημ_pos.ne']
        _ ≤ (M : ℝ) * (η * μ) := h1
    have hexp_le : Real.exp (-((M : ℝ) * (η * μ))) ≤ (ε / (2 * h_sm)) / (δ / 3) ^ 2 := by
      have hexp_val : Real.exp (-(2 * Real.log x)) = (ε / (2 * h_sm)) / (δ / 3) ^ 2 := by
        rw [show -(2 * Real.log x) = Real.log ((x ^ 2)⁻¹) by
            rw [Real.log_inv, Real.log_pow]; norm_num, Real.exp_log (by positivity)]
        dsimp [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hδ.ne', hh_pos.ne', hε.ne']
      exact (Real.exp_le_exp.mpr (neg_le_neg hlog_le)).trans_eq hexp_val
    have hpow_strict : (1 - η * μ) ^ M * (δ / 3) ^ 2 < ε / (2 * h_sm) := by
      have h1 := mul_lt_mul_of_pos_right (hpow_lt.trans_le hexp_le)
        (sq_pos_of_pos (by positivity : 0 < δ / 3))
      simpa [div_mul_cancel₀ _ (sq_pos_of_pos (by positivity : 0 < δ / 3)).ne'] using h1
    calc (1 - η * μ) ^ M * ‖Klin - Kstar‖ ^ 2
        ≤ (1 - η * μ) ^ M * (δ / 3) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hKlin_star 2)
            (pow_nonneg h1m_pos.le M)
      _ < ε / (2 * h_sm) := hpow_strict
  have hterm2 : (η * e_grad) * ∑ k ∈ Finset.range M, α ^ k ≤ Real.sqrt (ε / (2 * h_sm)) := by
    have h1m_α : η * μ / 2 ≤ 1 - α := by
      have hsq : α ≤ 1 - (η * μ) / 2 := (sq_le_sq₀ hα_nn (by linarith)).mp
        (by rw [show α ^ 2 = 1 - η * μ from Real.sq_sqrt h1m_pos.le]; nlinarith)
      linarith
    have hinv_le : 1 / (1 - α) ≤ 2 / (η * μ) := by
      rw [div_le_div_iff₀ (sub_pos.mpr hα_lt1) (by positivity)]; linarith
    calc (η * e_grad) * ∑ k ∈ Finset.range M, α ^ k
        ≤ (η * e_grad) * (1 / (1 - α)) :=
          mul_le_mul_of_nonneg_left (geom_sum_le_inv hα_nn hα_lt1 M) (by positivity)
      _ ≤ (η * e_grad) * (2 / (η * μ)) := mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 2 * e_grad / μ := by field_simp [hη_pos.ne', hμ.ne']
      _ ≤ 2 * ((μ / 2) * Real.sqrt (ε / (2 * h_sm))) / μ := by gcongr
      _ = Real.sqrt (ε / (2 * h_sm)) := by field_simp [hμ.ne']
  have hKM_lt : ‖KM - Kstar‖ < 2 * Real.sqrt (ε / (2 * h_sm)) := by
    linarith [hKM_err, hterm1, hterm2]
  have hKM_sq : ‖KM - Kstar‖ ^ 2 < 2 * ε / h_sm := by
    have hsq := pow_lt_pow_left₀ hKM_lt (norm_nonneg _) two_ne_zero
    have heq : (2 * Real.sqrt (ε / (2 * h_sm))) ^ 2 = 2 * ε / h_sm := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hh_pos.ne']
    linarith
  have hKstar_3 : Kstar ∈ Lambda Klin (3 * δ) := by rw [mem_lambda_iff] at hKstar ⊢; linarith
  have hKM_3 : KM ∈ Lambda Klin (3 * δ) := by
    rw [mem_lambda_iff] at hKstar ⊢
    calc ‖KM - Klin‖ = ‖(KM - Kstar) + (Kstar - Klin)‖ := by abel_nf
      _ ≤ ‖KM - Kstar‖ + ‖Kstar - Klin‖ := norm_add_le _ _
      _ ≤ 3 * δ := by linarith
  have hup := (hquad Kstar hKstar_3 KM hKM_3).2
  have h0 : policyInnerCLM (gradC Kstar) (KM - Kstar) = 0 := by
    rw [hgrad_star, policyInnerCLM_apply, Matrix.transpose_zero, Matrix.zero_mul, Matrix.trace_zero]
  rw [h0, sub_zero] at hup
  have hbound : (h_sm / 2) * ‖KM - Kstar‖ ^ 2 < ε :=
    (mul_lt_mul_of_pos_left hKM_sq (by positivity)).trans_eq (by field_simp [hh_pos.ne'])
  linarith

private lemma step_peel_prob {n p d J M : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ ℓ' c₁ ρ₁ D₀ σ_x δ h_sm e_grad ν r : ℝ}
    (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ') (hℓ1 : ℓ ≤ 1)
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hc₁ : 1 ≤ c₁) (hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1)
    (hD : 1 ≤ policyDim p n d) (hδ_pos : 0 < δ) (hδ1 : δ ≤ 1) (hh_pos : 0 < h_sm)
    (hμh : σ_x * σ ≤ h_sm) (he_pos : 0 < e_grad) (he_le : e_grad ≤ δ * (σ_x * σ) / 6)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hM_pos : 1 ≤ M)
    {Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hKstar : Kstar ∈ Lambda (linK A B C Q R) (δ / 3)) (hgrad_star : gradC μ₀ A B C Q R φ Kstar = 0)
    (hquad : ∀ u ∈ Lambda (linK A B C Q R) (3 * δ), ∀ v ∈ Lambda (linK A B C Q R) (3 * δ),
      (σ_x * σ / 2) * ‖v - u‖ ^ 2 ≤ costFun μ₀ A B C Q R φ v - costFun μ₀ A B C Q R φ u -
          policyInnerCLM (gradC μ₀ A B C Q R φ u) (v - u) ∧
        costFun μ₀ A B C Q R φ v - costFun μ₀ A B C Q R φ u -
          policyInnerCLM (gradC μ₀ A B C Q R φ u) (v - u) ≤ (h_sm / 2) * ‖v - u‖ ^ 2)
    (hC_cont : ContinuousOn (costFun μ₀ A B C Q R φ) (Lambda (linK A B C Q R) δ))
    (hC_deriv : ∀ K' ∈ interior (Lambda (linK A B C Q R) δ),
      HasFDerivAt (costFun μ₀ A B C Q R φ) (policyInnerCLM (gradC μ₀ A B C Q R φ K')) K')
    (hgrad_lip : ∀ K₁ ∈ Lambda (linK A B C Q R) δ, ∀ K₂ ∈ Lambda (linK A B C Q R) δ,
      ‖gradC μ₀ A B C Q R φ K₁ - gradC μ₀ A B C Q R φ K₂‖ ≤ h_sm * ‖K₁ - K₂‖)
    (htraj : ∀ K' ∈ Lambda (linK A B C Q R) δ, ∀ x₀, ‖x₀‖ ≤ D₀ → ∀ t : ℕ,
      ‖traj A B C φ K' x₀ t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x₀‖)
    (η : ℝ) (hη_pos : 0 < η) (hη_lt : η < 1 / h_sm)
    (hr_pos : 0 < r) (hr_le : r ≤ min (δ / 3) (e_grad / (3 * h_sm)))
    {T : ℕ}
    (hT : (1 / (1 - ρ₁)) * Real.log (6 * (policyDim p n d : ℝ) *
      C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (e_grad * r)) ≤ (T : ℝ))
    (hJ_ge : ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
      Real.log (4 * (policyDim p n d : ℝ) * (M : ℝ) / ν) *
        max (36 * (costFun μ₀ A B C Q R φ Kstar + 2 * h_sm * δ ^ 2) ^ 2)
          (144 * (C_max c₁ ρ₁ (Gamma A B C Q R) D₀) ^ 2) ≤ (J : ℝ))
    {U : ℕ → Fin J → Ω → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {x₀ : ℕ → Fin J → Ω → EuclideanSpace ℝ (Fin n)}
    (h_ind : iIndepFun (fun q : Fin M × Fin J ↦ fun ω ↦ (U q.1.val q.2 ω, x₀ q.1.val q.2 ω)) P)
    (h_law : ∀ m : Fin M, ∀ j : Fin J, HasLaw (fun ω ↦ (U m.val j ω, x₀ m.val j ω))
      ((policySphereMeasure p n d r).prod μ₀) P)
    (m : ℕ) (hm : m < M) :
    ENNReal.ofReal (1 - ν / (M : ℝ)) *
        P ((fun ω (k : Fin m) (j : Fin J) ↦ (U k.val j ω, x₀ k.val j ω)) ⁻¹'
          histGoodSet A B C Q R φ
            (fun K ↦ gradC μ₀ A B C Q R φ (radialRetract (linK A B C Q R) δ K))
            Kstar η r δ e_grad T (linK A B C Q R) J m) ≤
      P ((fun ω (k : Fin (m + 1)) (j : Fin J) ↦ (U k.val j ω, x₀ k.val j ω)) ⁻¹'
        histGoodSet A B C Q R φ
          (fun K ↦ gradC μ₀ A B C Q R φ (radialRetract (linK A B C Q R) δ K))
          Kstar η r δ e_grad T (linK A B C Q R) J (m + 1)) := by
  classical
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hInit).1
  have : IsProbabilityMeasure (policySphereMeasure p n d r) :=
    isProbabilityMeasure_policySphereMeasure hD r
  have hσ : 0 < σ := (costAssump_iff.mp hCost).1
  have hσx : 0 < σ_x := (initDistrAssump_iff.mp hInit).2.2.1
  have hμ_pos : 0 < σ_x * σ := mul_pos hσx hσ
  let Klin := linK A B C Q R
  let gradRet : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
    fun K ↦ gradC μ₀ A B C Q R φ (radialRetract Klin δ K)
  have hgradRet_meas : Measurable gradRet := measurable_gradC_radialRetract hδ_pos hh_pos hgrad_lip
  let histMap : Ω → (Fin m → Batch p n d J) := fun ω k j ↦ (U k.val j ω, x₀ k.val j ω)
  let stepMap : Ω → Batch p n d J := fun ω j ↦ (U m j ω, x₀ m j ω)
  let histMap1 : Ω → (Fin (m + 1) → Batch p n d J) := fun ω k j ↦ (U k.val j ω, x₀ k.val j ω)
  have hae_hist : AEMeasurable histMap P :=
    aemeasurable_pi_iff.mpr fun k ↦ aemeasurable_pi_iff.mpr fun j ↦
      (h_law ⟨k.val, lt_trans k.isLt hm⟩ j).aemeasurable
  have hae_step : AEMeasurable stepMap P :=
    aemeasurable_pi_iff.mpr fun j ↦ (h_law ⟨m, hm⟩ j).aemeasurable
  have hind_hs : IndepFun histMap stepMap P := by
    let S : Finset (Fin M × Fin J) :=
      (Finset.image (fun k : Fin m ↦ (⟨k.val, lt_trans k.isLt hm⟩ : Fin M)) Finset.univ) ×ˢ
        Finset.univ
    let Tset : Finset (Fin M × Fin J) := ({⟨m, hm⟩} : Finset (Fin M)) ×ˢ Finset.univ
    have hST : Disjoint S Tset := by
      rw [Finset.disjoint_left]
      intro ⟨a, b⟩ hS hT
      rcases Finset.mem_image.mp (Finset.mem_product.mp hS).1 with ⟨k, _, hk⟩
      have hk' := Finset.mem_singleton.mp (Finset.mem_product.mp hT).1
      have hval : (⟨k.val, lt_trans k.isLt hm⟩ : Fin M).val = (⟨m, hm⟩ : Fin M).val := by
        rw [hk, ← hk']
      exact absurd hval (Nat.ne_of_lt k.isLt)
    have hind_fin := h_ind.indepFun_finset₀ S Tset hST (fun q ↦ (h_law q.1 q.2).aemeasurable)
    let ψ₁ : (S → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n)) →
        (Fin m → Batch p n d J) :=
      fun g k j ↦ g ⟨(⟨k.val, lt_trans k.isLt hm⟩, j),
        Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), Finset.mem_univ _⟩⟩
    let ψ₂ : (Tset → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ × EuclideanSpace ℝ (Fin n)) →
        Batch p n d J :=
      fun g j ↦ g ⟨(⟨m, hm⟩, j),
        Finset.mem_product.mpr ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩⟩
    have hψ₁ : Measurable ψ₁ :=
      measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hψ₂ : Measurable ψ₂ := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    exact hind_fin.comp hψ₁ hψ₂
  have hmap_prod : P.map (fun ω ↦ (histMap ω, stepMap ω)) =
      (P.map histMap).prod (P.map stepMap) :=
    hind_hs.map_prod_eq_prod_map_map hae_hist hae_step
  let μ_batch : Measure (Batch p n d J) :=
    Measure.pi fun _ : Fin J ↦ (policySphereMeasure p n d r).prod μ₀
  have hstep_map_eq : P.map stepMap = μ_batch := by
    let ι_m : Fin J → Fin M × Fin J := fun j ↦ (⟨m, hm⟩, j)
    have hι_inj : Function.Injective ι_m := fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
    have hpi := (h_ind.precomp hι_inj).map_fun_eq_pi_map fun j ↦ (h_law ⟨m, hm⟩ j).aemeasurable
    have hfac : (fun j : Fin J ↦ P.map (fun ω ↦ (U m j ω, x₀ m j ω))) =
        fun _ : Fin J ↦ (policySphereMeasure p n d r).prod μ₀ :=
      funext fun j ↦ (h_law ⟨m, hm⟩ j).map_eq
    simpa only [stepMap, hfac] using hpi
  let snocFn : (Fin m → Batch p n d J) × Batch p n d J → (Fin (m + 1) → Batch p n d J) :=
    fun q ↦ Fin.snoc q.1 q.2
  have hsnoc_meas : Measurable snocFn := by
    refine measurable_pi_iff.mpr fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k
    · have hlast : (fun q : (Fin m → Batch p n d J) × Batch p n d J ↦ snocFn q (Fin.last m)) =
          Prod.snd := funext fun q ↦ @Fin.snoc_last m (fun _ ↦ Batch p n d J) q.2 q.1
      rw [hlast]; exact measurable_snd
    · have hcast : (fun q : (Fin m → Batch p n d J) × Batch p n d J ↦ snocFn q i.castSucc) =
          fun q ↦ q.1 i := funext fun q ↦ @Fin.snoc_castSucc m (fun _ ↦ Batch p n d J) q.2 q.1 i
      rw [hcast]; exact (measurable_pi_apply i).comp measurable_fst
  let G_m := histGoodSet A B C Q R φ gradRet Kstar η r δ e_grad T Klin J m
  let G_m1 := histGoodSet A B C Q R φ gradRet Kstar η r δ e_grad T Klin J (m + 1)
  have hGm_meas : MeasurableSet G_m :=
    measurableSet_histGoodSet A B C Q R hFeat.continuous hgradRet_meas Kstar η r δ e_grad T Klin
      J m
  have hGm1_meas : MeasurableSet G_m1 :=
    measurableSet_histGoodSet A B C Q R hFeat.continuous hgradRet_meas Kstar η r δ e_grad T Klin
      J (m + 1)
  let pre : Set ((Fin m → Batch p n d J) × Batch p n d J) := snocFn ⁻¹' G_m1
  have hpre_meas : MeasurableSet pre := hGm1_meas.preimage hsnoc_meas
  have hsnoc_eq : ∀ ω : Ω, snocFn (histMap ω, stepMap ω) = histMap1 ω := fun ω ↦ by
    funext k j
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · simp [snocFn, histMap1, stepMap]
    · simp [snocFn, histMap1, histMap]
  have hpre_ω : histMap1 ⁻¹' G_m1 = (fun ω ↦ (histMap ω, stepMap ω)) ⁻¹' pre := by
    ext ω; simp only [Set.mem_preimage, pre, hsnoc_eq]
  have hprob_eq : P (histMap1 ⁻¹' G_m1) =
      ∫⁻ h, μ_batch (Prod.mk h ⁻¹' pre) ∂(P.map histMap) := by
    rw [hpre_ω, ← Measure.map_apply_of_aemeasurable (hae_hist.prodMk hae_step) hpre_meas,
      hmap_prod, hstep_map_eq, Measure.prod_apply hpre_meas]
  have hν_step : ν / (M : ℝ) ∈ Ioo (0 : ℝ) 1 := by
    have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM_pos
    exact ⟨div_pos hν.1 (by positivity), (div_lt_one (by positivity)).2 (by linarith [hν.2])⟩
  have hJ_step : ((policyDim p n d : ℝ) ^ 2 / (e_grad ^ 2 * r ^ 2)) *
      Real.log (4 * (policyDim p n d : ℝ) / (ν / (M : ℝ))) *
        max (36 * (costFun μ₀ A B C Q R φ Kstar + 2 * h_sm * δ ^ 2) ^ 2)
          (144 * (C_max c₁ ρ₁ (Gamma A B C Q R) D₀) ^ 2) ≤ (J : ℝ) := by
    have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hdiv : 4 * (policyDim p n d : ℝ) / (ν / (M : ℝ)) =
        4 * (policyDim p n d : ℝ) * (M : ℝ) / ν := by field_simp [hν.1.ne', hM_ne]
    rwa [hdiv]
  have : IsProbabilityMeasure μ_batch := by dsimp [μ_batch]; infer_instance
  have hslice_lb : ∀ h ∈ G_m, ENNReal.ofReal (1 - ν / (M : ℝ)) ≤ μ_batch (Prod.mk h ⁻¹' pre) :=
    fun h hh ↦ by
      let Km := histK A B C Q R φ η r T Klin J m h
      have hKm_err : ‖Km - Kstar‖ ≤ δ / 3 := histGoodSet_mem_norm_le hh
      have hKm_lam23 : Km ∈ Lambda Klin (2 * δ / 3) := by
        rw [mem_lambda_iff] at hKstar ⊢
        calc ‖Km - Klin‖ = ‖(Km - Kstar) + (Kstar - Klin)‖ := by abel_nf
          _ ≤ ‖Km - Kstar‖ + ‖Kstar - Klin‖ := norm_add_le _ _
          _ ≤ δ / 3 + δ / 3 := add_le_add hKm_err hKstar
          _ = 2 * δ / 3 := by ring
      have hKm_lam1 : Km ∈ Lambda Klin δ := by rw [mem_lambda_iff] at hKm_lam23 ⊢; linarith
      let goodB : Set (Batch p n d J) :=
        { b | ‖zoGradEst A B C Q R φ Km r T (fun j ↦ (b j).1) (fun j ↦ (b j).2) -
          gradC μ₀ A B C Q R φ Km‖ ≤ e_grad }
      have hsub_slice : goodB ⊆ Prod.mk h ⁻¹' pre := fun b hb ↦ by
        let hbSnoc : Fin (m + 1) → Batch p n d J := Fin.snoc h b
        change (fun k ↦ hbSnoc k.castSucc) ∈ G_m ∧
          ‖zoGradEst A B C Q R φ (histK A B C Q R φ η r T Klin J m (fun k ↦ hbSnoc k.castSucc)) r T
              (fun j ↦ (hbSnoc (Fin.last m) j).1) (fun j ↦ (hbSnoc (Fin.last m) j).2) -
            gradRet (histK A B C Q R φ η r T Klin J m (fun k ↦ hbSnoc k.castSucc))‖ ≤ e_grad ∧
          ‖histK A B C Q R φ η r T Klin J (m + 1) hbSnoc - Kstar‖ ≤ δ / 3
        have hcast : (fun k : Fin m ↦ hbSnoc k.castSucc) = h :=
          funext fun k ↦ @Fin.snoc_castSucc m (fun _ ↦ Batch p n d J) b h k
        have hlast : hbSnoc (Fin.last m) = b := @Fin.snoc_last m (fun _ ↦ Batch p n d J) b h
        have hgrad_eq : gradRet Km = gradC μ₀ A B C Q R φ Km := by
          dsimp [gradRet]; rw [radialRetract_eq_self Klin hδ_pos hKm_lam1]
        have hnext : ‖histK A B C Q R φ η r T Klin J (m + 1) hbSnoc - Kstar‖ ≤ δ / 3 := by
          change ‖pgStep η (histK A B C Q R φ η r T Klin J m (fun k ↦ hbSnoc k.castSucc))
              (zoGradEst A B C Q R φ
                (histK A B C Q R φ η r T Klin J m (fun k ↦ hbSnoc k.castSucc)) r T
                (fun j ↦ (hbSnoc (Fin.last m) j).1) (fun j ↦ (hbSnoc (Fin.last m) j).2)) -
              Kstar‖ ≤ δ / 3
          rw [hcast, hlast]
          exact (noisy_pg_step_bound hδ_pos hμ_pos hh_pos hμh hη_pos hη_lt hKstar hgrad_star hquad
            hgrad_lip hKm_err he_le hb).2
        refine ⟨?_, ?_, hnext⟩
        · simpa only [hcast] using hh
        · have hb' : ‖zoGradEst A B C Q R φ Km r T (fun j ↦ (b j).1) (fun j ↦ (b j).2) -
              gradC μ₀ A B C Q R φ Km‖ ≤ e_grad := hb
          simpa only [hcast, hlast, Km, hgrad_eq] using hb'
      have hind_b : iIndepFun (fun j (b : Batch p n d J) ↦ ((b j).1, (b j).2)) μ_batch := by
        dsimp only [μ_batch]
        exact iIndepFun_pi (μ := fun _ : Fin J ↦ (policySphereMeasure p n d r).prod μ₀)
          (fun _ ↦ measurable_id.aemeasurable)
      have hlaw_b : ∀ j : Fin J, HasLaw (fun b : Batch p n d J ↦ ((b j).1, (b j).2))
          ((policySphereMeasure p n d r).prod μ₀) μ_batch := fun j ↦ by
        dsimp only [μ_batch]
        exact (measurePreserving_eval (μ := fun _ : Fin J ↦
          (policySphereMeasure p n d r).prod μ₀) j).hasLaw
      have hzo := zoGradEst_error_bound A B C Q R hCost hFeat hℓ1 hInit hc₁ hρ₁ hD hδ_pos hδ1
        hh_pos he_pos hν_step hKm_lam23 hKstar hgrad_star hC_cont hC_deriv hgrad_lip htraj hr_pos
        hr_le hT hJ_step hind_b hlaw_b
      have hof : ENNReal.ofReal (1 - ν / (M : ℝ)) ≤
          ENNReal.ofReal (μ_batch.real (Prod.mk h ⁻¹' pre)) :=
        ENNReal.ofReal_le_ofReal (hzo.trans (measureReal_mono hsub_slice))
      rwa [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ_batch _)] at hof
  have hint_lb : ∫⁻ h, G_m.indicator (fun _ ↦ ENNReal.ofReal (1 - ν / (M : ℝ))) h ∂(P.map histMap) ≤
      ∫⁻ h, μ_batch (Prod.mk h ⁻¹' pre) ∂(P.map histMap) := by
    refine lintegral_mono fun h ↦ ?_
    by_cases hh : h ∈ G_m
    · simp only [Set.indicator_of_mem hh]; exact hslice_lb h hh
    · simp [Set.indicator_of_notMem hh]
  rw [lintegral_indicator hGm_meas, setLIntegral_const,
    Measure.map_apply_of_aemeasurable hae_hist hGm_meas] at hint_lb
  exact hint_lb.trans_eq hprob_eq.symm

/-- **Theorem 4.8 (`\label{thm: conv of algo}`, `arxiv.tex:678-730`)**:
Under the repaired landscape conditions of Theorem 4.7 (`thm_landscape_repaired`), given
`Kstar ∈ Lambda (linK A B C Q R) (δ / 3)` minimizing `costFun` on `Omega A B C c₁ ρ₁ c₂`, target
accuracy `ε > 0`, failure tolerance `ν ∈ (0, 1)`, step size `0 < η < 1 / h`, iteration count
`M ≥ (2 / (η * μ)) * log ((δ / 3) * √(2 * h / ε))`, perturbation radius
`0 < r ≤ min (δ / 3) (e_grad / (3 * h))`, rollout horizon
`T ≥ (1 / (1 - ρ₁)) * log (6 * D̂ * C_max / (e_grad * r))`, and batch size
`J ≥ (D̂^2 / (e_grad^2 * r^2)) * log (4 * D̂ * M / ν) * max (36 (C(K*) + 2 h δ^2)^2) (144 C_max^2)`,
with independent batches `(U m j, x₀ m j) ∼ (policySphereMeasure p n d r) × μ₀` across `m < M` and
`j < J`, the final iterate `zoPgIter ... M` satisfies
`costFun ... (zoPgIter ... M) - costFun ... Kstar < ε` with probability at least `1 - ν`. -/
theorem thm_conv_of_algo {n p d : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ ℓ' D₀ σ_x c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ δ : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hCtrl : InitAssump A B)
    (hc₁Lin : 1 ≤ c₁Lin) (hρ₁Lin : ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1) (hc₂Lin : 1 ≤ c₂Lin)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin)
    (hc₁ : 2 * c₁Lin ≤ c₁) (hρ₁_ge : (ρ₁Lin + 1) / 2 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1)
    (hc₂ : 2 * c₂Lin ≤ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hδ_pos : 0 < δ)
    (hδ_omega : 3 * δ ≤ min ((1 - ρ₁) / (2 * Gamma A B C Q R * c₁Lin))
      (c₂Lin / Gamma A B C Q R))
    (hδ_inv : 3 * δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (h_lin_step : 2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ *
      C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * (3 * δ) ≤ (σ_x * σ) / 4)
    (h_nl_step_delta : Gamma A B C Q R ^ 2 * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * (3 * δ) ≤ (σ_x * σ) / 8)
    (h_nl_step_eta0 : Gamma A B C Q R * nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ ≤ (σ_x * σ) / 8)
    (h_glob_quad : nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      Gamma A B C Q R ^ 2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) / 2)
    (h_glob_lin : nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      Gamma A B C Q R * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) * δ / 6)
    {Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hKstar : Kstar ∈ Lambda (linK A B C Q R) (δ / 3))
    (hKstar_min : IsMinOn (costFun μ₀ A B C Q R φ) (Omega A B C c₁ ρ₁ c₂) Kstar)
    {ε ν η r : ℝ} {M T J : ℕ}
    (hε : 0 < ε) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hη_pos : 0 < η)
    (hη_lt : η < 1 / smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀)
    (hM : (2 / (η * (σ_x * σ))) *
      Real.log ((δ / 3) * Real.sqrt (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ / ε)) ≤ (M : ℝ))
    (hr_pos : 0 < r)
    (hr_le : r ≤ min (δ / 3) (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
      Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) /
      (3 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀)))
    (hT : (1 / (1 - ρ₁)) * Real.log (6 * (policyDim p n d : ℝ) *
      C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
      Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) * r)) ≤ (T : ℝ))
    (hJ : ((policyDim p n d : ℝ) ^ 2 / (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
      Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) ^ 2 * r ^ 2)) *
      Real.log (4 * (policyDim p n d : ℝ) * (M : ℝ) / ν) *
      max (36 * (costFun μ₀ A B C Q R φ Kstar +
        2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ * δ ^ 2) ^ 2)
        (144 * (C_max c₁ ρ₁ (Gamma A B C Q R) D₀) ^ 2) ≤ (J : ℝ))
    {U : ℕ → Fin J → Ω → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    {x₀ : ℕ → Fin J → Ω → EuclideanSpace ℝ (Fin n)}
    (h_ind : iIndepFun (fun q : Fin M × Fin J ↦ fun ω ↦ (U q.1.val q.2 ω, x₀ q.1.val q.2 ω)) P)
    (h_law : ∀ m : Fin M, ∀ j : Fin J, HasLaw (fun ω ↦ (U m.val j ω, x₀ m.val j ω))
      ((policySphereMeasure p n d r).prod μ₀) P) :
    1 - ν ≤ P.real {ω | costFun μ₀ A B C Q R φ
      (zoPgIter A B C Q R φ η r T (linK A B C Q R) (fun m j ↦ U m j ω) (fun m j ↦ x₀ m j ω) M) -
      costFun μ₀ A B C Q R φ Kstar < ε} := by
  let Klin := linK A B C Q R
  let Γ := Gamma A B C Q R
  let μ := σ_x * σ
  let h_sm := smoothConst c₁ ρ₁ Γ D₀
  let e_grad := min (δ * μ / 6) ((μ / 2) * Real.sqrt (ε / (2 * h_sm)))
  obtain ⟨⟨hLam_om, hδ13, hℓ1⟩, _, ⟨hquad, hLip⟩, ⟨K₀, ⟨hK₀_mem, _, hgrad_K₀⟩, _⟩⟩ :=
    thm_landscape_repaired hn hp hCost hFeat hInit hCtrl hc₁Lin hρ₁Lin hc₂Lin hlinK hc₁ hρ₁_ge
      hρ₁_lt hc₂ hℓ hδ_pos hδ_omega hδ_inv h_lin_step h_nl_step_delta h_nl_step_eta0
      h_glob_quad h_glob_lin
  have hΓ1 : 1 ≤ Γ := one_le_gamma A B C Q R
  have hc₁_ge : 1 ≤ c₁ := by linarith
  have hc₂_ge : 1 ≤ c₂ := by linarith
  have hρ₁ : ρ₁ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hρ₁Lin.1], hρ₁_lt⟩
  have hD₀ : 0 < D₀ := (initDistrAssump_iff.mp hInit).2.1
  have hσx : 0 < σ_x := (initDistrAssump_iff.mp hInit).2.2.1
  have hσ : 0 < σ := (costAssump_iff.mp hCost).1
  have hμ_pos : 0 < μ := mul_pos hσx hσ
  have hh_pos : 0 < h_sm := smoothConst_pos (zero_lt_one.trans_le hc₁_ge) hρ₁_lt
    (zero_lt_one.trans_le hΓ1) hD₀
  have hμ_le_h : μ ≤ h_sm := (mu_le_smoothConst A C hn hp hCost hFeat hInit hc₁_ge hρ₁).trans
    (by linarith [hh_pos])
  have hKstar_3 : Kstar ∈ Lambda Klin (3 * δ) := by rw [mem_lambda_iff] at hKstar ⊢; linarith
  have hK₀_3 : K₀ ∈ Lambda Klin (3 * δ) := by rw [mem_lambda_iff] at hK₀_mem ⊢; linarith
  have hKstar_eq : Kstar = K₀ := by
    have hlow := (hquad K₀ hK₀_3 Kstar hKstar_3).1
    have h0 : policyInnerCLM (gradC μ₀ A B C Q R φ K₀) (Kstar - K₀) = 0 := by
      rw [hgrad_K₀, policyInnerCLM_apply, Matrix.transpose_zero, Matrix.zero_mul,
        Matrix.trace_zero]
    rw [h0, sub_zero] at hlow
    have hle1 : costFun μ₀ A B C Q R φ Kstar ≤ costFun μ₀ A B C Q R φ K₀ :=
      hKstar_min (hLam_om hK₀_3)
    have hsq0 : ‖Kstar - K₀‖ ^ 2 ≤ 0 := by nlinarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _))))
  have hgrad_star : gradC μ₀ A B C Q R φ Kstar = 0 := by rw [hKstar_eq, hgrad_K₀]
  rcases Nat.eq_zero_or_pos M with rfl | hM_pos
  · have hlog_le0 : Real.log ((δ / 3) * Real.sqrt (2 * h_sm / ε)) ≤ 0 := by
      rw [Nat.cast_zero] at hM; exact nonpos_of_mul_nonpos_right hM (by positivity)
    have hx_le1 : (δ / 3) * Real.sqrt (2 * h_sm / ε) ≤ 1 := by
      rwa [Real.log_nonpos_iff (by positivity)] at hlog_le0
    have hx_sq : (δ / 3) ^ 2 * (2 * h_sm / ε) ≤ 1 := by
      have hsq := pow_le_pow_left₀ (by positivity) hx_le1 2
      rwa [mul_pow, Real.sq_sqrt (by positivity), one_pow] at hsq
    have hgap_lt : costFun μ₀ A B C Q R φ Klin - costFun μ₀ A B C Q R φ Kstar < ε := by
      have hKlin_3 : Klin ∈ Lambda Klin (3 * δ) := by
        rw [mem_lambda_iff, sub_self, norm_zero]; positivity
      have hup := (hquad Kstar hKstar_3 Klin hKlin_3).2
      have h0 : policyInnerCLM (gradC μ₀ A B C Q R φ Kstar) (Klin - Kstar) = 0 := by
        rw [hgrad_star, policyInnerCLM_apply, Matrix.transpose_zero, Matrix.zero_mul,
          Matrix.trace_zero]
      rw [h0, sub_zero] at hup
      have hnorm : ‖Klin - Kstar‖ ≤ δ / 3 := by
        rw [norm_sub_rev]; exact mem_lambda_iff.mp hKstar
      have h1 : (h_sm / 2) * ‖Klin - Kstar‖ ^ 2 ≤ (h_sm / 2) * (δ / 3) ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnorm 2) (by positivity)
      have h2 : (δ / 3) ^ 2 * (2 * h_sm) ≤ ε := by
        have hmul := mul_le_mul_of_nonneg_right hx_sq hε.le
        rwa [mul_assoc, div_mul_cancel₀ _ hε.ne', one_mul] at hmul
      linarith
    have huniv : {ω : Ω | costFun μ₀ A B C Q R φ (zoPgIter A B C Q R φ η r T Klin
        (fun m j ↦ U m j ω) (fun m j ↦ x₀ m j ω) 0) -
        costFun μ₀ A B C Q R φ Kstar < ε} = Set.univ := by
      ext ω; simp only [zoPgIter_zero, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hgap_lt
    rw [huniv, probReal_univ]; linarith [hν.1]
  have hD : 1 ≤ policyDim p n d := by
    rw [policyDim_def]; exact Nat.mul_pos hp (Nat.add_pos_left hn d)
  have hδ1 : δ ≤ 1 := hδ13.trans (by norm_num)
  have he_pos : 0 < e_grad := lt_min (by positivity) (by positivity)
  have he_le1 : e_grad ≤ δ * μ / 6 := min_le_left _ _
  have he_le2 : e_grad ≤ (μ / 2) * Real.sqrt (ε / (2 * h_sm)) := min_le_right _ _
  have hsub_lam : Lambda Klin δ ⊆ Lambda Klin (3 * δ) := fun K' hK' ↦ by
    rw [mem_lambda_iff] at hK' ⊢; linarith
  have hLam_om1 : Lambda Klin δ ⊆ Omega A B C c₁ ρ₁ c₂ := hsub_lam.trans hLam_om
  have hlin_om : Klin ∈ Omega A B C c₁ ρ₁ c₂ :=
    linK_mem_omega hlinK hc₁Lin hρ₁Lin hc₁ hc₂ hρ₁_ge hρ₁_lt
  have hδ_inv1 : δ ≤ 1 / (c₁ * Γ) := by linarith
  have hctrl : Matrix.IsControllable A B := initAssump_iff.mp hCtrl
  have hC_cont : ContinuousOn (costFun μ₀ A B C Q R φ) (Lambda Klin δ) :=
    continuousOn_costFun_lambda hCost hFeat hInit hctrl hc₁_ge hc₂_ge hρ₁ hℓ hLam_om1 hlin_om
      hδ_inv1
  have hC_deriv : ∀ K' ∈ interior (Lambda Klin δ),
      HasFDerivAt (costFun μ₀ A B C Q R φ) (policyInnerCLM (gradC μ₀ A B C Q R φ K')) K' :=
    fun K' hK' ↦ hasFDerivAt_costFun hCost hFeat hInit hctrl hc₁_ge hc₂_ge hρ₁ hℓ hLam_om1 hlin_om
      hδ_inv1 hK'
  have htraj : ∀ K' ∈ Lambda Klin δ, ∀ x, ‖x‖ ≤ D₀ → ∀ t : ℕ,
      ‖traj A B C φ K' x t‖ ≤ (2 * c₁) * ((ρ₁ + 1) / 2) ^ t * ‖x‖ :=
    fun K' hK' x _ t ↦ traj_norm_le hFeat hc₁_ge hρ₁ (hLam_om1 hK') hℓ x t
  let gradRet : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ → Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
    fun K ↦ gradC μ₀ A B C Q R φ (radialRetract Klin δ K)
  let ev : ℕ → Set Ω := fun m ↦
    (fun ω (k : Fin m) (j : Fin J) ↦ (U k.val j ω, x₀ k.val j ω)) ⁻¹'
      histGoodSet A B C Q R φ gradRet Kstar η r δ e_grad T Klin J m
  have h1m_nn : 0 ≤ 1 - ν / (M : ℝ) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.2 hM_pos
    have h2 : ν / (M : ℝ) ≤ 1 := (div_le_one (by positivity)).2 (by linarith [hν.2])
    linarith
  have hpeel : ∀ m ≤ M, ENNReal.ofReal ((1 - ν / (M : ℝ)) ^ m) ≤ P (ev m) := by
    intro m hm_le
    induction m with
    | zero =>
      have h0 : ev 0 = Set.univ := by
        ext ω
        simp only [ev, Set.mem_preimage, histGoodSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        rw [norm_sub_rev]; exact mem_lambda_iff.mp hKstar
      rw [pow_zero, ENNReal.ofReal_one, h0, measure_univ]
    | succ m ih =>
      have hm_lt : m < M := hm_le
      have hstep := step_peel_prob A B C Q R hCost hFeat hℓ1 hInit hc₁_ge hρ₁ hD hδ_pos hδ1
        hh_pos hμ_le_h he_pos he_le1 hν hM_pos hKstar hgrad_star hquad hC_cont hC_deriv hLip
        htraj η hη_pos hη_lt hr_pos hr_le hT hJ h_ind h_law m hm_lt
      rw [pow_succ', ENNReal.ofReal_mul h1m_nn]
      exact (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hm_lt)) zero_le).trans hstep
  have hM_real : (1 - ν / (M : ℝ)) ^ M ≤ P.real (ev M) := by
    have htoReal := ENNReal.toReal_mono (measure_ne_top P (ev M)) (hpeel M le_rfl)
    rwa [ENNReal.toReal_ofReal (pow_nonneg h1m_nn M), ← measureReal_def] at htoReal
  have hbern : 1 - ν ≤ (1 - ν / (M : ℝ)) ^ M := by
    have hM_ne : (M : ℝ) ≠ 0 := by positivity
    have hpow := one_add_mul_le_pow (by linarith : -2 ≤ -(ν / (M : ℝ))) M
    rwa [show 1 + (M : ℝ) * -(ν / (M : ℝ)) = 1 - ν by field_simp [hM_ne]; ring,
      show 1 + -(ν / (M : ℝ)) = 1 - ν / (M : ℝ) by ring] at hpow
  have hsub_target : ev M ⊆ {ω | costFun μ₀ A B C Q R φ (zoPgIter A B C Q R φ η r T Klin
      (fun m j ↦ U m j ω) (fun m j ↦ x₀ m j ω) M) -
      costFun μ₀ A B C Q R φ Kstar < ε} := fun ω hω ↦ by
    have hM_ball : ‖zoPgIter A B C Q R φ η r T Klin (fun m j ↦ U m j ω) (fun m j ↦ x₀ m j ω) M -
        Kstar‖ ≤ δ / 3 := by
      rw [← histK_histMap_eq_zoPgIter A B C Q R φ η r T Klin]; exact histGoodSet_mem_norm_le hω
    have hM_err : ‖zoPgIter A B C Q R φ η r T Klin (fun m j ↦ U m j ω) (fun m j ↦ x₀ m j ω) M -
        Kstar‖ ≤
        (Real.sqrt (1 - η * μ)) ^ M * ‖Klin - Kstar‖ +
          (η * e_grad) * ∑ k ∈ Finset.range M, (Real.sqrt (1 - η * μ)) ^ k := by
      rw [← histK_histMap_eq_zoPgIter A B C Q R φ η r T Klin]
      exact histGoodSet_err_le hδ_pos hμ_pos hh_pos hμ_le_h hη_pos hη_lt hKstar hgrad_star hquad
        hLip he_le1 hω
    exact final_cost_gap_of_good hM_pos hδ_pos hμ_pos hh_pos hμ_le_h hη_pos hη_lt hε hKstar
      hgrad_star hquad hM he_pos.le he_le2 hM_ball hM_err
  exact (hbern.trans hM_real).trans (measureReal_mono hsub_target)

/-- **Theorem 4.8 on the Canonical Product Probability Space (`zoSampleMeasure`)**:
instantiation of `thm_conv_of_algo` on `(ZOSampleSpace p n d J M, zoSampleMeasure μ₀ p d J M r)`
with sample projections `zoSampleU` and `zoSampleX0`. -/
theorem thm_conv_of_algo_zoSampleMeasure {n p d : ℕ}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {σ ℓ ℓ' D₀ σ_x c₁Lin ρ₁Lin c₂Lin c₁ ρ₁ c₂ δ : ℝ}
    (hn : 1 ≤ n) (hp : 1 ≤ p) (hCost : CostAssump B Q R σ) (hFeat : FeatureAssump φ ℓ ℓ')
    (hInit : InitDistrAssump μ₀ φ D₀ σ_x) (hCtrl : InitAssump A B)
    (hc₁Lin : 1 ≤ c₁Lin) (hρ₁Lin : ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1) (hc₂Lin : 1 ≤ c₂Lin)
    (hlinK : linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin)
    (hc₁ : 2 * c₁Lin ≤ c₁) (hρ₁_ge : (ρ₁Lin + 1) / 2 ≤ ρ₁) (hρ₁_lt : ρ₁ < 1)
    (hc₂ : 2 * c₂Lin ≤ c₂) (hℓ : c₁ * c₂ * ℓ ≤ (1 - ρ₁) / 4) (hδ_pos : 0 < δ)
    (hδ_omega : 3 * δ ≤ min ((1 - ρ₁) / (2 * Gamma A B C Q R * c₁Lin))
      (c₂Lin / Gamma A B C Q R))
    (hδ_inv : 3 * δ ≤ 1 / (c₁ * Gamma A B C Q R))
    (h_lin_step : 2 * C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ *
      C_E c₁ ρ₁ c₂ (Gamma A B C Q R) * (3 * δ) ≤ (σ_x * σ) / 4)
    (h_nl_step_delta : Gamma A B C Q R ^ 2 * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ * (3 * δ) ≤ (σ_x * σ) / 8)
    (h_nl_step_eta0 : Gamma A B C Q R * nlScale B C (linK A B C Q R) *
      L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      C_1 c₁ ρ₁ (Gamma A B C Q R) D₀ ≤ (σ_x * σ) / 8)
    (h_glob_quad : nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      Gamma A B C Q R ^ 2 * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) / 2)
    (h_glob_lin : nlScale B C (linK A B C Q R) * L_G_scaled c₁ ρ₁ c₂ (Gamma A B C Q R) D₀ ℓ ℓ' *
      Gamma A B C Q R * (2 * c₁) ^ 2 * D₀ ^ 2 / (1 - (ρ₁ + 1) / 2) ≤ (σ_x * σ) * δ / 6)
    {Kstar : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hKstar : Kstar ∈ Lambda (linK A B C Q R) (δ / 3))
    (hKstar_min : IsMinOn (costFun μ₀ A B C Q R φ) (Omega A B C c₁ ρ₁ c₂) Kstar)
    {ε ν η r : ℝ} {M T J : ℕ}
    (hε : 0 < ε) (hν : ν ∈ Set.Ioo (0 : ℝ) 1) (hη_pos : 0 < η)
    (hη_lt : η < 1 / smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀)
    (hM : (2 / (η * (σ_x * σ))) *
      Real.log ((δ / 3) * Real.sqrt (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ / ε)) ≤ (M : ℝ))
    (hr_pos : 0 < r)
    (hr_le : r ≤ min (δ / 3) (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
      Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) /
      (3 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀)))
    (hT : (1 / (1 - ρ₁)) * Real.log (6 * (policyDim p n d : ℝ) *
      C_max c₁ ρ₁ (Gamma A B C Q R) D₀ / (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
      Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) * r)) ≤ (T : ℝ))
    (hJ : ((policyDim p n d : ℝ) ^ 2 / (min (δ * (σ_x * σ) / 6) (((σ_x * σ) / 2) *
      Real.sqrt (ε / (2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀))) ^ 2 * r ^ 2)) *
      Real.log (4 * (policyDim p n d : ℝ) * (M : ℝ) / ν) *
      max (36 * (costFun μ₀ A B C Q R φ Kstar +
        2 * smoothConst c₁ ρ₁ (Gamma A B C Q R) D₀ * δ ^ 2) ^ 2)
        (144 * (C_max c₁ ρ₁ (Gamma A B C Q R) D₀) ^ 2) ≤ (J : ℝ)) :
    1 - ν ≤ (zoSampleMeasure μ₀ p d J M r).real
      {ω | costFun μ₀ A B C Q R φ
        (zoPgIter A B C Q R φ η r T (linK A B C Q R)
          (fun m j ↦ zoSampleU ω m j) (fun m j ↦ zoSampleX0 ω m j) M) -
        costFun μ₀ A B C Q R φ Kstar < ε} := by
  have : IsProbabilityMeasure μ₀ := (initDistrAssump_iff.mp hInit).1
  have hD : 1 ≤ policyDim p n d := by
    rw [policyDim_def]; exact Nat.mul_pos hp (Nat.add_pos_left hn d)
  have : IsProbabilityMeasure (zoSampleMeasure μ₀ p d J M r) :=
    isProbabilityMeasure_zoSampleMeasure μ₀ hD J M r
  exact thm_conv_of_algo hn hp hCost hFeat hInit hCtrl hc₁Lin hρ₁Lin hc₂Lin hlinK hc₁ hρ₁_ge
    hρ₁_lt hc₂ hℓ hδ_pos hδ_omega hδ_inv h_lin_step h_nl_step_delta h_nl_step_eta0 h_glob_quad
    h_glob_lin hKstar hKstar_min hε hν hη_pos hη_lt hM hr_pos hr_le hT hJ
    (iIndepFun_zoSampleMeasure μ₀ hD J M r) (hasLaw_zoSampleMeasure μ₀ hD J M r)

end Papers.arxiv_2303_08431

end
end
