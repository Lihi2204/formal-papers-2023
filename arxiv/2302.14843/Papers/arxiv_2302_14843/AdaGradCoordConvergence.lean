module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zijian Liu, Ta Duy Nguyen, Thien Hang
   Nguyen, Alina Ene, Huy Lê Nguyen, "High Probability Convergence of Stochastic Gradient
   Methods", arXiv:2302.14843, https://arxiv.org/abs/2302.14843. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_14843.AdaGradCoord

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Coordinate-wise AdaGrad in the Non-Convex Setting: Convergence, Erratum Repair, and Witness

This module completes the formalization of coordinate-wise AdaGrad (Algorithm 5) in the smooth
non-convex regime from `arXiv:2302.14843`:

- `Papers.arxiv_2302_14843.adagrad_coord_bT_norm_det_le`,
  `Papers.arxiv_2302_14843.adagrad_coord_bound_on_bT_norm_sharp`,
  `Papers.arxiv_2302_14843.adagrad_coord_bound_on_bT_norm`: repaired high-probability upper
  bounds on `‖b_T‖_1` (`adagrad-coord-nonconvex-analysis.tex:144-150`, repairing `4 η^2 L` to
  `4 η L`).
- `Papers.arxiv_2302_14843.adaGradCoordR`, `Papers.arxiv_2302_14843.adaGradCoordG`,
  `Papers.arxiv_2302_14843.adagrad_coord_nonconvex`: explicit non-asymptotic high-probability
  convergence theorem (`thm:adagrad-coord-nonconvex`, `adagrad-nonconvex-main-body.tex:87-102`).
- `Papers.arxiv_2302_14843.adagrad_coord_bound_on_bT_literal_false`: concrete `d = 1, T = 2`
  Rademacher counterexample refuting the literal `4 η^2 L` formula of
  `adagrad-coord-nonconvex-analysis.tex:144-150` under all standing and local hypotheses.
- `Papers.arxiv_2302_14843.adagrad_coord_nonconvex_witness`: non-vacuity witness instantiating
  all hypotheses of `adagrad_coord_nonconvex` on `EuclideanSpace ℝ (Fin 1)` with
  `rademacherProdMeasure T`.

All results are proved under standard Lean axioms.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Finset
open scoped ENNReal InnerProductSpace MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2302_14843

/-! ### Repaired `‖b_T‖_1` Bounds -/

section NormBTBound

/-- Lower bound `b_{T,i} - b_{0,i} ≤ ∑_{t=1}^T hn_{t,i}^2 / b_{t,i}` for each coordinate `i`. -/
private lemma sub_le_sum_hn_sq_div_adaGradCoordB {d : ℕ} {Ω : Type*} {b0 : Fin d → ℝ}
    (hn : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (T : ℕ) (ω : Ω) {i : Fin d} (hb0 : 0 < b0 i) :
    adaGradCoordB b0 hn T ω i - b0 i ≤
      ∑ t ∈ Finset.Icc 1 T, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i := by
  have hterm : ∀ t ∈ Finset.Icc 1 T,
      adaGradCoordB b0 hn t ω i - adaGradCoordB b0 hn (t - 1) ω i ≤
        (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i := fun t ht ↦ by
    have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
    set bt := adaGradCoordB b0 hn t ω i
    set bt1 := adaGradCoordB b0 hn (t - 1) ω i
    have hbt_pos : 0 < bt := adaGradCoordB_pos hn t ω hb0
    have hbt1_pos : 0 < bt1 := adaGradCoordB_pos hn (t - 1) ω hb0
    have hmono : bt1 ≤ bt := adaGradCoordB_mono b0 hn (Nat.sub_le t 1) ω i
    have hsq : (hn t ω i) ^ 2 = bt ^ 2 - bt1 ^ 2 := by
      linarith [adaGradCoordB_sq_succ b0 hn ht1 ω i]
    rw [hsq, le_div_iff₀ hbt_pos]
    nlinarith
  have hsum := Finset.sum_le_sum hterm
  have htele : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k,
      (adaGradCoordB b0 hn t ω i - adaGradCoordB b0 hn (t - 1) ω i) =
      adaGradCoordB b0 hn k ω i - b0 i := fun k ↦ by
    induction k with
    | zero => simp [adaGradCoordB_zero hn ω hb0.le]
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih,
        Nat.add_sub_cancel]
      ring
  rwa [htele T] at hsum

/-- Deterministic repaired bound on `‖b_T‖_1` (fixing `4 η^2 L` to `4 η L` after dividing the
smoothness descent inequality by `η / 2`):
`‖b_T‖_1 ≤ 2 ‖b_0‖_1 + 4 Δ_1 / η + 2 ∑_t ∑_i ξ_{t,i}^2 / b_{t,i} + 4 η L ∑_i log (4 η L / b_{0,i})`.
-/
theorem adagrad_coord_bT_norm_det_le {d : ℕ} {Ω : Type*}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L η fStar : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (T : ℕ) (ω : Ω)
    (hL : 0 < L) (hη : 0 < η) (hb0 : ∀ i : Fin d, 0 < b0 i)
    (hf_lb : ∀ z, fStar ≤ f z)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hupd : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ξ t ω = hn t ω - gradf (x t ω)) :
    ∑ i : Fin d, adaGradCoordB b0 hn T ω i ≤
      2 * (∑ i : Fin d, b0 i) + 4 * (f (x 1 ω) - fStar) / η +
        2 * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i +
        4 * η * L * ∑ i : Fin d, Real.log (4 * η * L / b0 i) := by
  have hstep : ∀ t ∈ Finset.Icc 1 T,
      f (x (t + 1) ω) - f (x t ω) ≤
        -(η / 2) * ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i +
          (η / 2) * ∑ i : Fin d, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i +
          (η ^ 2 * L / 2) * ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
    intro t ht
    have hdesc := smooth_descent_le hL.le hf_diff hgrad_lip (x t ω) (x (t + 1) ω)
    have hdiff_coord : ∀ i : Fin d,
        (x (t + 1) ω - x t ω) i = -(η / adaGradCoordB b0 hn t ω i) * hn t ω i := fun i ↦ by
      simp only [PiLp.sub_apply, hupd t ht i]; ring
    have hinner : ⟪gradf (x t ω), x (t + 1) ω - x t ω⟫_ℝ =
        -η * ∑ i : Fin d, gradf (x t ω) i * hn t ω i / adaGradCoordB b0 hn t ω i := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      simp only [star_trivial, hdiff_coord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hnorm : ‖x (t + 1) ω - x t ω‖ ^ 2 =
        η ^ 2 * ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs, hdiff_coord, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hcoord : ∀ i : Fin d,
        -(gradf (x t ω) i * hn t ω i / adaGradCoordB b0 hn t ω i) ≤
          -((1 / 2 : ℝ) * ((hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i)) +
            (1 / 2 : ℝ) * ((ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i) := fun i ↦ by
      have hb_pos : 0 < adaGradCoordB b0 hn t ω i := adaGradCoordB_pos hn t ω (hb0 i)
      have hxi : ξ t ω i = hn t ω i - gradf (x t ω) i := by
        simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin d) ↦ v i) (hξ_eq t ht)
      have hgrad : gradf (x t ω) i = hn t ω i - ξ t ω i := by linarith
      rw [hgrad]
      have hsq : 0 ≤ (hn t ω i - ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i) :=
        div_nonneg (sq_nonneg _) (by linarith)
      have hid : (hn t ω i - ξ t ω i) ^ 2 / (2 * adaGradCoordB b0 hn t ω i) =
          -((1 / 2 : ℝ) * ((hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i)) +
            (1 / 2 : ℝ) * ((ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i) -
            (-((hn t ω i - ξ t ω i) * hn t ω i / adaGradCoordB b0 hn t ω i)) := by ring
      linarith
    have hsum_c := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord i
    simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum] at hsum_c
    have hmul := mul_le_mul_of_nonneg_left hsum_c hη.le
    rw [hinner, hnorm] at hdesc
    linarith
  have hsum_all := Finset.sum_le_sum hstep
  have htele : ∀ k : ℕ, ∑ t ∈ Finset.Icc 1 k, (f (x (t + 1) ω) - f (x t ω)) =
      f (x (k + 1) ω) - f (x 1 ω) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
        ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]; ring
  rw [htele T] at hsum_all
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_all
  have hlb : fStar ≤ f (x (T + 1) ω) := hf_lb (x (T + 1) ω)
  have hmain : ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
      2 * (f (x 1 ω) - fStar) / η +
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i +
        η * L * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
    have hmul_pos : 0 < η / 2 := half_pos hη
    rw [← mul_le_mul_iff_right₀ hmul_pos]
    have hrhs : (η / 2) * (2 * (f (x 1 ω) - fStar) / η +
        ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i +
        η * L * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
          (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2) =
        (f (x 1 ω) - fStar) +
          (η / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i +
          (η ^ 2 * L / 2) * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
            (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 := by
      have hcancel : (η / 2) * (2 * (f (x 1 ω) - fStar) / η) = f (x 1 ω) - fStar := by
        field_simp [hη.ne']
      rw [mul_add, mul_add, hcancel]
      ring
    linarith
  have hlhs_ge : ∑ i : Fin d, adaGradCoordB b0 hn T ω i - ∑ i : Fin d, b0 i ≤
      ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦ sub_le_sum_hn_sq_div_adaGradCoordB hn T ω (hb0 i)
  have hlog_bound : η * L * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
      (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
      (1 / 2 : ℝ) * ∑ i : Fin d, adaGradCoordB b0 hn T ω i +
        2 * η * L * ∑ i : Fin d, Real.log (4 * η * L / b0 i) := by
    rw [Finset.sum_comm]
    have hcoord_log : ∀ i : Fin d,
        η * L * ∑ t ∈ Finset.Icc 1 T, (hn t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
          (1 / 2 : ℝ) * adaGradCoordB b0 hn T ω i +
            2 * η * L * Real.log (4 * η * L / b0 i) := fun i ↦ by
      have h1 := sum_hn_sq_div_adaGradCoordB_sq_le_two_log hn T ω (hb0 i)
      have hbt_pos : 0 < adaGradCoordB b0 hn T ω i := adaGradCoordB_pos hn T ω (hb0 i)
      have h4ηL_pos : 0 < 4 * η * L := by positivity
      have hlog_split : Real.log (adaGradCoordB b0 hn T ω i / b0 i) =
          Real.log (adaGradCoordB b0 hn T ω i / (4 * η * L)) +
            Real.log (4 * η * L / b0 i) := by
        have hmul : adaGradCoordB b0 hn T ω i / b0 i =
            (adaGradCoordB b0 hn T ω i / (4 * η * L)) * (4 * η * L / b0 i) := by
          field_simp [h4ηL_pos.ne', (hb0 i).ne']
        rw [hmul, Real.log_mul (div_pos hbt_pos h4ηL_pos).ne' (div_pos h4ηL_pos (hb0 i)).ne']
      have hlog_le : Real.log (adaGradCoordB b0 hn T ω i / (4 * η * L)) ≤
          adaGradCoordB b0 hn T ω i / (4 * η * L) := by
        linarith [Real.log_le_sub_one_of_pos (div_pos hbt_pos h4ηL_pos)]
      have hηL_nn : 0 ≤ 2 * η * L := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hη hL).le
      have h3 := mul_le_mul_of_nonneg_left hlog_le hηL_nn
      have hcancel : 2 * η * L * (adaGradCoordB b0 hn T ω i / (4 * η * L)) =
          (1 / 2 : ℝ) * adaGradCoordB b0 hn T ω i := by
        field_simp [hη.ne', hL.ne']; ring
      rw [hlog_split] at h2
      linarith
    have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hcoord_log i
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
    exact hs
  have h4 : 2 * (2 * (f (x 1 ω) - fStar) / η) = 4 * (f (x 1 ω) - fStar) / η := by ring
  linarith

/-- Sharp repaired high-probability bound on `‖b_T‖_1` (with `log (1 / δ)` and repaired
`4 * η * L * ∑_i log (4 * η * L / b_{0,i})`). -/
theorem adagrad_coord_bound_on_bT_norm_sharp {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L η fStar : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hf_lb : ∀ z, fStar ≤ f z)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hupd : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ i : Fin d,
      x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - 2 * (d : ℝ) * δ ≤
      P.real {ω |
        ∑ i : Fin d, adaGradCoordB b0 hn T ω i ≤
          2 * (∑ i : Fin d, b0 i) + 4 * (f (x 1 ω) - fStar) / η +
            Real.log (1 / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i +
            4 * ∑ i : Fin d, Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)) +
            4 * η * L * ∑ i : Fin d, Real.log (4 * η * L / b0 i)} := by
  have hprob := adagrad_xit_sq_bt_and_bt_sq_coord ℱ T hL.le hδ hb0 hσ hgrad_lip hx_meas
    hξ_meas hξ_mean hξ_sg hξ_eq
  refine hprob.trans (measureReal_mono fun ω hω ↦ ?_)
  have hdet := adagrad_coord_bT_norm_det_le T ω hL hη hb0 hf_lb hf_diff hgrad_lip
    (fun t ht i ↦ hupd t ht ω i) (fun t ht ↦ hξ_eq t ht ω)
  have hsum_xi : 2 * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
      (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
      Real.log (1 / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i +
        4 * ∑ i : Fin d, Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)) := by
    rw [Finset.sum_comm]
    have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hω i).1
    have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
    rw [Finset.sum_add_distrib, mul_add] at h2
    refine h2.trans_eq ?_
    congr 1
    · rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    · rw [← Finset.mul_sum, ← mul_assoc]; norm_num
  dsimp only [Set.mem_ofPred_eq]
  linarith

/-- Repaired high-probability bound on `‖b_T‖_1` matching the paper's `log (2 / δ)` display
with `4 η^2 L` repaired to `4 η L` and `max 0 (log (4 η L / b_{0,i}))`. -/
theorem adagrad_coord_bound_on_bT_norm {d : ℕ} {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L η fStar : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hL : 0 < L) (hη : 0 < η) (hδ : 0 < δ)
    (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hf_lb : ∀ z, fStar ≤ f z)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hupd : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ i : Fin d,
      x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - 2 * (d : ℝ) * δ ≤
      P.real {ω |
        ∑ i : Fin d, adaGradCoordB b0 hn T ω i ≤
          2 * (∑ i : Fin d, b0 i) + 4 * (f (x 1 ω) - fStar) / η +
            Real.log (2 / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i +
            4 * ∑ i : Fin d, Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (2 / δ)) +
            4 * η * L * ∑ i : Fin d, max 0 (Real.log (4 * η * L / b0 i))} := by
  have hsharp := adagrad_coord_bound_on_bT_norm_sharp ℱ T hL hη hδ hb0 hσ hf_lb hf_diff
    hgrad_lip hupd hx_meas hξ_meas hξ_mean hξ_sg hξ_eq
  refine hsharp.trans (measureReal_mono fun ω hω ↦ ?_)
  have hlog_le : Real.log (1 / δ) ≤ Real.log (2 / δ) :=
    Real.log_le_log (one_div_pos.mpr hδ) (div_le_div_of_nonneg_right (by norm_num) hδ.le)
  have ht1 : Real.log (1 / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i ≤
      Real.log (2 / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i :=
    mul_le_mul_of_nonneg_right hlog_le
      (Finset.sum_nonneg fun i _ ↦ div_nonneg (by positivity) (hb0 i).le)
  have ht2 : ∑ i : Fin d, Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ)) ≤
      ∑ i : Fin d, Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (2 / δ)) :=
    Finset.sum_le_sum fun i _ ↦ Real.sqrt_le_sqrt
      (add_le_add_right (mul_le_mul_of_nonneg_left hlog_le (sq_nonneg _)) _)
  have ht3 : 4 * η * L * ∑ i : Fin d, Real.log (4 * η * L / b0 i) ≤
      4 * η * L * ∑ i : Fin d, max 0 (Real.log (4 * η * L / b0 i)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_right _ _) (by positivity)
  dsimp only [Set.mem_ofPred_eq] at hω ⊢
  linarith

end NormBTBound

/-! ### Main Convergence Theorem (`thm:adagrad-coord-nonconvex`) -/

section MainTheorem

/-- Explicit non-asymptotic `r(δ)` term for `thm:adagrad-coord-nonconvex`. -/
noncomputable def adaGradCoordR {d : ℕ} (L η fStar : ℝ) (b0 σ : Fin d → ℝ)
    (δ fx1 : ℝ) : ℝ :=
  2 * (∑ i : Fin d, b0 i) + 4 * (fx1 - fStar) / η +
    Real.log (4 * (d : ℝ) / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i +
    4 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log (4 * (d : ℝ) / δ)) +
    4 * η * L * ∑ i : Fin d, max 0 (Real.log (4 * η * L / b0 i))

/-- Definitional unfolding of `adaGradCoordR`. -/
theorem adaGradCoordR_def {d : ℕ} (L η fStar : ℝ) (b0 σ : Fin d → ℝ) (δ fx1 : ℝ) :
    adaGradCoordR L η fStar b0 σ δ fx1 =
      2 * (∑ i : Fin d, b0 i) + 4 * (fx1 - fStar) / η +
        Real.log (4 * (d : ℝ) / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i +
        4 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log (4 * (d : ℝ) / δ)) +
        4 * η * L * ∑ i : Fin d, max 0 (Real.log (4 * η * L / b0 i)) := by
  rfl

/-- Explicit non-asymptotic `g(δ)` term for `thm:adagrad-coord-nonconvex`. -/
noncomputable def adaGradCoordG {d : ℕ} [NeZero d] (L η fStar : ℝ) (b0 σ : Fin d → ℝ)
    (T : ℕ) (δ fx1 : ℝ) : ℝ :=
  (fx1 - fStar) / η +
    (d : ℝ) * (Finset.univ.sup' Finset.univ_nonempty σ) *
      Real.sqrt (Real.log (4 * (d : ℝ) / δ)) +
    (8 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) +
        (d : ℝ) * η * L) *
      Real.log ((4 * (∑ i : Fin d, σ i) * Real.sqrt T +
          adaGradCoordR L η fStar b0 σ δ fx1) /
        Finset.univ.inf' Finset.univ_nonempty b0) +
    6 * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) *
      ∑ i : Fin d, σ i *
        (8 * σ i ^ 2 / b0 i ^ 2 * Real.log (4 * (d : ℝ) / δ) +
          2 * Real.log (1 +
            (σ i ^ 2 * T + σ i ^ 2 * Real.log (4 * (d : ℝ) / δ)) / (2 * b0 i ^ 2)))

/-- Definitional unfolding of `adaGradCoordG`. -/
theorem adaGradCoordG_def {d : ℕ} [NeZero d] (L η fStar : ℝ) (b0 σ : Fin d → ℝ)
    (T : ℕ) (δ fx1 : ℝ) :
    adaGradCoordG L η fStar b0 σ T δ fx1 =
      (fx1 - fStar) / η +
        (d : ℝ) * (Finset.univ.sup' Finset.univ_nonempty σ) *
          Real.sqrt (Real.log (4 * (d : ℝ) / δ)) +
        (8 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) +
            (d : ℝ) * η * L) *
          Real.log ((4 * (∑ i : Fin d, σ i) * Real.sqrt T +
              adaGradCoordR L η fStar b0 σ δ fx1) /
            Finset.univ.inf' Finset.univ_nonempty b0) +
        6 * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) *
          ∑ i : Fin d, σ i *
            (8 * σ i ^ 2 / b0 i ^ 2 * Real.log (4 * (d : ℝ) / δ) +
              2 * Real.log (1 +
                (σ i ^ 2 * T + σ i ^ 2 * Real.log (4 * (d : ℝ) / δ)) / (2 * b0 i ^ 2))) := by
  rfl

/-- **Theorem `thm:adagrad-coord-nonconvex`** (`adagrad-nonconvex-main-body.tex:87-102`):
high-probability convergence of coordinate-wise AdaGrad (Algorithm 5) for `L`-smooth non-convex
objectives with per-coordinate conditionally sub-Gaussian noise. -/
theorem adagrad_coord_nonconvex {d : ℕ} [NeZero d] {Ω : Type*} [m0 : MeasurableSpace Ω]
    [StandardBorelSpace Ω] {P : Measure[m0] Ω} [IsProbabilityMeasure P] (ℱ : Filtration ℕ m0)
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {L η fStar : ℝ} {b0 : Fin d → ℝ}
    {x hn ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {σ : Fin d → ℝ} {δ : ℝ} (T : ℕ)
    (hT : 1 ≤ T) (hL : 0 < L) (hη : 0 < η) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hb0 : ∀ i : Fin d, 0 < b0 i) (hσ : ∀ i : Fin d, 0 < σ i)
    (hf_lb : ∀ z, fStar ≤ f z)
    (hf_diff : ∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z)
    (hgrad_lip : ∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖)
    (hupd : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ∀ i : Fin d,
      x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i)
    (hx_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ t] (x t))
    (hξ_meas : ∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_mean : ∀ t ∈ Finset.Icc 1 T, P[ξ t | ℱ t] =ᵐ[P] 0)
    (hξ_sg : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d,
      IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (ℱ t) P)
    (hξ_eq : ∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) :
    1 - δ ≤
      P.real {ω |
        (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 ≤
          adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) *
            (4 * (∑ i : Fin d, σ i) / Real.sqrt T +
              adaGradCoordR L η fStar b0 σ δ (f (x 1 ω)) / T)} := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_ge1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (NeZero.pos d)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  let δ' : ℝ := δ / (4 * (d : ℝ))
  have hδ'_pos : 0 < δ' := div_pos hδ0 (by positivity)
  have hinv_δ' : 1 / δ' = 4 * (d : ℝ) / δ := by
    dsimp only [δ']; field_simp [hδ0.ne', hd_pos.ne']
  have hT_div_δ' : (T : ℝ) / δ' = 4 * (d : ℝ) * (T : ℝ) / δ := by
    dsimp only [δ']; field_simp [hδ0.ne', hd_pos.ne']
  have h2dδ' : 2 * (d : ℝ) * δ' = δ / 2 := by
    dsimp only [δ']; field_simp [hd_pos.ne']; ring
  have hgrad_cont : Continuous gradf :=
    (LipschitzWith.of_dist_le_mul (K := ⟨L, hL.le⟩) fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hgrad_lip a b).continuous
  have hf_cont : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hf_diff z).continuousAt
  have hhn_sm : ∀ s ∈ Finset.Icc 1 T, StronglyMeasurable[ℱ (s + 1)] (hn s) := fun s hs ↦ by
    have heq : hn s = fun ω ↦ gradf (x s ω) + ξ s ω := by
      funext ω; exact eq_add_of_sub_eq' (hξ_eq s hs ω).symm
    rw [heq]
    exact ((hgrad_cont.comp_stronglyMeasurable (hx_meas s hs)).mono
      (ℱ.mono (Nat.le_succ s))).add (hξ_meas s hs)
  have hb_meas : ∀ t ≤ T, ∀ i : Fin d, Measurable (fun ω ↦ adaGradCoordB b0 hn t ω i) :=
    fun t ht i ↦ ((stronglyMeasurable_adaGradCoordB ℱ b0 hn t i fun s hs ↦
      hhn_sm s (Finset.Icc_subset_Icc_right ht hs)).mono (ℱ.le (t + 1))).measurable
  have hξc_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, Measurable (fun ω ↦ ξ t ω i) := fun t ht i ↦
    (((EuclideanSpace.proj i).continuous.comp_stronglyMeasurable (hξ_meas t ht)).mono
      (ℱ.le (t + 1))).measurable
  have hgc_meas : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin d, Measurable (fun ω ↦ gradf (x t ω) i) :=
    fun t ht i ↦ ((((EuclideanSpace.proj i).continuous.comp hgrad_cont).comp_stronglyMeasurable
      (hx_meas t ht)).mono (ℱ.le t)).measurable
  let A : Set Ω := {ω |
    (1 / ∑ i : Fin d, adaGradCoordB b0 hn T ω i) *
        ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 ≤
      (f (x 1 ω) - fStar) / η +
        (d : ℝ) * (Finset.univ.sup' Finset.univ_nonempty σ) * Real.sqrt (Real.log (1 / δ')) +
        (8 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log ((T : ℝ) / δ')) + (d : ℝ) * η * L) *
          Real.log ((∑ i : Fin d, adaGradCoordB b0 hn T ω i) /
            Finset.univ.inf' Finset.univ_nonempty b0) +
        ∑ i : Fin d, 6 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ')) *
          ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2}
  let B : Set Ω := {ω | ∀ i : Fin d,
    ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
      4 * σ i ^ 2 * Real.log (1 / δ') / b0 i +
        2 * Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ')) ∧
    ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
      8 * σ i ^ 2 / b0 i ^ 2 * Real.log (1 / δ') +
        2 * Real.log (1 + (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ')) / (2 * b0 i ^ 2))}
  have hAm : MeasurableSet A := by
    have hm_bT : Measurable (fun ω ↦ ∑ i : Fin d, adaGradCoordB b0 hn T ω i) :=
      Finset.measurable_sum _ fun i _ ↦ hb_meas T le_rfl i
    have hm_lhs : Measurable (fun ω ↦ (1 / ∑ i : Fin d, adaGradCoordB b0 hn T ω i) *
        ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2) :=
      (measurable_const.div hm_bT).mul (Finset.measurable_sum _ fun t ht ↦
        (Finset.measurable_sum _ fun i _ ↦ (hgc_meas t ht i).norm).pow_const 2)
    have hm_fx1 : Measurable (fun ω ↦ f (x 1 ω)) :=
      (hf_cont.comp_stronglyMeasurable (hx_meas 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))).mono
        (ℱ.le 1) |>.measurable
    have hm_rhs : Measurable (fun ω ↦
        (f (x 1 ω) - fStar) / η +
          (d : ℝ) * (Finset.univ.sup' Finset.univ_nonempty σ) * Real.sqrt (Real.log (1 / δ')) +
          (8 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log ((T : ℝ) / δ')) + (d : ℝ) * η * L) *
            Real.log ((∑ i : Fin d, adaGradCoordB b0 hn T ω i) /
              Finset.univ.inf' Finset.univ_nonempty b0) +
          ∑ i : Fin d, 6 * σ i * Real.sqrt (Real.log ((T : ℝ) / δ')) *
            ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2) :=
      ((((hm_fx1.sub measurable_const).div measurable_const).add measurable_const).add
        (measurable_const.mul ((hm_bT.div measurable_const).log))).add
        (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
          (Finset.measurable_sum _ fun t ht ↦
            ((hξc_meas t ht i).pow_const 2).div
              ((hb_meas t (Finset.mem_Icc.mp ht).2 i).pow_const 2)))
    exact measurableSet_le hm_lhs hm_rhs
  have hBm : MeasurableSet B := by
    have heq : B = ⋂ i : Fin d,
        ({ω | ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
          4 * σ i ^ 2 * Real.log (1 / δ') / b0 i +
            2 * Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ'))} ∩
        {ω | ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
          8 * σ i ^ 2 / b0 i ^ 2 * Real.log (1 / δ') +
            2 * Real.log (1 +
              (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ')) / (2 * b0 i ^ 2))}) := by
      ext ω; simp [B]
    rw [heq]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.inter ?_ ?_
    · exact measurableSet_le (Finset.measurable_sum _ fun t ht ↦
        ((hξc_meas t ht i).pow_const 2).div (hb_meas t (Finset.mem_Icc.mp ht).2 i))
        measurable_const
    · exact measurableSet_le (Finset.measurable_sum _ fun t ht ↦
        ((hξc_meas t ht i).pow_const 2).div ((hb_meas t (Finset.mem_Icc.mp ht).2 i).pow_const 2))
        measurable_const
  have hPA : 1 - δ / 2 ≤ P.real A := by
    rw [← h2dδ']
    exact adagrad_per_coord_martingale_dif ℱ T hT hL.le hη hδ'_pos hb0 hσ hf_lb hf_diff
      hgrad_lip hupd hx_meas hξ_meas hξ_mean hξ_sg hξ_eq
  have hPB : 1 - δ / 2 ≤ P.real B := by
    rw [← h2dδ']
    exact adagrad_xit_sq_bt_and_bt_sq_coord ℱ T hL.le hδ'_pos hb0 hσ hgrad_lip hx_meas
      hξ_meas hξ_mean hξ_sg hξ_eq
  have hPAB : 1 - δ ≤ P.real (A ∩ B) := by
    have hcA : P.real Aᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hAm]; linarith [hPA]
    have hcB : P.real Bᶜ ≤ δ / 2 := by rw [probReal_compl_eq_one_sub hBm]; linarith [hPB]
    have hu : P.real (A ∩ B)ᶜ ≤ δ := by
      rw [Set.compl_inter]; linarith [measureReal_union_le (μ := P) Aᶜ Bᶜ]
    rw [probReal_compl_eq_one_sub (hAm.inter hBm)] at hu
    linarith
  refine hPAB.trans (measureReal_mono fun ω ⟨hA, hB⟩ ↦ ?_)
  have hlog_pos : 0 < Real.log (4 * (d : ℝ) / δ) :=
    Real.log_pos ((lt_div_iff₀ hδ0).mpr (by linarith))
  have hb0min_pos : 0 < Finset.univ.inf' Finset.univ_nonempty b0 := by
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty b0
    rw [hi₀]; exact hb0 i₀
  have hbT_pos : 0 < ∑ i : Fin d, adaGradCoordB b0 hn T ω i :=
    Finset.sum_pos (fun i _ ↦ adaGradCoordB_pos hn T ω (hb0 i)) Finset.univ_nonempty
  -- Upper bound on `‖b_T‖_1`:
  have hbT_le : ∑ i : Fin d, adaGradCoordB b0 hn T ω i ≤
      4 * (∑ i : Fin d, σ i) * Real.sqrt T +
        adaGradCoordR L η fStar b0 σ δ (f (x 1 ω)) := by
    have hdet := adagrad_coord_bT_norm_det_le T ω hL hη hb0 hf_lb hf_diff hgrad_lip
      (fun t ht i ↦ hupd t ht ω i) (fun t ht ↦ hξ_eq t ht ω)
    have hsum_xi : 2 * ∑ t ∈ Finset.Icc 1 T, ∑ i : Fin d,
        (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ≤
        Real.log (4 * (d : ℝ) / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i +
          4 * (∑ i : Fin d, σ i) * Real.sqrt T +
          4 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log (4 * (d : ℝ) / δ)) := by
      rw [Finset.sum_comm]
      have h1 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ (hB i).1
      have h2 := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      rw [Finset.sum_add_distrib, mul_add] at h2
      have hpart1 : 2 * ∑ i : Fin d, 4 * σ i ^ 2 * Real.log (1 / δ') / b0 i =
          Real.log (4 * (d : ℝ) / δ) * ∑ i : Fin d, 8 * σ i ^ 2 / b0 i := by
        rw [hinv_δ', Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hpart2 : 2 * ∑ i : Fin d, 2 * Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ')) ≤
          4 * (∑ i : Fin d, σ i) * Real.sqrt T +
            4 * (∑ i : Fin d, σ i) * Real.sqrt (Real.log (4 * (d : ℝ) / δ)) := by
        have hsqrt_le : ∀ i : Fin d,
            Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (1 / δ')) ≤
              σ i * Real.sqrt T + σ i * Real.sqrt (Real.log (4 * (d : ℝ) / δ)) := fun i ↦ by
          rw [hinv_δ']
          have h1' : Real.sqrt (σ i ^ 2 * T + σ i ^ 2 * Real.log (4 * (d : ℝ) / δ)) ≤
              Real.sqrt (σ i ^ 2 * T) + Real.sqrt (σ i ^ 2 * Real.log (4 * (d : ℝ) / δ)) := by
            refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
            have hu : 0 ≤ σ i ^ 2 * T := by positivity
            have hv : 0 ≤ σ i ^ 2 * Real.log (4 * (d : ℝ) / δ) :=
              mul_nonneg (sq_nonneg _) hlog_pos.le
            nlinarith [Real.sq_sqrt hu, Real.sq_sqrt hv,
              Real.sqrt_nonneg (σ i ^ 2 * T),
              Real.sqrt_nonneg (σ i ^ 2 * Real.log (4 * (d : ℝ) / δ))]
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq (hσ i).le] at h1'
          exact h1'
        have hs := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hsqrt_le i
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul] at hs
        rw [← Finset.mul_sum]
        linarith
      linarith
    have hlog_max : 4 * η * L * ∑ i : Fin d, Real.log (4 * η * L / b0 i) ≤
        4 * η * L * ∑ i : Fin d, max 0 (Real.log (4 * η * L / b0 i)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_right _ _) (by positivity)
    rw [adaGradCoordR_def]
    linarith
  -- Upper bound on `(1 / ‖b_T‖_1) * ∑_t ‖∇f(x_t)‖_1^2`:
  have hdiv_le : (1 / ∑ i : Fin d, adaGradCoordB b0 hn T ω i) *
      ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 ≤
      adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) := by
    dsimp only [Set.mem_ofPred_eq, A] at hA
    rw [hinv_δ', hT_div_δ'] at hA
    rw [adaGradCoordG_def]
    have hlog_bT : Real.log ((∑ i : Fin d, adaGradCoordB b0 hn T ω i) /
        Finset.univ.inf' Finset.univ_nonempty b0) ≤
        Real.log ((4 * (∑ i : Fin d, σ i) * Real.sqrt T +
            adaGradCoordR L η fStar b0 σ δ (f (x 1 ω))) /
          Finset.univ.inf' Finset.univ_nonempty b0) :=
      Real.log_le_log (div_pos hbT_pos hb0min_pos)
        (div_le_div_of_nonneg_right hbT_le hb0min_pos.le)
    have hcoeff_nn : 0 ≤ 8 * (∑ i : Fin d, σ i) *
        Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) + (d : ℝ) * η * L :=
      add_nonneg (mul_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun i _ ↦ (hσ i).le)) (Real.sqrt_nonneg _)) (by positivity)
    have hterm_log := mul_le_mul_of_nonneg_left hlog_bT hcoeff_nn
    have hterm_xi :
        ∑ i : Fin d, 6 * σ i * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) *
          ∑ t ∈ Finset.Icc 1 T, (ξ t ω i) ^ 2 / adaGradCoordB b0 hn t ω i ^ 2 ≤
        6 * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) *
          ∑ i : Fin d, σ i *
            (8 * σ i ^ 2 / b0 i ^ 2 * Real.log (4 * (d : ℝ) / δ) +
              2 * Real.log (1 +
                (σ i ^ 2 * T + σ i ^ 2 * Real.log (4 * (d : ℝ) / δ)) / (2 * b0 i ^ 2))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hBi := (hB i).2
      rw [hinv_δ'] at hBi
      have hc : 0 ≤ 6 * σ i * Real.sqrt (Real.log (4 * (d : ℝ) * (T : ℝ) / δ)) :=
        mul_nonneg (mul_nonneg (by norm_num) (hσ i).le) (Real.sqrt_nonneg _)
      exact (mul_le_mul_of_nonneg_left hBi hc).trans_eq (by ring)
    linarith
  -- Nonnegativity of `adaGradCoordG` and final multiplication by `‖b_T‖_1 / T`:
  have hG_nn : 0 ≤ adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) := by
    have hlhs_nn : 0 ≤ (1 / ∑ i : Fin d, adaGradCoordB b0 hn T ω i) *
        ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 :=
      mul_nonneg (one_div_nonneg.mpr hbT_pos.le) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    exact hlhs_nn.trans hdiv_le
  have hsum_le : ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin d, |gradf (x t ω) i|) ^ 2 ≤
      adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) *
        (4 * (∑ i : Fin d, σ i) * Real.sqrt T + adaGradCoordR L η fStar b0 σ δ (f (x 1 ω))) := by
    have hmul := mul_le_mul_of_nonneg_left hdiv_le hbT_pos.le
    rw [← mul_assoc, mul_one_div_cancel hbT_pos.ne', one_mul] at hmul
    exact hmul.trans ((mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left hbT_le hG_nn))
  dsimp only [Set.mem_ofPred_eq]
  have hdivT := mul_le_mul_of_nonneg_left hsum_le (one_div_nonneg.mpr hT_pos.le)
  refine hdivT.trans_eq ?_
  have hsqrtT : Real.sqrt (T : ℝ) / (T : ℝ) = 1 / Real.sqrt (T : ℝ) := by
    have hsq : Real.sqrt (T : ℝ) * Real.sqrt (T : ℝ) = (T : ℝ) := Real.mul_self_sqrt hT_pos.le
    have hne : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    field_simp [hT_pos.ne', hne]
    linarith
  calc
    1 / (T : ℝ) * (adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) *
        (4 * (∑ i : Fin d, σ i) * Real.sqrt T + adaGradCoordR L η fStar b0 σ δ (f (x 1 ω))))
        = adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) *
          (4 * (∑ i : Fin d, σ i) * (Real.sqrt T / T) +
            adaGradCoordR L η fStar b0 σ δ (f (x 1 ω)) / T) := by ring
    _ = adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) *
          (4 * (∑ i : Fin d, σ i) / Real.sqrt T +
            adaGradCoordR L η fStar b0 σ δ (f (x 1 ω)) / T) := by rw [hsqrtT]; ring

end MainTheorem

/-! ### Rademacher Quadratic Trajectory, Counterexample, and Non-Vacuity Witness -/

section CounterexampleAndWitness

/-- Scalar state `(x_t, ∑_{s=1}^{t-1} g_s^2)` for 1D coordinate-wise AdaGrad on
`f(z) = (L / 2) * ‖z‖^2` driven by `rademacherNoise T σVal`. -/
private noncomputable def rademacherQuadState (T : ℕ) (L η b0Val σVal x1Val : ℝ) :
    ℕ → (Fin T → Bool) → ℝ × ℝ
  | 0, _ => (x1Val, 0)
  | 1, _ => (x1Val, 0)
  | t + 2, ω =>
      let st := rademacherQuadState T L η b0Val σVal x1Val (t + 1) ω
      let g := L * st.1 + rademacherNoise T σVal (t + 1) ω
      let Snext := st.2 + g ^ 2
      (st.1 - (η / Real.sqrt (b0Val ^ 2 + Snext)) * g, Snext)

/-- Continuous linear embedding `ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1)`. -/
private noncomputable def realToFin1CLM : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun _ : Fin 1 ↦ ContinuousLinearMap.id ℝ ℝ)

/-- Evaluate `realToFin1CLM` at coordinate `0`. -/
private lemma realToFin1CLM_apply (r : ℝ) (i : Fin 1) : realToFin1CLM r i = r := rfl

/-- Iterates `x t ω` for the 1D Rademacher quadratic AdaGrad trajectory. -/
private noncomputable def rademacherQuadX (T : ℕ) (L η b0Val σVal x1Val : ℝ)
    (t : ℕ) (ω : Fin T → Bool) : EuclideanSpace ℝ (Fin 1) :=
  realToFin1CLM (rademacherQuadState T L η b0Val σVal x1Val t ω).1

/-- Noise `ξ t ω` for the 1D Rademacher quadratic AdaGrad trajectory. -/
private noncomputable def rademacherQuadXi (T : ℕ) (σVal : ℝ)
    (t : ℕ) (ω : Fin T → Bool) : EuclideanSpace ℝ (Fin 1) :=
  realToFin1CLM (rademacherNoise T σVal t ω)

/-- Stochastic gradient `hn t ω = L • x t ω + ξ t ω` for the 1D Rademacher quadratic trajectory. -/
private noncomputable def rademacherQuadHn (T : ℕ) (L η b0Val σVal x1Val : ℝ)
    (t : ℕ) (ω : Fin T → Bool) : EuclideanSpace ℝ (Fin 1) :=
  L • rademacherQuadX T L η b0Val σVal x1Val t ω + rademacherQuadXi T σVal t ω

/-- Sum invariant: `(rademacherQuadState ... (t + 1) ω).2 = ∑_{s=1}^t (hn s ω 0)^2`. -/
private lemma rademacherQuadState_snd_eq (T : ℕ) (L η b0Val σVal x1Val : ℝ)
    (t : ℕ) (ω : Fin T → Bool) :
    (rademacherQuadState T L η b0Val σVal x1Val (t + 1) ω).2 =
      ∑ s ∈ Finset.Icc 1 t, (rademacherQuadHn T L η b0Val σVal x1Val s ω 0) ^ 2 := by
  induction t with
  | zero => simp [rademacherQuadState]
  | succ k ih =>
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext s; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ← ih]
    change (rademacherQuadState T L η b0Val σVal x1Val (k + 1) ω).2 +
        (L * (rademacherQuadState T L η b0Val σVal x1Val (k + 1) ω).1 +
          rademacherNoise T σVal (k + 1) ω) ^ 2 = _
    simp only [rademacherQuadHn, rademacherQuadX, rademacherQuadXi,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, realToFin1CLM_apply]
    ring

/-- Adaptedness of `rademacherQuadState` to `rademacherFiltration T`. -/
private lemma stronglyMeasurable_rademacherQuadState (T : ℕ) (L η b0Val σVal x1Val : ℝ) :
    ∀ t ∈ Finset.Icc 1 T,
      StronglyMeasurable[rademacherFiltration T t]
        (rademacherQuadState T L η b0Val σVal x1Val t) := by
  intro t ht
  obtain ⟨ht1, htT⟩ := Finset.mem_Icc.mp ht
  induction t with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      simpa [rademacherQuadState] using
        (stronglyMeasurable_const :
          StronglyMeasurable[rademacherFiltration T 1] (fun _ : Fin T → Bool ↦ (x1Val, (0 : ℝ))))
    | succ m =>
      have hm1 : 1 ≤ m + 1 := Nat.succ_pos m
      have hmT : m + 1 ≤ T := by omega
      have hprev := (ih (Finset.mem_Icc.mpr ⟨hm1, hmT⟩) hm1 hmT).mono
        ((rademacherFiltration T).mono (Nat.le_succ (m + 1)))
      have hst1 : StronglyMeasurable[rademacherFiltration T (m + 2)]
          (fun ω ↦ (rademacherQuadState T L η b0Val σVal x1Val (m + 1) ω).1) :=
        continuous_fst.comp_stronglyMeasurable hprev
      have hst2 : StronglyMeasurable[rademacherFiltration T (m + 2)]
          (fun ω ↦ (rademacherQuadState T L η b0Val σVal x1Val (m + 1) ω).2) :=
        continuous_snd.comp_stronglyMeasurable hprev
      have hnoise : StronglyMeasurable[rademacherFiltration T (m + 2)]
          (rademacherNoise T σVal (m + 1)) :=
        stronglyMeasurable_rademacherNoise T σVal (Finset.mem_Icc.mpr ⟨hm1, hmT⟩)
      have hg : StronglyMeasurable[rademacherFiltration T (m + 2)]
          (fun ω ↦ L * (rademacherQuadState T L η b0Val σVal x1Val (m + 1) ω).1 +
            rademacherNoise T σVal (m + 1) ω) :=
        (hst1.const_mul L).add hnoise
      have hSnext := hst2.add (hg.pow 2)
      have hdenom := Real.continuous_sqrt.comp_stronglyMeasurable
        ((stronglyMeasurable_const (b := b0Val ^ 2)).add hSnext)
      have hxnext := hst1.sub (((stronglyMeasurable_const (b := η)).div hdenom).mul hg)
      exact hxnext.prodMk hSnext

/-- The quadratic objective `z ↦ (L / 2) * ‖z‖^2` has Frechet derivative `innerSL ℝ (L • z)`. -/
private lemma hasFDerivAt_half_L_norm_sq {d : ℕ} (L : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ (L / 2) * ‖w‖ ^ 2)
      (innerSL ℝ (L • z)) z := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hrem : ∀ h : EuclideanSpace ℝ (Fin d),
      (L / 2) * ‖z + h‖ ^ 2 - (L / 2) * ‖z‖ ^ 2 - (innerSL ℝ (L • z)) h =
        (L / 2) * ‖h‖ ^ 2 := fun h ↦ by
    rw [norm_add_sq_real, innerSL_apply_apply, inner_smul_left, RCLike.conj_to_real]
    ring
  simp_rw [hrem]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  rw [Metric.eventually_nhds_iff]
  refine ⟨c / (|L / 2| + 1), div_pos hc (by positivity), fun h hh ↦ ?_⟩
  rw [dist_zero_right] at hh
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖h‖), sq]
  have hle1 : |L / 2| * (‖h‖ * ‖h‖) ≤ (|L / 2| + 1) * ‖h‖ * ‖h‖ := by
    have : |L / 2| * ‖h‖ ≤ (|L / 2| + 1) * ‖h‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
    nlinarith [norm_nonneg h]
  have hle2 : (|L / 2| + 1) * ‖h‖ ≤ c := by
    have hpos : (0 : ℝ) < |L / 2| + 1 := by positivity
    have := (lt_div_iff₀ hpos).mp hh
    linarith
  exact hle1.trans (mul_le_mul_of_nonneg_right hle2 (norm_nonneg h))

/-- The 1D Rademacher quadratic trajectory satisfies all standing and local hypotheses of
Algorithm 5 (`alg:adagrad-coord`). -/
private lemma rademacherQuad_hypotheses (T : ℕ) (L η b0Val σVal x1Val : ℝ)
    (hL : 0 < L) (hσ : 0 < σVal) :
    (∀ z : EuclideanSpace ℝ (Fin 1), (0 : ℝ) ≤ (L / 2) * ‖z‖ ^ 2) ∧
    (∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun w : EuclideanSpace ℝ (Fin 1) ↦ (L / 2) * ‖w‖ ^ 2)
        (innerSL ℝ (L • z)) z) ∧
    (∀ z₁ z₂ : EuclideanSpace ℝ (Fin 1), ‖L • z₁ - L • z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ ω : Fin T → Bool, ∀ i : Fin 1,
      rademacherQuadX T L η b0Val σVal x1Val (t + 1) ω i =
        rademacherQuadX T L η b0Val σVal x1Val t ω i -
          (η / adaGradCoordB (fun _ ↦ b0Val)
              (rademacherQuadHn T L η b0Val σVal x1Val) t ω i) *
            rademacherQuadHn T L η b0Val σVal x1Val t ω i) ∧
    (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[rademacherFiltration T t]
      (rademacherQuadX T L η b0Val σVal x1Val t)) ∧
    (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[rademacherFiltration T (t + 1)]
      (rademacherQuadXi T σVal t)) ∧
    (∀ t ∈ Finset.Icc 1 T,
      (rademacherProdMeasure T)[rademacherQuadXi T σVal t | rademacherFiltration T t] =ᵐ[
        rademacherProdMeasure T] 0) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin 1,
      IsCondSubgaussian (fun ω ↦ rademacherQuadXi T σVal t ω i) σVal
        (rademacherFiltration T t) (rademacherProdMeasure T)) ∧
    (∀ t ∈ Finset.Icc 1 T, ∀ ω : Fin T → Bool,
      rademacherQuadXi T σVal t ω =
        rademacherQuadHn T L η b0Val σVal x1Val t ω -
          L • rademacherQuadX T L η b0Val σVal x1Val t ω) := by
  refine ⟨fun z ↦ by positivity, hasFDerivAt_half_L_norm_sq L, fun z₁ z₂ ↦ ?_,
    fun t ht ω i ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht i ↦ ?_,
    fun t _ ω ↦ ?_⟩
  · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hL.le]
  · fin_cases i
    obtain ⟨ht1, _⟩ := Finset.mem_Icc.mp ht
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' ht1
    rw [adaGradCoordB_def]
    have hsnd := rademacherQuadState_snd_eq T L η b0Val σVal x1Val (m + 1) ω
    change (rademacherQuadState T L η b0Val σVal x1Val (m + 2) ω).1 = _
    simp only [rademacherQuadState, rademacherQuadX, rademacherQuadHn, rademacherQuadXi,
      PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, realToFin1CLM_apply] at hsnd ⊢
    rw [← hsnd]
  · exact realToFin1CLM.continuous.comp_stronglyMeasurable
      (continuous_fst.comp_stronglyMeasurable
        (stronglyMeasurable_rademacherQuadState T L η b0Val σVal x1Val t ht))
  · exact realToFin1CLM.continuous.comp_stronglyMeasurable
      (stronglyMeasurable_rademacherNoise T σVal ht)
  · have hrc := isCondSubgaussian_rademacherNoise hσ ht
    have hint : Integrable (rademacherNoise T σVal t) (rademacherProdMeasure T) :=
      Integrable.of_finite
    have hcomm := realToFin1CLM.comp_condExp_comm (m := rademacherFiltration T t) hint
    filter_upwards [hcomm, hrc.2] with ω hω1 hω2
    have h1 : (rademacherProdMeasure T)[rademacherQuadXi T σVal t | rademacherFiltration T t] ω =
        realToFin1CLM ((rademacherProdMeasure T)[rademacherNoise T σVal t |
          rademacherFiltration T t] ω) := hω1.symm
    rw [h1, hω2]
    simp
  · fin_cases i
    exact (isCondSubgaussian_rademacherNoise hσ ht).1
  · simp [rademacherQuadHn]

/-- **Counterexample** refuting the literal `4 η^2 L` formula of
`adagrad-coord-nonconvex-analysis.tex:144-150`: on `EuclideanSpace ℝ (Fin 1)` with `T = 2`,
`P = rademacherProdMeasure 2`, `f(z) = (10^6 / 2) * ‖z‖^2`, `η = 1 / 100`, `b_0 = 1`,
`σ = 10^{-3}`, `x_1 = 10^{-3}`, and `δ = 1 / 4`, all standing and local hypotheses hold with
`1 - 2 * d * δ = 1 / 2 > 0`, yet `‖b_2(ω)‖_1` strictly exceeds the literal right-hand side on
every sample path `ω`, so the claimed event has probability `0 < 1 / 2`. -/
theorem adagrad_coord_bound_on_bT_literal_false :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (L η fStar : ℝ) (b0 σ : Fin 1 → ℝ) (δ : ℝ)
      (x hn ξ : ℕ → (Fin 2 → Bool) → EuclideanSpace ℝ (Fin 1)),
      0 < L ∧ 0 < η ∧ 0 < δ ∧ 0 < 1 - 2 * (1 : ℝ) * δ ∧
      (∀ i : Fin 1, 0 < b0 i) ∧ (∀ i : Fin 1, 0 < σ i) ∧
      (∀ z, fStar ≤ f z) ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      (∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      (∀ t ∈ Finset.Icc 1 2, ∀ ω i,
        x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i) ∧
      (∀ t ∈ Finset.Icc 1 2, StronglyMeasurable[rademacherFiltration 2 t] (x t)) ∧
      (∀ t ∈ Finset.Icc 1 2, StronglyMeasurable[rademacherFiltration 2 (t + 1)] (ξ t)) ∧
      (∀ t ∈ Finset.Icc 1 2,
        (rademacherProdMeasure 2)[ξ t | rademacherFiltration 2 t] =ᵐ[rademacherProdMeasure 2] 0) ∧
      (∀ t ∈ Finset.Icc 1 2, ∀ i : Fin 1,
        IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (rademacherFiltration 2 t)
          (rademacherProdMeasure 2)) ∧
      (∀ t ∈ Finset.Icc 1 2, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) ∧
      (rademacherProdMeasure 2).real {ω |
        ∑ i : Fin 1, adaGradCoordB b0 hn 2 ω i ≤
          2 * (∑ i : Fin 1, b0 i) + 4 * (f (x 1 ω) - fStar) / η +
            Real.log (2 / δ) * ∑ i : Fin 1, 8 * σ i ^ 2 / b0 i +
            4 * ∑ i : Fin 1, Real.sqrt (σ i ^ 2 * 2 + σ i ^ 2 * Real.log (2 / δ)) +
            4 * η ^ 2 * L * ∑ i : Fin 1, Real.log (4 * η ^ 2 * L / b0 i)} <
        1 - 2 * (1 : ℝ) * δ := by
  let L : ℝ := 1000000
  let η : ℝ := 1 / 100
  let b0Val : ℝ := 1
  let σVal : ℝ := 1 / 1000
  let x1Val : ℝ := 1 / 1000
  let δ : ℝ := 1 / 4
  have hhyps := rademacherQuad_hypotheses 2 L η b0Val σVal x1Val (by norm_num [L])
    (by norm_num [σVal])
  refine ⟨fun z ↦ (L / 2) * ‖z‖ ^ 2, fun z ↦ L • z, L, η, 0, fun _ ↦ b0Val, fun _ ↦ σVal, δ,
    rademacherQuadX 2 L η b0Val σVal x1Val, rademacherQuadHn 2 L η b0Val σVal x1Val,
    rademacherQuadXi 2 σVal,
    by norm_num [L], by norm_num [η], by norm_num [δ], by norm_num [δ],
    fun _ ↦ by norm_num [b0Val], fun _ ↦ by norm_num [σVal],
    hhyps.1, hhyps.2.1, hhyps.2.2.1, hhyps.2.2.2.1, hhyps.2.2.2.2.1, hhyps.2.2.2.2.2.1,
    hhyps.2.2.2.2.2.2.1, hhyps.2.2.2.2.2.2.2.1, hhyps.2.2.2.2.2.2.2.2, ?_⟩
  -- Show the claimed event set is empty: `b_2(ω) > 8900 > 3500 > literalRHS` for every `ω`.
  have hempty : {ω : Fin 2 → Bool |
      ∑ i : Fin 1, adaGradCoordB (fun _ ↦ b0Val)
          (rademacherQuadHn 2 L η b0Val σVal x1Val) 2 ω i ≤
        2 * (∑ _i : Fin 1, b0Val) +
          4 * ((L / 2) * ‖rademacherQuadX 2 L η b0Val σVal x1Val 1 ω‖ ^ 2 - 0) / η +
          Real.log (2 / δ) * ∑ _i : Fin 1, 8 * σVal ^ 2 / b0Val +
          4 * ∑ _i : Fin 1, Real.sqrt (σVal ^ 2 * 2 + σVal ^ 2 * Real.log (2 / δ)) +
          4 * η ^ 2 * L * ∑ _i : Fin 1, Real.log (4 * η ^ 2 * L / b0Val)} = ∅ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    -- Upper bound the literal RHS: `< 3500`.
    have hlog8 : Real.log (8 : ℝ) < 3 := by
      have hexp3 : (8 : ℝ) < Real.exp 3 := by
        have h1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (8 : ℝ) < Real.exp 1 ^ 3 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num]
          exact pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        exact hpow
      have hl := Real.log_lt_log (by norm_num) hexp3
      rwa [Real.log_exp] at hl
    have hlog400 : Real.log (400 : ℝ) < 7 := by
      have hexp7 : (400 : ℝ) < Real.exp 7 := by
        have h1 : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
        have hpow : (400 : ℝ) < (5 / 2 : ℝ) ^ 7 := by norm_num
        have h2 : (5 / 2 : ℝ) ^ 7 < Real.exp 1 ^ 7 :=
          pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
        rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
        linarith
      have hl := Real.log_lt_log (by norm_num) hexp7
      rwa [Real.log_exp] at hl
    have hnorm_x1 : ‖rademacherQuadX 2 L η b0Val σVal x1Val 1 ω‖ ^ 2 = x1Val ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [rademacherQuadX, rademacherQuadState, realToFin1CLM_apply]
    have hsqrt_le : Real.sqrt (σVal ^ 2 * 2 + σVal ^ 2 * Real.log (2 / δ)) ≤ 1 := by
      rw [show (2 : ℝ) / δ = 8 by norm_num [δ]]
      refine (Real.sqrt_le_sqrt ?_).trans_eq Real.sqrt_one
      dsimp only [σVal]; nlinarith
    have hrhs_lt :
        2 * (∑ _i : Fin 1, b0Val) +
          4 * ((L / 2) * ‖rademacherQuadX 2 L η b0Val σVal x1Val 1 ω‖ ^ 2 - 0) / η +
          Real.log (2 / δ) * ∑ _i : Fin 1, 8 * σVal ^ 2 / b0Val +
          4 * ∑ _i : Fin 1, Real.sqrt (σVal ^ 2 * 2 + σVal ^ 2 * Real.log (2 / δ)) +
          4 * η ^ 2 * L * ∑ _i : Fin 1, Real.log (4 * η ^ 2 * L / b0Val) < 3500 := by
      rw [hnorm_x1]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul]
      have h2δ : (2 : ℝ) / δ = 8 := by norm_num [δ]
      have h400 : 4 * η ^ 2 * L / b0Val = 400 := by norm_num [η, L, b0Val]
      have h400' : 4 * η ^ 2 * L = 400 := by norm_num [η, L]
      rw [h2δ, h400, h400']
      have hsq_pos : 0 ≤ Real.log 8 := Real.log_nonneg (by norm_num)
      dsimp only [L, η, b0Val, σVal, x1Val] at hsqrt_le ⊢
      rw [h2δ] at hsqrt_le
      nlinarith
    -- Lower bound `b_2(ω) > 8899`:
    have hnoise_abs : ∀ t ∈ Finset.Icc 1 2, |rademacherNoise 2 σVal t ω| = σVal := fun t ht ↦ by
      have hsq := rademacherNoise_sq (T := 2) (σ := σVal) ht ω
      rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq (by norm_num [σVal])]
    have hxi1 : |rademacherNoise 2 σVal 1 ω| = 1 / 1000 :=
      hnoise_abs 1 (by decide)
    have hxi2 : |rademacherNoise 2 σVal 2 ω| = 1 / 1000 :=
      hnoise_abs 2 (by decide)
    have hxi1_bnd := abs_le.mp hxi1.le
    have hxi2_bnd := abs_le.mp hxi2.le
    let g1 : ℝ := L * x1Val + rademacherNoise 2 σVal 1 ω
    have hg1_ge : 999 ≤ g1 := by dsimp only [g1, L, x1Val]; linarith [hxi1_bnd.1]
    have hg1_le : g1 ≤ 1001 := by dsimp only [g1, L, x1Val]; linarith [hxi1_bnd.2]
    let b1 : ℝ := Real.sqrt (b0Val ^ 2 + g1 ^ 2)
    have hb1_le : b1 ≤ 1002 := by
      dsimp only [b1, b0Val]
      have hsq : (1 : ℝ) ^ 2 + g1 ^ 2 ≤ (1002 : ℝ) ^ 2 := by nlinarith
      exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by norm_num))
    have hb1_pos : 0 < b1 := Real.sqrt_pos.mpr (by positivity)
    have hstep1_ge : (999 / 100200 : ℝ) ≤ (η / b1) * g1 := by
      dsimp only [η]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) hb1_pos]
      nlinarith
    let x2 : ℝ := x1Val - (η / b1) * g1
    have hx2_le : x2 ≤ -(89 / 10000 : ℝ) := by
      dsimp only [x2, x1Val]; linarith
    let g2 : ℝ := L * x2 + rademacherNoise 2 σVal 2 ω
    have hg2_le : g2 ≤ -8899 := by
      dsimp only [g2, L]; linarith [hxi2_bnd.2]
    have hhn2_eq : rademacherQuadHn 2 L η b0Val σVal x1Val 2 ω 0 = g2 := by
      simp only [rademacherQuadHn, rademacherQuadX, rademacherQuadXi, rademacherQuadState,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, realToFin1CLM_apply, zero_add, g2, x2, b1, g1]
    have hb2_ge : 8899 ≤ ∑ i : Fin 1,
        adaGradCoordB (fun _ ↦ b0Val) (rademacherQuadHn 2 L η b0Val σVal x1Val) 2 ω i := by
      rw [Fin.sum_univ_one]
      have h1 := abs_hn_le_adaGradCoordB (fun _ ↦ b0Val)
        (rademacherQuadHn 2 L η b0Val σVal x1Val) (t := 2) (by decide) ω 0
      rw [hhn2_eq] at h1
      have habs : 8899 ≤ |g2| := by linarith [neg_le_abs g2]
      exact habs.trans h1
    linarith
  rw [hempty, measureReal_empty]
  norm_num [δ]

/-- **Non-vacuity witness** for `adagrad_coord_nonconvex`: for any `1 ≤ T`, `0 < L`, `0 < η`,
`0 < b0Val`, `0 < σVal`, and `0 < δ ≤ 1`, the 1D quadratic objective on
`EuclideanSpace ℝ (Fin 1)` with `rademacherProdMeasure T` jointly inhabits every hypothesis of
`adagrad_coord_nonconvex` and satisfies its high-probability convergence bound. -/
theorem adagrad_coord_nonconvex_witness (T : ℕ) (hT : 1 ≤ T)
    {L η b0Val σVal δ : ℝ} (hL : 0 < L) (hη : 0 < η) (hb0 : 0 < b0Val)
    (hσ : 0 < σVal) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (x1Val : ℝ) :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (gradf : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fStar : ℝ) (b0 σ : Fin 1 → ℝ)
      (x hn ξ : ℕ → (Fin T → Bool) → EuclideanSpace ℝ (Fin 1)),
      (∀ i : Fin 1, 0 < b0 i) ∧ (∀ i : Fin 1, 0 < σ i) ∧
      (∀ z, fStar ≤ f z) ∧
      (∀ z, HasFDerivAt f (innerSL ℝ (gradf z)) z) ∧
      (∀ z₁ z₂, ‖gradf z₁ - gradf z₂‖ ≤ L * ‖z₁ - z₂‖) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω i,
        x (t + 1) ω i = x t ω i - (η / adaGradCoordB b0 hn t ω i) * hn t ω i) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[rademacherFiltration T t] (x t)) ∧
      (∀ t ∈ Finset.Icc 1 T, StronglyMeasurable[rademacherFiltration T (t + 1)] (ξ t)) ∧
      (∀ t ∈ Finset.Icc 1 T,
        (rademacherProdMeasure T)[ξ t | rademacherFiltration T t] =ᵐ[rademacherProdMeasure T] 0) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ i : Fin 1,
        IsCondSubgaussian (fun ω ↦ ξ t ω i) (σ i) (rademacherFiltration T t)
          (rademacherProdMeasure T)) ∧
      (∀ t ∈ Finset.Icc 1 T, ∀ ω, ξ t ω = hn t ω - gradf (x t ω)) ∧
      1 - δ ≤
        (rademacherProdMeasure T).real {ω |
          (1 / (T : ℝ)) * ∑ t ∈ Finset.Icc 1 T, (∑ i : Fin 1, |gradf (x t ω) i|) ^ 2 ≤
            adaGradCoordG L η fStar b0 σ T δ (f (x 1 ω)) *
              (4 * (∑ i : Fin 1, σ i) / Real.sqrt T +
                adaGradCoordR L η fStar b0 σ δ (f (x 1 ω)) / T)} := by
  obtain ⟨hf_lb, hf_diff, hgrad_lip, hupd, hx_meas, hξ_meas, hξ_mean, hξ_sg, hξ_eq⟩ :=
    rademacherQuad_hypotheses T L η b0Val σVal x1Val hL hσ
  have hconv := adagrad_coord_nonconvex (d := 1) (P := rademacherProdMeasure T)
    (rademacherFiltration T) (f := fun z ↦ (L / 2) * ‖z‖ ^ 2) (gradf := fun z ↦ L • z)
    (L := L) (η := η) (fStar := 0) (b0 := fun _ ↦ b0Val)
    (x := rademacherQuadX T L η b0Val σVal x1Val)
    (hn := rademacherQuadHn T L η b0Val σVal x1Val)
    (ξ := rademacherQuadXi T σVal) (σ := fun _ ↦ σVal) (δ := δ) T hT hL hη hδ0 hδ1
    (fun _ ↦ hb0) (fun _ ↦ hσ) hf_lb hf_diff hgrad_lip hupd hx_meas hξ_meas hξ_mean
    hξ_sg hξ_eq
  exact ⟨fun z ↦ (L / 2) * ‖z‖ ^ 2, fun z ↦ L • z, 0, fun _ ↦ b0Val, fun _ ↦ σVal,
    rademacherQuadX T L η b0Val σVal x1Val, rademacherQuadHn T L η b0Val σVal x1Val,
    rademacherQuadXi T σVal,
    fun _ ↦ hb0, fun _ ↦ hσ,
    hf_lb, hf_diff, hgrad_lip, hupd, hx_meas, hξ_meas, hξ_mean, hξ_sg, hξ_eq, hconv⟩

end CounterexampleAndWitness

end Papers.arxiv_2302_14843
