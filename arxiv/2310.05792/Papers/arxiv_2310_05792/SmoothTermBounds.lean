module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haitong Liu, Qiang Li, Hoi-To Wai,
   "Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data",
   arXiv:2310.05792, https://arxiv.org/abs/2310.05792. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_05792.Setup
public import Papers.arxiv_2310_05792.AuxiliaryLemmas
public import Papers.arxiv_2310_05792.RateBounds
public import Papers.arxiv_2310_05792.InnerEpoch
public import Papers.arxiv_2310_05792.Algorithm
public import Papers.arxiv_2310_05792.TermBounds

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Smooth Term Bounds for `I₃`, `I₄`, Wasserstein `I₂`, and Major Convergence Inequality

This module completes the smooth four-term analysis from Haitong Liu, Qiang Li, and Hoi-To Wai,
*Two-timescale Derivative Free Optimization for Performative Prediction with Markovian Data*
(`arXiv:2310.05792v1`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

* **Term `I₃(t)` bounds (Lemma C.3)**: `termI3_le`, `termI3_le_mul_eventually`, and
  `termI3_le_lam_zero`, bounding the ball-smoothing and finite-epoch geometric-weight bias.
* **Term `I₄(t)` upper and lower bounds (Lemma C.4)**: `termI4_le`, `termI4_le_half`,
  `norm_dfoGradEst_const_loss`, `norm_dfoEpochSum_const_loss`, and
  `termI4_const_loss_lower_bound`.
* **Wasserstein-1 `I₂(t)` bound at `λ = 0` (Lemma F.7)**: `termI2_le_of_wasserstein_lam_zero`.
* **Combined four-term bounds and major quadratic bound (Lemmas 4.2 and 4.3)**:
  `bound_four_terms_of_lipschitzLoss`, `bound_four_terms_lam_zero`,
  `lem_major_bound_of_lipschitzLoss`, `lem_major_bound_lam_zero`, and
  `lem_major_bound_wasserstein_lam_zero`.

## Source correspondence

Read against `arXiv:2310.05792v1`:

* `appendix.tex`, `\label{lem:bound_term_3}` (Lemma C.3, lines 235–284): `termI3_le`,
  `termI3_le_mul_eventually`, `termI3_le_lam_zero`.
* `appendix.tex`, `\label{lem:bound_term_4}` (Lemma C.4, lines 286–320) and `proof_outline.tex`,
  lines 120–121: `termI4_le`, `termI4_le_half`, `norm_dfoGradEst_const_loss`,
  `norm_dfoEpochSum_const_loss`, `termI4_const_loss_lower_bound`.
* `appendix.tex`, `\label{lem:lip_decoupled_risk_wasserstein}` (Lemma F.7, lines 750–796):
  `termI2_le_of_wasserstein_lam_zero`, `lem_major_bound_wasserstein_lam_zero`.
* `proof_outline.tex`, Lemma 4.2 (`\label{lem:bound_four_terms}`, lines 89–115) and Lemma 4.3
  (`\label{lem:major_bound}`, lines 129–136), together with `appendix.tex`, Section D (lines
  323–395): `bound_four_terms_of_lipschitzLoss`, `bound_four_terms_lam_zero`,
  `lem_major_bound_of_lipschitzLoss`, `lem_major_bound_lam_zero`.

## Formalization Notes

* `proof_outline.tex` line 99 writes `d ^ (5 / 2)` instead of `d ^ 2` in the `I₂(t)` bound, and
  lines 92 and 131 write `max (log (δ₀ / d)) 0` instead of `max (log (d / δ₀)) 0` while line 131
  omits `0 < 2 * α - 4 * β` (present in Lemma 4.2 line 90 and `appendix.tex` line 325);
  `bound_four_terms_*` and `lem_major_bound_*` use the corrected exponent `d ^ 2`, `0 < 2 * α -
  4 * β`, and `log (d / δ₀)` (or the eventual `log (d / δ₀)` threshold matching Theorem 3.1).
-/

public section

noncomputable section

open Filter Finset Function InnerProductSpace MeasureTheory Metric Module NonsmoothOptimization
  Performative Preorder ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace Papers.arxiv_2310_05792

/-! ### 1. Integral-Test, Cauchy–Schwarz, and Smoothed-Gradient Helpers -/

section SmoothTermHelpers

private lemma nontrivial_euclideanSpace_of_neZero'' (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨⟨EuclideanSpace.single 0 1, 0, fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x.ofLp 0) h; simp at this⟩⟩

private lemma integral_le_sqrt_integral_sq' {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_nonneg : ∀ ω, 0 ≤ f ω)
    (hf_int : Integrable f P) (hf2_int : Integrable (fun ω ↦ (f ω) ^ 2) P) :
    ∫ ω, f ω ∂P ≤ Real.sqrt (∫ ω, (f ω) ^ 2 ∂P) := by
  set c := ∫ ω, f ω ∂P
  have hc_nonneg : 0 ≤ c := integral_nonneg hf_nonneg
  have h_lin_int : Integrable (fun ω ↦ 2 * c * f ω - c ^ 2) P :=
    (hf_int.const_mul (2 * c)).sub (integrable_const (c ^ 2))
  have hpw : ∀ ω, 2 * c * f ω - c ^ 2 ≤ (f ω) ^ 2 := fun ω ↦ by
    nlinarith [sq_nonneg (f ω - c)]
  have hmono := integral_mono h_lin_int hf2_int hpw
  rw [integral_sub (hf_int.const_mul (2 * c)) (integrable_const (c ^ 2)),
    integral_const_mul, integral_const, probReal_univ, one_smul] at hmono
  have hsq : c ^ 2 ≤ ∫ ω, (f ω) ^ 2 ∂P := by dsimp [c] at hmono ⊢; nlinarith
  exact (Real.sqrt_sq hc_nonneg).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma sum_range_mul_le_sqrt_mul_sqrt' (f g : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range n, f k * g k ≤
      Real.sqrt (∑ k ∈ Finset.range n, (f k) ^ 2) *
        Real.sqrt (∑ k ∈ Finset.range n, (g k) ^ 2) := by
  have hA : 0 ≤ ∑ k ∈ Finset.range n, (f k) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  calc
    ∑ k ∈ Finset.range n, f k * g k
        ≤ |∑ k ∈ Finset.range n, f k * g k| := le_abs_self _
    _ = Real.sqrt ((∑ k ∈ Finset.range n, f k * g k) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt ((∑ k ∈ Finset.range n, (f k) ^ 2) * (∑ k ∈ Finset.range n, (g k) ^ 2)) :=
          Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) f g)
    _ = Real.sqrt (∑ k ∈ Finset.range n, (f k) ^ 2) *
          Real.sqrt (∑ k ∈ Finset.range n, (g k) ^ 2) := Real.sqrt_mul hA _

private lemma sum_nat_add_one_rpow_le_one_add_integral' {p : ℝ} (hp : p ≤ 0) (hp_ne : p ≠ -1)
    (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
      1 + ((1 + (t : ℝ)) ^ (p + 1) - 1) / (p + 1) := by
  have hint (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun x : ℝ ↦ (1 + x) ^ p) MeasureTheory.volume a b :=
    (ContinuousOn.rpow_const (continuous_const.add continuous_id).continuousOn fun x hx ↦
      Or.inl (by dsimp; linarith [hx.1, ha])).intervalIntegrable_of_Icc hab
  have hsum_int : ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ p ≤
      1 + ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [Finset.sum_range_succ]
      have hint2 := hint (t : ℝ) ((t : ℝ) + 1) (Nat.cast_nonneg t)
        (le_add_of_nonneg_right zero_le_one)
      have hterm : (1 + ((t + 1 : ℕ) : ℝ)) ^ p ≤
          ∫ x in (t : ℝ)..((t : ℝ) + 1), (1 + x) ^ p := by
        rw [show (1 + ((t + 1 : ℕ) : ℝ)) ^ p =
          ∫ _x in (t : ℝ)..((t : ℝ) + 1), (1 + ((t + 1 : ℕ) : ℝ)) ^ p by
            simp [intervalIntegral.integral_const]]
        exact intervalIntegral.integral_mono_on (le_add_of_nonneg_right zero_le_one)
          intervalIntegrable_const hint2 fun x hx ↦ Real.rpow_le_rpow_of_nonpos
            (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) t]) (by push_cast; linarith [hx.2]) hp
      have hsplit : (∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p) +
          (∫ x in (t : ℝ)..((t : ℝ) + 1), (1 + x) ^ p) =
          ∫ x in (0 : ℝ)..((t + 1 : ℕ) : ℝ), (1 + x) ^ p := by
        push_cast
        exact intervalIntegral.integral_add_adjacent_intervals
          (hint 0 (t : ℝ) le_rfl (Nat.cast_nonneg t)) hint2
      linarith
  have hcomp : ∫ x in (0 : ℝ)..(t : ℝ), (1 + x) ^ p =
      ∫ x in (1 : ℝ)..(1 + (t : ℝ)), x ^ p := by
    simpa [add_comm] using intervalIntegral.integral_comp_add_left (fun x : ℝ ↦ x ^ p) (1 : ℝ)
      (a := (0 : ℝ)) (b := (t : ℝ))
  have h0_notin : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (t : ℝ)) := by
    rw [Set.uIcc_of_le (by linarith [Nat.cast_nonneg (α := ℝ) t])]
    exact fun hmem ↦ by linarith [hmem.1]
  rw [hcomp, integral_rpow (Or.inr ⟨hp_ne, h0_notin⟩), Real.one_rpow] at hsum_int
  exact hsum_int

private lemma powerStepSize_div_sq' (η₀ δ₀ α β : ℝ) (k : ℕ) :
    powerStepSize η₀ α k / (powerStepSize δ₀ β k) ^ 2 =
      (η₀ / δ₀ ^ 2) * (1 + (k : ℝ)) ^ (2 * β - α) := by
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  rw [powerStepSize_apply, powerStepSize_apply, mul_pow,
    ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-β)), ← Real.rpow_mul hk_pos.le]
  push_cast
  rw [show -β * 2 = -(2 * β) by ring, ← div_mul_div_comm,
    ← Real.rpow_sub hk_pos, show -α - -(2 * β) = 2 * β - α by ring]

private lemma continuous_gradient_smoothedPerfRisk'' {d : ℕ} {Z : Type*} [MeasurableSpace Z]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z} {δ : ℝ}
    (hcont : Continuous (perfRisk ℓ D)) (hδ : 0 < δ) :
    Continuous (gradient (smoothedPerfRisk ℓ D δ)) :=
  (toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.continuous.comp
    ((contDiff_smoothedPerfRisk hcont hδ).continuous_fderiv one_ne_zero)

/-- Uniform gradient norm bound `‖∇𝓛_δ(θ)‖ ≤ d * G / δ` for the smoothed performative risk
under `IsSmoothPerfRisk` and `HasBoundedLoss`. -/
theorem norm_gradient_smoothedPerfRisk_le_div {d : ℕ} {Z : Type*} [MeasurableSpace Z] [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L G δ : ℝ} [∀ θ', IsProbabilityMeasure (D θ')]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G) (hδ : 0 < δ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖gradient (smoothedPerfRisk ℓ D δ) θ‖ ≤ (d : ℝ) * G / δ := by
  have := nontrivial_euclideanSpace_of_neZero'' d
  rw [← expected_onePointGradEst_eq_gradient_smoothedPerfRisk_of_hasBoundedLoss
    hδ hLip.continuous hG θ]
  refine (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ))
    (Filter.Eventually.of_forall fun u ↦ ?_)).trans_eq (by simp)
  refine (norm_integral_le_of_norm_le (integrable_const ((d : ℝ) * G / δ))
    (Filter.Eventually.of_forall fun z ↦ ?_)).trans_eq (by simp)
  exact norm_onePointGradEst_sphere_le hδ (hG.abs_le _ _)

end SmoothTermHelpers

/-! ### 2. Bounding `I₃(t)` (Lemma C.3) -/

section BoundTermI3

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma norm_smoothed_grad_bias_sub_le [NeZero d]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L G δk lam : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hδk : 0 < δk) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (τk : ℕ)
    (θ : EuclideanSpace ℝ (Fin d)) :
    ‖(1 - lam) • (∑ m ∈ Finset.Icc 1 τk,
        lam ^ (τk - m) • gradient (smoothedPerfRisk ℓ D δk) θ) -
      gradient (perfRisk ℓ D) θ‖ ≤
      L * δk + lam ^ τk * ((d : ℝ) * G / δk) := by
  have hsum_w : (1 - lam) * ∑ m ∈ Finset.Icc 1 τk, lam ^ (τk - m) = 1 - lam ^ τk := by
    rw [sum_Icc_lam_pow_eq hlam₁.ne τk]
    have h1m : 1 - lam ≠ 0 := (sub_pos.mpr hlam₁).ne'
    field_simp [h1m]
  have hid : (1 - lam) • (∑ m ∈ Finset.Icc 1 τk,
        lam ^ (τk - m) • gradient (smoothedPerfRisk ℓ D δk) θ) -
      gradient (perfRisk ℓ D) θ =
      (gradient (smoothedPerfRisk ℓ D δk) θ - gradient (perfRisk ℓ D) θ) -
        lam ^ τk • gradient (smoothedPerfRisk ℓ D δk) θ := by
    rw [← Finset.sum_smul, smul_smul, hsum_w, sub_smul, one_smul]
    abel
  rw [hid]
  have h1 : ‖gradient (smoothedPerfRisk ℓ D δk) θ - gradient (perfRisk ℓ D) θ‖ ≤ L * δk :=
    (norm_gradient_smoothedPerfRisk_sub_gradient_le hLip hδk θ).trans_eq (mul_comm _ _)
  have h2 : ‖lam ^ τk • gradient (smoothedPerfRisk ℓ D δk) θ‖ ≤
      lam ^ τk * ((d : ℝ) * G / δk) := by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg hlam₀ _)]
    exact mul_le_mul_of_nonneg_left
      (norm_gradient_smoothedPerfRisk_le_div hLip hG hδk θ) (pow_nonneg hlam₀ _)
  exact (norm_sub_le _ _).trans (add_le_add h1 h2)

private lemma termI3_le_sum_gk_mul
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {D : EuclideanSpace ℝ (Fin d) → Measure Z}
    {L G : ℝ} [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} (hδ : ∀ k, 0 < δ k)
    {w : ℕ → ℝ} (hw : ∀ k θ,
      ‖(1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k),
          lam ^ (τ k - m) • gradient (smoothedPerfRisk ℓ D (δ k)) θ) -
        gradient (perfRisk ℓ D) θ‖ ≤ w k)
    (t : ℕ) :
    termI3 P ℓ D δ η lam τ t ≤
      ∑ k ∈ Finset.range (t + 1),
        Real.sqrt (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P) * w k := by
  rw [termI3_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  have hδk := hδ k
  let gkFun : (Π n, OuterX d Z n) → EuclideanSpace ℝ (Fin d) :=
    fun ω ↦ gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)
  let bkFun : (Π n, OuterX d Z n) → EuclideanSpace ℝ (Fin d) := fun ω ↦
    (1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k),
      lam ^ (τ k - m) • gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω)) -
      gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)
  have hgk_meas : Measurable gkFun :=
    hLip.lipschitzWith_gradient.continuous.measurable.comp
      (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
  have hsm_meas : Measurable fun ω : Π n, OuterX d Z n ↦
      gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω) :=
    (continuous_gradient_smoothedPerfRisk'' hLip.continuous hδk).measurable.comp
      (dfoTheta_measurable hG.measurable_uncurry δ η lam τ k)
  have hsum_meas : Measurable fun ω : Π n, OuterX d Z n ↦
      ∑ m ∈ Finset.Icc 1 (τ k), lam ^ (τ k - m) •
        gradient (smoothedPerfRisk ℓ D (δ k)) (dfoTheta ℓ δ η lam τ k ω) :=
    Finset.measurable_fun_sum (Finset.Icc 1 (τ k)) fun m _ ↦ hsm_meas.const_smul (lam ^ (τ k - m))
  have hbk_meas : Measurable bkFun := (hsum_meas.const_smul (1 - lam)).sub hgk_meas
  have hgk_bdd (ω : Π n, OuterX d Z n) : ‖gkFun ω‖ ≤ 2 * Real.sqrt (L * G) :=
    norm_gradient_perfRisk_le hLip hG _
  have h_inner_int : Integrable (fun ω ↦ -⟪gkFun ω, bkFun ω⟫) P := by
    have hm : Measurable fun ω ↦ -⟪gkFun ω, bkFun ω⟫ :=
      (Continuous.measurable2 continuous_inner hgk_meas hbk_meas).neg
    refine Integrable.of_bound hm.aestronglyMeasurable (2 * Real.sqrt (L * G) * max (w k) 0)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_neg]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hgk_bdd ω) ((hw k _).trans (le_max_left _ _)) (norm_nonneg _) (by positivity))
  have hgk_norm_int : Integrable (fun ω ↦ ‖gkFun ω‖) P :=
    Integrable.of_bound hgk_meas.norm.aestronglyMeasurable (2 * Real.sqrt (L * G))
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hgk_bdd ω)
  have hgk_sq_int : Integrable (fun ω ↦ ‖gkFun ω‖ ^ 2) P :=
    Integrable.of_bound (hgk_meas.norm.pow_const 2).aestronglyMeasurable
      ((2 * Real.sqrt (L * G)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hgk_bdd ω) 2)
  have hw_nn : 0 ≤ w k := (norm_nonneg _).trans (hw k 0)
  rw [← integral_neg]
  calc
    ∫ ω, -⟪gkFun ω, bkFun ω⟫ ∂P
        ≤ ∫ ω, ‖gkFun ω‖ * w k ∂P := by
          refine integral_mono h_inner_int (hgk_norm_int.mul_const (w k)) fun ω ↦ ?_
          exact (le_abs_self _).trans ((abs_neg _).trans_le
            ((abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hw k _) (norm_nonneg _))))
    _ = (∫ ω, ‖gkFun ω‖ ∂P) * w k := integral_mul_const _ _
    _ ≤ Real.sqrt (∫ ω, ‖gkFun ω‖ ^ 2 ∂P) * w k :=
          mul_le_mul_of_nonneg_right
            (integral_le_sqrt_integral_sq' P (fun _ ↦ norm_nonneg _) hgk_norm_int hgk_sq_int)
            hw_nn

private lemma sum_termI3_tail_sq_le {L G δ₀ β : ℝ} (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ₀ : 0 ≤ δ₀)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2) (t : ℕ) :
    ∑ k ∈ Finset.range (t + 1),
        (L * powerStepSize δ₀ β k + G * (1 + (k : ℝ)) ^ (β - 1)) ^ 2 ≤
      (constC3 L G δ₀ β) ^ 2 * (1 + (t : ℝ)) ^ (1 - 2 * β) := by
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have ht_ge : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hden1 : 0 < 1 - 2 * β := by linarith
  have hden2 : 0 < 1 - β := by linarith
  have h1β_le : 1 - β ≤ 1 := by linarith
  set y : ℝ := (1 + (t : ℝ)) ^ (1 - 2 * β)
  have hy_ge : 1 ≤ y := Real.one_le_rpow ht_ge hden1.le
  have hy_pos : 0 < y := by linarith
  have hS1 : ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-2 * β) ≤
      (y - 2 * β) / (1 - 2 * β) := by
    have h := sum_nat_add_one_rpow_le_one_add_integral' (p := -2 * β)
      (by linarith) (by linarith) t
    refine h.trans_eq ?_
    rw [show -2 * β + 1 = 1 - 2 * β by ring]
    change 1 + (y - 1) / (1 - 2 * β) = (y - 2 * β) / (1 - 2 * β)
    field_simp [hden1.ne']
    ring
  have hS2 : ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1)) ≤
      (2 - 2 * β - y⁻¹) / (1 - 2 * β) := by
    have h := sum_nat_add_one_rpow_le_one_add_integral' (p := 2 * (β - 1))
      (by linarith) (by linarith) t
    refine h.trans_eq ?_
    have hinv : (1 + (t : ℝ)) ^ (2 * (β - 1) + 1) = y⁻¹ := by
      dsimp [y]
      rw [← Real.rpow_neg ht_pos.le]
      congr 1; ring
    rw [hinv, show 2 * (β - 1) + 1 = -(1 - 2 * β) by ring]
    field_simp [hden1.ne']
    ring
  set M0 : ℝ := max (L * δ₀) (G * Real.sqrt (1 - β))
  have hM0_nn : 0 ≤ M0 := le_trans (mul_nonneg hL hδ₀) (le_max_left _ _)
  have hLδ_sq : (L * δ₀) ^ 2 ≤ M0 ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hL hδ₀) (le_max_left _ _) 2
  have hG_sq : G ^ 2 ≤ M0 ^ 2 / (1 - β) := by
    have h1 : G * Real.sqrt (1 - β) ≤ M0 := le_max_right _ _
    have hsq : (G * Real.sqrt (1 - β)) ^ 2 ≤ M0 ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hG (Real.sqrt_nonneg _)) h1 2
    rw [mul_pow, Real.sq_sqrt hden2.le] at hsq
    exact (le_div_iff₀ hden2).mpr hsq
  have hsplit : ∑ k ∈ Finset.range (t + 1),
      (L * powerStepSize δ₀ β k + G * (1 + (k : ℝ)) ^ (β - 1)) ^ 2 ≤
      2 * ((L * δ₀) ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-2 * β) +
        G ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1))) := by
    calc
      ∑ k ∈ Finset.range (t + 1), (L * powerStepSize δ₀ β k + G * (1 + (k : ℝ)) ^ (β - 1)) ^ 2
          ≤ ∑ k ∈ Finset.range (t + 1),
              2 * ((L * δ₀) ^ 2 * (1 + (k : ℝ)) ^ (-2 * β) +
                G ^ 2 * (1 + (k : ℝ)) ^ (2 * (β - 1))) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
            have hr1 : ((1 + (k : ℝ)) ^ (-β)) ^ 2 = (1 + (k : ℝ)) ^ (-2 * β) := by
              rw [← Real.rpow_natCast ((1 + (k : ℝ)) ^ (-β)) 2, ← Real.rpow_mul hk_pos.le]
              push_cast; ring_nf
            have hr2 : ((1 + (k : ℝ)) ^ (β - 1)) ^ 2 = (1 + (k : ℝ)) ^ (2 * (β - 1)) := by
              rw [← Real.rpow_natCast ((1 + (k : ℝ)) ^ (β - 1)) 2, ← Real.rpow_mul hk_pos.le]
              push_cast; ring_nf
            have hpw : (L * powerStepSize δ₀ β k + G * (1 + (k : ℝ)) ^ (β - 1)) ^ 2 ≤
                2 * ((L * powerStepSize δ₀ β k) ^ 2 + (G * (1 + (k : ℝ)) ^ (β - 1)) ^ 2) := by
              nlinarith [sq_nonneg (L * powerStepSize δ₀ β k - G * (1 + (k : ℝ)) ^ (β - 1))]
            refine hpw.trans_eq ?_
            rw [powerStepSize_apply, mul_pow, mul_pow, mul_pow, hr1, hr2]; ring
      _ = 2 * ((L * δ₀) ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-2 * β) +
            G ^ 2 * ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1))) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hS_nn1 : 0 ≤ ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (-2 * β) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hS_nn2 : 0 ≤ ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * (β - 1)) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hcomb : (y - 2 * β) / (1 - 2 * β) + ((2 - 2 * β - y⁻¹) / (1 - 2 * β)) / (1 - β) ≤
      2 * y / (1 - 2 * β) := by
    have hfrac : ((2 - 2 * β - y⁻¹) / (1 - 2 * β)) / (1 - β) =
        (2 - (y * (1 - β))⁻¹) / (1 - 2 * β) := by field_simp [hden1.ne', hden2.ne', hy_pos.ne']
    rw [hfrac, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hden1.le
    have hinv_le : y⁻¹ ≤ (y * (1 - β))⁻¹ :=
      (inv_le_inv₀ hy_pos (mul_pos hy_pos hden2)).mpr (mul_le_of_le_one_right hy_pos.le h1β_le)
    have hamgm : 2 ≤ y + y⁻¹ := by
      have hmul : 2 * y ≤ y ^ 2 + 1 := by linarith [sq_nonneg (y - 1)]
      have := (div_le_div_iff_of_pos_right hy_pos).mpr hmul
      field_simp [hy_pos.ne'] at this ⊢; linarith
    linarith
  calc
    ∑ k ∈ Finset.range (t + 1), (L * powerStepSize δ₀ β k + G * (1 + (k : ℝ)) ^ (β - 1)) ^ 2
        ≤ 2 * ((L * δ₀) ^ 2 * ((y - 2 * β) / (1 - 2 * β)) +
            G ^ 2 * ((2 - 2 * β - y⁻¹) / (1 - 2 * β))) :=
          hsplit.trans (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left hS1 (sq_nonneg _))
            (mul_le_mul_of_nonneg_left hS2 (sq_nonneg _))) zero_le_two)
    _ ≤ 2 * (M0 ^ 2 * ((y - 2 * β) / (1 - 2 * β)) +
          (M0 ^ 2 / (1 - β)) * ((2 - 2 * β - y⁻¹) / (1 - 2 * β))) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_right hLδ_sq (hS_nn1.trans hS1))
          (mul_le_mul_of_nonneg_right hG_sq (hS_nn2.trans hS2))) zero_le_two
    _ = 2 * M0 ^ 2 * ((y - 2 * β) / (1 - 2 * β) +
          ((2 - 2 * β - y⁻¹) / (1 - 2 * β)) / (1 - β)) := by ring
    _ ≤ 2 * M0 ^ 2 * (2 * y / (1 - 2 * β)) := mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (constC3 L G δ₀ β) ^ 2 * (1 + (t : ℝ)) ^ (1 - 2 * β) := by
          rw [constC3_apply, mul_pow, div_pow, Real.sq_sqrt hden1.le]; dsimp [M0, y]; ring

private lemma termI3_tail_sum_le
    {P : Measure (Π n, OuterX d Z n)}
    (ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ) (D : EuclideanSpace ℝ (Fin d) → Measure Z)
    {L G δ₀ β : ℝ} {η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ}
    (hL : 0 ≤ L) (hG : 0 ≤ G) (hδ₀ : 0 ≤ δ₀) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2) (t : ℕ) :
    let δ := powerStepSize δ₀ β
    ∑ k ∈ Finset.range (t + 1),
        Real.sqrt (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P) *
          (L * δ k + G * (1 + (k : ℝ)) ^ (β - 1)) ≤
      constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
        (1 + (t : ℝ)) ^ (1 - β) := by
  intro δ
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hden1 : 0 < 1 - 2 * β := by linarith
  have hC3_nn : 0 ≤ constC3 L G δ₀ β := by
    rw [constC3_apply]
    have hmax : 0 ≤ max (L * δ₀) (G * Real.sqrt (1 - β)) :=
      le_trans (mul_nonneg hL hδ₀) (le_max_left _ _)
    positivity
  let gk : ℕ → ℝ := fun k ↦
    Real.sqrt (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P)
  let wt : ℕ → ℝ := fun k ↦ L * δ k + G * (1 + (k : ℝ)) ^ (β - 1)
  have hgk_sq : ∑ k ∈ Finset.range (t + 1), (gk k) ^ 2 =
      gradNormSqSum P ℓ D δ η lam τ t := by
    rw [gradNormSqSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hwt_sq : Real.sqrt (∑ k ∈ Finset.range (t + 1), (wt k) ^ 2) ≤
      constC3 L G δ₀ β * (1 + (t : ℝ)) ^ (1 / 2 - β) := by
    refine (Real.sqrt_le_sqrt (sum_termI3_tail_sq_le hL hG hδ₀ hβ₀ hβ₁ t)).trans_eq ?_
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC3_nn, Real.sqrt_eq_rpow,
      ← Real.rpow_mul ht_pos.le]
    congr 2; ring
  calc
    ∑ k ∈ Finset.range (t + 1), gk k * wt k
        ≤ Real.sqrt (∑ k ∈ Finset.range (t + 1), (gk k) ^ 2) *
            Real.sqrt (∑ k ∈ Finset.range (t + 1), (wt k) ^ 2) :=
          sum_range_mul_le_sqrt_mul_sqrt' gk wt (t + 1)
    _ ≤ Real.sqrt (gradNormSqSum P ℓ D δ η lam τ t) *
          (constC3 L G δ₀ β * (1 + (t : ℝ)) ^ (1 / 2 - β)) := by
        rw [hgk_sq]
        exact mul_le_mul_of_nonneg_left hwt_sq (Real.sqrt_nonneg _)
    _ = constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - β) := by
        rw [sqrt_gradNormSqSum_eq,
          show (1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
              (constC3 L G δ₀ β * (1 + (t : ℝ)) ^ (1 / 2 - β)) =
            constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
              ((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * (1 + (t : ℝ)) ^ (1 / 2 - β)) by ring,
          ← Real.rpow_add ht_pos]
        congr 2; ring

private lemma tail_weight_of_tau_bound {d : ℕ} (hd : 0 < d) {ρ lam δ₀ G β : ℝ}
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hδ₀ : 0 < δ₀) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hG : 0 ≤ G)
    {k τk : ℕ} (hτ1 : 1 ≤ τk)
    (hτ : 0 < max ρ lam →
      (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
        Real.log (1 / max ρ lam) ≤ (τk : ℝ)) :
    lam ^ τk * ((d : ℝ) * G / powerStepSize δ₀ β k) ≤ G * (1 + (k : ℝ)) ^ (β - 1) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hpow_le : (max ρ lam) ^ τk ≤ δ₀ / ((d : ℝ) * (1 + (k : ℝ))) := by
    rcases eq_or_lt_of_le (le_trans hρ₀ (le_max_left ρ lam)) with hzero | hpos
    · rw [← hzero, zero_pow (by omega)]
      positivity
    · exact max_pow_tau_le_div hρ₀ hρ₁ hlam₁ hd hδ₀ hτ1 (hτ hpos)
  have hlam_pow : lam ^ τk ≤ (max ρ lam) ^ τk :=
    pow_le_pow_left₀ hlam₀ (le_max_right ρ lam) τk
  have hδk_pos : 0 < powerStepSize δ₀ β k := powerStepSize_pos hδ₀ β k
  calc
    lam ^ τk * ((d : ℝ) * G / powerStepSize δ₀ β k)
        ≤ (max ρ lam) ^ τk * ((d : ℝ) * G / powerStepSize δ₀ β k) :=
          mul_le_mul_of_nonneg_right hlam_pow (by positivity)
    _ ≤ (δ₀ / ((d : ℝ) * (1 + (k : ℝ)))) * ((d : ℝ) * G / powerStepSize δ₀ β k) :=
          mul_le_mul_of_nonneg_right hpow_le (by positivity)
    _ = G * (1 + (k : ℝ)) ^ (β - 1) := by
          rw [powerStepSize_apply, Real.rpow_neg hk_pos.le,
            show β - 1 = β + (-1 : ℝ) by ring, Real.rpow_add hk_pos, Real.rpow_neg_one]
          field_simp [hd_pos.ne', hδ₀.ne', hk_pos.ne']

/-- **Upper bound on `I₃(t)` (Lemma C.3)**: under `IsSmoothPerfRisk`, `HasBoundedLoss`,
`0 ≤ ρ < 1`, `0 < δ₀`, `0 ≤ lam < 1`, `0 ≤ β < 1 / 2`, and the `(log (1 + k) + log (d / δ₀))`
epoch-length threshold, `termI3 P ℓ D δ η lam τ t ≤ constC3 L G δ₀ β * √(avgGradNormSq ...) *
(1 + t) ^ (1 - β)` for every `t : ℕ`. -/
theorem termI3_le [NeZero d]
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G ρ δ₀ β lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hδ₀ : 0 < δ₀) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2) {η : ℕ → ℝ} {τ : ℕ → ℕ}
    (hτ : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam →
        (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
          Real.log (1 / max ρ lam) ≤ (τ k : ℝ)))
    (t : ℕ) :
    let δ := powerStepSize δ₀ β
    termI3 P ℓ D δ η lam τ t ≤
      constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
        (1 + (t : ℝ)) ^ (1 - β) := by
  intro δ
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hsum := termI3_le_sum_gk_mul (P := P) hLip hG (η := η) (lam := lam) (τ := τ)
    (fun k ↦ powerStepSize_pos hδ₀ β k) (w := fun k ↦ L * δ k + G * (1 + (k : ℝ)) ^ (β - 1))
    (fun k θ ↦ (norm_smoothed_grad_bias_sub_le hLip hG (powerStepSize_pos hδ₀ β k)
        hlam₀ hlam₁ (τ k) θ).trans
      (add_le_add le_rfl (tail_weight_of_tau_bound hd_pos hρ₀ hρ₁ hδ₀ hlam₀ hlam₁ hG.nonneg
        (hτ k).1 (hτ k).2))) t
  exact hsum.trans (termI3_tail_sum_le ℓ D hLip.nonneg hG.nonneg hδ₀.le hβ₀ hβ₁ t)

/-- **Eventual slack bound on `I₃(t)`**: if the `(log (1 + k) + log (d / δ₀))` epoch-length
threshold holds for all `k ≥ k₀`, then for any `ε > 0`, `termI3 P ℓ D δ η lam τ t ≤
(constC3 L G δ₀ β + ε) * √(avgGradNormSq ...) * (1 + t) ^ (1 - β)` for all sufficiently
large `t`. -/
theorem termI3_le_mul_eventually [NeZero d]
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G ρ δ₀ β lam ε : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ < 1) (hδ₀ : 0 < δ₀) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2) (hε : 0 < ε) {η : ℕ → ℝ} {τ : ℕ → ℕ}
    (hk₀ : ∃ k₀ : ℕ, ∀ k, 1 ≤ τ k ∧
      (k₀ ≤ k → 0 < max ρ lam →
        (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
          Real.log (1 / max ρ lam) ≤ (τ k : ℝ))) :
    let δ := powerStepSize δ₀ β
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI3 P ℓ D δ η lam τ t ≤
        (constC3 L G δ₀ β + ε) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - β) := by
  intro δ
  obtain ⟨k₀, hk₀⟩ := hk₀
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  let wt : ℕ → ℝ := fun k ↦ L * δ k + G * (1 + (k : ℝ)) ^ (β - 1)
  let wp : ℕ → ℝ := fun k ↦ if k < k₀ then ((d : ℝ) * G / δ₀) * (1 + (k : ℝ)) ^ β else 0
  let C_pre : ℝ := ∑ k ∈ Finset.range k₀, (((d : ℝ) * G / δ₀) * (1 + (k : ℝ)) ^ β) ^ 2
  obtain ⟨t₀, ht₀⟩ := exists_threshold_rpow_le_rpow
    (p₁ := -(1 / 2 - β)) (p₂ := 0) (by linarith) (Real.sqrt C_pre / ε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hw (k : ℕ) (θ : EuclideanSpace ℝ (Fin d)) :
      ‖(1 - lam) • (∑ m ∈ Finset.Icc 1 (τ k),
          lam ^ (τ k - m) • gradient (smoothedPerfRisk ℓ D (δ k)) θ) -
        gradient (perfRisk ℓ D) θ‖ ≤ wt k + wp k := by
    refine (norm_smoothed_grad_bias_sub_le hLip hG (powerStepSize_pos hδ₀ β k)
      hlam₀ hlam₁ (τ k) θ).trans ?_
    by_cases hlt : k < k₀
    · have hlam_le1 : lam ^ τ k ≤ 1 := pow_le_one₀ hlam₀ hlam₁.le
      have hdiv_eq : (d : ℝ) * G / δ k = ((d : ℝ) * G / δ₀) * (1 + (k : ℝ)) ^ β := by
        have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
        dsimp [δ]; rw [powerStepSize_apply, Real.rpow_neg hk_pos.le]
        field_simp [hδ₀.ne']
      have hdiv_nn : 0 ≤ (d : ℝ) * G / δ k :=
        div_nonneg (mul_nonneg (Nat.cast_nonneg _) hG.nonneg) (powerStepSize_pos hδ₀ β k).le
      have hpre : lam ^ τ k * ((d : ℝ) * G / δ k) ≤ wp k := by
        simp only [wp, hlt, ↓reduceIte, ← hdiv_eq]
        exact mul_le_of_le_one_left hdiv_nn hlam_le1
      have hwt_nn : 0 ≤ G * (1 + (k : ℝ)) ^ (β - 1) :=
        mul_nonneg hG.nonneg (by positivity)
      dsimp [wt]
      linarith
    · have hge : k₀ ≤ k := not_lt.mp hlt
      have hwp0 : wp k = 0 := by simp only [wp, hlt, ↓reduceIte]
      rw [hwp0, add_zero]
      exact add_le_add le_rfl (tail_weight_of_tau_bound hd_pos hρ₀ hρ₁ hδ₀ hlam₀ hlam₁ hG.nonneg
        (hk₀ k).1 ((hk₀ k).2 hge))
  have hsum := termI3_le_sum_gk_mul (P := P) hLip hG (η := η) (lam := lam) (τ := τ)
    (fun k ↦ powerStepSize_pos hδ₀ β k) hw t
  let gk : ℕ → ℝ := fun k ↦
    Real.sqrt (∫ ω, ‖gradient (perfRisk ℓ D) (dfoTheta ℓ δ η lam τ k ω)‖ ^ 2 ∂P)
  have hsplit : ∑ k ∈ Finset.range (t + 1), gk k * (wt k + wp k) =
      (∑ k ∈ Finset.range (t + 1), gk k * wt k) +
        (∑ k ∈ Finset.range (t + 1), gk k * wp k) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
  have htail := termI3_tail_sum_le (P := P) ℓ D hLip.nonneg hG.nonneg hδ₀.le hβ₀ hβ₁
    (η := η) (lam := lam) (τ := τ) t
  have hwp_sum_le : ∑ k ∈ Finset.range (t + 1), (wp k) ^ 2 ≤ C_pre := by
    calc
      ∑ k ∈ Finset.range (t + 1), (wp k) ^ 2
          ≤ ∑ k ∈ Finset.range (max (t + 1) k₀), (wp k) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (le_max_left _ _)) fun _ _ _ ↦ sq_nonneg _
      _ = ∑ k ∈ Finset.range k₀, (wp k) ^ 2 := by
            refine (Finset.sum_subset (Finset.range_mono (le_max_right _ _))
              fun k _ hnot ↦ ?_).symm
            rw [Finset.mem_range] at hnot
            simp only [wp, hnot, ↓reduceIte, sq, mul_zero]
      _ = C_pre := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [Finset.mem_range] at hk
            simp only [wp, hk, ↓reduceIte]
  have hpre_bd : Real.sqrt (∑ k ∈ Finset.range (t + 1), (wp k) ^ 2) ≤
      ε * (1 + (t : ℝ)) ^ (1 / 2 - β) := by
    have ht0 := ht₀ t ht
    simp only [neg_zero, Real.rpow_zero, mul_one, neg_neg] at ht0
    have hmul := mul_le_mul_of_nonneg_left ht0 hε.le
    rw [mul_div_cancel₀ _ hε.ne'] at hmul
    exact (Real.sqrt_le_sqrt hwp_sum_le).trans hmul
  have hgk_sq : ∑ k ∈ Finset.range (t + 1), (gk k) ^ 2 = gradNormSqSum P ℓ D δ η lam τ t := by
    rw [gradNormSqSum_def]
    exact Finset.sum_congr rfl fun k _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpre_sum : ∑ k ∈ Finset.range (t + 1), gk k * wp k ≤
      ε * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) * (1 + (t : ℝ)) ^ (1 - β) := by
    calc
      ∑ k ∈ Finset.range (t + 1), gk k * wp k
          ≤ Real.sqrt (∑ k ∈ Finset.range (t + 1), (gk k) ^ 2) *
              Real.sqrt (∑ k ∈ Finset.range (t + 1), (wp k) ^ 2) :=
            sum_range_mul_le_sqrt_mul_sqrt' gk wp (t + 1)
      _ ≤ Real.sqrt (gradNormSqSum P ℓ D δ η lam τ t) *
            (ε * (1 + (t : ℝ)) ^ (1 / 2 - β)) := by
          rw [hgk_sq]
          exact mul_le_mul_of_nonneg_left hpre_bd (Real.sqrt_nonneg _)
      _ = ε * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) * (1 + (t : ℝ)) ^ (1 - β) := by
          rw [sqrt_gradNormSqSum_eq,
            show (1 + (t : ℝ)) ^ (1 / 2 : ℝ) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
                (ε * (1 + (t : ℝ)) ^ (1 / 2 - β)) =
              ε * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
                ((1 + (t : ℝ)) ^ (1 / 2 : ℝ) * (1 + (t : ℝ)) ^ (1 / 2 - β)) by ring,
            ← Real.rpow_add ht_pos]
          congr 2; ring
  calc
    termI3 P ℓ D δ η lam τ t
        ≤ (∑ k ∈ Finset.range (t + 1), gk k * wt k) +
            (∑ k ∈ Finset.range (t + 1), gk k * wp k) := hsum.trans_eq hsplit
    _ ≤ constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - β) +
          ε * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) * (1 + (t : ℝ)) ^ (1 - β) :=
        add_le_add htail hpre_sum
    _ = (constC3 L G δ₀ β + ε) * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - β) := by ring

/-- **Upper bound on `I₃(t)` at `lam = 0` (`DFO(0)`)**: requires only `1 ≤ τ k` (no mixing-time
threshold or `ρ` needed because `0 ^ (τ k) = 0`). -/
theorem termI3_le_lam_zero [NeZero d]
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G δ₀ β : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hδ₀ : 0 < δ₀) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2) {η : ℕ → ℝ} {τ : ℕ → ℕ}
    (hτ : ∀ k, 1 ≤ τ k) (t : ℕ) :
    let δ := powerStepSize δ₀ β
    termI3 P ℓ D δ η 0 τ t ≤
      constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η 0 τ t) *
        (1 + (t : ℝ)) ^ (1 - β) := by
  intro δ
  have hsum := termI3_le_sum_gk_mul (P := P) hLip hG (η := η) (lam := 0) (τ := τ)
    (fun k ↦ powerStepSize_pos hδ₀ β k) (w := fun k ↦ L * δ k + G * (1 + (k : ℝ)) ^ (β - 1))
    (fun k θ ↦ by
      refine (norm_smoothed_grad_bias_sub_le hLip hG (powerStepSize_pos hδ₀ β k)
        le_rfl zero_lt_one (τ k) θ).trans ?_
      have hpow0 : (0 : ℝ) ^ (τ k) = 0 := zero_pow (by have := hτ k; omega)
      rw [hpow0, zero_mul]
      exact add_le_add le_rfl (mul_nonneg hG.nonneg (by positivity))) t
  exact hsum.trans (termI3_tail_sum_le ℓ D hLip.nonneg hG.nonneg hδ₀.le hβ₀ hβ₁ t)

end BoundTermI3

/-! ### 3. Bounding `I₄(t)` Upper and Constant-Loss Lower Bounds (Lemma C.4) -/

section BoundTermI4

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma termI4_le_sum_step {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L G η₀ δ₀ α β lam : ℝ} {τ : ℕ → ℕ}
    (hG : HasBoundedLoss ℓ G) (hL : 0 ≤ L) (hη₀ : 0 ≤ η₀) (hδ₀ : 0 < δ₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (t : ℕ) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    termI4 P ℓ L δ η lam τ t ≤
      (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) * (η₀ / δ₀ ^ 2) *
        ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * β - α) := by
  intro δ η
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hsum_epoch (k : ℕ) :
      ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P ≤
        (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2 := by
    have hδk := powerStepSize_pos hδ₀ β k
    have hm :=
      (dfoEpochSum_measurable (Z := Z) hG.measurable_uncurry δ η lam τ k).norm.pow_const 2
    have hpw (ω : Π n, OuterX d Z n) :
        ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ≤ (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_dfoEpochSum_le hG hδk hlam₀ hlam₁ ω) 2
    refine (integral_mono (Integrable.of_bound hm.aestronglyMeasurable
      ((((d : ℝ) * G / δ k) / (1 - lam)) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpw ω))
      (integrable_const _) hpw).trans_eq (by simp)
  rw [termI4_def]
  calc
    (L * (1 - lam) / 2) * ∑ k ∈ Finset.range (t + 1),
        η k * ∫ ω, ‖dfoEpochSum ℓ δ η lam τ k ω‖ ^ 2 ∂P
        ≤ (L * (1 - lam) / 2) * ∑ k ∈ Finset.range (t + 1),
            η k * (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
            (div_nonneg (mul_nonneg hL h1m.le) zero_le_two)
          exact mul_le_mul_of_nonneg_left (hsum_epoch k) (powerStepSize_nonneg hη₀ α k)
    _ = (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) * (η₀ / δ₀ ^ 2) *
          ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * β - α) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hδk := (powerStepSize_pos hδ₀ β k).ne'
          have hdiv := powerStepSize_div_sq' η₀ δ₀ α β k
          change (L * (1 - lam) / 2) * (η k * (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2) =
            (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) * (η₀ / δ₀ ^ 2) *
              (1 + (k : ℝ)) ^ (2 * β - α)
          have hlin : (L * (1 - lam) / 2) * (η k * (((d : ℝ) * G / δ k) / (1 - lam)) ^ 2) =
              (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) * (η k / (δ k) ^ 2) := by
            field_simp [h1m.ne', hδk]
          rw [hlin]
          change (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) *
              (powerStepSize η₀ α k / (powerStepSize δ₀ β k) ^ 2) = _
          rw [hdiv]
          ring

/-- **Upper bound on `I₄(t)` (Lemma C.4)**: for `-1 < 2 * β - α ≤ 1`,
`termI4 P ℓ L δ η lam τ t ≤ constC4 L G η₀ δ₀ α β * (d ^ 2 / (1 - lam)) *
(1 + t) ^ (1 - (α - 2 * β))`. -/
theorem termI4_le {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L G η₀ δ₀ α β lam : ℝ} {τ : ℕ → ℕ}
    (hG : HasBoundedLoss ℓ G) (hL : 0 ≤ L) (hη₀ : 0 ≤ η₀) (hδ₀ : 0 < δ₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hαβ_gt : -1 < 2 * β - α) (hαβ_le : 2 * β - α ≤ 1)
    (t : ℕ) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    termI4 P ℓ L δ η lam τ t ≤
      constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam)) * (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hden : 0 < 2 * β - α + 1 := by linarith
  have hbase := termI4_le_sum_step (P := P) (α := α) (β := β) hG hL hη₀ hδ₀ hlam₀ hlam₁ (τ := τ) t
  have hr := sum_nat_add_one_rpow_le_two_div hαβ_gt hαβ_le t
  rw [show 2 * β - α + 1 = 1 - (α - 2 * β) by ring] at hr
  calc
    termI4 P ℓ L δ η lam τ t
        ≤ (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) * (η₀ / δ₀ ^ 2) *
            ((2 / (1 - (α - 2 * β))) * (1 + (t : ℝ)) ^ (1 - (α - 2 * β))) :=
          hbase.trans (mul_le_mul_of_nonneg_left hr (by have := hG.nonneg; positivity))
    _ = constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam)) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
          rw [constC4_apply]
          have hden' : 1 - (α - 2 * β) ≠ 0 := by linarith
          rw [show 2 * β - α + 1 = 1 - (α - 2 * β) by ring]
          field_simp [hden', h1m.ne', hδ₀.ne']

/-- **Sharpened half-factor bound on `I₄(t)` for `2 * β - α ≤ 0`**: avoids the integral-test
doubling factor, giving `(1 / 2) * constC4 L G η₀ δ₀ α β * (d ^ 2 / (1 - lam)) *
(1 + t) ^ (1 - (α - 2 * β))`. -/
theorem termI4_le_half {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L G η₀ δ₀ α β lam : ℝ} {τ : ℕ → ℕ}
    (hG : HasBoundedLoss ℓ G) (hL : 0 ≤ L) (hη₀ : 0 ≤ η₀) (hδ₀ : 0 < δ₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hαβ_gt : -1 < 2 * β - α) (hαβ_le : 2 * β - α ≤ 0)
    (t : ℕ) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    termI4 P ℓ L δ η lam τ t ≤
      (1 / 2) * constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam)) *
        (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hden : 0 < 2 * β - α + 1 := by linarith
  have hbase := termI4_le_sum_step (P := P) (α := α) (β := β) hG hL hη₀ hδ₀ hlam₀ hlam₁ (τ := τ) t
  have hr := sum_nat_add_one_rpow_le_of_neg hαβ_gt hαβ_le t
  rw [show 2 * β - α + 1 = 1 - (α - 2 * β) by ring] at hr
  calc
    termI4 P ℓ L δ η lam τ t
        ≤ (L * G ^ 2 / 2) * ((d : ℝ) ^ 2 / (1 - lam)) * (η₀ / δ₀ ^ 2) *
            ((1 + (t : ℝ)) ^ (1 - (α - 2 * β)) / (1 - (α - 2 * β))) :=
          hbase.trans (mul_le_mul_of_nonneg_left hr (by have := hG.nonneg; positivity))
    _ = (1 / 2) * constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam)) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
          rw [constC4_apply]
          have hden' : 1 - (α - 2 * β) ≠ 0 := by linarith
          rw [show 2 * β - α + 1 = 1 - (α - 2 * β) by ring]
          field_simp [hden', h1m.ne', hδ₀.ne']

omit [MeasurableSpace Z] in
/-- Exact Euclidean norm of `dfoGradEst` for a constant loss `ℓ(θ; z) = c`. -/
theorem norm_dfoGradEst_const_loss {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k m : ℕ}
    (hδ : 0 < δ k) (c : ℝ) (ω : Π n, OuterX d Z n) :
    ‖dfoGradEst (fun _ (_ : Z) ↦ c) δ η lam τ k m ω‖ = ((d : ℝ) / δ k) * |c| := by
  rw [dfoGradEst_def, norm_onePointGradEst_eq, norm_eq_of_mem_sphere (dfoDir k ω), mul_one,
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le)]

omit [MeasurableSpace Z] in
/-- Exact Euclidean norm of `dfoEpochSum` for a constant loss `ℓ(θ; z) = c` when `0 ≤ lam < 1`. -/
theorem norm_dfoEpochSum_const_loss {δ η : ℕ → ℝ} {lam : ℝ} {τ : ℕ → ℕ} {k : ℕ}
    (hδ : 0 < δ k) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (c : ℝ) (ω : Π n, OuterX d Z n) :
    ‖dfoEpochSum (fun _ (_ : Z) ↦ c) δ η lam τ k ω‖ =
      ((1 - lam ^ (τ k)) / (1 - lam)) * ((d : ℝ) / δ k) * |c| := by
  rw [dfoEpochSum_eq_sum_dfoGradEst]
  have hfac : ∀ m, dfoGradEst (fun _ (_ : Z) ↦ c) δ η lam τ k m ω =
      (((d : ℝ) / δ k) * c) • (dfoDir k ω : EuclideanSpace ℝ (Fin d)) := fun m ↦ by
    rw [dfoGradEst_def, onePointGradEst_def, smul_smul]
  simp_rw [hfac, smul_smul]
  rw [← Finset.sum_smul, ← Finset.sum_mul, sum_Icc_lam_pow_eq hlam₁.ne (τ k), norm_smul,
    Real.norm_eq_abs, norm_eq_of_mem_sphere (dfoDir k ω), mul_one]
  have h1m_pos : 0 < 1 - lam := sub_pos.mpr hlam₁
  have h1p_nn : 0 ≤ 1 - lam ^ (τ k) := sub_nonneg.mpr (pow_le_one₀ hlam₀ hlam₁.le)
  rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg h1p_nn h1m_pos.le),
    abs_of_nonneg (div_nonneg (Nat.cast_nonneg d) hδ.le), mul_assoc]

/-- **Sharpness lower bound for `I₄(t)` (`proof_outline.tex`, lines 120–121)**: for the constant
loss `ℓ(θ; z) = c ≠ 0`, `2 * β - α ≤ 0`, `0 ≤ lam < 1`, and `1 ≤ τ k`, `termI4` grows at least
as `C_lb * (1 + t) ^ (1 - (α - 2 * β))` with `C_lb > 0` proportional to `d ^ 2`. -/
theorem termI4_const_loss_lower_bound [NeZero d]
    {P : Measure (Π n, OuterX d Z n)} [IsProbabilityMeasure P]
    {L η₀ δ₀ α β lam c : ℝ} {τ : ℕ → ℕ}
    (hc : c ≠ 0) (hL : 0 < L) (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) (hαβ : 2 * β - α ≤ 0) (hτ : ∀ k, 1 ≤ τ k) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let C_lb := (L * (1 - lam) / 2) * c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2
    0 < C_lb ∧ ∀ t : ℕ, C_lb * (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) ≤
      termI4 P (fun _ (_ : Z) ↦ c) L δ η lam τ t := by
  intro δ η C_lb
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hc2 : 0 < c ^ 2 := sq_pos_iff.mpr hc
  refine ⟨by dsimp [C_lb]; positivity, fun t ↦ ?_⟩
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have hsum_ge : (t + 1 : ℝ) * (1 + (t : ℝ)) ^ (2 * β - α) ≤
      ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * β - α) := by
    calc
      (t + 1 : ℝ) * (1 + (t : ℝ)) ^ (2 * β - α)
          = ∑ _k ∈ Finset.range (t + 1), (1 + (t : ℝ)) ^ (2 * β - α) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
      _ ≤ ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * β - α) :=
            Finset.sum_le_sum fun k hk ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
              (by linarith [show (k : ℝ) ≤ (t : ℝ) from
                Nat.cast_le.mpr (by rw [Finset.mem_range] at hk; omega)]) hαβ
  have hr_eq : (t + 1 : ℝ) * (1 + (t : ℝ)) ^ (2 * β - α) = (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
    rw [add_comm (t : ℝ) 1]
    nth_rw 1 [← Real.rpow_one (1 + (t : ℝ))]
    rw [← Real.rpow_add ht_pos]; congr 1; ring
  have hterm_ge (k : ℕ) :
      c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 * (1 + (k : ℝ)) ^ (2 * β - α) ≤
        η k * ∫ ω, ‖dfoEpochSum (fun _ (_ : Z) ↦ c) δ η lam τ k ω‖ ^ 2 ∂P := by
    have hnorm_const (ω : Π n, OuterX d Z n) :
        ‖dfoEpochSum (fun _ (_ : Z) ↦ c) δ η lam τ k ω‖ ^ 2 =
          (((1 - lam ^ (τ k)) / (1 - lam)) * ((d : ℝ) / δ k) * |c|) ^ 2 := by
      rw [norm_dfoEpochSum_const_loss (powerStepSize_pos hδ₀ β k) hlam₀ hlam₁ c ω]
    simp_rw [hnorm_const, integral_const, probReal_univ, one_smul]
    have hlam_pow : lam ^ (τ k) ≤ lam := by simpa using pow_le_pow_of_le_one hlam₀ hlam₁.le (hτ k)
    have hgeo_ge : 1 ≤ (1 - lam ^ (τ k)) / (1 - lam) := (one_le_div h1m).mpr (by linarith)
    have hδk := powerStepSize_pos hδ₀ β k
    have hpow : c ^ 2 * (d : ℝ) ^ 2 / (δ k) ^ 2 ≤
        (((1 - lam ^ (τ k)) / (1 - lam)) * ((d : ℝ) / δ k) * |c|) ^ 2 := by
      have hsq : c ^ 2 * (d : ℝ) ^ 2 / (δ k) ^ 2 = ((d : ℝ) / δ k * |c|) ^ 2 := by
        rw [mul_pow, div_pow, sq_abs]; ring
      rw [hsq]
      refine pow_le_pow_left₀ (by positivity) ?_ 2
      calc
        (d : ℝ) / δ k * |c| = 1 * (((d : ℝ) / δ k) * |c|) := (one_mul _).symm
        _ ≤ ((1 - lam ^ (τ k)) / (1 - lam)) * (((d : ℝ) / δ k) * |c|) :=
            mul_le_mul_of_nonneg_right hgeo_ge (by positivity)
        _ = ((1 - lam ^ (τ k)) / (1 - lam)) * ((d : ℝ) / δ k) * |c| := by ring
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hpow (powerStepSize_nonneg hη₀.le α k))
    have hdiv := powerStepSize_div_sq' η₀ δ₀ α β k
    change c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 * (1 + (k : ℝ)) ^ (2 * β - α) ≤
      η k * (c ^ 2 * (d : ℝ) ^ 2 / (δ k) ^ 2)
    rw [show η k * (c ^ 2 * (d : ℝ) ^ 2 / (δ k) ^ 2) =
        c ^ 2 * (η k / (δ k) ^ 2) * (d : ℝ) ^ 2 by ring]
    change c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 * (1 + (k : ℝ)) ^ (2 * β - α) ≤
      c ^ 2 * (powerStepSize η₀ α k / (powerStepSize δ₀ β k) ^ 2) * (d : ℝ) ^ 2
    rw [hdiv]
    exact le_of_eq (by ring)
  rw [termI4_def]
  calc
    C_lb * (1 + (t : ℝ)) ^ (1 - (α - 2 * β))
        = (L * (1 - lam) / 2) *
            (c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 *
              ((t + 1 : ℝ) * (1 + (t : ℝ)) ^ (2 * β - α))) := by
          rw [hr_eq]; dsimp [C_lb]; ring
    _ ≤ (L * (1 - lam) / 2) *
          (c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 *
            ∑ k ∈ Finset.range (t + 1), (1 + (k : ℝ)) ^ (2 * β - α)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
          (div_nonneg (mul_nonneg hL.le h1m.le) zero_le_two)
    _ = (L * (1 - lam) / 2) * ∑ k ∈ Finset.range (t + 1),
          c ^ 2 * (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 * (1 + (k : ℝ)) ^ (2 * β - α) := by
        rw [Finset.mul_sum]
    _ ≤ (L * (1 - lam) / 2) * ∑ k ∈ Finset.range (t + 1),
          η k * ∫ ω, ‖dfoEpochSum (fun _ (_ : Z) ↦ c) δ η lam τ k ω‖ ^ 2 ∂P :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hterm_ge k)
          (div_nonneg (mul_nonneg hL.le h1m.le) zero_le_two)

end BoundTermI4

/-! ### 4. Wasserstein-1 Bias Bound for `I₂(t)` at `λ = 0` (Lemma F.7) -/

section BoundTermI2Wass

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- **Asymptotic bound on `I₂(t)` under `1`-Wasserstein sensitivity at `λ = 0` (Lemma F.7)**:
replaces `HasLipschitzDistMap` by `HasWassersteinSensitivity` without `HasLipschitzLoss`,
yielding the exact constant `constC2Wass`. -/
theorem termI2_le_of_wasserstein_lam_zero [NeZero d] [PseudoMetricSpace Z]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₀ L₁ ρ M η₀ δ₀ α β : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hW : HasWassersteinSensitivity ℓ D L₀ L₁) (hMix : HasGeometricMixing T D ρ M)
    (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀)
    (hβ1 : β < 1 / 2) (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < ρ → Real.log (1 + (k : ℝ)) / Real.log (1 / ρ) ≤ (τ k : ℝ))) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI2 P ℓ D δ η 0 τ t ≤
        constC2Wass L G L₀ L₁ L₂ η₀ δ₀ α β * (d : ℝ) ^ 2 *
          Real.sqrt (avgGradNormSq P ℓ D δ η 0 τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η P
  obtain ⟨t₀, ht₀⟩ := termI2_le_of_lam_zero μ₀ hT hLip hG (L₁ := 0) le_rfl hMix
    hη₀ hδ₀ hβ1 hαβ_pos hαβ_lt hτ_lb
  refine ⟨t₀, fun t ht ↦ (ht₀ t ht).trans ?_⟩
  have hC_le : constC2 L G 0 L₂ η₀ δ₀ α β ≤ constC2Wass L G L₀ L₁ L₂ η₀ δ₀ α β := by
    rw [constC2_apply, constC2Wass_apply]
    have hden : 0 < Real.sqrt (1 - 2 * α + 4 * β) := Real.sqrt_pos.mpr (by linarith)
    have hW_nn : 0 ≤ L₀ * L₁ * G :=
      mul_nonneg (mul_nonneg hW.loss_lip_nonneg hW.dist_lip_nonneg) hG.nonneg
    simp only [zero_mul, zero_add]
    gcongr
    linarith [hW_nn]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC_le (sq_nonneg _))
      (Real.sqrt_nonneg _)) (by positivity)

end BoundTermI2Wass

/-! ### 5. Four-Term Combination and Major Convergence Inequality (Lemmas 4.2 and 4.3) -/

section MajorBound

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

/-- **Combined four-term bounds (Lemma 4.2, Lipschitz-loss regime)**: bundles the asymptotic
bounds for `I₁`, `I₂`, `I₃`, and `I₄` for all sufficiently large `t`. -/
theorem bound_four_terms_of_lipschitzLoss [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M η₀ δ₀ α β lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀) (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2)
    (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam →
        (Real.log (1 + (k : ℝ)) + max (Real.log ((d : ℝ) / δ₀)) 0) /
          Real.log (1 / max ρ lam) ≤ (τ k : ℝ)))
    (hτ_ub : ∃ C_τ ≥ 0, ∀ k, (τ k : ℝ) ≤ C_τ * Real.log (1 + (k : ℝ)) + 1) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI1 P ℓ D δ η lam τ t ≤ constC1 G η₀ * (1 - lam) * (1 + (t : ℝ)) ^ α ∧
      termI2 P ℓ D δ η lam τ t ≤
        constC2Lip L₀ G L₂ η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam) ^ 2) *
          Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) ∧
      termI3 P ℓ D δ η lam τ t ≤
        constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t) *
          (1 + (t : ℝ)) ^ (1 - β) ∧
      termI4 P ℓ L δ η lam τ t ≤
        constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam)) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η P
  have hτ_inv : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ)) := by
    intro k
    refine ⟨(hτ_lb k).1, fun hpos ↦ ?_⟩
    have hmax := max_lt hMix.rho_lt_one hlam₁
    have hlog_pos : 0 < Real.log (1 / max ρ lam) := Real.log_pos (one_lt_one_div hpos hmax)
    have hdiv : Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤
        (Real.log (1 + (k : ℝ)) + max (Real.log ((d : ℝ) / δ₀)) 0) /
          Real.log (1 / max ρ lam) :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right (le_max_right _ _)) hlog_pos.le
    exact hdiv.trans ((hτ_lb k).2 hpos)
  have hτ_div : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam →
        (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
          Real.log (1 / max ρ lam) ≤ (τ k : ℝ)) := by
    intro k
    refine ⟨(hτ_lb k).1, fun hpos ↦ ?_⟩
    have hmax := max_lt hMix.rho_lt_one hlam₁
    have hlog_pos : 0 < Real.log (1 / max ρ lam) := Real.log_pos (one_lt_one_div hpos hmax)
    have hdiv : (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / δ₀)) /
          Real.log (1 / max ρ lam) ≤
        (Real.log (1 + (k : ℝ)) + max (Real.log ((d : ℝ) / δ₀)) 0) /
          Real.log (1 / max ρ lam) :=
      div_le_div_of_nonneg_right (add_le_add le_rfl (le_max_left _ _)) hlog_pos.le
    exact hdiv.trans ((hτ_lb k).2 hpos)
  obtain ⟨t₀, ht₀⟩ := termI2_le_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss
    hη₀ hδ₀ hlam₀ hlam₁ hβ₁ hαβ_pos hαβ_lt hτ_inv hτ_ub
  refine ⟨t₀, fun t ht ↦ ⟨?_, ht₀ t ht, ?_, ?_⟩⟩
  · exact termI1_le P hG hη₀ (by linarith) hlam₁.le t
  · exact termI3_le hLip hG hMix.rho_nonneg hMix.rho_lt_one hδ₀ hlam₀ hlam₁ hβ₀ hβ₁ hτ_div t
  · exact termI4_le hG hLip.nonneg hη₀.le hδ₀ hlam₀ hlam₁ (by linarith) (by linarith) t

/-- **Combined four-term bounds (Lemma 4.2 at `λ = 0`, `DFO(0)`)**: holds without
`HasLipschitzLoss`, without `HasLipschitzDistMap`, and without any upper bound on `τ k`. -/
theorem bound_four_terms_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₁ ρ M η₀ δ₀ α β : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G) (hL₁ : 0 ≤ L₁)
    (hMix : HasGeometricMixing T D ρ M)
    (hη₀ : 0 < η₀) (hδ₀ : 0 < δ₀) (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2)
    (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < ρ → Real.log (1 + (k : ℝ)) / Real.log (1 / ρ) ≤ (τ k : ℝ))) :
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      termI1 P ℓ D δ η 0 τ t ≤ constC1 G η₀ * (1 - 0) * (1 + (t : ℝ)) ^ α ∧
      termI2 P ℓ D δ η 0 τ t ≤
        constC2 L G L₁ L₂ η₀ δ₀ α β * (d : ℝ) ^ 2 *
          Real.sqrt (avgGradNormSq P ℓ D δ η 0 τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) ∧
      termI3 P ℓ D δ η 0 τ t ≤
        constC3 L G δ₀ β * Real.sqrt (avgGradNormSq P ℓ D δ η 0 τ t) *
          (1 + (t : ℝ)) ^ (1 - β) ∧
      termI4 P ℓ L δ η 0 τ t ≤
        constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - 0)) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)) := by
  intro δ η P
  obtain ⟨t₀, ht₀⟩ := termI2_le_of_lam_zero μ₀ hT hLip hG hL₁ hMix
    hη₀ hδ₀ hβ₁ hαβ_pos hαβ_lt hτ_lb
  refine ⟨t₀, fun t ht ↦ ⟨?_, ht₀ t ht, ?_, ?_⟩⟩
  · exact termI1_le P hG hη₀ (by linarith) zero_le_one t
  · exact termI3_le_lam_zero hLip hG hδ₀ hβ₀ hβ₁ (fun k ↦ (hτ_lb k).1) t
  · exact termI4_le hG hLip.nonneg hη₀.le hδ₀ le_rfl zero_lt_one (by linarith) (by linarith) t

private lemma lem_major_bound_of_bounds [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G α β lam C₂ : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hα₁ : α < 1) (hβ₀ : 0 < β) (hαβ_pos : 0 < 2 * α - 4 * β)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) {τ : ℕ → ℕ}
    (hI2 : ∃ t₂ : ℕ, ∀ t ≥ t₂,
      termI2 (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry
        (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
        (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ) ℓ D
        (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
        (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ t ≤
        C₂ * Real.sqrt (avgGradNormSq
          (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry
            (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
            (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ) ℓ D
          (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
          (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ t) *
          (1 + (t : ℝ)) ^ (1 - (α - 2 * β)))
    (hI3 : ∀ ε : ℝ, 0 < ε → ∃ t₃ : ℕ, ∀ t ≥ t₃,
      termI3 (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry
        (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
        (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ) ℓ D
        (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
        (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ t ≤
        (constC3 L G ((d : ℝ) ^ (1 / 3 : ℝ)) β + ε) *
          Real.sqrt (avgGradNormSq
            (dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry
              (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
              (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ) ℓ D
            (powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β)
            (powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α) lam τ t) *
          (1 + (t : ℝ)) ^ (1 - β)) :
    let δ₀ : ℝ := (d : ℝ) ^ (1 / 3 : ℝ)
    let η₀ : ℝ := (d : ℝ) ^ (-(2 / 3 : ℝ))
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - β)) / (1 - 2 * β)
    let c₇ := L * G ^ 2 / (2 * β - α + 1)
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      avgGradNormSq P ℓ D δ η lam τ t ≤
        12 * forgetObj c₅ c₆ c₇ lam * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (t : ℝ)) ^ (-min (2 * β) (min (1 - α) (α - 2 * β))) := by
  intro δ₀ η₀ δ η P c₅ c₆ c₇
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hd_ge : (1 : ℝ) ≤ (d : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hδ₀ : 0 < δ₀ := Real.rpow_pos_of_pos hd_pos _
  have hη₀ : 0 < η₀ := Real.rpow_pos_of_pos hd_pos _
  have h1m : 0 < 1 - lam := sub_pos.mpr hlam₁
  have hden2β : 0 < 1 - 2 * β := by linarith
  have hden1β : 0 < 1 - β := by linarith
  have hden4 : 0 < 2 * β - α + 1 := by linarith
  have hc₆_pos : 0 < c₆ := by
    have hm : 0 < max (L ^ 2) (G ^ 2 * (1 - β)) := lt_of_lt_of_le (sq_pos_of_pos hLip.pos)
      (le_max_left _ _)
    dsimp [c₆]; positivity
  have hc₆_le_obj : c₆ ≤ forgetObj c₅ c₆ c₇ lam := by
    rw [forgetObj_apply]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hc₅_le_obj : c₅ * (1 - lam) ≤ forgetObj c₅ c₆ c₇ lam := by
    rw [forgetObj_apply]; exact le_max_left _ _
  have hc₇_le_obj : c₇ / (1 - lam) ≤ forgetObj c₅ c₆ c₇ lam := by
    rw [forgetObj_apply]; exact (le_max_right _ _).trans (le_max_right _ _)
  let q : ℝ := min (2 * β) (min (1 - α) (α - 2 * β))
  have hq_pos : 0 < q := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hq_2β : q ≤ 2 * β := min_le_left _ _
  have hq_1α : q ≤ 1 - α := (min_le_right _ _).trans (min_le_left _ _)
  have hq_α2β : q ≤ α - 2 * β := (min_le_right _ _).trans (min_le_right _ _)
  have hsqrt_c₆d : Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ)) =
      (max L (G * Real.sqrt (1 - β)) / Real.sqrt (1 - 2 * β)) * (d : ℝ) ^ (1 / 3 : ℝ) := by
    have hmax_eq : max L (G * Real.sqrt (1 - β)) ^ 2 = max (L ^ 2) (G ^ 2 * (1 - β)) := by
      rcases le_total L (G * Real.sqrt (1 - β)) with hle | hle
      · have hsq : L ^ 2 ≤ (G * Real.sqrt (1 - β)) ^ 2 := pow_le_pow_left₀ hLip.nonneg hle 2
        rw [mul_pow, Real.sq_sqrt hden1β.le] at hsq
        rw [max_eq_right hle, mul_pow, Real.sq_sqrt hden1β.le, max_eq_right hsq]
      · have hsq : (G * Real.sqrt (1 - β)) ^ 2 ≤ L ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hG.nonneg (Real.sqrt_nonneg _)) hle 2
        rw [mul_pow, Real.sq_sqrt hden1β.le] at hsq
        rw [max_eq_left hle, max_eq_left hsq]
    have hsq1 : (max L (G * Real.sqrt (1 - β)) / Real.sqrt (1 - 2 * β)) ^ 2 = c₆ := by
      rw [div_pow, hmax_eq, Real.sq_sqrt hden2β.le]
    have hsq2 : ((d : ℝ) ^ (1 / 3 : ℝ)) ^ 2 = (d : ℝ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hd_pos.le]
      push_cast; congr 1; norm_num
    have hmax_nn : 0 ≤ max L (G * Real.sqrt (1 - β)) := le_trans hLip.nonneg (le_max_left _ _)
    rw [← hsq1, ← hsq2, ← mul_pow, Real.sqrt_sq (by positivity)]
  have hC3_le : constC3 L G δ₀ β ≤ 2 * Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ)) := by
    have hd13_ge : (1 : ℝ) ≤ (d : ℝ) ^ (1 / 3 : ℝ) := Real.one_le_rpow hd_ge (by norm_num)
    have hmax_le : max (L * δ₀) (G * Real.sqrt (1 - β)) ≤
        (d : ℝ) ^ (1 / 3 : ℝ) * max L (G * Real.sqrt (1 - β)) := by
      refine max_le ?_ ((le_mul_of_one_le_left
          (mul_nonneg hG.nonneg (Real.sqrt_nonneg _)) hd13_ge).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.rpow_nonneg hd_pos.le _)))
      exact (show L * δ₀ = (d : ℝ) ^ (1 / 3 : ℝ) * L by dsimp [δ₀]; ring).trans_le
        (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.rpow_nonneg hd_pos.le _))
    rw [constC3_apply, hsqrt_c₆d]
    exact (mul_le_mul_of_nonneg_left hmax_le (by positivity)).trans_eq (by ring)
  let ε : ℝ := (Real.sqrt 2 - 1) * Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ))
  have hsqrt2 : 1 < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hε_pos : 0 < ε := mul_pos (sub_pos.mpr hsqrt2)
    (Real.sqrt_pos.mpr (mul_pos hc₆_pos (Real.rpow_pos_of_pos hd_pos _)))
  obtain ⟨t₂, ht₂⟩ := hI2
  obtain ⟨t₃, ht₃⟩ := hI3 ε hε_pos
  let C₂_nn : ℝ := max C₂ 0
  have hC₂_nn : 0 ≤ C₂_nn := le_max_right _ _
  have hsq_c₆d_pos : 0 < (1 / 100 : ℝ) * Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ)) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos hc₆_pos (Real.rpow_pos_of_pos hd_pos _)))
  obtain ⟨t₄, ht₄⟩ := exists_threshold_rpow_le_rpow (p₁ := q / 2) (p₂ := α - 2 * β)
    (by linarith) (C₂_nn / ((1 / 100 : ℝ) * Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ))))
  refine ⟨max t₂ (max t₃ t₄), fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < 1 + (t : ℝ) := by positivity
  have ht_ge1 : (1 : ℝ) ≤ 1 + (t : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) t]
  have hdecomp := gradNormSqSum_le_sum_four_terms μ₀ hT hLip hG (τ := τ) (t := t)
    (fun k _ ↦ powerStepSize_pos hη₀ α k) (fun k _ ↦ powerStepSize_pos hδ₀ β k) hlam₁
  dsimp only at hdecomp
  have hI1 := termI1_le P (D := D) (δ := δ) (τ := τ) hG hη₀ (α := α) (by linarith) hlam₁.le t
  have hI2' := ht₂ t (le_trans (le_max_left _ _) ht)
  have hI3' := ht₃ t (le_trans ((le_max_left _ _).trans (le_max_right _ _)) ht)
  have hI4 := termI4_le_half (P := P) (α := α) (β := β) hG hLip.nonneg hη₀.le hδ₀ hlam₀ hlam₁
    (by linarith) (by linarith) (τ := τ) t
  dsimp only at hI1 hI4
  have hobj_pos : 0 < forgetObj c₅ c₆ c₇ lam := lt_of_lt_of_le hc₆_pos hc₆_le_obj
  have hc₇_nn : 0 ≤ c₇ := by
    have := hLip.pos; have := hG.nonneg; dsimp [c₇]; positivity
  set M_t : ℝ := forgetObj c₅ c₆ c₇ lam * (d : ℝ) ^ (2 / 3 : ℝ) * (1 + (t : ℝ)) ^ (-q)
  have hM_pos : 0 < M_t := by dsimp [M_t]; positivity
  have hc₆_M : c₆ * (d : ℝ) ^ (2 / 3 : ℝ) * (1 + (t : ℝ)) ^ (-q) ≤ M_t := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact mul_le_mul_of_nonneg_right hc₆_le_obj (by positivity)
  have hsqrt_M : Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ)) * (1 + (t : ℝ)) ^ (-(q / 2)) ≤
      Real.sqrt M_t := by
    have hpow_sqrt : Real.sqrt ((1 + (t : ℝ)) ^ (-q)) = (1 + (t : ℝ)) ^ (-(q / 2)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; congr 1; ring
    rw [← hpow_sqrt, ← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hc₆_M
  have hrpow_sub (e : ℝ) : (1 + (t : ℝ)) ^ (1 - e) / (1 + (t : ℝ)) = (1 + (t : ℝ)) ^ (-e) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add ht_pos]; congr 1; ring
  have hI1_div : termI1 P ℓ D δ η lam τ t / (1 + (t : ℝ)) ≤ M_t := by
    have hC1_eq : constC1 G η₀ = c₅ * (d : ℝ) ^ (2 / 3 : ℝ) := by
      rw [constC1_apply]; dsimp [c₅, η₀]; rw [Real.rpow_neg hd_pos.le, div_inv_eq_mul]
    have hexp_le : (1 + (t : ℝ)) ^ (-(1 - α)) ≤ (1 + (t : ℝ)) ^ (-q) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    calc
      termI1 P ℓ D δ η lam τ t / (1 + (t : ℝ))
          ≤ (constC1 G η₀ * (1 - lam) * (1 + (t : ℝ)) ^ α) / (1 + (t : ℝ)) :=
            div_le_div_of_nonneg_right hI1 ht_pos.le
      _ = (c₅ * (1 - lam)) * (d : ℝ) ^ (2 / 3 : ℝ) * (1 + (t : ℝ)) ^ (-(1 - α)) := by
            rw [hC1_eq, ← hrpow_sub (1 - α), show 1 - (1 - α) = α by ring]; ring
      _ ≤ M_t := mul_le_mul (mul_le_mul_of_nonneg_right hc₅_le_obj (by positivity))
            hexp_le (by positivity) (mul_nonneg hobj_pos.le (by positivity))
  have hI4_div : termI4 P ℓ L δ η lam τ t / (1 + (t : ℝ)) ≤ M_t := by
    have hC4_eq : constC4 L G η₀ δ₀ α β * (d : ℝ) ^ 2 = c₇ * (d : ℝ) ^ (2 / 3 : ℝ) := by
      rw [constC4_apply]
      have hd_pow : (η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2 = (d : ℝ) ^ (2 / 3 : ℝ) := by
        dsimp [η₀, δ₀]
        rw [← Real.rpow_natCast ((d : ℝ) ^ (1 / 3 : ℝ)) 2, ← Real.rpow_mul hd_pos.le]
        push_cast
        rw [show (1 / 3 : ℝ) * 2 = 2 / 3 by ring, ← Real.rpow_sub hd_pos,
          ← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hd_pos]
        congr 1; norm_num
      rw [show (η₀ / δ₀ ^ 2) * (L * G ^ 2 / (2 * β - α + 1)) * (d : ℝ) ^ 2 =
        c₇ * ((η₀ / δ₀ ^ 2) * (d : ℝ) ^ 2) by dsimp [c₇]; ring, hd_pow]
    have hexp_le : (1 + (t : ℝ)) ^ (-(α - 2 * β)) ≤ (1 + (t : ℝ)) ^ (-q) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    calc
      termI4 P ℓ L δ η lam τ t / (1 + (t : ℝ))
          ≤ ((1 / 2) * constC4 L G η₀ δ₀ α β * ((d : ℝ) ^ 2 / (1 - lam)) *
              (1 + (t : ℝ)) ^ (1 - (α - 2 * β))) / (1 + (t : ℝ)) :=
            div_le_div_of_nonneg_right hI4 ht_pos.le
      _ = (1 / 2) * (((constC4 L G η₀ δ₀ α β * (d : ℝ) ^ 2) / (1 - lam)) *
            ((1 + (t : ℝ)) ^ (1 - (α - 2 * β)) / (1 + (t : ℝ)))) := by ring
      _ = (1 / 2) * ((c₇ / (1 - lam)) * (d : ℝ) ^ (2 / 3 : ℝ) *
            (1 + (t : ℝ)) ^ (-(α - 2 * β))) := by rw [hC4_eq, hrpow_sub (α - 2 * β)]; ring
      _ ≤ 1 * M_t := mul_le_mul (by norm_num)
            (mul_le_mul (mul_le_mul_of_nonneg_right hc₇_le_obj (by positivity))
              hexp_le (by positivity) (mul_nonneg hobj_pos.le (by positivity)))
            (by positivity) zero_le_one
      _ = M_t := one_mul _
  let x : ℝ := Real.sqrt (avgGradNormSq P ℓ D δ η lam τ t)
  let a₁ : ℝ := C₂_nn * (1 + (t : ℝ)) ^ (-(α - 2 * β))
  let a₂ : ℝ := (constC3 L G δ₀ β + ε) * (1 + (t : ℝ)) ^ (-β)
  let b : ℝ := (termI1 P ℓ D δ η lam τ t + termI4 P ℓ L δ η lam τ t) / (1 + (t : ℝ))
  have ha₁_nn : 0 ≤ a₁ := by dsimp [a₁]; positivity
  have ha₂_nn : 0 ≤ a₂ := by
    have hC3_nn : 0 ≤ constC3 L G δ₀ β := by
      rw [constC3_apply]
      have : 0 ≤ max (L * δ₀) (G * Real.sqrt (1 - β)) :=
        le_trans (mul_nonneg hLip.nonneg hδ₀.le) (le_max_left _ _)
      positivity
    dsimp [a₂]; positivity
  have ha₁_le : a₁ ≤ (1 / 100 : ℝ) * Real.sqrt M_t := by
    have hmul := mul_le_mul_of_nonneg_left
      (ht₄ t (le_trans ((le_max_right _ _).trans (le_max_right _ _)) ht)) hsq_c₆d_pos.le
    rw [← mul_assoc, mul_div_cancel₀ _ hsq_c₆d_pos.ne'] at hmul
    exact (hmul.trans_eq (by ring)).trans (mul_le_mul_of_nonneg_left hsqrt_M (by norm_num))
  have ha₂_le : a₂ ≤ (1 + Real.sqrt 2) * Real.sqrt M_t := by
    have hpow_le : (1 + (t : ℝ)) ^ (-β) ≤ (1 + (t : ℝ)) ^ (-(q / 2)) :=
      Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)
    calc
      a₂ ≤ (2 * Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ)) + ε) * (1 + (t : ℝ)) ^ (-(q / 2)) :=
            mul_le_mul (add_le_add hC3_le le_rfl) hpow_le (by positivity) (by positivity)
      _ = (1 + Real.sqrt 2) * (Real.sqrt (c₆ * (d : ℝ) ^ (2 / 3 : ℝ)) *
            (1 + (t : ℝ)) ^ (-(q / 2))) := by dsimp [ε]; ring
      _ ≤ (1 + Real.sqrt 2) * Real.sqrt M_t := mul_le_mul_of_nonneg_left hsqrt_M (by positivity)
  have hb_le : b ≤ 2 * M_t := by dsimp [b]; rw [add_div]; linarith
  have hquad : x ^ 2 ≤ (a₁ + a₂) * x + b := by
    have hI2_div : termI2 P ℓ D δ η lam τ t / (1 + (t : ℝ)) ≤ a₁ * x := by
      calc
        termI2 P ℓ D δ η lam τ t / (1 + (t : ℝ))
            ≤ (C₂ * x * (1 + (t : ℝ)) ^ (1 - (α - 2 * β))) / (1 + (t : ℝ)) :=
              div_le_div_of_nonneg_right hI2' ht_pos.le
        _ = C₂ * x * (1 + (t : ℝ)) ^ (-(α - 2 * β)) := by
              rw [← hrpow_sub (α - 2 * β)]; ring
        _ ≤ a₁ * x := by
              dsimp [a₁]
              exact (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
                (by positivity)).trans_eq (by ring)
    have hI3_div : termI3 P ℓ D δ η lam τ t / (1 + (t : ℝ)) ≤ a₂ * x :=
      (div_le_div_of_nonneg_right hI3' ht_pos.le).trans_eq (by
        dsimp [a₂]; rw [← hrpow_sub β]; ring)
    rw [Real.sq_sqrt (avgGradNormSq_nonneg P ℓ D δ η lam τ t), avgGradNormSq_def, one_div,
      inv_mul_eq_div]
    have hdiv := div_le_div_of_nonneg_right hdecomp ht_pos.le
    have hsplit : (termI1 P ℓ D δ η lam τ t + termI2 P ℓ D δ η lam τ t +
        termI3 P ℓ D δ η lam τ t + termI4 P ℓ L δ η lam τ t) / (1 + (t : ℝ)) =
        b + termI2 P ℓ D δ η lam τ t / (1 + (t : ℝ)) +
          termI3 P ℓ D δ η lam τ t / (1 + (t : ℝ)) := by dsimp [b]; ring
    linarith
  have h12 := sq_le_twelve_of_quadratic ha₁_nn ha₂_nn hM_pos ha₂_le hb_le ha₁_le hquad
  rw [Real.sq_sqrt (avgGradNormSq_nonneg P ℓ D δ η lam τ t)] at h12
  exact h12.trans_eq (by dsimp [M_t, q]; ring)

/-- **Major convergence inequality (Lemma 4.3, Lipschitz-loss regime)**: with `δ₀ = d ^ (1 / 3)`,
`η₀ = d ^ (-(2 / 3))`, `0 < α < 1`, `0 < β < 1 / 2`, `0 < 2 * α - 4 * β < 1`, and `0 ≤ lam < 1`,
`avgGradNormSq ... t ≤ 12 * forgetObj c₅ c₆ c₇ lam * d ^ (2 / 3) * (1 + t) ^ (-min ...)`
for all sufficiently large `t`. -/
theorem lem_major_bound_of_lipschitzLoss [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L L₀ G ρ M α β lam : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M) (hLipLoss : HasLipschitzLoss ℓ L₀)
    (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    (hlam₀ : 0 ≤ lam) (hlam₁ : lam < 1) {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < max ρ lam → Real.log (1 + (k : ℝ)) / Real.log (1 / max ρ lam) ≤ (τ k : ℝ)))
    (hτ_div : ∃ k₀ : ℕ, ∀ k ≥ k₀, 0 < max ρ lam →
      (Real.log (1 + (k : ℝ)) + Real.log ((d : ℝ) / ((d : ℝ) ^ (1 / 3 : ℝ)))) /
        Real.log (1 / max ρ lam) ≤ (τ k : ℝ))
    (hτ_ub : ∃ C_τ ≥ 0, ∀ k, (τ k : ℝ) ≤ C_τ * Real.log (1 + (k : ℝ)) + 1) :
    let δ₀ : ℝ := (d : ℝ) ^ (1 / 3 : ℝ)
    let η₀ : ℝ := (d : ℝ) ^ (-(2 / 3 : ℝ))
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η lam τ
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - β)) / (1 - 2 * β)
    let c₇ := L * G ^ 2 / (2 * β - α + 1)
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      avgGradNormSq P ℓ D δ η lam τ t ≤
        12 * forgetObj c₅ c₆ c₇ lam * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (t : ℝ)) ^ (-min (2 * β) (min (1 - α) (α - 2 * β))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hδ₀ : 0 < (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hη₀ : 0 < (d : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  obtain ⟨k₀, hk₀⟩ := hτ_div
  refine lem_major_bound_of_bounds μ₀ hT hLip hG hα₁ hβ₀ hαβ_pos hlam₀ hlam₁
    (C₂ := constC2Lip L₀ G L₂ ((d : ℝ) ^ (-(2 / 3 : ℝ))) ((d : ℝ) ^ (1 / 3 : ℝ)) α β *
      ((d : ℝ) ^ 2 / (1 - lam) ^ 2)) ?_ ?_
  · obtain ⟨t₂, ht₂⟩ := termI2_le_of_lipschitzLoss μ₀ hT hLip hG hMix hLipLoss
      hη₀ hδ₀ hlam₀ hlam₁ hβ₁ hαβ_pos hαβ_lt hτ_lb hτ_ub
    exact ⟨t₂, fun t ht ↦ by simpa [mul_assoc] using ht₂ t ht⟩
  · intro ε hε
    exact termI3_le_mul_eventually hLip hG hMix.rho_nonneg hMix.rho_lt_one hδ₀ hlam₀ hlam₁
      hβ₀.le hβ₁ hε ⟨k₀, fun k ↦ ⟨(hτ_lb k).1, hk₀ k⟩⟩

private lemma termI3_eventually_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G α β ε : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hβ₀ : 0 ≤ β) (hβ₁ : β < 1 / 2) (hε : 0 < ε) {τ : ℕ → ℕ} (hτ : ∀ k, 1 ≤ τ k) :
    let δ := powerStepSize ((d : ℝ) ^ (1 / 3 : ℝ)) β
    let η := powerStepSize ((d : ℝ) ^ (-(2 / 3 : ℝ))) α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    ∃ t₃ : ℕ, ∀ t ≥ t₃,
      termI3 P ℓ D δ η 0 τ t ≤
        (constC3 L G ((d : ℝ) ^ (1 / 3 : ℝ)) β + ε) *
          Real.sqrt (avgGradNormSq P ℓ D δ η 0 τ t) * (1 + (t : ℝ)) ^ (1 - β) := by
  intro δ η P
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hδ₀ : 0 < (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  refine ⟨0, fun t _ ↦ ?_⟩
  have h3 := termI3_le_lam_zero (P := P) hLip hG hδ₀ hβ₀ hβ₁ (η := η) hτ t
  have hadd : constC3 L G ((d : ℝ) ^ (1 / 3 : ℝ)) β ≤
      constC3 L G ((d : ℝ) ^ (1 / 3 : ℝ)) β + ε := by linarith
  exact h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hadd (Real.sqrt_nonneg _)) (by positivity))

/-- **Major convergence inequality at `λ = 0` (`DFO(0)`)**: holds without `HasLipschitzLoss`,
without `HasLipschitzDistMap`, and without any upper bound on `τ k`. -/
theorem lem_major_bound_lam_zero [NeZero d]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G ρ M α β : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hMix : HasGeometricMixing T D ρ M)
    (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < ρ → Real.log (1 + (k : ℝ)) / Real.log (1 / ρ) ≤ (τ k : ℝ))) :
    let δ₀ : ℝ := (d : ℝ) ^ (1 / 3 : ℝ)
    let η₀ : ℝ := (d : ℝ) ^ (-(2 / 3 : ℝ))
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - β)) / (1 - 2 * β)
    let c₇ := L * G ^ 2 / (2 * β - α + 1)
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      avgGradNormSq P ℓ D δ η 0 τ t ≤
        12 * forgetObj c₅ c₆ c₇ 0 * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (t : ℝ)) ^ (-min (2 * β) (min (1 - α) (α - 2 * β))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hδ₀ : 0 < (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hη₀ : 0 < (d : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  refine lem_major_bound_of_bounds μ₀ hT hLip hG hα₁ hβ₀ hαβ_pos le_rfl zero_lt_one
    (C₂ := constC2 L G 0 L₂ ((d : ℝ) ^ (-(2 / 3 : ℝ))) ((d : ℝ) ^ (1 / 3 : ℝ)) α β * (d : ℝ) ^ 2)
    ?_ (fun ε hε ↦ termI3_eventually_lam_zero μ₀ hT hLip hG hβ₀.le hβ₁ hε fun k ↦ (hτ_lb k).1)
  obtain ⟨t₂, ht₂⟩ := termI2_le_of_lam_zero μ₀ hT hLip hG (L₁ := 0) le_rfl hMix
    hη₀ hδ₀ hβ₁ hαβ_pos hαβ_lt hτ_lb
  exact ⟨t₂, fun t ht ↦ by simpa [mul_assoc] using ht₂ t ht⟩

/-- **Major convergence inequality under `1`-Wasserstein sensitivity at `λ = 0` (Lemma F.7)**:
derived directly from `termI2_le_of_wasserstein_lam_zero` without `HasLipschitzLoss` or
`HasLipschitzDistMap`. -/
theorem lem_major_bound_wasserstein_lam_zero [NeZero d] [PseudoMetricSpace Z]
    (μ₀ : Measure (EuclideanSpace ℝ (Fin d) × Z)) [IsProbabilityMeasure μ₀]
    {T : EuclideanSpace ℝ (Fin d) → Kernel Z Z} {L₂ : ℝ} (hT : HasSmoothKernel T L₂)
    [∀ θ, IsMarkovKernel (T θ)] {ℓ : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {D : EuclideanSpace ℝ (Fin d) → Measure Z} {L G L₀ L₁ ρ M α β : ℝ}
    [∀ θ, IsProbabilityMeasure (D θ)]
    (hLip : IsSmoothPerfRisk ℓ D L) (hG : HasBoundedLoss ℓ G)
    (hW : HasWassersteinSensitivity ℓ D L₀ L₁) (hMix : HasGeometricMixing T D ρ M)
    (hα₁ : α < 1) (hβ₀ : 0 < β) (hβ₁ : β < 1 / 2)
    (hαβ_pos : 0 < 2 * α - 4 * β) (hαβ_lt : 2 * α - 4 * β < 1)
    {τ : ℕ → ℕ}
    (hτ_lb : ∀ k, 1 ≤ τ k ∧
      (0 < ρ → Real.log (1 + (k : ℝ)) / Real.log (1 / ρ) ≤ (τ k : ℝ))) :
    let δ₀ : ℝ := (d : ℝ) ^ (1 / 3 : ℝ)
    let η₀ : ℝ := (d : ℝ) ^ (-(2 / 3 : ℝ))
    let δ := powerStepSize δ₀ β
    let η := powerStepSize η₀ α
    let P := dfoTrajectoryMeasureOfLaw μ₀ hT ℓ hG.measurable_uncurry δ η 0 τ
    let c₅ := 2 * G
    let c₆ := max (L ^ 2) (G ^ 2 * (1 - β)) / (1 - 2 * β)
    let c₇ := L * G ^ 2 / (2 * β - α + 1)
    ∃ t₀ : ℕ, ∀ t ≥ t₀,
      avgGradNormSq P ℓ D δ η 0 τ t ≤
        12 * forgetObj c₅ c₆ c₇ 0 * (d : ℝ) ^ (2 / 3 : ℝ) *
          (1 + (t : ℝ)) ^ (-min (2 * β) (min (1 - α) (α - 2 * β))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
  have hδ₀ : 0 < (d : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hd_pos _
  have hη₀ : 0 < (d : ℝ) ^ (-(2 / 3 : ℝ)) := Real.rpow_pos_of_pos hd_pos _
  refine lem_major_bound_of_bounds μ₀ hT hLip hG hα₁ hβ₀ hαβ_pos le_rfl zero_lt_one
    (C₂ := constC2Wass L G L₀ L₁ L₂ ((d : ℝ) ^ (-(2 / 3 : ℝ))) ((d : ℝ) ^ (1 / 3 : ℝ)) α β *
      (d : ℝ) ^ 2)
    ?_ (fun ε hε ↦ termI3_eventually_lam_zero μ₀ hT hLip hG hβ₀.le hβ₁ hε fun k ↦ (hτ_lb k).1)
  obtain ⟨t₂, ht₂⟩ := termI2_le_of_wasserstein_lam_zero μ₀ hT hLip hG hW hMix
    hη₀ hδ₀ hβ₁ hαβ_pos hαβ_lt hτ_lb
  exact ⟨t₂, fun t ht ↦ by simpa [mul_assoc] using ht₂ t ht⟩

end MajorBound

end Papers.arxiv_2310_05792
