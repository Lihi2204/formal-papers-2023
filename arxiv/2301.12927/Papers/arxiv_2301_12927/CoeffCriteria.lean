module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Chandrasekran, G. Murugusundaramoorthy,
   D. J. Prabhakaran, "Univalent Functions with Non-Negative Coefficients involving Clausen's
   Hypergeometric Function", arXiv:2301.12927, https://arxiv.org/abs/2301.12927. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_12927.Classes

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff

/-!
# Coefficient Criteria for `arxiv-2301.12927`

Formalizes the Taylor-series helpers and coefficient criteria (Lemmas 1, 2, and 4) from
`main.tex` (`arXiv:2301.12927`):

- Taylor-series expansions of `deriv f` and `dslope f 0` on `Metric.ball (0 : ℂ) 1`, and the
  coefficient identity for `z ↦ z * deriv f z`
- Repaired Lemma 1 (`chp2lem1eqn1`, `main.tex:147-153`): general sufficiency with `max` weights for
  `IsLambdaUpperStarlikeNonneg lam α`, repaired equivalence for `0 ≤ lam ≤ (3 - 2α)/(2α - 1)`,
  and counterexamples showing both sufficiency and necessity fail outside the repaired regime
- Repaired Lemma 2 (`chp2lem2eqn1`, `main.tex:155-161`): general sufficiency and repaired
  equivalence for `IsLambdaUpperConvexNonneg lam α`, plus counterexamples
- Lemma 4 (`chp2lem4eqn1`, `main.tex:303-309`): sharp coefficient bound
  `‖taylorCoeffZero f n‖ ≤ (A - B) * ‖τ‖ / n` (`2 ≤ n`) for `IsDixitPalClass τ A B f` via
  Clunie's finite-truncation method on circles, together with an explicit extremal witness

## Source correspondence

- `main.tex` (`\label{chp2lem1eqn1}`, lines 147–153):
  `isLambdaUpperStarlikeNonneg_of_max_summable_le`, `isLambdaUpperStarlikeNonneg_iff_summable_le`,
  `not_lemma1_sufficiency_at_quarter`, `not_lemma1_necessity_at_nineTenths`.
- `main.tex` (`\label{chp2lem2eqn1}`, lines 155–161):
  `isLambdaUpperConvexNonneg_of_max_summable_le`, `isLambdaUpperConvexNonneg_iff_summable_le`,
  `not_lemma2_sufficiency_at_quarter`, `not_lemma2_necessity_at_nineTenths`.
- `main.tex` (`\label{chp2lem4eqn1}`, lines 303–309):
  `norm_taylorCoeffZero_le_of_isDixitPalClass`, `exists_isDixitPalClass_norm_taylorCoeffZero_eq`.

## Formalization notes

See `Papers/arxiv_2301_12927/README.md` (`## Formalization Notes`): `main.tex` Lemmas 1–2
(`chp2lem1eqn1`, `chp2lem2eqn1`) fail for both sufficiency (`lam = 1/4, α = 4/3`) and necessity
(`lam = 9/10, α = 4/3`) outside `0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Nat Real

namespace Papers.arxiv_2301_12927

/-! ### 1. Taylor-Series Helpers on `Metric.ball (0 : ℂ) 1` -/

/-- Taylor series expansion of `deriv f` on `Metric.ball (0 : ℂ) 1`. -/
theorem hasSum_taylorCoeffZero_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) * z ^ n)
      (deriv f z) := by
  have hdf : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) := hf.deriv isOpen_ball
  refine (hasSum_taylorCoeffZero_mul_pow hdf hz).congr_fun fun n ↦ ?_
  rw [taylorCoeffZero_def, taylorCoeffZero_def, ← iteratedDeriv_succ', Nat.factorial_succ,
    Nat.cast_mul]
  have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hnf : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  field_simp [hn1, hnf]

/-- Taylor series expansion of `dslope f 0` on `Metric.ball (0 : ℂ) 1` for
`IsNormalizedAnalytic f`. -/
theorem hasSum_taylorCoeffZero_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ n) (dslope f 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    have h1 : taylorCoeffZero f 1 * (0 : ℂ) ^ 0 = dslope f 0 0 := by
      rw [pow_zero, mul_one, taylorCoeffZero_one, dslope_same, hf.deriv_zero]
    rw [← h1]
    exact hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]
  · have hs := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz
    rw [← hasSum_nat_add_iff' (f := fun n ↦ taylorCoeffZero f n * z ^ n) 1] at hs
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf.map_zero, zero_mul, sub_zero] at hs
    have hmul := (hs.mul_right z⁻¹).congr_fun fun n ↦ by
      rw [pow_succ, mul_assoc, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
    rwa [hf.dslope_eq_div hz0, div_eq_mul_inv]

/-- Taylor coefficients of `z ↦ z * deriv f z` on `Metric.ball (0 : ℂ) 1`. -/
theorem taylorCoeffZero_mul_deriv {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * deriv f z) n = (n : ℂ) * taylorCoeffZero f n := by
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ ((k : ℂ) * taylorCoeffZero f k) * z ^ k) (z * deriv f z) := by
    intro z hz
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, CharP.cast_eq_zero, zero_mul, sub_zero]
    exact ((hasSum_taylorCoeffZero_deriv hf hz).mul_left z).congr_fun fun k ↦ by
      rw [pow_succ]; push_cast; ring
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum n

private lemma hasSum_taylorCoeffZero_deriv_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * taylorCoeffZero f (n + 2) * z ^ (n + 1))
      (deriv f z - 1) := by
  have hs := hasSum_taylorCoeffZero_deriv hf.differentiableOn hz
  rw [← hasSum_nat_add_iff' 1] at hs
  simpa [taylorCoeffZero_one, hf.deriv_zero, Nat.add_assoc] using hs

private lemma hasSum_taylorCoeffZero_dslope_sub_one {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 2) * z ^ (n + 1)) (dslope f 0 z - 1) := by
  have hs := hasSum_taylorCoeffZero_dslope hf hz
  rw [← hasSum_nat_add_iff' 1] at hs
  simpa [taylorCoeffZero_one, hf.deriv_zero, Nat.add_assoc] using hs

private lemma isLambdaUpperStarlikeNonneg_congr {lam α : ℝ} {f₁ f₂ : ℂ → ℂ}
    (hf : IsLambdaUpperStarlikeNonneg lam α f₁) (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    IsLambdaUpperStarlikeNonneg lam α f₂ := by
  have h1 := isLambdaUpperStarlikeNonneg_iff.mp hf
  have h1s := isLambdaUpperStarlike_iff.mp h1.1
  have hv : IsNonnegCoeffAnalytic f₂ := h1.2.congr heq
  have hd_eq : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) := fun z hz ↦
    (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hlam_eq : Set.EqOn (lambdaOp lam f₁) (lambdaOp lam f₂) (Metric.ball 0 1) :=
    fun z hz ↦ by simp only [lambdaOp_apply, heq hz, hd_eq hz]
  have hsl_eq : Set.EqOn (dslope (lambdaOp lam f₁) 0) (dslope (lambdaOp lam f₂) 0)
      (Metric.ball 0 1) := fun z hz ↦ by
    have hn1 := isNormalizedAnalytic_lambdaOp (lam := lam) h1s.1
    have hn2 := isNormalizedAnalytic_lambdaOp (lam := lam) hv.isNormalizedAnalytic
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, dslope_same, hn1.deriv_zero, hn2.deriv_zero]
    · rw [hn1.dslope_eq_div hz0, hn2.dslope_eq_div hz0, hlam_eq hz]
  refine isLambdaUpperStarlikeNonneg_iff.mpr ⟨isLambdaUpperStarlike_iff.mpr
    ⟨hv.isNormalizedAnalytic, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hv⟩
  · rw [← hsl_eq hz]; exact h1s.2.1 z hz
  · rw [← hd_eq hz, ← hsl_eq hz]; exact h1s.2.2 z hz

private lemma eball_zero_one_eq_ball_c :
    Metric.eball (0 : ℂ) (1 : ℝ≥0∞) = Metric.ball (0 : ℂ) 1 := by
  simpa using (Metric.eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0)))

private lemma hasFPowerSeriesOnBall_ofScalars_of_le_one {c : ℕ → ℂ}
    (hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun n : ℕ ↦ c n * z ^ n)) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  have hrad : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℂ c).radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun ρ hρ ↦ ?_
    have hmem : ((ρ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_real, Real.norm_of_nonneg ρ.coe_nonneg]; exact_mod_cast hρ
    have hlim : Tendsto (fun n : ℕ ↦ ‖c n * ((ρ : ℝ) : ℂ) ^ n‖) atTop (𝓝 0) := by
      simpa [Nat.cofinite_eq_atTop] using (hsum _ hmem).tendsto_cofinite_zero.norm
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).subset_closedBall 0
    exact FormalMultilinearSeries.le_radius_of_bound _ C fun n ↦ by
      simpa [FormalMultilinearSeries.ofScalars_norm, norm_mul, norm_pow, norm_real,
        Real.norm_of_nonneg ρ.coe_nonneg, Real.norm_of_nonneg (norm_nonneg _)] using
        mem_closedBall_zero_iff.mp (hC ⟨n, rfl⟩)
  exact (FormalMultilinearSeries.hasFPowerSeriesOnBall _ (zero_lt_one.trans_le hrad)).mono
    zero_lt_one hrad

private lemma hasFPowerSeriesOnBall_ofScalars_of_bound {c : ℕ → ℂ} {C : ℝ}
    (hC : ∀ n : ℕ, ‖c n‖ ≤ C) :
    HasFPowerSeriesOnBall (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c)
      (FormalMultilinearSeries.ofScalars ℂ c) 0 1 := by
  refine hasFPowerSeriesOnBall_ofScalars_of_le_one fun z hz ↦ ?_
  refine Summable.of_norm_bounded (g := fun n : ℕ ↦ max C 0 * ‖z‖ ^ n)
    ((summable_geometric_of_lt_one (norm_nonneg z) (mem_ball_zero_iff.mp hz)).mul_left _)
    fun n ↦ by
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_right ((hC n).trans (le_max_left _ _))
        (pow_nonneg (norm_nonneg z) n)

private lemma ofScalarsSum_isNormalizedAnalytic {c : ℕ → ℂ} {C : ℝ}
    (hC : ∀ n : ℕ, ‖c n‖ ≤ C) (hc0 : c 0 = 0) (hc1 : c 1 = 1) :
    let f := FormalMultilinearSeries.ofScalarsSum (E := ℂ) c
    IsNormalizedAnalytic f ∧ ∀ n : ℕ, taylorCoeffZero f n = c n := by
  intro f
  have hfps := hasFPowerSeriesOnBall_ofScalars_of_bound hC
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) := fun z hz ↦ by
    have hz' : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by rwa [eball_zero_one_eq_ball_c]
    exact (hfps.analyticAt_of_mem hz').differentiableAt.differentiableWithinAt
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ c n * z ^ n) (f z) :=
    fun z hz ↦ by
      have hz' : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by rwa [eball_zero_one_eq_ball_c]
      simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        hfps.hasSum (y := z) hz'
  have htc : ∀ n : ℕ, taylorCoeffZero f n = c n := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have h0 : f 0 = 0 := by
    have hs0 : HasSum (fun n : ℕ ↦ c n * (0 : ℂ) ^ n) (c 0 * (0 : ℂ) ^ 0) :=
      hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]
    rw [pow_zero, mul_one, hc0] at hs0
    exact (hsum 0 (mem_ball_self one_pos)).unique hs0
  have hd0 : deriv f 0 = 1 := by
    have hs := hasSum_taylorCoeffZero_deriv hdiff (mem_ball_self one_pos)
    exact hs.unique (by
      have h1 : ((0 + 1 : ℕ) : ℂ) * taylorCoeffZero f (0 + 1) * (0 : ℂ) ^ 0 = 1 := by
        simp [htc 1, hc1]
      rw [← h1]; exact hasSum_single 0 fun n hn ↦ by simp [zero_pow hn])
  exact ⟨(isNormalizedAnalytic_iff).mpr ⟨hdiff, h0, hd0⟩, htc⟩

private lemma differentiableOn_tail_ofScalars {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (m : ℕ) :
    DifferentiableOn ℂ
      (FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun j : ℕ ↦ taylorCoeffZero f (m + j)))
      (Metric.ball 0 1) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      f z - ∑ k ∈ Finset.range m, taylorCoeffZero f k * z ^ k =
        z ^ m * FormalMultilinearSeries.ofScalarsSum (E := ℂ)
          (fun j : ℕ ↦ taylorCoeffZero f (m + j)) z := by
  let c : ℕ → ℂ := fun j ↦ taylorCoeffZero f (m + j)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, Summable (fun j : ℕ ↦ c j * z ^ j) := by
    intro z hz
    by_cases hz0 : z = 0
    · subst hz0
      exact summable_of_ne_finset_zero (s := {0}) fun j hj ↦ by
        simp [zero_pow (Finset.mem_singleton.not.mp hj)]
    · have hs := hasSum_taylorCoeffZero_mul_pow hf hz
      rw [← hasSum_nat_add_iff' m] at hs
      refine (hs.summable.mul_left (z ^ m)⁻¹).congr fun j ↦ ?_
      have hzm : z ^ m ≠ 0 := pow_ne_zero m hz0
      dsimp [c]; rw [pow_add, Nat.add_comm j m]; field_simp [hzm]
  have hfps := hasFPowerSeriesOnBall_ofScalars_of_le_one hsum
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have hz' : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by rwa [eball_zero_one_eq_ball_c]
    exact (hfps.analyticAt_of_mem hz').differentiableAt.differentiableWithinAt
  · have hz' : z ∈ Metric.eball (0 : ℂ) (1 : ℝ≥0∞) := by rwa [eball_zero_one_eq_ball_c]
    have hs_tail : HasSum (fun j : ℕ ↦ c j * z ^ j)
        (FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z) := by
      simpa [zero_add, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_comm] using
        hfps.hasSum (y := z) hz'
    have hs_mul : HasSum (fun j : ℕ ↦ taylorCoeffZero f (j + m) * z ^ (j + m))
        (z ^ m * FormalMultilinearSeries.ofScalarsSum (E := ℂ) c z) :=
      (hs_tail.mul_left (z ^ m)).congr_fun fun j ↦ by
        dsimp [c]; rw [Nat.add_comm j m, pow_add]; ring
    have hs_f := hasSum_taylorCoeffZero_mul_pow hf hz
    rw [← hasSum_nat_add_iff' m] at hs_f
    exact hs_f.unique hs_mul

/-! ### 2. Lemma 1 (`chp2lem1eqn1`, `main.tex:147–153`) -/

private lemma re_lt_iff_norm_sub_one_lt {α : ℝ} (hα : 1 < α) (w : ℂ) :
    w.re < α ↔ ‖w - 1‖ < ‖((2 * α - 1 : ℝ) : ℂ) - w‖ := by
  have hsq : ‖((2 * α - 1 : ℝ) : ℂ) - w‖ ^ 2 - ‖w - 1‖ ^ 2 = 4 * (α - 1) * (α - w.re) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [sub_re, sub_im, ofReal_re, ofReal_im, one_re, one_im, sub_zero, zero_sub,
      mul_neg]
    ring
  have hsub : ‖w - 1‖ ^ 2 < ‖((2 * α - 1 : ℝ) : ℂ) - w‖ ^ 2 ↔
      0 < 4 * (α - 1) * (α - w.re) := by rw [← sub_pos, hsq]
  rw [← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), hsub]
  have hpos : 0 < 4 * (α - 1) := by linarith
  exact ⟨fun h ↦ mul_pos hpos (sub_pos.mpr h), fun h ↦ by
    nlinarith [pos_of_mul_pos_right h hpos.le]⟩

private lemma tsum_nonneg_mul_pow_le {w : ℕ → ℝ} (hw : ∀ n : ℕ, 0 ≤ w n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) (hsum : Summable w) :
    Summable (fun n : ℕ ↦ w n * ‖z‖ ^ (n + 1)) ∧
      (∑' n : ℕ, w n * ‖z‖ ^ (n + 1)) ≤ ‖z‖ * ∑' n : ℕ, w n := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hsz : Summable (fun n : ℕ ↦ w n * ‖z‖ ^ (n + 1)) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (hw n) (pow_nonneg (norm_nonneg z) _))
      (fun n ↦ mul_le_of_le_one_right (hw n) (pow_le_one₀ (norm_nonneg z) hz1.le)) hsum
  refine ⟨hsz, ?_⟩
  rw [← tsum_mul_left]
  refine Summable.tsum_le_tsum (fun n ↦ ?_) hsz (hsum.mul_left _)
  rw [mul_comm ‖z‖ (w n)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_of_le_one (norm_nonneg z) hz1.le (Nat.succ_ne_zero n)) (hw n)

private lemma norm_tsum_real_coeff_le {w a : ℕ → ℝ} (ha : ∀ n : ℕ, 0 ≤ a n)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) {S : ℂ}
    (hS : HasSum (fun n : ℕ ↦ ((w n : ℝ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1)) S)
    (hsum : Summable (fun n : ℕ ↦ |w n| * a n)) :
    Summable (fun n : ℕ ↦ |w n| * a n * ‖z‖ ^ (n + 1)) ∧
      ‖S‖ ≤ ∑' n : ℕ, |w n| * a n * ‖z‖ ^ (n + 1) := by
  have hsz := (tsum_nonneg_mul_pow_le (fun n ↦ mul_nonneg (abs_nonneg _) (ha n)) hz hsum).1
  have ht : ∀ n : ℕ, ‖((w n : ℝ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1)‖ =
      |w n| * a n * ‖z‖ ^ (n + 1) := fun n ↦ by
    simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg (ha n)]
  refine ⟨hsz, ?_⟩
  rw [← hS.tsum_eq]
  simpa only [ht] using norm_tsum_le_tsum_norm (hsz.congr fun n ↦ (ht n).symm)

/-- General sufficiency for `IsLambdaUpperStarlikeNonneg lam α` with `max` weights across the full
range `0 ≤ lam < 1` and `1 < α`. -/
theorem isLambdaUpperStarlikeNonneg_of_max_summable_le {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {f : ℂ → ℂ} (hf : IsNonnegCoeffAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
        ((α - 1) * (1 + (n + 1 : ℝ) * lam)) * (taylorCoeffZero f (n + 2)).re))
    (hle : (∑' n : ℕ,
      max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
        ((α - 1) * (1 + (n + 1 : ℝ) * lam)) * (taylorCoeffZero f (n + 2)).re) ≤ α - 1) :
    IsLambdaUpperStarlikeNonneg lam α f := by
  let c : ℕ → ℝ := fun n ↦ 1 + (n + 1 : ℝ) * lam
  let a : ℕ → ℝ := fun n ↦ (taylorCoeffZero f (n + 2)).re
  let M : ℕ → ℝ := fun n ↦ max ((n + 2 : ℝ) - c n * α) ((α - 1) * c n)
  have hc_pos : ∀ n : ℕ, 0 < c n := fun n ↦ by dsimp [c]; positivity
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ hf.re_taylorCoeffZero_nonneg (by omega)
  have hM_ge : ∀ n : ℕ, (α - 1) * c n ≤ M n := fun n ↦ le_max_right _ _
  have hM_nonneg : ∀ n : ℕ, 0 ≤ M n := fun n ↦
    (mul_pos (sub_pos.mpr hα) (hc_pos n)).le.trans (hM_ge n)
  have hc_sum : Summable (fun n : ℕ ↦ c n * a n) := by
    have hmul : Summable (fun n : ℕ ↦ (α - 1) * (c n * a n)) :=
      Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (sub_pos.mpr hα).le (mul_nonneg (hc_pos n).le (ha_nonneg n)))
        (fun n ↦ by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hM_ge n) (ha_nonneg n))
        hsum
    simpa [inv_mul_cancel_left₀ (sub_pos.mpr hα).ne'] using hmul.mul_left (α - 1)⁻¹
  have hc_le : (∑' n : ℕ, c n * a n) ≤ 1 := by
    have hmul_le : (∑' n : ℕ, (α - 1) * (c n * a n)) ≤ α - 1 :=
      (Summable.tsum_le_tsum
        (fun n ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hM_ge n) (ha_nonneg n))
        (hc_sum.mul_left _) hsum).trans hle
    rw [tsum_mul_left] at hmul_le; nlinarith [sub_pos.mpr hα]
  have hD_hasSum : ∀ {z : ℂ}, z ∈ Metric.ball (0 : ℂ) 1 →
      HasSum (fun n : ℕ ↦ ((c n : ℝ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1))
        (dslope (lambdaOp lam f) 0 z - 1) := by
    intro z hz
    have hcomb := ((hasSum_taylorCoeffZero_dslope_sub_one hf.isNormalizedAnalytic hz).mul_left
      (1 - (lam : ℂ))).add
      ((hasSum_taylorCoeffZero_deriv_sub_one hf.isNormalizedAnalytic hz).mul_left (lam : ℂ))
    have heq : (1 - (lam : ℂ)) * (dslope f 0 z - 1) + (lam : ℂ) * (deriv f z - 1) =
        dslope (lambdaOp lam f) 0 z - 1 := by
      rw [dslope_lambdaOp_eq hf.isNormalizedAnalytic z]; ring
    rw [heq] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    rw [hf.taylorCoeffZero_eq_ofReal (by omega)]; dsimp [c, a]; push_cast; ring
  have hD_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, dslope (lambdaOp lam f) 0 z ≠ 0 := by
    intro z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hc_abs : Summable (fun n : ℕ ↦ |c n| * a n) :=
      hc_sum.congr fun n ↦ by rw [abs_of_pos (hc_pos n)]
    have h1 := (norm_tsum_real_coeff_le ha_nonneg hz (hD_hasSum hz) hc_abs).2
    have h2 := (tsum_nonneg_mul_pow_le
      (fun n ↦ mul_nonneg (hc_pos n).le (ha_nonneg n)) hz hc_sum).2
    have hceq : (fun n : ℕ ↦ |c n| * a n * ‖z‖ ^ (n + 1)) =
        fun n ↦ c n * a n * ‖z‖ ^ (n + 1) := funext fun n ↦ by rw [abs_of_pos (hc_pos n)]
    rw [hceq] at h1
    have hD_norm : ‖dslope (lambdaOp lam f) 0 z - 1‖ < 1 := by
      linarith [mul_le_mul_of_nonneg_left hc_le (norm_nonneg z)]
    intro h0; rw [h0, zero_sub, norm_neg, norm_one] at hD_norm; exact lt_irrefl _ hD_norm
  refine isLambdaUpperStarlikeNonneg_iff.mpr
    ⟨isLambdaUpperStarlike_iff.mpr ⟨hf.isNormalizedAnalytic, hD_ne, fun z hz ↦ ?_⟩, hf⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hD_ne_z : dslope (lambdaOp lam f) 0 z ≠ 0 := hD_ne z hz
  rw [re_lt_iff_norm_sub_one_lt hα,
    ← mul_lt_mul_iff_left₀ (norm_pos_iff.mpr hD_ne_z), ← norm_mul, ← norm_mul]
  have hL : (deriv f z / dslope (lambdaOp lam f) 0 z - 1) * dslope (lambdaOp lam f) 0 z =
      deriv f z - dslope (lambdaOp lam f) 0 z := by field_simp [hD_ne_z]
  have hR : (((2 * α - 1 : ℝ) : ℂ) - deriv f z / dslope (lambdaOp lam f) 0 z) *
      dslope (lambdaOp lam f) 0 z =
      ((2 * α - 1 : ℝ) : ℂ) * dslope (lambdaOp lam f) 0 z - deriv f z := by field_simp [hD_ne_z]
  rw [hL, hR]
  have hds := hasSum_taylorCoeffZero_dslope_sub_one hf.isNormalizedAnalytic hz
  have hdr := hasSum_taylorCoeffZero_deriv_sub_one hf.isNormalizedAnalytic hz
  let u : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (1 - lam)
  let v : ℕ → ℝ := fun n ↦ (2 * α - 1) * c n - (n + 2 : ℝ)
  have hu_nonneg : ∀ n : ℕ, 0 ≤ u n := fun n ↦
    mul_nonneg (by positivity) (sub_nonneg.mpr hlam1.le)
  have huv_eq : ∀ n : ℕ, u n + |v n| = 2 * M n := fun n ↦ by
    dsimp [u, v, M, c]
    rcases abs_cases ((2 * α - 1) * (1 + (n + 1 : ℝ) * lam) - (n + 2 : ℝ)) with
      ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, max_eq_right (by linarith)]; ring
    · rw [h1, max_eq_left (by linarith)]; ring
  have hS1 : HasSum (fun n : ℕ ↦ ((u n : ℝ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1))
      (deriv f z - dslope (lambdaOp lam f) 0 z) := by
    have hcomb := (hdr.sub hds).mul_left (1 - (lam : ℂ))
    have heq : (1 - (lam : ℂ)) * ((deriv f z - 1) - (dslope f 0 z - 1)) =
        deriv f z - dslope (lambdaOp lam f) 0 z := by
      rw [dslope_lambdaOp_eq hf.isNormalizedAnalytic z]; ring
    rw [heq] at hcomb
    refine hcomb.congr_fun fun n ↦ ?_
    rw [hf.taylorCoeffZero_eq_ofReal (by omega)]; dsimp [u, a]; push_cast; ring
  have hS2 : HasSum (fun n : ℕ ↦ ((v n : ℝ) : ℂ) * ((a n : ℝ) : ℂ) * z ^ (n + 1))
      (((2 * α - 1 : ℝ) : ℂ) * (dslope (lambdaOp lam f) 0 z - 1) - (deriv f z - 1)) := by
    refine (((hD_hasSum hz).mul_left ((2 * α - 1 : ℝ) : ℂ)).sub hdr).congr_fun fun n ↦ ?_
    rw [hf.taylorCoeffZero_eq_ofReal (by omega)]; dsimp [v, a]; push_cast; ring
  have hsum1_a : Summable (fun n : ℕ ↦ |u n| * a n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (ha_nonneg n))
      (fun n ↦ by
        rw [abs_of_nonneg (hu_nonneg n)]
        have hle1 : u n ≤ 2 * M n := by linarith [abs_nonneg (v n), huv_eq n]
        rw [show 2 * (M n * a n) = (2 * M n) * a n by ring]
        exact mul_le_mul_of_nonneg_right hle1 (ha_nonneg n))
      (hsum.mul_left 2)
  have hsum2_a : Summable (fun n : ℕ ↦ |v n| * a n) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (abs_nonneg _) (ha_nonneg n))
      (fun n ↦ by
        have hle1 : |v n| ≤ 2 * M n := by linarith [hu_nonneg n, huv_eq n]
        rw [show 2 * (M n * a n) = (2 * M n) * a n by ring]
        exact mul_le_mul_of_nonneg_right hle1 (ha_nonneg n))
      (hsum.mul_left 2)
  obtain ⟨hsum1, hbound1⟩ := norm_tsum_real_coeff_le ha_nonneg hz hS1 hsum1_a
  obtain ⟨hsum2, hbound2⟩ := norm_tsum_real_coeff_le ha_nonneg hz hS2 hsum2_a
  have hsum_add : (∑' n : ℕ, |u n| * a n * ‖z‖ ^ (n + 1)) +
      (∑' n : ℕ, |v n| * a n * ‖z‖ ^ (n + 1)) < 2 * (α - 1) := by
    rw [← hsum1.tsum_add hsum2]
    have hterm_eq : (fun n : ℕ ↦ |u n| * a n * ‖z‖ ^ (n + 1) + |v n| * a n * ‖z‖ ^ (n + 1)) =
        fun n : ℕ ↦ 2 * (M n * a n) * ‖z‖ ^ (n + 1) := by
      ext n; rw [abs_of_nonneg (hu_nonneg n), ← add_mul, ← add_mul, huv_eq n]; ring
    rw [hterm_eq]
    have h2M := (tsum_nonneg_mul_pow_le
      (fun n ↦ mul_nonneg zero_le_two (mul_nonneg (hM_nonneg n) (ha_nonneg n))) hz
      (hsum.mul_left 2)).2
    have h2 : ‖z‖ * ∑' n : ℕ, 2 * (M n * a n) ≤ ‖z‖ * (2 * (α - 1)) := by
      rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg z)
    have h3 : ‖z‖ * (2 * (α - 1)) < 1 * (2 * (α - 1)) :=
      mul_lt_mul_of_pos_right hz1 (by linarith)
    linarith
  have htri : 2 * (α - 1) ≤
      ‖((2 * α - 1 : ℝ) : ℂ) * dslope (lambdaOp lam f) 0 z - deriv f z‖ +
        ‖((2 * α - 1 : ℝ) : ℂ) * (dslope (lambdaOp lam f) 0 z - 1) - (deriv f z - 1)‖ := by
    have hid : ((2 * (α - 1) : ℝ) : ℂ) =
        (((2 * α - 1 : ℝ) : ℂ) * dslope (lambdaOp lam f) 0 z - deriv f z) -
          (((2 * α - 1 : ℝ) : ℂ) * (dslope (lambdaOp lam f) 0 z - 1) - (deriv f z - 1)) := by
      push_cast; ring
    have hnorm2 : ‖((2 * (α - 1) : ℝ) : ℂ)‖ = 2 * (α - 1) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    rw [← hnorm2, hid]; exact norm_sub_le _ _
  linarith

private lemma hasSum_ofReal_im_zero {w : ℕ → ℝ} {r : ℝ} {S : ℂ}
    (h : HasSum (fun n : ℕ ↦ ((w n : ℝ) : ℂ) * (r : ℂ) ^ (n + 1)) (S - 1)) :
    S.im = 0 ∧ HasSum (fun n : ℕ ↦ w n * r ^ (n + 1)) (S.re - 1) := by
  have him : S.im = 0 := by
    have h0 := Complex.imCLM.hasSum h
    rw [show (fun n : ℕ ↦ Complex.imCLM (((w n : ℝ) : ℂ) * (r : ℂ) ^ (n + 1))) = fun _ ↦ 0 from
      funext fun n ↦ by simp [Complex.imCLM_apply, ← Complex.ofReal_pow]] at h0
    simpa [Complex.imCLM_apply] using h0.unique hasSum_zero
  refine ⟨him, (Complex.reCLM.hasSum h).congr_fun fun n ↦ ?_⟩
  simp [Complex.reCLM_apply, ← Complex.ofReal_pow]

/-- Sharp coefficient characterization of `IsLambdaUpperStarlikeNonneg lam α` under
`0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)` and `1 < α`. -/
theorem isLambdaUpperStarlikeNonneg_iff_summable_le {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1)) {f : ℂ → ℂ}
    (hf : IsNonnegCoeffAnalytic f) :
    IsLambdaUpperStarlikeNonneg lam α f ↔
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ,
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) * (taylorCoeffZero f (n + 2)).re) ≤ α - 1 := by
  have h2α : 0 < 2 * α - 1 := by linarith
  have hlam1 : lam < 1 := hlam_ub.trans_lt ((div_lt_one h2α).mpr (by linarith))
  have hmax : ∀ n : ℕ,
      max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
        ((α - 1) * (1 + (n + 1 : ℝ) * lam)) =
        (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := fun n ↦ by
    refine max_eq_left ?_
    have hmul : (2 * α - 1) * lam ≤ 3 - 2 * α := (le_div_iff₀' h2α).mp hlam_ub
    have h1 : (2 * α - 1) * lam < 1 := by linarith
    nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
  have hw_pos : ∀ n : ℕ, 0 < (n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α := fun n ↦ by
    rw [← hmax n]
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr hα) (by positivity)) (le_max_right _ _)
  refine ⟨fun hst ↦ ?_, fun ⟨hsum, hle⟩ ↦ ?_⟩
  · have hst' := (isLambdaUpperStarlike_iff.mp (isLambdaUpperStarlikeNonneg_iff.mp hst).1)
    let a : ℕ → ℝ := fun n ↦ (taylorCoeffZero f (n + 2)).re
    let c : ℕ → ℝ := fun n ↦ 1 + (n + 1 : ℝ) * lam
    have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n ↦ hf.re_taylorCoeffZero_nonneg (by omega)
    have hfin : ∀ N : ℕ,
        ∑ n ∈ Finset.range N, ((n + 2 : ℝ) - c n * α) * a n ≤ α - 1 := by
      intro N
      have hlim : Tendsto (fun r : ℝ ↦
            ∑ n ∈ Finset.range N, ((n + 2 : ℝ) - c n * α) * a n * r ^ (n + 1))
          (𝓝[<] 1) (𝓝 (∑ n ∈ Finset.range N, ((n + 2 : ℝ) - c n * α) * a n)) := by
        have hc : Continuous (fun r : ℝ ↦
            ∑ n ∈ Finset.range N, ((n + 2 : ℝ) - c n * α) * a n * r ^ (n + 1)) := by fun_prop
        simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto hlim ?_
      filter_upwards [Ico_mem_nhdsLT zero_lt_one] with r hr
      have hr0 : 0 ≤ r := hr.1
      have hzr : (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hr0]; exact hr.2
      have hds := hasSum_taylorCoeffZero_dslope_sub_one hf.isNormalizedAnalytic hzr
      have hdr := hasSum_taylorCoeffZero_deriv_sub_one hf.isNormalizedAnalytic hzr
      have hdr' : HasSum (fun n : ℕ ↦ (((n + 2 : ℝ) * a n : ℝ) : ℂ) * (r : ℂ) ^ (n + 1))
          (deriv f (r : ℂ) - 1) := hdr.congr_fun fun n ↦ by
        rw [hf.taylorCoeffZero_eq_ofReal (by omega)]; dsimp [a]; push_cast; ring
      obtain ⟨hN_im, hN_re⟩ := hasSum_ofReal_im_zero hdr'
      have hD_c : HasSum (fun n : ℕ ↦ ((c n * a n : ℝ) : ℂ) * (r : ℂ) ^ (n + 1))
          (dslope (lambdaOp lam f) 0 (r : ℂ) - 1) := by
        have hcomb := (hds.mul_left (1 - (lam : ℂ))).add (hdr.mul_left (lam : ℂ))
        have heq : (1 - (lam : ℂ)) * (dslope f 0 (r : ℂ) - 1) +
            (lam : ℂ) * (deriv f (r : ℂ) - 1) =
            dslope (lambdaOp lam f) 0 (r : ℂ) - 1 := by
          rw [dslope_lambdaOp_eq hf.isNormalizedAnalytic (r : ℂ)]; ring
        rw [heq] at hcomb
        refine hcomb.congr_fun fun n ↦ ?_
        rw [hf.taylorCoeffZero_eq_ofReal (by omega)]; dsimp [c, a]; push_cast; ring
      obtain ⟨hD_im, hD_re⟩ := hasSum_ofReal_im_zero hD_c
      have hD_ge_one : 1 ≤ (dslope (lambdaOp lam f) 0 (r : ℂ)).re := by
        have hnn : 0 ≤ ∑' n : ℕ, c n * a n * r ^ (n + 1) :=
          tsum_nonneg fun n ↦ mul_nonneg (mul_nonneg (by dsimp [c]; positivity) (ha_nonneg n))
            (pow_nonneg hr0 _)
        linarith [hD_re.tsum_eq]
      have hlt_q : (deriv f (r : ℂ) / dslope (lambdaOp lam f) 0 (r : ℂ)).re < α :=
        hst'.2.2 (r : ℂ) hzr
      have hq_eq : (deriv f (r : ℂ) / dslope (lambdaOp lam f) 0 (r : ℂ)).re =
          (deriv f (r : ℂ)).re / (dslope (lambdaOp lam f) 0 (r : ℂ)).re := by
        have h1 : deriv f (r : ℂ) = ((deriv f (r : ℂ)).re : ℂ) := Complex.ext rfl hN_im
        have h2 : dslope (lambdaOp lam f) 0 (r : ℂ) =
            ((dslope (lambdaOp lam f) 0 (r : ℂ)).re : ℂ) := Complex.ext rfl hD_im
        conv_lhs => rw [h1, h2]
        rw [← Complex.ofReal_div, Complex.ofReal_re]
      rw [hq_eq] at hlt_q
      have hclear : (deriv f (r : ℂ)).re < α * (dslope (lambdaOp lam f) 0 (r : ℂ)).re :=
        (div_lt_iff₀ (by linarith)).mp hlt_q
      have hdiff_sum : HasSum (fun n : ℕ ↦ ((n + 2 : ℝ) - c n * α) * a n * r ^ (n + 1))
          (((deriv f (r : ℂ)).re - 1) - α * ((dslope (lambdaOp lam f) 0 (r : ℂ)).re - 1)) :=
        (hN_re.sub (hD_re.mul_left α)).congr_fun fun n ↦ by ring
      have hsum_le : ∑ n ∈ Finset.range N, ((n + 2 : ℝ) - c n * α) * a n * r ^ (n + 1) ≤
          ∑' n : ℕ, ((n + 2 : ℝ) - c n * α) * a n * r ^ (n + 1) :=
        hdiff_sum.summable.sum_le_tsum (Finset.range N) fun n _ ↦
          mul_nonneg (mul_nonneg (hw_pos n).le (ha_nonneg n)) (pow_nonneg hr0 _)
      rw [hdiff_sum.tsum_eq] at hsum_le
      linarith
    have hs : Summable (fun n : ℕ ↦ ((n + 2 : ℝ) - c n * α) * a n) :=
      summable_of_sum_range_le (fun n ↦ mul_nonneg (hw_pos n).le (ha_nonneg n)) hfin
    exact ⟨hs, hs.tsum_le_of_sum_range_le hfin⟩
  · exact isLambdaUpperStarlikeNonneg_of_max_summable_le hα hlam0 hlam1 hf
      (hsum.congr fun n ↦ by rw [hmax n]) (by simpa only [hmax] using hle)

private lemma isNonnegCoeffAnalytic_add_mul_sq {c : ℝ} (hc : 0 ≤ c) :
    let f : ℂ → ℂ := fun z ↦ z + (c : ℂ) * z ^ 2
    IsNonnegCoeffAnalytic f ∧ (∀ z : ℂ, deriv f z = 1 + 2 * (c : ℂ) * z) ∧
      ∀ n : ℕ, taylorCoeffZero f (n + 2) = if n = 0 then (c : ℂ) else 0 := by
  intro f
  have hdiff : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    differentiableOn_id.add ((differentiableOn_const _).mul (differentiableOn_id.pow 2))
  have hdf : ∀ z : ℂ, deriv f z = 1 + 2 * (c : ℂ) * z := fun z ↦ by
    have hp : HasDerivAt (fun w : ℂ ↦ (c : ℂ) * w ^ 2) (2 * (c : ℂ) * z) z :=
      ((hasDerivAt_pow 2 z).const_mul (c : ℂ)).congr_deriv (by ring)
    exact ((hasDerivAt_id' z).fun_add hp).deriv
  have hnorm : IsNormalizedAnalytic f :=
    (isNormalizedAnalytic_iff).mpr ⟨hdiff, by simp [f], by simp [hdf 0]⟩
  let a : ℕ → ℂ := fun n ↦ match n with | 0 => 0 | 1 => 1 | 2 => (c : ℂ) | _ => 0
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n : ℕ ↦ a n * z ^ n) (f z) :=
    fun z _ ↦ by
      have h3 : HasSum (fun n : ℕ ↦ a n * z ^ n) (∑ n ∈ Finset.range 3, a n * z ^ n) :=
        hasSum_sum_of_ne_finset_zero fun n hn ↦ by
          obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 :=
            ⟨n - 3, by rw [Finset.mem_range, not_lt] at hn; omega⟩
          simp [a]
      simpa [Finset.sum_range_succ, a, f] using h3
  have htc : ∀ n : ℕ, taylorCoeffZero f n = a n := taylorCoeffZero_eq_of_hasSum_on_ball hsum
  have hv : IsNonnegCoeffAnalytic f := isNonnegCoeffAnalytic_iff.mpr ⟨hnorm, fun n hn ↦ by
    rw [htc n]
    rcases eq_or_lt_of_le hn with rfl | hgt
    · simp [a, hc]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩; simp [a]⟩
  refine ⟨hv, hdf, fun n ↦ ?_⟩
  rw [htc (n + 2)]
  cases n <;> simp [a]

/-- Counterexample to linear sufficiency at `lam = 1/4, α = 4/3`: `f(z) = z + z^2` satisfies
`IsNonnegCoeffAnalytic f` and the signed coefficient bound, yet fails
`IsLambdaUpperStarlikeNonneg (1 / 4) (4 / 3) f` as `dslope (lambdaOp (1/4) f) 0 (-4/5) = 0`. -/
theorem not_lemma1_sufficiency_at_quarter :
    let f : ℂ → ℂ := fun z ↦ z + z ^ 2
    IsNonnegCoeffAnalytic f ∧
      Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ,
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ≤ (4 / 3 : ℝ) - 1 ∧
      ¬ IsLambdaUpperStarlikeNonneg (1 / 4) (4 / 3) f := by
  intro f
  obtain ⟨hv, hdf, htc⟩ := isNonnegCoeffAnalytic_add_mul_sq (c := 1) zero_le_one
  have hv' : IsNonnegCoeffAnalytic f := by simpa [f] using hv
  have hdf' : ∀ z : ℂ, deriv f z = 1 + 2 * z := fun z ↦ by
    have h := hdf z; simp only [Complex.ofReal_one, one_mul, mul_one] at h; exact h
  have htc' : ∀ n : ℕ, taylorCoeffZero f (n + 2) = if n = 0 then 1 else 0 := fun n ↦ by
    have h := htc n; simp only [Complex.ofReal_one, one_mul] at h; exact h
  have hterm : (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) =
      fun n : ℕ ↦ if n = 0 then (1 / 3 : ℝ) else 0 := by
    ext n; cases n with
    | zero => rw [htc' 0]; norm_num
    | succ m => rw [htc' (m + 1)]; simp
  have h1 : HasSum (fun n : ℕ ↦ if n = 0 then (1 / 3 : ℝ) else 0) (1 / 3) :=
    hasSum_single 0 fun n hn ↦ by simp [hn]
  rw [← hterm] at h1
  have hnot : ¬ IsLambdaUpperStarlikeNonneg (1 / 4) (4 / 3) f := by
    intro hst
    have hz : (-4 / 5 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
    have hne := (isLambdaUpperStarlike_iff.mp (isLambdaUpperStarlikeNonneg_iff.mp hst).1).2.1
      (-4 / 5) hz
    rw [dslope_lambdaOp_eq hv'.isNormalizedAnalytic (-4 / 5),
      hv'.isNormalizedAnalytic.dslope_eq_div (by norm_num), hdf' (-4 / 5)] at hne
    apply hne; simp only [f]; norm_num
  exact ⟨hv', h1.summable, by rw [h1.tsum_eq]; norm_num, hnot⟩

private noncomputable def logCounterexFun (z : ℂ) : ℂ :=
  z + (1 / 10 : ℂ) * (z + (1 - z) * Complex.log (1 - z))

private lemma one_sub_mem_slitPlane_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; left
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hre : z.re ≤ ‖z‖ := Complex.re_le_norm z
  rw [Complex.sub_re, Complex.one_re]; linarith

private lemma hasDerivAt_logCounterexFun {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt logCounterexFun (1 - (1 / 10 : ℂ) * Complex.log (1 - z)) z := by
  have hsl : 1 - z ∈ Complex.slitPlane := one_sub_mem_slitPlane_of_mem_ball hz
  have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero hsl
  have hd_sub : HasDerivAt (fun w : ℂ ↦ 1 - w) (-1) z := by
    simpa using (hasDerivAt_const z (1 : ℂ)).fun_sub (hasDerivAt_id' z)
  have hd_log : HasDerivAt (fun w : ℂ ↦ Complex.log (1 - w)) (-(1 - z)⁻¹) z := by
    simpa [neg_div] using hd_sub.clog hsl
  have hd_mul := hd_sub.fun_mul hd_log
  have hd_in : HasDerivAt (fun w : ℂ ↦ w + (1 - w) * Complex.log (1 - w))
      (-Complex.log (1 - z)) z := by
    refine ((hasDerivAt_id' z).fun_add hd_mul).congr_deriv ?_; field_simp [hne]; ring
  refine ((hasDerivAt_id' z).fun_add (hd_in.const_mul (1 / 10 : ℂ))).congr_deriv ?_; ring

private lemma taylorCoeffZero_logCounterexFun (n : ℕ) :
    taylorCoeffZero logCounterexFun (n + 2) =
      1 / (10 * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) := by
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | 1 => 1
    | m + 2 => 1 / (10 * ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ))
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (logCounterexFun z) := by
    intro z hz
    have hlog := Complex.hasSum_taylorSeries_neg_log' (mem_ball_zero_iff.mp hz)
    have h2 := hlog
    rw [← hasSum_nat_add_iff' 1] at h2
    simp only [Finset.sum_range_one, zero_add, pow_one] at h2
    have hdiff : HasSum
        (fun m : ℕ ↦ z ^ (m + 2) / (((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)))
        (z * -Complex.log (1 - z) - (-Complex.log (1 - z) - z / ((0 : ℕ) + 1))) := by
      refine ((hlog.mul_left z).sub h2).congr_fun fun m ↦ ?_
      have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
      push_cast
      rw [show (m : ℂ) + 1 + 1 = (m : ℂ) + 2 by ring]
      field_simp [hm1, hm2]; ring
    have hval : z * -Complex.log (1 - z) - (-Complex.log (1 - z) - z / ((0 : ℕ) + 1)) =
        z + (1 - z) * Complex.log (1 - z) := by norm_num; ring
    rw [hval] at hdiff
    have htail : HasSum (fun m : ℕ ↦ a (m + 2) * z ^ (m + 2))
        ((1 / 10 : ℂ) * (z + (1 - z) * Complex.log (1 - z))) :=
      (hdiff.mul_left (1 / 10 : ℂ)).congr_fun fun m ↦ by dsimp [a]; ring
    rw [← hasSum_nat_add_iff' 2]
    simpa [Finset.sum_range_succ, a, logCounterexFun] using htail
  simpa [a] using taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 2)

private lemma isNonnegCoeffAnalytic_logCounterexFun :
    IsNonnegCoeffAnalytic logCounterexFun := by
  have hdiff : DifferentiableOn ℂ logCounterexFun (Metric.ball 0 1) := fun z hz ↦
    (hasDerivAt_logCounterexFun hz).differentiableAt.differentiableWithinAt
  have hd0 : deriv logCounterexFun 0 = 1 := by
    simpa using (hasDerivAt_logCounterexFun (mem_ball_self one_pos)).deriv
  refine isNonnegCoeffAnalytic_iff.mpr
    ⟨(isNormalizedAnalytic_iff).mpr ⟨hdiff, by simp [logCounterexFun], hd0⟩, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  rw [taylorCoeffZero_logCounterexFun m]
  have hreal : (1 : ℂ) / (10 * ((m + 1 : ℕ) : ℂ) * ((m + 2 : ℕ) : ℂ)) =
      ((1 / (10 * ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) : ℝ) : ℂ) := by push_cast; ring
  rw [hreal]
  exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩

private lemma isLambdaUpperStarlikeNonneg_logCounterexFun :
    IsLambdaUpperStarlikeNonneg (9 / 10) (4 / 3) logCounterexFun := by
  have hv := isNonnegCoeffAnalytic_logCounterexFun
  have hbounds : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (9 / 10 : ℝ) < (deriv logCounterexFun z).re ∧
      ‖dslope logCounterexFun 0 z‖ ≤ 11 / 10 := by
    intro z hz
    have hre_df : (9 / 10 : ℝ) < (deriv logCounterexFun z).re := by
      have hdf := (hasDerivAt_logCounterexFun hz).deriv
      have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
      have hne : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_mem_ball hz)
      have hnorm2 : ‖1 - z‖ < 2 := by
        calc ‖1 - z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_sub_le _ _
          _ < 1 + 1 := by rw [norm_one]; linarith
          _ = 2 := by norm_num
      have hlog : Real.log ‖1 - z‖ < 1 :=
        (Real.log_lt_log (norm_pos_iff.mpr hne) hnorm2).trans (by linarith [Real.log_two_lt_d9])
      rw [hdf, sub_re, one_re, mul_re]; norm_num [Complex.log_re]; linarith
    have hd_norm : ‖dslope logCounterexFun 0 z‖ ≤ 11 / 10 := by
      have hds := hasSum_taylorCoeffZero_dslope_sub_one hv.isNormalizedAnalytic hz
      have hb_nn : ∀ n : ℕ, 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ) := fun n ↦
        sub_nonneg.mpr (one_div_le_one_div_of_le (Nat.cast_pos.mpr (Nat.succ_pos n))
          (by norm_cast; omega))
      have htele1 : HasSum (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) 1 := by
        rw [hasSum_iff_tendsto_nat_of_nonneg hb_nn]
        have htel : (fun N : ℕ ↦ ∑ i ∈ Finset.range N,
            (1 / ((i + 1 : ℕ) : ℝ) - 1 / ((i + 2 : ℕ) : ℝ))) =
            fun N : ℕ ↦ 1 - 1 / ((N + 1 : ℕ) : ℝ) := by
          ext N; induction N with
          | zero => simp
          | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
        rw [htel]
        simpa [Nat.cast_add, Nat.cast_one] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have htele : HasSum (fun n : ℕ ↦ (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) -
          1 / ((n + 2 : ℕ) : ℝ))) (1 / 10) := by
        simpa only [mul_one] using htele1.mul_left (1 / 10 : ℝ)
      have hsum_r : Summable (fun n : ℕ ↦
          (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) *
            ‖z‖ ^ (n + 1)) :=
        Summable.of_nonneg_of_le
          (fun n ↦ mul_nonneg (mul_nonneg (by norm_num) (hb_nn n)) (pow_nonneg (norm_nonneg z) _))
          (fun n ↦ mul_le_of_le_one_right (mul_nonneg (by norm_num) (hb_nn n))
            (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le))
          htele.summable
      have hterm_norm : ∀ n : ℕ,
          ‖taylorCoeffZero logCounterexFun (n + 2) * z ^ (n + 1)‖ =
            (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) *
              ‖z‖ ^ (n + 1) := fun n ↦ by
        rw [taylorCoeffZero_logCounterexFun n, norm_mul, norm_pow, norm_div, norm_one]
        have hden : ‖(10 : ℂ) * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)‖ =
            10 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) := by
          rw [show (10 : ℂ) * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ) =
            ((10 * ((n + 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; ring,
            Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (n + 1))
        rw [hden]; field_simp [hn1, hn2]; push_cast; ring
      have hsub : ‖dslope logCounterexFun 0 z - 1‖ ≤ 1 / 10 := by
        rw [← hds.tsum_eq]
        refine (norm_tsum_le_tsum_norm (hsum_r.congr fun n ↦ (hterm_norm n).symm)).trans ?_
        calc (∑' n : ℕ, ‖taylorCoeffZero logCounterexFun (n + 2) * z ^ (n + 1)‖)
            = ∑' n : ℕ, (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) *
                ‖z‖ ^ (n + 1) := by congr 1 with n; exact hterm_norm n
          _ ≤ ∑' n : ℕ, (1 / 10 : ℝ) * (1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 2 : ℕ) : ℝ)) :=
              Summable.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right
                (mul_nonneg (by norm_num) (hb_nn n))
                (pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le))
                hsum_r htele.summable
          _ = 1 / 10 := htele.tsum_eq
      calc ‖dslope logCounterexFun 0 z‖
          = ‖(dslope logCounterexFun 0 z - 1) + 1‖ := by ring_nf
        _ ≤ ‖dslope logCounterexFun 0 z - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 / 10 + 1 := by rw [norm_one]; linarith
        _ = 11 / 10 := by norm_num
    exact ⟨hre_df, hd_norm⟩
  let Q : ℂ → ℂ := fun z ↦
    (9 / 10 : ℂ) + (1 / 10 : ℂ) * (dslope logCounterexFun 0 z / deriv logCounterexFun z)
  have hQ_re : ∀ z ∈ Metric.ball (0 : ℂ) 1, (3 / 4 : ℝ) < (Q z).re := by
    intro z hz
    obtain ⟨hre_df, hd_norm⟩ := hbounds z hz
    have hdf_norm : (9 / 10 : ℝ) < ‖deriv logCounterexFun z‖ :=
      hre_df.trans_le (Complex.re_le_norm _)
    have hdiv_norm : ‖dslope logCounterexFun 0 z / deriv logCounterexFun z‖ < 11 / 9 := by
      rw [norm_div]; exact (div_lt_div_iff₀ (by linarith) (by norm_num)).mpr (by nlinarith)
    have hre_div : -(11 / 9 : ℝ) < (dslope logCounterexFun 0 z / deriv logCounterexFun z).re :=
      by linarith [(abs_le.mp (Complex.abs_re_le_norm
        (dslope logCounterexFun 0 z / deriv logCounterexFun z))).1]
    dsimp [Q]; rw [mul_re]; norm_num; linarith
  have hne_df : ∀ z ∈ Metric.ball (0 : ℂ) 1, deriv logCounterexFun z ≠ 0 := fun z hz h0 ↦ by
    have hre_df := (hbounds z hz).1; rw [h0, zero_re] at hre_df; linarith
  have hd_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope (lambdaOp (9 / 10) logCounterexFun) 0 z = deriv logCounterexFun z * Q z :=
    fun z hz ↦ by
      rw [dslope_lambdaOp_eq hv.isNormalizedAnalytic z]; dsimp [Q]; push_cast
      field_simp [hne_df z hz]; ring
  refine isLambdaUpperStarlikeNonneg_iff.mpr
    ⟨isLambdaUpperStarlike_iff.mpr ⟨hv.isNormalizedAnalytic, fun z hz ↦ ?_, fun z hz ↦ ?_⟩, hv⟩
  · rw [hd_eq z hz, mul_ne_zero_iff]
    exact ⟨hne_df z hz, fun h0 ↦ by have hq := hQ_re z hz; rw [h0, zero_re] at hq; linarith⟩
  · have hdiv_eq : deriv logCounterexFun z / dslope (lambdaOp (9 / 10) logCounterexFun) 0 z =
        (Q z)⁻¹ := by
      rw [hd_eq z hz]; field_simp [hne_df z hz]
    have hq : (3 / 4 : ℝ) < (Q z).re := hQ_re z hz
    rw [hdiv_eq, Complex.inv_re, Complex.normSq_apply]
    have hsq_le : (Q z).re / ((Q z).re * (Q z).re + (Q z).im * (Q z).im) ≤
        (Q z).re / ((Q z).re * (Q z).re) :=
      div_le_div_of_nonneg_left (by linarith) (by positivity)
        (le_add_of_nonneg_right (mul_self_nonneg (Q z).im))
    have hsimp : (Q z).re / ((Q z).re * (Q z).re) = 1 / (Q z).re := by
      have hQ0 : (Q z).re ≠ 0 := by linarith
      field_simp [hQ0]
    have hlt : 1 / (Q z).re < 4 / 3 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
    linarith

/-- Counterexample to linear necessity at `lam = 9/10, α = 4/3`:
`z + (1/10) (z + (1 - z) log (1 - z))` lies in `IsLambdaUpperStarlikeNonneg (9/10) (4/3)`,
yet its signed coefficient series diverges. -/
theorem not_lemma1_necessity_at_nineTenths :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 10 : ℂ) * (z + (1 - z) * Complex.log (1 - z))
    IsLambdaUpperStarlikeNonneg (9 / 10) (4 / 3) f ∧
      ¬ Summable (fun n : ℕ ↦
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) := by
  refine ⟨isLambdaUpperStarlikeNonneg_logCounterexFun, fun hs ↦ ?_⟩
  have hbound : ∀ n : ℕ, (1 / 100 : ℝ) * (1 / ((n : ℝ) + 1)) ≤
      -(((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero logCounterexFun (n + 2)).re) := fun n ↦ by
    rw [taylorCoeffZero_logCounterexFun n]
    have hre : ((1 : ℂ) / (10 * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ))).re =
        1 / (10 * ((n + 1 : ℝ) * (n + 2 : ℝ))) := by
      have h : (1 : ℂ) / (10 * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) =
          ((1 / (10 * ((n + 1 : ℝ) * (n + 2 : ℝ))) : ℝ) : ℂ) := by push_cast; ring
      rw [h, Complex.ofReal_re]
    rw [hre]
    have hn1 : (0 : ℝ) < n + 1 := by positivity
    have hn2 : (0 : ℝ) < n + 2 := by positivity
    rw [le_neg, ← sub_nonneg]
    have hcalc : (1 / 100 : ℝ) * (1 / ((n : ℝ) + 1)) +
        ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
          (1 / (10 * ((n + 1 : ℝ) * (n + 2 : ℝ)))) =
        -(((3 : ℝ) * n + 10) / (300 * (n + 1) * (n + 2))) := by
      field_simp [hn1.ne', hn2.ne']; ring
    have hpos : 0 ≤ ((3 : ℝ) * n + 10) / (300 * (n + 1) * (n + 2)) := by positivity
    linarith
  have hharm1 : Summable (fun n : ℕ ↦ (1 / ((n : ℝ) + 1))) := by
    simpa using (Summable.of_nonneg_of_le (fun _ ↦ by positivity) hbound hs.neg).mul_left 100
  have hnot := Real.not_summable_one_div_natCast
  rw [← summable_nat_add_iff 1] at hnot
  apply hnot; simpa [Nat.cast_add, Nat.cast_one] using hharm1

/-! ### 3. Lemma 2 (`chp2lem2eqn1`, `main.tex:155–161`) -/

private lemma re_taylorCoeffZero_mul_deriv {f : ℂ → ℂ} (hf : IsNonnegCoeffAnalytic f) (n : ℕ) :
    (taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)).re =
      (n + 2 : ℝ) * (taylorCoeffZero f (n + 2)).re := by
  rw [taylorCoeffZero_mul_deriv hf.isNormalizedAnalytic.differentiableOn (n + 2),
    hf.taylorCoeffZero_eq_ofReal (by omega), ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  push_cast; rfl

/-- General sufficiency for `IsLambdaUpperConvexNonneg lam α` with `max` weights across the full
range `0 ≤ lam < 1` and `1 < α`. -/
theorem isLambdaUpperConvexNonneg_of_max_summable_le {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) {f : ℂ → ℂ} (hf : IsNonnegCoeffAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      (n + 2 : ℝ) *
        max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
          ((α - 1) * (1 + (n + 1 : ℝ) * lam)) *
        (taylorCoeffZero f (n + 2)).re))
    (hle : (∑' n : ℕ,
      (n + 2 : ℝ) *
        max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
          ((α - 1) * (1 + (n + 1 : ℝ) * lam)) *
        (taylorCoeffZero f (n + 2)).re) ≤ α - 1) :
    IsLambdaUpperConvexNonneg lam α f := by
  rw [isLambdaUpperConvexNonneg_iff_isLambdaUpperStarlikeNonneg]
  have hterm : (fun n : ℕ ↦
      max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) ((α - 1) * (1 + (n + 1 : ℝ) * lam)) *
        (taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)).re) =
      fun n : ℕ ↦
        (n + 2 : ℝ) *
          max ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α)
            ((α - 1) * (1 + (n + 1 : ℝ) * lam)) *
          (taylorCoeffZero f (n + 2)).re := by
    ext n; rw [re_taylorCoeffZero_mul_deriv hf]; ring
  exact ⟨hf, isLambdaUpperStarlikeNonneg_of_max_summable_le hα hlam0 hlam1 hf.mul_deriv
    (by simpa only [hterm] using hsum) (by simpa only [hterm] using hle)⟩

/-- Sharp coefficient characterization of `IsLambdaUpperConvexNonneg lam α` under
`0 ≤ lam ≤ (3 - 2 * α) / (2 * α - 1)` and `1 < α`. -/
theorem isLambdaUpperConvexNonneg_iff_summable_le {α lam : ℝ} (hα : 1 < α)
    (hlam0 : 0 ≤ lam) (hlam_ub : lam ≤ (3 - 2 * α) / (2 * α - 1)) {f : ℂ → ℂ}
    (hf : IsNonnegCoeffAnalytic f) :
    IsLambdaUpperConvexNonneg lam α f ↔
      Summable (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ,
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (taylorCoeffZero f (n + 2)).re) ≤ α - 1 := by
  rw [isLambdaUpperConvexNonneg_iff_isLambdaUpperStarlikeNonneg, and_iff_right hf,
    isLambdaUpperStarlikeNonneg_iff_summable_le hα hlam0 hlam_ub hf.mul_deriv]
  have hterm : (fun n : ℕ ↦
      ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
        (taylorCoeffZero (fun z ↦ z * deriv f z) (n + 2)).re) =
      fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * lam) * α) *
          (taylorCoeffZero f (n + 2)).re := by
    ext n; rw [re_taylorCoeffZero_mul_deriv hf]; ring
  rw [hterm]

/-- Counterexample to linear convexity sufficiency at `lam = 1/4, α = 4/3`: `f(z) = z + (1/2) z^2`
satisfies `IsNonnegCoeffAnalytic f` and the signed coefficient bound, yet fails
`IsLambdaUpperConvexNonneg (1 / 4) (4 / 3) f`. -/
theorem not_lemma2_sufficiency_at_quarter :
    let f : ℂ → ℂ := fun z ↦ z + (1 / 2 : ℂ) * z ^ 2
    IsNonnegCoeffAnalytic f ∧
      Summable (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ∧
      (∑' n : ℕ,
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) ≤ (4 / 3 : ℝ) - 1 ∧
      ¬ IsLambdaUpperConvexNonneg (1 / 4) (4 / 3) f := by
  intro f
  obtain ⟨hv, hdf, htc⟩ := isNonnegCoeffAnalytic_add_mul_sq (c := 1 / 2) (by norm_num)
  have hv' : IsNonnegCoeffAnalytic f := by simpa [f] using hv
  have hdf' : ∀ z : ℂ, deriv f z = 1 + z := fun z ↦ by
    have h := hdf z; push_cast at h; simpa [f, mul_assoc] using h
  have htc' : ∀ n : ℕ, taylorCoeffZero f (n + 2) = if n = 0 then (1 / 2 : ℂ) else 0 :=
    fun n ↦ by simpa [f] using htc n
  have hterm : (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (1 / 4 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) =
      fun n : ℕ ↦ if n = 0 then (1 / 3 : ℝ) else 0 := by
    ext n; cases n with
    | zero => rw [htc' 0]; norm_num
    | succ m => rw [htc' (m + 1)]; simp
  have h1 : HasSum (fun n : ℕ ↦ if n = 0 then (1 / 3 : ℝ) else 0) (1 / 3) :=
    hasSum_single 0 fun n hn ↦ by simp [hn]
  rw [← hterm] at h1
  have hnot : ¬ IsLambdaUpperConvexNonneg (1 / 4) (4 / 3) f := by
    intro hcv
    rw [isLambdaUpperConvexNonneg_iff_isLambdaUpperStarlikeNonneg] at hcv
    have heq : Set.EqOn (fun z ↦ z * deriv f z) (fun z : ℂ ↦ z + z ^ 2) (Metric.ball 0 1) :=
      fun z _ ↦ by dsimp only; rw [hdf' z]; ring
    exact not_lemma1_sufficiency_at_quarter.2.2.2 (isLambdaUpperStarlikeNonneg_congr hcv.2 heq)
  exact ⟨hv', h1.summable, by rw [h1.tsum_eq]; norm_num, hnot⟩

/-- Counterexample to linear convexity necessity at `lam = 9/10, α = 4/3`: the integrated
logarithmic power series lies in `IsLambdaUpperConvexNonneg (9 / 10) (4 / 3)`, yet the signed
coefficient series diverges. -/
theorem not_lemma2_necessity_at_nineTenths :
    let f : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (fun n : ℕ ↦
      if n = 0 then (0 : ℂ) else if n = 1 then 1 else
        (1 / (10 * (n : ℂ) ^ 2 * ((n : ℂ) - 1))))
    IsLambdaUpperConvexNonneg (9 / 10) (4 / 3) f ∧
      ¬ Summable (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) := by
  intro f
  let c : ℕ → ℂ := fun n ↦
    if n = 0 then (0 : ℂ) else if n = 1 then 1 else 1 / (10 * (n : ℂ) ^ 2 * ((n : ℂ) - 1))
  have hbd : ∀ n : ℕ, ‖c n‖ ≤ 1 := fun n ↦ by
    rcases n with _ | _ | m
    · simp [c]
    · simp [c]
    · dsimp [c]; rw [norm_div, norm_one]
      have hden : 1 ≤ ‖(10 : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * (((m + 2 : ℕ) : ℂ) - 1)‖ := by
        have h1 : (10 : ℂ) * ((m + 2 : ℕ) : ℂ) ^ 2 * (((m + 2 : ℕ) : ℂ) - 1) =
            ((10 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
        rw [h1, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
      exact div_le_one_of_le₀ hden (norm_nonneg _)
  obtain ⟨hnorm, htc⟩ := ofScalarsSum_isNormalizedAnalytic hbd (by simp [c]) (by simp [c])
  have hdiff := hnorm.differentiableOn
  have hd0 := hnorm.deriv_zero
  have hv : IsNonnegCoeffAnalytic f := by
    refine isNonnegCoeffAnalytic_iff.mpr ⟨hnorm, fun n hn ↦ ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [htc (m + 2)]; dsimp [c]
    have hreal : (1 : ℂ) / (10 * ((m + 2 : ℕ) : ℂ) ^ 2 * (((m + 2 : ℕ) : ℂ) - 1)) =
        ((1 / (10 * ((m : ℝ) + 2) ^ 2 * ((m : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
    rw [hreal]
    exact ⟨Complex.ofReal_im _, by rw [Complex.ofReal_re]; positivity⟩
  have heq : Set.EqOn (fun z ↦ z * deriv f z) logCounterexFun (Metric.ball 0 1) := by
    intro z hz
    have hs1 := hasSum_taylorCoeffZero_mul_pow hv.mul_deriv.isNormalizedAnalytic.differentiableOn hz
    have hs2 := hasSum_taylorCoeffZero_mul_pow
      isNonnegCoeffAnalytic_logCounterexFun.isNormalizedAnalytic.differentiableOn hz
    have hs_eq : (fun n : ℕ ↦ taylorCoeffZero (fun w ↦ w * deriv f w) n * z ^ n) =
        fun n : ℕ ↦ taylorCoeffZero logCounterexFun n * z ^ n := by
      ext n; congr 1
      rcases n with _ | _ | m
      · simp [taylorCoeffZero_zero,
          isNonnegCoeffAnalytic_logCounterexFun.isNormalizedAnalytic.map_zero]
      · rw [taylorCoeffZero_mul_deriv hdiff 1, taylorCoeffZero_one, hd0, taylorCoeffZero_one,
          isNonnegCoeffAnalytic_logCounterexFun.isNormalizedAnalytic.deriv_zero,
          Nat.cast_one, mul_one]
      · rw [taylorCoeffZero_mul_deriv hdiff (m + 2), htc (m + 2),
          taylorCoeffZero_logCounterexFun m]; dsimp [c]
        have hm1 : (m : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
        have hm2 : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
        have hsub : ((m + 2 : ℕ) : ℂ) - 1 = (m : ℂ) + 1 := by push_cast; ring
        rw [hsub]; push_cast; field_simp [hm1, hm2]
    rw [hs_eq] at hs1; exact hs1.unique hs2
  have hcv : IsLambdaUpperConvexNonneg (9 / 10) (4 / 3) f := by
    rw [isLambdaUpperConvexNonneg_iff_isLambdaUpperStarlikeNonneg]
    exact ⟨hv, isLambdaUpperStarlikeNonneg_congr isLambdaUpperStarlikeNonneg_logCounterexFun
      heq.symm⟩
  have hnsum : ¬ Summable (fun n : ℕ ↦
      (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
        (taylorCoeffZero f (n + 2)).re) := by
    have hterm : (fun n : ℕ ↦
        (n + 2 : ℝ) * ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
          (taylorCoeffZero f (n + 2)).re) =
        fun n : ℕ ↦
          ((n + 2 : ℝ) - (1 + (n + 1 : ℝ) * (9 / 10 : ℝ)) * (4 / 3 : ℝ)) *
            (taylorCoeffZero logCounterexFun (n + 2)).re := by
      ext n
      rw [htc (n + 2), taylorCoeffZero_logCounterexFun n]; dsimp [c]
      have h1 : (1 : ℂ) / (10 * ((n + 2 : ℕ) : ℂ) ^ 2 * (((n + 2 : ℕ) : ℂ) - 1)) =
          ((1 / (10 * ((n : ℝ) + 2) ^ 2 * ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
      have h2 : (1 : ℂ) / (10 * ((n + 1 : ℕ) : ℂ) * ((n + 2 : ℕ) : ℂ)) =
          ((1 / (10 * ((n : ℝ) + 1) * ((n : ℝ) + 2)) : ℝ) : ℂ) := by push_cast; ring
      rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hn1, hn2]
    rw [hterm]; exact not_lemma1_necessity_at_nineTenths.2
  exact ⟨hcv, hnsum⟩

/-! ### 4. Lemma 4 (`chp2lem4eqn1`, `main.tex:303–309`) -/

private lemma continuous_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun θ : ℝ ↦ ∑ i ∈ s, f i θ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma intervalIntegral_finset_sum_c {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℂ}
    {a b : ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    ∫ θ in a..b, ∑ i ∈ s, f i θ = ∑ i ∈ s, ∫ θ in a..b, f i θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    have hc1 : Continuous (f i) := hf i (Finset.mem_insert_self i s)
    have hc2 : Continuous (fun θ ↦ ∑ j ∈ s, f j θ) :=
      continuous_finset_sum_c s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private lemma intervalIntegral_circleMap_one_zpow_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ ^ m = 0 := by
  have heq : (fun θ : ℝ ↦ circleMap 0 1 θ ^ m) =
      fun θ : ℝ ↦ Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
    ext θ; rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_int_mul]; congr 1; ring
  rw [heq]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * π),
      HasDerivAt (fun t : ℝ ↦ ((m : ℂ) * I)⁻¹ * Complex.exp ((m : ℂ) * (t : ℂ) * I))
        (Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := fun θ _ ↦ by
    have hmI : (m : ℂ) * I ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hm) I_ne_zero
    have h1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * (t : ℂ) * I) ((m : ℂ) * I) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt.const_mul (m : ℂ)).mul_const I
    refine ((Complex.hasDerivAt_exp _).comp θ h1).const_mul ((m : ℂ) * I)⁻¹ |>.congr_deriv ?_
    field_simp [hmI]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  have hexp : Complex.exp ((m : ℂ) * (2 * π * I)) = 1 := Complex.exp_int_mul_two_pi_mul_I m
  rw [show (m : ℂ) * ((2 * π : ℝ) : ℂ) * I = (m : ℂ) * (2 * π * I) by push_cast; ring, hexp]
  simp

private lemma intervalIntegral_norm_finsetSum_circleMap_sq (c : ℕ → ℂ) (M : ℕ) (r : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π, ‖∑ k ∈ Finset.range M, c k * circleMap 0 r θ ^ k‖ ^ 2 =
      2 * π * ∑ k ∈ Finset.range M, ‖c k‖ ^ 2 * r ^ (2 * k) := by
  have heq : (fun θ : ℝ ↦ ‖∑ k ∈ Finset.range M, c k * circleMap 0 r θ ^ k‖ ^ 2) =
      fun θ : ℝ ↦
        (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
          c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k) *
            circleMap 0 1 θ ^ ((j : ℤ) - k)).re := by
    ext θ
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),
      Complex.normSq_eq_conj_mul_self, map_sum, Finset.sum_mul]
    congr 1; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcm : circleMap 0 r θ = (r : ℂ) * circleMap 0 1 θ := by simp [circleMap_zero]
    have hconj : starRingEnd ℂ (circleMap 0 1 θ) = (circleMap 0 1 θ)⁻¹ := by
      rw [circleMap_zero, Complex.ofReal_one, one_mul, ← Complex.exp_conj]; simp [Complex.exp_neg]
    have hz : circleMap 0 1 θ ≠ 0 := circleMap_ne_center one_ne_zero
    simp only [hcm, mul_pow, map_mul, map_pow, Complex.conj_ofReal, hconj, inv_pow]
    calc starRingEnd ℂ (c j) * ((r : ℂ) ^ j * (circleMap 0 1 θ ^ j)⁻¹) *
          (c k * ((r : ℂ) ^ k * circleMap 0 1 θ ^ k))
        = c k * starRingEnd ℂ (c j) * ((r : ℂ) ^ k * (r : ℂ) ^ j) *
            (circleMap 0 1 θ ^ k * (circleMap 0 1 θ ^ j)⁻¹) := by ring
      _ = c k * starRingEnd ℂ (c j) * (r : ℂ) ^ (k + j) *
            circleMap 0 1 θ ^ ((k : ℤ) - j) := by
          rw [← pow_add, zpow_sub₀ hz, zpow_natCast, zpow_natCast, div_eq_mul_inv]
  rw [heq]
  have hcont_c : ∀ j k : ℕ, Continuous
      (fun θ : ℝ ↦ c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k) *
        circleMap 0 1 θ ^ ((j : ℤ) - k)) := fun j k ↦
    continuous_const.mul (Continuous.zpow₀ (continuous_circleMap 0 1) _
      fun _ ↦ Or.inl (circleMap_ne_center one_ne_zero))
  have hint_sum : IntervalIntegrable (fun θ : ℝ ↦
      ∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
        c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k) *
          circleMap 0 1 θ ^ ((j : ℤ) - k)) volume 0 (2 * π) :=
    (continuous_finset_sum_c _ fun j _ ↦
      continuous_finset_sum_c _ fun k _ ↦ hcont_c j k).intervalIntegrable _ _
  change (∫ θ in (0 : ℝ)..2 * π, Complex.reCLM
    (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
      c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k) *
        circleMap 0 1 θ ^ ((j : ℤ) - k))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hint_sum, Complex.reCLM_apply,
    intervalIntegral_finset_sum_c _ fun j _ ↦
      continuous_finset_sum_c _ fun k _ ↦ hcont_c j k]
  simp_rw [intervalIntegral_finset_sum_c _ fun k _ ↦ hcont_c _ k,
    intervalIntegral.integral_const_mul]
  have hterm : ∀ j k : ℕ,
      (∫ θ in (0 : ℝ)..2 * π, circleMap 0 1 θ ^ ((j : ℤ) - k)) =
        if j = k then ((2 * π : ℝ) : ℂ) else 0 := fun j k ↦ by
    split_ifs with hjk
    · subst hjk; simp [sub_self]
    · exact intervalIntegral_circleMap_one_zpow_eq_zero (sub_ne_zero.mpr (by exact_mod_cast hjk))
  simp_rw [hterm]
  have hsum_c : (∑ j ∈ Finset.range M, ∑ k ∈ Finset.range M,
      c j * starRingEnd ℂ (c k) * (r : ℂ) ^ (j + k) *
        (if j = k then ((2 * π : ℝ) : ℂ) else 0)) =
      ((2 * π : ℝ) : ℂ) * ∑ k ∈ Finset.range M, (((‖c k‖ ^ 2 * r ^ (2 * k) : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj.symm]) (fun hnj ↦ absurd hj hnj)]
    simp only [↓reduceIte]
    have hnorm : c j * starRingEnd ℂ (c j) = ((‖c j‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
    rw [show j + j = 2 * j by omega]
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, ← hnorm]; ring
  rw [hsum_c, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma intervalIntegral_norm_const_add_Ico_circleMap_sq (c₀ : ℂ) (b : ℕ → ℂ) (M : ℕ)
    (r : ℝ) :
    ∫ θ in (0 : ℝ)..2 * π,
        ‖c₀ + ∑ k ∈ Finset.Ico 1 M, b k * circleMap 0 r θ ^ k‖ ^ 2 =
      2 * π * (‖c₀‖ ^ 2 + ∑ k ∈ Finset.Ico 1 M, ‖b k‖ ^ 2 * r ^ (2 * k)) := by
  let c : ℕ → ℂ := fun k ↦ if k = 0 then c₀ else b k
  cases M with
  | zero => simp
  | succ N =>
    have hr_ins : Finset.range (N + 1) = insert 0 (Finset.Ico 1 (N + 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    have hk0 : ∀ k ∈ Finset.Ico 1 (N + 1), (if k = 0 then c₀ else b k) = b k := fun k hk ↦ by
      have := (Finset.mem_Ico.mp hk).1; simp [show k ≠ 0 by omega]
    have heq : ∀ θ : ℝ, c₀ + ∑ k ∈ Finset.Ico 1 (N + 1), b k * circleMap 0 r θ ^ k =
        ∑ k ∈ Finset.range (N + 1), c k * circleMap 0 r θ ^ k := fun θ ↦ by
      rw [hr_ins, Finset.sum_insert (by simp)]
      simp only [c, ↓reduceIte, pow_zero, mul_one]
      congr 1; exact Finset.sum_congr rfl fun k hk ↦ by rw [hk0 k hk]
    simp_rw [heq]
    rw [intervalIntegral_norm_finsetSum_circleMap_sq c (N + 1) r, hr_ins,
      Finset.sum_insert (by simp)]
    simp only [c, ↓reduceIte, mul_zero, pow_zero, mul_one]
    congr 2; exact Finset.sum_congr rfl fun k hk ↦ by rw [hk0 k hk]

private lemma intervalIntegral_norm_sq_le_of_orthogonal {f g : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : Continuous f) (hg : Continuous g)
    (hcross : ∫ θ in a..b, (f θ - g θ) * starRingEnd ℂ (g θ) = 0) :
    ∫ θ in a..b, ‖g θ‖ ^ 2 ≤ ∫ θ in a..b, ‖f θ‖ ^ 2 := by
  have hq : IntervalIntegrable (fun θ : ℝ ↦ ‖g θ‖ ^ 2) volume a b :=
    (hg.norm.pow 2).intervalIntegrable a b
  have hf2 : IntervalIntegrable (fun θ : ℝ ↦ ‖f θ‖ ^ 2) volume a b :=
    (hf.norm.pow 2).intervalIntegrable a b
  have hc : IntervalIntegrable (fun θ : ℝ ↦ (f θ - g θ) * starRingEnd ℂ (g θ)) volume a b :=
    ((hf.sub hg).mul (Complex.continuous_conj.comp hg)).intervalIntegrable a b
  have hre : IntervalIntegrable
      (fun θ : ℝ ↦ 2 * ((f θ - g θ) * starRingEnd ℂ (g θ)).re) volume a b :=
    (continuous_const.mul (Complex.continuous_re.comp
      ((hf.sub hg).mul (Complex.continuous_conj.comp hg)))).intervalIntegrable a b
  have hcross_re : ∫ θ in a..b, 2 * ((f θ - g θ) * starRingEnd ℂ (g θ)).re = 0 := by
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm hc
    simp only [Complex.reCLM_apply, hcross, zero_re] at hre_int
    rw [intervalIntegral.integral_const_mul, hre_int, mul_zero]
  have hmono := intervalIntegral.integral_mono_on hab (hq.add hre) hf2 fun θ _ ↦ by
    have hsq : ‖g θ + (f θ - g θ)‖ ^ 2 = ‖g θ‖ ^ 2 + ‖f θ - g θ‖ ^ 2 +
        2 * ((f θ - g θ) * starRingEnd ℂ (g θ)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_add]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    rw [add_sub_cancel] at hsq
    linarith [sq_nonneg ‖f θ - g θ‖]
  rwa [intervalIntegral.integral_add hq hre, hcross_re, add_zero] at hmono

/-- Dixit–Pal sharp coefficient bound for `IsDixitPalClass τ A B f` with `-1 ≤ B ≤ A ≤ 1` and
`2 ≤ n`. -/
theorem norm_taylorCoeffZero_le_of_isDixitPalClass {τ : ℂ} {A B : ℝ} (hB1 : -1 ≤ B)
    (hBA : B ≤ A) (hA1 : A ≤ 1) {f : ℂ → ℂ} (hf : IsDixitPalClass τ A B f)
    {n : ℕ} (hn : 2 ≤ n) :
    ‖taylorCoeffZero f n‖ ≤ (A - B) * ‖τ‖ / (n : ℝ) := by
  have hfn : IsNormalizedAnalytic f := (isDixitPalClass_iff.mp hf).1
  let g : ℂ → ℂ := fun z ↦ deriv f z - 1
  have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) :=
    (hfn.differentiableOn.deriv isOpen_ball).sub (differentiableOn_const 1)
  have hg0 : g 0 = 0 := by simp [g, hfn.deriv_zero]
  let b : ℕ → ℂ := fun k ↦ taylorCoeffZero g k
  have hb0 : b 0 = 0 := by simp [b, taylorCoeffZero_zero, hg0]
  have hb_succ : ∀ k : ℕ, b (k + 1) = ((k + 2 : ℕ) : ℂ) * taylorCoeffZero f (k + 2) := by
    intro k
    have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
        HasSum (fun j : ℕ ↦ (if j = 0 then (0 : ℂ) else
          ((j + 1 : ℕ) : ℂ) * taylorCoeffZero f (j + 1)) * z ^ j) (g z) := fun z hz ↦ by
      rw [← hasSum_nat_add_iff' 1]
      simpa [g, Nat.add_assoc] using hasSum_taylorCoeffZero_deriv_sub_one hfn hz
    simpa [Nat.add_assoc] using taylorCoeffZero_eq_of_hasSum_on_ball hsum (k + 1)
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  have hbm_eq : b m = (n : ℂ) * taylorCoeffZero f n := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have hk2 : k + 2 = n := by omega
    rw [hk, hb_succ k, hk2]
  let W : ℂ := ((A - B : ℝ) : ℂ) * τ
  let ω : ℂ → ℂ := fun z ↦ g z / (W - (B : ℂ) * g z)
  have hdiv := (isDixitPalClass_iff_norm_div_lt.mp hf).2
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) := fun z hz ↦
    (hg_diff z hz).div ((differentiableAt_const W).differentiableWithinAt.sub
      ((differentiableAt_const (B : ℂ)).differentiableWithinAt.mul (hg_diff z hz)))
      (hdiv z hz).1
  let P : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Ico 1 m, b k * z ^ k
  let Q : ℂ → ℂ := fun z ↦ ∑ k ∈ Finset.Ico 1 (m + 1), b k * z ^ k
  let H : ℂ → ℂ := fun z ↦ (W - (B : ℂ) * P z) * ω z
  obtain ⟨hdiff_m, hrem_m⟩ := differentiableOn_tail_ofScalars hg_diff m
  obtain ⟨hdiff_m1, hrem_m1⟩ := differentiableOn_tail_ofScalars hg_diff (m + 1)
  let Rtilde : ℂ → ℂ := fun z ↦
    FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun j : ℕ ↦ b (m + 1 + j)) z +
      (B : ℂ) * (FormalMultilinearSeries.ofScalarsSum (E := ℂ) (fun j : ℕ ↦ b (m + j)) z *
        dslope ω 0 z)
  have hRtilde_diff : DifferentiableOn ℂ Rtilde (Metric.ball 0 1) :=
    hdiff_m1.add ((differentiableOn_const _).mul (hdiff_m.mul
      ((differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hω_diff)))
  have hR_eq : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z - Q z = z ^ (m + 1) * Rtilde z := by
    intro z hz
    have hden : W - (B : ℂ) * g z ≠ 0 := (hdiv z hz).1
    have hω_id : W * ω z = g z + (B : ℂ) * g z * ω z := by
      dsimp [ω]
      have h1 : (W - (B : ℂ) * g z) * (W * (g z / (W - (B : ℂ) * g z))) =
          (W - (B : ℂ) * g z) * (g z + (B : ℂ) * g z * (g z / (W - (B : ℂ) * g z))) := by
        calc (W - (B : ℂ) * g z) * (W * (g z / (W - (B : ℂ) * g z)))
            = W * ((W - (B : ℂ) * g z) * (g z / (W - (B : ℂ) * g z))) := by ring
          _ = W * g z := by rw [mul_div_cancel₀ _ hden]
          _ = (W - (B : ℂ) * g z) * g z + (B : ℂ) * g z * g z := by ring
          _ = (W - (B : ℂ) * g z) * g z + (B : ℂ) * g z *
                ((W - (B : ℂ) * g z) * (g z / (W - (B : ℂ) * g z))) := by
                rw [mul_div_cancel₀ _ hden]
          _ = (W - (B : ℂ) * g z) *
                (g z + (B : ℂ) * g z * (g z / (W - (B : ℂ) * g z))) := by ring
      exact mul_left_cancel₀ hden h1
    have hrange : ∀ M : ℕ, ∑ k ∈ Finset.range M, b k * z ^ k =
        ∑ k ∈ Finset.Ico 1 M, b k * z ^ k := fun M ↦ by
      cases M with
      | zero => simp
      | succ k =>
        have hr : Finset.range (k + 1) = insert 0 (Finset.Ico 1 (k + 1)) := by
          ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hr, Finset.sum_insert (by simp), hb0, zero_mul, zero_add]
    have hω_z : ω z = z * dslope ω 0 z := by
      have h := sub_smul_dslope ω 0 z
      have hω0 : ω 0 = 0 := by simp [ω, hg0]
      rw [sub_zero, smul_eq_mul, hω0, sub_zero] at h; exact h.symm
    have h1 := hrem_m z hz; rw [hrange m] at h1
    have h2 := hrem_m1 z hz; rw [hrange (m + 1)] at h2
    calc H z - Q z
        = (g z - Q z) + (B : ℂ) * (g z - P z) * ω z := by
          dsimp [H]; rw [sub_mul, hω_id]; ring
      _ = z ^ (m + 1) * Rtilde z := by
          rw [h1, h2, hω_z]; dsimp [Rtilde, b]; rw [pow_succ]; ring
  have hcircle_bound : ∀ {r : ℝ}, 0 < r → r < 1 →
      ‖b m‖ ^ 2 * r ^ (2 * m) ≤ (A - B) ^ 2 * ‖τ‖ ^ 2 := by
    intro r hr0 hr1
    have hsub : closure (Metric.ball (0 : ℂ) r) ⊆ Metric.ball 0 1 := by
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact fun z hz ↦ mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hz).trans_lt hr1)
    have hR_dc : DiffContOnCl ℂ Rtilde (Metric.ball 0 r) := (hRtilde_diff.mono hsub).diffContOnCl
    have hcross : ∫ θ in (0 : ℝ)..2 * π,
        (H (circleMap 0 r θ) - Q (circleMap 0 r θ)) *
          starRingEnd ℂ (Q (circleMap 0 r θ)) = 0 := by
      have heq_f : (fun θ : ℝ ↦ (H (circleMap 0 r θ) - Q (circleMap 0 r θ)) *
            starRingEnd ℂ (Q (circleMap 0 r θ))) =
          fun θ : ℝ ↦ ∑ k ∈ Finset.Ico 1 (m + 1),
            (starRingEnd ℂ (b k) * (r : ℂ) ^ (2 * k)) *
              (circleMap 0 r θ ^ ((m + 1 : ℤ) - (k : ℤ)) * Rtilde (circleMap 0 r θ)) := by
        ext θ
        have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
        rw [hR_eq _ hmem]; dsimp [Q]; rw [map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hcm_ne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr0.ne'
        have hconj : starRingEnd ℂ (circleMap 0 r θ) = (r : ℂ) ^ 2 * (circleMap 0 r θ)⁻¹ := by
          have hns : (r : ℂ) ^ 2 = starRingEnd ℂ (circleMap 0 r θ) * circleMap 0 r θ := by
            rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
              norm_circleMap_zero, abs_of_pos hr0]; push_cast; ring
          field_simp [hcm_ne]; exact hns.symm
        rw [map_mul, map_pow, hconj, mul_pow, inv_pow, ← pow_mul, Nat.mul_comm 2 k,
          zpow_sub₀ hcm_ne, ← Nat.cast_succ m, zpow_natCast, zpow_natCast]
        field_simp [hcm_ne]
      have hcont_prod : ∀ k ∈ Finset.Ico 1 (m + 1), Continuous (fun θ : ℝ ↦
          (starRingEnd ℂ (b k) * (r : ℂ) ^ (2 * k)) *
            (circleMap 0 r θ ^ ((m + 1 : ℤ) - (k : ℤ)) * Rtilde (circleMap 0 r θ))) :=
        fun k _ ↦ continuous_const.mul ((Continuous.zpow₀ (continuous_circleMap 0 r) _
          fun _ ↦ Or.inl (circleMap_ne_center hr0.ne')).mul
          (hR_dc.continuousOn_ball.comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
            rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_pos hr0]))
      rw [heq_f, intervalIntegral_finset_sum_c _ hcont_prod]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [intervalIntegral.integral_const_mul]
      have hpos : (0 : ℤ) < (m + 1 : ℤ) - (k : ℤ) := by
        have := (Finset.mem_Ico.mp hk).2; omega
      have hzero := hR_dc.intervalIntegral_circleMap_zpow_smul_eq_zero hr0 hpos
      simp only [smul_eq_mul] at hzero
      rw [hzero, mul_zero]
    have hcontH : Continuous (fun θ : ℝ ↦ H (circleMap 0 r θ)) :=
      ((continuousOn_const.sub (continuousOn_const.mul (by fun_prop))).mul
        hω_diff.continuousOn).comp_continuous (continuous_circleMap 0 r) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
    have hcontQ : Continuous (fun θ : ℝ ↦ Q (circleMap 0 r θ)) := by fun_prop
    have hle_HQ : ∫ θ in (0 : ℝ)..2 * π, ‖Q (circleMap 0 r θ)‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖H (circleMap 0 r θ)‖ ^ 2 :=
      intervalIntegral_norm_sq_le_of_orthogonal (by positivity) hcontH hcontQ hcross
    have hle_HW : ∫ θ in (0 : ℝ)..2 * π, ‖H (circleMap 0 r θ)‖ ^ 2 ≤
        ∫ θ in (0 : ℝ)..2 * π, ‖W - (B : ℂ) * P (circleMap 0 r θ)‖ ^ 2 := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((hcontH.norm.pow 2).intervalIntegrable _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun θ _ ↦ ?_
      have hmem : circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
      dsimp [H]; rw [norm_mul, mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) ((sq_le_one_iff_abs_le_one _).mpr
        (by rw [abs_of_nonneg (norm_nonneg _)]; exact (hdiv _ hmem).2.le))
    have hQ_eval : ∫ θ in (0 : ℝ)..2 * π, ‖Q (circleMap 0 r θ)‖ ^ 2 =
        2 * π * ∑ k ∈ Finset.Ico 1 (m + 1), ‖b k‖ ^ 2 * r ^ (2 * k) := by
      have h0 : (fun θ : ℝ ↦ ‖Q (circleMap 0 r θ)‖ ^ 2) =
          fun θ : ℝ ↦ ‖0 + Q (circleMap 0 r θ)‖ ^ 2 := funext fun _ ↦ by rw [zero_add]
      rw [h0, intervalIntegral_norm_const_add_Ico_circleMap_sq 0 b (m + 1) r,
        norm_zero, zero_pow two_ne_zero, zero_add]
    have hP_eval : ∫ θ in (0 : ℝ)..2 * π, ‖W - (B : ℂ) * P (circleMap 0 r θ)‖ ^ 2 =
        2 * π * ((A - B) ^ 2 * ‖τ‖ ^ 2 +
          B ^ 2 * ∑ k ∈ Finset.Ico 1 m, ‖b k‖ ^ 2 * r ^ (2 * k)) := by
      have heqP : (fun θ : ℝ ↦ ‖W - (B : ℂ) * P (circleMap 0 r θ)‖ ^ 2) =
          fun θ : ℝ ↦
            ‖W + ∑ k ∈ Finset.Ico 1 m, (-(B : ℂ) * b k) * circleMap 0 r θ ^ k‖ ^ 2 := by
        ext θ; congr 2; dsimp [P]
        rw [Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [heqP, intervalIntegral_norm_const_add_Ico_circleMap_sq W (fun k ↦ -(B : ℂ) * b k) m r]
      congr 1; dsimp [W]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hBA), mul_pow,
        Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun k _ ↦ by
        rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have hineq : ∑ k ∈ Finset.Ico 1 (m + 1), ‖b k‖ ^ 2 * r ^ (2 * k) ≤
        (A - B) ^ 2 * ‖τ‖ ^ 2 + B ^ 2 * ∑ k ∈ Finset.Ico 1 m, ‖b k‖ ^ 2 * r ^ (2 * k) := by
      have hfull := hle_HQ.trans hle_HW
      rw [hQ_eval, hP_eval] at hfull; exact le_of_mul_le_mul_left hfull (by positivity)
    rw [Finset.sum_Ico_succ_top hm1] at hineq
    have hB2 : B ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one B).mpr (abs_le.mpr ⟨hB1, hBA.trans hA1⟩)
    have hsum_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 m, ‖b k‖ ^ 2 * r ^ (2 * k) :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    nlinarith
  have hbm_sq : ‖b m‖ ^ 2 ≤ (A - B) ^ 2 * ‖τ‖ ^ 2 := by
    have hlim : Tendsto (fun r : ℝ ↦ ‖b m‖ ^ 2 * r ^ (2 * m)) (𝓝[<] 1) (𝓝 (‖b m‖ ^ 2)) := by
      have hc : Continuous (fun r : ℝ ↦ ‖b m‖ ^ 2 * r ^ (2 * m)) :=
        continuous_const.mul (continuous_pow (2 * m))
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr; exact hcircle_bound hr.1 hr.2
  have hbm_le : ‖b m‖ ≤ (A - B) * ‖τ‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hBA) (norm_nonneg _)), mul_pow]
    exact hbm_sq
  rw [hbm_eq, norm_mul, Complex.norm_natCast] at hbm_le
  exact (le_div_iff₀' (by positivity)).mpr hbm_le

/-- Sharpness of the Dixit–Pal coefficient bound: for `τ ≠ 0`, `-1 ≤ B < A ≤ 1`, and `2 ≤ n`,
there exists `f ∈ IsDixitPalClass τ A B` attaining `‖taylorCoeffZero f n‖ = (A - B) * ‖τ‖ / n`.
-/
theorem exists_isDixitPalClass_norm_taylorCoeffZero_eq {τ : ℂ} (hτ : τ ≠ 0) {A B : ℝ}
    (hB1 : -1 ≤ B) (hBA : B < A) (hA1 : A ≤ 1) {n : ℕ} (hn : 2 ≤ n) :
    ∃ f : ℂ → ℂ, IsDixitPalClass τ A B f ∧
      ‖taylorCoeffZero f n‖ = (A - B) * ‖τ‖ / (n : ℝ) := by
  let m : ℕ := n - 1
  have hm1 : 1 ≤ m := by omega
  let W : ℂ := ((A - B : ℝ) : ℂ) * τ
  let a : ℕ → ℂ := fun j ↦
    if j = 0 then 0 else if j = 1 then 1 else
      if (j - 1) % m = 0 then W * (-(B : ℂ)) ^ ((j - 1) / m - 1) / (j : ℂ) else 0
  let f : ℂ → ℂ := FormalMultilinearSeries.ofScalarsSum (E := ℂ) a
  have hB_abs : |B| ≤ 1 := abs_le.mpr ⟨hB1, hBA.le.trans hA1⟩
  have hbd : ∀ j : ℕ, ‖a j‖ ≤ max 1 ‖W‖ := fun j ↦ by
    dsimp [a]
    split_ifs with h0 h1 hmod
    · simp
    · simp
    · rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_real, Complex.norm_natCast]
      have hpow : |B| ^ ((j - 1) / m - 1) ≤ 1 := pow_le_one₀ (abs_nonneg B) hB_abs
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
      calc ‖W‖ * |B| ^ ((j - 1) / m - 1) / (j : ℝ)
          ≤ (‖W‖ * 1) / 1 := div_le_div₀ (mul_nonneg (norm_nonneg W) zero_le_one)
            (mul_le_mul_of_nonneg_left hpow (norm_nonneg _)) zero_lt_one hj1
        _ = ‖W‖ := by ring
        _ ≤ max 1 ‖W‖ := le_max_right _ _
    · simp [le_max_of_le_left zero_le_one]
  obtain ⟨hnorm, htc⟩ := ofScalarsSum_isNormalizedAnalytic hbd (by simp [a]) (by simp [a])
  have htc_n : ‖taylorCoeffZero f n‖ = (A - B) * ‖τ‖ / (n : ℝ) := by
    rw [htc n]; dsimp [a]
    rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_left_iff.mpr (fun hne ↦ absurd (by rw [show n - 1 = m by omega, Nat.mod_self]) hne),
      show n - 1 = m by omega, Nat.div_self hm1, Nat.sub_self, pow_zero, mul_one,
      norm_div, Complex.norm_natCast]
    dsimp [W]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hBA.le)]
  refine ⟨f, isDixitPalClass_iff.mpr ⟨hnorm, fun z hz ↦ ?_⟩, htc_n⟩
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hgeom_norm : ‖-(B : ℂ) * z ^ m‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, norm_pow]
    calc |B| * ‖z‖ ^ m ≤ 1 * ‖z‖ ^ m :=
          mul_le_mul_of_nonneg_right hB_abs (pow_nonneg (norm_nonneg z) m)
      _ = ‖z‖ ^ m := one_mul _
      _ ≤ ‖z‖ := pow_le_of_le_one (norm_nonneg z) hz1.le (by omega)
      _ < 1 := hz1
  have hgeom := (hasSum_geometric_of_norm_lt_one hgeom_norm).mul_left (W * z ^ m)
  let idx : ℕ → ℕ := fun k ↦ (k + 1) * m - 1
  have hidx_inj : Function.Injective idx := fun k₁ k₂ hk ↦ by
    dsimp [idx] at hk
    have h1 : 1 ≤ (k₁ + 1) * m := hm1.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos k₁))
    have h2 : 1 ≤ (k₂ + 1) * m := hm1.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos k₂))
    have hmul : (k₁ + 1) * m = (k₂ + 1) * m := by omega
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_right hm1 hmul)
  have hreidx : HasSum (fun j : ℕ ↦ ((j + 2 : ℕ) : ℂ) * a (j + 2) * z ^ (j + 1))
      (W * z ^ m * (1 - -(B : ℂ) * z ^ m)⁻¹) := by
    refine (hidx_inj.hasSum_iff fun j hj ↦ ?_).mp ?_
    · dsimp [a]
      split_ifs with hmod
      · exfalso; apply hj
        refine ⟨(j + 1) / m - 1, ?_⟩
        dsimp [idx]
        have hdvd : m ∣ j + 1 := Nat.dvd_of_mod_eq_zero (by simpa using hmod)
        have hpos : 1 ≤ (j + 1) / m := Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos j) hdvd) hm1
        have hmul : ((j + 1) / m) * m = j + 1 := Nat.div_mul_cancel hdvd
        rw [Nat.sub_add_cancel hpos, hmul]; omega
      · simp
    · refine hgeom.congr_fun fun k ↦ ?_
      have hk1 : 1 ≤ (k + 1) * m := hm1.trans (Nat.le_mul_of_pos_left m (Nat.succ_pos k))
      have ha_val : a (idx k + 2) =
          W * (-(B : ℂ)) ^ k / (((k + 1) * m + 1 : ℕ) : ℂ) := by
        have hsub1 : idx k + 2 = (k + 1) * m + 1 := by dsimp [idx]; omega
        have hne1 : (k + 1) * m + 1 ≠ 1 := Nat.ne_of_gt (Nat.succ_lt_succ hk1)
        rw [hsub1]; dsimp [a]
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne1),
          ite_eq_left_iff.mpr (fun h ↦ absurd (Nat.mul_mod_left (k + 1) m) h),
          Nat.mul_div_cancel _ hm1, Nat.add_sub_cancel]
      have hidx2 : ((idx k + 2 : ℕ) : ℂ) = (((k + 1) * m + 1 : ℕ) : ℂ) := by
        congr 1; dsimp [idx]; omega
      have hidx1 : idx k + 1 = (k + 1) * m := by dsimp [idx]; omega
      dsimp only [Function.comp_apply]
      rw [ha_val, hidx2, hidx1]
      have hne : (((k + 1) * m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [mul_pow, ← pow_mul, show m * k = k * m by ring]
      have hpow : z ^ (m + k * m) = z ^ ((k + 1) * m) := by congr 1; ring
      rw [← hpow]; field_simp [hne]; ring
  have hderiv_sub : deriv f z - 1 = W * z ^ m / (1 + (B : ℂ) * z ^ m) := by
    have hs := hasSum_taylorCoeffZero_deriv_sub_one hnorm hz
    simp_rw [htc] at hs
    rw [hs.unique hreidx, div_eq_mul_inv]; ring_nf
  have hden_ne : 1 + (B : ℂ) * z ^ m ≠ 0 := by
    intro h0
    have h1 : (B : ℂ) * z ^ m = -1 := eq_neg_of_add_eq_zero_right h0
    have hnorm1 : ‖-(B : ℂ) * z ^ m‖ = 1 := by
      rw [show -(B : ℂ) * z ^ m = -((B : ℂ) * z ^ m) by ring, h1, neg_neg, norm_one]
    linarith
  have hrhs_eq : W - (B : ℂ) * (deriv f z - 1) = W / (1 + (B : ℂ) * z ^ m) := by
    rw [hderiv_sub]; field_simp [hden_ne]; ring
  rw [← show W = ((A - B : ℝ) : ℂ) * τ from rfl, hrhs_eq, hderiv_sub, norm_div, norm_div,
    norm_mul]
  have hW_pos : 0 < ‖W‖ := norm_pos_iff.mpr (mul_ne_zero
    (ofReal_ne_zero.mpr (sub_ne_zero.mpr hBA.ne')) hτ)
  have hdiv_pos : 0 < ‖W‖ / ‖1 + (B : ℂ) * z ^ m‖ :=
    div_pos hW_pos (norm_pos_iff.mpr hden_ne)
  have hzm_lt : ‖z ^ m‖ < 1 := by
    rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg z) hz1.le (by omega)).trans_lt hz1
  calc ‖W‖ * ‖z ^ m‖ / ‖1 + (B : ℂ) * z ^ m‖
      = (‖W‖ / ‖1 + (B : ℂ) * z ^ m‖) * ‖z ^ m‖ := by ring
    _ < (‖W‖ / ‖1 + (B : ℂ) * z ^ m‖) * 1 := mul_lt_mul_of_pos_left hzm_lt hdiv_pos
    _ = ‖W‖ / ‖1 + (B : ℂ) * z ^ m‖ := mul_one _

end Papers.arxiv_2301_12927
