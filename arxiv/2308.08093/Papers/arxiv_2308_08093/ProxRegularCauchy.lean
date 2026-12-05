module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Guillermo Garrido, Emilio Vilches,
   "Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes",
   arXiv:2308.08093, https://arxiv.org/abs/2308.08093. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08093.SweepingLimitHelpers
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Prox-Regular Case: Explicit Cauchy Estimate

This module proves the explicit Cauchy estimate (`\eqref{xn-xm}`) for the catching-up iterates in
the uniformly prox-regular case of Section 4 of Juan Guillermo Garrido and Emilio Vilches,
*"Catching-up Algorithm with Approximate Projections for Moreau's Sweeping Processes"*
(`arXiv:2308.08093`), using only standard Lean axioms:

- `thm2_cauchy_estimate`: explicit squared-norm Cauchy estimate for `catchingUpCurve` under
  uniform `ρ`-prox-regularity and one-sided monotonicity of the perturbation `F`.
-/

namespace Papers.arxiv_2308_08093

open scoped ENNReal InnerProductSpace Pointwise
open Filter Metric Set Topology MeasureTheory PaperLib

public section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Pointwise inner-product and Gronwall helper lemmas -/

private lemma cauchy_inner_zeta_bound {fn fm xn_t xm_t xd_n xd_m vn vm bn bm : H}
    {kt α sn sm μn μm K₂ K₃ K₄ : ℝ}
    (hkt : 0 ≤ kt) (hα : 0 ≤ α) (hsn : 0 ≤ sn) (hsm : 0 ≤ sm)
    (hμn : 0 < μn) (hμm : 0 < μm)
    (hmono : ⟪fn - fm, xd_n - xd_m⟫_ℝ ≤ kt * ‖xd_n - xd_m‖ ^ 2)
    (hxd_n : ‖xn_t - xd_n‖ ≤ (K₃ + K₄) * μn + 3 * sn)
    (hxd_m : ‖xm_t - xd_m‖ ≤ (K₃ + K₄) * μm + 3 * sm)
    (hvd : ‖(vn - vm) - (xd_n - xd_m)‖ ≤ 3 * (sn + sm) + K₃ * (μn + μm))
    (hfn : ‖fn‖ ≤ α) (hfm : ‖fm‖ ≤ α)
    (hvn_b : ‖vn‖ ≤ 2 * sn + K₂) (hvm_b : ‖vm‖ ≤ 2 * sm + K₂)
    (hbn : ‖bn‖ ≤ 1) (hbm : ‖bm‖ ≤ 1) :
    ⟪(fn + (3 * sn / μn) • bn) - (fm + (3 * sm / μm) • bm), vn - vm⟫_ℝ ≤
      2 * kt * ‖xn_t - xm_t‖ ^ 2 +
        2 * kt * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 +
        2 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        6 * (sn / μn + sm / μm) * (sn + sm + K₂) := by
  have hsplit : ⟪(fn + (3 * sn / μn) • bn) - (fm + (3 * sm / μm) • bm), vn - vm⟫_ℝ =
      ⟪fn - fm, xd_n - xd_m⟫_ℝ +
      ⟪fn - fm, (vn - vm) - (xd_n - xd_m)⟫_ℝ +
      (3 * sn / μn) * ⟪bn, vn - vm⟫_ℝ +
      (3 * sm / μm) * ⟪bm, vm - vn⟫_ℝ := by
    have h1 : (fn + (3 * sn / μn) • bn) - (fm + (3 * sm / μm) • bm) =
        (fn - fm) + (3 * sn / μn) • bn - (3 * sm / μm) • bm := by abel
    rw [h1, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have h2 : ⟪fn - fm, vn - vm⟫_ℝ =
        ⟪fn - fm, xd_n - xd_m⟫_ℝ + ⟪fn - fm, (vn - vm) - (xd_n - xd_m)⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have h3 : -((3 * sm / μm) * ⟪bm, vn - vm⟫_ℝ) = (3 * sm / μm) * ⟪bm, vm - vn⟫_ℝ := by
      rw [← mul_neg, ← inner_neg_right, neg_sub]
    rw [h2]; linarith
  rw [hsplit]
  have hxd_diff : ‖xd_n - xd_m‖ ≤ ‖xn_t - xm_t‖ + (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) := by
    have heq : xd_n - xd_m = (xn_t - xm_t) + ((xd_n - xn_t) + (xm_t - xd_m)) := by abel
    rw [heq]
    have h1 : ‖xd_n - xn_t‖ ≤ (K₃ + K₄) * μn + 3 * sn := by rw [norm_sub_rev]; exact hxd_n
    calc ‖(xn_t - xm_t) + ((xd_n - xn_t) + (xm_t - xd_m))‖
        ≤ ‖xn_t - xm_t‖ + ‖(xd_n - xn_t) + (xm_t - xd_m)‖ := norm_add_le _ _
      _ ≤ ‖xn_t - xm_t‖ + (‖xd_n - xn_t‖ + ‖xm_t - xd_m‖) :=
          add_le_add le_rfl (norm_add_le _ _)
      _ ≤ ‖xn_t - xm_t‖ + (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) := by linarith
  have hxd_sq : ‖xd_n - xd_m‖ ^ 2 ≤
      2 * ‖xn_t - xm_t‖ ^ 2 + 2 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 := by
    have h1 : ‖xd_n - xd_m‖ ^ 2 ≤
        (‖xn_t - xm_t‖ + (3 * (sn + sm) + (K₃ + K₄) * (μn + μm))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hxd_diff 2
    have h2 : (‖xn_t - xm_t‖ + (3 * (sn + sm) + (K₃ + K₄) * (μn + μm))) ^ 2 ≤
        2 * ‖xn_t - xm_t‖ ^ 2 + 2 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 := by
      nlinarith [sq_nonneg (‖xn_t - xm_t‖ - (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)))]
    exact h1.trans h2
  have hkt_mono : kt * ‖xd_n - xd_m‖ ^ 2 ≤
      2 * kt * ‖xn_t - xm_t‖ ^ 2 +
        2 * kt * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hxd_sq hkt
    linarith
  have hf_diff : ‖fn - fm‖ ≤ 2 * α := by
    calc ‖fn - fm‖ ≤ ‖fn‖ + ‖fm‖ := norm_sub_le _ _
      _ ≤ 2 * α := by linarith
  have hf_err : ⟪fn - fm, (vn - vm) - (xd_n - xd_m)⟫_ℝ ≤
      2 * α * (3 * (sn + sm) + K₃ * (μn + μm)) :=
    (real_inner_le_norm _ _).trans (mul_le_mul hf_diff hvd (norm_nonneg _) (by positivity))
  have hv_abs : ‖vn - vm‖ ≤ 2 * (sn + sm + K₂) := by
    calc ‖vn - vm‖ ≤ ‖vn‖ + ‖vm‖ := norm_sub_le _ _
      _ ≤ 2 * (sn + sm + K₂) := by linarith
  have hbn_term : (3 * sn / μn) * ⟪bn, vn - vm⟫_ℝ ≤ (3 * sn / μn) * (2 * (sn + sm + K₂)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ⟪bn, vn - vm⟫_ℝ ≤ ‖bn‖ * ‖vn - vm‖ := real_inner_le_norm _ _
      _ ≤ 1 * (2 * (sn + sm + K₂)) := mul_le_mul hbn hv_abs (norm_nonneg _) zero_le_one
      _ = 2 * (sn + sm + K₂) := one_mul _
  have hbm_term : (3 * sm / μm) * ⟪bm, vm - vn⟫_ℝ ≤ (3 * sm / μm) * (2 * (sn + sm + K₂)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ⟪bm, vm - vn⟫_ℝ ≤ ‖bm‖ * ‖vm - vn‖ := real_inner_le_norm _ _
      _ = ‖bm‖ * ‖vn - vm‖ := by rw [norm_sub_rev]
      _ ≤ 1 * (2 * (sn + sm + K₂)) := mul_le_mul hbm hv_abs (norm_nonneg _) zero_le_one
      _ = 2 * (sn + sm + K₂) := one_mul _
  have hbm_sum : (3 * sn / μn) * (2 * (sn + sm + K₂)) + (3 * sm / μm) * (2 * (sn + sm + K₂)) =
      6 * (sn / μn + sm / μm) * (sn + sm + K₂) := by ring
  linarith

private lemma cauchy_deriv_sq_bound {dxn dxm xn_t xm_t vn vm ζn ζm : H}
    {digamma ρ L_C kt α K₂ K₃ K₄ K₆ sn sm μn μm : ℝ}
    (hdig : 0 ≤ digamma) (hρ : 0 < ρ) (hK₆ : 0 ≤ K₆)
    (hdn : ‖dxn‖ ≤ K₆) (hdm : ‖dxm‖ ≤ K₆)
    (hdiff_xv : ‖(xn_t - xm_t) - (vn - vm)‖ ≤ K₄ * (μn + μm) + 4 * (sn + sm))
    (hterm_n : ⟪dxn - ζn, vn - vm⟫_ℝ ≤ digamma * ((2 / ρ) * ‖vn - vm‖ ^ 2 + L_C * (μn + μm)))
    (hterm_m : ⟪ζm - dxm, vn - vm⟫_ℝ ≤ digamma * ((2 / ρ) * ‖vn - vm‖ ^ 2 + L_C * (μn + μm)))
    (hζ : ⟪ζn - ζm, vn - vm⟫_ℝ ≤
      2 * kt * ‖xn_t - xm_t‖ ^ 2 +
        2 * kt * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 +
        2 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        6 * (sn / μn + sm / μm) * (sn + sm + K₂)) :
    2 * ⟪dxn - dxm, xn_t - xm_t⟫_ℝ ≤
      (4 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) +
        4 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        4 * digamma * L_C * (μn + μm) +
        12 * (sn / μn + sm / μm) * (sn + sm + K₂) +
        (16 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 +
        kt * (4 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2)) +
      (16 * digamma / ρ + 4 * kt) * ‖xn_t - xm_t‖ ^ 2 := by
  have hbound1 : ⟪dxn - dxm, xn_t - xm_t⟫_ℝ ≤
      2 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) + ⟪dxn - dxm, vn - vm⟫_ℝ := by
    have hsplit : ⟪dxn - dxm, xn_t - xm_t⟫_ℝ =
        ⟪dxn - dxm, (xn_t - xm_t) - (vn - vm)⟫_ℝ + ⟪dxn - dxm, vn - vm⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    rw [hsplit]
    have hd_norm : ‖dxn - dxm‖ ≤ 2 * K₆ := by
      calc ‖dxn - dxm‖ ≤ ‖dxn‖ + ‖dxm‖ := norm_sub_le _ _
        _ ≤ 2 * K₆ := by linarith
    have hcs : ⟪dxn - dxm, (xn_t - xm_t) - (vn - vm)⟫_ℝ ≤
        2 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) :=
      (real_inner_le_norm _ _).trans (mul_le_mul hd_norm hdiff_xv (norm_nonneg _) (by positivity))
    linarith
  have hv_diff : ‖vn - vm‖ ≤ ‖xn_t - xm_t‖ + (4 * (sn + sm) + K₄ * (μn + μm)) := by
    have heq : vn - vm = (xn_t - xm_t) - ((xn_t - xm_t) - (vn - vm)) := by abel
    rw [heq]
    calc ‖(xn_t - xm_t) - ((xn_t - xm_t) - (vn - vm))‖
        ≤ ‖xn_t - xm_t‖ + ‖(xn_t - xm_t) - (vn - vm)‖ := norm_sub_le _ _
      _ ≤ ‖xn_t - xm_t‖ + (4 * (sn + sm) + K₄ * (μn + μm)) := by linarith
  have hv_sq : ‖vn - vm‖ ^ 2 ≤
      2 * ‖xn_t - xm_t‖ ^ 2 + 2 * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 := by
    have h1 : ‖vn - vm‖ ^ 2 ≤ (‖xn_t - xm_t‖ + (4 * (sn + sm) + K₄ * (μn + μm))) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hv_diff 2
    have h2 : (‖xn_t - xm_t‖ + (4 * (sn + sm) + K₄ * (μn + μm))) ^ 2 ≤
        2 * ‖xn_t - xm_t‖ ^ 2 + 2 * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 := by
      nlinarith [sq_nonneg (‖xn_t - xm_t‖ - (4 * (sn + sm) + K₄ * (μn + μm)))]
    exact h1.trans h2
  have hv_split : ⟪dxn - dxm, vn - vm⟫_ℝ =
      ⟪dxn - ζn, vn - vm⟫_ℝ + ⟪ζn - ζm, vn - vm⟫_ℝ + ⟪ζm - dxm, vn - vm⟫_ℝ := by
    rw [← inner_add_left, ← inner_add_left]; congr 1; abel
  have h4dig_le : (4 * digamma / ρ) * ‖vn - vm‖ ^ 2 ≤
      (8 * digamma / ρ) * ‖xn_t - xm_t‖ ^ 2 +
        (8 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hv_sq (show 0 ≤ 4 * digamma / ρ by positivity)
    exact hmul.trans_eq (by ring)
  have hsum_nm : digamma * ((2 / ρ) * ‖vn - vm‖ ^ 2 + L_C * (μn + μm)) +
      digamma * ((2 / ρ) * ‖vn - vm‖ ^ 2 + L_C * (μn + μm)) =
      (4 * digamma / ρ) * ‖vn - vm‖ ^ 2 + 2 * digamma * L_C * (μn + μm) := by ring
  have hrhs_eq :
      (4 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) +
        4 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        4 * digamma * L_C * (μn + μm) +
        12 * (sn / μn + sm / μm) * (sn + sm + K₂) +
        (16 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 +
        kt * (4 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2)) +
      (16 * digamma / ρ + 4 * kt) * ‖xn_t - xm_t‖ ^ 2 =
      2 * (2 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) +
        2 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        2 * digamma * L_C * (μn + μm) +
        6 * (sn / μn + sm / μm) * (sn + sm + K₂) +
        (8 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 +
        2 * kt * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 +
        (8 * digamma / ρ) * ‖xn_t - xm_t‖ ^ 2 +
        2 * kt * ‖xn_t - xm_t‖ ^ 2) := by ring
  rw [hrhs_eq]
  linarith

private lemma cauchy_gronwall_integral_bound {T t : ℝ} {ε_g γ_g : ℝ → ℝ}
    (hT : 0 ≤ T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    (hεg_int : IntervalIntegrable ε_g volume 0 T) (hγg_int : IntervalIntegrable γ_g volume 0 T)
    (hεg_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ ε_g s)
    (hγg_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ γ_g s) :
    ∫ s in (0 : ℝ)..t, ε_g s * Real.exp (∫ τ in s..t, γ_g τ) ≤
      (∫ s in (0 : ℝ)..T, ε_g s) * Real.exp (∫ τ in (0 : ℝ)..T, γ_g τ) := by
  have hsub_t : Set.uIcc (0 : ℝ) t ⊆ Set.uIcc (0 : ℝ) T := by
    rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hT]; exact Set.Icc_subset_Icc_right ht.2
  have hcont_exp : ContinuousOn (fun s ↦ Real.exp (∫ τ in s..t, γ_g τ)) (Set.uIcc 0 t) := by
    have hγg_on_t : IntegrableOn γ_g (Set.uIcc 0 t) volume := by
      rw [Set.uIcc_of_le ht.1]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp (hγg_int.mono_set hsub_t)
    exact (intervalIntegral.continuousOn_primitive_interval_left hγg_on_t).rexp
  have hstep1 : ∫ s in (0 : ℝ)..t, ε_g s * Real.exp (∫ τ in s..t, γ_g τ) ≤
      ∫ s in (0 : ℝ)..t, ε_g s * Real.exp (∫ τ in (0 : ℝ)..T, γ_g τ) := by
    refine intervalIntegral.integral_mono_on ht.1 ((hεg_int.mono_set hsub_t).mul_continuousOn
      hcont_exp) ((hεg_int.mono_set hsub_t).mul_const _) fun s hs ↦ ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (hεg_nn s ⟨hs.1, hs.2.trans ht.2⟩)
    have hsub_s : Set.uIcc (0 : ℝ) s ⊆ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hs.1, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_right (hs.2.trans ht.2)
    have hsub_st : Set.uIcc s t ⊆ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le hs.2, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc hs.1 ht.2
    have hsub_tT : Set.uIcc t T ⊆ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_left ht.1
    have h1 : 0 ≤ ∫ τ in (0 : ℝ)..s, γ_g τ :=
      intervalIntegral.integral_nonneg hs.1 fun τ hτ ↦ hγg_nn τ ⟨hτ.1, hτ.2.trans (hs.2.trans ht.2)⟩
    have h2 : 0 ≤ ∫ τ in t..T, γ_g τ :=
      intervalIntegral.integral_nonneg ht.2 fun τ hτ ↦ hγg_nn τ ⟨ht.1.trans hτ.1, hτ.2⟩
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hγg_int.mono_set hsub_s) (hγg_int.mono_set hsub_st)
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hγg_int.mono_set hsub_t) (hγg_int.mono_set hsub_tT)
    linarith
  have hstep2 : ∫ s in (0 : ℝ)..t, ε_g s ≤ ∫ s in (0 : ℝ)..T, ε_g s := by
    have hsub_tT : Set.uIcc t T ⊆ Set.uIcc (0 : ℝ) T := by
      rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hT]
      exact Set.Icc_subset_Icc_left ht.1
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hεg_int.mono_set hsub_t) (hεg_int.mono_set hsub_tT)
    have hnn : 0 ≤ ∫ s in t..T, ε_g s :=
      intervalIntegral.integral_nonneg ht.2 fun s hs ↦ hεg_nn s ⟨ht.1.trans hs.1, hs.2⟩
    linarith
  rw [intervalIntegral.integral_mul_const] at hstep1
  exact hstep1.trans (mul_le_mul_of_nonneg_right hstep2 (Real.exp_pos _).le)

private lemma cauchy_const_le_D
    {T ρ L_C c α digamma K₂ K₃ K₄ K₆ sn sm μn μm Rmax int_k : ℝ}
    (hT : 0 < T) (hρ : 0 < ρ) (hLC : 0 ≤ L_C) (hα : 0 < α)
    (hdig : 0 < digamma) (hK₂ : 0 ≤ K₂) (hK₃ : 0 ≤ K₃) (hK₄ : 0 ≤ K₄) (hK₆ : 0 ≤ K₆)
    (hsn : 0 ≤ sn) (hsm : 0 ≤ sm) (hμn : 0 < μn) (hμm : 0 < μm)
    (hint_k : 0 ≤ int_k)
    (hsn_cT : sn + sm ≤ 2 * c * T)
    (hsum_le : (sn + μn + sn / μn) + (sm + μm + sm / μm) ≤ 2 * Rmax) :
    T * (4 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) +
        4 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        4 * digamma * L_C * (μn + μm) +
        12 * (sn / μn + sm / μm) * (sn + sm + K₂) +
        (16 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2) +
      int_k * (4 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2) ≤
      (T * (4 * K₆ * (K₄ + 4) + 4 * α * (3 + K₃) + 4 * digamma * L_C +
          12 * (2 * c * T + K₂) + (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax)) +
        int_k * (4 * (3 + K₃ + K₄) ^ 2 * (2 * Rmax))) *
        ((sn + μn + sn / μn) + (sm + μm + sm / μm)) := by
  set R := (sn + μn + sn / μn) + (sm + μm + sm / μm)
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  have hsnm : sn + sm ≤ R := by
    dsimp only [R]; linarith [div_nonneg hsn hμn.le, div_nonneg hsm hμm.le]
  have hμnm : μn + μm ≤ R := by
    dsimp only [R]; linarith [div_nonneg hsn hμn.le, div_nonneg hsm hμm.le]
  have hratnm : sn / μn + sm / μm ≤ R := by dsimp only [R]; linarith
  have hRsq : R ^ 2 ≤ (2 * Rmax) * R := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hsum_le hR_nn
  have hsq1 : (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 ≤ (4 + K₄) ^ 2 * (2 * Rmax) * R := by
    have hlin : 4 * (sn + sm) + K₄ * (μn + μm) ≤ (4 + K₄) * R := by
      have h1 : K₄ * (μn + μm) ≤ K₄ * R := mul_le_mul_of_nonneg_left hμnm hK₄
      linarith
    have hpow : (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 ≤ ((4 + K₄) * R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hquad : ((4 + K₄) * R) ^ 2 ≤ (4 + K₄) ^ 2 * (2 * Rmax) * R := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hRsq (sq_nonneg _)
    exact hpow.trans hquad
  have hsq2 : (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 ≤
      (3 + K₃ + K₄) ^ 2 * (2 * Rmax) * R := by
    have hlin : 3 * (sn + sm) + (K₃ + K₄) * (μn + μm) ≤ (3 + K₃ + K₄) * R := by
      have h1 : (K₃ + K₄) * (μn + μm) ≤ (K₃ + K₄) * R :=
        mul_le_mul_of_nonneg_left hμnm (add_nonneg hK₃ hK₄)
      linarith
    have hpow : (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 ≤ ((3 + K₃ + K₄) * R) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hlin 2
    have hquad : ((3 + K₃ + K₄) * R) ^ 2 ≤ (3 + K₃ + K₄) ^ 2 * (2 * Rmax) * R := by
      rw [mul_pow, mul_assoc]
      exact mul_le_mul_of_nonneg_left hRsq (sq_nonneg _)
    exact hpow.trans hquad
  have ht1 : 4 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) ≤ 4 * K₆ * (K₄ + 4) * R := by
    have h1 : K₄ * (μn + μm) ≤ K₄ * R := mul_le_mul_of_nonneg_left hμnm hK₄
    have h2 : K₄ * (μn + μm) + 4 * (sn + sm) ≤ (K₄ + 4) * R := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * K₆ by positivity)
    linarith
  have ht2 : 4 * α * (3 * (sn + sm) + K₃ * (μn + μm)) ≤ 4 * α * (3 + K₃) * R := by
    have h1 : K₃ * (μn + μm) ≤ K₃ * R := mul_le_mul_of_nonneg_left hμnm hK₃
    have h2 : 3 * (sn + sm) + K₃ * (μn + μm) ≤ (3 + K₃) * R := by linarith
    have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 4 * α by positivity)
    linarith
  have ht3 : 4 * digamma * L_C * (μn + μm) ≤ 4 * digamma * L_C * R :=
    mul_le_mul_of_nonneg_left hμnm (by positivity)
  have ht4 : 12 * (sn / μn + sm / μm) * (sn + sm + K₂) ≤ 12 * (2 * c * T + K₂) * R := by
    have h1 : (sn / μn + sm / μm) * (sn + sm + K₂) ≤ R * (2 * c * T + K₂) :=
      mul_le_mul hratnm (by linarith) (by positivity) hR_nn
    linarith
  have ht5 : (16 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 ≤
      (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax) * R := by
    have hmul := mul_le_mul_of_nonneg_left hsq1 (show 0 ≤ 16 * digamma / ρ by positivity)
    linarith
  have hCconst :
      4 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) +
        4 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
        4 * digamma * L_C * (μn + μm) +
        12 * (sn / μn + sm / μm) * (sn + sm + K₂) +
        (16 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2 ≤
      (4 * K₆ * (K₄ + 4) + 4 * α * (3 + K₃) + 4 * digamma * L_C +
        12 * (2 * c * T + K₂) + (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax)) * R := by
    have hr :
        (4 * K₆ * (K₄ + 4) + 4 * α * (3 + K₃) + 4 * digamma * L_C +
          12 * (2 * c * T + K₂) + (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax)) * R =
        4 * K₆ * (K₄ + 4) * R + 4 * α * (3 + K₃) * R + 4 * digamma * L_C * R +
          12 * (2 * c * T + K₂) * R +
          (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax) * R := by ring
    rw [hr]
    linarith
  have hCk : 4 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2 ≤
      4 * (3 + K₃ + K₄) ^ 2 * (2 * Rmax) * R := by linarith
  have hmul1 := mul_le_mul_of_nonneg_left hCconst hT.le
  have hmul2 := mul_le_mul_of_nonneg_left hCk hint_k
  have hr2 :
      (T * (4 * K₆ * (K₄ + 4) + 4 * α * (3 + K₃) + 4 * digamma * L_C +
          12 * (2 * c * T + K₂) + (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax)) +
        int_k * (4 * (3 + K₃ + K₄) ^ 2 * (2 * Rmax))) * R =
      T * ((4 * K₆ * (K₄ + 4) + 4 * α * (3 + K₃) + 4 * digamma * L_C +
          12 * (2 * c * T + K₂) + (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax)) * R) +
        int_k * (4 * (3 + K₃ + K₄) ^ 2 * (2 * Rmax) * R) := by ring
  rw [hr2]
  linarith

/-! ### Explicit Cauchy estimate (`\eqref{xn-xm}`) -/

/-- Explicit Cauchy estimate (`\eqref{xn-xm}`) for the catching-up curves in the uniformly
prox-regular case: there exist `digamma > 0` and `D ≥ 0` such that whenever
`L_C * (μ_n + μ_m) < ρ / 2`, the squared uniform distance `‖x_n(t) - x_m(t)‖²` is bounded by
`D * (r_n + r_m) * exp((16 * digamma / ρ) * T + 4 * ∫_0^T k(s) ds)`, where
`r_n = √ε_n + μ_n + √ε_n / μ_n`. -/
theorem thm2_cauchy_estimate [CompleteSpace H] {T ρ L_C L_h γ : ℝ} {C : ℝ → Set H}
    {F : ℝ → H → Set H} {h : H → ℝ} {f : ℝ → H → H} {ε : ℕ → ℝ} {k : ℝ → ℝ}
    {x₀ : H} {nodes : ℕ → ℕ → H}
    (hT : 0 < T) (hρ : 0 < ρ) (hC : IsHausdorffLipschitz T L_C C)
    (hC_prox : ∀ t ∈ Set.Icc (0 : ℝ) T,
      Optimization.IsUniformlyProxRegular (C t) (ENNReal.ofReal ρ))
    (hH2 : HypH2 T F h L_h) (hH3 : HypH3 T F γ f)
    (hε : IsAdmissibleTolerance T ε) (hx₀ : x₀ ∈ C 0)
    (hnodes : IsCatchingUpNodes T C f ε x₀ nodes)
    (hk_nn : ∀ t ∈ Set.Icc (0 : ℝ) T, 0 ≤ k t)
    (hk_int : IntervalIntegrable k volume 0 T)
    (hmono : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x x' : H, ∀ y ∈ F t x, ∀ y' ∈ F t x',
      ⟪y - y', x - x'⟫_ℝ ≤ k t * ‖x - x'‖ ^ 2) :
    ∃ (digamma D : ℝ), 0 < digamma ∧ 0 ≤ D ∧
      ∀ m n : ℕ, L_C * (stepSize T n + stepSize T m) < ρ / 2 →
        ∀ t ∈ Set.Icc (0 : ℝ) T,
          ‖catchingUpCurve T f nodes n t - catchingUpCurve T f nodes m t‖ ^ 2 ≤
            D * ((Real.sqrt (ε n) + stepSize T n + Real.sqrt (ε n) / stepSize T n) +
              (Real.sqrt (ε m) + stepSize T m + Real.sqrt (ε m) / stepSize T m)) *
              Real.exp ((16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s) := by
  obtain ⟨c, K₁, K₂, K₃, K₄, _, K₆, hc, hK₁, hK₂, hK₃, hK₄, _, hK₆, hεc, _, hnode_h, _, hx_bd,
    hx_iv, hx_v, hx_delta, _, _, hx_ac, hx_deriv_bd⟩ :=
    thm1_constants hT hC hH2 hH3 hε hx₀ hnodes
  obtain ⟨vseq, hv_mem, hv_close, hv_ae⟩ :=
    exists_thm1_d_curve hT hC hH2 hH3 hε hx₀ hnodes
  obtain ⟨hLC_nn, hC_necl, _⟩ := isHausdorffLipschitz_iff.mp hC
  obtain ⟨hLh_nn, hh_nn, _, _⟩ := hypH2_iff.mp hH2
  obtain ⟨hγ_pos, hf_approx, _⟩ := hypH3_iff.mp hH3
  let α : ℝ := h x₀ + L_h * K₁ + Real.sqrt γ
  have hα_pos : 0 < α := by
    have h1 : 0 ≤ h x₀ := hh_nn x₀
    have h2 : 0 ≤ L_h * K₁ := mul_nonneg hLh_nn hK₁.le
    have h3 : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ_pos
    dsimp only [α]; linarith
  let digamma : ℝ := 4 * c + L_C + α
  have hdig_pos : 0 < digamma := by dsimp only [digamma]; linarith
  let r : ℕ → ℝ := fun n ↦ Real.sqrt (ε n) + stepSize T n + Real.sqrt (ε n) / stepSize T n
  let Rmax : ℝ := c * T + T + c
  have hRmax_nn : 0 ≤ Rmax := by dsimp only [Rmax]; positivity
  have hr_le : ∀ n, r n ≤ Rmax := fun n ↦ by
    have hμ_le : stepSize T n ≤ T := stepSize_le_T hT.le n
    have hμ_pos : 0 < stepSize T n := stepSize_pos hT n
    have hsq_le : Real.sqrt (ε n) ≤ c * T := by
      calc Real.sqrt (ε n) = (Real.sqrt (ε n) / stepSize T n) * stepSize T n :=
            (div_mul_cancel₀ _ hμ_pos.ne').symm
        _ ≤ c * T := mul_le_mul (hεc n) hμ_le hμ_pos.le hc
    dsimp only [r, Rmax]
    linarith [hεc n]
  have hint_k_nn : 0 ≤ ∫ s in (0 : ℝ)..T, k s :=
    intervalIntegral.integral_nonneg hT.le fun s hs ↦ hk_nn s hs
  let D : ℝ :=
    T * (4 * K₆ * (K₄ + 4) + 4 * α * (3 + K₃) + 4 * digamma * L_C +
        12 * (2 * c * T + K₂) + (16 * digamma / ρ) * (4 + K₄) ^ 2 * (2 * Rmax)) +
      (∫ s in (0 : ℝ)..T, k s) * (4 * (3 + K₃ + K₄) ^ 2 * (2 * Rmax))
  have hD_nn : 0 ≤ D := by dsimp only [D]; positivity
  refine ⟨digamma, D, hdig_pos, hD_nn, fun m n hmn ↦ ?_⟩
  let xn := catchingUpCurve T f nodes n
  let xm := catchingUpCurve T f nodes m
  let μn := stepSize T n
  let μm := stepSize T m
  let sn := Real.sqrt (ε n)
  let sm := Real.sqrt (ε m)
  have hμn_pos : 0 < μn := stepSize_pos hT n
  have hμm_pos : 0 < μm := stepSize_pos hT m
  have hsn_nn : 0 ≤ sn := Real.sqrt_nonneg _
  have hsm_nn : 0 ≤ sm := Real.sqrt_nonneg _
  have hlam_le : ∀ p t, 0 ≤ thm1Lambda T L_C γ h f ε nodes p t / stepSize T p ∧
      thm1Lambda T L_C γ h f ε nodes p t / stepSize T p ≤ digamma := by
    intro p t
    have hμp : 0 < stepSize T p := stepSize_pos hT p
    rw [thm1Lambda_def, catchingUpCurve_deltaStep hT]
    have hh_le : h (nodes p (stepIndex T p t)) ≤ h x₀ + L_h * K₁ :=
      hnode_h p _ (Nat.le_succ_of_le (stepIndex_le T p t))
    have hh_p_nn : 0 ≤ h (nodes p (stepIndex T p t)) := hh_nn _
    have hrew : (4 * Real.sqrt (ε p) +
        (L_C + h (nodes p (stepIndex T p t)) + Real.sqrt γ) * stepSize T p) / stepSize T p =
        4 * (Real.sqrt (ε p) / stepSize T p) +
          (L_C + h (nodes p (stepIndex T p t)) + Real.sqrt γ) := by
      field_simp [hμp.ne']
    rw [hrew]
    refine ⟨by positivity, ?_⟩
    dsimp only [digamma, α]
    linarith [hεc p]
  have hf_ae_bd : ∀ p, ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      ‖f t (catchingUpCurve T f nodes p (deltaStep T p t))‖ ≤ α := by
    intro p
    have hall : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
        ∀ j ∈ Finset.range (p + 1), ‖f t (nodes p j)‖ ≤ h (nodes p j) + Real.sqrt γ :=
      (ae_ball_iff (Finset.countable_toSet _)).mpr fun j _ ↦ ae_norm_f_le hH2 hH3 (nodes p j)
    filter_upwards [hall] with t ht
    rw [catchingUpCurve_deltaStep hT]
    have hj := stepIndex_lt_succ T p t
    have h1 := ht _ (Finset.mem_range.mpr hj)
    have h2 := hnode_h p _ hj.le
    dsimp only [α]; linarith
  let C_const : ℝ :=
    4 * K₆ * (K₄ * (μn + μm) + 4 * (sn + sm)) +
      4 * α * (3 * (sn + sm) + K₃ * (μn + μm)) +
      4 * digamma * L_C * (μn + μm) +
      12 * (sn / μn + sm / μm) * (sn + sm + K₂) +
      (16 * digamma / ρ) * (4 * (sn + sm) + K₄ * (μn + μm)) ^ 2
  let C_k : ℝ := 4 * (3 * (sn + sm) + (K₃ + K₄) * (μn + μm)) ^ 2
  let ε_g : ℝ → ℝ := fun t ↦ C_const + k t * C_k
  let γ_g : ℝ → ℝ := fun t ↦ 16 * digamma / ρ + 4 * k t
  have hC_const_nn : 0 ≤ C_const := by dsimp only [C_const]; positivity
  have hC_k_nn : 0 ≤ C_k := by dsimp only [C_k]; positivity
  have hk_on : IntegrableOn k (Set.Icc (0 : ℝ) T) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mp hk_int
  have hεg_on : IntegrableOn ε_g (Set.Icc (0 : ℝ) T) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hk_on.mul_const C_k)
  have hγg_on : IntegrableOn γ_g (Set.Icc (0 : ℝ) T) volume :=
    (integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hk_on.const_mul 4)
  obtain ⟨hsq_ac, hsq_deriv⟩ := isAbsolutelyContinuousOn_norm_sq_sub hT.le (hx_ac n) (hx_ac m)
  have hgron_deriv : ∀ᵐ t ∂volume.restrict (Set.Icc (0 : ℝ) T),
      deriv (fun s ↦ ‖xn s - xm s‖ ^ 2) t ≤ ε_g t + γ_g t * ‖xn t - xm t‖ ^ 2 := by
    filter_upwards [hsq_deriv, hx_deriv_bd n, hx_deriv_bd m, hv_ae n, hv_ae m,
      hf_ae_bd n, hf_ae_bd m, ae_restrict_mem measurableSet_Icc]
      with t hdt hdn hdm hvn_ae hvm_ae hfn_bd hfm_bd ht_Icc
    rw [hdt.deriv]
    rcases hvn_ae with ⟨un, hun, bn, hbn, hdn_eq⟩
    rcases hvm_ae with ⟨um, hum, bm, hbm, hdm_eq⟩
    rw [Metric.mem_closedBall, dist_zero_right] at hbn hbm
    have hθn_Icc : thetaStep T n t ∈ Set.Icc (0 : ℝ) T := thetaStep_mem_Icc hT n t
    have hθm_Icc : thetaStep T m t ∈ Set.Icc (0 : ℝ) T := thetaStep_mem_Icc hT m t
    have hθ_diff : |thetaStep T n t - thetaStep T m t| ≤ μn + μm := by
      calc |thetaStep T n t - thetaStep T m t|
          = |(thetaStep T n t - t) - (thetaStep T m t - t)| := by ring_nf
        _ ≤ |thetaStep T n t - t| + |thetaStep T m t - t| := abs_sub _ _
        _ ≤ μn + μm := add_le_add (abs_thetaStep_sub_le hT n ht_Icc)
            (abs_thetaStep_sub_le hT m ht_Icc)
    have hvm_dist : Metric.infDist (vseq m t) (C (thetaStep T n t)) ≤ L_C * (μn + μm) := by
      calc Metric.infDist (vseq m t) (C (thetaStep T n t))
          ≤ L_C * |thetaStep T n t - thetaStep T m t| :=
            hC.infDist_le_of_mem hθn_Icc hθm_Icc (hv_mem m t ht_Icc)
        _ ≤ L_C * (μn + μm) := mul_le_mul_of_nonneg_left hθ_diff hLC_nn
    have hvn_dist : Metric.infDist (vseq n t) (C (thetaStep T m t)) ≤ L_C * (μn + μm) := by
      calc Metric.infDist (vseq n t) (C (thetaStep T m t))
          ≤ L_C * |thetaStep T m t - thetaStep T n t| :=
            hC.infDist_le_of_mem hθm_Icc hθn_Icc (hv_mem n t ht_Icc)
        _ = L_C * |thetaStep T n t - thetaStep T m t| := by rw [abs_sub_comm]
        _ ≤ L_C * (μn + μm) := mul_le_mul_of_nonneg_left hθ_diff hLC_nn
    have hhalf_ρ : ENNReal.ofReal (1 / 2 : ℝ) * ENNReal.ofReal ρ = ENNReal.ofReal (ρ / 2) := by
      rw [← ENNReal.ofReal_mul (by norm_num)]; ring_nf
    have hvn_en_n :
        vseq n t ∈ enlargementScale (C (thetaStep T n t)) (ENNReal.ofReal ρ) (1 / 2) := by
      rw [mem_enlargementScale_iff, Metric.infEDist_zero_of_mem (hv_mem n t ht_Icc), hhalf_ρ]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hvm_en_m :
        vseq m t ∈ enlargementScale (C (thetaStep T m t)) (ENNReal.ofReal ρ) (1 / 2) := by
      rw [mem_enlargementScale_iff, Metric.infEDist_zero_of_mem (hv_mem m t ht_Icc), hhalf_ρ]
      exact ENNReal.ofReal_pos.mpr (by linarith)
    have hvm_en_n :
        vseq m t ∈ enlargementScale (C (thetaStep T n t)) (ENNReal.ofReal ρ) (1 / 2) := by
      rw [mem_enlargementScale_iff, hhalf_ρ,
        ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hC_necl _ hθn_Icc).1)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (hvm_dist.trans_lt hmn)
    have hvn_en_m :
        vseq n t ∈ enlargementScale (C (thetaStep T m t)) (ENNReal.ofReal ρ) (1 / 2) := by
      rw [mem_enlargementScale_iff, hhalf_ρ,
        ← ENNReal.ofReal_toReal (Metric.infEDist_ne_top (hC_necl _ hθm_Icc).1)]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (hvn_dist.trans_lt hmn)
    have hprox_n := IsUniformlyProxRegular.proximalSubdiff_infDist_ineq
      (hC_prox _ hθn_Icc) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hvn_en_n hvm_en_n hun
    have hprox_m := IsUniformlyProxRegular.proximalSubdiff_infDist_ineq
      (hC_prox _ hθm_Icc) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
      hvm_en_m hvn_en_m hum
    have hcoeff_ρ : ((ENNReal.ofReal ρ)⁻¹).toReal / (2 * (1 - (1 / 2 : ℝ)) ^ 2) = 2 / ρ := by
      rw [toReal_inv_ofReal hρ]
      field_simp [hρ.ne']
      norm_num
    rw [hcoeff_ρ, Metric.infDist_zero_of_mem (hv_mem n t ht_Icc), sub_zero] at hprox_n
    rw [hcoeff_ρ, Metric.infDist_zero_of_mem (hv_mem m t ht_Icc), sub_zero,
      norm_sub_rev (vseq m t) (vseq n t)] at hprox_m
    let ζn : H := f t (xn (deltaStep T n t)) + (3 * sn / μn) • bn
    let ζm : H := f t (xm (deltaStep T m t)) + (3 * sm / μm) • bm
    have hprox_rhs_nn : 0 ≤ (2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm) := by
      positivity
    have hterm_n : ⟪deriv xn t - ζn, vseq n t - vseq m t⟫_ℝ ≤
        digamma * ((2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm)) := by
      have hdx_sub_ζn : deriv xn t - ζn =
          -((thm1Lambda T L_C γ h f ε nodes n t / μn) • un) := by
        dsimp only [xn, ζn, sn, μn]; rw [hdn_eq]; abel
      rw [hdx_sub_ζn, inner_neg_left, ← inner_neg_right, neg_sub, real_inner_smul_left]
      have hlam := hlam_le n t
      calc (thm1Lambda T L_C γ h f ε nodes n t / μn) * ⟪un, vseq m t - vseq n t⟫_ℝ
          ≤ (thm1Lambda T L_C γ h f ε nodes n t / μn) *
              ((2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm)) :=
            mul_le_mul_of_nonneg_left (by linarith) hlam.1
        _ ≤ digamma * ((2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm)) :=
            mul_le_mul_of_nonneg_right hlam.2 hprox_rhs_nn
    have hterm_m : ⟪ζm - deriv xm t, vseq n t - vseq m t⟫_ℝ ≤
        digamma * ((2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm)) := by
      have hζm_sub_dx : ζm - deriv xm t =
          (thm1Lambda T L_C γ h f ε nodes m t / μm) • um := by
        dsimp only [xm, ζm, sm, μm]; rw [hdm_eq]; abel
      rw [hζm_sub_dx, real_inner_smul_left]
      have hlam := hlam_le m t
      calc (thm1Lambda T L_C γ h f ε nodes m t / μm) * ⟪um, vseq n t - vseq m t⟫_ℝ
          ≤ (thm1Lambda T L_C γ h f ε nodes m t / μm) *
              ((2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm)) :=
            mul_le_mul_of_nonneg_left (by linarith) hlam.1
        _ ≤ digamma * ((2 / ρ) * ‖vseq n t - vseq m t‖ ^ 2 + L_C * (μn + μm)) :=
            mul_le_mul_of_nonneg_right hlam.2 hprox_rhs_nn
    have hdiff_xv : ‖(xn t - xm t) - (vseq n t - vseq m t)‖ ≤
        K₄ * (μn + μm) + 4 * (sn + sm) := by
      have heq : (xn t - xm t) - (vseq n t - vseq m t) =
          ((xn t - xn (thetaStep T n t)) + (xn (thetaStep T n t) - vseq n t)) +
          ((vseq m t - xm (thetaStep T m t)) + (xm (thetaStep T m t) - xm t)) := by abel
      rw [heq]
      have h1 := hx_v n t ht_Icc
      have h2 : ‖xn (thetaStep T n t) - vseq n t‖ ≤ 2 * sn := by
        rw [norm_sub_rev]; exact (hv_close n t ht_Icc).le
      have h3 : ‖vseq m t - xm (thetaStep T m t)‖ ≤ 2 * sm := (hv_close m t ht_Icc).le
      have h4 : ‖xm (thetaStep T m t) - xm t‖ ≤ K₄ * μm + 2 * sm := by
        rw [norm_sub_rev]; exact hx_v m t ht_Icc
      calc ‖((xn t - xn (thetaStep T n t)) + (xn (thetaStep T n t) - vseq n t)) +
            ((vseq m t - xm (thetaStep T m t)) + (xm (thetaStep T m t) - xm t))‖
          ≤ ‖(xn t - xn (thetaStep T n t)) + (xn (thetaStep T n t) - vseq n t)‖ +
            ‖(vseq m t - xm (thetaStep T m t)) + (xm (thetaStep T m t) - xm t)‖ := norm_add_le _ _
        _ ≤ (‖xn t - xn (thetaStep T n t)‖ + ‖xn (thetaStep T n t) - vseq n t‖) +
            (‖vseq m t - xm (thetaStep T m t)‖ + ‖xm (thetaStep T m t) - xm t‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ K₄ * (μn + μm) + 4 * (sn + sm) := by dsimp only [xn, xm, μn, μm, sn, sm] at *; linarith
    have hvd_norm : ‖(vseq n t - vseq m t) - (xn (deltaStep T n t) - xm (deltaStep T m t))‖ ≤
        3 * (sn + sm) + K₃ * (μn + μm) := by
      have heq : (vseq n t - vseq m t) - (xn (deltaStep T n t) - xm (deltaStep T m t)) =
          ((vseq n t - xn (thetaStep T n t)) + (xn (thetaStep T n t) - xn (deltaStep T n t))) +
          ((xm (deltaStep T m t) - xm (thetaStep T m t)) + (xm (thetaStep T m t) - vseq m t)) := by
        abel
      rw [heq]
      have h1 : ‖vseq n t - xn (thetaStep T n t)‖ ≤ 2 * sn := (hv_close n t ht_Icc).le
      have h2 := hx_iv n t ht_Icc
      have h3 : ‖xm (deltaStep T m t) - xm (thetaStep T m t)‖ ≤ K₃ * μm + sm := by
        rw [norm_sub_rev]; exact hx_iv m t ht_Icc
      have h4 : ‖xm (thetaStep T m t) - vseq m t‖ ≤ 2 * sm := by
        rw [norm_sub_rev]; exact (hv_close m t ht_Icc).le
      calc ‖((vseq n t - xn (thetaStep T n t)) + (xn (thetaStep T n t) - xn (deltaStep T n t))) +
            ((xm (deltaStep T m t) - xm (thetaStep T m t)) + (xm (thetaStep T m t) - vseq m t))‖
          ≤ ‖(vseq n t - xn (thetaStep T n t)) + (xn (thetaStep T n t) - xn (deltaStep T n t))‖ +
            ‖(xm (deltaStep T m t) - xm (thetaStep T m t)) + (xm (thetaStep T m t) - vseq m t)‖ :=
            norm_add_le _ _
        _ ≤ (‖vseq n t - xn (thetaStep T n t)‖ + ‖xn (thetaStep T n t) - xn (deltaStep T n t)‖) +
            (‖xm (deltaStep T m t) - xm (thetaStep T m t)‖ + ‖xm (thetaStep T m t) - vseq m t‖) :=
            add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ ≤ 3 * (sn + sm) + K₃ * (μn + μm) := by dsimp only [xn, xm, μn, μm, sn, sm] at *; linarith
    have hvn_b : ‖vseq n t‖ ≤ 2 * sn + K₂ := by
      calc ‖vseq n t‖ = ‖(vseq n t - xn (thetaStep T n t)) + xn (thetaStep T n t)‖ := by abel_nf
        _ ≤ ‖vseq n t - xn (thetaStep T n t)‖ + ‖xn (thetaStep T n t)‖ := norm_add_le _ _
        _ ≤ 2 * sn + K₂ := by linarith [(hv_close n t ht_Icc).le, hx_bd n _ hθn_Icc]
    have hvm_b : ‖vseq m t‖ ≤ 2 * sm + K₂ := by
      calc ‖vseq m t‖ = ‖(vseq m t - xm (thetaStep T m t)) + xm (thetaStep T m t)‖ := by abel_nf
        _ ≤ ‖vseq m t - xm (thetaStep T m t)‖ + ‖xm (thetaStep T m t)‖ := norm_add_le _ _
        _ ≤ 2 * sm + K₂ := by linarith [(hv_close m t ht_Icc).le, hx_bd m _ hθm_Icc]
    have hmono_f :
        ⟪f t (xn (deltaStep T n t)) - f t (xm (deltaStep T m t)),
          xn (deltaStep T n t) - xm (deltaStep T m t)⟫_ℝ ≤
        k t * ‖xn (deltaStep T n t) - xm (deltaStep T m t)‖ ^ 2 :=
      hmono t ht_Icc _ _ _ (mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1 _
        (mem_approxProjSet_iff.mp (hf_approx t ht_Icc _)).1
    have hζ_bound := cauchy_inner_zeta_bound (hk_nn t ht_Icc) hα_pos.le hsn_nn hsm_nn
      hμn_pos hμm_pos hmono_f (hx_delta n t ht_Icc) (hx_delta m t ht_Icc)
      hvd_norm hfn_bd hfm_bd hvn_b hvm_b hbn hbm
    exact cauchy_deriv_sq_bound hdig_pos.le hρ hK₆.le hdn hdm hdiff_xv hterm_n hterm_m hζ_bound
  have hgron := ODE.gronwall_ac_le hT.le hsq_ac hεg_on hγg_on hgron_deriv
  intro t ht
  have hle := hgron t ht
  have hx0_eq : catchingUpCurve T f nodes n 0 = x₀ ∧ catchingUpCurve T f nodes m 0 = x₀ := by
    refine ⟨?_, ?_⟩
    · rw [← gridPoint_zero T n, catchingUpCurve_gridPoint hT f nodes n 0 (Nat.zero_le _),
        (isCatchingUpNodes_iff.mp hnodes n).1]
    · rw [← gridPoint_zero T m, catchingUpCurve_gridPoint hT f nodes m 0 (Nat.zero_le _),
        (isCatchingUpNodes_iff.mp hnodes m).1]
  rw [hx0_eq.1, hx0_eq.2, sub_self, norm_zero, zero_pow two_ne_zero, zero_mul, zero_add] at hle
  have hγg_int : IntervalIntegrable γ_g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hγg_on
  have hεg_int : IntervalIntegrable ε_g volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hεg_on
  have hγg_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ γ_g s := fun s hs ↦ by
    dsimp only [γ_g]; linarith [hk_nn s hs, show 0 ≤ 16 * digamma / ρ by positivity]
  have hεg_nn : ∀ s ∈ Set.Icc (0 : ℝ) T, 0 ≤ ε_g s := fun s hs ↦ by
    dsimp only [ε_g]; exact add_nonneg hC_const_nn (mul_nonneg (hk_nn s hs) hC_k_nn)
  have hexp_eq : ∫ s in (0 : ℝ)..T, γ_g s =
      (16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s := by
    dsimp only [γ_g]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hk_int.const_mul 4),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_const_mul]
    ring
  have hbound_exp := cauchy_gronwall_integral_bound hT.le ht hεg_int hγg_int hεg_nn hγg_nn
  have hint_εg : ∫ s in (0 : ℝ)..T, ε_g s = T * C_const + (∫ s in (0 : ℝ)..T, k s) * C_k := by
    dsimp only [ε_g]
    rw [intervalIntegral.integral_add intervalIntegrable_const (hk_int.mul_const C_k),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, intervalIntegral.integral_mul_const]
  have hsn_cT : sn + sm ≤ 2 * c * T := by
    have h1 : sn ≤ c * T := by
      calc sn = (sn / μn) * μn := (div_mul_cancel₀ _ hμn_pos.ne').symm
        _ ≤ c * T := mul_le_mul (hεc n) (stepSize_le_T hT.le n) hμn_pos.le hc
    have h2 : sm ≤ c * T := by
      calc sm = (sm / μm) * μm := (div_mul_cancel₀ _ hμm_pos.ne').symm
        _ ≤ c * T := mul_le_mul (hεc m) (stepSize_le_T hT.le m) hμm_pos.le hc
    linarith
  have hsum_le : (sn + μn + sn / μn) + (sm + μm + sm / μm) ≤ 2 * Rmax := by
    linarith [hr_le n, hr_le m]
  have hA_le : T * C_const + (∫ s in (0 : ℝ)..T, k s) * C_k ≤ D * (r n + r m) :=
    cauchy_const_le_D hT hρ hLC_nn hα_pos hdig_pos hK₂.le hK₃.le hK₄.le hK₆.le
      hsn_nn hsm_nn hμn_pos hμm_pos hint_k_nn hsn_cT hsum_le
  calc ‖xn t - xm t‖ ^ 2
      ≤ ∫ s in (0 : ℝ)..t, ε_g s * Real.exp (∫ τ in s..t, γ_g τ) := hle
    _ ≤ (∫ s in (0 : ℝ)..T, ε_g s) * Real.exp (∫ τ in (0 : ℝ)..T, γ_g τ) := hbound_exp
    _ = (T * C_const + (∫ s in (0 : ℝ)..T, k s) * C_k) *
          Real.exp ((16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s) := by
        rw [hint_εg, hexp_eq]
    _ ≤ D * (r n + r m) *
          Real.exp ((16 * digamma / ρ) * T + 4 * ∫ s in (0 : ℝ)..T, k s) :=
        mul_le_mul_of_nonneg_right hA_le (Real.exp_pos _).le

end

end Papers.arxiv_2308_08093
