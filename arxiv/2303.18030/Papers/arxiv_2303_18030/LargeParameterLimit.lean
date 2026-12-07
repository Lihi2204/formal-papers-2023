module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Keeler, Darren Crowdy, "Exact
   solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a
   linear shear current", arXiv:2303.18030 (v1), https://arxiv.org/abs/2303.18030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Topology.Filter
public import Papers.arxiv_2303_18030.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Large-Parameter Staggered Asymptotics and Verified Source Discrepancy Counterexamples

Formalization of Section 6.3 (`(38)`–`(49)`) of `arXiv:2303.18030v1` on the large-parameter
staggered regime `b = -a` as `a → +∞`, together with formal counterexample theorems for the
five verified typographical discrepancies in the source manuscript.

## Main declarations

- `Papers.arxiv_2303_18030.staggeredLargeA`: exact balanced staggered amplitude
  `A = -λ₆(a, -a) / (λ₄(a, -a) - λ₅(a, -a))` along `b = -a`, `B = -A`.
- `Papers.arxiv_2303_18030.tendsto_mul_lambda2_atTop`, `tendsto_lambda2_atTop`,
  `tendsto_mul_lambda3_atTop`, `tendsto_lambda3_atTop`, `tendsto_lambda4_sub_asymptotic`,
  `tendsto_lambda4_div_asymptotic`, `tendsto_lambda5_sub_asymptotic`,
  `tendsto_lambda5_div_asymptotic`, `lambda6_symm_eq`: coefficient asymptotics `(38)`.
- `Papers.arxiv_2303_18030.staggeredLargeA_solves_conicSystem`,
  `tendsto_staggeredLargeA_div`: exact conic equilibrium and growth `A = -B ~ -2 a log a` `(41)`.
- `Papers.arxiv_2303_18030.tendsto_canonicalShift_asymp`,
  `tendsto_vortexConformalMap_asymp`: shift asymptotic `(45)` and conformal map limit `(42)`–`(46)`.
- `Papers.arxiv_2303_18030.tendsto_vortexPos_separation`,
  `tendsto_vortexCirculationA_div`, `tendsto_vortexCirculationB_div`,
  `tendsto_vortexCirculation_ratio`: vanishing aspect ratio and equal-circulation subharmonic
  pairing limit `(47)`–`(49)`.
- `Papers.arxiv_2303_18030.line628_discComplexVelocity_split_a_counterexample`,
  `erratum_line662_desingularizedVelB_counterexample`,
  `erratum_line830_asymptote_slope_counterexample`,
  `erratum_line967_staggered_sign_counterexample`,
  `erratum_line1391_appendix_mu1_label_counterexample`: counterexamples for
  `README.md#formalization-notes`.

## Source correspondence

- `multiple_vortices_submitted.tex` (`arXiv:2303.18030v1`),
  Section 6.3 (Eqs. `(38)`–`(49)`) and source discrepancies at lines 628, 662, 830, 967, and
  1391.
-/

public section

namespace Papers.arxiv_2303_18030

open Filter Topology

section LargeParameterStaggered

/-- Exact balanced staggered dipole amplitude `A = -λ₆(a, -a) / (λ₄(a, -a) - λ₅(a, -a))`
along the symmetric staggered branch `b = -a`, `B = -A` (, Eq. (41)). -/
noncomputable def staggeredLargeA (a : ℝ) : ℝ :=
  -lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a))

theorem staggeredLargeA_def :
    staggeredLargeA = fun a ↦ -lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a)) := by rfl

@[simp]
theorem staggeredLargeA_apply (a : ℝ) :
    staggeredLargeA a = -lambda6 a (-a) / (lambda4 a (-a) - lambda5 a (-a)) := by rfl

private lemma tendsto_log_div_self_atTop :
    Tendsto (fun a : ℝ ↦ Real.log a / a) atTop (𝓝 0) := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  simpa using h

private lemma tendsto_log_div_sq_atTop :
    Tendsto (fun a : ℝ ↦ Real.log a / a ^ 2) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ ↦ (Real.log a / a) * a⁻¹) atTop (𝓝 (0 * 0)) :=
    tendsto_log_div_self_atTop.mul tendsto_inv_atTop_zero
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp

private lemma tendsto_log_div_pow_four_atTop :
    Tendsto (fun a : ℝ ↦ Real.log a / a ^ 4) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ ↦ (Real.log a / a ^ 2) * (a⁻¹) ^ 2) atTop (𝓝 (0 * 0 ^ 2)) :=
    tendsto_log_div_sq_atTop.mul (tendsto_inv_atTop_zero.pow 2)
  have h0 : (0 * (0 : ℝ) ^ 2) = 0 := by norm_num
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp

private lemma tendsto_log_div_pow_eight_atTop :
    Tendsto (fun a : ℝ ↦ Real.log a / a ^ 8) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ ↦ (Real.log a / a ^ 4) * (a⁻¹) ^ 4) atTop (𝓝 (0 * 0 ^ 4)) :=
    tendsto_log_div_pow_four_atTop.mul (tendsto_inv_atTop_zero.pow 4)
  have h0 : (0 * (0 : ℝ) ^ 4) = 0 := by norm_num
  rw [h0] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp

private lemma tendsto_inv_pow_atTop {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun a : ℝ ↦ (a ^ n)⁻¹) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ ↦ (a⁻¹) ^ n) atTop (𝓝 ((0 : ℝ) ^ n)) :=
    (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow n
  rw [zero_pow (by omega)] at h
  simpa only [inv_pow] using h

private lemma div_eq_div_mul_pow {x y u v z : ℝ} (hz : z ≠ 0) (hy : y ≠ 0) (hv : v ≠ 0)
    (h : (x * z) * v = u * (y * z)) : x / y = u / v := by
  rw [← mul_div_mul_right x y hz, div_eq_div_iff (mul_ne_zero hy hz) hv]
  exact h

private lemma two_mul_log_lt_sub_one_div_self {u : ℝ} (hu : 1 < u) :
    2 * u * Real.log u < u ^ 2 - 1 := by
  let f : ℝ → ℝ := fun x ↦ x ^ 2 - 1 - 2 * x * Real.log x
  have hcont : ContinuousOn f (Set.Icc 1 u) := by
    have hlog : ContinuousOn Real.log (Set.Icc 1 u) :=
      Real.continuousOn_log.mono (fun x hx ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1))
    fun_prop
  have hderiv : ∀ x ∈ Set.Ioo 1 u, HasDerivAt f (2 * (x - 1 - Real.log x)) x := by
    intro x hx
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans zero_lt_one hx.1)
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 - 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.log t) (2 * Real.log x + 2) x := by
      have hm : HasDerivAt (fun t : ℝ ↦ t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
        (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0)
      have hm2 : HasDerivAt (fun t : ℝ ↦ 2 * (t * Real.log t))
          (2 * (1 * Real.log x + x * x⁻¹)) x := hm.const_mul (2 : ℝ)
      convert hm2 using 1
      · ext t
        ring
      · field_simp
    convert h1.sub h2 using 1
    ring
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope f _ hu hcont hderiv
  have hc1 : 1 < c := hc.1
  have hlogc : Real.log c < c - 1 :=
    Real.log_lt_sub_one_of_pos (lt_trans zero_lt_one hc1) (ne_of_gt hc1)
  have hpos : 0 < 2 * (c - 1 - Real.log c) := by linarith
  have hf1 : f 1 = 0 := by simp [f]
  have hfu : 0 < f u := by
    have hsub : 0 < u - 1 := sub_pos.mpr hu
    have hdiv : 0 < (f u - f 1) / (u - 1) := hmv ▸ hpos
    rw [hf1, sub_zero, div_pos_iff_of_pos_right hsub] at hdiv
    exact hdiv
  dsimp [f] at hfu
  linarith

private lemma lambda4_sub_lambda5_symm_eq {a : ℝ} (ha : 1 < a) :
    lambda4 a (-a) - lambda5 a (-a) =
      2 * a ^ 2 * (8 * a ^ 4 * Real.log a - a ^ 8 + 1) / (a ^ 4 - 1) ^ 2 := by
  have ha2_pos : 0 < a ^ 2 - 1 := sub_pos.mpr (one_lt_pow₀ ha (by norm_num))
  have ha4_pos : 0 < a ^ 4 - 1 := sub_pos.mpr (one_lt_pow₀ ha (by norm_num))
  have hlog : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]
    norm_num
  simp only [lambda4_apply, lambda5_apply, hlog]
  have hd1 : (a ^ 2 - 1) ^ 2 ≠ 0 := by positivity
  have hd2 : (a - -a) * (a * -a - 1) ^ 2 ≠ 0 := by
    have : 0 < a := lt_trans zero_lt_one ha
    nlinarith [sq_pos_of_pos (show 0 < a ^ 2 + 1 by positivity)]
  have hd3 : (a ^ 4 - 1) ^ 2 ≠ 0 := by positivity
  rw [div_sub_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd3]
  ring

private lemma lambda4_sub_lambda5_symm_neg {a : ℝ} (ha : 1 < a) :
    lambda4 a (-a) - lambda5 a (-a) < 0 := by
  rw [lambda4_sub_lambda5_symm_eq ha]
  have ha0 : 0 < a := lt_trans zero_lt_one ha
  have ha4 : 1 < a ^ 4 := one_lt_pow₀ ha (by norm_num)
  have hnum : 8 * a ^ 4 * Real.log a - a ^ 8 + 1 < 0 := by
    have hlog4 : Real.log (a ^ 4) = 4 * Real.log a := by
      rw [Real.log_pow]
      norm_num
    have hineq := two_mul_log_lt_sub_one_div_self ha4
    rw [hlog4] at hineq
    have hpow : (a ^ 4) ^ 2 = a ^ 8 := by ring
    rw [hpow] at hineq
    linarith
  have hden : 0 < (a ^ 4 - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr ha4)
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hnum) hden

private lemma largeA_den_ne_zero {a : ℝ} (ha : 1 < a) :
    8 * a ^ 4 * Real.log a - a ^ 8 + 1 ≠ 0 := by
  have hneg := lambda4_sub_lambda5_symm_neg ha
  rw [lambda4_sub_lambda5_symm_eq ha] at hneg
  intro h0
  rw [h0] at hneg
  simp at hneg

private lemma largeA_inv_den_ne_zero {a : ℝ} (ha : 1 < a) :
    1 - (a ^ 8)⁻¹ - 8 * (Real.log a / a ^ 4) ≠ 0 := by
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  intro h0
  have hmul := congrArg (fun x ↦ x * a ^ 8) h0
  simp only [zero_mul] at hmul
  have heq : (1 - (a ^ 8)⁻¹ - 8 * (Real.log a / a ^ 4)) * a ^ 8 =
      -(8 * a ^ 4 * Real.log a - a ^ 8 + 1) := by
    field_simp
    ring
  rw [heq] at hmul
  exact largeA_den_ne_zero ha (neg_eq_zero.mp hmul)

private lemma tendsto_largeA_inv_den_atTop :
    Tendsto (fun a : ℝ ↦ 1 - (a ^ 8)⁻¹ - 8 * (Real.log a / a ^ 4)) atTop (𝓝 1) := by
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 8))).sub
    (tendsto_log_div_pow_four_atTop.const_mul 8)
  have h0 : (1 - (0 : ℝ) - 8 * 0) = 1 := by norm_num
  rwa [h0] at h

private lemma staggeredLargeA_eq {a : ℝ} (ha : 1 < a) :
    staggeredLargeA a =
      2 * a * Real.log a * (a ^ 4 - 1) ^ 2 / (8 * a ^ 4 * Real.log a - a ^ 8 + 1) := by
  have ha4 : a ^ 4 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have hden := largeA_den_ne_zero ha
  have hlog : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]
    norm_num
  rw [staggeredLargeA_apply, lambda4_sub_lambda5_symm_eq ha, lambda6_apply, hlog]
  rw [div_div_eq_mul_div, div_eq_div_iff (by positivity) hden]
  ring

/-- Symmetry `λ₃(a, -a) = λ₂(a, -a)` along `b = -a`. -/
theorem lambda3_symm_eq_lambda2 (a : ℝ) : lambda3 a (-a) = lambda2 a (-a) := by
  simp only [lambda3_apply, lambda2_apply]
  ring

/-- Asymptotic scaling `a λ₂(a, -a) → -1` as `a → +∞` (Eq. (38)). -/
theorem tendsto_mul_lambda2_atTop :
    Tendsto (fun a : ℝ ↦ a * lambda2 a (-a)) atTop (𝓝 (-1)) := by
  have hlim : Tendsto (fun a : ℝ ↦ -(1 - (a ^ 2)⁻¹) / (1 + (a ^ 2)⁻¹) ^ 3) atTop
      (𝓝 (-(1 - 0) / (1 + 0) ^ 3)) :=
    ((tendsto_const_nhds.sub (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2))).neg).div
      ((tendsto_const_nhds.add (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2))).pow 3) (by norm_num)
  have hlim0 : (-(1 - (0 : ℝ)) / (1 + 0) ^ 3) = -1 := by norm_num
  rw [hlim0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt ha
  have hd2 : (a - -a) * (a * -a - 1) ^ 3 ≠ 0 := by
    have : (a - -a) * (a * -a - 1) ^ 3 = -2 * a * (a ^ 2 + 1) ^ 3 := by ring
    rw [this]
    positivity
  simp only [lambda2_apply]
  rw [mul_div_assoc']
  refine div_eq_div_mul_pow (z := a ^ 6) (by positivity) (by positivity) hd2 ?_
  field_simp
  ring

/-- Vanishing limit `λ₂(a, -a) → 0` as `a → +∞` (Eq. (38)). -/
theorem tendsto_lambda2_atTop :
    Tendsto (fun a : ℝ ↦ lambda2 a (-a)) atTop (𝓝 0) := by
  have h : Tendsto (fun a : ℝ ↦ (a * lambda2 a (-a)) * a⁻¹) atTop (𝓝 (-1 * 0)) :=
    tendsto_mul_lambda2_atTop.mul tendsto_inv_atTop_zero
  simp only [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt ha
  field_simp

/-- Asymptotic scaling `a λ₃(a, -a) → -1` as `a → +∞` (Eq. (38)). -/
theorem tendsto_mul_lambda3_atTop :
    Tendsto (fun a : ℝ ↦ a * lambda3 a (-a)) atTop (𝓝 (-1)) := by
  simpa [lambda3_symm_eq_lambda2] using tendsto_mul_lambda2_atTop

/-- Vanishing limit `λ₃(a, -a) → 0` as `a → +∞` (Eq. (38)). -/
theorem tendsto_lambda3_atTop :
    Tendsto (fun a : ℝ ↦ lambda3 a (-a)) atTop (𝓝 0) := by
  simpa [lambda3_symm_eq_lambda2] using tendsto_lambda2_atTop

/-- Subleading `O(1)` limit `λ₄(a, -a) - (4 log a - a²) → -2` as `a → +∞` (Eq. (38)). -/
theorem tendsto_lambda4_sub_asymptotic :
    Tendsto (fun a : ℝ ↦ lambda4 a (-a) - (4 * Real.log a - a ^ 2)) atTop (𝓝 (-2)) := by
  have hnum : Tendsto (fun a : ℝ ↦
      8 * (Real.log a / a ^ 2) - 4 * (Real.log a / a ^ 4) - 2 + 2 * (a ^ 2)⁻¹) atTop
      (𝓝 (8 * 0 - 4 * 0 - 2 + 2 * 0)) :=
    (((tendsto_log_div_sq_atTop.const_mul 8).sub (tendsto_log_div_pow_four_atTop.const_mul 4)).sub
      tendsto_const_nhds).add ((tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2)).const_mul 2)
  have hden : Tendsto (fun a : ℝ ↦ (1 - (a ^ 2)⁻¹) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2))).pow 2
  have hlim := hnum.div hden (by norm_num)
  have hlim0 : ((8 * 0 - 4 * 0 - 2 + 2 * (0 : ℝ)) / (1 - 0) ^ 2) = -2 := by norm_num
  rw [hlim0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have ha2 : a ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have hd4 : (a ^ 2 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 ha2
  have h1a2 : 1 - (a ^ 2)⁻¹ ≠ 0 := by
    have : (a ^ 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ ha (by norm_num))
    linarith
  have hlog : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]
    norm_num
  simp only [lambda4_apply, hlog]
  rw [Pi.div_apply, div_sub' hd4]
  refine div_eq_div_mul_pow (z := a ^ 4) (by positivity) (pow_ne_zero 2 h1a2) hd4 ?_
  field_simp
  ring

/-- Asymptotic equivalence `λ₄(a, -a) / (4 log a - a²) → 1` as `a → +∞` (Eq. (38)). -/
theorem tendsto_lambda4_div_asymptotic :
    Tendsto (fun a : ℝ ↦ lambda4 a (-a) / (4 * Real.log a - a ^ 2)) atTop (𝓝 1) := by
  have hq : Tendsto (fun a : ℝ ↦ (lambda4 a (-a) - (4 * Real.log a - a ^ 2)) /
      (4 * Real.log a - a ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun a : ℝ ↦ (4 * Real.log a - a ^ 2)⁻¹) atTop (𝓝 0) := by
      have hsub : Tendsto (fun a : ℝ ↦ (4 * (Real.log a / a ^ 2) - 1)⁻¹ * (a ^ 2)⁻¹) atTop
          (𝓝 ((4 * 0 - 1)⁻¹ * 0)) :=
        (((tendsto_log_div_sq_atTop.const_mul 4).sub tendsto_const_nhds).inv₀ (by norm_num)).mul
          (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2))
      have h0 : ((4 * 0 - 1)⁻¹ * (0 : ℝ)) = 0 := by norm_num
      rw [h0] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
      have ha0 : a ≠ 0 := by linarith
      have hlog : Real.log a < a - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
      have hfac : (4 * (Real.log a / a ^ 2) - 1) * a ^ 2 = 4 * Real.log a - a ^ 2 := by
        field_simp
      have hne1 : 4 * (Real.log a / a ^ 2) - 1 ≠ 0 := by
        intro h
        rw [h, zero_mul] at hfac
        nlinarith
      rw [← hfac, mul_inv]
    simpa [div_eq_mul_inv] using tendsto_lambda4_sub_asymptotic.mul hinv
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).add hq
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (2 : ℝ)] with a ha
  have hlog : Real.log a < a - 1 := Real.log_lt_sub_one_of_pos (by linarith) (by linarith)
  have hne : 4 * Real.log a - a ^ 2 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Subleading `O(1)` limit `λ₅(a, -a) - (4 log a + a²) → -2` as `a → +∞` (Eq. (38)). -/
theorem tendsto_lambda5_sub_asymptotic :
    Tendsto (fun a : ℝ ↦ lambda5 a (-a) - (4 * Real.log a + a ^ 2)) atTop (𝓝 (-2)) := by
  have hnum : Tendsto (fun a : ℝ ↦
      -2 - 2 * (a ^ 2)⁻¹ - 8 * (Real.log a / a ^ 2) - 4 * (Real.log a / a ^ 4)) atTop
      (𝓝 (-2 - 2 * 0 - 8 * 0 - 4 * 0)) :=
    ((tendsto_const_nhds.sub ((tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2)).const_mul 2)).sub
      (tendsto_log_div_sq_atTop.const_mul 8)).sub (tendsto_log_div_pow_four_atTop.const_mul 4)
  have hden : Tendsto (fun a : ℝ ↦ (1 + (a ^ 2)⁻¹) ^ 2) atTop (𝓝 ((1 + 0) ^ 2)) :=
    (tendsto_const_nhds.add (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2))).pow 2
  have hlim := hnum.div hden (by norm_num)
  have hlim0 : ((-2 - 2 * (0 : ℝ) - 8 * 0 - 4 * 0) / (1 + 0) ^ 2) = -2 := by norm_num
  rw [hlim0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have hd5 : (a - -a) * (a * -a - 1) ^ 2 ≠ 0 := by
    have : 0 < a := lt_trans zero_lt_one ha
    nlinarith [sq_pos_of_pos (show 0 < a ^ 2 + 1 by positivity)]
  have hlog : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]
    norm_num
  simp only [lambda5_apply, hlog]
  rw [Pi.div_apply, div_sub' hd5]
  refine div_eq_div_mul_pow (z := a ^ 4) (by positivity) (by positivity) hd5 ?_
  field_simp
  ring

/-- Asymptotic equivalence `λ₅(a, -a) / (4 log a + a²) → 1` as `a → +∞` (Eq. (38)). -/
theorem tendsto_lambda5_div_asymptotic :
    Tendsto (fun a : ℝ ↦ lambda5 a (-a) / (4 * Real.log a + a ^ 2)) atTop (𝓝 1) := by
  have hq : Tendsto (fun a : ℝ ↦ (lambda5 a (-a) - (4 * Real.log a + a ^ 2)) /
      (4 * Real.log a + a ^ 2)) atTop (𝓝 0) := by
    have hinv : Tendsto (fun a : ℝ ↦ (4 * Real.log a + a ^ 2)⁻¹) atTop (𝓝 0) := by
      have hsub : Tendsto (fun a : ℝ ↦ (4 * (Real.log a / a ^ 2) + 1)⁻¹ * (a ^ 2)⁻¹) atTop
          (𝓝 ((4 * 0 + 1)⁻¹ * 0)) :=
        (((tendsto_log_div_sq_atTop.const_mul 4).add tendsto_const_nhds).inv₀ (by norm_num)).mul
          (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 2))
      have h0 : ((4 * 0 + 1)⁻¹ * (0 : ℝ)) = 0 := by norm_num
      rw [h0] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
      have ha0 : a ≠ 0 := by linarith
      have hlog : 0 < Real.log a := Real.log_pos ha
      have hne1 : 4 * (Real.log a / a ^ 2) + 1 ≠ 0 := by positivity
      refine eq_inv_of_mul_eq_one_left ?_
      field_simp [hne1]
    simpa [div_eq_mul_inv] using tendsto_lambda5_sub_asymptotic.mul hinv
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).add hq
  rw [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have hlog : 0 < Real.log a := Real.log_pos ha
  have hne : 4 * Real.log a + a ^ 2 ≠ 0 := by positivity
  field_simp
  ring

/-- Cancellation of subleading constants: `λ₄(a, -a) - λ₅(a, -a) + 2 a² → 0` as `a → +∞`. -/
theorem tendsto_lambda4_sub_lambda5_add_two_sq :
    Tendsto (fun a : ℝ ↦ (lambda4 a (-a) - lambda5 a (-a)) + 2 * a ^ 2) atTop (𝓝 0) := by
  have h := tendsto_lambda4_sub_asymptotic.sub tendsto_lambda5_sub_asymptotic
  rw [sub_self] at h
  refine h.congr fun a ↦ ?_
  ring

/-- Exact formula `λ₆(a, -a) = -4 a³ log a` for `0 < a` (Eq. (38)). -/
theorem lambda6_symm_eq (a : ℝ) (ha : 0 < a) :
    lambda6 a (-a) = -4 * a ^ 3 * Real.log a := by
  have hlog : Real.log (a ^ 2) = 2 * Real.log a := by
    rw [Real.log_pow]
    norm_num
  have _ := ha
  simp only [lambda6_apply, hlog]
  ring

/-- Along `b = -a` (`1 < a`), `(A, B) = (staggeredLargeA a, -staggeredLargeA a)` solves both
conic equilibrium equations `(31a)` and `(31b)` identically. -/
theorem staggeredLargeA_solves_conicSystem {a : ℝ} (ha : 1 < a) :
    conicPoly1 a (-a) (staggeredLargeA a) (-staggeredLargeA a) = 0 ∧
      conicPoly2 a (-a) (staggeredLargeA a) (-staggeredLargeA a) = 0 := by
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have ha2_sub : a ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have ha2_add : a ^ 2 + 1 ≠ 0 := by positivity
  have hden : lambda4 a (-a) - lambda5 a (-a) ≠ 0 := ne_of_lt (lambda4_sub_lambda5_symm_neg ha)
  have h1 : conicPoly1 a (-a) (staggeredLargeA a) (-staggeredLargeA a) = 0 := by
    simp only [conicPoly1_apply, lambda1_apply, lambda3_symm_eq_lambda2, staggeredLargeA_apply]
    field_simp
    ring
  have hmu1 : mu1 a (-a) = -lambda2 a (-a) := by
    simp only [mu1_apply, lambda2_apply]
    field_simp
    ring
  have hmu3 : mu3 a (-a) = -lambda2 a (-a) := by
    simp only [mu3_apply, lambda2_apply]
    field_simp
    ring
  have hmu4 : mu4 a (-a) = lambda5 a (-a) := by
    simp only [mu4_apply, lambda5_apply]
    field_simp
    ring
  have hmu5 : mu5 a (-a) = lambda4 a (-a) := by
    simp only [mu5_apply, lambda4_apply]
    field_simp
  have hmu6 : mu6 a (-a) = -lambda6 a (-a) := by
    simp only [mu6_apply, lambda6_apply]
    ring
  have h2 : conicPoly2 a (-a) (staggeredLargeA a) (-staggeredLargeA a) = 0 := by
    simp only [conicPoly2_apply, hmu1, mu2_apply, hmu3, hmu4, hmu5, hmu6, staggeredLargeA_apply]
    field_simp
    ring
  exact ⟨h1, h2⟩

/-- Asymptotic dipole growth law `A / (-2 a log a) → 1` as `a → +∞` (, Eq. (41)). -/
theorem tendsto_staggeredLargeA_div :
    Tendsto (fun a : ℝ ↦ staggeredLargeA a / (-2 * a * Real.log a)) atTop (𝓝 1) := by
  have hnum : Tendsto (fun a : ℝ ↦ (1 - (a ^ 4)⁻¹) ^ 2) atTop (𝓝 ((1 - 0) ^ 2)) :=
    (tendsto_const_nhds.sub (tendsto_inv_pow_atTop (by norm_num : 1 ≤ 4))).pow 2
  have hlim := hnum.div tendsto_largeA_inv_den_atTop one_ne_zero
  have hlim0 : ((1 - (0 : ℝ)) ^ 2 / 1) = 1 := by norm_num
  rw [hlim0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have hlog : Real.log a ≠ 0 := ne_of_gt (Real.log_pos ha)
  have hden1 := largeA_den_ne_zero ha
  have h2alog : -2 * a * Real.log a ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha0) hlog
  rw [staggeredLargeA_eq ha, Pi.div_apply, div_div]
  refine div_eq_div_mul_pow (z := a ^ 8) (by positivity) (largeA_inv_den_ne_zero ha)
    (mul_ne_zero hden1 h2alog) ?_
  field_simp
  ring

private lemma tendsto_shift_real_remainder :
    Tendsto (fun a : ℝ ↦
      -4 * Real.log a - 2 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1)) atTop (𝓝 0) := by
  have hnum : Tendsto (fun a : ℝ ↦
      -4 * (Real.log a / a ^ 4) + 4 * (Real.log a / a ^ 8) +
        32 * (Real.log a / a ^ 2) ^ 2) atTop
      (𝓝 (-4 * 0 + 4 * 0 + 32 * 0 ^ 2)) :=
    ((tendsto_log_div_pow_four_atTop.const_mul (-4)).add
      (tendsto_log_div_pow_eight_atTop.const_mul 4)).add
      ((tendsto_log_div_sq_atTop.pow 2).const_mul 32)
  have hlim := hnum.div tendsto_largeA_inv_den_atTop one_ne_zero
  have hlim0 : ((-4 * 0 + 4 * 0 + 32 * (0 : ℝ) ^ 2) / 1) = 0 := by norm_num
  rw [hlim0] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have ha4 : a ^ 4 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have hden1 := largeA_den_ne_zero ha
  have hrhs : -4 * Real.log a - 2 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1) =
      (-4 * Real.log a * (8 * a ^ 4 * Real.log a - a ^ 8 + 1) -
        4 * a ^ 4 * Real.log a * (a ^ 4 - 1)) / (8 * a ^ 4 * Real.log a - a ^ 8 + 1) := by
    rw [staggeredLargeA_eq ha, mul_div_assoc', div_mul_eq_mul_div, div_div,
      sub_div' (mul_ne_zero hden1 ha4), div_eq_div_iff (mul_ne_zero hden1 ha4) hden1]
    ring
  rw [Pi.div_apply, hrhs]
  refine div_eq_div_mul_pow (z := a ^ 8) (by positivity) (largeA_inv_den_ne_zero ha) hden1 ?_
  field_simp
  ring

/-- Asymptotic behavior of the canonical shift `d(a) + π + i(1 + 3 log a) → 0` as `a → +∞`
(Eq. (45)). -/
theorem tendsto_canonicalShift_asymp :
    Tendsto (fun a : ℝ ↦
      canonicalShift a (-a) (staggeredLargeA a) (-staggeredLargeA a) +
        (Real.pi : ℂ) + Complex.I * (1 + 3 * (Real.log a : ℂ))) atTop (𝓝 0) := by
  have hrem : Tendsto (fun a : ℝ ↦
      -Complex.I * ((-4 * Real.log a - 2 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1) : ℝ) : ℂ))
      atTop (𝓝 (-Complex.I * ((0 : ℝ) : ℂ))) :=
    (Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_shift_real_remainder).const_mul
      (-Complex.I)
  simp only [Complex.ofReal_zero, mul_zero] at hrem
  refine hrem.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha2_sub : a ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have ha2_add : a ^ 2 + 1 ≠ 0 := by positivity
  have ha4_sub : a ^ 4 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have hlog : Complex.log (1 / (a : ℂ)) = (-Real.log a : ℂ) := by
    have h1 : (1 / (a : ℂ)) = ((a⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [h1, ← Complex.ofReal_log (inv_nonneg.mpr (le_of_lt (lt_trans zero_lt_one ha))),
      Real.log_inv, Complex.ofReal_neg]
  simp only [canonicalShift_apply, hlog, add_assoc]
  push_cast
  have halg :
      (staggeredLargeA a : ℂ) * (a : ℂ) / (1 - (a : ℂ) ^ 2) +
        -(staggeredLargeA a : ℂ) * (a : ℂ) / (1 - (a : ℂ) * -(a : ℂ)) =
      -2 * (staggeredLargeA a : ℂ) * (a : ℂ) ^ 3 / ((a : ℂ) ^ 4 - 1) := by
    have hd1 : (1 : ℂ) - (a : ℂ) ^ 2 ≠ 0 := by
      have : -(a ^ 2 - 1) ≠ 0 := neg_ne_zero.mpr ha2_sub
      have hcast : ((-(a ^ 2 - 1) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast this
      convert hcast using 1
      push_cast
      ring
    have hd2 : (1 : ℂ) - (a : ℂ) * -(a : ℂ) ≠ 0 := by
      have hcast : ((a ^ 2 + 1 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast ha2_add
      convert hcast using 1
      push_cast
      ring
    have hd4 : (a : ℂ) ^ 4 - 1 ≠ 0 := by exact_mod_cast ha4_sub
    rw [div_add_div _ _ hd1 hd2, div_eq_div_iff (mul_ne_zero hd1 hd2) hd4]
    ring
  rw [halg]
  ring

private lemma tendsto_dipole_pole_sum_sub_four_log {ζ : ℂ} :
    Tendsto (fun a : ℝ ↦
      (staggeredLargeA a : ℂ) / (ζ - (a : ℂ)) +
        (-staggeredLargeA a : ℂ) / (ζ - (-a : ℂ)) - 4 * (Real.log a : ℂ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun a : ℝ ↦
      -2 * staggeredLargeA a / a - 4 * Real.log a) atTop (𝓝 0) := by
    have hnum : Tendsto (fun a : ℝ ↦
        -8 * (Real.log a / a ^ 4) + 8 * (Real.log a / a ^ 8) +
          32 * (Real.log a / a ^ 2) ^ 2) atTop
        (𝓝 (-8 * 0 + 8 * 0 + 32 * 0 ^ 2)) :=
      ((tendsto_log_div_pow_four_atTop.const_mul (-8)).add
        (tendsto_log_div_pow_eight_atTop.const_mul 8)).add
        ((tendsto_log_div_sq_atTop.pow 2).const_mul 32)
    have hlim := hnum.div tendsto_largeA_inv_den_atTop one_ne_zero
    have hlim0 : ((-8 * 0 + 8 * 0 + 32 * (0 : ℝ) ^ 2) / 1) = 0 := by norm_num
    rw [hlim0] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
    have hden1 := largeA_den_ne_zero ha
    have hrhs : -2 * staggeredLargeA a / a - 4 * Real.log a =
        (-4 * Real.log a * (a ^ 4 - 1) ^ 2 -
          4 * Real.log a * (8 * a ^ 4 * Real.log a - a ^ 8 + 1)) /
        (8 * a ^ 4 * Real.log a - a ^ 8 + 1) := by
      rw [staggeredLargeA_eq ha, mul_div_assoc', div_div,
        div_sub' (mul_ne_zero hden1 ha0), div_eq_div_iff (mul_ne_zero hden1 ha0) hden1]
      ring
    rw [Pi.div_apply, hrhs]
    refine div_eq_div_mul_pow (z := a ^ 8) (by positivity) (largeA_inv_den_ne_zero ha) hden1 ?_
    field_simp
    ring
  have h1c : Tendsto (fun a : ℝ ↦ ((-2 * staggeredLargeA a / a - 4 * Real.log a : ℝ) : ℂ))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp h1
  have hinv_c : Tendsto (fun a : ℝ ↦ ((a⁻¹ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_inv_atTop_zero
  have hratio : Tendsto (fun a : ℝ ↦ (1 : ℂ) / (1 - ζ ^ 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2)) atTop
      (𝓝 ((1 : ℂ) / (1 - ζ ^ 2 * 0 ^ 2))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub ((hinv_c.pow 2).const_mul (ζ ^ 2)))
      (by norm_num)
  have hratio0 : ((1 : ℂ) / (1 - ζ ^ 2 * (0 : ℂ) ^ 2)) = 1 := by norm_num
  rw [hratio0] at hratio
  have hrem2 : Tendsto (fun a : ℝ ↦
      4 * ((Real.log a / a ^ 2 : ℝ) : ℂ) *
        (ζ ^ 2 / (1 - ζ ^ 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2))) atTop (𝓝 0) := by
    have hlog2_c : Tendsto (fun a : ℝ ↦ ((Real.log a / a ^ 2 : ℝ) : ℂ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Complex.ofReal_zero] using
        Complex.continuous_ofReal.continuousAt.tendsto.comp tendsto_log_div_sq_atTop
    have hfac : Tendsto (fun a : ℝ ↦ ζ ^ 2 * (1 / (1 - ζ ^ 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2))) atTop
        (𝓝 (ζ ^ 2 * 1)) := hratio.const_mul (ζ ^ 2)
    have hfac' : Tendsto (fun a : ℝ ↦ ζ ^ 2 / (1 - ζ ^ 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2)) atTop
        (𝓝 (ζ ^ 2 * 1)) := by
      simpa only [mul_one_div] using hfac
    have hp := (hlog2_c.const_mul (4 : ℂ)).mul hfac'
    simpa only [mul_zero, zero_mul] using hp
  have htot := (h1c.mul hratio).add hrem2
  rw [zero_mul, zero_add] at htot
  refine htot.congr' ?_
  have hnorm : Tendsto (fun a : ℝ ↦ ‖(a : ℂ)‖) atTop atTop := by
    simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  have hev_norm : ∀ᶠ a : ℝ in atTop, ‖ζ‖ < ‖(a : ℂ)‖ :=
    hnorm.eventually (eventually_gt_atTop ‖ζ‖)
  filter_upwards [eventually_gt_atTop (1 : ℝ), hev_norm] with a ha hζa
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hne1 : ζ - (a : ℂ) ≠ 0 := by
    intro h0
    have : ζ = (a : ℂ) := sub_eq_zero.mp h0
    rw [this] at hζa
    exact lt_irrefl _ hζa
  have hne2 : ζ - (-a : ℂ) ≠ 0 := by
    intro h0
    have : ζ = -(a : ℂ) := sub_eq_zero.mp h0
    rw [this, norm_neg] at hζa
    exact lt_irrefl _ hζa
  have hne_a2_ζ2 : (a : ℂ) ^ 2 - ζ ^ 2 ≠ 0 := by
    intro h0
    have hfac : ((a : ℂ) - ζ) * ((a : ℂ) + ζ) = 0 := by linear_combination h0
    rcases mul_eq_zero.mp hfac with hsub | hadd
    · exact hne1 (by linear_combination -hsub)
    · exact hne2 (by linear_combination hadd)
  have hne_sq : 1 - ζ ^ 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2 ≠ 0 := by
    intro h0
    have hmul := congrArg (fun x ↦ x * (a : ℂ) ^ 2) h0
    have heq : (1 - ζ ^ 2 * ((a⁻¹ : ℝ) : ℂ) ^ 2) * (a : ℂ) ^ 2 = (a : ℂ) ^ 2 - ζ ^ 2 := by
      push_cast
      field_simp
    rw [heq, zero_mul] at hmul
    exact hne_a2_ζ2 hmul
  push_cast at hne_sq ⊢
  field_simp
  ring

/-- Conformal mapping asymptotic `Z(ζ) - (i log(ζ a) - i) → 0` as `a → +∞` for `ζ ∈ slitPlane`
(, Eqs. (42)–(46)). -/
theorem tendsto_vortexConformalMap_asymp {ζ : ℂ} (hζ : ζ ∈ Complex.slitPlane) :
    Tendsto (fun a : ℝ ↦
      vortexConformalMap a (-a) (staggeredLargeA a) (-staggeredLargeA a)
        (canonicalShift a (-a) (staggeredLargeA a) (-staggeredLargeA a) + (Real.pi : ℂ)) ζ -
        (Complex.I * Complex.log (ζ * (a : ℂ)) - Complex.I)) atTop (𝓝 0) := by
  have hζ0 : ζ ≠ 0 := Complex.slitPlane_ne_zero hζ
  have htot := tendsto_canonicalShift_asymp.add
    (tendsto_dipole_pole_sum_sub_four_log (ζ := ζ).const_mul Complex.I)
  rw [mul_zero, add_zero] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  have hlog : Complex.log (ζ * (a : ℂ)) = Complex.log ζ + (Real.log a : ℂ) := by
    rw [Complex.log_mul_ofReal a ha ζ hζ0, add_comm]
  simp only [vortexConformalMap_apply, hlog]
  push_cast
  ring

/-- Exact horizontal vortex offset `z_b - z_a = -π` along `b = -a`, `B = -A` (`0 < a`, `a ≠ 1`)
under principal branch `Complex.log`, showing vanishing vertical aspect ratio `λ = 0`
(Eqs. (47)–(48)). -/
theorem vortexPosB_sub_vortexPosA_symm_eq {a : ℝ} (ha : 0 < a) (ha1 : a ≠ 1) (A : ℝ) (d : ℂ) :
    vortexPosB a (-a) A (-A) d - vortexPosA a (-a) A (-A) d = -(Real.pi : ℂ) := by
  have ha0 : a ≠ 0 := ne_of_gt ha
  have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have ha2_sub_r : a ^ 2 - 1 ≠ 0 := by
    intro h0
    rcases sq_eq_one_iff.mp (sub_eq_zero.mp h0) with rfl | rfl
    · exact ha1 rfl
    · linarith
  have ha2_sub : (a : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast ha2_sub_r
  have ha2_add : (a : ℂ) ^ 2 + 1 ≠ 0 := by
    have : a ^ 2 + 1 ≠ 0 := by positivity
    exact_mod_cast this
  have hlog_neg : Complex.log (1 / -(a : ℂ)) =
      Complex.log (1 / (a : ℂ)) + (Real.pi : ℂ) * Complex.I := by
    have h1 : (1 / -(a : ℂ)) = (-1 : ℂ) * ((a⁻¹ : ℝ) : ℂ) := by push_cast; ring
    have h2 : (1 / (a : ℂ)) = ((a⁻¹ : ℝ) : ℂ) := by push_cast; ring
    rw [h1, h2, Complex.log_mul_ofReal a⁻¹ (inv_pos.mpr ha) (-1) (by norm_num),
      Complex.log_neg_one, ← Complex.ofReal_log (inv_nonneg.mpr (le_of_lt ha)), add_comm]
  simp only [vortexPosB_apply, vortexPosA_apply, vortexConformalMap_apply, add_assoc]
  push_cast
  rw [hlog_neg]
  have hpole :
      (A : ℂ) / (1 / -(a : ℂ) - (a : ℂ)) + -(A : ℂ) / (1 / -(a : ℂ) - -(a : ℂ)) =
      (A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) + -(A : ℂ) / (1 / (a : ℂ) - -(a : ℂ)) := by
    have hd1 : 1 / -(a : ℂ) - (a : ℂ) ≠ 0 := by
      have : 1 / -(a : ℂ) - (a : ℂ) = -((a : ℂ) ^ 2 + 1) / (a : ℂ) := by field_simp; ring
      rw [this]
      exact div_ne_zero (neg_ne_zero.mpr ha2_add) ha_c
    have hd2 : 1 / -(a : ℂ) - -(a : ℂ) ≠ 0 := by
      have : 1 / -(a : ℂ) - -(a : ℂ) = ((a : ℂ) ^ 2 - 1) / (a : ℂ) := by field_simp; ring
      rw [this]
      exact div_ne_zero ha2_sub ha_c
    have hd3 : 1 / (a : ℂ) - (a : ℂ) ≠ 0 := by
      have : 1 / (a : ℂ) - (a : ℂ) = -((a : ℂ) ^ 2 - 1) / (a : ℂ) := by field_simp; ring
      rw [this]
      exact div_ne_zero (neg_ne_zero.mpr ha2_sub) ha_c
    have hd4 : 1 / (a : ℂ) - -(a : ℂ) ≠ 0 := by
      have : 1 / (a : ℂ) - -(a : ℂ) = ((a : ℂ) ^ 2 + 1) / (a : ℂ) := by field_simp; ring
      rw [this]
      exact div_ne_zero ha2_add ha_c
    rw [div_add_div _ _ hd1 hd2, div_add_div _ _ hd3 hd4,
      div_eq_div_iff (mul_ne_zero hd1 hd2) (mul_ne_zero hd3 hd4)]
    field_simp
    ring
  rw [hpole]
  calc
    Complex.I * (Complex.log (1 / (a : ℂ)) + (Real.pi : ℂ) * Complex.I +
        ((A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) + -(A : ℂ) / (1 / (a : ℂ) - -(a : ℂ)))) + d -
      (Complex.I * (Complex.log (1 / (a : ℂ)) + ((A : ℂ) / (1 / (a : ℂ) - (a : ℂ)) +
        -(A : ℂ) / (1 / (a : ℂ) - -(a : ℂ)))) + d)
      = (Real.pi : ℂ) * Complex.I ^ 2 := by ring
    _ = -(Real.pi : ℂ) := by rw [Complex.I_sq]; ring

/-- Exact horizontal vortex offset `z_b - z_a = π` along `b = -a`, `B = -A` in the paper's
staggered convention `a < -1` (`a < 0`, `a ≠ -1`, `b = -a > 1`, Eqs. (47)–(48)). -/
theorem vortexPosB_sub_vortexPosA_neg_symm_eq {a : ℝ} (ha : a < 0) (ha1 : a ≠ -1) (A : ℝ)
    (d : ℂ) :
    vortexPosB a (-a) A (-A) d - vortexPosA a (-a) A (-A) d = (Real.pi : ℂ) := by
  have hpos : 0 < -a := neg_pos.mpr ha
  have hne1 : -a ≠ 1 := fun h ↦ ha1 (by linarith)
  have h := vortexPosB_sub_vortexPosA_symm_eq hpos hne1 (-A) d
  simp only [neg_neg] at h
  have h1 : vortexPosB a (-a) A (-A) d = vortexPosA (-a) a (-A) A d := by
    simp only [vortexPosB_apply, vortexPosA_apply, vortexConformalMap_apply]
    push_cast
    ring
  have h2 : vortexPosA a (-a) A (-A) d = vortexPosB (-a) a (-A) A d := by
    simp only [vortexPosB_apply, vortexPosA_apply, vortexConformalMap_apply]
    push_cast
    ring
  rw [h1, h2]
  linear_combination -h

/-- Asymptotic vortex separation `z_b - z_a → -π` as `a → +∞` (`|Re(z_b - z_a)| = π` and
vanishing aspect ratio `λ → 0`, Eqs. (47)–(48)). -/
theorem tendsto_vortexPos_separation :
    Tendsto (fun a : ℝ ↦
      vortexPosB a (-a) (staggeredLargeA a) (-staggeredLargeA a)
        (canonicalShift a (-a) (staggeredLargeA a) (-staggeredLargeA a)) -
      vortexPosA a (-a) (staggeredLargeA a) (-staggeredLargeA a)
        (canonicalShift a (-a) (staggeredLargeA a) (-staggeredLargeA a))) atTop
      (𝓝 (-(Real.pi : ℂ))) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  exact (vortexPosB_sub_vortexPosA_symm_eq (lt_trans zero_lt_one ha) (ne_of_gt ha) _ _).symm

/-- Asymptotic vortex separation `z_b - z_a → π` as `a → -∞` (`a < -1`, `b = -a > 1`,
Eqs. (47)–(48)). -/
theorem tendsto_vortexPos_separation_atBot :
    Tendsto (fun a : ℝ ↦
      vortexPosB a (-a) (staggeredLargeA a) (-staggeredLargeA a)
        (canonicalShift a (-a) (staggeredLargeA a) (-staggeredLargeA a)) -
      vortexPosA a (-a) (staggeredLargeA a) (-staggeredLargeA a)
        (canonicalShift a (-a) (staggeredLargeA a) (-staggeredLargeA a))) atBot
      (𝓝 (Real.pi : ℂ)) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_lt_atBot (-1 : ℝ)] with a ha
  exact (vortexPosB_sub_vortexPosA_neg_symm_eq (lt_trans ha (by norm_num)) (ne_of_lt ha) _ _).symm

/-- Exact circulation symmetry `Γ_b(a, -a, A, -A) = Γ_a(a, -a, A, -A)` along `b = -a`, `B = -A`
(Eqs. (48)–(49)). -/
theorem vortexCirculationB_symm_eq_vortexCirculationA (a A : ℝ) :
    vortexCirculationB a (-a) A (-A) = vortexCirculationA a (-a) A (-A) := by
  simp only [vortexCirculationB_apply, vortexCirculationA_apply, vortexConformalMapDeriv_apply]
  push_cast
  ring

/-- Asymptotic circulation `Γ_a / (-2 π log a) → 1` as `a → +∞` (,
Eqs. (48)–(49)). -/
theorem tendsto_vortexCirculationA_div :
    Tendsto (fun a : ℝ ↦
      vortexCirculationA a (-a) (staggeredLargeA a) (-staggeredLargeA a) /
        (-2 * (Real.pi : ℂ) * (Real.log a : ℂ))) atTop (𝓝 1) := by
  have hcorr : Tendsto (fun a : ℝ ↦
      1 - 4 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1) ^ 2) atTop (𝓝 1) := by
    have hfrac : Tendsto (fun a : ℝ ↦
        (-8 * (Real.log a / a ^ 4)) / (1 - (a ^ 8)⁻¹ - 8 * (Real.log a / a ^ 4))) atTop
        (𝓝 ((-8 * 0) / 1)) :=
      (tendsto_log_div_pow_four_atTop.const_mul (-8)).div tendsto_largeA_inv_den_atTop one_ne_zero
    have hfrac0 : ((-8 * (0 : ℝ)) / 1) = 0 := by norm_num
    rw [hfrac0] at hfrac
    have hsub := tendsto_const_nhds (x := (1 : ℝ)).sub hfrac
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
    have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
    have ha4 : a ^ 4 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
    have hden1 := largeA_den_ne_zero ha
    have hrhs : 4 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1) ^ 2 =
        (8 * a ^ 4 * Real.log a) / (8 * a ^ 4 * Real.log a - a ^ 8 + 1) := by
      rw [staggeredLargeA_eq ha]
      field_simp [hden1, ha4]
      ring
    congr 1
    rw [hrhs]
    refine div_eq_div_mul_pow (z := a ^ 8) (by positivity) (largeA_inv_den_ne_zero ha) hden1 ?_
    field_simp [hden1]
    ring
  have hreal : Tendsto (fun a : ℝ ↦
      (staggeredLargeA a / (-2 * a * Real.log a)) *
        (1 - 4 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1) ^ 2)) atTop (𝓝 (1 * 1)) :=
    tendsto_staggeredLargeA_div.mul hcorr
  rw [mul_one] at hreal
  have hcomp : Tendsto (fun a : ℝ ↦
      (((staggeredLargeA a / (-2 * a * Real.log a)) *
        (1 - 4 * staggeredLargeA a * a ^ 3 / (a ^ 4 - 1) ^ 2) : ℝ) : ℂ)) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Complex.ofReal_one] using
      Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hcomp.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with a ha
  have ha0 : a ≠ 0 := ne_of_gt (lt_trans zero_lt_one ha)
  have ha2_sub : a ^ 2 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have ha2_add : a ^ 2 + 1 ≠ 0 := by positivity
  have ha4_sub : a ^ 4 - 1 ≠ 0 := ne_of_gt (sub_pos.mpr (one_lt_pow₀ ha (by norm_num)))
  have hlog : Real.log a ≠ 0 := ne_of_gt (Real.log_pos ha)
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  simp only [vortexCirculationA_apply, vortexConformalMapDeriv_apply, one_div_one_div]
  push_cast
  have ha_c : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have hd_sub : 1 / (a : ℂ) - (a : ℂ) ≠ 0 := by
    have : 1 / (a : ℂ) - (a : ℂ) = -((a : ℂ) ^ 2 - 1) / (a : ℂ) := by field_simp; ring
    rw [this]
    have : (a : ℂ) ^ 2 - 1 ≠ 0 := by exact_mod_cast ha2_sub
    exact div_ne_zero (neg_ne_zero.mpr this) ha_c
  have hd_add : 1 / (a : ℂ) - -(a : ℂ) ≠ 0 := by
    have : 1 / (a : ℂ) - -(a : ℂ) = ((a : ℂ) ^ 2 + 1) / (a : ℂ) := by field_simp; ring
    rw [this]
    have : (a : ℂ) ^ 2 + 1 ≠ 0 := by exact_mod_cast ha2_add
    exact div_ne_zero this ha_c
  have hd4_c : (a : ℂ) ^ 4 - 1 ≠ 0 := by exact_mod_cast ha4_sub
  have hd4_2 : ((a : ℂ) ^ 4 - 1) ^ 2 ≠ 0 := pow_ne_zero 2 hd4_c
  have hpi_c : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi
  have hlog_c : (Real.log a : ℂ) ≠ 0 := by exact_mod_cast hlog
  have hsub2 : (a : ℂ) - (staggeredLargeA a : ℂ) / (1 / (a : ℂ) - (a : ℂ)) ^ 2 -
      -(staggeredLargeA a : ℂ) / (1 / (a : ℂ) - -(a : ℂ)) ^ 2 =
      ((a : ℂ) - 4 * (staggeredLargeA a : ℂ) * (a : ℂ) ^ 4 / ((a : ℂ) ^ 4 - 1) ^ 2) := by
    have hd_sub2 : (1 / (a : ℂ) - (a : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hd_sub
    have hd_add2 : (1 / (a : ℂ) - -(a : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hd_add
    rw [sub_sub, div_add_div _ _ hd_sub2 hd_add2, sub_div' (mul_ne_zero hd_sub2 hd_add2),
      sub_div' hd4_2, div_eq_div_iff (mul_ne_zero hd_sub2 hd_add2) hd4_2]
    field_simp
    ring
  rw [hsub2]
  have hden_l : (a : ℂ) ^ 2 * (-2 * (Real.pi : ℂ) * (Real.log a : ℂ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 ha_c)
      (mul_ne_zero (mul_ne_zero (by norm_num) hpi_c) hlog_c)
  have hden_r : -2 * (a : ℂ) * (Real.log a : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) ha_c) hlog_c
  rw [div_div, div_mul_eq_mul_div, div_eq_div_iff hden_r hden_l]
  calc
    (staggeredLargeA a : ℂ) *
          (1 - 4 * (staggeredLargeA a : ℂ) * (a : ℂ) ^ 3 / ((a : ℂ) ^ 4 - 1) ^ 2) *
          ((a : ℂ) ^ 2 * (-2 * (Real.pi : ℂ) * (Real.log a : ℂ)))
      = ((Real.pi : ℂ) * (staggeredLargeA a : ℂ) *
          ((a : ℂ) - 4 * (staggeredLargeA a : ℂ) * (a : ℂ) ^ 4 / ((a : ℂ) ^ 4 - 1) ^ 2) *
          (-2 * (a : ℂ) * (Real.log a : ℂ))) := by
        field_simp [hd4_2]
    _ = -(Complex.I ^ 2) * ((Real.pi : ℂ) * (staggeredLargeA a : ℂ) *
          ((a : ℂ) - 4 * (staggeredLargeA a : ℂ) * (a : ℂ) ^ 4 / ((a : ℂ) ^ 4 - 1) ^ 2) *
          (-2 * (a : ℂ) * (Real.log a : ℂ))) := by rw [Complex.I_sq]; ring
    _ = -(Complex.I * (Real.pi : ℂ) * (staggeredLargeA a : ℂ) *
          (Complex.I * ((a : ℂ) - 4 * (staggeredLargeA a : ℂ) * (a : ℂ) ^ 4 /
            ((a : ℂ) ^ 4 - 1) ^ 2))) * (-2 * (a : ℂ) * (Real.log a : ℂ)) := by ring

/-- Asymptotic circulation `Γ_b / (-2 π log a) → 1` as `a → +∞` (,
Eqs. (48)–(49)). -/
theorem tendsto_vortexCirculationB_div :
    Tendsto (fun a : ℝ ↦
      vortexCirculationB a (-a) (staggeredLargeA a) (-staggeredLargeA a) /
        (-2 * (Real.pi : ℂ) * (Real.log a : ℂ))) atTop (𝓝 1) := by
  simpa only [vortexCirculationB_symm_eq_vortexCirculationA] using tendsto_vortexCirculationA_div

/-- Subharmonic pairing limit `Γ_a / Γ_b → 1` as `a → +∞` showing the two staggered vortex rows
coalesce into a single `π`-periodic row of identical vortices (Eqs. (48)–(49)). -/
theorem tendsto_vortexCirculation_ratio :
    Tendsto (fun a : ℝ ↦
      vortexCirculationA a (-a) (staggeredLargeA a) (-staggeredLargeA a) /
        vortexCirculationB a (-a) (staggeredLargeA a) (-staggeredLargeA a)) atTop (𝓝 1) := by
  have hev_ne : ∀ᶠ a : ℝ in atTop,
      vortexCirculationA a (-a) (staggeredLargeA a) (-staggeredLargeA a) ≠ 0 := by
    have hev_div := tendsto_vortexCirculationA_div.eventually (eventually_ne_nhds one_ne_zero)
    filter_upwards [hev_div] with a ha h0
    rw [h0, zero_div] at ha
    exact ha rfl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hev_ne] with a ha
  rw [vortexCirculationB_symm_eq_vortexCirculationA, div_self ha]

end LargeParameterStaggered

section SourceDiscrepancyCounterexamples

/-- Counterexample to the misprinted `+ B ζ / (1 - ζ b)` term in Eq. (24) at line 628 of
`multiple_vortices_submitted.tex`: at the admissible parameters `(a, b, A, B) = (-2, 3, 1, 1)`
and `ζ = 1/2`, `discComplexVelocity` has `- (B * ζ / (1 - b * ζ)) = 1`, whereas the printed
`+ (B * ζ / (1 - b * ζ))` differs by `-2` (overall velocity differs by `1`). -/
theorem line628_discComplexVelocity_split_a_counterexample :
    IsAdmissibleParams (-2) 3 ∧
      discComplexVelocity (-2) 3 1 1 (1 / 2 : ℂ) ≠
        -(1 / 2 : ℂ) *
          ((Real.log (‖(1 / 2 : ℂ)‖ ^ 2) : ℂ) + (1 : ℂ) / (starRingEnd ℂ (1 / 2 : ℂ) - (-2 : ℂ)) +
            (1 : ℂ) / (starRingEnd ℂ (1 / 2 : ℂ) - (3 : ℂ)) +
            (1 : ℂ) / (-2 : ℂ) +
            ((1 : ℂ) / (-2 : ℂ) ^ 2) * (1 / ((1 / 2 : ℂ) - 1 / (-2 : ℂ))) +
            (1 : ℂ) * (1 / 2 : ℂ) / (1 - (3 : ℂ) * (1 / 2 : ℂ))) := by
  refine ⟨?_, ?_⟩
  · rw [isAdmissibleParams_iff]
    norm_num
  · simp only [discComplexVelocity_apply]
    intro h
    set L : ℂ := (Real.log (‖(1 / 2 : ℂ)‖ ^ 2) : ℂ)
    have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      simp only [map_div₀, map_one, map_ofNat]
    rw [hconj] at h
    have hdiff := sub_eq_zero.mpr h
    norm_num at hdiff
    ring_nf at hdiff
    norm_num at hdiff

/-- Counterexample to the misprinted second denominator `1 - b^2` in Eq. (27b) at line 662 of
`multiple_vortices_submitted.tex`: at the admissible parameters `(a, b, A, B) = (-2, 3, 1, 0)`,
`desingularizedVelB` gives `log(1/9) + 8/35`, whereas substituting `1 - b^2` gives
`log(1/9) - 23/40`. -/
theorem erratum_line662_desingularizedVelB_counterexample :
    IsAdmissibleParams (-2) 3 ∧
      desingularizedVelB (-2) 3 1 0 ≠
        (Real.log (1 / (3 : ℝ) ^ 2) : ℂ) + (1 : ℂ) * (3 : ℂ) / (1 - (3 : ℂ) ^ 2) +
          (0 : ℂ) * (3 : ℂ) / (1 - (3 : ℂ) ^ 2) + (0 : ℂ) / (3 : ℂ) +
          ((0 : ℂ) / (3 : ℂ) ^ 2) *
            (vortexConformalMapDeriv2 (-2) 3 1 0 (1 / (3 : ℂ)) /
              (2 * vortexConformalMapDeriv (-2) 3 1 0 (1 / (3 : ℂ)))) +
          (1 : ℂ) / ((-2 : ℂ) - (3 : ℂ)) := by
  refine ⟨?_, ?_⟩
  · rw [isAdmissibleParams_iff]
    norm_num
  · simp only [desingularizedVelB_apply]
    push_cast
    intro h
    have hre := congrArg Complex.re h
    simp at hre
    norm_num at hre

/-- Counterexample to the inverted asymptote slope formula `(1 - b^2)/(a^2 - 1)` at line 830 of
`multiple_vortices_submitted.tex`: for `IsAdmissibleParams (-2) 3`, `-λ₂/λ₃ = -3/8 =
(1 - (-2)^2)/(3^2 - 1)`, which differs from `(1 - 3^2)/((-2)^2 - 1) = -8/3`. -/
theorem erratum_line830_asymptote_slope_counterexample :
    IsAdmissibleParams (-2) 3 ∧
      -lambda2 (-2) 3 / lambda3 (-2) 3 = (1 - (-2 : ℝ) ^ 2) / ((3 : ℝ) ^ 2 - 1) ∧
      -lambda2 (-2) 3 / lambda3 (-2) 3 ≠ (1 - (3 : ℝ) ^ 2) / ((-2 : ℝ) ^ 2 - 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [isAdmissibleParams_iff]
    norm_num
  · simp only [lambda2_apply, lambda3_apply]
    norm_num
  · simp only [lambda2_apply, lambda3_apply]
    norm_num

/-- Counterexample to the printed sign condition `a b > 0` for staggered vortices at line 967 of
`multiple_vortices_submitted.tex`: for `IsStaggeredParams (-2) 3` (`a = -2 < -1`, `b = 3 > 1`),
`(-2) * 3 = -6 < 0`. -/
theorem erratum_line967_staggered_sign_counterexample :
    IsStaggeredParams (-2) 3 ∧ (-2 : ℝ) * 3 < 0 ∧ ¬ (0 < (-2 : ℝ) * 3) := by
  rw [isStaggeredParams_iff]
  norm_num

/-- Counterexample to the duplicate `μ₂` label for `μ₁` in Eq. (A2) at line 1391 of
`multiple_vortices_submitted.tex`: at `IsAdmissibleParams (-2) 3`, `μ₁(-2, 3) ≠ 0` while
`μ₂(-2, 3) = 0`. -/
theorem erratum_line1391_appendix_mu1_label_counterexample :
    IsAdmissibleParams (-2) 3 ∧
      mu1 (-2) 3 ≠ 0 ∧ mu2 (-2) 3 = 0 ∧ mu1 (-2) 3 ≠ mu2 (-2) 3 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isAdmissibleParams_iff]
    norm_num
  · simp only [mu1_apply]
    norm_num
  · simp only [mu2_apply]
  · simp only [mu1_apply, mu2_apply]
    norm_num

end SourceDiscrepancyCounterexamples

end Papers.arxiv_2303_18030
