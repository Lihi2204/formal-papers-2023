module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Theorem2

/-!
# Sharpness of Theorem 2 for $\mathcal{K}^2_{b,c}$

Extremal witness `k2SharpRight`, membership in `InClassK2`, real-axis and imaginary-axis
logarithmic derivative evaluations, exact sharpness at `b = c = 0` for all ten subclasses, and
real right-boundary sharpness for the lemniscate, sine, nephroid, and sigmoid subclasses.

## Main declarations

- `Papers.arxiv_2305_16210.k2SharpRight`, `Papers.arxiv_2305_16210.k2SharpRight_mem_inClassK2`:
  extremal sharpness witness in `InClassK2 (b : ℂ) (c : ℂ)`.
- `Papers.arxiv_2305_16210.logDerivNormalized_k2SharpRight`,
  `Papers.arxiv_2305_16210.logDerivNormalized_k2SharpRight_zero_neg_I_mul`: boundary evaluations.
- `Papers.arxiv_2305_16210.starlikeRadius_*_zero` (all 10 cases) and
  `Papers.arxiv_2305_16210.starlikeRadius_*_of_real` (`L`, `sin`, `Ne`, `SG`): exact sharpness.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`),
Section 3 (`\label{theorem 2}`, `L595-871`) and `\label{K1-SL-sharp}`.

## Formalization Notes

None for the real/imaginary-axis extremal witness `k2SharpRight` here (`\label{K1-SL-sharp}` with
positive coefficients). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Extremal witness and logarithmic derivative evaluations -/

section Witness

/-- Extremal sharpness function for `InClassK2` (`\label{K1-SL-sharp}` with positive signs). -/
noncomputable def k2SharpRight (b c z : ℂ) : ℂ :=
  z * (1 + 2 * (2 * b - c) * z + z ^ 2) * (1 + 2 * c * z + z ^ 2) / (1 - z ^ 2) ^ 3

@[simp, grind =]
theorem k2SharpRight_apply (b c z : ℂ) : k2SharpRight b c z =
    z * (1 + 2 * (2 * b - c) * z + z ^ 2) * (1 + 2 * c * z + z ^ 2) / (1 - z ^ 2) ^ 3 := by
  rw [k2SharpRight]

private lemma differentiableOn_quad (a : ℂ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ 1 + a * w + w ^ 2) (Metric.ball 0 1) :=
  ((differentiableOn_const 1).add ((differentiableOn_const a).mul differentiableOn_id)).add
    (differentiableOn_id.pow 2)

private lemma hasDerivAt_quad (a z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ 1 + a * w + w ^ 2) (a + 2 * z) z :=
  ((((hasDerivAt_id' z).const_mul a).const_add 1).fun_add (hasDerivAt_pow 2 z)).congr_deriv
    (by simp)

private lemma hasDerivAt_one_sub_sq_cube (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ 3) (3 * (1 - z ^ 2) ^ 2 * -(2 * z)) z := by
  simpa using (((hasDerivAt_pow 2 z).const_sub 1).fun_pow 3)

private lemma mul_id_isNormalizedAnalytic {q : ℂ → ℂ}
    (hq_diff : DifferentiableOn ℂ q (Metric.ball 0 1)) (hq0 : q 0 = 1) :
    IsNormalizedAnalytic (fun z ↦ z * q z) ∧
      taylorCoeffZero (fun z ↦ z * q z) 2 = deriv q 0 ∧ dslope (fun z ↦ z * q z) 0 = q := by
  let h : ℂ → ℂ := fun z ↦ z * q z
  have hqd0 : HasDerivAt q (deriv q 0) 0 :=
    (hq_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))).hasDerivAt
  have hd0 : HasDerivAt h 1 0 := by
    simpa [h, hq0] using (hasDerivAt_id' (0 : ℂ)).fun_mul hqd0
  have hA : IsNormalizedAnalytic h :=
    isNormalizedAnalytic_iff.mpr ⟨differentiableOn_id.mul hq_diff, by simp [h], hd0.deriv⟩
  have hds : dslope h 0 = q := by
    ext z; by_cases hz : z = 0
    · subst hz; rw [hA.dslope_zero, hq0]
    · rw [hA.dslope_eq_div hz]; dsimp only [h]; field_simp [hz]
  exact ⟨hA, by rw [← deriv_dslope_zero_eq_taylorCoeffZero_two hA, hds], hds⟩

private lemma hasDerivAt_k2SharpRight_q (b c : ℂ) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    let q : ℂ → ℂ := fun w ↦
      (1 + 2 * (2 * b - c) * w + w ^ 2) * (1 + 2 * c * w + w ^ 2) / (1 - w ^ 2) ^ 3
    HasDerivAt q
      ((((2 * (2 * b - c) + 2 * z) * (1 + 2 * c * z + z ^ 2) +
          (1 + 2 * (2 * b - c) * z + z ^ 2) * (2 * c + 2 * z)) * (1 - z ^ 2) ^ 3 -
          (1 + 2 * (2 * b - c) * z + z ^ 2) * (1 + 2 * c * z + z ^ 2) *
            (3 * (1 - z ^ 2) ^ 2 * -(2 * z))) / ((1 - z ^ 2) ^ 3) ^ 2) z :=
  ((hasDerivAt_quad (2 * (2 * b - c)) z).fun_mul (hasDerivAt_quad (2 * c) z)).div
    (hasDerivAt_one_sub_sq_cube z) (pow_ne_zero 3 (one_sub_sq_ne_zero hz))

private lemma mccartyExtremal_zero_ofReal (a : ℝ) (z : ℂ) :
    mccartyExtremal 0 (a : ℂ) z = (1 + 2 * (a : ℂ) * z + z ^ 2) / (1 - z ^ 2) := by
  rw [mccartyExtremal_ofReal_eq]; push_cast; ring

/-- For real `b, c` with `|c| ≤ 1` and `|2 * b - c| ≤ 1`, `k2SharpRight (b : ℂ) (c : ℂ)` lies
in `InClassK2 (b : ℂ) (c : ℂ)`. -/
theorem k2SharpRight_mem_inClassK2 {b c : ℝ} (hc : |c| ≤ 1) (hbc : |2 * b - c| ≤ 1) :
    InClassK2 (b : ℂ) (c : ℂ) (k2SharpRight (b : ℂ) (c : ℂ)) := by
  let qf : ℂ → ℂ := fun w ↦
    (1 + 2 * (2 * (b : ℂ) - (c : ℂ)) * w + w ^ 2) * (1 + 2 * (c : ℂ) * w + w ^ 2) /
      (1 - w ^ 2) ^ 3
  let qg : ℂ → ℂ := fun w ↦ (1 + 2 * (c : ℂ) * w + w ^ 2) / (1 - w ^ 2) ^ 2
  have hdiff_qf : DifferentiableOn ℂ qf (Metric.ball 0 1) :=
    ((differentiableOn_quad _).mul (differentiableOn_quad _)).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 3)
      fun _ hz ↦ pow_ne_zero 3 (one_sub_sq_ne_zero hz)
  have hdiff_qg : DifferentiableOn ℂ qg (Metric.ball 0 1) :=
    (differentiableOn_quad _).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 2)
      fun _ hz ↦ pow_ne_zero 2 (one_sub_sq_ne_zero hz)
  obtain ⟨hfA, hfc2, _⟩ := mul_id_isNormalizedAnalytic hdiff_qf (by simp [qf])
  obtain ⟨hgA, hgc2, _⟩ := mul_id_isNormalizedAnalytic hdiff_qg (by simp [qg])
  have hf_eq : k2SharpRight (b : ℂ) (c : ℂ) = fun w ↦ w * qf w := by
    ext w; simp only [k2SharpRight_apply, qf]; ring
  have hdf0 : deriv qf 0 = 4 * (b : ℂ) := by
    have hd := (hasDerivAt_k2SharpRight_q (b : ℂ) (c : ℂ) (mem_ball_self one_pos)).deriv
    change deriv qf 0 = _ at hd; rw [hd]; ring
  have hdg0 : deriv qg 0 = 2 * (c : ℂ) := by
    have hd_den : HasDerivAt (fun w : ℂ ↦ (1 - w ^ 2) ^ 2)
        (2 * (1 - (0 : ℂ) ^ 2) ^ 1 * -(2 * (0 : ℂ))) 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℂ)).const_sub 1).fun_pow 2)
    have hd := ((hasDerivAt_quad (2 * (c : ℂ)) 0).div hd_den (by norm_num)).deriv
    change deriv qg 0 = _ at hd; rw [hd]; ring
  have hbc_norm : ‖((2 * b - c : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact hbc
  have hc_norm : ‖(c : ℂ)‖ ≤ 1 := by rw [Complex.norm_real, Real.norm_eq_abs]; exact hc
  have hp1 : IsNormalizedCaratheodory (mccartyExtremal 0 ((2 * b - c : ℝ) : ℂ)) :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp
      (isCaratheodoryOrder_mccartyExtremal zero_lt_one hbc_norm)
  have hp2 : IsNormalizedCaratheodory (mccartyExtremal 0 (c : ℂ)) :=
    isCaratheodoryOrder_zero_iff_isNormalizedCaratheodory.mp
      (isCaratheodoryOrder_mccartyExtremal zero_lt_one hc_norm)
  rw [hf_eq, inClassK2_iff]
  refine ⟨hfA, hfc2.trans hdf0, fun w ↦ w * qg w, hgA, hgc2.trans hdg0, fun z hz hz0 ↦ ?_,
    fun z hz hz0 ↦ ?_⟩
  · have h1z2 := one_sub_sq_ne_zero hz
    have hnum_ne : 1 + 2 * (c : ℂ) * z + z ^ 2 ≠ 0 := fun h ↦ by
      apply hp2.ne_zero hz; rw [mccartyExtremal_zero_ofReal c z, h, zero_div]
    have hpeq : (z * qf z) / (z * qg z) = mccartyExtremal 0 ((2 * b - c : ℝ) : ℂ) z := by
      rw [mccartyExtremal_zero_ofReal (2 * b - c) z]; dsimp only [qf, qg]
      rw [div_eq_div_iff (mul_ne_zero hz0 (div_ne_zero hnum_ne (pow_ne_zero 2 h1z2))) h1z2,
        mul_div_assoc', div_mul_eq_mul_div, mul_div_assoc', mul_div_assoc',
        div_eq_div_iff (pow_ne_zero 3 h1z2) (pow_ne_zero 2 h1z2)]
      push_cast; ring
    rw [hpeq]; exact hp1.re_pos hz
  · have hpeq : (z * qg z) * (1 - z ^ 2) / z = mccartyExtremal 0 (c : ℂ) z := by
      rw [mccartyExtremal_zero_ofReal c z]; dsimp only [qg]
      field_simp [hz0, one_sub_sq_ne_zero hz]
    rw [hpeq]; exact hp2.re_pos hz

private lemma one_add_mul_div_sq_div {K : Type*} [Field K] (x num z ab : K)
    (hz : z ≠ 0) (hab : ab ≠ 0) :
    1 + x * (num / z ^ 2) / (ab / z) = (ab * z + x * num) / (ab * z) := by
  field_simp [hz, hab]

private lemma logDerivNormalized_k2SharpRight_at_sign {b c r s : ℝ} (hs : s = 1 ∨ s = -1)
    (hs0 : 0 ≤ s * c) (hs1 : 0 ≤ s * (2 * b - c)) (hr0 : 0 ≤ r) (hr1 : r < 1) :
    logDerivNormalized (k2SharpRight (b : ℂ) (c : ℂ)) ((s * r : ℝ) : ℂ) =
      (((1 + r ^ 4) / (1 - r ^ 4) +
        thm2R ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ r : ℝ) : ℂ) := by
  let qf : ℂ → ℂ := fun w ↦
    (1 + 2 * (2 * (b : ℂ) - (c : ℂ)) * w + w ^ 2) * (1 + 2 * (c : ℂ) * w + w ^ 2) /
      (1 - w ^ 2) ^ 3
  have hdiff_qf : DifferentiableOn ℂ qf (Metric.ball 0 1) :=
    ((differentiableOn_quad _).mul (differentiableOn_quad _)).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 3)
      fun _ hz ↦ pow_ne_zero 3 (one_sub_sq_ne_zero hz)
  have hf_eq : k2SharpRight (b : ℂ) (c : ℂ) = fun w ↦ w * qf w := by
    ext w; simp only [k2SharpRight_apply, qf]; ring
  obtain ⟨_, _, hds⟩ := mul_id_isNormalizedAnalytic hdiff_qf (by simp [qf])
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have habs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hz_mem : ((s * r : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_mul, habs_s, one_mul,
      abs_of_nonneg hr0]
    exact hr1
  have hA_pos : 0 < 1 + 2 * (2 * b - c) * (s * r) + (s * r) ^ 2 := by
    have : 0 ≤ 2 * (s * (2 * b - c)) * r := by positivity
    nlinarith [sq_nonneg (s * r)]
  have hB_pos : 0 < 1 + 2 * c * (s * r) + (s * r) ^ 2 := by
    have : 0 ≤ 2 * (s * c) * r := by positivity
    nlinarith [sq_nonneg (s * r)]
  have h1r2_pos : 0 < 1 - (s * r) ^ 2 := by rw [mul_pow, hs_sq, one_mul]; nlinarith
  have hm_eq : ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ = 2 * (s * (2 * b - c)) := by
    have h4bc : 4 * (b : ℂ) - 2 * (c : ℂ) = ((2 * (s * (2 * b - c)) * s : ℝ) : ℂ) := by
      rcases hs with rfl | rfl <;> push_cast <;> ring
    rw [h4bc, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity), habs_s, mul_one]
  have hn_eq : ‖2 * (c : ℂ)‖ = 2 * (s * c) := by
    have h2c : 2 * (c : ℂ) = ((2 * (s * c) * s : ℝ) : ℂ) := by
      rcases hs with rfl | rfl <;> push_cast <;> ring
    rw [h2c, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (by positivity), habs_s, mul_one]
  have hm' : (0 : ℝ) < 1 + 2 * (s * (2 * b - c)) * r + r ^ 2 := by positivity
  have hn' : (0 : ℝ) < 1 + 2 * (s * c) * r + r ^ 2 := by positivity
  have hs4 : 0 < 1 - r ^ 4 := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by norm_num))
  have hz_ne : (1 - (s * r) ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 h1r2_pos.ne'
  have hab_ne : (1 + 2 * (2 * b - c) * (s * r) + (s * r) ^ 2) *
      (1 + 2 * c * (s * r) + (s * r) ^ 2) ≠ 0 := mul_ne_zero hA_pos.ne' hB_pos.ne'
  have hdenR : (1 + 2 * (s * (2 * b - c)) * r + r ^ 2) * (1 + 2 * (s * c) * r + r ^ 2) *
      (1 - r ^ 4) ≠ 0 := mul_ne_zero (mul_ne_zero hm'.ne' hn'.ne') hs4.ne'
  have hreal_eq : 1 + (s * r) *
      ((((2 * (2 * b - c) + 2 * (s * r)) * (1 + 2 * c * (s * r) + (s * r) ^ 2) +
          (1 + 2 * (2 * b - c) * (s * r) + (s * r) ^ 2) * (2 * c + 2 * (s * r))) *
          (1 - (s * r) ^ 2) ^ 3 -
          (1 + 2 * (2 * b - c) * (s * r) + (s * r) ^ 2) * (1 + 2 * c * (s * r) + (s * r) ^ 2) *
          (3 * (1 - (s * r) ^ 2) ^ 2 * -(2 * (s * r)))) / ((1 - (s * r) ^ 2) ^ 3) ^ 2) /
      ((1 + 2 * (2 * b - c) * (s * r) + (s * r) ^ 2) * (1 + 2 * c * (s * r) + (s * r) ^ 2) /
        (1 - (s * r) ^ 2) ^ 3) =
      (1 + r ^ 4) / (1 - r ^ 4) + thm2R (2 * (s * (2 * b - c))) (2 * (s * c)) r := by
    rw [one_add_mul_div_sq_div _ _ _ _ hz_ne hab_ne, thm2R_apply,
      div_add_div _ _ hs4.ne' hdenR,
      div_eq_div_iff (mul_ne_zero hab_ne hz_ne) (mul_ne_zero hs4.ne' hdenR)]
    rcases hs with rfl | rfl <;> ring
  have hq_val := congrArg (fun x : ℝ ↦ (x : ℂ)) hreal_eq
  rw [hf_eq, logDerivNormalized_def, hds, (hasDerivAt_k2SharpRight_q (b : ℂ) (c : ℂ) hz_mem).deriv,
    hm_eq, hn_eq]
  simpa only [qf, ofReal_add, ofReal_sub, ofReal_mul, ofReal_div, ofReal_pow, ofReal_neg,
    ofReal_one, ofReal_ofNat] using hq_val

/-- Exact real evaluation of `logDerivNormalized (k2SharpRight b c)` at `±r` when
`0 ≤ c * (2 * b - c)`. -/
theorem logDerivNormalized_k2SharpRight {b c r : ℝ} (hsame : 0 ≤ c * (2 * b - c))
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    let z₀ : ℂ := if 0 ≤ b then (r : ℂ) else -(r : ℂ)
    logDerivNormalized (k2SharpRight (b : ℂ) (c : ℂ)) z₀ =
      (((1 + r ^ 4) / (1 - r ^ 4) +
        thm2R ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ r : ℝ) : ℂ) := by
  by_cases hb : 0 ≤ b
  · have hc0 : 0 ≤ c ∧ 0 ≤ 2 * b - c := by
      rcases hb.eq_or_lt with rfl | hbpos
      · have : c = 0 := by nlinarith
        subst this; norm_num
      · by_contra! hnot; by_cases hc_neg : c < 0
        · have : 2 * b - c ≤ 0 := by nlinarith
          linarith
        · have : 2 * b - c < 0 := hnot (le_of_not_gt hc_neg)
          have : c ≤ 0 := by nlinarith
          linarith
    simpa [hb] using logDerivNormalized_k2SharpRight_at_sign (b := b) (c := c) (r := r) (s := 1)
      (Or.inl rfl) (by linarith) (by linarith) hr0 hr1
  · have hblt : b < 0 := lt_of_not_ge hb
    have hc0 : c ≤ 0 ∧ 2 * b - c ≤ 0 := by
      by_contra! hnot; by_cases hc_pos : 0 < c
      · have : 0 ≤ 2 * b - c := by nlinarith
        linarith
      · have : 0 < 2 * b - c := hnot (le_of_not_gt hc_pos)
        have : 0 ≤ c := by nlinarith
        linarith
    simpa [hb] using logDerivNormalized_k2SharpRight_at_sign (b := b) (c := c) (r := r) (s := -1)
      (Or.inr rfl) (by linarith) (by linarith) hr0 hr1

/-- Left-boundary evaluation of `logDerivNormalized (k2SharpRight 0 0)` at `-I * r`. -/
theorem logDerivNormalized_k2SharpRight_zero_neg_I_mul {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    logDerivNormalized (k2SharpRight 0 0) (-I * (r : ℂ)) =
      (((1 - 10 * r ^ 2 + r ^ 4) / (1 - r ^ 4) : ℝ) : ℂ) := by
  let q0 : ℂ → ℂ := fun w ↦ (1 + w ^ 2) ^ 2 / (1 - w ^ 2) ^ 3
  have hdiff_q0 : DifferentiableOn ℂ q0 (Metric.ball 0 1) :=
    (((differentiableOn_const 1).add (differentiableOn_id.pow 2)).pow 2).div
      (((differentiableOn_const 1).sub (differentiableOn_id.pow 2)).pow 3)
      fun _ hz ↦ pow_ne_zero 3 (one_sub_sq_ne_zero hz)
  have hf_eq : k2SharpRight 0 0 = fun w ↦ w * q0 w := by
    ext w; simp only [k2SharpRight_apply, q0]; ring
  obtain ⟨_, _, hds⟩ := mul_id_isNormalizedAnalytic hdiff_q0 (by simp [q0])
  have hz_mem : -I * (r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hr0]
    exact hr1
  have hq_eq : q0 = fun w : ℂ ↦
      (1 + 2 * (2 * (0 : ℂ) - 0) * w + w ^ 2) * (1 + 2 * 0 * w + w ^ 2) / (1 - w ^ 2) ^ 3 := by
    ext w; simp only [q0]; ring
  have hd_q0 := (hasDerivAt_k2SharpRight_q 0 0 hz_mem).deriv
  rw [← hq_eq] at hd_q0
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1pr2_pos : 0 < 1 + r ^ 2 := by positivity
  have h1r4_pos : 0 < 1 - r ^ 4 := sub_pos.mpr (pow_lt_one₀ hr0 hr1 (by norm_num))
  have hsq : (-I * (r : ℂ)) ^ 2 = -((r ^ 2 : ℝ) : ℂ) := by
    rw [mul_pow, neg_sq, I_sq, neg_one_mul]; push_cast; rfl
  have hpow4 : (-I * (r : ℂ)) ^ 4 = ((r ^ 4 : ℝ) : ℂ) := by
    calc (-I * (r : ℂ)) ^ 4 = ((-I * (r : ℂ)) ^ 2) ^ 2 := by ring
      _ = ((r ^ 4 : ℝ) : ℂ) := by rw [hsq]; push_cast; ring
  have hA : (1 : ℂ) + (-I * (r : ℂ)) ^ 2 ≠ 0 := by
    rw [hsq, ← sub_eq_add_neg, ← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr h1r2_pos.ne'
  have hB : (1 : ℂ) - (-I * (r : ℂ)) ^ 2 ≠ 0 := by
    rw [hsq, sub_neg_eq_add, ← ofReal_one, ← ofReal_add]; exact ofReal_ne_zero.mpr h1pr2_pos.ne'
  have hC : (1 : ℂ) - (-I * (r : ℂ)) ^ 4 ≠ 0 := by
    rw [hpow4, ← ofReal_one, ← ofReal_sub]; exact ofReal_ne_zero.mpr h1r4_pos.ne'
  have h_alg : ∀ w : ℂ, 1 + w ^ 2 ≠ 0 → 1 - w ^ 2 ≠ 0 → 1 - w ^ 4 ≠ 0 →
      1 + w *
        ((((2 * (2 * 0 - 0) + 2 * w) * (1 + 2 * 0 * w + w ^ 2) +
            (1 + 2 * (2 * 0 - 0) * w + w ^ 2) * (2 * 0 + 2 * w)) * (1 - w ^ 2) ^ 3 -
            (1 + 2 * (2 * 0 - 0) * w + w ^ 2) * (1 + 2 * 0 * w + w ^ 2) *
              (3 * (1 - w ^ 2) ^ 2 * -(2 * w))) / ((1 - w ^ 2) ^ 3) ^ 2) /
          ((1 + w ^ 2) ^ 2 / (1 - w ^ 2) ^ 3) =
        (1 + 10 * w ^ 2 + w ^ 4) / (1 - w ^ 4) := by
    intro w hw1 hw2 hw4
    rw [one_add_mul_div_sq_div _ _ _ _ (pow_ne_zero 3 hw2) (pow_ne_zero 2 hw1),
      div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hw1) (pow_ne_zero 3 hw2)) hw4]
    ring
  rw [hf_eq, logDerivNormalized_def, hds, hd_q0]
  dsimp only [q0]
  rw [h_alg _ hA hB hC, hsq, hpow4, ofReal_div]; push_cast; ring

end Witness

/-! ### Exact sharpness theorems -/

section SharpnessTheorems

private lemma starlikeRadius_eq_left_zero {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r₀ x : ℝ}
    (hr : r₀ ∈ Set.Ioo (0 : ℝ) 1) (hlow : r₀ ≤ starlikeRadius φ {f | InClassK2 0 0 f})
    (hx_eq : (1 - 10 * r₀ ^ 2 + r₀ ^ 4 - x * (1 - r₀ ^ 4)) * (1 + r₀ ^ 2) ^ 2 = 0)
    (hnot : (x : ℂ) ∉ φ '' Metric.ball 0 1) :
    starlikeRadius φ {f | InClassK2 0 0 f} = r₀ := by
  refine le_antisymm ?_ hlow
  have hmem : k2SharpRight 0 0 ∈ {f | InClassK2 0 0 f} := by
    simpa using k2SharpRight_mem_inClassK2 (b := 0) (c := 0) (by norm_num) (by norm_num)
  have hnorm : ‖-I * (r₀ : ℂ)‖ = r₀ := by
    rw [norm_mul, norm_neg, norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
  have hx : (1 - 10 * r₀ ^ 2 + r₀ ^ 4) / (1 - r₀ ^ 4) = x := by
    have h1r4 : 0 < 1 - r₀ ^ 4 := sub_pos.mpr (pow_lt_one₀ hr.1.le hr.2 (by norm_num))
    have hfac : (1 + r₀ ^ 2) ^ 2 ≠ 0 := by positivity
    have h0 := (mul_eq_zero.mp hx_eq).resolve_right hfac
    rw [← sub_eq_zero]; field_simp [h1r4.ne']; linear_combination h0
  refine starlikeRadius_le_of_logDerivNormalized_not_mem hφ_diff hφ_inj hφ0 hmem hr.1.le hnorm ?_
  rwa [logDerivNormalized_k2SharpRight_zero_neg_I_mul hr.1.le hr.2, hx]

private lemma starlikeRadius_eq_right_real {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {b c r₀ x : ℝ}
    (hc : |c| ≤ 1) (hbc : |2 * b - c| ≤ 1) (hsame : 0 ≤ c * (2 * b - c))
    (hr : r₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hlow : r₀ ≤ starlikeRadius φ {f | InClassK2 (b : ℂ) (c : ℂ) f})
    (hx_eq : let m := ‖4 * (b : ℂ) - 2 * (c : ℂ)‖; let n := ‖2 * (c : ℂ)‖
      (1 + r₀ ^ 4 - x * (1 - r₀ ^ 4)) * (1 + m * r₀ + r₀ ^ 2) * (1 + n * r₀ + r₀ ^ 2) +
        ((m + n) * r₀ + (10 + 2 * m * n) * r₀ ^ 2 + (9 * m + 9 * n) * r₀ ^ 3 +
          (20 + 6 * m * n) * r₀ ^ 4 + (9 * m + 9 * n) * r₀ ^ 5 + (10 + 2 * m * n) * r₀ ^ 6 +
          (m + n) * r₀ ^ 7) = 0)
    (hnot : (x : ℂ) ∉ φ '' Metric.ball 0 1) :
    starlikeRadius φ {f | InClassK2 (b : ℂ) (c : ℂ) f} = r₀ := by
  refine le_antisymm ?_ hlow
  let z₀ : ℂ := if 0 ≤ b then (r₀ : ℂ) else -(r₀ : ℂ)
  have hr0 : 0 ≤ r₀ := hr.1.le
  have hnorm : ‖z₀‖ = r₀ := by
    dsimp only [z₀]; split_ifs <;> simp [Complex.norm_real, Real.norm_of_nonneg hr0]
  have hx : (1 + r₀ ^ 4) / (1 - r₀ ^ 4) +
      thm2R ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ r₀ = x := by
    have hm' : (0 : ℝ) < 1 + ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ * r₀ + r₀ ^ 2 := by positivity
    have hn' : (0 : ℝ) < 1 + ‖2 * (c : ℂ)‖ * r₀ + r₀ ^ 2 := by positivity
    have hs4 : 0 < 1 - r₀ ^ 4 := sub_pos.mpr (pow_lt_one₀ hr0 hr.2 (by norm_num))
    have hden : (1 + ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ * r₀ + r₀ ^ 2) *
        (1 + ‖2 * (c : ℂ)‖ * r₀ + r₀ ^ 2) * (1 - r₀ ^ 4) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hm'.ne' hn'.ne') hs4.ne'
    rw [thm2R_apply, div_add_div _ _ hs4.ne' hden, div_eq_iff (mul_ne_zero hs4.ne' hden)]
    linear_combination (1 - r₀ ^ 4) * hx_eq
  refine starlikeRadius_le_of_logDerivNormalized_not_mem hφ_diff hφ_inj hφ0
    (k2SharpRight_mem_inClassK2 hc hbc) hr.1.le hnorm ?_
  rwa [logDerivNormalized_k2SharpRight hsame hr.1.le hr.2, hx]

/-- Exact parabolic-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_parabolic_zero :
    starlikeRadius parabolicKernel {f | InClassK2 0 0 f} = thm2RadiusParabolic 0 0 := by
  have hz := thm2RadiusParabolic_eq_zero (m := 0) (n := 0) le_rfl le_rfl
  refine starlikeRadius_eq_left_zero differentiableOn_parabolicKernel injOn_parabolicKernel
    parabolicKernel_zero (thm2RadiusParabolic_mem_Ioo le_rfl le_rfl)
    (by simpa using thm2RadiusParabolic_le_starlikeRadius 0 0) ?_
    (ofReal_not_mem_image_parabolicKernel le_rfl)
  rw [thm2PolyParabolic_apply] at hz; linear_combination (1 / 2 : ℝ) * hz

/-- Exact starlike-of-order-`α` radius for `InClassK2 0 0` (`α ∈ [0, 1)`). -/
theorem starlikeRadius_starlikeOrder_zero {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    starlikeRadius (starlikeOrderKernel α) {f | InClassK2 0 0 f} =
      thm2RadiusStarlikeOrder α 0 0 := by
  have hz := thm2RadiusStarlikeOrder_eq_zero hα0 hα1 (m := 0) (n := 0) le_rfl le_rfl
  refine starlikeRadius_eq_left_zero (differentiableOn_starlikeOrderKernel α)
    (injOn_starlikeOrderKernel hα1) (starlikeOrderKernel_zero α)
    (thm2RadiusStarlikeOrder_mem_Ioo hα0 hα1 le_rfl le_rfl)
    (by simpa using thm2RadiusStarlikeOrder_le_starlikeRadius hα0 hα1 0 0) ?_
    (ofReal_not_mem_image_starlikeOrderKernel hα1 le_rfl)
  rw [thm2PolyStarlikeOrder_apply] at hz; linear_combination hz

/-- Exact exponential-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_exponential_zero :
    starlikeRadius exponentialKernel {f | InClassK2 0 0 f} = thm2RadiusExponential 0 0 := by
  have hz := thm2RadiusExponential_eq_zero (m := 0) (n := 0) le_rfl le_rfl
  refine starlikeRadius_eq_left_zero differentiableOn_exponentialKernel injOn_exponentialKernel
    exponentialKernel_zero (thm2RadiusExponential_mem_Ioo le_rfl le_rfl)
    (by simpa using thm2RadiusExponential_le_starlikeRadius 0 0) ?_
    (ofReal_not_mem_image_exponentialKernel le_rfl)
  rw [thm2PolyExponential_apply] at hz; rw [Real.exp_neg]
  field_simp [(Real.exp_pos 1).ne']; linear_combination -hz

/-- Exact cardioid-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_cardioid_zero :
    starlikeRadius cardioidKernel {f | InClassK2 0 0 f} = thm2RadiusCardioid 0 0 := by
  have hz := thm2RadiusCardioid_eq_zero (m := 0) (n := 0) le_rfl le_rfl
  refine starlikeRadius_eq_left_zero differentiableOn_cardioidKernel injOn_cardioidKernel
    cardioidKernel_zero (thm2RadiusCardioid_mem_Ioo le_rfl le_rfl)
    (by simpa using thm2RadiusCardioid_le_starlikeRadius 0 0) ?_
    (ofReal_not_mem_image_cardioidKernel le_rfl)
  rw [thm2PolyCardioid_apply] at hz; linear_combination (1 / 3 : ℝ) * hz

/-- Exact repaired lune-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_lune_zero :
    starlikeRadius luneKernel {f | InClassK2 0 0 f} = thm2RadiusLune 0 0 := by
  have hz := thm2RadiusLune_eq_zero (m := 0) (n := 0) le_rfl le_rfl
  refine starlikeRadius_eq_left_zero differentiableOn_luneKernel injOn_luneKernel
    luneKernel_zero (thm2RadiusLune_mem_Ioo le_rfl le_rfl)
    (by simpa using thm2RadiusLune_le_starlikeRadius 0 0) ?_
    (ofReal_not_mem_image_luneKernel le_rfl)
  rw [thm2PolyLune_apply] at hz; linear_combination hz

/-- Exact rational-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_rational_zero :
    starlikeRadius rationalStarKernel {f | InClassK2 0 0 f} = thm2RadiusRational 0 0 := by
  have hz := thm2RadiusRational_eq_zero (m := 0) (n := 0) le_rfl le_rfl
  refine starlikeRadius_eq_left_zero differentiableOn_rationalStarKernel injOn_rationalStarKernel
    rationalStarKernel_zero (thm2RadiusRational_mem_Ioo le_rfl le_rfl)
    (by simpa using thm2RadiusRational_le_starlikeRadius 0 0) ?_
    (ofReal_not_mem_image_rationalStarKernel le_rfl)
  rw [thm2PolyRational_apply] at hz; linear_combination hz

/-- Exact lemniscate-starlike radius for real `b, c` with `|c| ≤ 1`, `|2 * b - c| ≤ 1`, and
`0 ≤ c * (2 * b - c)`. -/
theorem starlikeRadius_lemniscate_of_real {b c : ℝ} (hc : |c| ≤ 1) (hbc : |2 * b - c| ≤ 1)
    (hsame : 0 ≤ c * (2 * b - c)) :
    starlikeRadius lemniscateKernel {f | InClassK2 (b : ℂ) (c : ℂ) f} =
      thm2RadiusLemniscate ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ := by
  have hr := thm2RadiusLemniscate_mem_Ioo (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  have hz := thm2RadiusLemniscate_eq_zero (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  refine starlikeRadius_eq_right_real differentiableOn_lemniscateKernel injOn_lemniscateKernel
    lemniscateKernel_zero hc hbc hsame hr (thm2RadiusLemniscate_le_starlikeRadius (b : ℂ) (c : ℂ))
    ?_ (ofReal_not_mem_image_lemniscateKernel_of_ge le_rfl)
  rw [thm2PolyLemniscate_apply] at hz
  linear_combination (1 + thm2RadiusLemniscate ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ ^ 2) * hz

/-- Exact sine-starlike radius for real `b, c` with `|c| ≤ 1`, `|2 * b - c| ≤ 1`, and
`0 ≤ c * (2 * b - c)`. -/
theorem starlikeRadius_sine_of_real {b c : ℝ} (hc : |c| ≤ 1) (hbc : |2 * b - c| ≤ 1)
    (hsame : 0 ≤ c * (2 * b - c)) :
    starlikeRadius sineKernel {f | InClassK2 (b : ℂ) (c : ℂ) f} =
      thm2RadiusSine ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ := by
  have hr := thm2RadiusSine_mem_Ioo (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  have hz := thm2RadiusSine_eq_zero (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  refine starlikeRadius_eq_right_real differentiableOn_sineKernel injOn_sineKernel
    sineKernel_zero hc hbc hsame hr (thm2RadiusSine_le_starlikeRadius (b : ℂ) (c : ℂ))
    ?_ (ofReal_not_mem_image_sineKernel_of_ge le_rfl)
  rw [thm2PolySine_apply] at hz; linear_combination -hz

/-- Exact nephroid-starlike radius for real `b, c` with `|c| ≤ 1`, `|2 * b - c| ≤ 1`, and
`0 ≤ c * (2 * b - c)`. -/
theorem starlikeRadius_nephroid_of_real {b c : ℝ} (hc : |c| ≤ 1) (hbc : |2 * b - c| ≤ 1)
    (hsame : 0 ≤ c * (2 * b - c)) :
    starlikeRadius nephroidKernel {f | InClassK2 (b : ℂ) (c : ℂ) f} =
      thm2RadiusNephroid ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ := by
  have hr := thm2RadiusNephroid_mem_Ioo (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  have hz := thm2RadiusNephroid_eq_zero (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  refine starlikeRadius_eq_right_real differentiableOn_nephroidKernel injOn_nephroidKernel
    nephroidKernel_zero hc hbc hsame hr (thm2RadiusNephroid_le_starlikeRadius (b : ℂ) (c : ℂ))
    ?_ (ofReal_not_mem_image_nephroidKernel_of_ge le_rfl)
  rw [thm2PolyNephroid_apply] at hz; linear_combination -(1 / 3 : ℝ) * hz

/-- Exact sigmoid-starlike radius for real `b, c` with `|c| ≤ 1`, `|2 * b - c| ≤ 1`, and
`0 ≤ c * (2 * b - c)`. -/
theorem starlikeRadius_sigmoid_of_real {b c : ℝ} (hc : |c| ≤ 1) (hbc : |2 * b - c| ≤ 1)
    (hsame : 0 ≤ c * (2 * b - c)) :
    starlikeRadius sigmoidKernel {f | InClassK2 (b : ℂ) (c : ℂ) f} =
      thm2RadiusSigmoid ‖4 * (b : ℂ) - 2 * (c : ℂ)‖ ‖2 * (c : ℂ)‖ := by
  have hr := thm2RadiusSigmoid_mem_Ioo (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  have hz := thm2RadiusSigmoid_eq_zero (norm_nonneg (4 * (b : ℂ) - 2 * (c : ℂ)))
    (norm_nonneg (2 * (c : ℂ)))
  refine starlikeRadius_eq_right_real differentiableOn_sigmoidKernel injOn_sigmoidKernel
    sigmoidKernel_zero hc hbc hsame hr (thm2RadiusSigmoid_le_starlikeRadius (b : ℂ) (c : ℂ))
    ?_ (ofReal_not_mem_image_sigmoidKernel_of_ge le_rfl)
  rw [thm2PolySigmoid_apply] at hz
  field_simp [(by positivity : (1 : ℝ) + Real.exp 1 ≠ 0)]; linear_combination hz

/-- Exact lemniscate-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_lemniscate_zero :
    starlikeRadius lemniscateKernel {f | InClassK2 0 0 f} = thm2RadiusLemniscate 0 0 := by
  simpa using starlikeRadius_lemniscate_of_real (b := 0) (c := 0)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exact sine-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_sine_zero :
    starlikeRadius sineKernel {f | InClassK2 0 0 f} = thm2RadiusSine 0 0 := by
  simpa using starlikeRadius_sine_of_real (b := 0) (c := 0)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exact nephroid-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_nephroid_zero :
    starlikeRadius nephroidKernel {f | InClassK2 0 0 f} = thm2RadiusNephroid 0 0 := by
  simpa using starlikeRadius_nephroid_of_real (b := 0) (c := 0)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exact sigmoid-starlike radius for `InClassK2 0 0`. -/
theorem starlikeRadius_sigmoid_zero :
    starlikeRadius sigmoidKernel {f | InClassK2 0 0 f} = thm2RadiusSigmoid 0 0 := by
  simpa using starlikeRadius_sigmoid_of_real (b := 0) (c := 0)
    (by norm_num) (by norm_num) (by norm_num)

end SharpnessTheorems

end Papers.arxiv_2305_16210
