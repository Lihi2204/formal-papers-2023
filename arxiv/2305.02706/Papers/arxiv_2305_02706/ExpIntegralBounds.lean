module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun-Feng Lo, Yen-Chi Lee, Min-Hsiu Hsieh,
   "Capacity Bounds for Vertically-Drifted First Arrival Position Channels under a Covariance
   Constraint", arXiv:2305.02706 (v1), https://arxiv.org/abs/2305.02706v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic

/-!
# Ancillary Exponential-Integral Bounds and Strict Monotonicity of $h_0$

Formalization of the exponential-integral representation, the ancillary
differential-entropy functions $g$ and $h_0$, Luke's
two-sided rational inequality for $\mathrm{Ei}$, and the strict monotonicity of $h_0$ on
$(0, \infty)$ from Section 4 and Appendix C of:
Yun-Feng Lo, Yen-Chi Lee, and Min-Hsiu Hsieh, *"Capacity Bounds for Vertically-Drifted First
Arrival Position Channels under a Covariance Constraint"*, `arXiv:2305.02706v1`.

## Main declarations

- `Papers.arxiv_2305_02706.cauchyExpIntegral_eq_neg_integral_Ioi`: improper-integral
  representation $\mathrm{Ei}(x) = -\int_{-x}^\infty \frac{e^{-t}}{t}\,\mathrm{d}t$ for $x < 0$.
- `Papers.arxiv_2305_02706.vdfapAuxG`, `Papers.arxiv_2305_02706.vdfapAuxG_def`,
  `Papers.arxiv_2305_02706.vdfapAuxH0`, `Papers.arxiv_2305_02706.vdfapAuxH0_def`,
  `Papers.arxiv_2305_02706.vdfapAuxH0_eq_sub_vdfapAuxG`: ancillary functions $g(s)$ and $h_0(s)$.
- `Papers.arxiv_2305_02706.hasDerivAt_vdfapAuxG`, `Papers.arxiv_2305_02706.deriv_vdfapAuxG`,
  `Papers.arxiv_2305_02706.hasDerivAt_vdfapAuxH0`, `Papers.arxiv_2305_02706.deriv_vdfapAuxH0`:
  differential equations for $g'(s)$ and $h_0'(s)$ in Appendix C.
- `Papers.arxiv_2305_02706.div_add_one_lt_neg_mul_exp_mul_cauchyExpIntegral`,
  `Papers.arxiv_2305_02706.neg_mul_exp_mul_cauchyExpIntegral_lt_add_one_div_add_two`:
  Luke's two-sided rational inequality $\frac{s}{s+1} < -s e^s \mathrm{Ei}(-s) < \frac{s+1}{s+2}$
  for $s > 0$.
- `Papers.arxiv_2305_02706.vdfapAuxG_lt_div`, `Papers.arxiv_2305_02706.vdfapAuxG_lt_two`,
  `Papers.arxiv_2305_02706.deriv_vdfapAuxH0_pos`,
  `Papers.arxiv_2305_02706.strictMonoOn_vdfapAuxH0`,
  `Papers.arxiv_2305_02706.vdfapAuxH0_lt_vdfapAuxH0`: upper bound $g(s) < \frac{2s+3}{s+2} < 2$
  and strict monotonicity of $h_0$ on $(0, \infty)$.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set
open scoped Topology

namespace Papers.arxiv_2305_02706

/-! ### Exponential integral bridge -/

/-- Improper-integral representation of the exponential integral $\mathrm{Ei}(x)$ on $(-\infty, 0)$:
$$\mathrm{Ei}(x) = -\int_{-x}^\infty \frac{e^{-t}}{t}\,\mathrm{d}t \quad (x < 0).$$ -/
theorem cauchyExpIntegral_eq_neg_integral_Ioi {x : ℝ} (hx : x < 0) :
    Real.cauchyExpIntegral x = -∫ t in Ioi (-x), Real.exp (-t) / t := by
  rw [Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg hx, Real.expIntegralE1_apply]

/-! ### Appendix C: Ancillary functions $g$ and $h_0$, Luke's inequality,
and strict monotonicity of $h_0$ -/

/-- The ancillary function
$$g(s) := s e^{s+1} \mathrm{Ei}(-(s+1)) - 3 s e^s \mathrm{Ei}(-s)$$
from Appendix C. -/
def vdfapAuxG (s : ℝ) : ℝ :=
  s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) -
    3 * s * Real.exp s * Real.cauchyExpIntegral (-s)

/-- Definitional unfolding of `vdfapAuxG`. -/
theorem vdfapAuxG_def (s : ℝ) :
    vdfapAuxG s =
      s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) -
        3 * s * Real.exp s * Real.cauchyExpIntegral (-s) := by
  rfl

/-- The ancillary differential-entropy function
$$h_0(s) := 2\log s - \log(1+s) - s e^s \left(e\,\mathrm{Ei}(-1-s) - 3\,\mathrm{Ei}(-s)\right)$$
from Section 4.A. -/
def vdfapAuxH0 (s : ℝ) : ℝ :=
  2 * Real.log s - Real.log (1 + s) -
    s * Real.exp s *
      (Real.exp 1 * Real.cauchyExpIntegral (-1 - s) - 3 * Real.cauchyExpIntegral (-s))

/-- Definitional unfolding of `vdfapAuxH0`. -/
theorem vdfapAuxH0_def (s : ℝ) :
    vdfapAuxH0 s =
      2 * Real.log s - Real.log (1 + s) -
        s * Real.exp s *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - s) - 3 * Real.cauchyExpIntegral (-s)) := by
  rfl

/-- Algebraic relation $h_0(s) = 2\log s - \log(1+s) - g(s)$ from Appendix C. -/
theorem vdfapAuxH0_eq_sub_vdfapAuxG (s : ℝ) :
    vdfapAuxH0 s = 2 * Real.log s - Real.log (1 + s) - vdfapAuxG s := by
  rw [vdfapAuxH0_def, vdfapAuxG_def, Real.exp_add, show -(s + 1) = -1 - s by ring]
  ring

private lemma hasDerivAt_cauchyExpIntegral_neg {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.cauchyExpIntegral (-u)) (Real.exp (-t) / t) t := by
  refine ((Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr ht.ne')).comp t
    (hasDerivAt_neg t)).congr_deriv ?_
  field_simp [ht.ne']

private lemma hasDerivAt_cauchyExpIntegral_neg_add_one {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ Real.cauchyExpIntegral (-(u + 1)))
      (Real.exp (-(t + 1)) / (t + 1)) t := by
  have h1 : 0 < t + 1 := by linarith
  refine ((hasDerivAt_cauchyExpIntegral_neg h1).comp t
    ((hasDerivAt_id t).add_const 1)).congr_deriv ?_
  ring

/-- Derivative of `vdfapAuxG` on $(0, \infty)$ (Appendix C):
$$g'(s) = \frac{s+1}{s}\,g(s) + \frac{s}{s+1} - 3.$$ -/
theorem hasDerivAt_vdfapAuxG {s : ℝ} (hs : 0 < s) :
    HasDerivAt vdfapAuxG ((s + 1) / s * vdfapAuxG s + s / (s + 1) - 3) s := by
  have hd_s_exp1 : HasDerivAt (fun u : ℝ ↦ u * Real.exp (u + 1))
      ((s + 1) * Real.exp (s + 1)) s := by
    refine ((hasDerivAt_id s).mul (((hasDerivAt_id s).add_const 1).exp)).congr_deriv ?_
    dsimp
    ring
  have hd_term1 := hd_s_exp1.mul (hasDerivAt_cauchyExpIntegral_neg_add_one hs)
  have hd_3s_exp : HasDerivAt (fun u : ℝ ↦ 3 * u * Real.exp u)
      (3 * (s + 1) * Real.exp s) s := by
    refine (((hasDerivAt_id s).const_mul 3).mul (Real.hasDerivAt_exp s)).congr_deriv ?_
    dsimp
    ring
  have hd_term2 := hd_3s_exp.mul (hasDerivAt_cauchyExpIntegral_neg hs)
  have hfun : vdfapAuxG = fun u ↦ u * Real.exp (u + 1) * Real.cauchyExpIntegral (-(u + 1)) -
      3 * u * Real.exp u * Real.cauchyExpIntegral (-u) :=
    funext vdfapAuxG_def
  rw [hfun]
  refine (hd_term1.sub hd_term2).congr_deriv ?_
  dsimp only
  rw [Real.exp_neg (s + 1), Real.exp_neg s]
  have hexp1 : Real.exp (s + 1) ≠ 0 := (Real.exp_pos (s + 1)).ne'
  have hexps : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
  field_simp [hs.ne', (by linarith : s + 1 ≠ 0), hexp1, hexps]
  ring

/-- `deriv` form of the Appendix C differential equation for `vdfapAuxG`. -/
theorem deriv_vdfapAuxG {s : ℝ} (hs : 0 < s) :
    deriv vdfapAuxG s = (s + 1) / s * vdfapAuxG s + s / (s + 1) - 3 :=
  (hasDerivAt_vdfapAuxG hs).deriv

/-- Derivative of `vdfapAuxH0` on $(0, \infty)$ (Appendix C):
$$h_0'(s) = \frac{s+1}{s}\,(2 - g(s)).$$ -/
theorem hasDerivAt_vdfapAuxH0 {s : ℝ} (hs : 0 < s) :
    HasDerivAt vdfapAuxH0 ((s + 1) / s * (2 - vdfapAuxG s)) s := by
  have heq : vdfapAuxH0 = fun u : ℝ ↦ 2 * Real.log u - Real.log (1 + u) - vdfapAuxG u :=
    funext vdfapAuxH0_eq_sub_vdfapAuxG
  rw [heq]
  have hd1 : HasDerivAt (fun u : ℝ ↦ 2 * Real.log u) (2 * s⁻¹) s := by
    simpa using (Real.hasDerivAt_log hs.ne').const_mul 2
  have hd2 : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) ((1 + s)⁻¹) s := by
    have h1s : 1 + id s ≠ 0 := by dsimp; linarith
    simpa using ((hasDerivAt_id s).const_add 1).log h1s
  refine ((hd1.sub hd2).sub (hasDerivAt_vdfapAuxG hs)).congr_deriv ?_
  field_simp [hs.ne', (by linarith : 1 + s ≠ 0), (by linarith : s + 1 ≠ 0)]
  ring

/-- `deriv` form of the Appendix C derivative formula for `vdfapAuxH0`. -/
theorem deriv_vdfapAuxH0 {s : ℝ} (hs : 0 < s) :
    deriv vdfapAuxH0 s = (s + 1) / s * (2 - vdfapAuxG s) :=
  (hasDerivAt_vdfapAuxH0 hs).deriv

private lemma tendsto_cauchyExpIntegral_neg_atTop :
    Tendsto (fun t : ℝ ↦ Real.cauchyExpIntegral (-t)) atTop (𝓝 0) := by
  have hmaj : Tendsto (fun t : ℝ ↦ Real.exp (-t) / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      Real.tendsto_exp_neg_atTop_nhds_zero.mul tendsto_inv_atTop_zero
  refine squeeze_zero_norm' ?_ hmaj
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 ht, norm_neg,
    Real.norm_of_nonneg (Real.expIntegralE1_pos ht).le]
  exact Real.expIntegralE1_le_exp_neg_div ht

private lemma pos_of_hasDerivAt_neg_of_tendsto_zero {f f' : ℝ → ℝ}
    (hd : ∀ t : ℝ, 0 < t → HasDerivAt f (f' t) t)
    (hneg : ∀ t : ℝ, 0 < t → f' t < 0)
    (hlim : Tendsto f atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) :
    0 < f s := by
  have hanti : StrictAntiOn f (Ioi 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt) fun t ht ↦ ?_
    rw [interior_Ioi] at ht
    rw [(hd t ht).deriv]
    exact hneg t ht
  have hlt : f (s + 1) < f s := hanti hs (by linarith : (0 : ℝ) < s + 1) (by linarith)
  have hle : 0 ≤ f (s + 1) := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop (s + 1)] with t ht
    exact hanti.antitoneOn (by linarith : (0 : ℝ) < s + 1) (by linarith : (0 : ℝ) < t) ht
  linarith

/-- Lower half of Luke's inequality for the exponential integral (Appendix C,
`\cite[p. 201]{luke1969special}`): for every $s > 0$,
$$\frac{s}{s + 1} < -s e^s \mathrm{Ei}(-s).$$ -/
theorem div_add_one_lt_neg_mul_exp_mul_cauchyExpIntegral {s : ℝ} (hs : 0 < s) :
    s / (s + 1) < -s * Real.exp s * Real.cauchyExpIntegral (-s) := by
  let L : ℝ → ℝ := fun t ↦ -Real.cauchyExpIntegral (-t) - Real.exp (-t) / (t + 1)
  have hL_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt L (-Real.exp (-t) / (t * (t + 1) ^ 2)) t := by
    intro t ht
    have hd1 := (hasDerivAt_cauchyExpIntegral_neg ht).neg
    have hd2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) / (u + 1))
        ((-Real.exp (-t) * (t + 1) - Real.exp (-t) * 1) / (t + 1) ^ 2) t :=
      ((hasDerivAt_neg t).exp.congr_deriv (by ring)).div
        ((hasDerivAt_id t).add_const 1) (by dsimp; linarith)
    refine (hd1.sub hd2).congr_deriv ?_
    field_simp [ht.ne', (by linarith : t + 1 ≠ 0)]
    ring
  have hL_neg : ∀ t : ℝ, 0 < t → -Real.exp (-t) / (t * (t + 1) ^ 2) < 0 := by
    intro t ht
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (Real.exp_pos _)) (by positivity)
  have hL_lim : Tendsto L atTop (𝓝 0) := by
    have h2 : Tendsto (fun t : ℝ ↦ Real.exp (-t) / (t + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (by linarith))]
      exact div_le_self (Real.exp_nonneg _) (by linarith)
    simpa [L] using tendsto_cauchyExpIntegral_neg_atTop.neg.sub h2
  have hL_pos : 0 < L s := pos_of_hasDerivAt_neg_of_tendsto_zero hL_deriv hL_neg hL_lim hs
  have hlt : Real.exp (-s) / (s + 1) < -Real.cauchyExpIntegral (-s) := sub_pos.mp hL_pos
  have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hs (Real.exp_pos s))
  calc
    s / (s + 1) = s * Real.exp s * (Real.exp (-s) / (s + 1)) := by
      rw [Real.exp_neg]
      field_simp [(Real.exp_pos s).ne', (by linarith : s + 1 ≠ 0)]
    _ < s * Real.exp s * (-Real.cauchyExpIntegral (-s)) := hmul
    _ = -s * Real.exp s * Real.cauchyExpIntegral (-s) := by ring

/-- Upper half of Luke's inequality for the exponential integral (Appendix C,
`\cite[p. 201]{luke1969special}`): for every $s > 0$,
$$-s e^s \mathrm{Ei}(-s) < \frac{s + 1}{s + 2}.$$ -/
theorem neg_mul_exp_mul_cauchyExpIntegral_lt_add_one_div_add_two {s : ℝ} (hs : 0 < s) :
    -s * Real.exp s * Real.cauchyExpIntegral (-s) < (s + 1) / (s + 2) := by
  let U : ℝ → ℝ := fun t ↦ Real.exp (-t) * (t + 1) / (t * (t + 2)) + Real.cauchyExpIntegral (-t)
  have hU_deriv : ∀ t : ℝ, 0 < t →
      HasDerivAt U (-2 * Real.exp (-t) / (t ^ 2 * (t + 2) ^ 2)) t := by
    intro t ht
    have hd_num : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) * (u + 1))
        (-Real.exp (-t) * (t + 1) + Real.exp (-t)) t := by
      refine (((hasDerivAt_neg t).exp).mul ((hasDerivAt_id t).add_const 1)).congr_deriv ?_
      dsimp
      ring
    have hd_den : HasDerivAt (fun u : ℝ ↦ u * (u + 2)) (2 * t + 2) t := by
      refine ((hasDerivAt_id t).mul ((hasDerivAt_id t).add_const 2)).congr_deriv ?_
      dsimp
      ring
    have hd_quot := hd_num.div hd_den (by positivity)
    refine (hd_quot.add (hasDerivAt_cauchyExpIntegral_neg ht)).congr_deriv ?_
    field_simp [ht.ne', (by linarith : t + 2 ≠ 0)]
    ring
  have hU_neg : ∀ t : ℝ, 0 < t → -2 * Real.exp (-t) / (t ^ 2 * (t + 2) ^ 2) < 0 := by
    intro t ht
    exact div_neg_of_neg_of_pos (by linarith [Real.exp_pos (-t)]) (by positivity)
  have hU_lim : Tendsto U atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-t) * (t + 1) / (t * (t + 2))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ Real.tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [Real.norm_of_nonneg (by positivity)]
      exact div_le_of_le_mul₀ (by positivity) (Real.exp_nonneg _)
        (mul_le_mul_of_nonneg_left (by nlinarith) (Real.exp_nonneg _))
    simpa [U] using h1.add tendsto_cauchyExpIntegral_neg_atTop
  have hU_pos : 0 < U s := pos_of_hasDerivAt_neg_of_tendsto_zero hU_deriv hU_neg hU_lim hs
  have hlt : -Real.cauchyExpIntegral (-s) < Real.exp (-s) * (s + 1) / (s * (s + 2)) := by
    dsimp [U] at hU_pos
    linarith
  have hmul := mul_lt_mul_of_pos_left hlt (mul_pos hs (Real.exp_pos s))
  calc
    -s * Real.exp s * Real.cauchyExpIntegral (-s)
        = s * Real.exp s * (-Real.cauchyExpIntegral (-s)) := by ring
    _ < s * Real.exp s * (Real.exp (-s) * (s + 1) / (s * (s + 2))) := hmul
    _ = (s + 1) / (s + 2) := by
      rw [Real.exp_neg]
      field_simp [hs.ne', (Real.exp_pos s).ne', (by linarith : s + 2 ≠ 0)]

/-- Rational upper bound on `vdfapAuxG` from Appendix C: for every $s > 0$,
$$g(s) < \frac{2s + 3}{s + 2}.$$ -/
theorem vdfapAuxG_lt_div {s : ℝ} (hs : 0 < s) :
    vdfapAuxG s < (2 * s + 3) / (s + 2) := by
  have hs1 : 0 < s + 1 := by linarith
  have hlow := div_add_one_lt_neg_mul_exp_mul_cauchyExpIntegral hs1
  have hup := neg_mul_exp_mul_cauchyExpIntegral_lt_add_one_div_add_two hs
  have hmul1 := mul_lt_mul_of_pos_left hlow (div_pos hs hs1)
  have h1 : s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) < -s / (s + 2) := by
    have hlhs : s / (s + 1) * ((s + 1) / (s + 1 + 1)) = s / (s + 2) := by
      field_simp [hs1.ne', (by linarith : s + 2 ≠ 0), (by linarith : s + 1 + 1 ≠ 0)]
      ring
    have hrhs : s / (s + 1) *
        (-(s + 1) * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1))) =
        -(s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1))) := by
      field_simp [hs1.ne']
    rw [hlhs, hrhs] at hmul1
    rw [neg_div]
    linarith
  have h2 : -3 * s * Real.exp s * Real.cauchyExpIntegral (-s) < 3 * ((s + 1) / (s + 2)) := by
    linarith
  rw [vdfapAuxG_def]
  calc
    s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) -
        3 * s * Real.exp s * Real.cauchyExpIntegral (-s)
        < -s / (s + 2) + 3 * ((s + 1) / (s + 2)) := by linarith
    _ = (2 * s + 3) / (s + 2) := by ring

/-- Uniform upper bound $g(s) < 2$ on $(0, \infty)$ from Appendix C. -/
theorem vdfapAuxG_lt_two {s : ℝ} (hs : 0 < s) :
    vdfapAuxG s < 2 := by
  refine (vdfapAuxG_lt_div hs).trans ?_
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- Strict positivity of $h_0'(s)$ on $(0, \infty)$ (Appendix C). -/
theorem deriv_vdfapAuxH0_pos {s : ℝ} (hs : 0 < s) :
    0 < deriv vdfapAuxH0 s := by
  rw [deriv_vdfapAuxH0 hs]
  exact mul_pos (div_pos (by linarith) hs) (sub_pos.mpr (vdfapAuxG_lt_two hs))

/-- Strict monotonicity of $h_0$ on $(0, \infty)$ (Appendix C). -/
theorem strictMonoOn_vdfapAuxH0 :
    StrictMonoOn vdfapAuxH0 (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun s hs ↦ (hasDerivAt_vdfapAuxH0 hs).continuousAt.continuousWithinAt) fun s hs ↦ ?_
  rw [interior_Ioi] at hs
  exact deriv_vdfapAuxH0_pos hs

/-- Pointwise strict monotonicity of $h_0$: for $0 < s_1 < s_2$, $h_0(s_1) < h_0(s_2)$. -/
theorem vdfapAuxH0_lt_vdfapAuxH0 {s₁ s₂ : ℝ} (hs₁ : 0 < s₁) (h : s₁ < s₂) :
    vdfapAuxH0 s₁ < vdfapAuxH0 s₂ :=
  strictMonoOn_vdfapAuxH0 hs₁ (hs₁.trans h) h

end Papers.arxiv_2305_02706

end
