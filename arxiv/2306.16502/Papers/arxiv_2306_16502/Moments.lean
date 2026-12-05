module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Kernel.Invariance
public import Papers.arxiv_2306_16502.Defs
public import TauCeti.Probability.Process.MarkovChain

import PaperLib.Probability.MarkovProcess.WeightedErgodicity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Papers.arxiv_2306_16502.ConvergenceSGDA
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Moment Bounds for Quasi-Monotone SGDA (`k = 1, 2, 3, 4`)

Pointwise, Markov-kernel drift, invariant-measure, finite-time, and large-time moment bounds of
orders `1..4` for constant step-size SGDA on zero-shift (`lam = 0`) WQSM variational
inequalities, under standard Lean axioms (`Body/Extra.tex` `\label{asm:fourth_noise}`;
`Appendix/App-extrapolation.tex` `\label{lem:moments}`).
Intermediate display lines in `Appendix/App-extrapolation.tex` omit `^2` (lines 15–16), `)` and
`\gamma` (line 65), swap `x_t` and `x_{t+1}` inside conditional expectation (lines 70–71), and omit
`\gamma^2` and the linear cross term (line 91); none affect `\label{lem:moments}`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped ENNReal BigOperators Topology

/-! ### 1. Pointwise 2nd and 4th Moment Algebraic Inequalities -/
section PointwiseBounds
variable {d : ℕ}

private lemma fin0_norm_sub_pow (x y : EuclideanSpace ℝ (Fin 0)) (k : ℕ) [NeZero k] :
    ‖x - y‖ ^ k = 0 := by rw [Subsingleton.elim x y, sub_self, norm_zero, zero_pow (NeZero.ne k)]
private lemma contr_coeff_nonneg {mu ell gamma : ℝ} (hmu : 0 ≤ mu) (hmul : mu ≤ ell) :
    0 ≤ 1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2 := by
  nlinarith [sq_nonneg (1 - mu * gamma), sq_nonneg gamma, show 0 ≤ ell ^ 2 - mu ^ 2 by nlinarith]
private lemma contr_coeff_le_three_halves {ell gamma mu : ℝ} (hell : 0 < ell)
    (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2)) :
    1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2 ≤ 1 - 3 / 2 * (mu * gamma) := by
  have := (le_div_iff₀ (by positivity : 0 < 2 * ell ^ 2)).mp hgle; nlinarith [hg0.le]
private lemma min_mu_eq {mu ell : ℝ} (hmu : 0 < mu) (hmul : mu ≤ ell) :
    min mu (ell ^ 2 / mu) = mu := min_eq_left ((le_div_iff₀ hmu).mpr (by nlinarith))
private lemma min_mu_mul_gamma_bounds {mu ell gamma : ℝ} (hmu : 0 < mu) (hell : 0 < ell)
    (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2)) :
    0 < min mu (ell ^ 2 / mu) * gamma ∧ min mu (ell ^ 2 / mu) * gamma ≤ 1 / 2 :=
  ⟨mul_pos (lt_min hmu (div_pos (sq_pos_of_pos hell) hmu)) hg0,
    (mul_le_mul (min_le_right _ _) hgle hg0.le (by positivity)).trans_eq
      (by field_simp [hmu.ne', hell.ne'])⟩
private lemma sqrt_pow_eq {ρ : ℝ} (hρ : 0 ≤ ρ) : ∀ t : ℕ, Real.sqrt (ρ ^ t) = (Real.sqrt ρ) ^ t
  | 0 => by simp
  | n + 1 => by rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hρ n), sqrt_pow_eq hρ n]
private lemma sqrt_geom_add_le {x r A B : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (hA : 0 ≤ A)
    (hB : 0 ≤ B) (t : ℕ) (h : x ^ 2 ≤ r ^ t * A + B) :
    x ≤ (Real.sqrt r) ^ t * Real.sqrt A + Real.sqrt B := by
  have h2 : Real.sqrt (r ^ t * A + B) ≤ (Real.sqrt r) ^ t * Real.sqrt A + Real.sqrt B := by
    rw [← sqrt_pow_eq hr t, ← Real.sqrt_mul (pow_nonneg hr t)]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, by
      nlinarith [mul_nonneg (Real.sqrt_nonneg (r ^ t * A)) (Real.sqrt_nonneg B),
        Real.sq_sqrt (mul_nonneg (pow_nonneg hr t) hA), Real.sq_sqrt hB]⟩
  exact ((Real.sqrt_sq hx).symm.trans_le (Real.sqrt_le_sqrt h)).trans h2
private lemma k4_div_mu {mu ell sigma deltaKyrt : ℝ} (hmu : mu ≠ 0) (hell : ell ≠ 0) :
    (32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)) / mu =
      32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2) := by field_simp [hmu, hell]
private lemma contr_drift_step_from_raw {mu ell sigma deltaKyrt gamma : ℝ}
    (hmu : 0 < mu) (hell : 0 < ell) (hmul : mu ≤ ell) (hg0 : 0 < gamma)
    (hgle : gamma ≤ mu / (2 * ell ^ 2)) (Y : ℝ) :
    let c0 := 1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2
    c0 ^ 2 * Y ^ 4 + 8 * gamma ^ 2 * c0 * sigma ^ 2 * Y ^ 2 + 3 * gamma ^ 4 * deltaKyrt ^ 4 ≤
      (1 - mu * gamma) * Y ^ 4 +
        (32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 3 := by
  intro c0; have hc0_nn := contr_coeff_nonneg (gamma := gamma) hmu.le hmul
  have hc0_le := contr_coeff_le_three_halves hell hg0 hgle
  have hc0_1 : c0 ≤ 1 := by linarith [mul_pos hmu hg0]
  have hA : c0 ^ 2 * Y ^ 4 ≤ (1 - 3 / 2 * (mu * gamma)) * Y ^ 4 :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have hB : 8 * gamma ^ 2 * c0 * sigma ^ 2 * Y ^ 2 ≤ 8 * gamma ^ 2 * sigma ^ 2 * Y ^ 2 := by
    nlinarith [hc0_1, show 0 ≤ gamma ^ 2 * sigma ^ 2 * Y ^ 2 by positivity]
  have hD : 0 ≤ mu * gamma * Y ^ 4 / 2 + 32 * sigma ^ 4 / mu * gamma ^ 3 -
      8 * gamma ^ 2 * sigma ^ 2 * Y ^ 2 :=
    (div_nonneg (sq_nonneg (mu * gamma * Y ^ 2 - 8 * gamma ^ 2 * sigma ^ 2))
      (by positivity : 0 ≤ 2 * mu * gamma)).trans_eq (by field_simp [hmu.ne', hg0.ne']; ring)
  have h4 := mul_le_mul_of_nonneg_left hgle (by positivity : 0 ≤ 3 * deltaKyrt ^ 4 * gamma ^ 3)
  linarith [show 3 * deltaKyrt ^ 4 * gamma ^ 3 * (mu / (2 * ell ^ 2)) + 32 * sigma ^ 4 / mu *
    gamma ^ 3 = (32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 3 by ring]

variable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {xStar : EuclideanSpace ℝ (Fin d)} {mu ell gamma : ℝ}

/-- On `0 < d`, a zero-shift WQSM `ell`-Lipschitz operator satisfies `mu ≤ ell`. -/
theorem wqsm_mu_le_lipschitz (hd : 0 < d) (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) : mu ≤ ell := by
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he : ‖e‖ = 1 := by simp [e]
  have hb := hwqsm.bound (xStar + e); rw [add_sub_cancel_left, sub_zero, he, one_pow, mul_one] at hb
  have hcs := real_inner_le_norm (V (xStar + e)) e; rw [he, mul_one] at hcs
  have hl : ‖V (xStar + e)‖ ≤ ell := by
    simpa [mem_viSolutions_iff.mp hwqsm.mem_viSolutions, add_sub_cancel_left, he] using
      hlip.bound xStar (xStar + e)
  linarith
private lemma one_sub_mu_gamma_bounds (hd : d ≠ 0) (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2)) :
    0 < mu * gamma ∧ mu * gamma ≤ 1 / 2 := by
  have hmin := min_mu_mul_gamma_bounds hwqsm.mu_pos hlip.pos hg0 hgle
  rwa [min_mu_eq hwqsm.mu_pos (wqsm_mu_le_lipschitz (Nat.pos_of_ne_zero hd) hwqsm hlip)] at hmin

/-- Pointwise contraction of `x - xStar - gamma • V x`. -/
theorem sgda_det_step_norm_sub_sq_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hgamma : 0 ≤ gamma) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x - xStar - gamma • V x‖ ^ 2 ≤
      (1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2) * ‖x - xStar‖ ^ 2 := by
  have hVsq : ‖V x‖ ^ 2 ≤ ell ^ 2 * ‖x - xStar‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _)
    (by simpa [mem_viSolutions_iff.mp hwqsm.mem_viSolutions] using hlip.bound xStar x) 2).trans_eq
    (by ring)
  have h := norm_sub_sq_real (x - xStar) (gamma • V x)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma, mul_pow, real_inner_comm] at h
  rw [h]; nlinarith [hwqsm.bound x, sq_nonneg gamma]

/-- Pointwise quadratic expansion for `sgdaStep V gamma x u` when `lam = 0`. -/
theorem sgdaStep_norm_sub_sq_le_zero_shift (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) (hgamma : 0 ≤ gamma) (x u : EuclideanSpace ℝ (Fin d)) :
    ‖sgdaStep V gamma x u - xStar‖ ^ 2 ≤
      (1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2) * ‖x - xStar‖ ^ 2 -
        2 * gamma * inner ℝ (x - xStar - gamma • V x) u + gamma ^ 2 * ‖u‖ ^ 2 := by
  have h := norm_sub_sq_real (x - xStar - gamma • V x) (gamma • u)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma, mul_pow] at h
  rw [show sgdaStep V gamma x u - xStar = (x - xStar - gamma • V x) - gamma • u by
    simp [sgdaStep_apply]; abel, h]; linarith [sgda_det_step_norm_sub_sq_le hwqsm hlip hgamma x]

/-- Purely algebraic quartic expansion bound for `‖sgdaStep V gamma x u - xStar‖ ^ 4`. -/
theorem sgdaStep_norm_sub_pow4_algebraic (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (xStar x u : EuclideanSpace ℝ (Fin d)) {gamma : ℝ} (hgamma : 0 ≤ gamma) :
    let a := x - xStar - gamma • V x
    ‖sgdaStep V gamma x u - xStar‖ ^ 4 ≤ ‖a‖ ^ 4 - 4 * gamma * ‖a‖ ^ 2 * inner ℝ a u +
      8 * gamma ^ 2 * ‖a‖ ^ 2 * ‖u‖ ^ 2 + 3 * gamma ^ 4 * ‖u‖ ^ 4 := by
  intro a; have hsq := norm_sub_sq_real a (gamma • u)
  rw [real_inner_smul_right, norm_smul, Real.norm_of_nonneg hgamma, mul_pow] at hsq
  have hcs := abs_real_inner_le_norm a u
  have hcs2 : (inner ℝ a u) ^ 2 ≤ ‖a‖ ^ 2 * ‖u‖ ^ 2 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hcs 2).trans_eq (mul_pow _ _ _)
  rw [show sgdaStep V gamma x u - xStar = a - gamma • u by simp [sgdaStep_apply, a]; abel,
    show ‖a - gamma • u‖ ^ 4 = (‖a - gamma • u‖ ^ 2) ^ 2 by ring, hsq]
  nlinarith [mul_le_mul_of_nonneg_left hcs2 (by positivity : 0 ≤ 4 * gamma ^ 2),
    mul_le_mul_of_nonneg_left ((neg_le_abs (inner ℝ a u)).trans hcs)
      (by positivity : 0 ≤ 4 * gamma ^ 3 * ‖u‖ ^ 2),
    sq_nonneg (gamma * ‖u‖ * (‖a‖ - gamma * ‖u‖))]

/-- Pointwise quartic inequality for `sgdaStep V gamma x u`. -/
theorem sgdaStep_norm_sub_pow4_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hgamma : 0 ≤ gamma) (x u : EuclideanSpace ℝ (Fin d)) :
    let c0 := 1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2
    ‖sgdaStep V gamma x u - xStar‖ ^ 4 ≤ c0 ^ 2 * ‖x - xStar‖ ^ 4 -
      4 * gamma * ‖x - xStar - gamma • V x‖ ^ 2 * inner ℝ (x - xStar - gamma • V x) u +
      8 * gamma ^ 2 * c0 * ‖x - xStar‖ ^ 2 * ‖u‖ ^ 2 + 3 * gamma ^ 4 * ‖u‖ ^ 4 := by
  intro c0; have halg := sgdaStep_norm_sub_pow4_algebraic V xStar x u hgamma
  by_cases hd : d = 0
  · subst hd; simpa [Subsingleton.elim x xStar, Subsingleton.elim (V x) (V xStar),
      mem_viSolutions_iff.mp hwqsm.mem_viSolutions] using halg
  · have hdet := sgda_det_step_norm_sub_sq_le hwqsm hlip hgamma x
    have hdet2 : ‖x - xStar - gamma • V x‖ ^ 4 ≤ c0 ^ 2 * ‖x - xStar‖ ^ 4 := by
      simpa only [← pow_mul, mul_pow] using pow_le_pow_left₀ (sq_nonneg _) hdet 2
    nlinarith [mul_le_mul_of_nonneg_right hdet (sq_nonneg ‖u‖), sq_nonneg gamma]
end PointwiseBounds

/-! ### 2. Kernel Drift Inequalities (`sgdaKernel`) -/
section KernelDrift
variable {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {xStar : EuclideanSpace ℝ (Fin d)} {mu ell sigma deltaKyrt gamma : ℝ}
variable {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}

private lemma sgdaKernel_norm_sub_pow_eq (hV : Measurable V) (gamma : ℝ) [IsMarkovKernel νU]
    (xStar x : EuclideanSpace ℝ (Fin d)) {k : ℕ} (hk : Integrable (fun u ↦ ‖u‖ ^ k) (νU x)) :
    Integrable (fun y ↦ ‖y - xStar‖ ^ k) (sgdaKernel V gamma νU x) ∧
      Integrable (fun u ↦ ‖sgdaStep V gamma x u - xStar‖ ^ k) (νU x) ∧
      ∫ y, ‖y - xStar‖ ^ k ∂(sgdaKernel V gamma νU x) =
        ∫ u, ‖sgdaStep V gamma x u - xStar‖ ^ k ∂(νU x) := by
  have hm : Measurable (sgdaStep V gamma x) :=
    (measurable_uncurry_sgdaStep hV gamma).comp (measurable_const.prodMk measurable_id)
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y - xStar‖ ^ k) :=
    (continuous_id.sub continuous_const).norm.pow k
  have hint_u : Integrable (fun u ↦ ‖sgdaStep V gamma x u - xStar‖ ^ k) (νU x) := by
    refine (((integrable_const (‖x - xStar - gamma • V x‖ ^ k)).add
      (hk.const_mul (|gamma| ^ k))).const_mul (2 ^ (k - 1))).mono'
      (hc.measurable.comp hm).aestronglyMeasurable (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) k),
      show sgdaStep V gamma x u - xStar = (x - xStar - gamma • V x) - gamma • u by
        simp [sgdaStep_apply]; abel]
    have htri : ‖(x - xStar - gamma • V x) - gamma • u‖ ≤
        ‖x - xStar - gamma • V x‖ + |gamma| * ‖u‖ := by
      simpa [norm_smul, Real.norm_eq_abs] using norm_sub_le (x - xStar - gamma • V x) (gamma • u)
    simpa [mul_pow] using (pow_le_pow_left₀ (norm_nonneg _) htri k).trans
      (add_pow_le (norm_nonneg _) (mul_nonneg (abs_nonneg gamma) (norm_nonneg u)) k)
  rw [sgdaKernel_apply hV gamma νU x]
  exact ⟨(integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable).mpr hint_u, hint_u,
    integral_map hm.aemeasurable hc.aestronglyMeasurable⟩
private lemma kernel_integral_drift_le {μ : Measure (EuclideanSpace ℝ (Fin d))}
    [IsProbabilityMeasure μ] {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    {a : EuclideanSpace ℝ (Fin d)} {C0 c1 c2 c4 B2 B4 : ℝ} (hc2 : 0 ≤ c2) (hc4 : 0 ≤ c4)
    (hmean : Integrable id μ ∧ ∫ u, u ∂μ = 0)
    (h2 : Integrable (fun u ↦ ‖u‖ ^ 2) μ ∧ ∫ u, ‖u‖ ^ 2 ∂μ ≤ B2)
    (hg : Integrable g μ ∧ ∫ u, g u ∂μ ≤ B4) (hf : Integrable f μ)
    (hmono : ∀ u, f u ≤ C0 - c1 * inner ℝ a u + c2 * ‖u‖ ^ 2 + c4 * g u) :
    ∫ u, f u ∂μ ≤ C0 + c2 * B2 + c4 * B4 := by
  have hmean1 : Integrable (fun u ↦ u) μ := hmean.1
  have h12 : Integrable (fun u ↦ C0 - c1 * inner ℝ a u) μ :=
    (integrable_const C0).sub ((hmean1.const_inner a).const_mul c1)
  have h123 : Integrable (fun u ↦ C0 - c1 * inner ℝ a u + c2 * ‖u‖ ^ 2) μ :=
    h12.add (h2.1.const_mul c2)
  have hle := integral_mono hf (h123.add (hg.1.const_mul c4)) hmono
  dsimp only [Pi.add_apply] at hle
  rw [integral_add h123 (hg.1.const_mul c4), integral_add h12 (h2.1.const_mul c2),
    integral_sub (integrable_const C0) ((hmean1.const_inner a).const_mul c1), integral_const,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_inner hmean1 a,
    hmean.2, inner_zero_right, mul_zero, sub_zero, probReal_univ, smul_eq_mul, one_mul] at hle
  nlinarith [mul_le_mul_of_nonneg_left h2.2 hc2, mul_le_mul_of_nonneg_left hg.2 hc4]

/-- One-step quadratic Foster–Lyapunov drift for `sgdaKernel` when `lam = 0`. -/
theorem sgdaKernel_norm_sub_sq_drift (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ ‖y - xStar‖ ^ 2) (sgdaKernel V gamma νU x) ∧
      ∫ y, ‖y - xStar‖ ^ 2 ∂(sgdaKernel V gamma νU x) ≤
        (1 - min mu (ell ^ 2 / mu) * gamma) * ‖x - xStar‖ ^ 2 + gamma ^ 2 * sigma ^ 2 := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar 2]
    exact ⟨integrable_zero _ _ _, by rw [integral_zero, mul_zero, zero_add]; positivity⟩
  · rw [min_mu_eq hwqsm.mu_pos (wqsm_mu_le_lipschitz (Nat.pos_of_ne_zero hd) hwqsm hlip)]
    obtain ⟨hint_y, hint_u, heq⟩ :=
      sgdaKernel_norm_sub_pow_eq hlip.measurable gamma xStar x (hvar x).1
    have hle := kernel_integral_drift_le (g := fun _ ↦ 0) (B4 := 0) (sq_nonneg gamma) le_rfl
      (hmean x) (hvar x) ⟨integrable_zero _ _ _, by rw [integral_zero]⟩ hint_u fun u ↦ by
        simpa only [zero_mul, add_zero] using
          sgdaStep_norm_sub_sq_le_zero_shift hwqsm hlip hgamma_pos.le x u
    have := contr_coeff_le_three_halves hlip.pos hgamma_pos hgamma_le
    exact ⟨hint_y, heq.trans_le
      (by nlinarith [sq_nonneg ‖x - xStar‖, mul_pos hwqsm.mu_pos hgamma_pos])⟩

/-- One-step quartic Foster–Lyapunov drift for `sgdaKernel` when `lam = 0`. -/
theorem sgdaKernel_norm_sub_pow4_drift (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (h4 : ∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) ≤ deltaKyrt ^ 4)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ mu / (2 * ell ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun y ↦ ‖y - xStar‖ ^ 4) (sgdaKernel V gamma νU x) ∧
      ∫ y, ‖y - xStar‖ ^ 4 ∂(sgdaKernel V gamma νU x) ≤
        (1 - min mu (ell ^ 2 / mu) * gamma) * ‖x - xStar‖ ^ 4 +
          (32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 3 := by
  obtain ⟨_, _, hmean, hvar⟩ := isZeroMeanBoundedVarNoise_iff.mp hνU
  obtain ⟨hint_y, hint_u, heq⟩ :=
    sgdaKernel_norm_sub_pow_eq hlip.measurable gamma xStar x (h4 x).1
  refine ⟨hint_y, ?_⟩
  by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar 4]; rw [integral_zero, mul_zero, zero_add]
    have hmu := hwqsm.mu_pos; have hell := hlip.pos; positivity
  · have hmul := wqsm_mu_le_lipschitz (Nat.pos_of_ne_zero hd) hwqsm hlip
    rw [min_mu_eq hwqsm.mu_pos hmul, heq]
    let c0 := 1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2
    have hc0 := contr_coeff_nonneg (gamma := gamma) hwqsm.mu_pos.le hmul
    have hle := kernel_integral_drift_le (by positivity : 0 ≤ 8 * gamma ^ 2 * c0 * ‖x - xStar‖ ^ 2)
      (by positivity : 0 ≤ 3 * gamma ^ 4) (hmean x) (hvar x) (h4 x) hint_u fun u ↦
        sgdaStep_norm_sub_pow4_le hwqsm hlip hgamma_pos.le x u
    have hdrift := contr_drift_step_from_raw hwqsm.mu_pos hlip.pos hmul hgamma_pos hgamma_le
      ‖x - xStar‖ (sigma := sigma) (deltaKyrt := deltaKyrt)
    dsimp only [c0] at hle hdrift; linarith

/-- Shifted Lyapunov drift `1 + ‖x - xStar‖ ^ 4` for `sgdaKernel`. -/
theorem sgdaKernel_one_add_norm_sub_pow4_drift (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) (hνU : IsZeroMeanBoundedVarNoise νU sigma)
    (h4 : ∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) ≤ deltaKyrt ^ 4)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ mu / (2 * ell ^ 2))
    (x : EuclideanSpace ℝ (Fin d)) :
    let c4 := min mu (ell ^ 2 / mu)
    let K4 := 32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)
    Integrable (fun y ↦ 1 + ‖y - xStar‖ ^ 4) (sgdaKernel V gamma νU x) ∧
      ∫ y, (1 + ‖y - xStar‖ ^ 4) ∂(sgdaKernel V gamma νU x) ≤
        (1 - c4 * gamma) * (1 + ‖x - xStar‖ ^ 4) + (c4 * gamma + K4 * gamma ^ 3) := by
  intro c4 K4; have _ : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  obtain ⟨hint, hdrift⟩ := sgdaKernel_norm_sub_pow4_drift hwqsm hlip hνU h4 hgamma_pos hgamma_le x
  refine ⟨(integrable_const 1).add hint, ?_⟩
  rw [integral_add (integrable_const 1) hint, integral_const, probReal_univ, smul_eq_mul, one_mul]
  linarith
end KernelDrift

/-! ### 3. Stationary Moment Bounds Under Any Invariant Measure (`k ∈ {1, 2, 3, 4}`) -/
section InvariantMoments
variable {d : ℕ} {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {xStar : EuclideanSpace ℝ (Fin d)} {mu ell sigma deltaKyrt G gamma : ℝ}
variable {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
variable {π : Measure (EuclideanSpace ℝ (Fin d))}

private lemma moment1_of_moment2_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hsigma : 0 < sigma) (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2)) {M20 : ℝ}
    (hM20 : 0 ≤ M20) {X : Ω → EuclideanSpace ℝ (Fin d)} (hX : AEStronglyMeasurable X P)
    (hint2 : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P) {t : ℕ}
    (hm2 : ∫ ω, ‖X ω - xStar‖ ^ 2 ∂P ≤ (1 - mu * gamma) ^ t * M20 + (sigma ^ 2 / mu) * gamma) :
    Integrable (fun ω ↦ ‖X ω - xStar‖) P ∧ ∫ ω, ‖X ω - xStar‖ ∂P ≤
      (Real.sqrt (1 - mu * gamma)) ^ t * Real.sqrt M20 +
        (sigma / Real.sqrt mu) * Real.sqrt gamma := by
  have hasm := hX.sub (aestronglyMeasurable_const (b := xStar))
  refine ⟨by simpa [pow_one] using integrable_norm_pow_of_le hasm (by norm_num : 1 ≤ 2) hint2, ?_⟩
  have hmu := hwqsm.mu_pos; by_cases hd : d = 0
  · subst hd; simp_rw [show ∀ ω, ‖X ω - xStar‖ = 0 from fun ω ↦ by
      simpa using fin0_norm_sub_pow (X ω) xStar 1, integral_zero]; positivity
  · have hcs : (∫ ω, ‖X ω - xStar‖ ∂P) ^ 2 ≤ ∫ ω, ‖X ω - xStar‖ ^ 2 ∂P := by
      simpa [mul_one, integral_const, probReal_univ] using
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          ((memLp_two_iff_integrable_sq_norm hasm.norm).mpr (by simpa using hint2)) (memLp_const 1)
    exact (sqrt_geom_add_le (integral_nonneg fun _ ↦ norm_nonneg _)
      (by linarith [(one_sub_mu_gamma_bounds hd hwqsm hlip hg0 hgle).2]) hM20 (by positivity)
      t (hcs.trans hm2)).trans_eq (by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hsigma.le])
private lemma moment3_of_moment2_moment4_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2))
    {M20 M40 : ℝ} (hM20 : 0 ≤ M20) (hM40 : 0 ≤ M40) {X : Ω → EuclideanSpace ℝ (Fin d)}
    (hX : AEStronglyMeasurable X P) (hint2 : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P)
    (hint4 : Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 4) P) {t : ℕ}
    (hm2 : ∫ ω, ‖X ω - xStar‖ ^ 2 ∂P ≤ (1 - mu * gamma) ^ t * M20 + (sigma ^ 2 / mu) * gamma)
    (hm4 : ∫ ω, ‖X ω - xStar‖ ^ 4 ∂P ≤ (1 - mu * gamma) ^ t * M40 +
      (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 2) :
    let C4 := 32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)
    Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 3) P ∧ ∫ ω, ‖X ω - xStar‖ ^ 3 ∂P ≤
      (Real.sqrt (1 - mu * gamma)) ^ t *
          Real.sqrt (M20 * M40 + M20 * C4 * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * M40) +
        Real.sqrt ((sigma ^ 2 / mu) * C4) * gamma ^ (3 / 2 : ℝ) := by
  intro C4; have hasm := hX.sub (aestronglyMeasurable_const (b := xStar))
  refine ⟨integrable_norm_pow_of_le hasm (by norm_num : 3 ≤ 4) hint4, ?_⟩
  have hmu := hwqsm.mu_pos; have hell := hlip.pos; have hC4 : 0 ≤ C4 := by dsimp [C4]; positivity
  by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar 3, integral_zero]; positivity
  · have hmin := one_sub_mu_gamma_bounds hd hwqsm hlip hg0 hgle
    have h1mg : 0 ≤ 1 - mu * gamma := by linarith [hmin.2]
    have hcs : (∫ ω, ‖X ω - xStar‖ ^ 3 ∂P) ^ 2 ≤
        (∫ ω, ‖X ω - xStar‖ ^ 2 ∂P) * ∫ ω, ‖X ω - xStar‖ ^ 4 ∂P := by
      simpa [← pow_succ', ← pow_mul] using
        TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
          ((memLp_two_iff_integrable_sq_norm hasm.norm).mpr (by simpa using hint2))
          ((memLp_two_iff_integrable_sq_norm (hasm.norm.pow 2)).mpr
            (by simpa [Real.norm_of_nonneg (sq_nonneg _), ← pow_mul] using hint4))
    have hpm := mul_le_mul hm2 hm4 (integral_nonneg fun _ ↦ by positivity) (by positivity)
    have hsq := mul_le_mul_of_nonneg_right (by
      nlinarith [pow_nonneg h1mg t, pow_le_one₀ (n := t) h1mg (by linarith [hmin.1])] :
      ((1 - mu * gamma) ^ t) ^ 2 ≤ (1 - mu * gamma) ^ t) (mul_nonneg hM20 hM40)
    have hmul_le : ((1 - mu * gamma) ^ t * M20 + (sigma ^ 2 / mu) * gamma) *
        ((1 - mu * gamma) ^ t * M40 + C4 * gamma ^ 2) ≤
        (1 - mu * gamma) ^ t *
          (M20 * M40 + M20 * C4 * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * M40) +
        (sigma ^ 2 / mu) * C4 * gamma ^ 3 := by
      have hhexp : ((1 - mu * gamma) ^ t * M20 + (sigma ^ 2 / mu) * gamma) *
          ((1 - mu * gamma) ^ t * M40 + C4 * gamma ^ 2) =
          ((1 - mu * gamma) ^ t) ^ 2 * (M20 * M40) +
            (1 - mu * gamma) ^ t *
              (M20 * C4 * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * M40) +
            (sigma ^ 2 / mu) * C4 * gamma ^ 3 := by ring
      linarith
    refine (sqrt_geom_add_le (integral_nonneg fun _ ↦ by positivity) h1mg (by positivity)
      (by positivity) t (hcs.trans (hpm.trans hmul_le))).trans_eq ?_
    rw [Real.sqrt_mul (mul_nonneg (by positivity) hC4), Real.sqrt_eq_rpow (gamma ^ 3),
      ← Real.rpow_natCast gamma 3, ← Real.rpow_mul hg0.le]
    norm_num
private lemma sgda_invariant_pow_le {k : ℕ} [NeZero k] {b coeff : ℝ}
    (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell) (hg0 : 0 < gamma)
    (hgle : gamma ≤ mu / (2 * ell ^ 2)) [IsMarkovKernel νU] [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π)
    (hdrift : ∀ x, Integrable (fun y ↦ ‖y - xStar‖ ^ k) (sgdaKernel V gamma νU x) ∧
      ∫ y, ‖y - xStar‖ ^ k ∂(sgdaKernel V gamma νU x) ≤
        (1 - min mu (ell ^ 2 / mu) * gamma) * ‖x - xStar‖ ^ k + b)
    (hdiv : ∀ (_ : d ≠ 0), b / (mu * gamma) = coeff) (hb : 0 ≤ b) (hcoeff : 0 ≤ coeff) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ k) π ∧ ∫ x, ‖x - xStar‖ ^ k ∂π ≤ coeff := by
  by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar k]; exact ⟨integrable_zero _ _ _, by simpa⟩
  · have hmin := min_mu_mul_gamma_bounds hwqsm.mu_pos hlip.pos hg0 hgle
    have hres := integrable_and_integral_le_of_drift_invariant (V := fun x ↦ ‖x - xStar‖ ^ k)
      ((continuous_id.sub continuous_const).norm.pow k).measurable
      (fun _ ↦ pow_nonneg (norm_nonneg _) k) (by linarith [hmin.1]) hb hdrift hπ
    exact ⟨hres.1, hres.2.trans_eq (by rw [min_mu_eq hwqsm.mu_pos (wqsm_mu_le_lipschitz
      (Nat.pos_of_ne_zero hd) hwqsm hlip), sub_sub_cancel, hdiv hd])⟩

/-- Stationary quartic moment bound under any `sgdaKernel`-invariant probability measure `π`. -/
theorem sgda_invariant_moment4_le (hwqsm : IsWQSM V xStar mu 0)
    (hfourth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π ∧ ∫ x, ‖x - xStar‖ ^ 4 ∂π ≤
      (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 2 := by
  obtain ⟨hlip, _, _, _, h4, _⟩ := hasFourthOrderSmoothNoise_iff.mp hfourth
  have := (isZeroMeanBoundedVarNoise_iff.mp hνU).1; have hmu := hwqsm.mu_pos; have hell := hlip.pos
  exact sgda_invariant_pow_le hwqsm hlip hgamma_pos hgamma_le hπ
    (fun x ↦ sgdaKernel_norm_sub_pow4_drift hwqsm hlip hνU
      (fun z ↦ ⟨(h4 z).1, (h4 z).2.le⟩) hgamma_pos hgamma_le x)
    (fun _ ↦ by field_simp [hmu.ne', hell.ne', hgamma_pos.ne']) (by positivity) (by positivity)

/-- Fourth-moment integrability under any `sgdaKernel`-invariant probability measure `π`. -/
theorem sgda_invariant_integrable_pow4 (hwqsm : IsWQSM V xStar mu 0)
    (hfourth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) π :=
  (sgda_invariant_moment4_le hwqsm hfourth hνU hgamma_pos hgamma_le hπ).1

/-- Integrability of `‖x - xStar‖ ^ k` for `k ≤ 4` under any invariant probability measure `π`. -/
theorem sgda_invariant_integrable_pow (hwqsm : IsWQSM V xStar mu 0)
    (hfourth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ k) π :=
  integrable_norm_pow_of_le (continuous_id.sub continuous_const).aestronglyMeasurable hk
    (sgda_invariant_integrable_pow4 hwqsm hfourth hνU hgamma_pos hgamma_le hπ)

/-- Stationary quadratic moment bound under any `sgdaKernel`-invariant probability measure `π`. -/
theorem sgda_invariant_moment2_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 2) π ∧
      ∫ x, ‖x - xStar‖ ^ 2 ∂π ≤ (sigma ^ 2 / mu) * gamma := by
  have := (isZeroMeanBoundedVarNoise_iff.mp hνU).1; have hmu := hwqsm.mu_pos
  exact sgda_invariant_pow_le hwqsm hlip hgamma_pos hgamma_le hπ
    (fun x ↦ sgdaKernel_norm_sub_sq_drift hwqsm hlip hνU hgamma_pos hgamma_le x)
    (fun _ ↦ by field_simp [hmu.ne', hgamma_pos.ne']) (by positivity) (by positivity)

/-- Stationary first-moment bound under any `sgdaKernel`-invariant probability measure `π`. -/
theorem sgda_invariant_moment1_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖) π ∧
      ∫ x, ‖x - xStar‖ ∂π ≤ (sigma / Real.sqrt mu) * Real.sqrt gamma := by
  obtain ⟨hint2, _⟩ := sgda_invariant_moment2_le hwqsm hlip hνU hgamma_pos hgamma_le hπ
  simpa using moment1_of_moment2_bound hwqsm hlip (isZeroMeanBoundedVarNoise_iff.mp hνU).2.1
    hgamma_pos hgamma_le le_rfl continuous_id.aestronglyMeasurable hint2 (t := 0) (by simpa)

/-- Stationary cubic moment bound under any `sgdaKernel`-invariant probability measure `π`. -/
theorem sgda_invariant_moment3_le (hwqsm : IsWQSM V xStar mu 0)
    (hfourth : HasFourthOrderSmoothNoise V νU ell deltaKyrt G)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) [IsProbabilityMeasure π]
    (hπ : (sgdaKernel V gamma νU).Invariant π) :
    Integrable (fun x ↦ ‖x - xStar‖ ^ 3) π ∧
      ∫ x, ‖x - xStar‖ ^ 3 ∂π ≤ Real.sqrt ((sigma ^ 2 / mu) *
        (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2))) * gamma ^ (3 / 2 : ℝ) := by
  obtain ⟨hlip, _⟩ := hasFourthOrderSmoothNoise_iff.mp hfourth
  obtain ⟨hint2, _⟩ := sgda_invariant_moment2_le hwqsm hlip hνU hgamma_pos hgamma_le hπ
  obtain ⟨hint4, _⟩ := sgda_invariant_moment4_le hwqsm hfourth hνU hgamma_pos hgamma_le hπ
  simpa using moment3_of_moment2_moment4_bound hwqsm hlip hgamma_pos hgamma_le le_rfl le_rfl
    continuous_id.aestronglyMeasurable hint2 hint4 (t := 0) (by simpa) (by simpa)
end InvariantMoments

/-! ### 4. Filtered Conditional Drift and Finite-Time / Asymptotic Moments (`lem:moments`) -/
section FiniteTimeMoments
variable {d : ℕ}

private lemma memLp_lipschitz_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℝ≥0∞) {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell : ℝ} (hlip : IsLipschitzOp V ell) {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f p P) :
    MemLp (fun ω ↦ V (f ω)) p P :=
  ((memLp_const ‖V 0‖).add (hf.norm.const_smul ell)).mono'
    (hlip.continuous.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith [norm_sub_norm_le (V (f ω)) (V 0), (hlip.bound 0 (f ω)).trans_eq (by rw [sub_zero])])
private lemma memLp_sgda_process {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell gamma : ℝ} (p : ℝ≥0∞) (hlip : IsLipschitzOp V ell)
    {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hξ : ∀ t, MemLp (ξ t) p P)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω)) (hx0 : MemLp (x 0) p P) :
    ∀ t, MemLp (x t) p P
  | 0 => hx0
  | t + 1 =>
    have ih := memLp_sgda_process p hlip hξ hstep hx0 t
    (show x (t + 1) = fun ω ↦ x t ω - gamma • (V (x t ω) + ξ t ω) from
      funext fun ω ↦ by simpa only [sgdaStep_apply] using hstep t ω) ▸
      ih.sub (((memLp_lipschitz_comp p hlip ih).add (hξ t)).const_smul gamma)
/-- Filtered stochastic oracle assumption for SGDA with uniformly bounded conditional fourth
moments (`0 < deltaKyrt`, `ξ t ∈ L^4(P)`, `P[‖ξ t‖ ^ 4 | ℱ t] ≤ deltaKyrt ^ 4`). -/
def IsFilteredSGDAFourthOracle {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (sigma deltaKyrt : ℝ) : Prop :=
  IsFilteredSGDAOracle P ℱ x ξ sigma ∧ 0 < deltaKyrt ∧ (∀ t, MemLp (ξ t) 4 P) ∧
    ∀ t, P[fun ω ↦ ‖ξ t ω‖ ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ deltaKyrt ^ 4

/-- Definitional unfolding of `IsFilteredSGDAFourthOracle`. -/
theorem isFilteredSGDAFourthOracle_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (sigma deltaKyrt : ℝ) :
    IsFilteredSGDAFourthOracle P ℱ x ξ sigma deltaKyrt =
      (IsFilteredSGDAOracle P ℱ x ξ sigma ∧ 0 < deltaKyrt ∧ (∀ t, MemLp (ξ t) 4 P) ∧
        ∀ t, P[fun ω ↦ ‖ξ t ω‖ ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ deltaKyrt ^ 4) := by rfl

@[simp, grind =]
theorem isFilteredSGDAFourthOracle_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {sigma deltaKyrt : ℝ} :
    IsFilteredSGDAFourthOracle P ℱ x ξ sigma deltaKyrt ↔
      IsFilteredSGDAOracle P ℱ x ξ sigma ∧ 0 < deltaKyrt ∧ (∀ t, MemLp (ξ t) 4 P) ∧
        ∀ t, P[fun ω ↦ ‖ξ t ω‖ ^ 4 | ℱ t] ≤ᵐ[P] fun _ ↦ deltaKyrt ^ 4 := by rfl

/-- Per-step contraction rate for moment order `k` (`1 - mu * gamma` for `k ∈ {2, 4}`,
`Real.sqrt (1 - mu * gamma)` for `k ∈ {1, 3}`). -/
def sgdaMomentRate (mu gamma : ℝ) (k : ℕ) : ℝ :=
  if k = 2 ∨ k = 4 then 1 - mu * gamma else Real.sqrt (1 - mu * gamma)

/-- Definitional unfolding of `sgdaMomentRate`. -/
theorem sgdaMomentRate_def (mu gamma : ℝ) : sgdaMomentRate mu gamma =
    fun k ↦ if k = 2 ∨ k = 4 then 1 - mu * gamma else Real.sqrt (1 - mu * gamma) := by rfl

@[simp, grind =]
theorem sgdaMomentRate_apply (mu gamma : ℝ) (k : ℕ) : sgdaMomentRate mu gamma k =
    if k = 2 ∨ k = 4 then 1 - mu * gamma else Real.sqrt (1 - mu * gamma) := by rfl

/-- Asymptotic step-size coefficient `C_k` multiplying `gamma ^ (k / 2)` for `k ∈ {1..4}`. -/
def sgdaMomentAsympCoeff (mu ell sigma deltaKyrt : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then sigma / Real.sqrt mu else if k = 2 then sigma ^ 2 / mu else if k = 3 then
    Real.sqrt ((sigma ^ 2 / mu) *
      (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)))
  else if k = 4 then 32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2) else 0

/-- Definitional unfolding of `sgdaMomentAsympCoeff`. -/
theorem sgdaMomentAsympCoeff_def (mu ell sigma deltaKyrt : ℝ) :
    sgdaMomentAsympCoeff mu ell sigma deltaKyrt = fun k ↦
      if k = 1 then sigma / Real.sqrt mu else if k = 2 then sigma ^ 2 / mu else
      if k = 3 then Real.sqrt ((sigma ^ 2 / mu) *
        (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)))
      else if k = 4 then 32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)
      else 0 := by rfl

@[simp, grind =]
theorem sgdaMomentAsympCoeff_apply (mu ell sigma deltaKyrt : ℝ) (k : ℕ) :
    sgdaMomentAsympCoeff mu ell sigma deltaKyrt k =
      if k = 1 then sigma / Real.sqrt mu else if k = 2 then sigma ^ 2 / mu else
      if k = 3 then Real.sqrt ((sigma ^ 2 / mu) *
        (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)))
      else if k = 4 then 32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)
      else 0 := by rfl

/-- Initial-moment transient coefficient `A_k` multiplying `(sgdaMomentRate mu gamma k) ^ t`. -/
def sgdaMomentTransient (m20 m40 mu ell sigma deltaKyrt gamma : ℝ) (k : ℕ) : ℝ :=
  if k = 1 then Real.sqrt m20 else if k = 2 then m20 else if k = 3 then
    Real.sqrt (m20 * m40 + m20 * (32 * sigma ^ 4 / mu ^ 2 +
      3 * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * m40)
  else if k = 4 then m40 else 0

/-- Definitional unfolding of `sgdaMomentTransient`. -/
theorem sgdaMomentTransient_def (m20 m40 mu ell sigma deltaKyrt gamma : ℝ) :
    sgdaMomentTransient m20 m40 mu ell sigma deltaKyrt gamma = fun k ↦
      if k = 1 then Real.sqrt m20 else if k = 2 then m20 else if k = 3 then
        Real.sqrt (m20 * m40 + m20 * (32 * sigma ^ 4 / mu ^ 2 +
          3 * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * m40)
      else if k = 4 then m40 else 0 := by rfl

@[simp, grind =]
theorem sgdaMomentTransient_apply (m20 m40 mu ell sigma deltaKyrt gamma : ℝ) (k : ℕ) :
    sgdaMomentTransient m20 m40 mu ell sigma deltaKyrt gamma k =
      if k = 1 then Real.sqrt m20 else if k = 2 then m20 else if k = 3 then
        Real.sqrt (m20 * m40 + m20 * (32 * sigma ^ 4 / mu ^ 2 +
          3 * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * m40)
      else if k = 4 then m40 else 0 := by rfl

private lemma condExp_norm_sq_mul_inner_zero {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f ξ : Ω → E} (hf_sm : StronglyMeasurable[m] f) (hf_L4 : MemLp f 4 P)
    (hξ_L4 : MemLp ξ 4 P) (hξ_zero : P[ξ | m] =ᵐ[P] 0) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 * inner ℝ (f ω) (ξ ω)) P ∧
      P[fun ω ↦ ‖f ω‖ ^ 2 * inner ℝ (f ω) (ξ ω) | m] =ᵐ[P] 0 := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2 * inner ℝ (f ω) (ξ ω)) P :=
    ((hf_L4.integrable_norm_pow (by norm_num)).add (hξ_L4.integrable_norm_pow
      (by norm_num))).mono' ((hf_L4.aestronglyMeasurable.norm.pow 2).mul
        (hf_L4.aestronglyMeasurable.inner hξ_L4.aestronglyMeasurable))
      (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
        nlinarith [mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (f ω) (ξ ω))
          (sq_nonneg ‖f ω‖), sq_nonneg (‖f ω‖ ^ 2 - ‖ξ ω‖ ^ 2),
          sq_nonneg (‖f ω‖ * (‖f ω‖ - ‖ξ ω‖)), pow_nonneg (norm_nonneg (ξ ω)) 4])
  have heq : (fun ω ↦ ‖f ω‖ ^ 2 * inner ℝ (f ω) (ξ ω)) =
      fun ω ↦ (innerSL ℝ) (‖f ω‖ ^ 2 • f ω) (ξ ω) :=
    funext fun ω ↦ by rw [innerSL_apply_apply, real_inner_smul_left]
  refine ⟨hint, heq ▸ ?_⟩
  filter_upwards [condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ)
      ((hf_sm.norm.pow 2).smul hf_sm) (heq ▸ hint) (hξ_L4.integrable (by norm_num)),
    hξ_zero] with ω hp hz
  change P[fun ω ↦ (innerSL ℝ) (‖f ω‖ ^ 2 • f ω) (ξ ω) | m] ω =
    (innerSL ℝ) (‖f ω‖ ^ 2 • f ω) (P[ξ | m] ω) at hp
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, map_zero]
private lemma condExp_norm_sq_mul_norm_sq_le {Ω E : Type*} {m mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [NormedAddCommGroup E] {f ξ : Ω → E} {sigma : ℝ}
    (hf_sm : StronglyMeasurable[m] f) (hf_L4 : MemLp f 4 P) (hξ_L4 : MemLp ξ 4 P)
    (hξ_var : P[fun ω ↦ ‖ξ ω‖ ^ 2 | m] ≤ᵐ[P] fun _ ↦ sigma ^ 2) :
    Integrable (fun ω ↦ ‖f ω‖ ^ 2 * ‖ξ ω‖ ^ 2) P ∧
      P[fun ω ↦ ‖f ω‖ ^ 2 * ‖ξ ω‖ ^ 2 | m] ≤ᵐ[P] fun ω ↦ sigma ^ 2 * ‖f ω‖ ^ 2 := by
  have hint : Integrable (fun ω ↦ ‖f ω‖ ^ 2 * ‖ξ ω‖ ^ 2) P :=
    ((hf_L4.integrable_norm_pow (by norm_num)).add (hξ_L4.integrable_norm_pow
      (by norm_num))).mono' ((hf_L4.aestronglyMeasurable.norm.pow 2).mul
        (hξ_L4.aestronglyMeasurable.norm.pow 2)) (Eventually.of_forall fun ω ↦ by
        dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (by positivity)]
        nlinarith [sq_nonneg (‖f ω‖ ^ 2 - ‖ξ ω‖ ^ 2), sq_nonneg (‖f ω‖ * ‖ξ ω‖)])
  refine ⟨hint, ?_⟩
  filter_upwards [condExp_mul_of_stronglyMeasurable_left (hf_sm.norm.pow 2) hint
      ((hξ_L4.mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)).integrable_norm_pow two_ne_zero),
    hξ_var] with ω hp hv
  rw [show P[fun ω ↦ ‖f ω‖ ^ 2 * ‖ξ ω‖ ^ 2 | m] ω = ‖f ω‖ ^ 2 * P[fun ω ↦ ‖ξ ω‖ ^ 2 | m] ω
    from hp]; nlinarith [sq_nonneg ‖f ω‖]
private lemma condExp_poly_step_le {Ω : Type*} {m mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (hm : m ≤ mΩ) {k : ℕ} (c1 c2 c3 c4 : ℝ) (hc3 : 0 ≤ c3)
    (hc4 : 0 ≤ c4) {x : Ω → EuclideanSpace ℝ (Fin d)} (xStar : EuclideanSpace ℝ (Fin d))
    (hx_sm : StronglyMeasurable[m] x) (hx_int : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ k) P)
    {lhs T2 T3 T4 B3 B4 rhs : Ω → ℝ} (hlhs : Integrable lhs P) (h2 : Integrable T2 P)
    (h2_ce : P[T2 | m] =ᵐ[P] 0) (h3 : Integrable T3 P) (h3_ce : P[T3 | m] ≤ᵐ[P] B3)
    (h4 : Integrable T4 P) (h4_ce : P[T4 | m] ≤ᵐ[P] B4)
    (hmono : ∀ ω, lhs ω ≤ c1 * ‖x ω - xStar‖ ^ k - c2 * T2 ω + c3 * T3 ω + c4 * T4 ω)
    (hfin : ∀ ω, c1 * ‖x ω - xStar‖ ^ k + c3 * B3 ω + c4 * B4 ω ≤ rhs ω) :
    P[lhs | m] ≤ᵐ[P] rhs := by
  have h1_sm : StronglyMeasurable[m] fun ω ↦ c1 * ‖x ω - xStar‖ ^ k :=
    ((hx_sm.sub stronglyMeasurable_const).norm.pow k).const_mul c1
  have h1 := hx_int.const_mul c1
  filter_upwards [condExp_mono (m := m) hlhs
      (((h1.sub (h2.const_mul c2)).add (h3.const_mul c3)).add (h4.const_mul c4))
      (Eventually.of_forall hmono),
    (condExp_add ((h1.sub (h2.const_mul c2)).add (h3.const_mul c3)) (h4.const_mul c4) m).trans
      ((condExp_sub_add m h1 (h2.const_mul c2) (h3.const_mul c3)).add EventuallyEq.rfl),
    show P[fun ω ↦ c2 * T2 ω | m] =ᵐ[P] 0 from
      (condExp_smul c2 T2 m).trans (h2_ce.mono fun _ h ↦ by simp [h]),
    show P[fun ω ↦ c3 * T3 ω | m] ≤ᵐ[P] fun ω ↦ c3 * B3 ω from
      (condExp_smul c3 T3 m).le.trans (h3_ce.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hc3),
    show P[fun ω ↦ c4 * T4 ω | m] ≤ᵐ[P] fun ω ↦ c4 * B4 ω from
      (condExp_smul c4 T4 m).le.trans (h4_ce.mono fun _ h ↦ mul_le_mul_of_nonneg_left h hc4)]
    with ω hle hs hz h3b h4b
  dsimp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at hle hs hz
  rw [condExp_of_stronglyMeasurable hm h1_sm h1, hz] at hs; linarith [hfin ω]
private lemma geom_recurrence_le {a : ℕ → ℝ} {c : ℝ} (b : ℝ) (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hb : 0 ≤ b) (hstep : ∀ t, a (t + 1) ≤ (1 - c) * a t + b) :
    ∀ t, a t ≤ (1 - c) ^ t * a 0 + b / c
  | 0 => by simpa using div_nonneg hb hc0.le
  | n + 1 => by
    have ih := geom_recurrence_le b hc0 hc1 hb hstep n
    have : b = c * (b / c) := by field_simp [hc0.ne']
    rw [pow_succ']; nlinarith [hstep n, sub_nonneg.mpr hc1, ih]
private lemma asymp_and_limsup_of_geom_decay {f : ℕ → ℝ} (hf0 : ∀ t, 0 ≤ f t) {r A C : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 < C) (hbd : ∀ t, f t ≤ r ^ t * A + C) :
    (∃ T₀ : ℕ, ∀ t ≥ T₀, f t ≤ 2 * C) ∧ Filter.limsup f atTop ≤ C := by
  have hev : ∀ ε > 0, ∃ T₀ : ℕ, ∀ t ≥ T₀, r ^ t * A ≤ ε := fun ε hε ↦ by
    have htend : Tendsto (fun t : ℕ ↦ r ^ t * A) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).mul_const A
    obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ((tendsto_order.mp htend).2 ε hε)
    exact ⟨T₀, fun t ht ↦ (hT₀ t ht).le⟩
  obtain ⟨T₀, hT₀⟩ := hev C hC
  refine ⟨⟨T₀, fun t ht ↦ (hbd t).trans (by linarith [hT₀ t ht])⟩,
    le_of_forall_pos_le_add fun ε hε ↦ let ⟨T₁, hT₁⟩ := hev ε hε; Filter.limsup_le_of_le
      (isCoboundedUnder_le_of_eventually_le atTop (Eventually.of_forall hf0))
      (eventually_atTop.mpr ⟨T₁, fun t ht ↦ (hbd t).trans (by linarith [hT₁ t ht])⟩)⟩

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℕ mΩ}
variable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
variable {xStar : EuclideanSpace ℝ (Fin d)} {mu ell sigma deltaKyrt gamma : ℝ}
variable {x ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}

private lemma memLp_sub_const_pow4_int [IsProbabilityMeasure P] (xStar : EuclideanSpace ℝ (Fin d))
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf : MemLp f 4 P) :
    Integrable (fun ω ↦ ‖f ω - xStar‖ ^ 4) P :=
  by simpa [Pi.sub_apply] using (hf.sub (memLp_const xStar)).integrable_norm_pow (by norm_num)
private lemma sgda_det_sm_memLp {m : MeasurableSpace Ω} [IsProbabilityMeasure P] (p : ℝ≥0∞)
    (hlip : IsLipschitzOp V ell) (xStar : EuclideanSpace ℝ (Fin d)) (gamma : ℝ)
    {f : Ω → EuclideanSpace ℝ (Fin d)} (hf_sm : StronglyMeasurable[m] f) (hf_Lp : MemLp f p P) :
    StronglyMeasurable[m] (fun ω ↦ f ω - xStar - gamma • V (f ω)) ∧
      MemLp (fun ω ↦ f ω - xStar - gamma • V (f ω)) p P :=
  ⟨(continuous_id.sub continuous_const |>.sub
      (hlip.continuous.const_smul gamma)).comp_stronglyMeasurable hf_sm,
    (hf_Lp.sub (memLp_const xStar)).sub ((memLp_lipschitz_comp p hlip hf_Lp).const_smul gamma)⟩
private lemma sgda_finite_time_even_pow_le {k : ℕ} [NeZero k] {b coeff : ℝ}
    [IsProbabilityMeasure P] (ℱ : Filtration ℕ mΩ) (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2))
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hint : ∀ n, Integrable (fun ω ↦ ‖x n ω - xStar‖ ^ k) P)
    (hdrift : ∀ n, P[fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ k | ℱ n] ≤ᵐ[P]
      fun ω ↦ (1 - mu * gamma) * ‖x n ω - xStar‖ ^ k + b)
    (hdiv : ∀ (_ : d ≠ 0), b / (mu * gamma) = coeff) (hb : 0 ≤ b) (hcoeff : 0 ≤ coeff)
    (t : ℕ) : Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ k) P ∧ ∫ ω, ‖x t ω - xStar‖ ^ k ∂P ≤
      (1 - mu * gamma) ^ t * ∫ ω, ‖x 0 ω - xStar‖ ^ k ∂P + coeff := by
  refine ⟨hint t, ?_⟩; by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar k, integral_zero, mul_zero, zero_add]; exact hcoeff
  · have hmin := one_sub_mu_gamma_bounds hd hwqsm hlip hg0 hgle
    refine (geom_recurrence_le (a := fun n ↦ ∫ ω, ‖x n ω - xStar‖ ^ k ∂P) b hmin.1
      (by linarith [hmin.2]) hb (fun n ↦ ?_) t).trans_eq (by rw [hdiv hd])
    have hce := integral_mono_ae integrable_condExp
      (((hint n).const_mul (1 - mu * gamma)).add (integrable_const b)) (hdrift n)
    dsimp only [Pi.add_apply] at hce
    rwa [integral_condExp (ℱ.le n), integral_add ((hint n).const_mul _) (integrable_const _),
      integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul] at hce
private lemma moments_unified_of_even [IsProbabilityMeasure P] (hwqsm : IsWQSM V xStar mu 0)
    (hlip : IsLipschitzOp V ell) (hsigma : 0 < sigma) (hdelta : 0 < deltaKyrt)
    (hg0 : 0 < gamma) (hgle : gamma ≤ mu / (2 * ell ^ 2))
    (X : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hX : ∀ t, AEStronglyMeasurable (X t) P)
    {M20 M40 : ℝ} (hM20 : 0 ≤ M20) (hM40 : 0 ≤ M40)
    (hm2 : ∀ t, Integrable (fun ω ↦ ‖X t ω - xStar‖ ^ 2) P ∧
      ∫ ω, ‖X t ω - xStar‖ ^ 2 ∂P ≤ (1 - mu * gamma) ^ t * M20 + (sigma ^ 2 / mu) * gamma)
    (hm4 : ∀ t, Integrable (fun ω ↦ ‖X t ω - xStar‖ ^ 4) P ∧
      ∫ ω, ‖X t ω - xStar‖ ^ 4 ∂P ≤ (1 - mu * gamma) ^ t * M40 +
        (32 * sigma ^ 4 / mu ^ 2 + 3 * deltaKyrt ^ 4 / (2 * ell ^ 2)) * gamma ^ 2) :
    ∀ k ∈ ({1, 2, 3, 4} : Set ℕ),
      let r_k := sgdaMomentRate mu gamma k
      let A_k := sgdaMomentTransient M20 M40 mu ell sigma deltaKyrt gamma k
      let C_k := sgdaMomentAsympCoeff mu ell sigma deltaKyrt k
      0 < C_k ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖X t ω - xStar‖ ^ k) P ∧
          ∫ ω, ‖X t ω - xStar‖ ^ k ∂P ≤ r_k ^ t * A_k + C_k * gamma ^ ((k : ℝ) / 2)) ∧
        (∃ T₀ : ℕ, ∀ t ≥ T₀, ∫ ω, ‖X t ω - xStar‖ ^ k ∂P ≤ 2 * C_k * gamma ^ ((k : ℝ) / 2)) ∧
        Filter.limsup (fun t : ℕ ↦ ∫ ω, ‖X t ω - xStar‖ ^ k ∂P) atTop ≤
          C_k * gamma ^ ((k : ℝ) / 2) := by
  intro k hk; have hmu := hwqsm.mu_pos; have hell := hlip.pos
  have hk' : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by simpa using hk
  have hCk : 0 < sgdaMomentAsympCoeff mu ell sigma deltaKyrt k := by
    rcases hk' with rfl | rfl | rfl | rfl <;>
      (simp only [sgdaMomentAsympCoeff_apply]; norm_num) <;> positivity
  have hft : ∀ t : ℕ, Integrable (fun ω ↦ ‖X t ω - xStar‖ ^ k) P ∧
      ∫ ω, ‖X t ω - xStar‖ ^ k ∂P ≤ (sgdaMomentRate mu gamma k) ^ t *
        sgdaMomentTransient M20 M40 mu ell sigma deltaKyrt gamma k +
        sgdaMomentAsympCoeff mu ell sigma deltaKyrt k * gamma ^ ((k : ℝ) / 2) := fun t ↦ by
    rcases hk' with rfl | rfl | rfl | rfl
    · simpa [Real.sqrt_eq_rpow] using
        moment1_of_moment2_bound hwqsm hlip hsigma hg0 hgle hM20 (hX t) (hm2 t).1 (hm2 t).2
    · simpa [show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num] using hm2 t
    · simpa [show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num] using
        moment3_of_moment2_moment4_bound hwqsm hlip hg0 hgle hM20 hM40 (hX t) (hm2 t).1
          (hm4 t).1 (hm2 t).2 (hm4 t).2
    · rw [show ((4 : ℕ) : ℝ) / 2 = (2 : ℝ) by norm_num, Real.rpow_two]
      exact hm4 t
  refine ⟨hCk, hft, ?_⟩; by_cases hd : d = 0
  · subst hd; have : NeZero k := ⟨by rcases hk' with rfl | rfl | rfl | rfl <;> decide⟩
    simp_rw [fin0_norm_sub_pow _ xStar k, integral_zero, Filter.limsup_const]
    exact ⟨⟨0, fun _ _ ↦ by positivity⟩, by positivity⟩
  · have hmin := one_sub_mu_gamma_bounds hd hwqsm hlip hg0 hgle
    have hr0 : 0 ≤ sgdaMomentRate mu gamma k := by
      simp only [sgdaMomentRate_apply]
      split_ifs <;> linarith [hmin.2, Real.sqrt_nonneg (1 - mu * gamma)]
    have hr1 : sgdaMomentRate mu gamma k < 1 := by
      simp only [sgdaMomentRate_apply]; split_ifs
      · linarith [hmin.1]
      · exact (Real.sqrt_lt' one_pos).mpr (by linarith [hmin.1])
    simpa only [mul_assoc] using asymp_and_limsup_of_geom_decay
      (fun t ↦ integral_nonneg fun _ ↦ by positivity) hr0 hr1
      (mul_pos hCk (Real.rpow_pos_of_pos hg0 _)) fun t ↦ (hft t).2

/-- Every SGDA iterate `x t` lies in `L^4(P)` and `L^2(P)` when `x 0, ξ t ∈ L^4(P)`. -/
theorem sgda_memLp_four (hlip : IsLipschitzOp V ell) (hora : IsFilteredSGDAOracle P ℱ x ξ sigma)
    (hξ_L4 : ∀ t, MemLp (ξ t) 4 P)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 4 P) : ∀ t, MemLp (x t) 4 P ∧ MemLp (x t) 2 P :=
  have := (isFilteredSGDAOracle_iff.mp hora).1
  have h4 := memLp_sgda_process 4 hlip hξ_L4 hstep hx0
  fun t ↦ ⟨h4 t, (h4 t).mono_exponent (by norm_num : (2 : ℝ≥0∞) ≤ 4)⟩

/-- Filtered one-step conditional quadratic drift for zero-shift (`lam = 0`) WQSM SGDA. -/
theorem sgda_condExp_one_step_sq (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora : IsFilteredSGDAOracle P ℱ x ξ sigma)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 2 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) :
    (∀ t, MemLp (x t) 2 P) ∧ ∀ t, P[fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 2 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - mu * gamma) * ‖x t ω - xStar‖ ^ 2 + gamma ^ 2 * sigma ^ 2 := by
  obtain ⟨hP, _, hx_sm, _, hξ_L2, hξ_mean, hξ_var⟩ := isFilteredSGDAOracle_iff.mp hora
  have hx_L2 := memLp_sgda_process 2 hlip hξ_L2 hstep hx0; refine ⟨hx_L2, fun t ↦ ?_⟩
  obtain ⟨ha_sm, ha_L2⟩ := sgda_det_sm_memLp 2 hlip xStar gamma (hx_sm t) (hx_L2 t)
  let c0 : ℝ := 1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2
  exact condExp_poly_step_le (ℱ.le t) c0 (2 * gamma) (gamma ^ 2) 0 (sq_nonneg gamma) le_rfl
    xStar (hx_sm t) (memLp_sub_const_sq_int xStar (hx_L2 t))
    (memLp_sub_const_sq_int xStar (hx_L2 (t + 1))) (integrable_inner_of_memLp ha_L2 (hξ_L2 t))
    (condExp_inner_zero_of_condExp_zero ha_sm ha_L2 (hξ_L2 t) (hξ_mean t))
    (memLp_sq_int (hξ_L2 t)) (hξ_var t) (integrable_zero Ω ℝ P)
    (by rw [condExp_zero] : P[(0 : Ω → ℝ) | ℱ t] ≤ᵐ[P] 0)
    (fun ω ↦ by rw [hstep t ω]; dsimp only [Pi.zero_apply]; linarith
      [sgdaStep_norm_sub_sq_le_zero_shift hwqsm hlip hgamma_pos.le (x t ω) (ξ t ω)])
    fun ω ↦ by
      have := contr_coeff_le_three_halves hlip.pos hgamma_pos hgamma_le
      dsimp only [Pi.zero_apply]
      nlinarith [sq_nonneg ‖x t ω - xStar‖, mul_pos hwqsm.mu_pos hgamma_pos]

/-- Filtered one-step conditional quartic drift for zero-shift (`lam = 0`) WQSM SGDA. -/
theorem sgda_condExp_one_step_pow4 (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora4 : IsFilteredSGDAFourthOracle P ℱ x ξ sigma deltaKyrt)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 4 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) :
    let K4 := 32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)
    (∀ t, MemLp (x t) 4 P) ∧ ∀ t, P[fun ω ↦ ‖x (t + 1) ω - xStar‖ ^ 4 | ℱ t] ≤ᵐ[P]
      fun ω ↦ (1 - mu * gamma) * ‖x t ω - xStar‖ ^ 4 + K4 * gamma ^ 3 := by
  intro K4; obtain ⟨hora, _, hξ_L4, hξ_4⟩ := isFilteredSGDAFourthOracle_iff.mp hora4
  obtain ⟨hP, _, hx_sm, _, _, hξ_mean, hξ_var⟩ := isFilteredSGDAOracle_iff.mp hora
  have hx_L4 := fun t ↦ (sgda_memLp_four hlip hora hξ_L4 hstep hx0 t).1
  refine ⟨hx_L4, fun t ↦ ?_⟩; by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar 4, show (fun _ : Ω ↦ (0 : ℝ)) = 0 from rfl,
      condExp_zero]
    exact Eventually.of_forall fun _ ↦ by
      have := hwqsm.mu_pos; have := hlip.pos; simp only [Pi.zero_apply, mul_zero, zero_add]
      dsimp only [K4]; positivity
  · have hmul := wqsm_mu_le_lipschitz (Nat.pos_of_ne_zero hd) hwqsm hlip
    let c0 : ℝ := 1 - 2 * mu * gamma + gamma ^ 2 * ell ^ 2
    have hc0 := contr_coeff_nonneg (gamma := gamma) hwqsm.mu_pos.le hmul
    obtain ⟨ha_sm, ha_L4⟩ := sgda_det_sm_memLp 4 hlip xStar gamma (hx_sm t) (hx_L4 t)
    have h2 := condExp_norm_sq_mul_inner_zero ha_sm ha_L4 (hξ_L4 t) (hξ_mean t)
    have h3 := condExp_norm_sq_mul_norm_sq_le (f := fun ω ↦ x t ω - xStar)
      ((hx_sm t).sub stronglyMeasurable_const) ((hx_L4 t).sub (memLp_const xStar))
      (hξ_L4 t) (hξ_var t)
    exact condExp_poly_step_le (ℱ.le t) (c0 ^ 2) (4 * gamma) (8 * gamma ^ 2 * c0) (3 * gamma ^ 4)
      (by positivity) (by positivity) xStar (hx_sm t) (memLp_sub_const_pow4_int xStar (hx_L4 t))
      (memLp_sub_const_pow4_int xStar (hx_L4 (t + 1))) h2.1 h2.2 h3.1 h3.2
      ((hξ_L4 t).integrable_norm_pow (by norm_num)) (hξ_4 t)
      (fun ω ↦ by
        have := sgdaStep_norm_sub_pow4_le hwqsm hlip hgamma_pos.le (x t ω) (ξ t ω)
        dsimp only [c0] at *; rw [hstep t ω]; linarith)
      fun ω ↦ by
        have hdrift := contr_drift_step_from_raw hwqsm.mu_pos hlip.pos hmul hgamma_pos hgamma_le
          (sigma := sigma) (deltaKyrt := deltaKyrt) ‖x t ω - xStar‖
        dsimp only [c0, K4] at *; linarith

/-- Finite-time second-moment bound for zero-shift (`lam = 0`) WQSM SGDA. -/
theorem sgda_finite_time_moment2_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora : IsFilteredSGDAOracle P ℱ x ξ sigma)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 2 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) (t : ℕ) :
    Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 2) P ∧ ∫ ω, ‖x t ω - xStar‖ ^ 2 ∂P ≤
      (1 - mu * gamma) ^ t * ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P + (sigma ^ 2 / mu) * gamma := by
  have := (isFilteredSGDAOracle_iff.mp hora).1; have hmu := hwqsm.mu_pos
  obtain ⟨hx_L2, hone⟩ := sgda_condExp_one_step_sq hwqsm hlip hora hstep hx0 hgamma_pos hgamma_le
  exact sgda_finite_time_even_pow_le ℱ hwqsm hlip hgamma_pos hgamma_le
    (fun n ↦ memLp_sub_const_sq_int xStar (hx_L2 n)) hone
    (fun _ ↦ by field_simp [hmu.ne', hgamma_pos.ne']) (by positivity) (by positivity) t

/-- Finite-time fourth-moment bound for zero-shift (`lam = 0`) WQSM SGDA. -/
theorem sgda_finite_time_moment4_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora4 : IsFilteredSGDAFourthOracle P ℱ x ξ sigma deltaKyrt)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 4 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) (t : ℕ) :
    let K4 := 32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)
    Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 4) P ∧ ∫ ω, ‖x t ω - xStar‖ ^ 4 ∂P ≤
      (1 - mu * gamma) ^ t * ∫ ω, ‖x 0 ω - xStar‖ ^ 4 ∂P + (K4 / mu) * gamma ^ 2 := by
  intro K4; have := (isFilteredSGDAOracle_iff.mp (isFilteredSGDAFourthOracle_iff.mp hora4).1).1
  have hmu := hwqsm.mu_pos; have hell := hlip.pos
  obtain ⟨hx_L4, hone⟩ :=
    sgda_condExp_one_step_pow4 hwqsm hlip hora4 hstep hx0 hgamma_pos hgamma_le
  exact sgda_finite_time_even_pow_le ℱ hwqsm hlip hgamma_pos hgamma_le
    (fun n ↦ memLp_sub_const_pow4_int xStar (hx_L4 n)) hone
    (fun _ ↦ by dsimp only [K4]; field_simp [hmu.ne', hell.ne', hgamma_pos.ne'])
    (by positivity) (by dsimp only [K4]; positivity) t

/-- Finite-time first-moment bound for zero-shift (`lam = 0`) WQSM SGDA. -/
theorem sgda_finite_time_moment1_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora : IsFilteredSGDAOracle P ℱ x ξ sigma)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 2 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) (t : ℕ) :
    Integrable (fun ω ↦ ‖x t ω - xStar‖) P ∧ ∫ ω, ‖x t ω - xStar‖ ∂P ≤
      (Real.sqrt (1 - mu * gamma)) ^ t * Real.sqrt (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P) +
        (sigma / Real.sqrt mu) * Real.sqrt gamma := by
  obtain ⟨_, hsigma, _, _, hξ_L2, _⟩ := isFilteredSGDAOracle_iff.mp hora
  obtain ⟨hint2, hm2⟩ :=
    sgda_finite_time_moment2_le hwqsm hlip hora hstep hx0 hgamma_pos hgamma_le t
  exact moment1_of_moment2_bound hwqsm hlip hsigma hgamma_pos hgamma_le
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (memLp_sgda_process 2 hlip hξ_L2 hstep hx0 t).aestronglyMeasurable hint2 hm2

/-- Finite-time, large-time (`∃ T₀, ∀ t ≥ T₀`), and `Filter.limsup` moment bounds of orders
`k ∈ {1, 2, 3, 4}` for constant step-size SGDA on zero-shift (`lam = 0`) WQSM variational
inequalities. -/
theorem lem_moments (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora4 : IsFilteredSGDAFourthOracle P ℱ x ξ sigma deltaKyrt)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 4 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) :
    ∀ k ∈ ({1, 2, 3, 4} : Set ℕ),
      let r_k := sgdaMomentRate mu gamma k
      let A_k := sgdaMomentTransient (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P)
        (∫ ω, ‖x 0 ω - xStar‖ ^ 4 ∂P) mu ell sigma deltaKyrt gamma k
      let C_k := sgdaMomentAsympCoeff mu ell sigma deltaKyrt k
      0 < C_k ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ k) P ∧
          ∫ ω, ‖x t ω - xStar‖ ^ k ∂P ≤ r_k ^ t * A_k + C_k * gamma ^ ((k : ℝ) / 2)) ∧
        (∃ T₀ : ℕ, ∀ t ≥ T₀, ∫ ω, ‖x t ω - xStar‖ ^ k ∂P ≤ 2 * C_k * gamma ^ ((k : ℝ) / 2)) ∧
        Filter.limsup (fun t : ℕ ↦ ∫ ω, ‖x t ω - xStar‖ ^ k ∂P) atTop ≤
          C_k * gamma ^ ((k : ℝ) / 2) := by
  obtain ⟨hora, hdelta, hξ_L4, _⟩ := isFilteredSGDAFourthOracle_iff.mp hora4
  obtain ⟨_, hsigma, _⟩ := isFilteredSGDAOracle_iff.mp hora
  have hx_mem := sgda_memLp_four hlip hora hξ_L4 hstep hx0
  have hk4 := k4_div_mu (sigma := sigma) (deltaKyrt := deltaKyrt) hwqsm.mu_pos.ne' hlip.pos.ne'
  exact moments_unified_of_even hwqsm hlip hsigma hdelta hgamma_pos hgamma_le x
    (fun t ↦ (hx_mem t).1.aestronglyMeasurable) (integral_nonneg fun _ ↦ sq_nonneg _)
    (integral_nonneg fun _ ↦ by positivity)
    (fun t ↦ sgda_finite_time_moment2_le hwqsm hlip hora hstep (hx_mem 0).2 hgamma_pos hgamma_le t)
    fun t ↦ by
      simpa only [hk4] using
        sgda_finite_time_moment4_le hwqsm hlip hora4 hstep hx0 hgamma_pos hgamma_le t

/-- Finite-time third-moment bound for zero-shift (`lam = 0`) WQSM SGDA. -/
theorem sgda_finite_time_moment3_le (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hora4 : IsFilteredSGDAFourthOracle P ℱ x ξ sigma deltaKyrt)
    (hstep : ∀ t ω, x (t + 1) ω = sgdaStep V gamma (x t ω) (ξ t ω))
    (hx0 : MemLp (x 0) 4 P) (hgamma_pos : 0 < gamma)
    (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) (t : ℕ) :
    let K4 := 32 * sigma ^ 4 / mu + 3 * mu * deltaKyrt ^ 4 / (2 * ell ^ 2)
    let M20 := ∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P; let M40 := ∫ ω, ‖x 0 ω - xStar‖ ^ 4 ∂P
    Integrable (fun ω ↦ ‖x t ω - xStar‖ ^ 3) P ∧ ∫ ω, ‖x t ω - xStar‖ ^ 3 ∂P ≤
      (Real.sqrt (1 - mu * gamma)) ^ t *
          Real.sqrt (M20 * M40 + M20 * (K4 / mu) * gamma ^ 2 + (sigma ^ 2 / mu) * gamma * M40) +
        Real.sqrt ((sigma ^ 2 / mu) * (K4 / mu)) * gamma ^ (3 / 2 : ℝ) := by
  have hk4 := k4_div_mu (sigma := sigma) (deltaKyrt := deltaKyrt) hwqsm.mu_pos.ne' hlip.pos.ne'
  simpa [hk4, show ((3 : ℕ) : ℝ) / 2 = (3 / 2 : ℝ) by norm_num] using
    (lem_moments hwqsm hlip hora4 hstep hx0 hgamma_pos hgamma_le 3 (by simp)).2.1 t
end FiniteTimeMoments

/-! ### 5. Canonical Markov-Chain Trajectory Moments (`markovChainLaw`) -/
section MarkovChainMoments
variable {d : ℕ}

private lemma integrable_and_integral_le_of_kernel_drift {S : Type*} [MeasurableSpace S]
    {κ : Kernel S S} [IsMarkovKernel κ] {f : S → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    {c b : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1) (hb0 : 0 ≤ b)
    (hdrift : ∀ x, Integrable f (κ x) ∧ ∫ y, f y ∂(κ x) ≤ (1 - c) * f x + b)
    {μ₀ : Measure S} [IsProbabilityMeasure μ₀] (hfμ₀ : Integrable f μ₀) : ∀ t : ℕ,
    Integrable f ((κ ^ t : Kernel S S) ∘ₘ μ₀) ∧
      ∫ y, f y ∂((κ ^ t : Kernel S S) ∘ₘ μ₀) ≤ (1 - c) ^ t * ∫ y, f y ∂μ₀ + b / c
  | 0 => by
    simp only [pow_zero, Kernel.one_def, Measure.id_comp, one_mul]
    exact ⟨hfμ₀, le_add_of_nonneg_right (div_nonneg hb0 hc0.le)⟩
  | n + 1 => by
    have ih := integrable_and_integral_le_of_kernel_drift hf hf0 hc0 hc1 hb0 hdrift hfμ₀ n
    let ν := (κ ^ n : Kernel S S) ∘ₘ μ₀
    rw [pow_succ', show (κ * κ ^ n : Kernel S S) ∘ₘ μ₀ = κ ∘ₘ ν from Measure.comp_assoc.symm]
    have h12 : Integrable (fun x ↦ (1 - c) * f x + b) ν :=
      (ih.1.const_mul (1 - c)).add (integrable_const b)
    have hint : Integrable f (κ ∘ₘ ν) := (Measure.integrable_comp_iff
        hf.aestronglyMeasurable).mpr ⟨ae_of_all _ fun x ↦ (hdrift x).1, h12.mono'
      hf.norm.stronglyMeasurable.integral_kernel.aestronglyMeasurable (ae_of_all _ fun x ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        simp_rw [Real.norm_of_nonneg (hf0 _)]; exact (hdrift x).2)⟩
    refine ⟨hint, ?_⟩; rw [Measure.comp_eq_comp_const_apply] at hint ⊢
    have hle := integral_mono (by simpa [Kernel.const_apply] using hint.integral_comp) h12
      fun x ↦ (hdrift x).2
    rw [integral_add (ih.1.const_mul _) (integrable_const _), integral_const_mul, integral_const,
      smul_eq_mul, probReal_univ, one_mul] at hle
    have : b = c * (b / c) := by field_simp [hc0.ne']
    rw [Kernel.integral_comp hint, pow_succ']; simp only [Kernel.const_apply]
    nlinarith [sub_nonneg.mpr hc1, ih.2]
private lemma markovChainLaw_sgda_even_moment {k : ℕ} [NeZero k] {b coeff : ℝ}
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu ell gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel νU]
    (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell) (hg0 : 0 < gamma)
    (hgle : gamma ≤ mu / (2 * ell ^ 2))
    (hdrift : ∀ x, Integrable (fun y ↦ ‖y - xStar‖ ^ k) (sgdaKernel V gamma νU x) ∧
      ∫ y, ‖y - xStar‖ ^ k ∂(sgdaKernel V gamma νU x) ≤
        (1 - min mu (ell ^ 2 / mu) * gamma) * ‖x - xStar‖ ^ k + b)
    (hdiv : ∀ (_ : d ≠ 0), b / (mu * gamma) = coeff) (hb : 0 ≤ b) (hcoeff : 0 ≤ coeff)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hμ₀ : Integrable (fun x ↦ ‖x - xStar‖ ^ k) μ₀) (t : ℕ) :
    Integrable (fun ω : ℕ → EuclideanSpace ℝ (Fin d) ↦ ‖ω t - xStar‖ ^ k)
        (markovChainLaw μ₀ (sgdaKernel V gamma νU)) ∧
      ∫ ω, ‖ω t - xStar‖ ^ k ∂markovChainLaw μ₀ (sgdaKernel V gamma νU) ≤
        (1 - mu * gamma) ^ t * ∫ x, ‖x - xStar‖ ^ k ∂μ₀ + coeff := by
  by_cases hd : d = 0
  · subst hd; simp_rw [fin0_norm_sub_pow _ xStar k, integral_zero, mul_zero, zero_add]
    exact ⟨integrable_zero _ _ _, hcoeff⟩
  · have hmin := min_mu_mul_gamma_bounds hwqsm.mu_pos hlip.pos hg0 hgle
    have hm : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x - xStar‖ ^ k) :=
      ((continuous_id.sub continuous_const).norm.pow k).measurable
    obtain ⟨hint, hle⟩ := integrable_and_integral_le_of_kernel_drift hm (fun _ ↦ by positivity)
      hmin.1 (by linarith [hmin.2]) hb hdrift hμ₀ t
    rw [min_mu_eq hwqsm.mu_pos (wqsm_mu_le_lipschitz (Nat.pos_of_ne_zero hd) hwqsm hlip),
      hdiv hd] at hle; rw [← Measure.markovChainLaw_map_eval] at *
    exact ⟨(integrable_map_measure hm.aestronglyMeasurable
      (measurable_pi_apply t).aemeasurable).mp hint, (integral_map
        (measurable_pi_apply t).aemeasurable hm.aestronglyMeasurable).symm.trans_le hle⟩

/-- Finite-time, large-time (`∃ T₀`), and `Filter.limsup` moment bounds (`k ∈ {1, 2, 3, 4}`)
for the canonical coordinate trajectory under `markovChainLaw μ₀ (sgdaKernel V gamma νU)`. -/
theorem sgda_markovChainLaw_moments
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {xStar : EuclideanSpace ℝ (Fin d)} {mu ell sigma deltaKyrt gamma : ℝ}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {μ₀ : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure μ₀]
    (hwqsm : IsWQSM V xStar mu 0) (hlip : IsLipschitzOp V ell)
    (hνU : IsZeroMeanBoundedVarNoise νU sigma) (hdelta : 0 < deltaKyrt)
    (h4 : ∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) ≤ deltaKyrt ^ 4)
    (hμ₀_4 : Integrable (fun x ↦ ‖x - xStar‖ ^ 4) μ₀)
    (hgamma_pos : 0 < gamma) (hgamma_le : gamma ≤ mu / (2 * ell ^ 2)) :
    let P := @markovChainLaw _ _ μ₀ (sgdaKernel V gamma νU)
      (@instIsMarkovKernelSgdaKernel _ V gamma νU (isZeroMeanBoundedVarNoise_iff.mp hνU).1)
    ∀ k ∈ ({1, 2, 3, 4} : Set ℕ),
      let r_k := sgdaMomentRate mu gamma k
      let A_k := sgdaMomentTransient (∫ x, ‖x - xStar‖ ^ 2 ∂μ₀)
        (∫ x, ‖x - xStar‖ ^ 4 ∂μ₀) mu ell sigma deltaKyrt gamma k
      let C_k := sgdaMomentAsympCoeff mu ell sigma deltaKyrt k
      0 < C_k ∧ (∀ t : ℕ, Integrable (fun ω ↦ ‖ω t - xStar‖ ^ k) P ∧
          ∫ ω, ‖ω t - xStar‖ ^ k ∂P ≤ r_k ^ t * A_k + C_k * gamma ^ ((k : ℝ) / 2)) ∧
        (∃ T₀ : ℕ, ∀ t ≥ T₀, ∫ ω, ‖ω t - xStar‖ ^ k ∂P ≤ 2 * C_k * gamma ^ ((k : ℝ) / 2)) ∧
        Filter.limsup (fun t : ℕ ↦ ∫ ω, ‖ω t - xStar‖ ^ k ∂P) atTop ≤
          C_k * gamma ^ ((k : ℝ) / 2) := by
  have : IsMarkovKernel νU := (isZeroMeanBoundedVarNoise_iff.mp hνU).1
  have hsigma := (isZeroMeanBoundedVarNoise_iff.mp hνU).2.1
  have hmu := hwqsm.mu_pos; have hell := hlip.pos
  refine moments_unified_of_even hwqsm hlip hsigma hdelta hgamma_pos hgamma_le
    (fun t (ω : ℕ → EuclideanSpace ℝ (Fin d)) ↦ ω t)
    (fun t ↦ (measurable_pi_apply t).aestronglyMeasurable)
    (integral_nonneg fun _ ↦ sq_nonneg _) (integral_nonneg fun _ ↦ by positivity)
    (fun t ↦ markovChainLaw_sgda_even_moment hwqsm hlip hgamma_pos hgamma_le
      (fun x ↦ sgdaKernel_norm_sub_sq_drift hwqsm hlip hνU hgamma_pos hgamma_le x)
      (fun _ ↦ by field_simp [hmu.ne', hgamma_pos.ne']) (by positivity) (by positivity)
      (integrable_norm_pow_of_le (continuous_id.sub continuous_const).aestronglyMeasurable
        (by norm_num) hμ₀_4) t)
    fun t ↦ markovChainLaw_sgda_even_moment hwqsm hlip hgamma_pos hgamma_le
      (fun x ↦ sgdaKernel_norm_sub_pow4_drift hwqsm hlip hνU h4 hgamma_pos hgamma_le x)
      (fun _ ↦ by field_simp [hmu.ne', hell.ne', hgamma_pos.ne']) (by positivity) (by positivity)
      hμ₀_4 t

end MarkovChainMoments
end Papers.arxiv_2306_16502
