module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arjun K. Rathie, Mykola A. Shpot, "Two
   closed-form evaluations for the generalized hypergeometric function ${}_4F_3(\frac1{16})$",
   arXiv:2303.07664, https://arxiv.org/abs/2303.07664. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Clausen
public import PaperLib.Analysis.SpecialFunctions.LogSine
public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Clausen Function, Trigamma, and Dirichlet $L$-Series Evaluations

This module formalizes the Clausen function characterizations, global maximality of
$\mathrm{Cl}_2(\pi / 3)$, Hurwitz trigamma partial-fraction series, trigamma reflection identity
at $1/3$, the primitive odd quadratic Dirichlet character modulo $3$, Zucker's Dirichlet $L$-value
$L_{-3}(2) = L(2, \chi_{-3})$, and the exact mod-$6$ evaluations of $\mathrm{Cl}_2(\pi / 3)$ and
$\mathrm{Cl}_2(2\pi / 3)$ appearing in Section 4 of Arjun K. Rathie and Mykola A. Shpot,
*"Two closed-form evaluations for the generalized hypergeometric function ${}_4F_3(\frac1{16})$"*
(`arXiv:2303.07664`).

## Main declarations

- `Papers.arxiv_2303_07664.logSine_two_eq_multipleClausen`,
  `Papers.arxiv_2303_07664.multipleClausen_two_eq_tsum_sin`,
  `Papers.arxiv_2303_07664.multipleClausen_two_eq_tsum_sin_ge_one`,
  `Papers.arxiv_2303_07664.multipleClausen_two_eq_im_polylog`,
  `Papers.arxiv_2303_07664.logSine_two_eq_im_polylog`:
  four-way characterization of $\mathrm{Cl}_2(\theta)$ for all $\theta \in \mathbb{R}$.
- `Papers.arxiv_2303_07664.multipleClausen_two_le_pi_div_three`,
  `Papers.arxiv_2303_07664.isMaxOn_multipleClausen_two_pi_div_three`:
  global maximality of $\mathrm{Cl}_2(\theta)$ at $\theta = \pi / 3$.
- `Papers.arxiv_2303_07664.tsum_inv_three_mul_add_one_sq`,
  `Papers.arxiv_2303_07664.tsum_inv_three_mul_add_two_sq`,
  `Papers.arxiv_2303_07664.polygamma_one_one_third_add_two_thirds`:
  Hurwitz partial-fraction series and trigamma reflection at $1/3$ and $2/3$.
- `Papers.arxiv_2303_07664.chiNegThree`,
  `Papers.arxiv_2303_07664.chiNegThree_apply_natCast`,
  `Papers.arxiv_2303_07664.chiNegThree_odd`,
  `Papers.arxiv_2303_07664.chiNegThree_ne_one`,
  `Papers.arxiv_2303_07664.chiNegThree_isPrimitive`,
  `Papers.arxiv_2303_07664.zuckerLNegThreeTwo`,
  `Papers.arxiv_2303_07664.zuckerLNegThreeTwo_def`,
  `Papers.arxiv_2303_07664.LFunction_chiNegThree_two_eq_ofReal`,
  `Papers.arxiv_2303_07664.zuckerLNegThreeTwo_eq_tsum`,
  `Papers.arxiv_2303_07664.zuckerLNegThreeTwo_eq_tsum_sub`,
  `Papers.arxiv_2303_07664.zuckerLNegThreeTwo_eq_tsum_mod_three`,
  `Papers.arxiv_2303_07664.zuckerLNegThreeTwo_eq_polygamma`:
  the primitive odd character $\chi_{-3}$ modulo $3$, Zucker's Dirichlet $L$-value
  $L_{-3}(2) = L(2, \chi_{-3})$, its series representations, and its trigamma evaluation.
- `Papers.arxiv_2303_07664.clausen_two_pi_div_three_eq_zucker`,
  `Papers.arxiv_2303_07664.clausen_two_pi_div_three_eq_polygamma`,
  `Papers.arxiv_2303_07664.clausen_two_two_pi_div_three_eq_zucker`,
  `Papers.arxiv_2303_07664.clausen_two_two_pi_div_three_eq`,
  `Papers.arxiv_2303_07664.logSine_two_pi_div_three_eq_polygamma`,
  `Papers.arxiv_2303_07664.logSine_two_two_pi_div_three_eq`:
  mod-$6$ evaluations of $\mathrm{Cl}_2$ and $\mathrm{Ls}_2$ at $\pi/3$ and $2\pi/3$.

## Source correspondence

Corresponds to `main.tex` (Section 4):
- Remark 2 (`main.tex:303`): `multipleClausen_two_le_pi_div_three`,
  `isMaxOn_multipleClausen_two_pi_div_three`
- `\eqref{DCL}` (`main.tex:305-308`): `logSine_two_eq_multipleClausen`,
  `multipleClausen_two_eq_tsum_sin`, `multipleClausen_two_eq_tsum_sin_ge_one`,
  `multipleClausen_two_eq_im_polylog`, `logSine_two_eq_im_polylog`
- `main.tex:332` and trigamma reflection: `tsum_inv_three_mul_add_one_sq`,
  `tsum_inv_three_mul_add_two_sq`, `polygamma_one_one_third_add_two_thirds`
- `\eqref{BZ}` (`main.tex:336-340`): `chiNegThree`, `zuckerLNegThreeTwo`,
  `LFunction_chiNegThree_two_eq_ofReal`, `zuckerLNegThreeTwo_eq_tsum`,
  `zuckerLNegThreeTwo_eq_tsum_sub`, `zuckerLNegThreeTwo_eq_tsum_mod_three`,
  `zuckerLNegThreeTwo_eq_polygamma`, `clausen_two_pi_div_three_eq_zucker`
- `\eqref{CP}` (`main.tex:298-300`): `clausen_two_pi_div_three_eq_polygamma`,
  `logSine_two_pi_div_three_eq_polygamma`, `clausen_two_two_pi_div_three_eq`,
  `logSine_two_two_pi_div_three_eq`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_07664

open MeasureTheory Set

/-! ### Four-Way Characterization of $\mathrm{Cl}_2(\theta)$ -/

section ClausenCharacterization

private lemma norm_one_sub_exp_I_mul (t : ℝ) :
    ‖1 - Complex.exp (Complex.I * t)‖ = 2 * |Real.sin (t / 2)| := by
  have hsq : ‖1 - Complex.exp (Complex.I * t)‖ ^ 2 = (2 * |Real.sin (t / 2)|) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, zero_sub]
    have hcos : Real.cos t = 1 - 2 * Real.sin (t / 2) ^ 2 := by
      have h := Real.cos_two_mul (t / 2)
      rw [show 2 * (t / 2) = t by ring] at h
      linarith [Real.sin_sq_add_cos_sq (t / 2)]
    rw [hcos, show Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) by
      simpa only [show 2 * (t / 2) = t by ring] using Real.sin_two_mul (t / 2), mul_pow, sq_abs]
    nlinarith [Real.sin_sq_add_cos_sq (t / 2)]
  nlinarith [norm_nonneg (1 - Complex.exp (Complex.I * t)), abs_nonneg (Real.sin (t / 2))]

private lemma one_sub_exp_I_mul_mem_slitPlane {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) (2 * Real.pi)) :
    1 - Complex.exp (Complex.I * t) ∈ Complex.slitPlane := by
  by_cases hre : 0 < (1 - Complex.exp (Complex.I * t)).re
  · exact Or.inl hre
  · have hcos : 1 ≤ Real.cos t := by
      simp only [Complex.sub_re, Complex.one_re] at hre
      rw [mul_comm Complex.I (t : ℂ), Complex.exp_ofReal_mul_I_re] at hre
      linarith
    have hcos_eq : Real.cos t = 1 := le_antisymm (Real.cos_le_one t) hcos
    have hsin : Real.sin t = 0 :=
      sq_eq_zero_iff.mp (by nlinarith [Real.sin_sq_add_cos_sq t, hcos_eq])
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (Complex.ext
      (by rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, hcos_eq])
      (by rw [Complex.exp_ofReal_mul_I_im, Complex.one_im, hsin]) :
      Complex.exp ((t : ℂ) * Complex.I) = 1)
    have ht_eq : t = (k : ℝ) * (2 * Real.pi) := by
      exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero (by linear_combination hk) :
        (t : ℂ) = (k : ℂ) * (2 * Real.pi : ℂ))
    rcases ht with ⟨h0, h2pi⟩
    rw [ht_eq] at h0 h2pi
    have hk0 : (0 : ℤ) < k := by
      exact_mod_cast (show (0 : ℝ) < (k : ℝ) by nlinarith [Real.pi_pos])
    have hk1 : k < 1 := by
      exact_mod_cast (show (k : ℝ) < 1 by nlinarith [Real.pi_pos])
    omega

private lemma I_mul_neg_log_one_sub_exp_I_mul (t : ℝ) :
    Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (0 + 1) /
        ((0 + 1).factorial : ℂ) =
      (Complex.arg (1 - Complex.exp (Complex.I * t)) : ℂ) +
        Complex.I * ((-Real.log |2 * Real.sin (t / 2)| : ℝ) : ℂ) := by
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.log_im, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  · simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im,
      Complex.log_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im]
    rw [norm_one_sub_exp_I_mul]
    simp

private lemma intervalIntegrable_arg_one_sub_exp_I_mul {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    IntervalIntegrable (fun t : ℝ ↦ Complex.arg (1 - Complex.exp (Complex.I * t))) volume 0 θ := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hθ.1]
  have hcont : ContinuousOn (fun t : ℝ ↦ Complex.arg (1 - Complex.exp (Complex.I * t)))
      (Set.Ioo 0 θ) := by
    intro t ht
    have hmem : 1 - Complex.exp (Complex.I * t) ∈ Complex.slitPlane :=
      one_sub_exp_I_mul_mem_slitPlane ⟨ht.1, ht.2.trans_le hθ.2⟩
    have hlog : ContinuousAt (fun u : ℝ ↦ Complex.log (1 - Complex.exp (Complex.I * u))) t :=
      ContinuousAt.comp (g := Complex.log) (f := fun u : ℝ ↦ 1 - Complex.exp (Complex.I * u))
        (Complex.differentiableAt_log hmem).continuousAt (by fun_prop)
    have harg : (fun u : ℝ ↦ Complex.arg (1 - Complex.exp (Complex.I * u))) =
        fun u : ℝ ↦ (Complex.log (1 - Complex.exp (Complex.I * u))).im := by
      ext u; exact (Complex.log_im _).symm
    rw [harg]
    exact (Complex.continuous_im.continuousAt.comp hlog).continuousWithinAt
  refine IntegrableOn.of_bound measure_Ioo_lt_top (hcont.aestronglyMeasurable measurableSet_Ioo)
    Real.pi ?_
  filter_upwards with t
  rw [Real.norm_eq_abs]
  exact Complex.abs_arg_le_pi _

private lemma intervalIntegrable_ofReal {g : ℝ → ℝ} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun t : ℝ ↦ (g t : ℂ)) volume a b :=
  ⟨Complex.ofRealCLM.integrable_comp hg.1, Complex.ofRealCLM.integrable_comp hg.2⟩

private lemma logSine_two_eq_multipleClausen_of_mem_Icc {θ : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) :
    Real.logSine 2 0 θ = Real.multipleClausen [2] θ := by
  have hcirc := MultipleZeta.multiplePolylog_two_exp_I_mul_sub_zeta 0 hθ
  let f : ℝ → ℂ := fun t ↦
    Complex.I * (-Complex.log (1 - Complex.exp (Complex.I * t))) ^ (0 + 1) /
      ((0 + 1).factorial : ℂ)
  have hint_log : IntervalIntegrable (fun t : ℝ ↦ -Real.log |2 * Real.sin (t / 2)|)
      volume 0 θ := by
    convert (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 0 θ).neg using 1
    ext t
    simp
  have hint_f : IntervalIntegrable f volume 0 θ := by
    have hf_eq : f = fun t : ℝ ↦ (Complex.arg (1 - Complex.exp (Complex.I * t)) : ℂ) +
        Complex.I * ((-Real.log |2 * Real.sin (t / 2)| : ℝ) : ℂ) :=
      funext I_mul_neg_log_one_sub_exp_I_mul
    rw [hf_eq]
    exact (intervalIntegrable_ofReal (intervalIntegrable_arg_one_sub_exp_I_mul hθ)).add
      ((intervalIntegrable_ofReal hint_log).const_mul Complex.I)
  have him := congrArg Complex.im hcirc
  have hlhs : (MultipleZeta.multiplePolylog (2 :: List.replicate 0 1)
      (Complex.exp (Complex.I * θ)) -
      (MultipleZeta.multipleZeta (2 :: List.replicate 0 1) : ℂ)).im =
      Real.multipleClausen [2] θ := by
    rw [List.replicate_zero, Complex.sub_im, Complex.ofReal_im, sub_zero,
      Real.multipleClausen_of_even (by decide : Even ([2] : List ℕ).sum)]
  have hfim (t : ℝ) : (f t).im = -Real.log |2 * Real.sin (t / 2)| := by
    dsimp only [f]
    rw [I_mul_neg_log_one_sub_exp_I_mul]
    simp
  have hrhs : (∫ t in (0 : ℝ)..θ, f t).im = Real.logSine 2 0 θ := by
    change Complex.imCLM (∫ t in (0 : ℝ)..θ, f t) = Real.logSine 2 0 θ
    rw [← Complex.imCLM.intervalIntegral_comp_comm hint_f, Real.logSine_def,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    change (f t).im = -(t ^ 0 * Real.log |2 * Real.sin (t / 2)| ^ (2 - 1 - 0))
    rw [hfim t, pow_zero, one_mul, show 2 - 1 - 0 = 1 by rfl, pow_one]
  exact (hlhs.symm.trans (him.trans hrhs)).symm

private lemma multipleClausen_add_int_mul_two_pi (s : List ℕ) (m : ℤ) (θ : ℝ) :
    Real.multipleClausen s (2 * m * Real.pi + θ) = Real.multipleClausen s θ := by
  rw [Real.multipleClausen_def, Real.multipleClausen_def]
  have hexp : Complex.exp (Complex.I * ((2 * m * Real.pi + θ : ℝ) : ℂ)) =
      Complex.exp (Complex.I * θ) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) =
        (m : ℤ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul]
  rw [hexp]

/-- Integral representation of the order-$2$ Clausen function: for every $\theta \in \mathbb{R}$,
$\mathrm{Ls}_2(\theta) = -\int_0^\theta \log |2 \sin(t / 2)|\,dt = \mathrm{Cl}_2(\theta)$. -/
theorem logSine_two_eq_multipleClausen (θ : ℝ) :
    Real.logSine 2 0 θ = Real.multipleClausen [2] θ := by
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let r : ℝ := θ - 2 * m * Real.pi
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hm_lt : θ < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hr : r ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩
  have hθ : θ = 2 * m * Real.pi + r := by dsimp [r]; ring
  have hls : Real.logSine 2 0 (2 * m * Real.pi + r) = Real.logSine 2 0 r := by
    rw [Real.logSine_two_pi_mul_add (by decide : 0 < 2) m r,
      Real.logSine_zero_two_pi_mul 2 m, Real.logSine_two_pi, mul_zero, zero_add]
    simp
  rw [hθ, hls, multipleClausen_add_int_mul_two_pi [2] m r]
  exact logSine_two_eq_multipleClausen_of_mem_Icc hr

/-- Fourier sine series of the order-$2$ Clausen function: for every $\theta \in \mathbb{R}$,
$\mathrm{Cl}_2(\theta) = \sum_{n=0}^{\infty} \frac{\sin((n + 1)\theta)}{(n + 1)^2}$. -/
theorem multipleClausen_two_eq_tsum_sin (θ : ℝ) :
    Real.multipleClausen [2] θ =
      ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ 2) := by
  rw [Real.multipleClausen_singleton (by decide : 2 ≤ 2) θ, ite_eq_left (by decide : Even 2)]

/-- Fourier sine series of the order-$2$ Clausen function indexed over $\{n \in \mathbb{N} :
n \ge 1\}$: $\mathrm{Cl}_2(\theta) = \sum_{n \ge 1} \frac{\sin(n\theta)}{n^2}$. -/
theorem multipleClausen_two_eq_tsum_sin_ge_one (θ : ℝ) :
    Real.multipleClausen [2] θ =
      ∑' n : {n : ℕ // 1 ≤ n}, Real.sin ((n : ℝ) * θ) / ((n : ℝ) ^ 2) := by
  rw [multipleClausen_two_eq_tsum_sin]
  let e : ℕ ≃ {n : ℕ // 1 ≤ n} :=
    { toFun := fun n ↦ ⟨n + 1, Nat.succ_pos n⟩
      invFun := fun n ↦ n.1 - 1
      left_inv := fun n ↦ Nat.add_sub_cancel n 1
      right_inv := fun ⟨n, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn) }
  rw [← e.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  dsimp [e]
  push_cast
  rfl

/-- Imaginary-part dilogarithm representation of $\mathrm{Cl}_2(\theta)$: for every
$\theta \in \mathbb{R}$,
$\mathrm{Cl}_2(\theta) = \mathrm{Im}\,\mathrm{Li}_2(e^{i\theta})$. -/
theorem multipleClausen_two_eq_im_polylog (θ : ℝ) :
    Real.multipleClausen [2] θ =
      (TauCeti.Polylog.polylog 2 (Complex.exp (Complex.I * θ))).im := by
  rw [Real.multipleClausen_of_even (by decide : Even ([2] : List ℕ).sum),
    MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0
      (by rw [Complex.norm_exp_I_mul_ofReal])]
  norm_num

/-- Imaginary-part dilogarithm representation of the log-sine integral $\mathrm{Ls}_2(\theta)$:
for every $\theta \in \mathbb{R}$,
$\mathrm{Ls}_2(\theta) = \mathrm{Im}\,\mathrm{Li}_2(e^{i\theta})$. -/
theorem logSine_two_eq_im_polylog (θ : ℝ) :
    Real.logSine 2 0 θ =
      (TauCeti.Polylog.polylog 2 (Complex.exp (Complex.I * θ))).im := by
  rw [logSine_two_eq_multipleClausen, multipleClausen_two_eq_im_polylog]

private lemma neg_log_two_mul_sin_half_nonneg {t : ℝ}
    (ht0 : 0 ≤ t) (ht : t ≤ Real.pi / 3) :
    0 ≤ -Real.log |2 * Real.sin (t / 2)| := by
  have hsin_nonneg : 0 ≤ Real.sin (t / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
  have hsin_le : Real.sin (t / 2) ≤ 1 / 2 := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have habs_le : |2 * Real.sin (t / 2)| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact neg_nonneg.mpr (Real.log_nonpos (abs_nonneg _) habs_le)

private lemma neg_log_two_mul_sin_half_nonpos {t : ℝ}
    (ht0 : Real.pi / 3 ≤ t) (ht : t ≤ Real.pi) :
    -Real.log |2 * Real.sin (t / 2)| ≤ 0 := by
  have hsin_ge : 1 / 2 ≤ Real.sin (t / 2) := by
    rw [← Real.sin_pi_div_six]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith)
      (by linarith)
  have habs_ge : 1 ≤ |2 * Real.sin (t / 2)| := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  exact neg_nonpos.mpr (Real.log_nonneg habs_ge)

private lemma intervalIntegrable_neg_log_two_mul_sin_half (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ -Real.log |2 * Real.sin (t / 2)|) volume a b := by
  convert (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0 a b).neg using 1
  ext t
  simp

private lemma multipleClausen_two_eq_integral_neg_log (θ : ℝ) :
    Real.multipleClausen [2] θ =
      ∫ t in (0 : ℝ)..θ, -Real.log |2 * Real.sin (t / 2)| := by
  rw [← logSine_two_eq_multipleClausen, Real.logSine_def, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp

private lemma multipleClausen_two_nonneg_and_le_of_mem_Icc {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) Real.pi) :
    0 ≤ Real.multipleClausen [2] u ∧
      Real.multipleClausen [2] u ≤ Real.multipleClausen [2] (Real.pi / 3) := by
  let g : ℝ → ℝ := fun t ↦ -Real.log |2 * Real.sin (t / 2)|
  rcases le_total u (Real.pi / 3) with hle | hge
  · have hnonneg : 0 ≤ Real.multipleClausen [2] u := by
      rw [multipleClausen_two_eq_integral_neg_log]
      exact intervalIntegral.integral_nonneg hu.1 fun t ht ↦
        neg_log_two_mul_sin_half_nonneg ht.1 (ht.2.trans hle)
    have hdiff : 0 ≤ Real.multipleClausen [2] (Real.pi / 3) - Real.multipleClausen [2] u := by
      rw [multipleClausen_two_eq_integral_neg_log, multipleClausen_two_eq_integral_neg_log,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_neg_log_two_mul_sin_half 0 u)
          (intervalIntegrable_neg_log_two_mul_sin_half u (Real.pi / 3)),
        add_sub_cancel_left]
      exact intervalIntegral.integral_nonneg hle fun t ht ↦
        neg_log_two_mul_sin_half_nonneg (hu.1.trans ht.1) ht.2
    exact ⟨hnonneg, by linarith⟩
  · have htail : ∫ t in u..Real.pi, g t ≤ 0 := by
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hu.2 fun t ht ↦
        neg_nonneg.mpr (neg_log_two_mul_sin_half_nonpos (hge.trans ht.1) ht.2)
    have hsum_pi : Real.multipleClausen [2] u + ∫ t in u..Real.pi, g t = 0 := by
      rw [multipleClausen_two_eq_integral_neg_log,
        intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_neg_log_two_mul_sin_half 0 u)
          (intervalIntegrable_neg_log_two_mul_sin_half u Real.pi),
        ← multipleClausen_two_eq_integral_neg_log,
        ← logSine_two_eq_multipleClausen, Real.logSine_two_pi]
    have hnonneg : 0 ≤ Real.multipleClausen [2] u := by linarith
    have hdiff : Real.multipleClausen [2] u - Real.multipleClausen [2] (Real.pi / 3) ≤ 0 := by
      rw [multipleClausen_two_eq_integral_neg_log, multipleClausen_two_eq_integral_neg_log,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_neg_log_two_mul_sin_half 0 (Real.pi / 3))
          (intervalIntegrable_neg_log_two_mul_sin_half (Real.pi / 3) u),
        add_sub_cancel_left]
      rw [← neg_nonneg, ← intervalIntegral.integral_neg]
      exact intervalIntegral.integral_nonneg hge fun t ht ↦
        neg_nonneg.mpr (neg_log_two_mul_sin_half_nonpos ht.1 (ht.2.trans hu.2))
    exact ⟨hnonneg, by linarith⟩

/-- Global upper bound for the order-$2$ Clausen function: for every $\theta \in \mathbb{R}$,
$\mathrm{Cl}_2(\theta) \le \mathrm{Cl}_2(\pi / 3)$. -/
theorem multipleClausen_two_le_pi_div_three (θ : ℝ) :
    Real.multipleClausen [2] θ ≤ Real.multipleClausen [2] (Real.pi / 3) := by
  let m : ℤ := ⌊θ / (2 * Real.pi)⌋
  let r : ℝ := θ - 2 * m * Real.pi
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_le : (m : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hm_lt : θ < ((m : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr2pi : r ≤ 2 * Real.pi := by dsimp [r]; linarith
  have hθ_eq : Real.multipleClausen [2] θ = Real.multipleClausen [2] r := by
    rw [show θ = 2 * m * Real.pi + r by dsimp [r]; ring,
      multipleClausen_add_int_mul_two_pi [2] m r]
  rw [hθ_eq]
  rcases le_total r Real.pi with hr_pi | hr_pi
  · exact (multipleClausen_two_nonneg_and_le_of_mem_Icc ⟨hr0, hr_pi⟩).2
  · let u : ℝ := 2 * Real.pi - r
    have hu_mem : u ∈ Set.Icc (0 : ℝ) Real.pi :=
      ⟨by dsimp [u]; linarith, by dsimp [u]; linarith⟩
    have hr_neg_u : Real.multipleClausen [2] r = -Real.multipleClausen [2] u := by
      have hr_shift : r = 2 * (1 : ℤ) * Real.pi + (-u) := by dsimp [u]; push_cast; ring
      rw [hr_shift, multipleClausen_add_int_mul_two_pi [2] 1 (-u),
        Real.multipleClausen_neg [2] u]
      norm_num
    obtain ⟨hu_nonneg, hu_le⟩ := multipleClausen_two_nonneg_and_le_of_mem_Icc hu_mem
    linarith

/-- Global maximality of $\mathrm{Cl}_2(\theta)$ on $\mathbb{R}$ at $\theta = \pi / 3$. -/
theorem isMaxOn_multipleClausen_two_pi_div_three :
    IsMaxOn (Real.multipleClausen [2]) Set.univ (Real.pi / 3) :=
  fun θ _ ↦ multipleClausen_two_le_pi_div_three θ

end ClausenCharacterization

/-! ### Hurwitz Partial-Fraction Series and Trigamma Reflection -/

section HurwitzAndTrigamma

private lemma hasSum_inv_three_mul_add_one_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2)
      ((1 / 9 : ℝ) * Real.polygamma 1 (1 / 3)) := by
  have h := (Real.hasSum_polygamma_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 1 / 3)).mul_left
    (1 / 9 : ℝ)
  refine h.congr_fun fun k ↦ ?_
  have hk : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.factorial_one, Nat.cast_one]
  field_simp [hk]
  ring

private lemma hasSum_inv_three_mul_add_two_sq :
    HasSum (fun k : ℕ ↦ (1 : ℝ) / (3 * (k : ℝ) + 2) ^ 2)
      ((1 / 9 : ℝ) * Real.polygamma 1 (2 / 3)) := by
  have h := (Real.hasSum_polygamma_of_pos (le_refl 1) (by norm_num : (0 : ℝ) < 2 / 3)).mul_left
    (1 / 9 : ℝ)
  refine h.congr_fun fun k ↦ ?_
  have hk : (3 * (k : ℝ) + 2) ≠ 0 := by positivity
  simp only [Nat.factorial_one, Nat.cast_one]
  field_simp [hk]
  ring

/-- Hurwitz partial-fraction series at $1/3$:
$\sum_{k=0}^\infty \frac{1}{(3k + 1)^2} = \frac{1}{9} \psi'(1/3)$. -/
theorem tsum_inv_three_mul_add_one_sq :
    (∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2) = (1 / 9 : ℝ) * Real.polygamma 1 (1 / 3) :=
  hasSum_inv_three_mul_add_one_sq.tsum_eq

/-- Hurwitz partial-fraction series at $2/3$:
$\sum_{k=0}^\infty \frac{1}{(3k + 2)^2} = \frac{1}{9} \psi'(2/3)$. -/
theorem tsum_inv_three_mul_add_two_sq :
    (∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 2) ^ 2) = (1 / 9 : ℝ) * Real.polygamma 1 (2 / 3) :=
  hasSum_inv_three_mul_add_two_sq.tsum_eq

/-- Trigamma reflection identity at $x = 1/3$:
$\psi'(1/3) + \psi'(2/3) = \frac{4}{3}\pi^2$. -/
theorem polygamma_one_one_third_add_two_thirds :
    Real.polygamma 1 (1 / 3) + Real.polygamma 1 (2 / 3) = 4 * Real.pi ^ 2 / 3 := by
  have hx : ∀ k : ℤ, (1 / 3 : ℝ) ≠ k := fun k hk ↦ by
    have h1 : (1 : ℝ) = 3 * (k : ℝ) := by linarith
    have h2 : (1 : ℤ) = 3 * k := by exact_mod_cast h1
    omega
  have hrefl := Real.polygamma_one_one_sub_add hx
  rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num, add_comm (Real.polygamma 1 (2 / 3)),
    show Real.pi * (1 / 3 : ℝ) = Real.pi / 3 by ring, Real.sin_pi_div_three] at hrefl
  rw [hrefl, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
  ring

end HurwitzAndTrigamma

/-! ### Zucker's $L_{-3}(2)$ Series and Mod-$6$ Clausen Evaluations -/

section ZuckerAndModSix

private lemma zmod3_unit_eq_one_or_neg_one (u : (ZMod 3)ˣ) : u = 1 ∨ u = -1 := by
  fin_cases u <;> decide

private def chiNegThreeUnitHom : (ZMod 3)ˣ →* ℂˣ where
  toFun u := if u = 1 then 1 else -1
  map_one' := rfl
  map_mul' a b := by
    rcases zmod3_unit_eq_one_or_neg_one a with rfl | rfl <;>
      rcases zmod3_unit_eq_one_or_neg_one b with rfl | rfl <;>
      simp [show (-1 : (ZMod 3)ˣ) ≠ 1 by decide]

private lemma chiNegThreeUnitHom_neg_one : chiNegThreeUnitHom (-1) = -1 := by
  change (if (-1 : (ZMod 3)ˣ) = 1 then (1 : ℂˣ) else -1) = -1
  exact ite_eq_right (by decide : (-1 : (ZMod 3)ˣ) ≠ 1)

/-- The primitive odd quadratic Dirichlet character $\chi_{-3} = \left(\frac{-3}{\cdot}\right)$
modulo $3$, sending $1 \mapsto 1$, $2 \mapsto -1$, and $0 \mapsto 0$. -/
noncomputable def chiNegThree : DirichletCharacter ℂ 3 :=
  MulChar.ofUnitHom chiNegThreeUnitHom

/-- Evaluation of $\chi_{-3}$ on natural numbers modulo $3$:
$\chi_{-3}(n) = 1$ if $n \equiv 1 \pmod{3}$, $-1$ if $n \equiv 2 \pmod{3}$, and $0$ if
$3 \mid n$. -/
theorem chiNegThree_apply_natCast (n : ℕ) :
    chiNegThree n = if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0 := by
  have hmod : ((n : ℕ) : ZMod 3) = ((n % 3 : ℕ) : ZMod 3) := by
    rw [← ZMod.natCast_mod]
  rw [hmod]
  have hlt : n % 3 < 3 := Nat.mod_lt n (by decide)
  interval_cases h : n % 3
  · rw [Nat.cast_zero, MulChar.map_zero]
    simp
  · simp only [Nat.cast_one, map_one, ↓reduceIte]
  · have hneg1 : ((2 : ℕ) : ZMod 3) = ((-1 : (ZMod 3)ˣ) : ZMod 3) := by decide
    rw [hneg1, chiNegThree, MulChar.ofUnitHom_coe, chiNegThreeUnitHom_neg_one]
    simp

/-- The Dirichlet character $\chi_{-3}$ modulo $3$ is odd: $\chi_{-3}(-1) = -1$. -/
theorem chiNegThree_odd : chiNegThree.Odd := by
  rw [DirichletCharacter.Odd, show (-1 : ZMod 3) = ((-1 : (ZMod 3)ˣ) : ZMod 3) by decide,
    chiNegThree, MulChar.ofUnitHom_coe, chiNegThreeUnitHom_neg_one]
  simp

/-- The Dirichlet character $\chi_{-3}$ modulo $3$ is nontrivial ($\chi_{-3} \ne 1$). -/
theorem chiNegThree_ne_one : chiNegThree ≠ 1 := by
  intro h
  have heven : chiNegThree.Even := h ▸ DirichletCharacter.even_one
  exact DirichletCharacter.Odd.not_even chiNegThree chiNegThree_odd heven

/-- The Dirichlet character $\chi_{-3}$ modulo $3$ is primitive (conductor $3$). -/
theorem chiNegThree_isPrimitive : chiNegThree.IsPrimitive := by
  rw [DirichletCharacter.isPrimitive_def]
  have hdvd : chiNegThree.conductor ∣ 3 := DirichletCharacter.conductor_dvd_level chiNegThree
  rcases Nat.Prime.eq_one_or_self_of_dvd Nat.prime_three _ hdvd with h1 | h3
  · exact absurd (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h1) chiNegThree_ne_one
  · exact h3

/-- Zucker's Dirichlet $L$-series value at $s = 2$ for the odd quadratic character modulo $3$:
$L_{-3}(2) = \sum_{k=0}^\infty \left(\frac{1}{(3k + 1)^2} - \frac{1}{(3k + 2)^2}\right)$. -/
@[expose] noncomputable def zuckerLNegThreeTwo : ℝ :=
  ∑' k : ℕ, (1 / (3 * (k : ℝ) + 1) ^ 2 - 1 / (3 * (k : ℝ) + 2) ^ 2)

/-- Definitional unfolding of `zuckerLNegThreeTwo`. -/
theorem zuckerLNegThreeTwo_def :
    zuckerLNegThreeTwo =
      ∑' k : ℕ, (1 / (3 * (k : ℝ) + 1) ^ 2 - 1 / (3 * (k : ℝ) + 2) ^ 2) :=
  rfl

/-- Splitting `zuckerLNegThreeTwo` into the difference of the two Hurwitz subseries. -/
theorem zuckerLNegThreeTwo_eq_tsum_sub :
    zuckerLNegThreeTwo =
      (∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2) -
        ∑' k : ℕ, (1 : ℝ) / (3 * (k : ℝ) + 2) ^ 2 := by
  rw [zuckerLNegThreeTwo_def]
  exact hasSum_inv_three_mul_add_one_sq.summable.tsum_sub
    hasSum_inv_three_mul_add_two_sq.summable

private def chiThree (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private lemma chiNegThree_re_eq_chiThree (n : ℕ) :
    (chiNegThree n).re = chiThree n := by
  rw [chiNegThree_apply_natCast]
  dsimp only [chiThree]
  split_ifs <;> simp

private def modThreeEquiv : ℕ ≃ ℕ ⊕ (ℕ ⊕ ℕ) where
  toFun n :=
    if n % 3 = 0 then .inl (n / 3)
    else if n % 3 = 1 then .inr (.inl (n / 3))
    else .inr (.inr (n / 3))
  invFun
    | .inl k => 3 * k
    | .inr (.inl k) => 3 * k + 1
    | .inr (.inr k) => 3 * k + 2
  left_inv n := by
    dsimp only
    split_ifs
    · change 3 * (n / 3) = n; omega
    · change 3 * (n / 3) + 1 = n; omega
    · change 3 * (n / 3) + 2 = n; omega
  right_inv
    | .inl k => by simp
    | .inr (.inl k) => by
      have hdiv : (3 * k + 1) / 3 = k := by omega
      simp [hdiv]
    | .inr (.inr k) => by
      have hdiv : (3 * k + 2) / 3 = k := by omega
      simp [hdiv]

private lemma summable_chiThree_div_sq :
    Summable (fun n : ℕ ↦ chiThree n / (n : ℝ) ^ 2) := by
  refine (Real.summable_one_div_nat_pow.mpr one_lt_two).of_norm_bounded fun n ↦ ?_
  dsimp only [chiThree]
  rw [Real.norm_eq_abs, abs_div, abs_pow,
    show |(n : ℝ)| = (n : ℝ) from abs_of_nonneg (Nat.cast_nonneg n)]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
  split_ifs <;> norm_num

/-- Representation of `zuckerLNegThreeTwo` as a Dirichlet series over all $n \in \mathbb{N}$
with the Legendre-symbol character $\left(\frac{-3}{n}\right)$ modulo $3$. -/
theorem zuckerLNegThreeTwo_eq_tsum_mod_three :
    zuckerLNegThreeTwo =
      ∑' n : ℕ, (if n % 3 = 1 then (1 : ℝ) else if n % 3 = 2 then -1 else 0) / (n : ℝ) ^ 2 := by
  rw [zuckerLNegThreeTwo_eq_tsum_sub]
  change _ = ∑' n : ℕ, chiThree n / (n : ℝ) ^ 2
  let f : ℕ → ℝ := fun n ↦ chiThree n / (n : ℝ) ^ 2
  let g : ℕ ⊕ (ℕ ⊕ ℕ) → ℝ := fun c ↦ f (modThreeEquiv.symm c)
  have hg_inl : g ∘ Sum.inl = fun _ ↦ 0 := by
    ext k; dsimp only [g, f, chiThree, Function.comp_apply, modThreeEquiv]
    have h0 : (3 * k) % 3 = 0 := by omega
    simp [h0]
  have hg_inr1 : (g ∘ Sum.inr) ∘ Sum.inl = fun k : ℕ ↦ (1 : ℝ) / (3 * (k : ℝ) + 1) ^ 2 := by
    ext k; dsimp only [g, f, chiThree, Function.comp_apply, modThreeEquiv]
    have h1 : (3 * k + 1) % 3 = 1 := by omega
    simp [h1]
  have hg_inr2 : (g ∘ Sum.inr) ∘ Sum.inr = fun k : ℕ ↦ -((1 : ℝ) / (3 * (k : ℝ) + 2) ^ 2) := by
    ext k; dsimp only [g, f, chiThree, Function.comp_apply, modThreeEquiv]
    have h2 : (3 * k + 2) % 3 = 2 := by omega
    simp [h2]; ring
  have hg_sum : Summable g := modThreeEquiv.symm.summable_iff.mpr summable_chiThree_div_sq
  have hs_inl : Summable (g ∘ Sum.inl) := hg_sum.comp_injective Sum.inl_injective
  have hs_inr : Summable (g ∘ Sum.inr) := hg_sum.comp_injective Sum.inr_injective
  have hs_inr1 : Summable ((g ∘ Sum.inr) ∘ Sum.inl) := hs_inr.comp_injective Sum.inl_injective
  have hs_inr2 : Summable ((g ∘ Sum.inr) ∘ Sum.inr) := hs_inr.comp_injective Sum.inr_injective
  symm
  change ∑' n : ℕ, f n = _
  rw [← modThreeEquiv.symm.tsum_eq]
  change ∑' c, g c = _
  rw [hs_inl.tsum_sum hs_inr,
    show (∑' k : ℕ, g (.inl k)) = ∑' k : ℕ, (g ∘ Sum.inl) k from rfl,
    show (∑' c : ℕ ⊕ ℕ, g (.inr c)) = ∑' c : ℕ ⊕ ℕ, (g ∘ Sum.inr) c from rfl,
    hs_inr1.tsum_sum hs_inr2,
    show (∑' k : ℕ, (g ∘ Sum.inr) (.inl k)) = ∑' k : ℕ, ((g ∘ Sum.inr) ∘ Sum.inl) k from rfl,
    show (∑' k : ℕ, (g ∘ Sum.inr) (.inr k)) = ∑' k : ℕ, ((g ∘ Sum.inr) ∘ Sum.inr) k from rfl,
    hg_inl, hg_inr1, hg_inr2, tsum_zero, zero_add, tsum_neg, sub_eq_add_neg]

/-- Representation of `zuckerLNegThreeTwo` as the Dirichlet series
$\sum_{n \ge 1} \chi_{-3}(n) / n^2$ using the primitive odd character $\chi_{-3}$ modulo $3$. -/
theorem zuckerLNegThreeTwo_eq_tsum :
    zuckerLNegThreeTwo = ∑' n : ℕ, (chiNegThree n).re / (n : ℝ) ^ 2 := by
  rw [zuckerLNegThreeTwo_eq_tsum_mod_three]
  refine tsum_congr fun n ↦ ?_
  rw [chiNegThree_re_eq_chiThree, chiThree]

/-- Evaluation of the Dirichlet $L$-function $L(s, \chi_{-3})$ at $s = 2$:
$L(2, \chi_{-3}) = L_{-3}(2)$. -/
theorem LFunction_chiNegThree_two_eq_ofReal :
    DirichletCharacter.LFunction chiNegThree 2 = (zuckerLNegThreeTwo : ℂ) := by
  rw [DirichletCharacter.LFunction_eq_LSeries chiNegThree (by norm_num : 1 < (2 : ℂ).re),
    LSeries, zuckerLNegThreeTwo_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [LSeries.term_of_ne_zero' (by norm_num : (2 : ℂ) ≠ 0), Complex.cpow_two,
    chiNegThree_apply_natCast]
  push_cast
  split_ifs <;> simp

/-- Evaluation of Zucker's $L_{-3}(2)$ in terms of $\psi'(1/3)$:
$L_{-3}(2) = \frac{2}{9} \left(\psi'(1/3) - \frac{2}{3}\pi^2\right)$. -/
theorem zuckerLNegThreeTwo_eq_polygamma :
    zuckerLNegThreeTwo = (2 / 9 : ℝ) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by
  rw [zuckerLNegThreeTwo_eq_tsum_sub, tsum_inv_three_mul_add_one_sq,
    tsum_inv_three_mul_add_two_sq]
  linarith [polygamma_one_one_third_add_two_thirds]

private lemma hasSum_chiThree_div_sq :
    HasSum (fun n : ℕ ↦ chiThree n / (n : ℝ) ^ 2) zuckerLNegThreeTwo := by
  have heq : (∑' n : ℕ, chiThree n / (n : ℝ) ^ 2) = zuckerLNegThreeTwo :=
    zuckerLNegThreeTwo_eq_tsum_mod_three.symm
  rw [← heq]
  exact summable_chiThree_div_sq.hasSum

private lemma chiThree_two_mul (j : ℕ) : chiThree (2 * j) = -chiThree j := by
  dsimp only [chiThree]
  have hlt : j % 3 < 3 := Nat.mod_lt j (by decide)
  interval_cases h : j % 3
  · have h0 : (2 * j) % 3 = 0 := by omega
    simp [h0]
  · have h1 : (2 * j) % 3 = 2 := by omega
    simp [h1]
  · have h2 : (2 * j) % 3 = 1 := by omega
    simp [h2]

private lemma hasSum_chiThree_even_div_sq :
    HasSum (fun m : ℕ ↦ if 2 ∣ m then chiThree m / (m : ℝ) ^ 2 else 0)
      (-(1 / 4 : ℝ) * zuckerLNegThreeTwo) := by
  let b : ℕ → ℝ := fun m ↦ if 2 ∣ m then chiThree m / (m : ℝ) ^ 2 else 0
  have hb_even : HasSum (fun j : ℕ ↦ b (2 * j)) (-(1 / 4 : ℝ) * zuckerLNegThreeTwo) := by
    refine (hasSum_chiThree_div_sq.mul_left (-(1 / 4 : ℝ))).congr_fun fun j ↦ ?_
    dsimp only [b]
    rw [ite_eq_left (dvd_mul_right 2 j), chiThree_two_mul, Nat.cast_mul, Nat.cast_ofNat, mul_pow]
    ring
  have hb_odd : HasSum (fun j : ℕ ↦ b (2 * j + 1)) 0 := by
    refine hasSum_zero.congr_fun fun j ↦ ?_
    dsimp only [b]
    exact ite_eq_right (by omega : ¬ 2 ∣ 2 * j + 1)
  simpa only [add_zero] using hb_even.even_add_odd hb_odd

private lemma sin_nat_mul_pi_div_three (m : ℕ) :
    Real.sin ((m : ℝ) * (Real.pi / 3)) =
      (Real.sqrt 3 / 2) * (chiThree m - 2 * (if 2 ∣ m then chiThree m else 0)) := by
  have hmod : (m : ℝ) * (Real.pi / 3) =
      ((m % 6 : ℕ) : ℝ) * (Real.pi / 3) + (((m / 6 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hm : m = 6 * (m / 6) + m % 6 := (Nat.div_add_mod m 6).symm
    have hmR : (m : ℝ) = 6 * ((m / 6 : ℕ) : ℝ) + ((m % 6 : ℕ) : ℝ) := by exact_mod_cast hm
    rw [hmR, Int.cast_natCast]
    ring
  rw [hmod, Real.sin_add_int_mul_two_pi]
  have h2 : 2 ∣ m ↔ m % 6 = 0 ∨ m % 6 = 2 ∨ m % 6 = 4 := by omega
  have h3_1 : m % 3 = 1 ↔ m % 6 = 1 ∨ m % 6 = 4 := by omega
  have h3_2 : m % 3 = 2 ↔ m % 6 = 2 ∨ m % 6 = 5 := by omega
  have hlt : m % 6 < 6 := Nat.mod_lt m (by decide)
  dsimp only [chiThree]
  interval_cases h : m % 6
  · simp [h2, h3_1, h3_2]
  · simp [h2, h3_1, Real.sin_pi_div_three]
  · simp [h2, h3_1, h3_2, show (2 : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    ring
  · simp [h2, h3_1, h3_2, show (3 : ℝ) * (Real.pi / 3) = Real.pi by ring]
  · simp [h2, h3_1, show (4 : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]
    ring
  · simp [h2, h3_1, h3_2, show (5 : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by ring,
      Real.sin_two_pi_sub, Real.sin_pi_div_three]

private lemma sin_nat_mul_two_pi_div_three (m : ℕ) :
    Real.sin ((m : ℝ) * (2 * Real.pi / 3)) = (Real.sqrt 3 / 2) * chiThree m := by
  have hmod : (m : ℝ) * (2 * Real.pi / 3) =
      ((m % 3 : ℕ) : ℝ) * (2 * Real.pi / 3) + (((m / 3 : ℕ) : ℤ) : ℝ) * (2 * Real.pi) := by
    have hm : m = 3 * (m / 3) + m % 3 := (Nat.div_add_mod m 3).symm
    have hmR : (m : ℝ) = 3 * ((m / 3 : ℕ) : ℝ) + ((m % 3 : ℕ) : ℝ) := by exact_mod_cast hm
    rw [hmR, Int.cast_natCast]
    ring
  rw [hmod, Real.sin_add_int_mul_two_pi]
  have hlt : m % 3 < 3 := Nat.mod_lt m (by decide)
  dsimp only [chiThree]
  interval_cases h : m % 3
  · simp
  · simp [show (2 * Real.pi / 3) = Real.pi - Real.pi / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
  · simp [show (2 : ℝ) * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_three]

/-- Clausen evaluation at $\pi / 3$ in terms of Zucker's $L_{-3}(2)$:
$\mathrm{Cl}_2(\pi / 3) = \frac{3\sqrt{3}}{4} L_{-3}(2)$. -/
theorem clausen_two_pi_div_three_eq_zucker :
    Real.multipleClausen [2] (Real.pi / 3) =
      (3 * Real.sqrt 3 / 4) * zuckerLNegThreeTwo := by
  let h : ℕ → ℝ := fun m ↦
    (Real.sqrt 3 / 2) *
      (chiThree m / (m : ℝ) ^ 2 - 2 * (if 2 ∣ m then chiThree m / (m : ℝ) ^ 2 else 0))
  have hh_sum : HasSum h ((3 * Real.sqrt 3 / 4) * zuckerLNegThreeTwo) := by
    have hdiff := (hasSum_chiThree_div_sq.sub (hasSum_chiThree_even_div_sq.mul_left 2)).mul_left
      (Real.sqrt 3 / 2)
    have hval : (Real.sqrt 3 / 2) *
        (zuckerLNegThreeTwo - 2 * (-(1 / 4 : ℝ) * zuckerLNegThreeTwo)) =
        (3 * Real.sqrt 3 / 4) * zuckerLNegThreeTwo := by
      ring
    rwa [hval] at hdiff
  have htsum := hh_sum.summable.tsum_eq_zero_add
  have h0 : h 0 = 0 := by simp [h, chiThree]
  rw [hh_sum.tsum_eq, h0, zero_add] at htsum
  rw [multipleClausen_two_eq_tsum_sin, htsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [h]
  have hsin := sin_nat_mul_pi_div_three (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hsin
  rw [hsin]
  push_cast
  split_ifs <;> ring

/-- Clausen evaluation at $\pi / 3$ in terms of the trigamma function:
$\mathrm{Cl}_2(\pi / 3) = \frac{1}{2\sqrt{3}} \left(\psi'(1/3) - \frac{2}{3}\pi^2\right)$. -/
theorem clausen_two_pi_div_three_eq_polygamma :
    Real.multipleClausen [2] (Real.pi / 3) =
      (1 / (2 * Real.sqrt 3)) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by
  rw [clausen_two_pi_div_three_eq_zucker, zuckerLNegThreeTwo_eq_polygamma]
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc : (3 * Real.sqrt 3 / 4) * (2 / 9 : ℝ) = 1 / (2 * Real.sqrt 3) := by
    calc
      (3 * Real.sqrt 3 / 4) * (2 / 9 : ℝ)
          = (Real.sqrt 3 * Real.sqrt 3) / (6 * Real.sqrt 3) := by
            field_simp [hsqrt3]; ring
      _ = 3 / (6 * Real.sqrt 3) := by rw [hsq]
      _ = 1 / (2 * Real.sqrt 3) := by ring
  calc
    (3 * Real.sqrt 3 / 4) * ((2 / 9 : ℝ) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2))
        = ((3 * Real.sqrt 3 / 4) * (2 / 9 : ℝ)) *
            (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by ring
    _ = (1 / (2 * Real.sqrt 3)) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by rw [hc]

/-- Clausen evaluation at $2\pi / 3$ in terms of Zucker's $L_{-3}(2)$:
$\mathrm{Cl}_2(2\pi / 3) = \frac{\sqrt{3}}{2} L_{-3}(2)$. -/
theorem clausen_two_two_pi_div_three_eq_zucker :
    Real.multipleClausen [2] (2 * Real.pi / 3) = (Real.sqrt 3 / 2) * zuckerLNegThreeTwo := by
  let h : ℕ → ℝ := fun m ↦ (Real.sqrt 3 / 2) * (chiThree m / (m : ℝ) ^ 2)
  have hh_sum : HasSum h ((Real.sqrt 3 / 2) * zuckerLNegThreeTwo) :=
    hasSum_chiThree_div_sq.mul_left (Real.sqrt 3 / 2)
  have htsum := hh_sum.summable.tsum_eq_zero_add
  have h0 : h 0 = 0 := by simp [h, chiThree]
  rw [hh_sum.tsum_eq, h0, zero_add] at htsum
  rw [multipleClausen_two_eq_tsum_sin, htsum]
  refine tsum_congr fun n ↦ ?_
  dsimp only [h]
  have hsin := sin_nat_mul_two_pi_div_three (n + 1)
  rw [Nat.cast_add, Nat.cast_one] at hsin
  rw [hsin]
  push_cast
  ring

/-- Duplication relation between $\mathrm{Cl}_2(2\pi / 3)$ and $\mathrm{Cl}_2(\pi / 3)$:
$\mathrm{Cl}_2(2\pi / 3) = \frac{2}{3}\mathrm{Cl}_2(\pi / 3)$. -/
theorem clausen_two_two_pi_div_three_eq :
    Real.multipleClausen [2] (2 * Real.pi / 3) =
      (2 / 3 : ℝ) * Real.multipleClausen [2] (Real.pi / 3) := by
  rw [clausen_two_two_pi_div_three_eq_zucker, clausen_two_pi_div_three_eq_zucker]
  ring

/-- Log-sine evaluation at $\pi / 3$ in terms of the trigamma function:
$\mathrm{Ls}_2(\pi / 3) = \frac{1}{2\sqrt{3}}\left(\psi'(1/3) - \frac{2}{3}\pi^2\right)$. -/
theorem logSine_two_pi_div_three_eq_polygamma :
    Real.logSine 2 0 (Real.pi / 3) =
      (1 / (2 * Real.sqrt 3)) * (Real.polygamma 1 (1 / 3) - 2 / 3 * Real.pi ^ 2) := by
  rw [logSine_two_eq_multipleClausen, clausen_two_pi_div_three_eq_polygamma]

/-- Duplication relation between $\mathrm{Ls}_2(2\pi / 3)$ and $\mathrm{Ls}_2(\pi / 3)$:
$\mathrm{Ls}_2(2\pi / 3) = \frac{2}{3}\mathrm{Ls}_2(\pi / 3)$. -/
theorem logSine_two_two_pi_div_three_eq :
    Real.logSine 2 0 (2 * Real.pi / 3) =
      (2 / 3 : ℝ) * Real.logSine 2 0 (Real.pi / 3) := by
  rw [logSine_two_eq_multipleClausen, logSine_two_eq_multipleClausen,
    clausen_two_two_pi_div_three_eq]

end ZuckerAndModSix

end Papers.arxiv_2303_07664
