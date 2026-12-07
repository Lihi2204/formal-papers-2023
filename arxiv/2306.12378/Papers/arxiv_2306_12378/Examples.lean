module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Trinh Tuan, "Boundedness in $L_p$ spaces
   for the Hartley-Fourier convolutions operator and their applications", arXiv:2306.12378,
   https://arxiv.org/abs/2306.12378, DOI: https://doi.org/10.1007/s10958-023-06422-0. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12378.Defs
public import Papers.arxiv_2306_12378.IntegralEquations
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2306_12378.WeightedBoundedness
import Papers.arxiv_2306_12378.YoungInequalities
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Solution Estimates, Counterexample to Remark 4, and Section 5 Examples

This module formalizes Remarks 2–5 (`\label{remark4.1}`,
and `\label{remmark4.3}`) and Section 5 (Examples 5.1–5.3) of Trinh Tuan, *"Boundedness in $L_p$
spaces for the Hartley-Fourier convolutions operator and their applications"*, `arXiv:2306.12378v3`,
under standard Lean axioms:

- $L_r$ and $L_\infty$ solution estimates for the Fredholm, Barbashin, and Cauchy-type equations
  (Remark 2, Remark 3, repaired Remark 4 / `\label{remark3}`, and Remark 5), plus a compiling
  counterexample to Remark 4 as printed.
- Exact $L_1$ and $L_p$ norms and transforms of `stdExpKernel` and `resolventExpKernel`, and
  complete formalizations of Examples 5.1, 5.2, and 5.3.
- Proof that `stdExpKernel` fails $C^2(\mathbb{R})$ smoothness, paired with a smooth $C^2$
  Gaussian intended-domain witness for `existsUnique_cauchyTypeSolution`.
-/

public section
namespace Papers.arxiv_2306_12378
open MeasureTheory Filter Set
open scoped Topology ENNReal ContDiff

/-! ### 1. Exponential Kernel $L_p$ Norms and the Resolvent Kernel -/

private theorem exp_weighted_memLp_and_norm {c a b p : ℝ} (hc : 0 < c) (ha : 0 < a) (hb : 0 ≤ b)
    (hp : 1 ≤ p) :
    let w x := Real.exp (-(b * |x|)); let F x : ℂ := ((c * Real.exp (-(a * |x|)) : ℝ) : ℂ)
    MemLp F (ENNReal.ofReal p) (weightedMeasure w) ∧
      weightedLpNorm p w F = c * (2 / (p * a + b)) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans_le hp; have hab : 0 < p * a + b := by nlinarith
  let w x := Real.exp (-(b * |x|)); let F x : ℂ := ((c * Real.exp (-(a * |x|)) : ℝ) : ℂ)
  have hwm : AEMeasurable w volume := (by dsimp [w]; fun_prop : Continuous w).aemeasurable
  have hFm : AEStronglyMeasurable F (weightedMeasure w) :=
    (by dsimp [F]; fun_prop : Continuous F).aestronglyMeasurable
  have hlint : (∫⁻ x, ‖F x‖ₑ ^ p ∂weightedMeasure w) =
      ENNReal.ofReal (c ^ p * (2 / (p * a + b))) := by
    rw [weightedMeasure_def, lintegral_withDensity_eq_lintegral_mul_non_measurable₀ volume
      hwm.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine (lintegral_congr (g := fun x ↦
      ENNReal.ofReal (c ^ p * Real.exp (-((p * a + b) * |x|)))) fun x ↦ ?_).trans ?_
    · change ENNReal.ofReal (w x) * ‖F x‖ₑ ^ p = _
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]; congr 1; dsimp [F, w]
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Real.mul_rpow hc.le (by positivity), ← Real.exp_mul, mul_left_comm, ← Real.exp_add]
      congr 2; ring
    · rw [← ofReal_integral_eq_lintegral_ofReal
        ((TauCeti.integrable_exp_neg_mul_abs hab).const_mul (c ^ p))
        (.of_forall fun _ ↦ by positivity), integral_const_mul,
        TauCeti.integral_exp_neg_mul_abs hab]
  have heLp : eLpNorm F (ENNReal.ofReal p) (weightedMeasure w) =
      ENNReal.ofReal (c * (2 / (p * a + b)) ^ (1 / p)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp0).ne'
      ENNReal.ofReal_ne_top hFm, ENNReal.toReal_ofReal hp0.le, hlint,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hc.le,
      mul_one_div_cancel hp0.ne', Real.rpow_one]
  exact ⟨heLp.trans_lt ENNReal.ofReal_lt_top, by
    rw [weightedLpNorm_apply, heLp, ENNReal.toReal_ofReal (by positivity)]⟩

private theorem exp_memLp_and_lpNorm {c a p : ℝ} (hc : 0 < c) (ha : 0 < a) (hp : 1 ≤ p) :
    let F x : ℂ := ((c * Real.exp (-(a * |x|)) : ℝ) : ℂ)
    MemLp F (ENNReal.ofReal p) volume ∧ lpNorm p F = c * (2 / (p * a)) ^ (1 / p) := by
  have hw : (fun x : ℝ ↦ Real.exp (-(0 * |x|))) = fun _ ↦ 1 := by ext x; simp
  simpa only [hw, weightedMeasure_one, weightedLpNorm_one_weight, add_zero] using
    exp_weighted_memLp_and_norm hc ha le_rfl hp

private theorem sqrt_two_div_pi_mul_sqrt_pi_div_two : √(2 / Real.pi) * √(Real.pi / 2) = 1 := by
  rw [← Real.sqrt_mul (by positivity), show 2 / Real.pi * (Real.pi / 2) = 1 by
    have := Real.pi_ne_zero; field_simp, Real.sqrt_one]
private theorem two_div_mul_sqrt_two (p : ℝ) : 2 / (p * √2) = √2 / p := by
  by_cases hp : p = 0
  · simp [hp]
  · field_simp [(by positivity : (√2 : ℝ) ≠ 0), hp]; rw [Real.sq_sqrt zero_le_two]
private theorem add_sq_ne_zero_of_pos {c : ℝ} (hc : 0 < c) (y : ℝ) :
    (c : ℂ) + (y : ℂ) ^ 2 ≠ 0 := fun h ↦ by
  have hre := congrArg Complex.re h; simp [← Complex.ofReal_pow] at hre; nlinarith [sq_nonneg y]
private theorem one_add_inv_one_add_sq_ne_zero (y : ℝ) :
    (1 : ℂ) + 1 / (1 + (y : ℂ) ^ 2) ≠ 0 := fun h0 ↦ by
  have h1 : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by simpa using add_sq_ne_zero_of_pos zero_lt_one y
  have hm := congrArg (· * (1 + (y : ℂ) ^ 2)) h0
  rw [zero_mul, add_mul, one_mul, div_mul_cancel₀ _ h1] at hm
  exact (show (2 : ℂ) + (y : ℂ) ^ 2 ≠ 0 by simpa using add_sq_ne_zero_of_pos zero_lt_two y)
    (by linear_combination hm)
private theorem resolvent_fraction_eq (y : ℝ) :
    (1 / (2 + (y : ℂ) ^ 2)) = (1 / (1 + (y : ℂ) ^ 2)) / (1 + 1 / (1 + (y : ℂ) ^ 2)) := by
  have h1 : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by simpa using add_sq_ne_zero_of_pos zero_lt_one y
  have h2 : (2 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by simpa using add_sq_ne_zero_of_pos zero_lt_two y
  rw [eq_div_iff (one_add_inv_one_add_sq_ne_zero y)]; field_simp [h1, h2]; ring

/-- For every $p \ge 1$, `stdExpKernel` belongs to $L_p(\mathbb{R})$. -/
theorem memLp_stdExpKernel {p : ℝ} (hp : 1 ≤ p) :
    MemLp stdExpKernel (ENNReal.ofReal p) volume := by
  simpa only [stdExpKernel_def, one_mul] using
    (exp_memLp_and_lpNorm (c := √(Real.pi / 2)) (a := 1) (by positivity) zero_lt_one hp).1
/-- Exact $L_p$ norm $\|\sqrt{\pi/2}\,e^{-|x|}\|_{L_p} = \sqrt{\pi/2}\,(2/p)^{1/p}$. -/
theorem lpNorm_stdExpKernel {p : ℝ} (hp : 1 ≤ p) :
    lpNorm p stdExpKernel = √(Real.pi / 2) * (2 / p) ^ (1 / p) := by
  simpa only [stdExpKernel_def, one_mul, mul_one] using
    (exp_memLp_and_lpNorm (c := √(Real.pi / 2)) (a := 1) (by positivity) zero_lt_one hp).2
/-- Exact $L_1$ norm $\|\sqrt{\pi/2}\,e^{-|x|}\|_{L_1} = \sqrt{2\pi}$. -/
theorem lpNorm_one_stdExpKernel : lpNorm 1 stdExpKernel = √(2 * Real.pi) := by
  rw [lpNorm_one_eq_integral_norm integrable_stdExpKernel, integral_norm_stdExpKernel]

/-- The resolvent exponential kernel $\frac{\sqrt{\pi}}{2} e^{-\sqrt{2}|x|}$. -/
noncomputable def resolventExpKernel (x : ℝ) : ℂ :=
  ((√Real.pi / 2 * Real.exp (-(√2 * |x|)) : ℝ) : ℂ)
/-- Unapplied unfolding equation for `resolventExpKernel`. -/
theorem resolventExpKernel_def :
    resolventExpKernel = fun x ↦ ((√Real.pi / 2 * Real.exp (-(√2 * |x|)) : ℝ) : ℂ) := by rfl
/-- Pointwise evaluation of `resolventExpKernel`. -/
@[simp, grind =] theorem resolventExpKernel_apply (x : ℝ) :
    resolventExpKernel x = ((√Real.pi / 2 * Real.exp (-(√2 * |x|)) : ℝ) : ℂ) := by rfl
/-- `resolventExpKernel` is an even function. -/
theorem resolventExpKernel_neg (x : ℝ) : resolventExpKernel (-x) = resolventExpKernel x := by
  simp [resolventExpKernel_apply, abs_neg]
/-- `resolventExpKernel` is integrable on $\mathbb{R}$. -/
theorem integrable_resolventExpKernel : Integrable resolventExpKernel volume := by
  rw [show resolventExpKernel = fun x : ℝ ↦ ((√Real.pi / 2 : ℝ) : ℂ) *
      (Real.exp (-(√2 * |x|)) : ℂ) by ext x; simp [resolventExpKernel_apply]]
  exact (integrable_exp_neg_mul_abs (by positivity)).const_mul _
/-- Normalized Fourier transform of `resolventExpKernel`: $F(\ell)(y) = \frac{1}{2 + y^2}$. -/
theorem fourierTransform_resolventExpKernel (y : ℝ) :
    fourierTransform resolventExpKernel y = 1 / (2 + (y : ℂ) ^ 2) := by
  rw [show resolventExpKernel = fun x : ℝ ↦ ((√Real.pi / 2 : ℝ) : ℂ) *
        (Real.exp (-(√2 * |x|)) : ℂ) by ext x; simp [resolventExpKernel_apply],
    fourierTransform_const_mul, fourierTransform_exp_neg_mul_abs (by positivity) y,
    ← Complex.ofReal_mul]
  have hprod : √Real.pi / 2 * (√(2 / Real.pi) * √2) = 1 := by
    rw [Real.sqrt_div zero_le_two]
    field_simp [(by positivity : (√Real.pi : ℝ) ≠ 0)]; rw [Real.sq_sqrt zero_le_two]
  rw [show √Real.pi / 2 * (√(2 / Real.pi) * √2 / (√2 ^ 2 + y ^ 2)) = 1 / (2 + y ^ 2) by
    rw [Real.sq_sqrt zero_le_two, mul_div_assoc', hprod]]; push_cast; rfl
/-- Normalized Hartley transform of `resolventExpKernel`: $H_k(\ell)(y) = \frac{1}{2 + y^2}$. -/
theorem hartleyTransform_resolventExpKernel (k : HartleyKind) (y : ℝ) :
    hartleyTransform k resolventExpKernel y = 1 / (2 + (y : ℂ) ^ 2) := by
  rw [hartleyTransform_of_even k integrable_resolventExpKernel resolventExpKernel_neg y]
  exact fourierTransform_resolventExpKernel y
/-- For every $p \ge 1$, `resolventExpKernel` belongs to $L_p(\mathbb{R})$. -/
theorem memLp_resolventExpKernel {p : ℝ} (hp : 1 ≤ p) :
    MemLp resolventExpKernel (ENNReal.ofReal p) volume := by
  simpa only [resolventExpKernel_def] using
    (exp_memLp_and_lpNorm (c := √Real.pi / 2) (a := √2) (by positivity) (by positivity) hp).1
/-- Exact $L_p$ norm of `resolventExpKernel`: $\frac{\sqrt{\pi}}{2}(\sqrt{2}/p)^{1/p}$. -/
theorem lpNorm_resolventExpKernel {p : ℝ} (hp : 1 ≤ p) :
    lpNorm p resolventExpKernel = (√Real.pi / 2) * (√2 / p) ^ (1 / p) := by
  simpa only [resolventExpKernel_def, two_div_mul_sqrt_two] using
    (exp_memLp_and_lpNorm (c := √Real.pi / 2) (a := √2) (by positivity) (by positivity) hp).2
/-- Exact $L_1$ norm of `resolventExpKernel`: $\sqrt{\pi/2}$. -/
theorem lpNorm_one_resolventExpKernel : lpNorm 1 resolventExpKernel = √(Real.pi / 2) := by
  rw [lpNorm_resolventExpKernel le_rfl, div_one, div_one, Real.rpow_one,
    Real.sqrt_div Real.pi_pos.le, div_mul_eq_mul_div, div_eq_div_iff two_ne_zero (by positivity),
    mul_assoc, Real.mul_self_sqrt zero_le_two]

/-! ### 2. Solution Estimates for Fredholm, Barbashin, and Cauchy-Type Equations -/

/-- $L_r$ solution estimate for the Fredholm integral equation. -/
theorem fredholm_solution_lr_le {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {ℓ ξ f : ℝ → ℂ}
    (hℓ : MemLp ℓ (ENNReal.ofReal p) volume) (hξ : MemLp ξ (ENNReal.ofReal q) volume)
    (hf : f =ᵐ[volume] hartleyFourierConv ℓ ξ) :
    lpNorm r f ≤ √(2 / Real.pi) * lpNorm p ℓ * lpNorm q ξ := by
  rw [lpNorm_congr_ae r hf]
  linarith [young_hartleyFourierConv_lp_le hq hp hr (by linarith) hξ hℓ]
/-- $L_\infty$ solution estimate for the Fredholm integral equation. -/
theorem fredholm_solution_linfty_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1)
    {ℓ ξ f : ℝ → ℂ} (hℓ : MemLp ℓ (ENNReal.ofReal p) volume)
    (hξ : MemLp ξ (ENNReal.ofReal q) volume) (hf : f =ᵐ[volume] hartleyFourierConv ℓ ξ) :
    (eLpNorm f ∞ volume).toReal ≤ √(2 / Real.pi) * lpNorm p ℓ * lpNorm q ξ := by
  rw [eLpNorm_congr_ae hf]
  linarith [eLpNorm_top_hartleyFourierConv_le hq hp (by linarith) hξ hℓ]
/-- $L_r$ solution estimate for Barbashin's integro-differential equation. -/
theorem barbashin_solution_lr_le {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) {η ξ f : ℝ → ℂ}
    (hη : MemLp η (ENNReal.ofReal p) volume) (hξ : MemLp ξ (ENNReal.ofReal q) volume)
    (hf : f =ᵐ[volume] hartleyConv η ξ) :
    lpNorm r f ≤ √(2 / Real.pi) * lpNorm p η * lpNorm q ξ := by
  rw [lpNorm_congr_ae r hf]; exact young_hartleyConv_lp_le hp hq hr hpqr hη hξ
/-- Repaired weighted $L_p$ solution estimate for Barbashin's integro-differential equation. -/
theorem barbashin_solution_weighted_lp_le {p : ℝ} (hp : 1 < p) {ρ : ℝ → ℝ}
    (hρ_pos : ∀ x, 0 < ρ x) (hρ_int : Integrable ρ volume) {η φ ξ f : ℝ → ℂ}
    (hη : η = fun x ↦ φ x * ρ x) (hφ : MemLp φ (ENNReal.ofReal p) (weightedMeasure ρ))
    (hξ : MemLp ξ (ENNReal.ofReal p) volume) (hf : f =ᵐ[volume] hartleyConv η ξ) :
    lpNorm p f ≤ √(2 / Real.pi) * (∫ x, ρ x) ^ (1 - 1 / p) *
      weightedLpNorm p ρ φ * lpNorm p ξ := by
  rw [lpNorm_congr_ae p hf, hη]; exact weighted_hartleyConv_lp_le hp hρ_pos hρ_int hφ hξ
/-- $L_s$ solution estimate for the Cauchy-type initial value problem. -/
theorem cauchyTypeSolution_ls_le {p q r s : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hs : 1 < s) (hpqrs : 1 / p + 1 / q + 1 / r = 2 + 1 / s) {h ξ : ℝ → ℂ}
    (hh : MemLp h (ENNReal.ofReal p) volume) (hξ : MemLp ξ (ENNReal.ofReal q) volume) :
    lpNorm s (hartleyFourierConv (hartleyFourierConv h ξ) stdExpKernel) ≤
      √(2 / Real.pi) * (2 / r) ^ (1 / r) * lpNorm p h * lpNorm q ξ := by
  have hinv_pos : 0 < 1 / p + 1 / q - 1 := by
    linarith [(div_lt_one (zero_lt_one.trans hr)).mpr hr, one_div_pos.mpr (zero_lt_one.trans hs)]
  have hinv_lt : 1 / p + 1 / q - 1 < 1 := by
    linarith [(div_lt_one (zero_lt_one.trans hp)).mpr hp,
      (div_lt_one (zero_lt_one.trans hq)).mpr hq]
  let t : ℝ := (1 / p + 1 / q - 1)⁻¹
  have ht : 1 < t := (one_lt_inv₀ hinv_pos).mpr hinv_lt
  have hinv_t : 1 / t = 1 / p + 1 / q - 1 := by simp [t]
  have hG_le := young_hartleyFourierConv_lp_le hq hp ht (by linarith) hξ hh
  have hF_le := young_hartleyFourierConv_lp_le hr ht hs (by linarith)
    (memLp_stdExpKernel hr.le) (memLp_hartleyFourierConv hq hp ht (by linarith) hξ hh)
  have hfac : √(2 / Real.pi) * lpNorm r stdExpKernel = (2 / r) ^ (1 / r) := by
    rw [lpNorm_stdExpKernel hr.le, ← mul_assoc, sqrt_two_div_pi_mul_sqrt_pi_div_two, one_mul]
  calc lpNorm s (hartleyFourierConv (hartleyFourierConv h ξ) stdExpKernel)
    _ ≤ (2 / r) ^ (1 / r) * lpNorm t (hartleyFourierConv h ξ) := hfac ▸ hF_le
    _ ≤ (2 / r) ^ (1 / r) * (√(2 / Real.pi) * lpNorm q ξ * lpNorm p h) :=
        mul_le_mul_of_nonneg_left hG_le (by positivity)
    _ = √(2 / Real.pi) * (2 / r) ^ (1 / r) * lpNorm p h * lpNorm q ξ := by ring

/-! ### 3. Explicit Fredholm and Barbashin Examples and Weighted-Estimate Counterexample -/

/-- Explicit Fredholm solution `hartleyFourierConv resolventExpKernel stdExpKernel`. -/
noncomputable def example51Solution : ℝ → ℂ := hartleyFourierConv resolventExpKernel stdExpKernel
/-- Unapplied unfolding equation for `example51Solution`. -/
theorem example51Solution_def :
    example51Solution = hartleyFourierConv resolventExpKernel stdExpKernel := by rfl
/-- Pointwise evaluation of `example51Solution`. -/
@[simp, grind =] theorem example51Solution_apply (x : ℝ) :
    example51Solution x = hartleyFourierConv resolventExpKernel stdExpKernel x := by rfl
/-- Explicit Barbashin solution `hartleyConv resolventExpKernel stdExpKernel`. -/
noncomputable def example52Solution : ℝ → ℂ := hartleyConv resolventExpKernel stdExpKernel
/-- Unapplied unfolding equation for `example52Solution`. -/
theorem example52Solution_def :
    example52Solution = hartleyConv resolventExpKernel stdExpKernel := by rfl
/-- Pointwise evaluation of `example52Solution`. -/
@[simp, grind =] theorem example52Solution_apply (x : ℝ) :
    example52Solution x = hartleyConv resolventExpKernel stdExpKernel x := by rfl
/-- Closed-form identity `example52Solution = stdExpKernel - resolventExpKernel`. -/
theorem example52Solution_eq_sub : example52Solution = stdExpKernel - resolventExpKernel := by
  have hg : example52Solution = greenOp resolventExpKernel := funext fun x ↦ by
    rw [example52Solution_apply, hartleyConv_stdExpKernel_right, greenOp_apply]
  have hil := integrable_hartleyConv integrable_resolventExpKernel integrable_stdExpKernel
  have hir := integrable_stdExpKernel.sub integrable_resolventExpKernel
  refine sub_eq_zero.mp (eq_zero_of_continuous_of_hartleyTransform_eq_zero .H1
    ((hg ▸ (contDiff_one_greenOp integrable_resolventExpKernel).continuous).sub
      (by rw [stdExpKernel_def, resolventExpKernel_def]; fun_prop)) (hil.sub hir) fun y ↦ ?_)
  rw [example52Solution_def, hartleyTransform_sub .H1 hil hir,
    hartleyTransform_hartleyConv .H1 integrable_resolventExpKernel integrable_stdExpKernel,
    hartleyTransform_sub .H1 integrable_stdExpKernel integrable_resolventExpKernel,
    hartleyTransform_resolventExpKernel .H1 y, hartleyTransform_stdExpKernel .H1 y]
  have h1 : (1 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by simpa using add_sq_ne_zero_of_pos zero_lt_one y
  have h2 : (2 : ℂ) + (y : ℂ) ^ 2 ≠ 0 := by simpa using add_sq_ne_zero_of_pos zero_lt_two y
  field_simp [h1, h2]; ring
/-- Closed-form coincidence `example51Solution = example52Solution`. -/
theorem example51Solution_eq_example52Solution : example51Solution = example52Solution :=
  funext fun x ↦ by
    rw [example51Solution_apply, example52Solution_apply,
      hartleyFourierConv_stdExpKernel_right integrable_resolventExpKernel x,
      hartleyConv_stdExpKernel_right]

private theorem stdExp_resolvent_data (k : HartleyKind) :
    (∀ y : ℝ, 1 + hartleyTransform k stdExpKernel y ≠ 0) ∧
    (∀ y : ℝ, hartleyTransform k resolventExpKernel y =
      hartleyTransform k stdExpKernel y / (1 + hartleyTransform k stdExpKernel y)) :=
  ⟨fun y ↦ by rw [hartleyTransform_stdExpKernel]; exact one_add_inv_one_add_sq_ne_zero y,
   fun y ↦ by rw [hartleyTransform_resolventExpKernel, hartleyTransform_stdExpKernel]
              exact resolvent_fraction_eq y⟩
private theorem stdExp_fourier_resolvent_data :
    (∀ y : ℝ, 1 + fourierTransform stdExpKernel y ≠ 0) ∧
    (∀ y : ℝ, fourierTransform resolventExpKernel y =
      fourierTransform stdExpKernel y / (1 + fourierTransform stdExpKernel y)) :=
  ⟨fun y ↦ by rw [fourierTransform_stdExpKernel]; exact one_add_inv_one_add_sq_ne_zero y,
   fun y ↦ by rw [fourierTransform_resolventExpKernel, fourierTransform_stdExpKernel]
              exact resolvent_fraction_eq y⟩

private theorem norm_prod_resolvent_std {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    √(2 / Real.pi) * lpNorm p resolventExpKernel * lpNorm q stdExpKernel =
      (√Real.pi / 2) * (√2 / p) ^ (1 / p) * (2 / q) ^ (1 / q) := by
  rw [lpNorm_resolventExpKernel hp, lpNorm_stdExpKernel hq]
  linear_combination (√Real.pi / 2 * (√2 / p) ^ (1 / p) * (2 / q) ^ (1 / q)) *
    sqrt_two_div_pi_mul_sqrt_pi_div_two
/-- Unique non-zero $L_1$ solution and $L_1$-norm estimate for the Fredholm equation with
$\varphi = \xi = \sqrt{\pi/2}\,e^{-|x|}$. -/
theorem example51_unique_l1_solution :
    Integrable example51Solution volume ∧
      (example51Solution + hartleyConv example51Solution stdExpKernel =ᵐ[volume]
        hartleyFourierConv stdExpKernel stdExpKernel) ∧
      (∀ f : ℝ → ℂ, Integrable f volume →
        ((f + hartleyConv f stdExpKernel =ᵐ[volume]
          hartleyFourierConv stdExpKernel stdExpKernel) ↔ f =ᵐ[volume] example51Solution)) ∧
      ¬ (example51Solution =ᵐ[volume] 0) ∧ lpNorm 1 example51Solution ≤ √(2 * Real.pi) := by
  obtain ⟨hne, hres⟩ := stdExp_resolvent_data .H1
  obtain ⟨hint, hsol, huniq, hl1⟩ :=
    (exists_unique_fredholm_l1 integrable_stdExpKernel integrable_stdExpKernel hne).2
      resolventExpKernel integrable_resolventExpKernel hres
  refine ⟨hint, hsol, huniq, fun h0 ↦ ?_, hl1.trans_eq <| by
    rw [lpNorm_one_resolventExpKernel, lpNorm_one_stdExpKernel,
      sqrt_two_div_pi_mul_sqrt_pi_div_two, one_mul]⟩
  have hH := hartleyTransform_congr_ae .H1 h0 0
  rw [example51Solution_def, hartley1_hartleyFourierConv integrable_resolventExpKernel
    integrable_stdExpKernel 0, hartleyTransform_resolventExpKernel,
    fourierTransform_stdExpKernel, hartleyTransform_zero] at hH; norm_num at hH
/-- $L_r$-norm estimate for `example51Solution` when $1 < p, q, r$ and
$1/p + 1/q = 1 + 1/r$. -/
theorem example51_lr_le {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    lpNorm r example51Solution ≤ (√Real.pi / 2) * (√2 / p) ^ (1 / p) * (2 / q) ^ (1 / q) :=
  (fredholm_solution_lr_le hp hq hr hpqr (memLp_resolventExpKernel hp.le)
    (memLp_stdExpKernel hq.le) EventuallyEq.rfl).trans_eq (norm_prod_resolvent_std hp.le hq.le)
/-- $L_\infty$-norm estimate for `example51Solution` when $1 < p, q$ and $1/p + 1/q = 1$. -/
theorem example51_linfty_le {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (hpq : 1 / p + 1 / q = 1) :
    (eLpNorm example51Solution ∞ volume).toReal ≤
      (√Real.pi / 2) * (√2 / p) ^ (1 / p) * (2 / q) ^ (1 / q) :=
  (fredholm_solution_linfty_le hp hq hpq (memLp_resolventExpKernel hp.le)
    (memLp_stdExpKernel hq.le) EventuallyEq.rfl).trans_eq (norm_prod_resolvent_std hp.le hq.le)
/-- Unique non-zero $L_1$ solution and $L_1$-norm estimate for Barbashin's equation with
$h = \xi = \sqrt{\pi/2}\,e^{-|x|}$. -/
theorem example52_unique_l1_solution (k : HartleyKind) :
    Integrable example52Solution volume ∧
      ((fun x : ℝ ↦ hartleyConv example52Solution stdExpKernel x -
        deriv (deriv (hartleyConv example52Solution stdExpKernel)) x) +
        hartleyConv example52Solution stdExpKernel =ᵐ[volume]
        hartleyConv stdExpKernel stdExpKernel) ∧
      (∀ f : ℝ → ℂ, Integrable f volume →
        (((fun x : ℝ ↦ hartleyConv f stdExpKernel x -
          deriv (deriv (hartleyConv f stdExpKernel)) x) +
          hartleyConv f stdExpKernel =ᵐ[volume]
          hartleyConv stdExpKernel stdExpKernel) ↔ f =ᵐ[volume] example52Solution)) ∧
      ¬ (example52Solution =ᵐ[volume] 0) ∧ lpNorm 1 example52Solution ≤ √(2 * Real.pi) := by
  obtain ⟨hne, hres⟩ := stdExp_resolvent_data k
  obtain ⟨hint, hsol, huniq, hl1⟩ :=
    (exists_unique_barbashin_l1 k integrable_stdExpKernel integrable_stdExpKernel hne).2
      resolventExpKernel integrable_resolventExpKernel hres
  exact ⟨hint, hsol, huniq, example51Solution_eq_example52Solution ▸
    example51_unique_l1_solution.2.2.2.1, hl1.trans_eq <| by
    rw [lpNorm_one_resolventExpKernel, lpNorm_one_stdExpKernel,
      sqrt_two_div_pi_mul_sqrt_pi_div_two, one_mul]⟩
/-- $L_r$-norm estimate for `example52Solution` when $1 < p, q, r$ and
$1/p + 1/q = 1 + 1/r$. -/
theorem example52_lr_le {p q r : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r)
    (hpqr : 1 / p + 1 / q = 1 + 1 / r) :
    lpNorm r example52Solution ≤ (√Real.pi / 2) * (√2 / p) ^ (1 / p) * (2 / q) ^ (1 / q) :=
  example51Solution_eq_example52Solution ▸ example51_lr_le hp hq hr hpqr

private theorem example52Solution_bounds (x : ℝ) :
    let g t := √(Real.pi / 2) * Real.exp (-|t|) - √Real.pi / 2 * Real.exp (-(√2 * |t|))
    example52Solution x = (g x : ℂ) ∧
      (√(Real.pi / 2) - √Real.pi / 2) * Real.exp (-|x|) ≤ g x ∧
      g x ≤ √(Real.pi / 2) - √Real.pi / 2 := by
  have hsq2 : (1 : ℝ) ≤ √2 := (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
  have hexp : Real.exp (-(√2 * |x|)) ≤ Real.exp (-|x|) :=
    Real.exp_le_exp.mpr (by nlinarith [abs_nonneg x])
  have hsub : 1 - Real.exp (-(√2 * |x|)) ≤ √2 * (1 - Real.exp (-|x|)) := by
    let F u := √2 * (1 - Real.exp (-u)) - (1 - Real.exp (-(√2 * u)))
    have hFd u : HasDerivAt F (√2 * (Real.exp (-u) - Real.exp (-(√2 * u)))) u :=
      (((by simpa using (((hasDerivAt_id u).neg.exp).const_sub 1).const_mul √2 :
          HasDerivAt (fun t ↦ √2 * (1 - Real.exp (-t))) (√2 * Real.exp (-u)) u).sub
        (by simpa [mul_comm] using ((((hasDerivAt_id u).const_mul √2).neg).exp).const_sub 1 :
          HasDerivAt (fun t ↦ 1 - Real.exp (-(√2 * t))) (√2 * Real.exp (-(√2 * u))) u
        )).congr_deriv (by ring))
    have hle := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ ↦ (hFd u).continuousAt.continuousWithinAt)
      (fun u _ ↦ (hFd u).differentiableAt.differentiableWithinAt) (fun u hu ↦ by
        rw [(hFd u).deriv]; have hu0 : 0 ≤ u := interior_subset hu
        exact mul_nonneg (by positivity) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith))))
      (le_rfl : (0 : ℝ) ∈ Ici 0) (abs_nonneg x) (abs_nonneg x)
    simp only [F, neg_zero, Real.exp_zero, sub_self, mul_zero] at hle; linarith
  have h2 : √Real.pi / 2 * (1 - Real.exp (-(√2 * |x|))) ≤
      √(Real.pi / 2) * (1 - Real.exp (-|x|)) :=
    (mul_le_mul_of_nonneg_left hsub (by positivity)).trans_eq <| by
      rw [Real.sqrt_div Real.pi_pos.le]; field_simp [(by positivity : (√2 : ℝ) ≠ 0)]
      rw [Real.sq_sqrt zero_le_two]
  exact ⟨by rw [example52Solution_eq_sub, Pi.sub_apply, stdExpKernel_apply,
      resolventExpKernel_apply, Complex.ofReal_sub],
    by nlinarith [Real.sqrt_nonneg Real.pi], by linarith⟩

/-- Explicit $L_p$-norm bound
$\|f\|_{L_p} \le \sqrt{2}\left(\frac{2\sqrt{2\pi}}{p(p+1)}\right)^{1/p}$ for
`example52Solution` and every $p > 1$. -/
theorem example52_lp_le {p : ℝ} (hp : 1 < p) :
    lpNorm p example52Solution ≤ √2 * (2 * √(2 * Real.pi) / (p * (p + 1))) ^ (1 / p) := by
  have hp0 := zero_lt_one.trans hp; let t : ℝ := p - 1; have ht := sub_pos.mpr hp
  let g x := √(Real.pi / 2) * Real.exp (-|x|) - √Real.pi / 2 * Real.exp (-(√2 * |x|))
  let M := √(Real.pi / 2) - √Real.pi / 2
  have hM_pos : 0 < M := by
    dsimp [M]; rw [Real.sqrt_div Real.pi_pos.le]
    linarith [div_lt_div_of_pos_left (Real.sqrt_pos.mpr Real.pi_pos)
      (by positivity : (0 : ℝ) < √2) ((Real.sqrt_lt' (by norm_num)).mpr (by norm_num) : √2 < 2)]
  have hg_nn x : 0 ≤ g x :=
    le_trans (mul_nonneg hM_pos.le (Real.exp_pos _).le) (example52Solution_bounds x).2.1
  have hmem : MemLp example52Solution (ENNReal.ofReal p) volume :=
    example52Solution_eq_sub ▸ (memLp_stdExpKernel hp.le).sub (memLp_resolventExpKernel hp.le)
  have hi1 : Integrable (fun x : ℝ ↦ √(Real.pi / 2) * Real.exp (-|x|)) volume := by
    simpa only [one_mul] using (TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul _
  have hi2 : Integrable (fun x : ℝ ↦ √Real.pi / 2 * Real.exp (-(√2 * |x|))) volume :=
    (TauCeti.integrable_exp_neg_mul_abs (by positivity)).const_mul _
  have hint_val : (∫ x : ℝ, g x) = √(Real.pi / 2) := by
    rw [show (∫ x, g x) = ∫ x, √(Real.pi / 2) * Real.exp (-|x|) -
        √Real.pi / 2 * Real.exp (-(√2 * |x|)) from rfl, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul,
      show (∫ x : ℝ, Real.exp (-|x|)) = 2 by
        simpa only [one_mul, div_one] using TauCeti.integral_exp_neg_mul_abs zero_lt_one,
      TauCeti.integral_exp_neg_mul_abs (by positivity), Real.sqrt_div Real.pi_pos.le]
    field_simp [(by positivity : (√2 : ℝ) ≠ 0)]; linarith [Real.sq_sqrt zero_le_two]
  have hlp_pow : lpNorm p example52Solution ^ p ≤ M ^ t * √(Real.pi / 2) := by
    rw [lpNorm_rpow_eq_integral_norm_rpow hp.le hmem, ← hint_val, ← integral_const_mul]
    refine integral_mono (by simpa [ENNReal.toReal_ofReal hp0.le] using
        hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top)
      ((hi1.sub hi2).const_mul _) fun x ↦ ?_; dsimp only
    rw [(example52Solution_bounds x).1, Complex.norm_real, Real.norm_of_nonneg (hg_nn x),
      show g x ^ p = g x ^ t * g x by
        rw [← Real.rpow_add_one' (hg_nn x) (by dsimp [t]; linarith : t + 1 ≠ 0)]; simp [t]]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (hg_nn x) (example52Solution_bounds x).2.2 ht.le) (hg_nn x)
  have hinv_gt_e : Real.exp 1 < √2 / M := by
    have hM_ratio : M / √2 < 3 / 10 := by
      dsimp [M]; rw [Real.sqrt_div Real.pi_pos.le,
        show (√Real.pi / √2 - √Real.pi / 2) / √2 = √Real.pi * (2 - √2) / 4 by
          field_simp [(by positivity : (√2 : ℝ) ≠ 0)]; rw [Real.sq_sqrt zero_le_two]; ring]
      have hsp : √Real.pi < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
      have hs2 : (7 / 5 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
      nlinarith [Real.sqrt_nonneg Real.pi]
    have h1 : (10 / 3 : ℝ) < √2 / M := by
      rw [div_lt_div_iff₀ (by norm_num) hM_pos]
      linarith [(div_lt_iff₀ (by positivity : (0 : ℝ) < √2)).mp hM_ratio]
    linarith [Real.exp_one_lt_d9]
  have hkey : M ^ t * (p * (p + 1)) ≤ 4 * √2 * √2 ^ t := by
    have hquad : 1 + t + t ^ 2 / 2 ≤ Real.exp t := by
      have h := Real.sum_le_exp_of_nonneg ht.le 3
      simp [Finset.sum_range_succ, Nat.factorial] at h; linarith
    have hexp_le : Real.exp t ≤ (√2 / M) ^ t := by
      rw [show Real.exp t = Real.exp 1 ^ t by rw [← Real.exp_mul, one_mul]]
      exact Real.rpow_le_rpow (Real.exp_pos 1).le hinv_gt_e.le ht.le
    have hsq2 : (1 : ℝ) ≤ √2 := (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
    have h1 : p * (p + 1) ≤ (4 * √2 * √2 ^ t) / M ^ t := by
      have h2 : p * (p + 1) ≤ 4 * √2 * (√2 / M) ^ t := by
        have : p * (p + 1) ≤ 4 * (1 + t + t ^ 2 / 2) := by dsimp [t]; nlinarith
        nlinarith [Real.exp_pos t]
      rwa [Real.div_rpow (by positivity) hM_pos.le, mul_div_assoc'] at h2
    rwa [le_div_iff₀ (Real.rpow_pos_of_pos hM_pos t), mul_comm] at h1
  have hpow_le : M ^ t * √(Real.pi / 2) ≤
      (√2 * (2 * √(2 * Real.pi) / (p * (p + 1))) ^ (1 / p)) ^ p := by
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hp0.ne', Real.rpow_one,
      show 2 * √(2 * Real.pi) = 4 * √(Real.pi / 2) by
        rw [Real.sqrt_mul zero_le_two, Real.sqrt_div Real.pi_pos.le]
        field_simp [(by positivity : (√2 : ℝ) ≠ 0)]; linarith [Real.sq_sqrt zero_le_two],
      mul_div_assoc', le_div_iff₀ (by positivity), show √2 ^ p = √2 * √2 ^ t by
        rw [show p = t + 1 by dsimp [t]; ring, Real.rpow_add (by positivity), Real.rpow_one]
        ring]
    nlinarith [Real.sqrt_nonneg (Real.pi / 2)]
  have := Real.rpow_le_rpow (Real.rpow_nonneg (lpNorm_nonneg p _) p) (hlp_pow.trans hpow_le)
    (by positivity : 0 ≤ 1 / p)
  rwa [← Real.rpow_mul (lpNorm_nonneg p _), ← Real.rpow_mul (by positivity),
    mul_one_div_cancel hp0.ne', Real.rpow_one, Real.rpow_one] at this

/-- Counterexample refuting the printed weighted Barbashin solution estimate with
$\|\varphi \xi\|_{L_p(\mathbb{R}, \rho)}$ on a genuine Barbashin solution at $p = 2$. -/
theorem counterexample_remark3_as_printed (k : HartleyKind) :
    ∃ (p : ℝ) (ρ : ℝ → ℝ) (h η φ ξ f : ℝ → ℂ),
      p = 2 ∧ Continuous ρ ∧ (∀ x, 0 < ρ x) ∧ Integrable ρ volume ∧
      Integrable h volume ∧ (∀ y, 1 + hartleyTransform k h y ≠ 0) ∧
      Integrable η volume ∧ (∀ y, hartleyTransform k η y =
        hartleyTransform k h y / (1 + hartleyTransform k h y)) ∧
      η = (fun x ↦ φ x * ρ x) ∧ Integrable φ (weightedMeasure ρ) ∧
      MemLp φ (ENNReal.ofReal p) (weightedMeasure ρ) ∧
      Integrable ξ volume ∧ MemLp ξ (ENNReal.ofReal p) volume ∧
      MemLp (fun x ↦ φ x * ξ x) (ENNReal.ofReal p) (weightedMeasure ρ) ∧
      f = hartleyConv η ξ ∧ ((fun x ↦ hartleyConv f stdExpKernel x -
        deriv (deriv (hartleyConv f stdExpKernel)) x) +
        hartleyConv f h =ᵐ[volume] hartleyConv h ξ) ∧
      (1 / Real.pi) * (√(2 * Real.pi)) ^ (1 / p) * (∫ x, ρ x) ^ (1 - 1 / p) *
        weightedLpNorm p ρ (fun x ↦ φ x * ξ x) * lpNorm p ξ < lpNorm p f := by
  let ρ x := Real.exp (-(√2 / 2 * |x|))
  let φ x : ℂ := ((√Real.pi / 2 * Real.exp (-(√2 / 2 * |x|)) : ℝ) : ℂ)
  let ξ x : ℂ := (1 / 100 : ℂ) * stdExpKernel x; let f := hartleyConv resolventExpKernel ξ
  have hρ_int : Integrable ρ volume := TauCeti.integrable_exp_neg_mul_abs (by positivity)
  have hρ_val : (∫ x : ℝ, ρ x) = 2 * √2 := by
    dsimp [ρ]; rw [TauCeti.integral_exp_neg_mul_abs (by positivity)]
    field_simp [(by positivity : (√2 : ℝ) ≠ 0)]; linarith [Real.sq_sqrt zero_le_two]
  have hη_eq : resolventExpKernel = fun x ↦ φ x * ρ x := funext fun x ↦ by
    dsimp [φ, ρ]; rw [resolventExpKernel_apply, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
    congr 3; ring
  have hφ_m {q : ℝ} (hq : 1 ≤ q) : MemLp φ (ENNReal.ofReal q) (weightedMeasure ρ) :=
    (exp_weighted_memLp_and_norm (c := √Real.pi / 2) (a := √2 / 2) (b := √2 / 2) (p := q)
      (by positivity) (by positivity) (by positivity) hq).1
  have hξ_eq : ξ = fun x ↦ (((1 / 100 * √(Real.pi / 2)) * Real.exp (-(1 * |x|)) : ℝ) : ℂ) :=
    funext fun x ↦ by dsimp [ξ]; rw [stdExpKernel_apply, one_mul]; push_cast; ring
  have hξ_int : Integrable ξ volume := integrable_stdExpKernel.const_mul _
  obtain ⟨hξ_l2, hξ_norm⟩ := exp_memLp_and_lpNorm (c := 1 / 100 * √(Real.pi / 2)) (a := 1)
    (p := 2) (by positivity) zero_lt_one one_le_two; rw [← hξ_eq] at hξ_l2 hξ_norm
  have hφξ_eq : (fun x ↦ φ x * ξ x) = fun x ↦ (((√Real.pi / 2 * (1 / 100 * √(Real.pi / 2))) *
      Real.exp (-((√2 / 2 + 1) * |x|)) : ℝ) : ℂ) := funext fun x ↦ by
    dsimp [φ, ξ]; rw [stdExpKernel_apply, show (1 / 100 : ℂ) = ((1 / 100 : ℝ) : ℂ) by
      push_cast; rfl, ← Complex.ofReal_mul, ← Complex.ofReal_mul]; congr 1
    rw [show √Real.pi / 2 * Real.exp (-(√2 / 2 * |x|)) * (1 / 100 * (√(Real.pi / 2) *
        Real.exp (-|x|))) = √Real.pi / 2 * (1 / 100 * √(Real.pi / 2)) *
        (Real.exp (-(√2 / 2 * |x|)) * Real.exp (-|x|)) by ring, ← Real.exp_add]; congr 2; ring
  obtain ⟨hφξ_l2, hφξ_norm⟩ := exp_weighted_memLp_and_norm
    (c := √Real.pi / 2 * (1 / 100 * √(Real.pi / 2))) (a := √2 / 2 + 1) (b := √2 / 2) (p := 2)
    (by positivity) (by positivity) (by positivity) one_le_two; rw [← hφξ_eq] at hφξ_l2 hφξ_norm
  obtain ⟨hne, hres⟩ := stdExp_resolvent_data k
  have hsol := ((exists_unique_barbashin_l1 k hξ_int integrable_stdExpKernel hne).2
    resolventExpKernel integrable_resolventExpKernel hres).2.1
  have hf_eq : f = fun x ↦ (1 / 100 : ℂ) * example52Solution x :=
    funext fun x ↦ hartleyConv_smul_right (1 / 100 : ℂ) resolventExpKernel stdExpKernel x
  have hf_l2 : MemLp f (ENNReal.ofReal 2) volume := by
    rw [hf_eq, example52Solution_eq_sub]
    exact ((memLp_stdExpKernel one_le_two).sub (memLp_resolventExpKernel one_le_two)).const_mul _
  refine ⟨2, ρ, stdExpKernel, resolventExpKernel, φ, ξ, f, rfl, by dsimp [ρ]; fun_prop,
    fun _ ↦ Real.exp_pos _, hρ_int, integrable_stdExpKernel, hne, integrable_resolventExpKernel,
    hres, hη_eq, memLp_one_iff_integrable.mp (by simpa using hφ_m le_rfl), hφ_m one_le_two,
    hξ_int, hξ_l2, hφξ_l2, rfl, hsol, ?_⟩
  have hs2_gt : (7 / 5 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hf_lb : 1 / 120000 ≤ lpNorm 2 f ^ (2 : ℝ) := by
    rw [lpNorm_rpow_eq_integral_norm_rpow one_le_two hf_l2]
    have hpt x : (√Real.pi / 600) ^ 2 * Real.exp (-(2 * |x|)) ≤ ‖f x‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two, hf_eq, norm_mul, (example52Solution_bounds x).1, Complex.norm_real]
      have hge := (example52Solution_bounds x).2.1
      have hcoeff : √Real.pi / 6 ≤ √(Real.pi / 2) - √Real.pi / 2 := by
        rw [Real.sqrt_div Real.pi_pos.le, show √Real.pi / √2 - √Real.pi / 2 =
          √Real.pi * ((2 - √2) / (2 * √2)) by field_simp [(by positivity : (√2 : ℝ) ≠ 0)],
          div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (by rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith) (Real.sqrt_nonneg _)
      rw [Real.norm_of_nonneg (le_trans (mul_nonneg (by linarith [Real.sqrt_nonneg Real.pi])
          (Real.exp_pos _).le) hge), show ‖(1 / 100 : ℂ)‖ = 1 / 100 by norm_num]
      have hsq := pow_le_pow_left₀ (by positivity) (show √Real.pi / 600 * Real.exp (-|x|) ≤
        (1 / 100) * (√(Real.pi / 2) * Real.exp (-|x|) - √Real.pi / 2 * Real.exp (-(√2 * |x|))) by
        nlinarith [Real.exp_pos (-|x|)]) 2
      rwa [mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * -|x| = -(2 * |x|) by push_cast; ring] at hsq
    calc (1 / 120000 : ℝ) ≤ (√Real.pi / 600) ^ 2 * (2 / 2) := by
          rw [div_pow, Real.sq_sqrt Real.pi_pos.le]; norm_num; linarith [Real.pi_gt_three]
      _ = ∫ x : ℝ, (√Real.pi / 600) ^ 2 * Real.exp (-(2 * |x|)) := by
          rw [integral_const_mul, TauCeti.integral_exp_neg_mul_abs zero_lt_two]
      _ ≤ ∫ x : ℝ, ‖f x‖ ^ (2 : ℝ) := integral_mono
          ((TauCeti.integrable_exp_neg_mul_abs zero_lt_two).const_mul _)
          (by simpa using hf_l2.integrable_norm_rpow (by norm_num) ENNReal.ofReal_ne_top) hpt
  have hrhs_ub : ((1 / Real.pi) * (√(2 * Real.pi)) ^ ((1 : ℝ) / 2) *
      (∫ x, ρ x) ^ (1 - (1 : ℝ) / 2) * weightedLpNorm 2 ρ (fun x ↦ φ x * ξ x) *
      lpNorm 2 ξ) ^ (2 : ℝ) < 1 / 120000 := by
    rw [hρ_val, hφξ_norm, hξ_norm, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.rpow_two]
    have hsq {u : ℝ} (hu : 0 ≤ u) : (u ^ ((1 : ℝ) / 2)) ^ 2 = u := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hu]; norm_num
    simp only [mul_pow, div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ Real.pi / 2)]
    rw [hsq (by positivity), hsq (by positivity), hsq (by positivity), hsq (by positivity),
      show 1 / Real.pi ^ 2 * √(2 * Real.pi) * (2 * √2) *
        (Real.pi / 2 ^ 2 * (1 / 100 ^ 2 * (Real.pi / 2)) * (2 / (2 * (√2 / 2 + 1) + √2 / 2))) *
        (1 / 100 ^ 2 * (Real.pi / 2) * (2 / (2 * 1))) = √(2 * Real.pi) * (2 * √2) *
        (2 / (2 * (√2 / 2 + 1) + √2 / 2)) * (Real.pi / 1600000000) by
        field_simp [(by positivity : Real.pi ≠ 0)]; ring]
    have hfrac : 2 / (2 * (√2 / 2 + 1) + √2 / 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; linarith
    have hs2p : √(2 * Real.pi) < 3 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
    have h1 : √(2 * Real.pi) * (2 * √2) < 9 := (mul_lt_mul' hs2p.le (by linarith : 2 * √2 < 3)
      (by positivity) (by norm_num)).trans_eq (by norm_num)
    have h2 := mul_lt_mul'' h1 hfrac (by positivity) (by positivity)
    nlinarith [Real.pi_pos, Real.pi_lt_four]
  exact not_le.mp fun hle ↦ not_lt_of_ge
    (Real.rpow_le_rpow (lpNorm_nonneg 2 f) hle zero_le_two) (hrhs_ub.trans_le hf_lb)

/-! ### 4. Cauchy-Type Example, Non-Smoothness of `stdExpKernel`, and Smooth $C^2$ Witness -/

/-- `stdExpKernel` is not $C^2(\mathbb{R})$ because it is not differentiable at $x = 0$. -/
theorem not_contDiff_two_stdExpKernel : ¬ ContDiff ℝ 2 stdExpKernel := fun hcd ↦ by
  have hd := (show DifferentiableAt ℝ (fun x : ℝ ↦ √(Real.pi / 2) * Real.exp (-|x|)) 0 by
    simpa only [Function.comp_def, Complex.reCLM_apply, stdExpKernel_apply, Complex.ofReal_re]
      using Complex.reCLM.differentiableAt.comp 0 ((contDiff_succ_iff_deriv.mp
        (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) stdExpKernel from hcd)).1 0)).hasDerivAt
  have hpos : HasDerivWithinAt (fun x : ℝ ↦ √(Real.pi / 2) * Real.exp (-|x|))
      (-√(Real.pi / 2)) (Ici 0) 0 :=
    (by simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).const_mul (√(Real.pi / 2)) :
      HasDerivAt (fun x : ℝ ↦ √(Real.pi / 2) * Real.exp (-x)) (-√(Real.pi / 2)) 0
      ).hasDerivWithinAt.congr (fun x hx ↦ by rw [abs_of_nonneg hx]) (by simp)
  have hneg : HasDerivWithinAt (fun x : ℝ ↦ √(Real.pi / 2) * Real.exp (-|x|))
      (√(Real.pi / 2)) (Iic 0) 0 :=
    (by simpa using (Real.hasDerivAt_exp 0).const_mul (√(Real.pi / 2)) :
      HasDerivAt (fun x : ℝ ↦ √(Real.pi / 2) * Real.exp x) (√(Real.pi / 2)) 0
      ).hasDerivWithinAt.congr (fun x hx ↦ by rw [abs_of_nonpos hx, neg_neg]) (by simp)
  have hd1 := (hpos.derivWithin (uniqueDiffWithinAt_Ici 0)).symm.trans
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0))
  have hd2 := (hneg.derivWithin (uniqueDiffWithinAt_Iic 0)).symm.trans
    (hd.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic 0))
  linarith [(by positivity : 0 < √(Real.pi / 2))]

/-- Explicit Cauchy-type IVP solution for $g = h = \sqrt{\pi/2}\,e^{-|x|}$. -/
noncomputable def example53Solution : ℝ → ℂ :=
  hartleyFourierConv (hartleyFourierConv stdExpKernel resolventExpKernel) stdExpKernel
/-- Unapplied unfolding equation for `example53Solution`. -/
theorem example53Solution_def : example53Solution =
    hartleyFourierConv (hartleyFourierConv stdExpKernel resolventExpKernel) stdExpKernel := by rfl
/-- Pointwise evaluation of `example53Solution`. -/
@[simp, grind =] theorem example53Solution_apply (x : ℝ) : example53Solution x =
    hartleyFourierConv (hartleyFourierConv stdExpKernel resolventExpKernel) stdExpKernel x := by
  rfl

/-- Unique non-zero solution and $L_1$-norm estimate for the Cauchy-type IVP with
$g = h = \sqrt{\pi/2}\,e^{-|x|}$. -/
theorem example53_unique_solution :
    IsCauchyTypeSolution stdExpKernel stdExpKernel example53Solution ∧
      (∀ f : ℝ → ℂ, IsCauchyTypeSolution stdExpKernel stdExpKernel f ↔ f = example53Solution) ∧
      example53Solution ≠ 0 ∧ lpNorm 1 example53Solution ≤ 2 * √(2 * Real.pi) := by
  have hcont : Continuous stdExpKernel := by rw [stdExpKernel_def]; fun_prop
  have hbdd : ∃ M : ℝ, ∀ x : ℝ, ‖stdExpKernel x‖ ≤ M := ⟨√(Real.pi / 2), fun x ↦ by
    rw [stdExpKernel_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg x)))⟩
  obtain ⟨hne, hres⟩ := stdExp_fourier_resolvent_data
  obtain ⟨hsol, huniq, hl1⟩ :=
    (existsUnique_cauchyTypeSolution_of_continuous integrable_stdExpKernel hcont
      integrable_stdExpKernel hbdd hne).2 resolventExpKernel integrable_resolventExpKernel hres
  refine ⟨hsol, huniq, fun h0 ↦ ?_, hl1.trans_eq <| by
    rw [lpNorm_one_stdExpKernel, lpNorm_one_resolventExpKernel]
    linear_combination (2 * √(2 * Real.pi)) * sqrt_two_div_pi_mul_sqrt_pi_div_two⟩
  have hH := congrArg (fun u ↦ hartleyTransform .H1 u 0) h0
  rw [example53Solution_def, hartley1_hartleyFourierConv
    (integrable_hartleyFourierConv integrable_stdExpKernel integrable_resolventExpKernel)
    integrable_stdExpKernel 0, hartley1_hartleyFourierConv integrable_stdExpKernel
    integrable_resolventExpKernel 0, hartleyTransform_stdExpKernel,
    fourierTransform_resolventExpKernel, fourierTransform_stdExpKernel,
    hartleyTransform_zero] at hH; norm_num at hH

/-- $L_s$-norm estimate for `example53Solution` when $1 < p, q, r, s$ and
$1/p + 1/q + 1/r = 2 + 1/s$. -/
theorem example53_ls_le {p q r s : ℝ} (hp : 1 < p) (hq : 1 < q) (hr : 1 < r) (hs : 1 < s)
    (hpqrs : 1 / p + 1 / q + 1 / r = 2 + 1 / s) :
    lpNorm s example53Solution ≤
      (√Real.pi / 2) * (2 / r) ^ (1 / r) * (2 / p) ^ (1 / p) * (√2 / q) ^ (1 / q) := by
  have h := cauchyTypeSolution_ls_le hp hq hr hs hpqrs
    (memLp_stdExpKernel hp.le) (memLp_resolventExpKernel hq.le)
  rw [lpNorm_stdExpKernel hp.le, lpNorm_resolventExpKernel hq.le] at h
  exact h.trans_eq <| by linear_combination ((√Real.pi / 2) * (2 / r) ^ (1 / r) *
    (2 / p) ^ (1 / p) * (√2 / q) ^ (1 / q)) * sqrt_two_div_pi_mul_sqrt_pi_div_two

/-- Smooth Gaussian witness $h(x) = e^{-x^2}$ in $C^2(\mathbb{R}) \cap L^1(\mathbb{R})$. -/
noncomputable def smoothGaussian (x : ℝ) : ℂ := Complex.exp (-(x : ℂ) ^ 2)
/-- Unapplied unfolding equation for `smoothGaussian`. -/
theorem smoothGaussian_def : smoothGaussian = fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2) := by rfl
/-- Pointwise evaluation of `smoothGaussian`. -/
@[simp, grind =] theorem smoothGaussian_apply (x : ℝ) :
    smoothGaussian x = Complex.exp (-(x : ℂ) ^ 2) := by rfl

private theorem integrable_poly_mul_smoothGaussian (n : ℕ) :
    Integrable (fun x : ℝ ↦ (x : ℂ) ^ n * smoothGaussian x) volume := by
  refine ((TauCeti.integrable_exp_neg_mul_abs zero_lt_one).const_mul
    ((n.factorial : ℝ) * Real.exp 1)).mono'
    (by rw [smoothGaussian_def]; fun_prop : Continuous fun x : ℝ ↦
      (x : ℂ) ^ n * smoothGaussian x).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [one_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, smoothGaussian_apply,
    Complex.norm_exp, show (-(x : ℂ) ^ 2).re = -x ^ 2 by simp [← Complex.ofReal_pow]]
  have h1 : |x| ^ n ≤ (n.factorial : ℝ) * Real.exp |x| := by
    have h := Real.pow_div_factorial_le_exp |x| (abs_nonneg x) n
    rwa [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos n)), mul_comm] at h
  have h2 : Real.exp |x| * Real.exp (-x ^ 2) ≤ Real.exp 1 * Real.exp (-|x|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (|x| - 1), sq_abs x])
  nlinarith [Real.exp_pos (-x ^ 2), Nat.cast_nonneg (α := ℝ) n.factorial]

/-- Smooth $C^2$ intended-domain witness satisfying every binder of
`existsUnique_cauchyTypeSolution` with $g = \sqrt{\pi/2}\,e^{-|x|}$ and yielding a unique
non-zero classical solution. -/
theorem smoothGaussian_cauchyType_witness :
    ContDiff ℝ 2 smoothGaussian ∧ Integrable smoothGaussian volume ∧
      Integrable (deriv smoothGaussian) volume ∧
      Integrable (deriv (deriv smoothGaussian)) volume ∧
      let f₀ := hartleyFourierConv (hartleyFourierConv smoothGaussian resolventExpKernel)
        stdExpKernel
      IsCauchyTypeSolution stdExpKernel smoothGaussian f₀ ∧
        (∀ f : ℝ → ℂ, IsCauchyTypeSolution stdExpKernel smoothGaussian f ↔ f = f₀) ∧
        f₀ ≠ 0 := by
  have hcd : ContDiff ℝ 2 smoothGaussian := by
    rw [smoothGaussian_def]
    exact Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.pow 2).neg)
  have hd1_at (x : ℝ) : HasDerivAt smoothGaussian ((-2 * (x : ℂ)) * smoothGaussian x) x := by
    have hi : HasDerivAt (fun t : ℝ ↦ -(t : ℂ) ^ 2) (-2 * (x : ℂ)) x := by
      simpa [mul_comm, pow_one] using ((Complex.ofRealCLM.hasDerivAt (x := x)).fun_pow 2).fun_neg
    simpa only [smoothGaussian_def, mul_comm] using hi.cexp
  have hd1 : deriv smoothGaussian = fun x : ℝ ↦ (-2 * (x : ℂ)) * smoothGaussian x :=
    funext fun x ↦ (hd1_at x).deriv
  have hd2 : deriv (deriv smoothGaussian) =
      fun x : ℝ ↦ (4 * (x : ℂ) ^ 2 - 2) * smoothGaussian x := funext fun x ↦ by
    rw [hd1]
    exact (((by simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-2 : ℂ) :
      HasDerivAt (fun t : ℝ ↦ -2 * (t : ℂ)) (-2 : ℂ) x).mul (hd1_at x)).congr_deriv
        (by ring)).deriv
  have h0 : Integrable smoothGaussian volume := by
    simpa only [pow_zero, one_mul] using integrable_poly_mul_smoothGaussian 0
  have h1 : Integrable (deriv smoothGaussian) volume := by
    rw [hd1]; simpa only [pow_one, mul_assoc] using
      (integrable_poly_mul_smoothGaussian 1).const_mul (-2 : ℂ)
  have h2 : Integrable (deriv (deriv smoothGaussian)) volume := by
    rw [hd2]; exact (((integrable_poly_mul_smoothGaussian 2).const_mul (4 : ℂ)).sub
      (h0.const_mul (2 : ℂ))).congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)
  obtain ⟨hne, hres⟩ := stdExp_fourier_resolvent_data
  obtain ⟨hsol, huniq, _⟩ :=
    (existsUnique_cauchyTypeSolution integrable_stdExpKernel hcd h0 h1 h2 hne).2
      resolventExpKernel integrable_resolventExpKernel hres
  refine ⟨hcd, h0, h1, h2, hsol, huniq, fun hzero ↦ ?_⟩
  have hH := congrArg (fun u ↦ hartleyTransform .H1 u 0) hzero
  rw [hartley1_hartleyFourierConv (integrable_hartleyFourierConv h0 integrable_resolventExpKernel)
    integrable_stdExpKernel 0, hartley1_hartleyFourierConv h0 integrable_resolventExpKernel 0,
    fourierTransform_resolventExpKernel, fourierTransform_stdExpKernel,
    hartleyTransform_zero] at hH
  simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    add_zero, div_one, mul_one] at hH
  have hH0 : hartleyTransform .H1 smoothGaussian 0 = 0 :=
    (mul_eq_zero.mp hH).resolve_right (by norm_num)
  have hint_real : Integrable (fun x : ℝ ↦ Real.exp (-x ^ 2)) volume := h0.norm.congr (.of_forall
    fun x ↦ by dsimp only; rw [smoothGaussian_apply, Complex.norm_exp,
      show (-(x : ℂ) ^ 2).re = -x ^ 2 by simp [← Complex.ofReal_pow]])
  have hpos_int : 0 < ∫ x : ℝ, Real.exp (-x ^ 2) :=
    (integral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ (Real.exp_pos _).le) hint_real).mpr
      (by rw [show Function.support (fun x : ℝ ↦ Real.exp (-x ^ 2)) = Set.univ from
        Set.eq_univ_iff_forall.mpr fun _ ↦ (Real.exp_pos _).ne']; simp)
  rw [hartleyTransform_apply, show (fun x : ℝ ↦ smoothGaussian x *
      (cas (HartleyKind.H1.sign * x * 0) : ℂ)) = fun x ↦ Complex.ofRealLI (Real.exp (-x ^ 2)) by
      ext x; rw [mul_zero, cas_zero, Complex.ofReal_one, mul_one, smoothGaussian_apply,
        Complex.ofRealLI_apply, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow],
    Complex.ofRealLI.integral_comp_comm, Complex.ofRealLI_apply] at hH0
  exact mul_ne_zero (div_ne_zero one_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)))
    (Complex.ofReal_ne_zero.mpr hpos_int.ne') hH0

end Papers.arxiv_2306_12378
