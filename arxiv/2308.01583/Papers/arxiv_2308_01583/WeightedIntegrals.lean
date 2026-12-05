module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyu Liu, Xinhua Xiong, "Values and
   recurrence relations for integrals of powers of arctan and logarithm and associated
   Euler-like sums", arXiv:2308.01583, https://arxiv.org/abs/2308.01583. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2308_01583/README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.LogRationalIntegral
public import Papers.arxiv_2308_01583.Defs

import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Weighted Arctan–Logarithmic Integrals for Section 2

Explicit evaluations of nine auxiliary unit-interval integrals involving $(\arctan x)^p$,
$(\log x)^q$, $x^m$, and $(1 + x^2)^{-1}$ appearing in Section 2 of Xiaoyu Liu and Xinhua Xiong,
*Values and recurrence relations for integrals of powers of arctan and logarithm and associated
Euler-like sums* (`1-6.05.tex`, `arXiv:2308.01583v1`, lines
246–479; public-domain dedication `CC0 1.0`):

* Moment-arctan integrals (`integral_pow_mul_arctan`, `integral_pow_mul_log_mul_arctan`,
  `integral_pow_mul_arctan_mul_log_sq`).
* Elementary and trigonometric $(1 + x^2)^{-1}$ weights (`integral_arctan_div_one_add_sq`,
  `integral_arctan_sq_div_one_add_sq`, `integral_mul_arctan_div_one_add_sq`,
  `integral_mul_arctan_sq_div_one_add_sq`, `integral_log_mul_arctan_div_one_add_sq`,
  `integral_log_mul_arctan_sq_div_one_add_sq`).

## Main declarations

- `Papers.arxiv_2308_01583.integral_pow_mul_arctan`,
  `Papers.arxiv_2308_01583.integral_mul_arctan_div_one_add_sq`,
  `Papers.arxiv_2308_01583.integral_arctan_div_one_add_sq`
- `Papers.arxiv_2308_01583.integral_mul_arctan_sq_div_one_add_sq`,
  `Papers.arxiv_2308_01583.integral_arctan_sq_div_one_add_sq`
- `Papers.arxiv_2308_01583.integral_pow_mul_log_mul_arctan`,
  `Papers.arxiv_2308_01583.integral_log_mul_arctan_div_one_add_sq`,
  `Papers.arxiv_2308_01583.integral_log_mul_arctan_sq_div_one_add_sq`
- `Papers.arxiv_2308_01583.integral_pow_mul_arctan_mul_log_sq`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2:
  - Line 246: `integral_pow_mul_arctan`.
  - Line 248: `integral_mul_arctan_div_one_add_sq`.
  - Line 249: `integral_arctan_div_one_add_sq`.
  - Line 284: `integral_mul_arctan_sq_div_one_add_sq`.
  - Line 285: `integral_arctan_sq_div_one_add_sq`.
  - Line 338: `integral_pow_mul_log_mul_arctan`.
  - Line 341: `integral_log_mul_arctan_div_one_add_sq`.
  - Line 376: `integral_log_mul_arctan_sq_div_one_add_sq`.
  - Line 476: `integral_pow_mul_arctan_mul_log_sq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open Complex (I)
open MultipleZeta (multiplePolylog)
open scoped Topology

/-! ### Shared Analytic Helpers -/

private lemma mem_Ioo_pi_div_two_of_mem_uIcc {θ : ℝ} (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 4)) :
    θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [uIcc_of_le (by positivity)] at hθ
  exact ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩

private lemma intervalIntegrable_pow_mul_log_pow_arctan_div (m q p r : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2) ^ r)
      volume 0 1 := by
  simpa [Nat.add_sub_cancel] using intervalIntegrable_paperI_integrand (m + p) p q r

private lemma intervalIntegrable_pow_mul_log_pow_arctan (m q p : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q * (Real.arctan x) ^ p) volume 0 1 := by
  simpa only [pow_zero, div_one] using intervalIntegrable_pow_mul_log_pow_arctan_div m q p 0

private lemma tendsto_pow_mul_log_pow_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) (r : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * (Real.log x) ^ r) (𝓝[>] 0) (𝓝 0) := by
  cases r with
  | zero =>
    have ht := (continuous_pow k (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    rw [zero_pow (by omega : k ≠ 0)] at ht; simpa only [pow_zero, mul_one] using ht
  | succ r =>
    have hlog := (_root_.tendsto_log_mul_rpow_nhdsGT_zero
      (by positivity : (0 : ℝ) < (k : ℝ) / ((r + 1 : ℕ) : ℝ))).pow (r + 1)
    rw [zero_pow (Nat.succ_ne_zero r)] at hlog
    refine hlog.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    rw [mul_pow, mul_comm, ← Real.rpow_natCast (x ^ ((k : ℝ) / ((r + 1 : ℕ) : ℝ))) (r + 1),
      ← Real.rpow_mul hx.le, div_mul_cancel₀ _ (by positivity : ((r + 1 : ℕ) : ℝ) ≠ 0),
      Real.rpow_natCast]

private lemma intervalIntegral_arctan_ibp (v v' : ℝ → ℝ)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (v' x) x)
    (hu'v : IntervalIntegrable (fun x ↦ (1 / (1 + x ^ 2)) * v x) volume 0 1)
    (huv' : IntervalIntegrable (fun x ↦ Real.arctan x * v' x) volume 0 1)
    (h0 : Tendsto (fun x ↦ Real.arctan x * v x) (𝓝[>] 0) (𝓝 0))
    {L : ℝ} (h1 : Tendsto v (𝓝[<] 1) (𝓝 L)) :
    ∫ x in (0 : ℝ)..1, Real.arctan x * v' x =
      Real.pi / 4 * L - ∫ x in (0 : ℝ)..1, (1 / (1 + x ^ 2)) * v x := by
  have h1' : Tendsto (fun x ↦ Real.arctan x * v x) (𝓝[<] 1) (𝓝 (Real.pi / 4 * L)) := by
    have ha := (Real.continuous_arctan.continuousAt (x := (1 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := Iio 1))
    rw [Real.arctan_one] at ha; exact ha.mul h1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ (Real.hasDerivAt_arctan x).mul (hv x hx)) (hu'v.add huv') h0 h1'
  rw [intervalIntegral.integral_add hu'v huv', sub_zero] at hftc; linarith

/-! ### Moment–Arctangent and Trigonometric Integrals (Lines 246–476) -/

/-- Moment-arctan integral:
$\int_0^1 x^m \arctan x\,dx = \frac{\pi + H_{(m - 2) / 4} - H_{m / 4}}{4 (1 + m)}$
for $m \in \mathbb{N}$. -/
theorem integral_pow_mul_arctan (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * Real.arctan x =
      (Real.pi + fracHarmonic (((m : ℝ) - 2) / 4) - fracHarmonic ((m : ℝ) / 4)) /
        (4 * (1 + (m : ℝ))) := by
  let v : ℝ → ℝ := fun x ↦ x ^ (m + 1) / ((m : ℝ) + 1)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (x ^ m) x := fun x _ ↦ by
    simpa [v, Nat.add_sub_cancel, mul_div_cancel_left₀ _ hm1] using
      (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
  have hu'v : IntervalIntegrable (fun x ↦ 1 / (1 + x ^ 2) * v x) volume 0 1 := by
    refine ((Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m + 1) 0).div_const
      ((m : ℝ) + 1)).congr fun x _ ↦ ?_
    dsimp only [v]; simp only [pow_zero, mul_one]; ring
  have huv' : IntervalIntegrable (fun x ↦ Real.arctan x * x ^ m) volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow_arctan m 0 1).congr fun x _ ↦ by
      simp only [pow_zero, mul_one, pow_one]; ring
  have h0 : Tendsto (fun x ↦ Real.arctan x * v x) (𝓝[>] 0) (𝓝 0) :=
    ((show ContinuousAt (fun x ↦ Real.arctan x * v x) 0 by
      dsimp only [v]; fun_prop (disch := exact hm1)).tendsto.mono_left nhdsWithin_le_nhds).trans_eq
      (by simp [v])
  have h1 : Tendsto v (𝓝[<] 1) (𝓝 (1 / ((m : ℝ) + 1))) :=
    ((show ContinuousAt v 1 by dsimp only [v]; fun_prop (disch := exact hm1)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp [v])
  have hibp := intervalIntegral_arctan_ibp v (fun x ↦ x ^ m) hv hu'v huv' h0 h1
  rw [show (∫ x in (0 : ℝ)..1, Real.arctan x * x ^ m) =
        ∫ x in (0 : ℝ)..1, x ^ m * Real.arctan x from
      intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _,
    show (∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) * v x) =
      (1 / ((m : ℝ) + 1)) * ∫ x in (0 : ℝ)..1, x ^ (m + 1) / (1 + x ^ 2) by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp [v]; ring,
    Real.integral_pow_div_one_add_sq (m + 1)] at hibp
  have hfh : fracHarmonic (((m : ℝ) - 2) / 4) - fracHarmonic ((m : ℝ) / 4) =
      Real.digamma (((m : ℝ) + 2) / 4) - Real.digamma (((m : ℝ) + 4) / 4) := by
    rw [fracHarmonic_sub_fracHarmonic]; ring_nf
  rw [hibp, add_sub_assoc, hfh, show ((m + 1 : ℕ) : ℝ) + 3 = (m : ℝ) + 4 by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 1 = (m : ℝ) + 2 by push_cast; ring]
  field_simp [hm1]; ring

/-- Elementary unit-interval evaluation
$\int_0^1 \frac{\arctan x}{1 + x^2}\,dx = \frac{\pi^2}{32}$. -/
theorem integral_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.arctan x / (1 + x ^ 2) = Real.pi ^ 2 / 32 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.arctan x / (1 + x ^ 2)) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 1 1
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 / 2 * (Real.arctan t) ^ 2) (Real.arctan x / (1 + x ^ 2)) x :=
    fun x _ ↦ by
      refine (((Real.hasDerivAt_arctan x).pow 2).const_mul (1 / 2)).congr_deriv ?_
      simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.arctan_one, Real.arctan_zero]
  ring

/-- Elementary unit-interval evaluation
$\int_0^1 \frac{(\arctan x)^2}{1 + x^2}\,dx = \frac{\pi^3}{192}$. -/
theorem integral_arctan_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, (Real.arctan x) ^ 2 / (1 + x ^ 2) = Real.pi ^ 3 / 192 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ (Real.arctan x) ^ 2 / (1 + x ^ 2)) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 2 1
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 / 3 * (Real.arctan t) ^ 3)
        ((Real.arctan x) ^ 2 / (1 + x ^ 2)) x := fun x _ ↦ by
    refine (((Real.hasDerivAt_arctan x).pow 3).const_mul (1 / 3)).congr_deriv ?_
    simp only [show 3 - 1 = 2 by rfl, Nat.cast_ofNat]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.arctan_one, Real.arctan_zero]
  ring

private lemma integral_arctan_pow_mul_div_one_add_sq_eq (p : ℕ) :
    ∫ x in (0 : ℝ)..1, x * (Real.arctan x) ^ p / (1 + x ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, θ ^ p * Real.tan θ := by
  have hcont : Continuous fun x : ℝ ↦ x * (Real.arctan x) ^ p / (1 + x ^ 2) := by
    fun_prop (disch := exact fun x ↦ by positivity)
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (fun θ hθ ↦ Real.hasDerivAt_tan_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc hθ))
    (fun θ hθ ↦ ContinuousAt.continuousWithinAt (by
      have hcos := (Real.cos_pos_of_mem_Ioo (mem_Ioo_pi_div_two_of_mem_uIcc hθ)).ne'
      fun_prop (disch := exact pow_ne_zero 2 hcos)))
    hcont
  rw [Real.tan_zero, Real.tan_pi_div_four] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun θ hθ ↦ ?_
  have hI := mem_Ioo_pi_div_two_of_mem_uIcc hθ
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
  rw [Function.comp_apply, Real.arctan_tan hI.1 hI.2, div_eq_mul_inv _ (1 + Real.tan θ ^ 2),
    Real.inv_one_add_tan_sq hcos, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

private lemma intervalIntegrable_pow_mul_log_two_mul_sin (p : ℕ) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ Real.pi) (hb0 : 0 ≤ b) (hb1 : b ≤ Real.pi) :
    IntervalIntegrable (fun θ : ℝ ↦ θ ^ p * Real.log (2 * Real.sin θ)) volume a b := by
  have habs : IntervalIntegrable (fun u : ℝ ↦ u ^ p * Real.log |2 * Real.sin u|) volume a b := by
    convert ((Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 p
      (2 * a) (2 * b)).comp_mul_left (c := (2 : ℝ))).const_mul ((2 : ℝ) ^ p)⁻¹ using 1
    · ext u; rw [mul_div_cancel_left₀ _ two_ne_zero, mul_pow, pow_one]
      field_simp [(by positivity : (2 : ℝ) ^ p ≠ 0)]
    · rw [mul_div_cancel_left₀ _ two_ne_zero]
    · rw [mul_div_cancel_left₀ _ two_ne_zero]
  refine habs.congr_ae
    ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun θ hθ ↦ ?_))
  have hm := uIcc_subset_Icc ⟨ha0, ha1⟩ ⟨hb0, hb1⟩ (uIoc_subset_uIcc hθ)
  dsimp only
  rw [abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi hm.1 hm.2))]

private lemma integral_log_pow_mul_arctan_pow_div_one_add_sq_eq (p : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.log x * (Real.arctan x) ^ p / (1 + x ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, θ ^ p * Real.log (Real.tan θ) := by
  have hint_tan : IntervalIntegrable (fun θ : ℝ ↦ θ ^ p * Real.log (Real.tan θ))
      volume 0 (Real.pi / 4) := by
    have hcos : IntervalIntegrable (fun θ : ℝ ↦ θ ^ p * Real.log (2 * Real.cos θ))
        volume 0 (Real.pi / 4) := ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      ((continuous_pow p).continuousOn.mul (ContinuousOn.log (by fun_prop) fun θ hθ ↦ by
        have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        have hcp : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hI
        positivity))
    have hsin := intervalIntegrable_pow_mul_log_two_mul_sin p le_rfl (by linarith [Real.pi_pos])
      (by positivity) (by linarith [Real.pi_pos]) (b := Real.pi / 4)
    refine (hsin.sub hcos).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall
      fun θ hθ ↦ ?_))
    rw [uIoc_of_le (by positivity)] at hθ
    have hsin_p : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
    have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have hcos_p : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo hI
    dsimp only [Pi.sub_apply]
    rw [Real.log_mul two_ne_zero hsin_p.ne', Real.log_mul two_ne_zero hcos_p.ne',
      Real.tan_eq_sin_div_cos, Real.log_div hsin_p.ne' hcos_p.ne']; ring
  let g : ℝ → ℝ := fun x ↦ Real.log x * (Real.arctan x) ^ p / (1 + x ^ 2)
  have htan_img : Real.tan '' Ioo (0 : ℝ) (Real.pi / 4) = Ioo 0 1 := by
    ext x; simp only [mem_image, mem_Ioo]; refine ⟨?_, ?_⟩
    · rintro ⟨θ, hθ, rfl⟩
      refine ⟨Real.tan_pos_of_pos_of_lt_pi_div_two hθ.1 (by linarith [hθ.2, Real.pi_pos]), ?_⟩
      rw [← Real.tan_pi_div_four]
      exact Real.strictMonoOn_tan
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hθ.2
    · rintro ⟨hx0, hx1⟩
      have ha_mem : Real.arctan x ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := Real.arctan_mem_Ioo x
      have hp_mem : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      refine ⟨Real.arctan x, ⟨Real.arctan_pos.mpr hx0, ?_⟩, Real.tan_arctan x⟩
      exact (Real.strictMonoOn_tan.lt_iff_lt ha_mem hp_mem).mp
        (by rw [Real.tan_arctan, Real.tan_pi_div_four]; exact hx1)
  have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun θ (hθ : θ ∈ Ioo (0 : ℝ) (Real.pi / 4)) ↦
      (Real.hasDerivAt_tan_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).hasDerivWithinAt)
    (fun θ₁ (hθ₁ : θ₁ ∈ Ioo (0 : ℝ) (Real.pi / 4)) θ₂ (hθ₂ : θ₂ ∈ Ioo (0 : ℝ) (Real.pi / 4)) h ↦
      Real.strictMonoOn_tan.injOn
        ⟨by linarith [hθ₁.1, Real.pi_pos], by linarith [hθ₁.2, Real.pi_pos]⟩
        ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2, Real.pi_pos]⟩ h) g
  rw [htan_img] at hcov
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4),
    integral_Ioc_eq_integral_Ioo, hcov]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
  dsimp only [g, smul_eq_mul]
  rw [Real.arctan_tan hI.1 hI.2, div_eq_mul_inv (Real.log (Real.tan θ) * θ ^ p),
    Real.inv_one_add_tan_sq hcos, abs_of_pos (by positivity)]
  field_simp [hcos]

/-- Closed form $\int_0^1 \frac{x \arctan x}{1 + x^2}\,dx = \frac{1}{8}(4G - \pi \log 2)$. -/
theorem integral_mul_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * Real.arctan x / (1 + x ^ 2) =
      1 / 8 * (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) := by
  have hsub := integral_arctan_pow_mul_div_one_add_sq_eq 1
  simp only [pow_one] at hsub
  have hint_log : IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.cos θ)) volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (ContinuousOn.log (by fun_prop) fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne')
  have hint_tan_only : IntervalIntegrable (fun θ : ℝ ↦ Real.tan θ) volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne')
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ hasDerivAt_id θ) (fun θ hθ ↦ by
      have hI := mem_Ioo_pi_div_two_of_mem_uIcc hθ
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
      refine (((Real.hasDerivAt_cos θ).log hcos).neg).congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, neg_div, neg_neg])
    intervalIntegrable_const hint_tan_only
  simp only [Pi.neg_apply, id_eq, one_mul, intervalIntegral.integral_neg, Real.cos_zero,
    Real.log_one, neg_zero, mul_zero, sub_zero, Real.cos_pi_div_four] at hibp
  have hlog_pi4 : Real.log (Real.sqrt 2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero, Real.log_sqrt zero_le_two]
    ring
  rw [hsub, hibp, hlog_pi4, integral_log_cos_zero_pi_div_four]; ring

private lemma hasDerivAt_polylog_two_exp_I_mul_im_linear (c d : ℝ) {t : ℝ}
    (ht : c * t + d ∈ Ioo (0 : ℝ) (2 * Real.pi)) : HasDerivAt
      (fun s : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * (c * s + d)))).im)
      (-c * Real.log (2 * Real.sin ((c * t + d) / 2))) t := by
  have hnorm : ‖1 - Complex.exp (I * ((c * t + d : ℝ) : ℂ))‖ =
      2 * Real.sin ((c * t + d) / 2) := by
    have hsin : 0 ≤ Real.sin ((c * t + d) / 2) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) (by linarith [ht.2])
    have hsq : ‖1 - Complex.exp (I * ((c * t + d : ℝ) : ℂ))‖ ^ 2 =
        (2 * Real.sin ((c * t + d) / 2)) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
        Complex.one_im, mul_comm I, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        zero_sub, show Real.cos (c * t + d) = 1 - 2 * Real.sin ((c * t + d) / 2) ^ 2 by
          have h := Real.cos_two_mul ((c * t + d) / 2)
          rw [show 2 * ((c * t + d) / 2) = c * t + d by ring] at h
          linarith [Real.sin_sq_add_cos_sq ((c * t + d) / 2)],
        show Real.sin (c * t + d) = 2 * Real.sin ((c * t + d) / 2) *
          Real.cos ((c * t + d) / 2) by
          simpa only [show 2 * ((c * t + d) / 2) = c * t + d by ring] using
            Real.sin_two_mul ((c * t + d) / 2)]
      nlinarith [Real.sin_sq_add_cos_sq ((c * t + d) / 2)]
    nlinarith [norm_nonneg (1 - Complex.exp (I * ((c * t + d : ℝ) : ℂ)))]
  have him : HasDerivAt (fun s : ℝ ↦ (multiplePolylog [2] (Complex.exp (I * s))).im)
      (-Real.log (2 * Real.sin ((c * t + d) / 2))) (c * t + d) := by
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (c * t + d)
      (MultipleZeta.hasDerivAt_multiplePolylog_two_exp_I_mul 0 ht)).congr_deriv ?_
    simp only [Complex.imCLM_apply, Nat.zero_add, pow_one, Nat.factorial_one, Nat.cast_one,
      div_one, Complex.I_mul_im, Complex.neg_re, Complex.log_re, hnorm]
  refine (him.comp t (((hasDerivAt_id t).const_mul c).add_const d)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only [Function.comp_apply]; push_cast; rfl)
    |>.congr_deriv (by ring)

private lemma hasDerivAt_polylog_succ_exp_I_mul_linear {k : ℕ} (hk : 2 ≤ k) (c d t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ multiplePolylog [k + 1] (Complex.exp (I * (c * s + d))))
      (c * I * multiplePolylog [k] (Complex.exp (I * (c * t + d)))) t := by
  have hd := MultipleZeta.hasDerivAt_multiplePolylog_exp_I_mul hk 0 (c * t + d)
  rw [List.replicate_zero] at hd
  refine (hd.scomp t (((hasDerivAt_id t).const_mul c).add_const d)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only [Function.comp_apply]; push_cast; rfl)
    |>.congr_deriv (by rw [Complex.real_smul]; push_cast; ring)

private lemma continuousOn_multiplePolylog_exp_I (k : ℕ) (hk : 2 ≤ k) (c d a b : ℝ) :
    ContinuousOn (fun t : ℝ ↦ multiplePolylog [k] (Complex.exp (I * (c * t + d)))) (Icc a b) :=
  (MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one hk 0).comp
    (by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (I * (c * t + d))).continuousOn fun t _ ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, show I * ((c : ℂ) * (t : ℂ) + (d : ℂ)) =
        (((c * t + d : ℝ) : ℂ) * I) by push_cast; ring, Complex.norm_exp_ofReal_mul_I]

/-- Closed form $\int_0^1 \frac{x (\arctan x)^2}{1 + x^2}\,dx =
\frac{1}{64}(16 G \pi - \pi^2 \log 4 - 21\,\mathrm{Re}\,\zeta(3))$. -/
theorem integral_mul_arctan_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * (Real.arctan x) ^ 2 / (1 + x ^ 2) =
      1 / 64 * (16 * DirichletBeta.catalanConstant * Real.pi - Real.pi ^ 2 * Real.log 4 -
        21 * (riemannZeta 3).re) := by
  have hsub := integral_arctan_pow_mul_div_one_add_sq_eq 2
  have hint_tan_only : IntervalIntegrable (fun θ : ℝ ↦ Real.tan θ) volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne')
  have hint_pow1 :
      IntervalIntegrable (fun θ : ℝ ↦ (2 : ℕ) * θ ^ (2 - 1)) volume 0 (Real.pi / 4) :=
    (continuousOn_const.mul (continuousOn_id.pow (2 - 1))).intervalIntegrable_of_Icc
      (by positivity)
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ hasDerivAt_pow 2 θ) (fun θ hθ ↦ by
      have hI := mem_Ioo_pi_div_two_of_mem_uIcc hθ
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
      refine (((Real.hasDerivAt_cos θ).log hcos).neg).congr_deriv ?_
      rw [Real.tan_eq_sin_div_cos, neg_div, neg_neg])
    hint_pow1 hint_tan_only
  simp only [Pi.neg_apply, Nat.cast_ofNat, show 2 - 1 = 1 by rfl, pow_one,
    zero_pow two_ne_zero, Real.cos_zero, Real.log_one, neg_zero, zero_mul, sub_zero,
    Real.cos_pi_div_four] at hibp
  have hint_2cos : IntervalIntegrable (fun θ : ℝ ↦ θ * Real.log (2 * Real.cos θ))
      volume 0 (Real.pi / 4) := ContinuousOn.intervalIntegrable_of_Icc (by positivity)
    (continuousOn_id.mul (ContinuousOn.log (by fun_prop) fun θ hθ ↦ by
      have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hcp := Real.cos_pos_of_mem_Ioo hI
      positivity))
  let H : ℝ → ℝ := fun θ ↦ θ * (multiplePolylog [2] (Complex.exp (I * (2 * θ + Real.pi)))).im +
    1 / 2 * (multiplePolylog [3] (Complex.exp (I * (2 * θ + Real.pi)))).re
  have hH_cont : ContinuousOn H (Icc 0 (Real.pi / 4)) :=
    (continuousOn_id.mul (Complex.continuous_im.continuousOn.comp
      (continuousOn_multiplePolylog_exp_I 2 le_rfl 2 Real.pi 0 (Real.pi / 4))
      fun _ _ ↦ mem_univ _)).add (continuousOn_const.mul
      (Complex.continuous_re.continuousOn.comp
        (continuousOn_multiplePolylog_exp_I 3 (by decide) 2 Real.pi 0 (Real.pi / 4))
        fun _ _ ↦ mem_univ _))
  have hH_deriv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 4),
      HasDerivAt H (-2 * (θ * Real.log (2 * Real.cos θ))) θ := fun θ hθ ↦ by
    have h2 := hasDerivAt_polylog_two_exp_I_mul_im_linear 2 Real.pi (t := θ)
      ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
    have h3 : HasDerivAt (fun t : ℝ ↦
        (multiplePolylog [3] (Complex.exp (I * (2 * t + Real.pi)))).re)
        (-2 * (multiplePolylog [2] (Complex.exp (I * (2 * θ + Real.pi)))).im) θ :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_polylog_succ_exp_I_mul_linear le_rfl 2 Real.pi θ)).congr_deriv
        (by simp [Complex.reCLM_apply, Complex.mul_re])
    refine (((hasDerivAt_id θ).mul h2).add (h3.const_mul (1 / 2))).congr_deriv ?_
    simp only [id_eq, one_mul, show (2 * θ + Real.pi) / 2 = θ + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two]
    push_cast; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hH_cont
    hH_deriv (hint_2cos.const_mul (-2))
  rw [intervalIntegral.integral_const_mul] at hftc
  have hH0 : H 0 = -3 / 8 * (riemannZeta 3).re := by
    dsimp only [H]; rw [zero_mul, zero_add, Complex.ofReal_zero, mul_zero, zero_add, mul_comm I,
      Complex.exp_pi_mul_I, MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 (by simp),
      show ((1 + 2 : ℕ) : ℤ) = 3 by rfl, re_tauCeti_polylog_three_neg_one]; ring
  have hHpi4 : H (Real.pi / 4) = -Real.pi / 4 * DirichletBeta.catalanConstant -
      3 / 64 * (riemannZeta 3).re := by
    dsimp only [H]
    have hexp : Complex.exp (I * (2 * ((Real.pi / 4 : ℝ) : ℂ) + (Real.pi : ℂ))) =
        starRingEnd ℂ I := by
      rw [show 2 * ((Real.pi / 4 : ℝ) : ℂ) + (Real.pi : ℂ) = ((Real.pi / 2 + Real.pi : ℝ) : ℂ) by
          push_cast; ring, mul_comm I, Complex.exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
        Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
    rw [hexp, MultipleZeta.multiplePolylog_conj, MultipleZeta.multiplePolylog_conj,
      Complex.conj_im, Complex.conj_re,
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 (by simp),
      MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 (by simp),
      show ((0 + 2 : ℕ) : ℤ) = 2 by rfl, show ((1 + 2 : ℕ) : ℤ) = 3 by rfl,
      ← DirichletBeta.catalanConstant_eq_polylog_two_I_im, re_tauCeti_polylog_three_I]; ring
  rw [hHpi4, hH0] at hftc
  have h_cos : ∫ θ in (0 : ℝ)..Real.pi / 4, θ * Real.log (Real.cos θ) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, (θ * Real.log (2 * Real.cos θ) - Real.log 2 * θ) :=
    intervalIntegral.integral_congr fun θ hθ ↦ by
      rw [uIcc_of_le (by positivity)] at hθ
      have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      have hcp := Real.cos_pos_of_mem_Ioo hI
      rw [Real.log_mul two_ne_zero hcp.ne']; ring
  have hlcos_eq : ∫ θ in (0 : ℝ)..Real.pi / 4, 2 * θ * -Real.log (Real.cos θ) =
      -2 * ∫ θ in (0 : ℝ)..Real.pi / 4, θ * Real.log (Real.cos θ) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hlog_pi4 : Real.log (Real.sqrt 2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero, Real.log_sqrt zero_le_two]
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have hint_log2_mul : IntervalIntegrable (fun θ : ℝ ↦ Real.log 2 * θ) volume 0 (Real.pi / 4) :=
    (continuousOn_const.mul continuousOn_id).intervalIntegrable_of_Icc (by positivity)
  rw [hlcos_eq, h_cos, intervalIntegral.integral_sub hint_2cos hint_log2_mul,
    intervalIntegral.integral_const_mul, _root_.integral_id, hlog_pi4] at hibp
  have hint_2cos_val : ∫ θ in (0 : ℝ)..Real.pi / 4, θ * Real.log (2 * Real.cos θ) =
      -((-Real.pi / 4 * DirichletBeta.catalanConstant - 3 / 64 * (riemannZeta 3).re) -
        -3 / 8 * (riemannZeta 3).re) / 2 := by
    linarith [hftc]
  rw [hsub, hibp, hint_2cos_val, hlog4]; ring

/-- Digamma–trigamma moment integral:
$\int_0^1 x^m \log x \arctan x\,dx = \frac{1}{16(1+m)^2}\bigl[-4\pi + 4\psi^{(0)}(\frac{4+m}{4}) -
4\psi^{(0)}(\frac{2+m}{4}) - (1+m)\psi^{(1)}(\frac{4+m}{4}) +
(1+m)\psi^{(1)}(\frac{2+m}{4})\bigr]$. -/
theorem integral_pow_mul_log_mul_arctan (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * Real.log x * Real.arctan x =
      1 / (16 * (1 + (m : ℝ)) ^ 2) *
        (-4 * Real.pi + 4 * Real.polygamma 0 ((4 + (m : ℝ)) / 4) -
          4 * Real.polygamma 0 ((2 + (m : ℝ)) / 4) -
          (1 + (m : ℝ)) * Real.polygamma 1 ((4 + (m : ℝ)) / 4) +
          (1 + (m : ℝ)) * Real.polygamma 1 ((2 + (m : ℝ)) / 4)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  let v : ℝ → ℝ := fun x ↦
    x ^ (m + 1) * Real.log x / ((m : ℝ) + 1) - x ^ (m + 1) / ((m : ℝ) + 1) ^ 2
  have hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (x ^ m * Real.log x) x := fun x hx ↦ by
    refine ((((hasDerivAt_pow (m + 1) x).mul (Real.hasDerivAt_log hx.1.ne')).div_const
      ((m : ℝ) + 1)).sub ((hasDerivAt_pow (m + 1) x).div_const (((m : ℝ) + 1) ^ 2))).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ x m]
    field_simp [hx.1.ne', hm1]; ring
  have hu'v_eq : ∀ x : ℝ, 1 / (1 + x ^ 2) * v x =
      1 / ((m : ℝ) + 1) * (x ^ (m + 1) * Real.log x / (1 + x ^ 2)) -
        1 / ((m : ℝ) + 1) ^ 2 * (x ^ (m + 1) / (1 + x ^ 2)) := fun x ↦ by
    dsimp only [v]; ring
  have hint_m1_0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (m + 1) / (1 + x ^ 2)) volume 0 1 :=
    (Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m + 1) 0).congr fun _ _ ↦ by
      simp only [pow_zero, mul_one]
  have hint_m1_1 :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (m + 1) * Real.log x / (1 + x ^ 2)) volume 0 1 :=
    (Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m + 1) 1).congr fun _ _ ↦ by
      simp only [pow_one]
  have hu'v : IntervalIntegrable (fun x ↦ 1 / (1 + x ^ 2) * v x) volume 0 1 := by
    rw [show (fun x ↦ 1 / (1 + x ^ 2) * v x) = _ from funext hu'v_eq]
    exact (hint_m1_1.const_mul (1 / ((m : ℝ) + 1))).sub
      (hint_m1_0.const_mul (1 / ((m : ℝ) + 1) ^ 2))
  have huv' : IntervalIntegrable (fun x ↦ Real.arctan x * (x ^ m * Real.log x)) volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow_arctan m 1 1).congr fun _ _ ↦ by ring
  have h0 : Tendsto (fun x ↦ Real.arctan x * v x) (𝓝[>] 0) (𝓝 0) := by
    have hlog : Tendsto (fun x : ℝ ↦ x ^ (m + 1) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_pow_mul_log_pow_nhdsGT_zero (Nat.succ_pos m) 1
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (m + 1) (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 (zero_pow (Nat.succ_ne_zero m)))
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 0) := by
      have hsub := (hlog.div_const ((m : ℝ) + 1)).sub (hpow.div_const (((m : ℝ) + 1) ^ 2))
      rw [zero_div, zero_div, sub_zero] at hsub; exact hsub
    have ha0 : Tendsto Real.arctan (𝓝[>] 0) (𝓝 0) :=
      (Real.continuous_arctan.continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 Real.arctan_zero)
    simpa using ha0.mul hv0
  have h1 : Tendsto v (𝓝[<] 1) (𝓝 (-1 / ((m : ℝ) + 1) ^ 2)) :=
    ((show ContinuousAt v 1 by dsimp only [v]; fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp [v]; ring)
  have hibp := intervalIntegral_arctan_ibp v (fun x ↦ x ^ m * Real.log x) hv hu'v huv' h0 h1
  rw [show (∫ x in (0 : ℝ)..1, Real.arctan x * (x ^ m * Real.log x)) =
      ∫ x in (0 : ℝ)..1, x ^ m * Real.log x * Real.arctan x from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
    show (∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) * v x) =
      1 / ((m : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ (m + 1) * Real.log x / (1 + x ^ 2)) -
        1 / ((m : ℝ) + 1) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ (m + 1) / (1 + x ^ 2)) by
      rw [show (fun x ↦ 1 / (1 + x ^ 2) * v x) = _ from funext hu'v_eq,
        intervalIntegral.integral_sub (hint_m1_1.const_mul (1 / ((m : ℝ) + 1)))
          (hint_m1_0.const_mul (1 / ((m : ℝ) + 1) ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]] at hibp
  have hi1 := Real.integral_pow_mul_log_pow_div_one_add_sq (m + 1) (r := 1) le_rfl
  have hi0 := Real.integral_pow_div_one_add_sq (m + 1)
  simp only [pow_one, Nat.cast_add, Nat.cast_one, ← Real.polygamma_zero] at hi1 hi0
  rw [hibp, hi1, hi0, show ((m : ℝ) + 1 + 3) / 4 = (4 + (m : ℝ)) / 4 by ring,
    show ((m : ℝ) + 1 + 1) / 4 = (2 + (m : ℝ)) / 4 by ring]
  field_simp [hm1]; ring

/-- Closed form $\int_0^1 \frac{\log x \arctan x}{1 + x^2}\,dx =
\frac{1}{16}(-4G\pi + 7\,\mathrm{Re}\,\zeta(3))$. -/
theorem integral_log_mul_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.log x * Real.arctan x / (1 + x ^ 2) =
      1 / 16 * (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re) := by
  have h := integral_log_pow_mul_arctan_pow_div_one_add_sq_eq 1
  simp only [pow_one] at h
  rw [h, integral_mul_log_tan_zero_pi_div_four]; ring

/-- Closed form $\int_0^1 \frac{\log x (\arctan x)^2}{1 + x^2}\,dx =
-\frac{G\pi^2}{16} + \frac{\beta(4)}{2}$. -/
theorem integral_log_mul_arctan_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.log x * (Real.arctan x) ^ 2 / (1 + x ^ 2) =
      -DirichletBeta.catalanConstant * Real.pi ^ 2 / 16 +
        (DirichletBeta.dirichletBeta 4).re / 2 := by
  rw [integral_log_pow_mul_arctan_pow_div_one_add_sq_eq 2,
    integral_sq_mul_log_tan_zero_pi_div_four]

/-- Digamma–trigamma–tetragamma moment integral:
$\int_0^1 x^m \arctan x (\log x)^2\,dx = \frac{1}{64(1+m)^3}\bigl[32\pi -
32\psi^{(0)}(\frac{m+4}{4}) + 32\psi^{(0)}(\frac{2+m}{4}) +
8(1+m)\psi^{(1)}(\frac{m+4}{4}) - 8(1+m)\psi^{(1)}(\frac{2+m}{4}) -
(1+m)^2\psi^{(2)}(\frac{m+4}{4}) + (1+m)^2\psi^{(2)}(\frac{2+m}{4})\bigr]$. -/
theorem integral_pow_mul_arctan_mul_log_sq (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * Real.arctan x * (Real.log x) ^ 2 =
      1 / (64 * (1 + (m : ℝ)) ^ 3) *
        (32 * Real.pi - 32 * Real.polygamma 0 (((m : ℝ) + 4) / 4) +
          32 * Real.polygamma 0 ((2 + (m : ℝ)) / 4) +
          8 * (1 + (m : ℝ)) * Real.polygamma 1 (((m : ℝ) + 4) / 4) -
          8 * (1 + (m : ℝ)) * Real.polygamma 1 ((2 + (m : ℝ)) / 4) -
          (1 + (m : ℝ)) ^ 2 * Real.polygamma 2 (((m : ℝ) + 4) / 4) +
          (1 + (m : ℝ)) ^ 2 * Real.polygamma 2 ((2 + (m : ℝ)) / 4)) := by
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  let v : ℝ → ℝ := fun x ↦
    x ^ (m + 1) * (Real.log x) ^ 2 / ((m : ℝ) + 1) -
      2 * x ^ (m + 1) * Real.log x / ((m : ℝ) + 1) ^ 2 +
      2 * x ^ (m + 1) / ((m : ℝ) + 1) ^ 3
  have hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (x ^ m * (Real.log x) ^ 2) x := fun x hx ↦ by
    have hd1 := ((hasDerivAt_pow (m + 1) x).mul ((Real.hasDerivAt_log hx.1.ne').pow 2)).div_const
      ((m : ℝ) + 1)
    have hd2 := (((hasDerivAt_pow (m + 1) x).const_mul 2).mul
      (Real.hasDerivAt_log hx.1.ne')).div_const (((m : ℝ) + 1) ^ 2)
    have hd3 := ((hasDerivAt_pow (m + 1) x).const_mul 2).div_const (((m : ℝ) + 1) ^ 3)
    refine ((hd1.sub hd2).add hd3).congr_deriv ?_
    simp only [Pi.pow_apply, Nat.add_sub_cancel, show 2 - 1 = 1 by rfl, pow_one, Nat.cast_add,
      Nat.cast_one, Nat.cast_ofNat, pow_succ x m]
    field_simp [hx.1.ne', hm1]; ring
  have hu'v_eq : ∀ x : ℝ, 1 / (1 + x ^ 2) * v x =
      1 / ((m : ℝ) + 1) * (x ^ (m + 1) * (Real.log x) ^ 2 / (1 + x ^ 2)) -
        2 / ((m : ℝ) + 1) ^ 2 * (x ^ (m + 1) * Real.log x / (1 + x ^ 2)) +
        2 / ((m : ℝ) + 1) ^ 3 * (x ^ (m + 1) / (1 + x ^ 2)) := fun x ↦ by
    dsimp only [v]; ring
  have hint_m1_0 : IntervalIntegrable (fun x : ℝ ↦ x ^ (m + 1) / (1 + x ^ 2)) volume 0 1 :=
    (Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m + 1) 0).congr fun _ _ ↦ by
      simp only [pow_zero, mul_one]
  have hint_m1_1 :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (m + 1) * Real.log x / (1 + x ^ 2)) volume 0 1 :=
    (Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m + 1) 1).congr fun _ _ ↦ by
      simp only [pow_one]
  have hint_m1_2 := Real.intervalIntegrable_pow_mul_log_pow_div_one_add_sq (m + 1) 2
  have hu'v : IntervalIntegrable (fun x ↦ 1 / (1 + x ^ 2) * v x) volume 0 1 := by
    rw [show (fun x ↦ 1 / (1 + x ^ 2) * v x) = _ from funext hu'v_eq]
    exact ((hint_m1_2.const_mul (1 / ((m : ℝ) + 1))).sub
      (hint_m1_1.const_mul (2 / ((m : ℝ) + 1) ^ 2))).add
      (hint_m1_0.const_mul (2 / ((m : ℝ) + 1) ^ 3))
  have huv' : IntervalIntegrable (fun x ↦ Real.arctan x * (x ^ m * (Real.log x) ^ 2))
      volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow_arctan m 2 1).congr fun _ _ ↦ by ring
  have h0 : Tendsto (fun x ↦ Real.arctan x * v x) (𝓝[>] 0) (𝓝 0) := by
    have hlog2 := tendsto_pow_mul_log_pow_nhdsGT_zero (Nat.succ_pos m) 2
    have hlog1 : Tendsto (fun x : ℝ ↦ x ^ (m + 1) * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      simpa using tendsto_pow_mul_log_pow_nhdsGT_zero (Nat.succ_pos m) 1
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (m + 1) (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 (zero_pow (Nat.succ_ne_zero m)))
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 0) := by
      have h1' := (hlog2.div_const ((m : ℝ) + 1)).sub ((hlog1.const_mul 2).div_const
        (((m : ℝ) + 1) ^ 2))
      have h2' := h1'.add ((hpow.const_mul 2).div_const (((m : ℝ) + 1) ^ 3))
      rw [zero_div, mul_zero, zero_div, sub_zero, zero_div, add_zero] at h2'
      exact h2'.congr fun _ ↦ by dsimp only [v]; rw [pow_succ']; ring
    have ha0 : Tendsto Real.arctan (𝓝[>] 0) (𝓝 0) :=
      (Real.continuous_arctan.continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 Real.arctan_zero)
    simpa using ha0.mul hv0
  have h1 : Tendsto v (𝓝[<] 1) (𝓝 (2 / ((m : ℝ) + 1) ^ 3)) :=
    ((show ContinuousAt v 1 by dsimp only [v]; fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by simp [v])
  have hibp := intervalIntegral_arctan_ibp v (fun x ↦ x ^ m * (Real.log x) ^ 2) hv hu'v huv' h0 h1
  rw [show (∫ x in (0 : ℝ)..1, Real.arctan x * (x ^ m * (Real.log x) ^ 2)) =
      ∫ x in (0 : ℝ)..1, x ^ m * Real.arctan x * (Real.log x) ^ 2 from
      intervalIntegral.integral_congr fun _ _ ↦ by ring,
    show (∫ x in (0 : ℝ)..1, 1 / (1 + x ^ 2) * v x) =
      1 / ((m : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ (m + 1) * (Real.log x) ^ 2 / (1 + x ^ 2)) -
        2 / ((m : ℝ) + 1) ^ 2 * (∫ x in (0 : ℝ)..1, x ^ (m + 1) * Real.log x / (1 + x ^ 2)) +
        2 / ((m : ℝ) + 1) ^ 3 * (∫ x in (0 : ℝ)..1, x ^ (m + 1) / (1 + x ^ 2)) by
      rw [show (fun x ↦ 1 / (1 + x ^ 2) * v x) = _ from funext hu'v_eq,
        intervalIntegral.integral_add
          ((hint_m1_2.const_mul (1 / ((m : ℝ) + 1))).sub
            (hint_m1_1.const_mul (2 / ((m : ℝ) + 1) ^ 2)))
          (hint_m1_0.const_mul (2 / ((m : ℝ) + 1) ^ 3)),
        intervalIntegral.integral_sub (hint_m1_2.const_mul (1 / ((m : ℝ) + 1)))
          (hint_m1_1.const_mul (2 / ((m : ℝ) + 1) ^ 2)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]] at hibp
  have hi2 := Real.integral_pow_mul_log_pow_div_one_add_sq (m + 1) (r := 2) (by decide)
  have hi1 := Real.integral_pow_mul_log_pow_div_one_add_sq (m + 1) (r := 1) le_rfl
  have hi0 := Real.integral_pow_div_one_add_sq (m + 1)
  simp only [pow_one, Nat.cast_add, Nat.cast_one, ← Real.polygamma_zero] at hi2 hi1 hi0
  rw [hibp, hi2, hi1, hi0, show ((m : ℝ) + 1 + 3) / 4 = ((m : ℝ) + 4) / 4 by ring,
    show ((m : ℝ) + 1 + 1) / 4 = (2 + (m : ℝ)) / 4 by ring]
  field_simp [hm1]; ring

end Papers.arxiv_2308_01583
