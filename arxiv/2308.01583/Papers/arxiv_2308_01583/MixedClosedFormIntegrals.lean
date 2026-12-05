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
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_01583.Defs

import PaperLib.Analysis.SpecialFunctions.LogSine
import PaperLib.Analysis.SpecialFunctions.LogSineGenerating
import PaperLib.NumberTheory.MultipleZeta.MultiplePolylog
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2308_01583.ClosedFormIntegrals
import Papers.arxiv_2308_01583.LogIntegrals
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Mixed Arctan–Logarithmic Closed-Form Evaluations (`PTH2`, `PTH4`, `PTH5`) in Section 2

Formalization of Lemmas `\label{PTH2}`, and `\label{PTH5}` from Section 2 of
Xiaoyu Liu and Xinhua Xiong, *Values and recurrence relations for integrals of powers of arctan and
logarithm and associated Euler-like sums* (`1-6.05.tex`,
`arXiv:2308.01583v1`, lines 254–379; public-domain dedication `CC0 1.0`):

* Lemma `\label{PTH2}` (lines 254–269): closed forms `lemma_PTH2_even` (`\eqref{EQPTH2.1}`) and
  `lemma_PTH2_odd` (`\eqref{EQPTH2.2}`) for $I(2k+3, 3, 0, 0)$ and $I(2k+4, 3, 0, 0)$, together with
  their explicit integral forms `integral_pow_two_mul_mul_arctan_cube` and
  `integral_pow_two_mul_add_one_mul_arctan_cube`.
* Lemma `\label{PTH4}` (lines 291–320): closed forms `lemma_PTH4_even` (`\eqref{EQPTH4.1}`) and
  `lemma_PTH4_odd` (`\eqref{EQPTH4.2}`) for $I(2k+2, 2, 1, 0)$ and $I(2k+3, 2, 1, 0)$, together with
  their explicit integral forms `integral_pow_two_mul_mul_arctan_sq_mul_log` and
  `integral_pow_two_mul_add_one_mul_arctan_sq_mul_log`.
* Lemma `\label{PTH5}` (lines 347–369): closed form `lemma_PTH5` (`\eqref{EQPTH5}`) for
  $I(2k+2, 2, 1, 1)$ and its explicit integral form
  `integral_pow_two_mul_mul_log_mul_arctan_sq_div_one_add_sq`.

## Main declarations

- `Papers.arxiv_2308_01583.lemma_PTH2_even`, `Papers.arxiv_2308_01583.lemma_PTH2_odd`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_mul_arctan_cube`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_add_one_mul_arctan_cube`
- `Papers.arxiv_2308_01583.lemma_PTH4_even`, `Papers.arxiv_2308_01583.lemma_PTH4_odd`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_mul_arctan_sq_mul_log`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_add_one_mul_arctan_sq_mul_log`
- `Papers.arxiv_2308_01583.lemma_PTH5`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_mul_log_mul_arctan_sq_div_one_add_sq`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2 (lines 254–379):
  - Lemma `\label{PTH2}` (lines 254–269, `\eqref{EQPTH2.1}`–`\eqref{EQPTH2.2}`): `lemma_PTH2_even`,
    `lemma_PTH2_odd`, `integral_pow_two_mul_mul_arctan_cube`,
    `integral_pow_two_mul_add_one_mul_arctan_cube`.
  - Lemma `\label{PTH4}` (lines 291–320, `\eqref{EQPTH4.1}`–`\eqref{EQPTH4.2}`): `lemma_PTH4_even`,
    `lemma_PTH4_odd`, `integral_pow_two_mul_mul_arctan_sq_mul_log`,
    `integral_pow_two_mul_add_one_mul_arctan_sq_mul_log`.
  - Lemma `\label{PTH5}` (lines 347–369, `\eqref{EQPTH5}`): `lemma_PTH5`,
    `integral_pow_two_mul_mul_log_mul_arctan_sq_div_one_add_sq`.

## Formalization Notes

None (all closed forms in `\eqref{EQPTH2.1}`–`\eqref{EQPTH5}` hold unconditionally for all
$k \in \mathbb{N}$; in `\eqref{EQPTH4.1}` on line 299, the prefactor $2(k + 1 - j)$ of
$\psi^{(1)}$ matches $1 + m$ from line 338 at $m = 2k + 1 - 2j$).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open scoped Topology

/-! ### Partial-Fraction Integration and Basic Analytic Helpers -/

private lemma intervalIntegrable_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume 0 1 := by
  convert IntervalIntegrable.sum s hf using 1
  ext x
  simp

private lemma intervalIntegral_finset_sum_fun {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [intervalIntegral.integral_add (hf a (Finset.mem_insert_self a s))
      (intervalIntegrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma pow_two_mul_div_one_add_sq (k : ℕ) (x : ℝ) :
    x ^ (2 * k) / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k - 2 * j)) +
        (-1 : ℝ) ^ k * (1 / (1 + x ^ 2)) := by
  cases k with
  | zero => simp
  | succ k => exact pow_two_mul_add_two_div_one_add_sq k x

private lemma integral_pow_odd_mul_div_one_add_sq (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ m * f x) volume 0 1)
    (hfx : IntervalIntegrable (fun x : ℝ ↦ x * f x / (1 + x ^ 2)) volume 0 1) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * f x / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j + 1) * ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 - 2 * j) * f x) +
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, x * f x / (1 + x ^ 2) := by
  have hcongr :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * f x / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1,
          ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * f x)) +
            (-1 : ℝ) ^ k * (x * f x / (1 + x ^ 2))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpf := congrArg (fun t : ℝ ↦ t * f x) (pow_two_mul_add_one_div_one_add_sq k x)
    rw [add_mul, Finset.sum_mul] at hpf
    calc x ^ (2 * k + 1) * f x / (1 + x ^ 2)
        = x ^ (2 * k + 1) / (1 + x ^ 2) * f x := by ring
      _ = (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 1 - 2 * j) * f x) +
            (-1 : ℝ) ^ k * (x / (1 + x ^ 2)) * f x := hpf
      _ = (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * f x)) +
            (-1 : ℝ) ^ k * (x * f x / (1 + x ^ 2)) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · ring
  have hint_sum :
      IntervalIntegrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * f x))
        volume 0 1 :=
    intervalIntegrable_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      (hf (2 * k + 1 - 2 * j)).const_mul ((-1 : ℝ) ^ (j + 1))
  rw [hcongr, intervalIntegral.integral_add hint_sum (hfx.const_mul ((-1 : ℝ) ^ k)),
    intervalIntegral_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      (hf (2 * k + 1 - 2 * j)).const_mul ((-1 : ℝ) ^ (j + 1)),
    intervalIntegral.integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

private lemma integral_pow_even_mul_div_one_add_sq (k : ℕ) {f : ℝ → ℝ}
    (hf : ∀ m : ℕ, IntervalIntegrable (fun x : ℝ ↦ x ^ m * f x) volume 0 1)
    (hf1 : IntervalIntegrable (fun x : ℝ ↦ f x / (1 + x ^ 2)) volume 0 1) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k) * f x / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j + 1) * ∫ x in (0 : ℝ)..1, x ^ (2 * k - 2 * j) * f x) +
        (-1 : ℝ) ^ k * ∫ x in (0 : ℝ)..1, f x / (1 + x ^ 2) := by
  have hcongr :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k) * f x / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1,
          ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k - 2 * j) * f x)) +
            (-1 : ℝ) ^ k * (f x / (1 + x ^ 2))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpf := congrArg (fun t : ℝ ↦ t * f x) (pow_two_mul_div_one_add_sq k x)
    rw [add_mul, Finset.sum_mul] at hpf
    calc x ^ (2 * k) * f x / (1 + x ^ 2)
        = x ^ (2 * k) / (1 + x ^ 2) * f x := by ring
      _ = (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k - 2 * j) * f x) +
            (-1 : ℝ) ^ k * (1 / (1 + x ^ 2)) * f x := hpf
      _ = (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k - 2 * j) * f x)) +
            (-1 : ℝ) ^ k * (f x / (1 + x ^ 2)) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · ring
  have hint_sum :
      IntervalIntegrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k - 2 * j) * f x))
        volume 0 1 :=
    intervalIntegrable_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      (hf (2 * k - 2 * j)).const_mul ((-1 : ℝ) ^ (j + 1))
  rw [hcongr, intervalIntegral.integral_add hint_sum (hf1.const_mul ((-1 : ℝ) ^ k)),
    intervalIntegral_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      (hf (2 * k - 2 * j)).const_mul ((-1 : ℝ) ^ (j + 1)),
    intervalIntegral.integral_const_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ intervalIntegral.integral_const_mul _ _

private lemma intervalIntegrable_pow_mul_log_pow_arctan_div (m q p : ℕ) :
    IntervalIntegrable
      (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q * (Real.arctan x) ^ p / (1 + x ^ 2))
      volume 0 1 := by
  simpa only [pow_one, Nat.add_sub_cancel] using intervalIntegrable_paperI_integrand (m + p) p q 1

private lemma intervalIntegrable_pow_mul_log_pow_arctan (m q p : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ m * (Real.log x) ^ q * (Real.arctan x) ^ p) volume 0 1 := by
  simpa only [Nat.add_sub_cancel, pow_zero, div_one] using
    intervalIntegrable_paperI_integrand (m + p) p q 0

private lemma tendsto_pow_mul_log_nhdsGT_zero {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.log x) (𝓝[>] 0) (𝓝 0) := by
  have hlog := _root_.tendsto_log_mul_rpow_nhdsGT_zero (by positivity : (0 : ℝ) < (k : ℝ))
  refine hlog.congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
  rw [mul_comm, Real.rpow_natCast]

private lemma integral_zero_one_div_one_add_sq_eq_tan (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f x / (1 + x ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, f (Real.tan θ) := by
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
        ⟨by linarith [hθ₂.1, Real.pi_pos], by linarith [hθ₂.2, Real.pi_pos]⟩ h)
    (fun x ↦ f x / (1 + x ^ 2))
  rw [htan_img] at hcov
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4),
    integral_Ioc_eq_integral_Ioo, hcov]
  refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
  have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
  dsimp only [smul_eq_mul]
  rw [div_eq_mul_inv (f (Real.tan θ)), Real.inv_one_add_tan_sq hcos, abs_of_pos (by positivity)]
  field_simp [hcos]

private lemma intervalIntegrable_log_two_mul_sin_pow_zero_pi_div_four (p : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin u)) ^ p) volume 0 (Real.pi / 4) := by
  have h := (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow p 0
    0 (Real.pi / 2)).comp_mul_left (c := (2 : ℝ))
  simp only [zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at h
  refine h.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu ↦ ?_))
  rw [uIoc_of_le (by positivity)] at hu
  dsimp only [Function.comp_apply]
  rw [pow_zero, one_mul, mul_div_cancel_left₀ _ two_ne_zero,
    abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
      hu.1.le (by linarith [hu.2, Real.pi_pos])))]

private lemma intervalIntegrable_log_cos_pow_zero_pi_div_four (c : ℝ) (hc : 0 < c) (p : ℕ) :
    IntervalIntegrable (fun u : ℝ ↦ (Real.log (c * Real.cos u)) ^ p) volume 0 (Real.pi / 4) :=
  ContinuousOn.intervalIntegrable_of_Icc (by positivity)
    ((ContinuousOn.log (by fun_prop) fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦ by
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
      positivity).pow p)

/-! ### Auxiliary Log-Trigonometric Evaluations -/

private lemma eval_integral_log_sin_mul_log_cos_zero_pi_div_four :
    ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin u) * Real.log (Real.cos u) =
      -1 / 96 * Real.pi ^ 3 + Real.pi / 4 * (Real.log 2) ^ 2 := by
  have h_logSine3 : ∫ θ in (0 : ℝ)..Real.pi, (Real.log (2 * Real.sin (θ / 2))) ^ 2 =
      Real.pi ^ 3 / 12 := by
    have hrec := Real.logSine_pi_recurrence (n := 1) le_rfl
    have hlog3 := Real.logSine_eq_of_mem_Icc 3 0 ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    simp only [pow_zero, one_mul, Nat.factorial_one, Nat.cast_one] at hrec hlog3
    rw [hlog3, show ((1 + 1 : ℕ) : ℂ) = (2 : ℂ) by norm_num] at hrec
    have hpi2 : (riemannZeta 2).re = Real.pi ^ 2 / 6 := by
      have hz2 := Harmonic.riemannZeta_two_re; linarith
    rw [hpi2] at hrec
    norm_num at hrec
    linarith
  have h_2sin2u : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.sin (2 * u))) ^ 2 =
      Real.pi ^ 3 / 48 := by
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦ (Real.log (2 * Real.sin (θ / 2))) ^ 2)
      (by norm_num : (4 : ℝ) ≠ 0) (a := (0 : ℝ)) (b := Real.pi / 4)
    simp only [mul_zero, show (4 : ℝ) * (Real.pi / 4) = Real.pi by ring, smul_eq_mul] at hsub
    have heq : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.sin (4 * u / 2))) ^ 2 =
        ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.sin (2 * u))) ^ 2 :=
      intervalIntegral.integral_congr fun u _ ↦ by
        rw [show 4 * u / 2 = 2 * u by ring]
    rw [heq, h_logSine3] at hsub
    linarith
  have h_tan_sq : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.tan u)) ^ 2 = Real.pi ^ 3 / 16 := by
    have h := integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ (Real.log x) ^ 2)
    rw [Real.integral_log_sq_div_one_add_sq] at h
    exact h.symm
  have h_tan1 :
      ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) = -DirichletBeta.catalanConstant := by
    have h := integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ Real.log x)
    rw [Real.integral_log_div_one_add_sq] at h
    exact h.symm
  have hint_2sin_sq := intervalIntegrable_log_two_mul_sin_pow_zero_pi_div_four 2
  have hint_2cos_sq := intervalIntegrable_log_cos_pow_zero_pi_div_four 2 two_pos 2
  have hint_2sin_2cos : IntervalIntegrable
      (fun u : ℝ ↦ Real.log (2 * Real.sin u) * Real.log (2 * Real.cos u))
      volume 0 (Real.pi / 4) := by
    have h := (Real.intervalIntegrable_log_sin_mul_log_cos 1 1 0 (Real.pi / 2)).comp_mul_left
      (c := (2 : ℝ))
    simp only [zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at h
    refine h.congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu ↦ ?_))
    rw [uIoc_of_le (by positivity)] at hu
    have hcp := Real.cos_pos_of_mem_Ioo (x := u)
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    dsimp only [Function.comp_apply]
    rw [pow_one, pow_one, mul_div_cancel_left₀ _ two_ne_zero,
      abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
        hu.1.le (by linarith [hu.2, Real.pi_pos]))),
      abs_of_nonneg (mul_nonneg zero_le_two hcp.le)]
  have h_cross :
      ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (2 * Real.sin u) * Real.log (2 * Real.cos u) =
        -Real.pi ^ 3 / 96 := by
    have hcongr :
        (∫ u in (0 : ℝ)..Real.pi / 4,
            (Real.log (2 * Real.sin (2 * u))) ^ 2 - (Real.log (Real.tan u)) ^ 2) =
          4 * ∫ u in (0 : ℝ)..Real.pi / 4,
            Real.log (2 * Real.sin u) * Real.log (2 * Real.cos u) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      have h2s : 2 * Real.sin (2 * u) = (2 * Real.sin u) * (2 * Real.cos u) := by
        rw [Real.sin_two_mul]; ring
      have htan : Real.tan u = (2 * Real.sin u) / (2 * Real.cos u) := by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcp.ne']
      rw [h2s, htan, Real.log_mul (by positivity) (by positivity),
        Real.log_div (by positivity) (by positivity)]
      ring
    have hint_2s2u : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.sin (2 * u))) ^ 2)
        volume 0 (Real.pi / 4) := by
      have h := (Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 2 0
        0 Real.pi).comp_mul_left (c := (4 : ℝ))
      simp only [zero_div] at h
      refine h.congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu ↦ ?_))
      rw [uIoc_of_le (by positivity)] at hu
      dsimp only [Function.comp_apply]
      rw [pow_zero, one_mul, show 4 * u / 2 = 2 * u by ring,
        abs_of_nonneg (mul_nonneg zero_le_two (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])))]
    have hint_tsq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (Real.tan u)) ^ 2)
        volume 0 (Real.pi / 4) := by
      refine (hint_2sin_sq.add (hint_2cos_sq.sub (hint_2sin_2cos.const_mul 2))).congr_ae
        ((ae_restrict_iff' measurableSet_uIoc).mpr (Eventually.of_forall fun u hu ↦ ?_))
      rw [uIoc_of_le (by positivity)] at hu
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      dsimp only [Pi.add_apply, Pi.sub_apply]
      rw [show Real.tan u = (2 * Real.sin u) / (2 * Real.cos u) by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcp.ne'],
        Real.log_div (by positivity) (by positivity)]
      ring
    rw [intervalIntegral.integral_sub hint_2s2u hint_tsq, h_2sin2u, h_tan_sq] at hcongr
    linarith
  have hint_2cos : IntervalIntegrable (fun u : ℝ ↦ Real.log (2 * Real.cos u))
      volume 0 (Real.pi / 4) := by
    simpa only [pow_one] using intervalIntegrable_log_cos_pow_zero_pi_div_four 2 two_pos 1
  have hint_2sin1 : IntervalIntegrable (fun u : ℝ ↦ Real.log (2 * Real.sin u))
      volume 0 (Real.pi / 4) := by
    simpa only [pow_one] using intervalIntegrable_log_two_mul_sin_pow_zero_pi_div_four 1
  have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.cos u))
      volume 0 (Real.pi / 4) := by
    simpa only [pow_one, one_mul] using
      intervalIntegrable_log_cos_pow_zero_pi_div_four 1 zero_lt_one 1
  have h_2cos_val : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (2 * Real.cos u) =
      DirichletBeta.catalanConstant / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (2 * Real.cos u) =
        ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log 2 + Real.log (Real.cos u)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.log_mul two_ne_zero hcp.ne']
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const hint_cos,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, integral_log_cos_zero_pi_div_four]
    ring
  have h_2sin_val : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (2 * Real.sin u) =
      -DirichletBeta.catalanConstant / 2 := by
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) =
        ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.sin u) - Real.log (2 * Real.cos u)) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [show Real.tan u = (2 * Real.sin u) / (2 * Real.cos u) by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcp.ne'],
        Real.log_div (by positivity) (by positivity)]
    rw [hcongr, intervalIntegral.integral_sub hint_2sin1 hint_2cos, h_2cos_val] at h_tan1
    linarith
  have hcongr_main :
      ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin u) * Real.log (Real.cos u) =
        ∫ u in (0 : ℝ)..Real.pi / 4,
          (Real.log (2 * Real.sin u) * Real.log (2 * Real.cos u) -
            Real.log 2 * Real.log (2 * Real.sin u) -
            Real.log 2 * Real.log (2 * Real.cos u) + (Real.log 2) ^ 2) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by positivity)] at hu
    have hsp : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    have hcp := Real.cos_pos_of_mem_Ioo (x := u)
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    rw [Real.log_mul two_ne_zero hsp.ne', Real.log_mul two_ne_zero hcp.ne']; ring
  rw [hcongr_main,
    intervalIntegral.integral_add
      ((hint_2sin_2cos.sub (hint_2sin1.const_mul _)).sub (hint_2cos.const_mul _))
      intervalIntegrable_const,
    intervalIntegral.integral_sub (hint_2sin_2cos.sub (hint_2sin1.const_mul _))
      (hint_2cos.const_mul _),
    intervalIntegral.integral_sub hint_2sin_2cos (hint_2sin1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero,
    h_cross, h_2sin_val, h_2cos_val]
  ring

private lemma eval_integral_mul_log_mul_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * Real.log x * Real.arctan x / (1 + x ^ 2) =
      1 / 96 * (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) := by
  have hint_main : IntervalIntegrable
      (fun x : ℝ ↦ x * Real.log x * Real.arctan x / (1 + x ^ 2)) volume 0 1 := by
    simpa [Nat.add_sub_cancel] using intervalIntegrable_paperI_integrand 2 1 1 1
  have hint_a : IntervalIntegrable (fun x : ℝ ↦ Real.log (1 + x ^ 2) * Real.arctan x / x)
      volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
    refine IntegrableOn.of_bound (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      ((((Real.continuousOn_log.comp (by fun_prop : Continuous fun x : ℝ ↦ 1 + x ^ 2).continuousOn
        fun x _ ↦ (by positivity : 0 < 1 + x ^ 2).ne').mul
        Real.continuous_arctan.continuousOn).div continuousOn_id
        fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hx.1.ne').aestronglyMeasurable measurableSet_Ioo)
      (Real.pi / 2) ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun x hx ↦ by
        have hle : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
          linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]
        have ha : |Real.arctan x| ≤ Real.pi / 2 := (abs_lt.mpr (Real.arctan_mem_Ioo x)).le
        rw [Real.norm_eq_abs, abs_div, abs_mul,
          abs_of_nonneg (Real.log_nonneg (by nlinarith [hx.1])), abs_of_pos hx.1]
        calc Real.log (1 + x ^ 2) * |Real.arctan x| / x ≤ x ^ 2 * (Real.pi / 2) / x :=
              div_le_div_of_nonneg_right (mul_le_mul hle ha (abs_nonneg _) (by positivity)) hx.1.le
          _ = x * (Real.pi / 2) := by field_simp [hx.1.ne']
          _ ≤ 1 * (Real.pi / 2) := mul_le_mul_of_nonneg_right hx.2.le (by positivity)
          _ = Real.pi / 2 := one_mul _))
  have hint_b : IntervalIntegrable (fun x : ℝ ↦ Real.log x * Real.log (1 + x ^ 2) / (1 + x ^ 2))
      volume 0 1 := by
    refine (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).abs.mono_fun'
      (by fun_prop : Measurable _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
    rw [uIoc_of_le zero_le_one, mem_Ioc] at hx
    have hle : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]
    have hxsq : x ^ 2 ≤ 1 := by nlinarith [hx.1, hx.2]
    have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2
    have hlog_sq_nonneg : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [hx.1])
    rw [Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonpos hlog_nonpos,
      abs_of_nonneg hlog_sq_nonneg,
      abs_of_pos (by positivity : 0 < 1 + x ^ 2)]
    calc -Real.log x * Real.log (1 + x ^ 2) / (1 + x ^ 2)
        ≤ -Real.log x * x ^ 2 / 1 := div_le_div₀
          (mul_nonneg (neg_nonneg.mpr hlog_nonpos) (sq_nonneg x))
          (mul_le_mul_of_nonneg_left hle (neg_nonneg.mpr hlog_nonpos))
          zero_lt_one (by linarith [sq_nonneg x])
      _ ≤ -Real.log x := by
          rw [div_one]; nlinarith [neg_nonneg.mpr hlog_nonpos, hxsq]
  let F : ℝ → ℝ := fun x ↦ 1 / 2 * Real.log (1 + x ^ 2) * Real.log x * Real.arctan x
  have hF0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ (1 / 2 * x * Real.arctan x) * (x * Real.log x))
        (𝓝[>] 0) (𝓝 0) := by
      have hc : ContinuousAt (fun x : ℝ ↦ 1 / 2 * x * Real.arctan x) 0 := by fun_prop
      simpa using (hc.tendsto.mono_left nhdsWithin_le_nhds).mul
        (tendsto_pow_mul_log_nhdsGT_zero le_rfl)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h0 tendsto_const_nhds ?_ (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
        have h1 : 0 ≤ Real.log (1 + x ^ 2) := Real.log_nonneg (by nlinarith [hx.1])
        have h2 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
        have h3 : 0 ≤ Real.arctan x := (Real.arctan_pos.mpr hx.1).le
        have h4 : 0 ≤ (1 / 2 * Real.log (1 + x ^ 2) * Real.arctan x) * (-Real.log x) :=
          mul_nonneg (by positivity) (neg_nonneg.mpr h2)
        dsimp only [F]; linarith)
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    have hle : Real.log (1 + x ^ 2) ≤ x ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + x ^ 2)]
    have h2 : Real.log x ≤ 0 := Real.log_nonpos hx.1.le hx.2.le
    have h3 : 0 ≤ Real.arctan x := (Real.arctan_pos.mpr hx.1).le
    dsimp only [F]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2 * Real.arctan x) (neg_nonneg.mpr h2)]
  have hF1 : Tendsto F (𝓝[<] 1) (𝓝 0) :=
    ((show ContinuousAt F 1 by dsimp only [F]; fun_prop (disch := norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds).trans_eq (by dsimp only [F]; simp)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    (fun x hx ↦ by
      have h1x : 1 + x ^ 2 ≠ 0 := by positivity
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (1 + t ^ 2)) (x / (1 + x ^ 2)) x := by
        refine ((((hasDerivAt_pow 2 x).const_add 1).log h1x).const_mul (1 / 2)).congr_deriv ?_
        simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; field_simp [h1x]
      refine (((hd1.mul (Real.hasDerivAt_log hx.1.ne')).mul (Real.hasDerivAt_arctan x))
        ).congr_deriv ?_
      dsimp only [Pi.mul_apply]; field_simp [hx.1.ne', h1x])
    (((hint_main.add (hint_a.const_mul (1 / 2))).add (hint_b.const_mul (1 / 2)))) hF0 hF1
  rw [intervalIntegral.integral_add (hint_main.add (hint_a.const_mul (1 / 2)))
    (hint_b.const_mul (1 / 2)), intervalIntegral.integral_add hint_main (hint_a.const_mul (1 / 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_log_one_add_sq_mul_arctan_div, sub_zero] at hftc
  have hsub : ∫ x in (0 : ℝ)..1, Real.log x * Real.log (1 + x ^ 2) / (1 + x ^ 2) =
      -2 * ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) * Real.log (Real.cos u) := by
    rw [integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ Real.log x * Real.log (1 + x ^ 2)),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
    rw [uIoc_of_le (by positivity)] at hu
    have hcos_p : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    rw [show 1 + Real.tan u ^ 2 = (Real.cos u ^ 2)⁻¹ by
        rw [Real.tan_eq_sin_div_cos]; field_simp [hcos_p.ne']; nlinarith [Real.sin_sq_add_cos_sq u],
      Real.log_inv, Real.log_pow]
    ring
  have hint_sin_cos : IntervalIntegrable
      (fun u : ℝ ↦ Real.log (Real.sin u) * Real.log (Real.cos u)) volume 0 (Real.pi / 4) := by
    have h1 := ((Real.intervalIntegrable_pow_mul_log_abs_two_mul_sin_half_pow 1 0
      0 (Real.pi / 2)).comp_mul_left (c := (2 : ℝ))).sub
      (intervalIntegrable_const (c := Real.log 2))
    simp only [zero_div, show Real.pi / 2 / 2 = Real.pi / 4 by ring] at h1
    have h2 : ContinuousOn (fun u : ℝ ↦ Real.log (Real.cos u)) (uIcc 0 (Real.pi / 4)) := by
      rw [uIcc_of_le (by positivity)]
      exact ContinuousOn.log (by fun_prop) fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦
        (Real.cos_pos_of_mem_Ioo (x := u)
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'
    refine (h1.continuousOn_mul h2).congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Eventually.of_forall fun u hu ↦ ?_))
    rw [uIoc_of_le (by positivity)] at hu
    have hsp : 0 < Real.sin u :=
      Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
    dsimp only [Pi.sub_apply, Function.comp_apply]
    rw [pow_zero, one_mul, pow_one, mul_div_cancel_left₀ _ two_ne_zero,
      abs_of_nonneg (mul_nonneg zero_le_two hsp.le), Real.log_mul two_ne_zero hsp.ne']
    ring
  have hint_cos_sq := intervalIntegrable_log_cos_pow_zero_pi_div_four 1 zero_lt_one 2
  have htan_cos : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) * Real.log (Real.cos u) =
      (∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.sin u) * Real.log (Real.cos u)) -
      ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.cos u)) ^ 2 := by
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.tan u) * Real.log (Real.cos u) =
        ∫ u in (0 : ℝ)..Real.pi / 4,
          (Real.log (Real.sin u) * Real.log (Real.cos u) - (Real.log (Real.cos u)) ^ 2) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      have hsp : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.tan_eq_sin_div_cos, Real.log_div hsp.ne' hcp.ne']; ring
    rw [hcongr, intervalIntegral.integral_sub hint_sin_cos
      (hint_cos_sq.congr fun _ _ ↦ by simp only [one_mul])]
  have hint_2cos_sq := intervalIntegrable_log_cos_pow_zero_pi_div_four 2 two_pos 2
  have hint_cos : IntervalIntegrable (fun u : ℝ ↦ Real.log (Real.cos u))
      volume 0 (Real.pi / 4) := by
    simpa only [pow_one, one_mul] using
      intervalIntegrable_log_cos_pow_zero_pi_div_four 1 zero_lt_one 1
  have hcos_expand : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.cos u)) ^ 2 =
      (∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.cos u)) ^ 2) -
      2 * Real.log 2 * (∫ u in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos u)) -
      Real.pi / 4 * (Real.log 2) ^ 2 := by
    have hcongr : ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (Real.cos u)) ^ 2 =
        ∫ u in (0 : ℝ)..Real.pi / 4, ((Real.log (2 * Real.cos u)) ^ 2 -
          2 * Real.log 2 * Real.log (Real.cos u) - (Real.log 2) ^ 2) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun u hu ↦ ?_)
      rw [uIoc_of_le (by positivity)] at hu
      have hcp := Real.cos_pos_of_mem_Ioo (x := u)
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [Real.log_mul two_ne_zero hcp.ne']; ring
    rw [hcongr, intervalIntegral.integral_sub (hint_2cos_sq.sub (hint_cos.const_mul _))
      intervalIntegrable_const, intervalIntegral.integral_sub hint_2cos_sq (hint_cos.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hsub, htan_cos, hcos_expand, eval_integral_log_sin_mul_log_cos_zero_pi_div_four,
    eval_integral_log_two_mul_cos_sq_zero_pi_div_four, integral_log_cos_zero_pi_div_four] at hftc
  linarith

/-! ### Integration-by-Parts Reductions for `paperI` -/

private lemma ibp_pow_mul_arctan_sq (a : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 2 =
      Real.pi ^ 2 / (16 * ((a : ℝ) + 1)) -
        2 / ((a : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.arctan x / (1 + x ^ 2) := by
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have hu : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (Real.arctan t) ^ 2) (2 * Real.arctan x / (1 + x ^ 2)) x :=
    fun x _ ↦ by
      refine ((Real.hasDerivAt_arctan x).pow 2).congr_deriv ?_
      simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
  have hv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := fun x _ ↦ by
    refine ((hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [ha1]
  have hu' : IntervalIntegrable (fun x : ℝ ↦ 2 * Real.arctan x / (1 + x ^ 2)) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (by
      fun_prop (disch := exact fun x _ ↦ by positivity))
  have hv' : IntervalIntegrable (fun x : ℝ ↦ x ^ a) volume 0 1 :=
    (continuous_pow a).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [Real.arctan_one, Real.arctan_zero, zero_pow two_ne_zero, zero_mul, sub_zero] at hibp
  have hlhs :
      (∫ x in (0 : ℝ)..1, (Real.arctan x) ^ 2 * x ^ a) =
        ∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 2 :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hrhs :
      (∫ x in (0 : ℝ)..1, 2 * Real.arctan x / (1 + x ^ 2) * (x ^ (a + 1) / ((a : ℝ) + 1))) =
        2 / ((a : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.arctan x / (1 + x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hlhs, hrhs] at hibp
  rw [hibp, one_pow]; field_simp [ha1]; ring

private lemma ibp_pow_mul_arctan_cube (a : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 3 =
      Real.pi ^ 3 / (64 * ((a : ℝ) + 1)) -
        3 / ((a : ℝ) + 1) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (Real.arctan x) ^ 2 / (1 + x ^ 2) := by
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  have hu : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (Real.arctan t) ^ 3)
        (3 * (Real.arctan x) ^ 2 / (1 + x ^ 2)) x := fun x _ ↦ by
    refine ((Real.hasDerivAt_arctan x).pow 3).congr_deriv ?_
    simp only [show 3 - 1 = 2 by rfl, Nat.cast_ofNat]; ring
  have hv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ t ^ (a + 1) / ((a : ℝ) + 1)) (x ^ a) x := fun x _ ↦ by
    refine ((hasDerivAt_pow (a + 1) x).div_const ((a : ℝ) + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [ha1]
  have hu' : IntervalIntegrable (fun x : ℝ ↦ 3 * (Real.arctan x) ^ 2 / (1 + x ^ 2)) volume 0 1 :=
    ContinuousOn.intervalIntegrable_of_Icc zero_le_one (by
      fun_prop (disch := exact fun x _ ↦ by positivity))
  have hv' : IntervalIntegrable (fun x : ℝ ↦ x ^ a) volume 0 1 :=
    (continuous_pow a).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  simp only [Real.arctan_one, Real.arctan_zero, zero_pow (by decide : 3 ≠ 0), zero_mul,
    sub_zero] at hibp
  have hlhs :
      (∫ x in (0 : ℝ)..1, (Real.arctan x) ^ 3 * x ^ a) =
        ∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 3 :=
    intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _
  have hrhs :
      (∫ x in (0 : ℝ)..1,
          3 * (Real.arctan x) ^ 2 / (1 + x ^ 2) * (x ^ (a + 1) / ((a : ℝ) + 1))) =
        3 / ((a : ℝ) + 1) *
          ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (Real.arctan x) ^ 2 / (1 + x ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  rw [hlhs, hrhs] at hibp
  rw [hibp, one_pow]; field_simp [ha1]; ring

private lemma ibp_pow_mul_arctan_sq_mul_log (a : ℕ) :
    ((a : ℝ) + 1) * (∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 2 * Real.log x) =
      -Real.pi ^ 2 / 16 +
        (a : ℝ) * (∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 2) -
        2 * (∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) +
        2 * (∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.arctan x / (1 + x ^ 2)) := by
  have ha1 : (a : ℝ) + 1 ≠ 0 := by positivity
  let v : ℝ → ℝ := fun x ↦
    x ^ (a + 1) * Real.log x / ((a : ℝ) + 1) - x ^ (a + 1) / ((a : ℝ) + 1) ^ 2
  let F : ℝ → ℝ := fun x ↦ v x * (Real.arctan x) ^ 2
  let f₁ : ℝ → ℝ := fun x ↦ x ^ a * (Real.arctan x) ^ 2 * Real.log x
  let f₂ : ℝ → ℝ := fun x ↦
    2 / ((a : ℝ) + 1) * (x ^ (a + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) -
      2 / ((a : ℝ) + 1) ^ 2 * (x ^ (a + 1) * Real.arctan x / (1 + x ^ 2))
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt F (f₁ x + f₂ x) x := fun x hx ↦ by
    have hv : HasDerivAt v (x ^ a * Real.log x) x := by
      refine ((((hasDerivAt_pow (a + 1) x).mul (Real.hasDerivAt_log hx.1.ne')).div_const
        ((a : ℝ) + 1)).sub ((hasDerivAt_pow (a + 1) x).div_const
          (((a : ℝ) + 1) ^ 2))).congr_deriv ?_
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, pow_succ x a]
      field_simp [hx.1.ne', ha1]; ring
    have hu : HasDerivAt (fun t : ℝ ↦ (Real.arctan t) ^ 2) (2 * Real.arctan x / (1 + x ^ 2)) x := by
      refine ((Real.hasDerivAt_arctan x).pow 2).congr_deriv ?_
      simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
    refine (hv.mul hu).congr_deriv ?_
    dsimp only [v, f₁, f₂]; ring
  have hint1 : IntervalIntegrable f₁ volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow_arctan a 1 2).congr fun _ _ ↦ by
      dsimp only [f₁]; simp only [pow_one]; ring
  have hint_a1_log :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (a + 1) * Real.log x * Real.arctan x / (1 + x ^ 2))
        volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow_arctan_div (a + 1) 1 1).congr fun _ _ ↦ by
      simp only [pow_one]
  have hint_a1 :
      IntervalIntegrable (fun x : ℝ ↦ x ^ (a + 1) * Real.arctan x / (1 + x ^ 2)) volume 0 1 :=
    (intervalIntegrable_pow_mul_log_pow_arctan_div (a + 1) 0 1).congr fun _ _ ↦ by
      simp only [pow_zero, mul_one, pow_one]
  have hint2 : IntervalIntegrable f₂ volume 0 1 :=
    (hint_a1_log.const_mul (2 / ((a : ℝ) + 1))).sub
      (hint_a1.const_mul (2 / ((a : ℝ) + 1) ^ 2))
  have h0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hlog := tendsto_pow_mul_log_nhdsGT_zero (Nat.succ_pos a)
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (a + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (a + 1) (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 (zero_pow (Nat.succ_ne_zero a)))
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 0) :=
      ((hlog.div_const ((a : ℝ) + 1)).sub (hpow.div_const (((a : ℝ) + 1) ^ 2))).trans_eq
        (congrArg 𝓝 (by ring))
    have hu0 : Tendsto (fun x : ℝ ↦ (Real.arctan x) ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((show ContinuousAt (fun x : ℝ ↦ (Real.arctan x) ^ 2) 0 by fun_prop).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    simpa only [F, mul_zero] using hv0.mul hu0
  have h1 : Tendsto F (𝓝[<] 1) (𝓝 (-Real.pi ^ 2 / (16 * ((a : ℝ) + 1) ^ 2))) :=
    ((show ContinuousAt F 1 by
      dsimp only [F, v]; fun_prop (disch := norm_num)).tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq
          (congrArg 𝓝 (by
            dsimp only [F, v]; rw [Real.log_one, Real.arctan_one, one_pow]; field_simp [ha1]; ring))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (hint1.add hint2) h0 h1
  rw [intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_sub (hint_a1_log.const_mul (2 / ((a : ℝ) + 1)))
      (hint_a1.const_mul (2 / ((a : ℝ) + 1) ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_zero] at hftc
  have hibp0 := ibp_pow_mul_arctan_sq a
  have h1_eq :
      (∫ x in (0 : ℝ)..1, x ^ a * (Real.arctan x) ^ 2 * Real.log x) =
        -Real.pi ^ 2 / (16 * ((a : ℝ) + 1) ^ 2) -
          2 / ((a : ℝ) + 1) *
            (∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) +
          2 / ((a : ℝ) + 1) ^ 2 *
            (∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.arctan x / (1 + x ^ 2)) := by
    dsimp only [f₁] at hftc; linarith
  rw [h1_eq, hibp0]
  generalize (∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) = Ilog
  generalize (∫ x in (0 : ℝ)..1, x ^ (a + 1) * Real.arctan x / (1 + x ^ 2)) = Iarc
  field_simp [ha1]; ring

/-! ### Lemma `\label{PTH2}` (Lines 254–269) -/

/-- Lemma `\label{PTH2}` (`\eqref{EQPTH2.1}`): closed form for $I(2k + 3, 3, 0, 0)$. -/
theorem lemma_PTH2_even (k : ℕ) :
    paperI (2 * k + 3) 3 0 0 =
      Real.pi ^ 3 / (64 * (2 * (k : ℝ) + 1)) -
        3 / (2 * (k : ℝ) + 1) *
          (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) / (4 * ((k : ℝ) + 1 - (j : ℝ))) *
            (Real.pi ^ 2 / 8 -
              (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ) + 1) / 2)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3))) -
              (-1 : ℝ) ^ (k + 1 - j) * (Real.pi ^ 2 / 8))) -
        (-1 : ℝ) ^ k * 3 / (64 * (2 * (k : ℝ) + 1)) *
          (16 * DirichletBeta.catalanConstant * Real.pi - Real.pi ^ 2 * Real.log 4 -
            21 * (riemannZeta 3).re) := by
  rw [paperI_add_eq_integral (2 * k) 3 0 0]
  simp only [pow_zero, mul_one, div_one]
  rw [ibp_pow_mul_arctan_cube (2 * k),
    integral_pow_odd_mul_div_one_add_sq k (f := fun x : ℝ ↦ (Real.arctan x) ^ 2)
      (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 0 2).congr fun _ _ ↦ by
        simp only [pow_zero, mul_one])
      ((intervalIntegrable_pow_mul_log_pow_arctan_div 1 0 2).congr fun _ _ ↦ by
        simp only [pow_one, pow_zero, mul_one]),
    eval_integral_mul_arctan_sq_div_one_add_sq]
  have hsum_eval :
      (∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j + 1) * ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 - 2 * j) * (Real.arctan x) ^ 2) =
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) / (4 * ((k : ℝ) + 1 - (j : ℝ))) *
          (Real.pi ^ 2 / 8 -
            (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
              ((Real.pi +
                  fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ)) / 2) -
                  fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ) + 1) / 2)) /
                (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3))) -
            (-1 : ℝ) ^ (k + 1 - j) * (Real.pi ^ 2 / 8)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [show 2 * k + 1 - 2 * j = 2 * (k - j) + 1 by omega,
      integral_pow_two_mul_add_one_mul_arctan_sq (k - j)]
    have hkj : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hj.2
    have hkj1 : k - j + 1 = k + 1 - j := by omega
    have hinner :
        (∑ j' ∈ Finset.Icc 1 (k - j + 1), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((((k - j : ℕ) : ℝ) - (j' : ℝ)) / 2) -
                fracHarmonic ((((k - j : ℕ) : ℝ) - (j' : ℝ) + 1) / 2)) /
              (2 * ((k - j : ℕ) : ℝ) - 2 * (j' : ℝ) + 3))) =
          ∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ)) / 2) -
                fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ) + 1) / 2)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3)) := by
      rw [hkj1]; refine Finset.sum_congr rfl fun j' _ ↦ ?_; rw [hkj]; congr 2; ring
    rw [hinner, hkj, hkj1]; ring
  rw [hsum_eval]; push_cast
  generalize (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) / (4 * ((k : ℝ) + 1 - (j : ℝ))) *
    (Real.pi ^ 2 / 8 -
      (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
        ((Real.pi +
            fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ)) / 2) -
            fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ) + 1) / 2)) /
          (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3))) -
      (-1 : ℝ) ^ (k + 1 - j) * (Real.pi ^ 2 / 8))) = S
  field_simp; ring

/-- Explicit integral form of Lemma `\label{PTH2}` (`\eqref{EQPTH2.1}`) for
$\int_0^1 x^{2k} (\arctan x)^3\,dx$. -/
theorem integral_pow_two_mul_mul_arctan_cube (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x) ^ 3 =
      Real.pi ^ 3 / (64 * (2 * (k : ℝ) + 1)) -
        3 / (2 * (k : ℝ) + 1) *
          (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) / (4 * ((k : ℝ) + 1 - (j : ℝ))) *
            (Real.pi ^ 2 / 8 -
              (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) - (j : ℝ) - (j' : ℝ) + 1) / 2)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3))) -
              (-1 : ℝ) ^ (k + 1 - j) * (Real.pi ^ 2 / 8))) -
        (-1 : ℝ) ^ k * 3 / (64 * (2 * (k : ℝ) + 1)) *
          (16 * DirichletBeta.catalanConstant * Real.pi - Real.pi ^ 2 * Real.log 4 -
            21 * (riemannZeta 3).re) := by
  simpa only [pow_zero, mul_one, div_one] using
    (paperI_add_eq_integral (2 * k) 3 0 0).symm.trans (lemma_PTH2_even k)

/-- Lemma `\label{PTH2}` (`\eqref{EQPTH2.2}`): closed form for $I(2k + 4, 3, 0, 0)$. -/
theorem lemma_PTH2_odd (k : ℕ) :
    paperI (2 * k + 4) 3 0 0 =
      Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) -
        3 / (2 * (k : ℝ) + 2) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
              (Real.pi ^ 2 / 8 -
                (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                    (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))) -
                (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2)) -
        (-1 : ℝ) ^ (k + 1) * Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) := by
  have ha : 2 * k + 4 = (2 * k + 1) + 3 := by omega
  rw [ha, paperI_add_eq_integral (2 * k + 1) 3 0 0]
  simp only [pow_zero, mul_one, div_one]
  rw [ibp_pow_mul_arctan_cube (2 * k + 1),
    show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
    integral_pow_even_mul_div_one_add_sq (k + 1) (f := fun x : ℝ ↦ (Real.arctan x) ^ 2)
      (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 0 2).congr fun _ _ ↦ by
        simp only [pow_zero, mul_one])
      ((intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 2).congr fun _ _ ↦ by
        simp only [pow_zero, one_mul]),
    eval_integral_arctan_sq_div_one_add_sq]
  have hsum_eval :
      (∑ j ∈ Finset.Icc 1 (k + 1),
          (-1 : ℝ) ^ (j + 1) *
            ∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1) - 2 * j) * (Real.arctan x) ^ 2) =
        ∑ j ∈ Finset.Icc 1 (k + 1),
          (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
            (Real.pi ^ 2 / 8 -
              (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))) -
              (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
              (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [show 2 * (k + 1) - 2 * j = 2 * (k + 1 - j) by omega,
      integral_pow_two_mul_mul_arctan_sq (k + 1 - j)]
    have hkj : ((k + 1 - j : ℕ) : ℝ) = (k : ℝ) + 1 - (j : ℝ) := by
      rw [Nat.cast_sub hj.2]; push_cast; ring
    have hinner :
        (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((2 * ((k + 1 - j : ℕ) : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                fracHarmonic ((2 * ((k + 1 - j : ℕ) : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
              (2 * ((k + 1 - j : ℕ) : ℝ) - 2 * (j' : ℝ) + 2))) =
          ∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4)) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hA : (2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) - 1) / 4 =
          (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4 := by ring
      have hB : (2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) + 1) / 4 =
          (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4 := by ring
      have hC : 2 * ((k : ℝ) + 1 - (j : ℝ)) - 2 * (j' : ℝ) + 2 =
          2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4 := by ring
      rw [hkj, hA, hB, hC]
    rw [hinner, hkj]; ring
  rw [hsum_eval]; push_cast
  generalize (∑ j ∈ Finset.Icc 1 (k + 1),
    (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
      (Real.pi ^ 2 / 8 -
        (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
            (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))) -
        (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
        (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2)) = S
  field_simp; ring

/-- Explicit integral form of Lemma `\label{PTH2}` (`\eqref{EQPTH2.2}`) for
$\int_0^1 x^{2k+1} (\arctan x)^3\,dx$. -/
theorem integral_pow_two_mul_add_one_mul_arctan_cube (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x) ^ 3 =
      Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) -
        3 / (2 * (k : ℝ) + 2) *
          (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (2 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))) *
              (Real.pi ^ 2 / 8 -
                (∑ j' ∈ Finset.Icc 1 (k + 1 - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 3) / 4)) /
                    (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 4))) -
                (-1 : ℝ) ^ (k + 1 - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k + 1 - j) * Real.pi * Real.log 2 / 2)) -
        (-1 : ℝ) ^ (k + 1) * Real.pi ^ 3 / (128 * ((k : ℝ) + 1)) := by
  have ha : 2 * k + 4 = (2 * k + 1) + 3 := by omega
  have h := (paperI_add_eq_integral (2 * k + 1) 3 0 0).symm.trans (ha ▸ lemma_PTH2_odd k)
  simpa only [pow_zero, mul_one, div_one] using h

/-! ### Lemma `\label{PTH4}` (Lines 291–320) -/

/-- Lemma `\label{PTH4}` (`\eqref{EQPTH4.1}`): closed form for $I(2k + 2, 2, 1, 0)$. -/
theorem lemma_PTH4_even (k : ℕ) :
    paperI (2 * k + 2) 2 1 0 =
      1 / (2 * (k : ℝ) + 1) *
        (-Real.pi ^ 2 / 16 +
          (k : ℝ) / (2 * (k : ℝ) + 1) *
            (Real.pi ^ 2 / 8 -
              (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
                  (2 + 2 * (k : ℝ) - 2 * (j : ℝ)))) -
              (-1 : ℝ) ^ k * (2 * DirichletBeta.catalanConstant) +
              (-1 : ℝ) ^ k * (Real.pi * Real.log 2 / 2)) -
          2 *
            ((∑ j ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                    4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
                    2 * ((k : ℝ) + 1 - (j : ℝ)) *
                      Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
                    2 * ((k : ℝ) + 1 - (j : ℝ)) *
                      Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) +
              (-1 : ℝ) ^ k / 96 *
                (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
          2 *
            ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                    fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
                  (8 * ((k : ℝ) + 1 - (j : ℝ))))) +
              (-1 : ℝ) ^ k / 8 * (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2))) := by
  rw [paperI_add_eq_integral (2 * k) 2 1 0]
  simp only [pow_one, pow_zero, div_one]
  have h2k1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have hibp := ibp_pow_mul_arctan_sq_mul_log (2 * k)
  push_cast at hibp
  have hsq := integral_pow_two_mul_mul_arctan_sq k
  have heval_log :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) =
        (∑ j ∈ Finset.Icc 1 k,
            (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
              (-4 * Real.pi +
                4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
                2 * ((k : ℝ) + 1 - (j : ℝ)) *
                  Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
                2 * ((k : ℝ) + 1 - (j : ℝ)) *
                  Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) +
          (-1 : ℝ) ^ k / 96 *
            (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3) := by
    rw [show (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) =
          ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.log x * Real.arctan x) / (1 + x ^ 2) from
          intervalIntegral.integral_congr fun _ _ ↦ by ring,
      integral_pow_odd_mul_div_one_add_sq k (f := fun x : ℝ ↦ Real.log x * Real.arctan x)
        (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 1 1).congr fun _ _ ↦ by
          simp only [pow_one, mul_assoc])
        ((intervalIntegrable_pow_mul_log_pow_arctan_div 1 1 1).congr fun _ _ ↦ by
          simp only [pow_one, mul_assoc]),
      show (∫ x in (0 : ℝ)..1, x * (Real.log x * Real.arctan x) / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1, x * Real.log x * Real.arctan x / (1 + x ^ 2) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      eval_integral_mul_log_mul_arctan_div_one_add_sq]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [show (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 - 2 * j) * (Real.log x * Real.arctan x)) =
            ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 - 2 * j) * Real.log x * Real.arctan x from
            intervalIntegral.integral_congr fun _ _ ↦ by ring,
        eval_integral_pow_mul_log_mul_arctan]
      have hcast : ((2 * k + 1 - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - 2 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      have h1m : 1 + (2 * (k : ℝ) + 1 - 2 * (j : ℝ)) = 2 * ((k : ℝ) + 1 - (j : ℝ)) := by ring
      have ha4 : (4 + (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) / 4 =
          (2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4 := by ring
      have ha2 : (2 + (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) / 4 =
          (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4 := by ring
      rw [h1m, ha4, ha2]; ring
    · ring
  have heval_arc :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * Real.arctan x / (1 + x ^ 2)) =
        (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
              (8 * ((k : ℝ) + 1 - (j : ℝ))))) +
          (-1 : ℝ) ^ k / 8 * (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) := by
    rw [integral_pow_odd_mul_div_one_add_sq k (f := fun x : ℝ ↦ Real.arctan x)
        (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 0 1).congr fun _ _ ↦ by
          simp only [pow_zero, mul_one, pow_one])
        ((intervalIntegrable_pow_mul_log_pow_arctan_div 1 0 1).congr fun _ _ ↦ by
          simp only [pow_one, pow_zero, mul_one]),
      eval_integral_mul_arctan_div_one_add_sq]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [eval_integral_pow_mul_arctan]
      have hcast : ((2 * k + 1 - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - 2 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hA : ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) - 2) / 4 =
          (2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4 := by ring
      have hD : 4 * (1 + (2 * (k : ℝ) + 1 - 2 * (j : ℝ))) = 8 * ((k : ℝ) + 1 - (j : ℝ)) := by ring
      rw [hcast, hA, hD]
    · ring
  have hsum_same :
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
            (2 * (k : ℝ) - 2 * (j : ℝ) + 2))) =
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
            (2 + 2 * (k : ℝ) - 2 * (j : ℝ))) :=
    Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsq, hsum_same, heval_log, heval_arc] at hibp
  have hcomm :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k) * Real.log x * (Real.arctan x) ^ 2) =
        ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x) ^ 2 * Real.log x :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hmul :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x) ^ 2 * Real.log x) =
        1 / (2 * (k : ℝ) + 1) *
          (((2 * (k : ℝ) + 1) *
            ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x) ^ 2 * Real.log x)) := by
    field_simp [h2k1]
  rw [hcomm, hmul, hibp]; field_simp [h2k1]

/-- Explicit integral form of Lemma `\label{PTH4}` (`\eqref{EQPTH4.1}`) for
$\int_0^1 x^{2k} (\arctan x)^2 \ln x\,dx$. -/
theorem integral_pow_two_mul_mul_arctan_sq_mul_log (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x) ^ 2 * Real.log x =
      1 / (2 * (k : ℝ) + 1) *
        (-Real.pi ^ 2 / 16 +
          (k : ℝ) / (2 * (k : ℝ) + 1) *
            (Real.pi ^ 2 / 8 -
              (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
                    fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
                  (2 + 2 * (k : ℝ) - 2 * (j : ℝ)))) -
              (-1 : ℝ) ^ k * (2 * DirichletBeta.catalanConstant) +
              (-1 : ℝ) ^ k * (Real.pi * Real.log 2 / 2)) -
          2 *
            ((∑ j ∈ Finset.Icc 1 k,
                (-1 : ℝ) ^ (j + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) -
                    4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4) -
                    2 * ((k : ℝ) + 1 - (j : ℝ)) *
                      Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ)) / 4) +
                    2 * ((k : ℝ) + 1 - (j : ℝ)) *
                      Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ)) / 4))) +
              (-1 : ℝ) ^ k / 96 *
                (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
          2 *
            ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ)) / 4) -
                    fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ)) / 4)) /
                  (8 * ((k : ℝ) + 1 - (j : ℝ))))) +
              (-1 : ℝ) ^ k / 8 * (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2))) := by
  have h := (paperI_add_eq_integral (2 * k) 2 1 0).symm.trans (lemma_PTH4_even k)
  simp only [pow_one, pow_zero, div_one] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-- Lemma `\label{PTH4}` (`\eqref{EQPTH4.2}`): closed form for $I(2k + 3, 2, 1, 0)$. -/
theorem lemma_PTH4_odd (k : ℕ) :
    paperI (2 * k + 3) 2 1 0 =
      1 / (2 * ((k : ℝ) + 1)) *
        (-Real.pi ^ 2 / 16 +
          (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) *
            (Real.pi ^ 2 / 8 -
              (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) -
              (-1 : ℝ) ^ (k + 1) * Real.pi ^ 2 / 8) -
          2 *
            ((∑ j ∈ Finset.Icc 1 (k + 1),
                (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                    4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                      Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                      Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) +
              (-1 : ℝ) ^ (k + 1) / 16 *
                (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re)) +
          2 *
            ((∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
                  (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))))) +
              (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 2 / 32))) := by
  have ha : 2 * k + 3 = (2 * k + 1) + 2 := by omega
  rw [ha, paperI_add_eq_integral (2 * k + 1) 2 1 0]
  simp only [pow_one, pow_zero, div_one]
  have h2k2 : 2 * ((k : ℝ) + 1) ≠ 0 := by positivity
  have hibp := ibp_pow_mul_arctan_sq_mul_log (2 * k + 1)
  push_cast at hibp
  have hsq := integral_pow_two_mul_add_one_mul_arctan_sq k
  have heval_log :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 + 1) * Real.log x * Real.arctan x / (1 + x ^ 2)) =
        (∑ j ∈ Finset.Icc 1 (k + 1),
            (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
              (-4 * Real.pi +
                4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                  Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                  Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) +
          (-1 : ℝ) ^ (k + 1) / 16 *
            (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      show (∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1)) * Real.log x * Real.arctan x / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1)) * (Real.log x * Real.arctan x) / (1 + x ^ 2) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
      integral_pow_even_mul_div_one_add_sq (k + 1) (f := fun x : ℝ ↦ Real.log x * Real.arctan x)
        (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 1 1).congr fun _ _ ↦ by
          simp only [pow_one, mul_assoc])
        ((intervalIntegrable_pow_mul_log_pow_arctan_div 0 1 1).congr fun _ _ ↦ by
          simp only [pow_zero, one_mul, pow_one]),
      eval_integral_log_mul_arctan_div_one_add_sq]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [Finset.mem_Icc] at hj
      rw [show (∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1) - 2 * j) * (Real.log x * Real.arctan x)) =
            ∫ x in (0 : ℝ)..1, x ^ (2 * (k + 1) - 2 * j) * Real.log x * Real.arctan x from
            intervalIntegral.integral_congr fun _ _ ↦ by ring,
        eval_integral_pow_mul_log_mul_arctan]
      have hcast : ((2 * (k + 1) - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) + 2 - 2 * (j : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [hcast]
      have h1m : 1 + (2 * (k : ℝ) + 2 - 2 * (j : ℝ)) = 2 * (k : ℝ) + 3 - 2 * (j : ℝ) := by ring
      have ha4 : (4 + (2 * (k : ℝ) + 2 - 2 * (j : ℝ))) / 4 = ((k : ℝ) + 3 - (j : ℝ)) / 2 := by ring
      have ha2 : (2 + (2 * (k : ℝ) + 2 - 2 * (j : ℝ))) / 4 = ((k : ℝ) + 2 - (j : ℝ)) / 2 := by ring
      rw [h1m, ha4, ha2]; ring
    · ring
  have heval_arc :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 + 1) * Real.arctan x / (1 + x ^ 2)) =
        (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
              (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))))) +
          (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 2 / 32) := by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega,
      integral_pow_even_mul_div_one_add_sq (k + 1) (f := fun x : ℝ ↦ Real.arctan x)
        (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 0 1).congr fun _ _ ↦ by
          simp only [pow_zero, mul_one, pow_one])
        ((intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 1).congr fun _ _ ↦ by
          simp only [pow_zero, one_mul, pow_one]),
      eval_integral_arctan_div_one_add_sq]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [eval_integral_pow_mul_arctan]
    have hcast : ((2 * (k + 1) - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) + 2 - 2 * (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hA : ((2 * (k : ℝ) + 2 - 2 * (j : ℝ)) - 2) / 4 = ((k : ℝ) - (j : ℝ)) / 2 := by ring
    have hB : (2 * (k : ℝ) + 2 - 2 * (j : ℝ)) / 4 = ((k : ℝ) + 1 - (j : ℝ)) / 2 := by ring
    have hD : 4 * (1 + (2 * (k : ℝ) + 2 - 2 * (j : ℝ))) =
        4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) := by ring
    rw [hcast, hA, hB, hD]
  rw [hsq, heval_log, heval_arc] at hibp
  have hcomm :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * Real.log x * (Real.arctan x) ^ 2) =
        ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x) ^ 2 * Real.log x :=
    intervalIntegral.integral_congr fun _ _ ↦ by ring
  have hmul :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x) ^ 2 * Real.log x) =
        1 / (2 * ((k : ℝ) + 1)) *
          ((2 * (k : ℝ) + 1 + 1) *
            ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x) ^ 2 * Real.log x) := by
    field_simp [h2k2]; ring
  rw [hcomm, hmul, hibp]; field_simp [h2k2]

/-- Explicit integral form of Lemma `\label{PTH4}` (`\eqref{EQPTH4.2}`) for
$\int_0^1 x^{2k+1} (\arctan x)^2 \ln x\,dx$. -/
theorem integral_pow_two_mul_add_one_mul_arctan_sq_mul_log (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x) ^ 2 * Real.log x =
      1 / (2 * ((k : ℝ) + 1)) *
        (-Real.pi ^ 2 / 16 +
          (2 * (k : ℝ) + 1) / (4 * ((k : ℝ) + 1)) *
            (Real.pi ^ 2 / 8 -
              (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
                  (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) -
              (-1 : ℝ) ^ (k + 1) * Real.pi ^ 2 / 8) -
          2 *
            ((∑ j ∈ Finset.Icc 1 (k + 1),
                (-1 : ℝ) ^ (j + 1) / (16 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) ^ 2) *
                  (-4 * Real.pi +
                    4 * Real.polygamma 0 (((k : ℝ) + 3 - (j : ℝ)) / 2) -
                    4 * Real.polygamma 0 (((k : ℝ) + 2 - (j : ℝ)) / 2) -
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                      Real.polygamma 1 (((k : ℝ) + 3 - (j : ℝ)) / 2) +
                    (2 * (k : ℝ) + 3 - 2 * (j : ℝ)) *
                      Real.polygamma 1 (((k : ℝ) + 2 - (j : ℝ)) / 2))) +
              (-1 : ℝ) ^ (k + 1) / 16 *
                (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re)) +
          2 *
            ((∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
                ((Real.pi +
                    fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                    fracHarmonic (((k : ℝ) + 1 - (j : ℝ)) / 2)) /
                  (4 * (2 * (k : ℝ) + 3 - 2 * (j : ℝ))))) +
              (-1 : ℝ) ^ (k + 1) * (Real.pi ^ 2 / 32))) := by
  have ha : 2 * k + 3 = (2 * k + 1) + 2 := by omega
  have h := (paperI_add_eq_integral (2 * k + 1) 2 1 0).symm.trans (ha ▸ lemma_PTH4_odd k)
  simp only [pow_one, pow_zero, div_one] at h
  rw [← h]
  exact intervalIntegral.integral_congr fun _ _ ↦ by ring

/-! ### Lemma `\label{PTH5}` (Lines 347–369) -/

/-- Lemma `\label{PTH5}` (`\eqref{EQPTH5}`): closed form for $I(2k + 2, 2, 1, 1)$. -/
theorem lemma_PTH5 (k : ℕ) :
    paperI (2 * k + 2) 2 1 1 =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (2 * (k : ℝ) - 2 * (j : ℝ) + 1) *
          (-Real.pi ^ 2 / 16 +
            ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) - 2 * (j : ℝ) + 1) *
              (Real.pi ^ 2 / 8 -
                (-1 : ℝ) ^ (k - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k - j) / 2 * Real.pi * Real.log 2 -
                ∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
                    (2 * (k : ℝ) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ)))) -
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k - j),
                  (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                    (-4 * Real.pi +
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                        Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) +
                      2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                        Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) +
                (-1 : ℝ) ^ (k - j) / 96 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                    (8 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ))))) +
                (-1 : ℝ) ^ (k - j) *
                  ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)))) +
        (-1 : ℝ) ^ k *
          ((-3 * DirichletBeta.catalanConstant * Real.pi ^ 2 +
            24 * (DirichletBeta.dirichletBeta 4).re) / 48) := by
  rw [paperI_add_eq_integral (2 * k) 2 1 1]
  simp only [pow_one]
  rw [show (∫ x in (0 : ℝ)..1, x ^ (2 * k) * Real.log x * (Real.arctan x) ^ 2 / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.log x * (Real.arctan x) ^ 2) / (1 + x ^ 2) from
        intervalIntegral.integral_congr fun _ _ ↦ by ring,
    integral_pow_even_mul_div_one_add_sq k
      (f := fun x : ℝ ↦ Real.log x * (Real.arctan x) ^ 2)
      (fun m ↦ (intervalIntegrable_pow_mul_log_pow_arctan m 1 2).congr fun _ _ ↦ by
        simp only [pow_one, mul_assoc])
      ((intervalIntegrable_pow_mul_log_pow_arctan_div 0 1 2).congr fun _ _ ↦ by
        simp only [pow_zero, one_mul, pow_one]),
    eval_integral_log_mul_arctan_sq_div_one_add_sq]
  congr 1
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hmul_eq :
        (∫ x in (0 : ℝ)..1, x ^ (2 * k - 2 * j) * (Real.log x * (Real.arctan x) ^ 2)) =
          ∫ x in (0 : ℝ)..1, x ^ (2 * (k - j)) * (Real.arctan x) ^ 2 * Real.log x :=
      intervalIntegral.integral_congr fun _ _ ↦ by
        rw [show 2 * k - 2 * j = 2 * (k - j) by omega]; ring
    rw [hmul_eq, integral_pow_two_mul_mul_arctan_sq_mul_log (k - j)]
    have hkj : ((k - j : ℕ) : ℝ) = (k : ℝ) - (j : ℝ) := Nat.cast_sub hj.2
    have hden : 2 * ((k : ℝ) - (j : ℝ)) + 1 = 2 * (k : ℝ) - 2 * (j : ℝ) + 1 := by ring
    have hs1 :
        (∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((2 * ((k - j : ℕ) : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                fracHarmonic ((2 * ((k - j : ℕ) : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
              (2 + 2 * ((k - j : ℕ) : ℝ) - 2 * (j' : ℝ)))) =
          ∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
              (2 * (k : ℝ) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ))) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hA : (2 * ((k : ℝ) - (j : ℝ)) - 2 * (j' : ℝ) - 1) / 4 =
          (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4 := by ring
      have hB : (2 * ((k : ℝ) - (j : ℝ)) - 2 * (j' : ℝ) + 1) / 4 =
          (2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4 := by ring
      have hC : 2 + 2 * ((k : ℝ) - (j : ℝ)) - 2 * (j' : ℝ) =
          2 * (k : ℝ) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ) := by ring
      rw [hkj, hA, hB, hC]
    have hs2 :
        (∑ j' ∈ Finset.Icc 1 (k - j),
            (-1 : ℝ) ^ (j' + 1) / (64 * (((k - j : ℕ) : ℝ) + 1 - (j' : ℝ)) ^ 2) *
              (-4 * Real.pi +
                4 * Real.polygamma 0 ((2 * ((k - j : ℕ) : ℝ) + 5 - 2 * (j' : ℝ)) / 4) -
                4 * Real.polygamma 0 ((2 * ((k - j : ℕ) : ℝ) + 3 - 2 * (j' : ℝ)) / 4) -
                2 * (((k - j : ℕ) : ℝ) + 1 - (j' : ℝ)) *
                  Real.polygamma 1 ((2 * ((k - j : ℕ) : ℝ) + 5 - 2 * (j' : ℝ)) / 4) +
                2 * (((k - j : ℕ) : ℝ) + 1 - (j' : ℝ)) *
                  Real.polygamma 1 ((2 * ((k - j : ℕ) : ℝ) + 3 - 2 * (j' : ℝ)) / 4))) =
          ∑ j' ∈ Finset.Icc 1 (k - j),
            (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
              (-4 * Real.pi +
                4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                  Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) +
                2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                  Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hA : (2 * ((k : ℝ) - (j : ℝ)) + 5 - 2 * (j' : ℝ)) / 4 =
          (2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 := by ring
      have hB : (2 * ((k : ℝ) - (j : ℝ)) + 3 - 2 * (j' : ℝ)) / 4 =
          (2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 := by ring
      have hC : ((k : ℝ) - (j : ℝ)) + 1 - (j' : ℝ) = (k : ℝ) + 1 - (j : ℝ) - (j' : ℝ) := by ring
      rw [hkj, hA, hB, hC]
    have hs3 :
        (∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((2 * ((k - j : ℕ) : ℝ) - 1 - 2 * (j' : ℝ)) / 4) -
                fracHarmonic ((2 * ((k - j : ℕ) : ℝ) + 1 - 2 * (j' : ℝ)) / 4)) /
              (8 * (((k - j : ℕ) : ℝ) + 1 - (j' : ℝ))))) =
          ∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
              (8 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)))) := by
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      have hA : (2 * ((k : ℝ) - (j : ℝ)) - 1 - 2 * (j' : ℝ)) / 4 =
          (2 * (k : ℝ) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 := by ring
      have hB : (2 * ((k : ℝ) - (j : ℝ)) + 1 - 2 * (j' : ℝ)) / 4 =
          (2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4 := by ring
      have hC : ((k : ℝ) - (j : ℝ)) + 1 - (j' : ℝ) = (k : ℝ) + 1 - (j : ℝ) - (j' : ℝ) := by ring
      rw [hkj, hA, hB, hC]
    rw [hs1, hs2, hs3, hkj, hden]; ring
  · ring

/-- Explicit integral form of Lemma `\label{PTH5}` (`\eqref{EQPTH5}`) for
$\int_0^1 \frac{x^{2k} \ln x (\arctan x)^2}{1 + x^2}\,dx$. -/
theorem integral_pow_two_mul_mul_log_mul_arctan_sq_div_one_add_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k) * Real.log x * (Real.arctan x) ^ 2 / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k,
        (-1 : ℝ) ^ (j + 1) / (2 * (k : ℝ) - 2 * (j : ℝ) + 1) *
          (-Real.pi ^ 2 / 16 +
            ((k : ℝ) - (j : ℝ)) / (2 * (k : ℝ) - 2 * (j : ℝ) + 1) *
              (Real.pi ^ 2 / 8 -
                (-1 : ℝ) ^ (k - j) * (2 * DirichletBeta.catalanConstant) +
                (-1 : ℝ) ^ (k - j) / 2 * Real.pi * Real.log 2 -
                ∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) - 1) / 4) -
                      fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 2 * (j' : ℝ) + 1) / 4)) /
                    (2 * (k : ℝ) + 2 - 2 * (j : ℝ) - 2 * (j' : ℝ)))) -
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k - j),
                  (-1 : ℝ) ^ (j' + 1) / (64 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) ^ 2) *
                    (-4 * Real.pi +
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      4 * Real.polygamma 0 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                        Real.polygamma 1 ((2 * (k : ℝ) + 5 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) +
                      2 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ)) *
                        Real.polygamma 1 ((2 * (k : ℝ) + 3 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4))) +
                (-1 : ℝ) ^ (k - j) / 96 *
                  (3 * Real.pi ^ 3 + 6 * Real.pi * (Real.log 2) ^ 2 - 192 * paperW3)) +
            2 *
              ((∑ j' ∈ Finset.Icc 1 (k - j), (-1 : ℝ) ^ (j' + 1) *
                  ((Real.pi +
                      fracHarmonic ((2 * (k : ℝ) - 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4) -
                      fracHarmonic ((2 * (k : ℝ) + 1 - 2 * (j : ℝ) - 2 * (j' : ℝ)) / 4)) /
                    (8 * ((k : ℝ) + 1 - (j : ℝ) - (j' : ℝ))))) +
                (-1 : ℝ) ^ (k - j) *
                  ((4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) / 8)))) +
        (-1 : ℝ) ^ k *
          ((-3 * DirichletBeta.catalanConstant * Real.pi ^ 2 +
            24 * (DirichletBeta.dirichletBeta 4).re) / 48) := by
  have h := (paperI_add_eq_integral (2 * k) 2 1 1).symm.trans (lemma_PTH5 k)
  simpa only [pow_one] using h

end Papers.arxiv_2308_01583
