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
import Papers.arxiv_2308_01583.LogIntegrals
import Papers.arxiv_2308_01583.PolylogBase

/-!
# Partial-Fraction Decompositions and Lemma `PTH1` in Section 2

Formalization of the partial-fraction decomposition `\label{DXSCF}` and Lemma `\label{PTH1}` from
Section 2 of Xiaoyu Liu and Xinhua Xiong, *Values and recurrence relations for integrals of
powers of arctan and logarithm and associated Euler-like sums*
(`1-6.05.tex`, `arXiv:2308.01583v1`, lines 213–240; public-domain
dedication `CC0 1.0`), together with unit-interval auxiliary integral evaluations used across
Section 2:

* Partial-fraction decompositions `\eqref{DXSCF}` (lines 234–240):
  `pow_two_mul_add_one_div_one_add_sq` for $x^{2k+1} / (1 + x^2)$ and
  `pow_two_mul_add_two_div_one_add_sq` for $x^{2k+2} / (1 + x^2)$.
* Lemma `\label{PTH1}` (lines 213–224): closed forms `lemma_PTH1_even` (`\eqref{EQPTH1.1}`) and
  `lemma_PTH1_odd` (`\eqref{EQPTH1.2}`) for $I(2k+2, 2, 0, 0)$ and $I(2k+3, 2, 0, 0)$, together with
  their explicit integral forms `integral_pow_two_mul_mul_arctan_sq` and
  `integral_pow_two_mul_add_one_mul_arctan_sq`.

## Main declarations

- `Papers.arxiv_2308_01583.pow_two_mul_add_one_div_one_add_sq`,
  `Papers.arxiv_2308_01583.pow_two_mul_add_two_div_one_add_sq`
- `Papers.arxiv_2308_01583.lemma_PTH1_even`, `Papers.arxiv_2308_01583.lemma_PTH1_odd`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_mul_arctan_sq`,
  `Papers.arxiv_2308_01583.integral_pow_two_mul_add_one_mul_arctan_sq`

## Source correspondence

- `1-6.05.tex` (`arXiv:2308.01583v1`), Section 2 (lines 213–240):
  - Lines 234–240: `pow_two_mul_add_one_div_one_add_sq`,
    `pow_two_mul_add_two_div_one_add_sq`.
  - Lemma `\label{PTH1}` (lines 213–224, `\eqref{EQPTH1.1}`–`\eqref{EQPTH1.2}`): `lemma_PTH1_even`,
    `lemma_PTH1_odd`, `integral_pow_two_mul_mul_arctan_sq`,
    `integral_pow_two_mul_add_one_mul_arctan_sq`.

## Formalization Notes

None (the partial-fraction identities `\eqref{DXSCF}` and the closed forms `\eqref{EQPTH1.1}`–
`\eqref{EQPTH1.2}` hold unconditionally for all $k \in \mathbb{N}$).
-/

@[expose] public section

namespace Papers.arxiv_2308_01583

open Filter MeasureTheory Set PaperLib
open Complex (I)
open MultipleZeta (multiplePolylog)
open scoped Topology

/-! ### Partial-Fraction Decompositions (`\label{DXSCF}`, Lines 234–240) -/

/-- Partial-fraction decomposition `\eqref{DXSCF}` for odd powers ($a = 2k$):
$\frac{x^{2k+1}}{1 + x^2} = \sum_{j=1}^k (-1)^{j+1} x^{2k+1-2j} + (-1)^k \frac{x}{1 + x^2}$. -/
theorem pow_two_mul_add_one_div_one_add_sq (k : ℕ) (x : ℝ) :
    x ^ (2 * k + 1) / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 1 - 2 * j)) +
        (-1 : ℝ) ^ k * (x / (1 + x ^ 2)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit :
        (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) * x ^ (2 * (k + 1) + 1 - 2 * j)) =
          x ^ (2 * k + 1) -
            ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 1 - 2 * j) := by
      have h1 : 1 ∈ Finset.Icc 1 (k + 1) := Finset.left_mem_Icc.mpr (Nat.succ_pos k)
      rw [← Finset.add_sum_erase _ _ h1]
      have herase : (Finset.Icc 1 (k + 1)).erase 1 = Finset.Icc 2 (k + 1) := by
        ext j; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [herase]
      have hbij :
          (∑ j ∈ Finset.Icc 2 (k + 1), (-1 : ℝ) ^ (j + 1) * x ^ (2 * (k + 1) + 1 - 2 * j)) =
            ∑ j' ∈ Finset.Icc 1 k, -((-1 : ℝ) ^ (j' + 1) * x ^ (2 * k + 1 - 2 * j')) := by
        refine Finset.sum_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro j₁ hj₁ j₂ hj₂ h; simp only [Finset.mem_Icc] at hj₁ hj₂; omega
        · intro j' hj'; simp only [Finset.mem_Icc] at hj'
          refine ⟨j' + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have hexp1 : j + 1 = (j - 1 + 1) + 1 := by omega
          have hexp2 : 2 * (k + 1) + 1 - 2 * j = 2 * k + 1 - 2 * (j - 1) := by omega
          rw [hexp1, hexp2, pow_succ]; ring
      rw [hbij, Finset.sum_neg_distrib, show 2 * (k + 1) + 1 - 2 * 1 = 2 * k + 1 by omega]
      ring
    rw [hsplit]
    have hstep :
        x ^ (2 * (k + 1) + 1) / (1 + x ^ 2) =
          x ^ (2 * k + 1) - x ^ (2 * k + 1) / (1 + x ^ 2) := by
      have hden : 1 + x ^ 2 ≠ 0 := by positivity
      field_simp [hden]; ring
    rw [hstep, ih, pow_succ (-1 : ℝ) k]; ring

/-- Partial-fraction decomposition `\eqref{DXSCF}` for even powers ($a = 2k + 1$):
$\frac{x^{2k+2}}{1 + x^2} = \sum_{j=1}^{k+1} (-1)^{j+1} x^{2k+2-2j} + (-1)^{k+1} \frac{1}{1 + x^2}$.
-/
theorem pow_two_mul_add_two_div_one_add_sq (k : ℕ) (x : ℝ) :
    x ^ (2 * k + 2) / (1 + x ^ 2) =
      (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 2 - 2 * j)) +
        (-1 : ℝ) ^ (k + 1) * (1 / (1 + x ^ 2)) := by
  have hodd := congrArg (fun t : ℝ ↦ x * t) (pow_two_mul_add_one_div_one_add_sq k x)
  have hlhs : x * (x ^ (2 * k + 1) / (1 + x ^ 2)) = x ^ (2 * k + 2) / (1 + x ^ 2) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ']; ring
  rw [hlhs, mul_add, Finset.mul_sum] at hodd
  have hsum :
      (∑ j ∈ Finset.Icc 1 k, x * ((-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 1 - 2 * j))) =
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 2 - 2 * j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [show 2 * k + 2 - 2 * j = (2 * k + 1 - 2 * j) + 1 by omega, pow_succ']; ring
  have htop :
      (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 2 - 2 * j)) =
        (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 2 - 2 * j)) +
          (-1 : ℝ) ^ (k + 2) * x ^ (2 * k + 2 - 2 * (k + 1)) :=
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le k)) _
  rw [htop, ← hsum, hodd]
  have hden : 1 + x ^ 2 ≠ 0 := by positivity
  have h0 : 2 * k + 2 - 2 * (k + 1) = 0 := by omega
  rw [h0, pow_zero, mul_one, show k + 2 = (k + 1) + 1 by omega, pow_succ (-1 : ℝ) (k + 1),
    pow_succ (-1 : ℝ) k]
  field_simp [hden]; ring

/-! ### Auxiliary Unit-Interval Evaluations -/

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

private lemma mem_Ioo_pi_div_two_of_mem_uIcc {θ : ℝ} (hθ : θ ∈ uIcc (0 : ℝ) (Real.pi / 4)) :
    θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  rw [uIcc_of_le (by positivity)] at hθ
  exact ⟨by linarith [Real.pi_pos, hθ.1], by linarith [Real.pi_pos, hθ.2]⟩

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

/-- Auxiliary moment-arctan integral $\int_0^1 x^m \arctan x\,dx$. -/
theorem eval_integral_pow_mul_arctan (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * Real.arctan x =
      (Real.pi + fracHarmonic (((m : ℝ) - 2) / 4) - fracHarmonic ((m : ℝ) / 4)) /
        (4 * (1 + (m : ℝ))) := by
  let v : ℝ → ℝ := fun x ↦ x ^ (m + 1) / ((m : ℝ) + 1)
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt v (x ^ m) x := fun x _ ↦ by
    refine ((hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)).congr_deriv ?_
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; field_simp [hm1]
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

/-- Auxiliary evaluation $\int_0^1 \frac{\arctan x}{1 + x^2}\,dx = \frac{\pi^2}{32}$. -/
theorem eval_integral_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.arctan x / (1 + x ^ 2) = Real.pi ^ 2 / 32 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.arctan x / (1 + x ^ 2)) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 1
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ 1 / 2 * (Real.arctan t) ^ 2) (Real.arctan x / (1 + x ^ 2)) x :=
    fun x _ ↦ by
      refine (((Real.hasDerivAt_arctan x).pow 2).const_mul (1 / 2)).congr_deriv ?_
      simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, Real.arctan_one, Real.arctan_zero]
  ring

/-- Auxiliary evaluation $\int_0^1 \frac{(\arctan x)^2}{1 + x^2}\,dx = \frac{\pi^3}{192}$. -/
theorem eval_integral_arctan_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, (Real.arctan x) ^ 2 / (1 + x ^ 2) = Real.pi ^ 3 / 192 := by
  have hint : IntervalIntegrable (fun x : ℝ ↦ (Real.arctan x) ^ 2 / (1 + x ^ 2)) volume 0 1 := by
    simpa using intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 2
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
  rw [Function.comp_apply, Real.arctan_tan hI.1 hI.2, div_eq_mul_inv,
    Real.inv_one_add_tan_sq hcos, Real.tan_eq_sin_div_cos]
  field_simp [hcos]

/-- Auxiliary evaluation $\int_0^1 \frac{x \arctan x}{1 + x^2}\,dx$. -/
theorem eval_integral_mul_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * Real.arctan x / (1 + x ^ 2) =
      1 / 8 * (4 * DirichletBeta.catalanConstant - Real.pi * Real.log 2) := by
  have hsub := integral_arctan_pow_mul_div_one_add_sq_eq 1
  simp only [pow_one] at hsub
  have hint_tan : IntervalIntegrable (fun θ : ℝ ↦ θ * Real.tan θ) volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (continuousOn_id.mul (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'))
  have hint_lcos : IntervalIntegrable (fun θ : ℝ ↦ -Real.log (Real.cos θ)) volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      (ContinuousOn.log (by fun_prop) fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne').neg
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ by
      have hI := mem_Ioo_pi_div_two_of_mem_uIcc hθ
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
      have hd_log : HasDerivAt (fun t : ℝ ↦ -Real.log (Real.cos t)) (Real.tan θ) θ :=
        (((Real.hasDerivAt_cos θ).log hcos).neg).congr_deriv (by rw [Real.tan_eq_sin_div_cos]; ring)
      refine ((hasDerivAt_id θ).mul hd_log).congr_deriv ?_
      simp only [id_eq, one_mul])
    (hint_lcos.add hint_tan)
  rw [intervalIntegral.integral_add hint_lcos hint_tan, intervalIntegral.integral_neg,
    Pi.mul_apply, Pi.mul_apply, id_eq, Real.cos_zero, Real.log_one, neg_zero, mul_zero, sub_zero,
    Real.cos_pi_div_four] at hibp
  have hlog_pi4 : Real.log (Real.sqrt 2 / 2) = -(Real.log 2 / 2) := by
    rw [Real.log_div (Real.sqrt_pos.mpr zero_lt_two).ne' two_ne_zero, Real.log_sqrt zero_le_two]
    ring
  rw [hsub, show (∫ θ in (0 : ℝ)..Real.pi / 4, θ * Real.tan θ) =
      Real.pi / 4 * -Real.log (Real.sqrt 2 / 2) +
        ∫ θ in (0 : ℝ)..Real.pi / 4, Real.log (Real.cos θ) by linarith [hibp],
    hlog_pi4, integral_log_cos_zero_pi_div_four]
  ring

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

/-- Auxiliary evaluation $\int_0^1 \frac{x (\arctan x)^2}{1 + x^2}\,dx$. -/
theorem eval_integral_mul_arctan_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, x * (Real.arctan x) ^ 2 / (1 + x ^ 2) =
      1 / 64 * (16 * DirichletBeta.catalanConstant * Real.pi - Real.pi ^ 2 * Real.log 4 -
        21 * (riemannZeta 3).re) := by
  have hsub := integral_arctan_pow_mul_div_one_add_sq_eq 2
  have hint_tan : IntervalIntegrable (fun θ : ℝ ↦ θ ^ 2 * Real.tan θ) volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      ((continuousOn_id.pow 2).mul (Real.continuousOn_tan.mono fun θ hθ ↦ (Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩).ne'))
  have hint_lcos : IntervalIntegrable (fun θ : ℝ ↦ 2 * θ * (-Real.log (Real.cos θ)))
      volume 0 (Real.pi / 4) := ContinuousOn.intervalIntegrable_of_Icc (by positivity)
    ((continuousOn_const.mul continuousOn_id).mul (ContinuousOn.log (by fun_prop) fun θ hθ ↦
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos],
        by linarith [hθ.2, Real.pi_pos]⟩).ne').neg)
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun θ hθ ↦ by
      have hI := mem_Ioo_pi_div_two_of_mem_uIcc hθ
      have hcos : Real.cos θ ≠ 0 := (Real.cos_pos_of_mem_Ioo hI).ne'
      have hd1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * θ) θ := by
        simpa using hasDerivAt_pow 2 θ
      have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.log (Real.cos t)) (Real.tan θ) θ :=
        (((Real.hasDerivAt_cos θ).log hcos).neg).congr_deriv (by rw [Real.tan_eq_sin_div_cos]; ring)
      refine (hd1.mul hd2).congr_deriv ?_; ring)
    (hint_lcos.add hint_tan)
  rw [intervalIntegral.integral_add hint_lcos hint_tan, Pi.mul_apply, Pi.mul_apply,
    zero_pow two_ne_zero, Real.cos_zero, Real.log_one, neg_zero, zero_mul, sub_zero,
    Real.cos_pi_div_four] at hibp
  have hint_2cos : IntervalIntegrable (fun θ : ℝ ↦ θ * Real.log (2 * Real.cos θ))
      volume 0 (Real.pi / 4) := ContinuousOn.intervalIntegrable_of_Icc (by positivity)
    (continuousOn_id.mul (ContinuousOn.log (by fun_prop) fun θ hθ ↦ by
      have hcp := Real.cos_pos_of_mem_Ioo (x := θ)
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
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
    rw [show ((2 : ℝ) : ℂ) = (2 : ℂ) by rfl]
    ring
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
      have hcp := Real.cos_pos_of_mem_Ioo (x := θ)
        ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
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
  rw [hsub, show (∫ θ in (0 : ℝ)..Real.pi / 4, θ ^ 2 * Real.tan θ) =
      (Real.pi / 4) ^ 2 * - -(Real.log 2 / 2) -
        -2 * ((∫ θ in (0 : ℝ)..Real.pi / 4, θ * Real.log (2 * Real.cos θ)) -
          Real.log 2 * (((Real.pi / 4) ^ 2 - 0 ^ 2) / 2)) by linarith [hibp],
    hint_2cos_val, hlog4]
  ring

/-- Auxiliary moment-log-arctan integral $\int_0^1 x^m \log x \arctan x\,dx$. -/
theorem eval_integral_pow_mul_log_mul_arctan (m : ℕ) :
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
      ((m : ℝ) + 1)).sub ((hasDerivAt_pow (m + 1) x).div_const
        (((m : ℝ) + 1) ^ 2))).congr_deriv ?_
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
    have hlog := tendsto_pow_mul_log_nhdsGT_zero (Nat.succ_pos m)
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (m + 1)) (𝓝[>] 0) (𝓝 0) :=
      ((continuous_pow (m + 1) (M := ℝ)).continuousAt (x := 0) |>.tendsto.mono_left
        nhdsWithin_le_nhds).trans_eq (congrArg 𝓝 (zero_pow (Nat.succ_ne_zero m)))
    have hv0 : Tendsto v (𝓝[>] 0) (𝓝 0) :=
      ((hlog.div_const ((m : ℝ) + 1)).sub (hpow.div_const (((m : ℝ) + 1) ^ 2))).trans_eq
        (congrArg 𝓝 (by ring))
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

private lemma integral_log_pow_mul_arctan_pow_div_one_add_sq_eq (p : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.log x * (Real.arctan x) ^ p / (1 + x ^ 2) =
      ∫ θ in (0 : ℝ)..Real.pi / 4, θ ^ p * Real.log (Real.tan θ) := by
  have h := integral_zero_one_div_one_add_sq_eq_tan (fun x ↦ Real.log x * (Real.arctan x) ^ p)
  rw [h]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun θ hθ ↦ ?_)
  rw [uIoc_of_le (by positivity)] at hθ
  have hI : θ ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
  rw [Real.arctan_tan hI.1 hI.2]; ring

/-- Auxiliary evaluation $\int_0^1 \frac{\log x \arctan x}{1 + x^2}\,dx$. -/
theorem eval_integral_log_mul_arctan_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.log x * Real.arctan x / (1 + x ^ 2) =
      1 / 16 * (-4 * DirichletBeta.catalanConstant * Real.pi + 7 * (riemannZeta 3).re) := by
  have h := integral_log_pow_mul_arctan_pow_div_one_add_sq_eq 1
  simp only [pow_one] at h
  rw [h, integral_mul_log_tan_zero_pi_div_four]; ring

/-- Auxiliary evaluation $\int_0^1 \frac{\log x (\arctan x)^2}{1 + x^2}\,dx$. -/
theorem eval_integral_log_mul_arctan_sq_div_one_add_sq :
    ∫ x in (0 : ℝ)..1, Real.log x * (Real.arctan x) ^ 2 / (1 + x ^ 2) =
      -DirichletBeta.catalanConstant * Real.pi ^ 2 / 16 +
        (DirichletBeta.dirichletBeta 4).re / 2 := by
  rw [integral_log_pow_mul_arctan_pow_div_one_add_sq_eq 2,
    integral_sq_mul_log_tan_zero_pi_div_four]

private lemma complex_add_mul_I_mul (a b c d : ℝ) :
    ((a : ℂ) + (b : ℂ) * I) * ((c : ℂ) + (d : ℂ) * I) =
      ((a * c - b * d : ℝ) : ℂ) + ((a * d + b * c : ℝ) : ℂ) * I := by
  apply Complex.ext <;> [rw [Complex.mul_re]; rw [Complex.mul_im]] <;> simp

private lemma complex_log_of_re_im {z : ℂ} {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi)
    (hre : z.re = r * Real.cos θ) (him : z.im = r * Real.sin θ) :
    Complex.log z = (Real.log r : ℂ) + (θ : ℂ) * I := by
  have hz : z = (r : ℂ) * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * I) := by
    rw [Complex.ext_iff, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; constructor <;>
      (simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, hre, him]; ring)
  have hnorm : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact Complex.ext
    (by rw [Complex.log_re, hnorm, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
    (by rw [Complex.log_im, hz, Complex.arg_mul_cos_add_sin_mul_I hr hθ, Complex.add_im,
          Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.I_re, Complex.I_im]; ring)

/-- Auxiliary evaluation $\int_0^{\pi/4} (\log(2 \cos u))^2\,du$. -/
theorem eval_integral_log_two_mul_cos_sq_zero_pi_div_four :
    ∫ u in (0 : ℝ)..Real.pi / 4, (Real.log (2 * Real.cos u)) ^ 2 =
      paperW3 + 1 / 2 * DirichletBeta.catalanConstant * Real.log 2 - 7 / 384 * Real.pi ^ 3 -
        1 / 32 * Real.pi * (Real.log 2) ^ 2 := by
  let w : ℝ → ℂ := fun u ↦ (1 + Complex.exp (I * (2 * (u : ℂ))))⁻¹
  have hw_eq : ∀ u : ℝ, 1 + Complex.exp (I * (2 * (u : ℂ))) =
      ((2 * Real.cos u : ℝ) : ℂ) * Complex.exp (I * (u : ℂ)) := fun u ↦ by
    rw [show I * (2 * (u : ℂ)) = ((2 * u : ℝ) : ℂ) * I by push_cast; ring,
      mul_comm I (u : ℂ), Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I,
      Real.cos_two_mul, Real.sin_two_mul]
    apply Complex.ext <;>
      (simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, Complex.mul_re,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]; ring)
  have hw_polar : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4),
      w u = (((2 * Real.cos u)⁻¹ : ℝ) : ℂ) * Complex.exp (I * ((-u : ℝ) : ℂ)) := fun u hu ↦ by
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    dsimp only [w]
    rw [hw_eq, mul_inv, ← Complex.ofReal_inv, ← Complex.exp_neg]
    congr 2; push_cast; ring
  have hw_norm : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4), ‖w u‖ ≤ (Real.sqrt 2)⁻¹ := fun u hu ↦ by
    have hcos : Real.sqrt 2 / 2 ≤ Real.cos u := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hu.1 (by linarith [Real.pi_pos]) hu.2
    have h2cos_nonneg : 0 ≤ (2 * Real.cos u)⁻¹ :=
      inv_nonneg.mpr (by linarith [Real.sqrt_pos.mpr zero_lt_two])
    rw [hw_polar u hu, norm_mul, Complex.norm_real, Real.norm_of_nonneg h2cos_nonneg,
      mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact inv_anti₀ (by positivity) (by linarith)
  have hw_lt_one : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4), ‖w u‖ < 1 := fun u hu ↦
    (hw_norm u hu).trans_lt (inv_lt_one_of_one_lt₀ (by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)))
  have hw_ne : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4), w u ≠ 0 := fun u hu ↦ by
    rw [hw_polar u hu]
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
  have hw_sub : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4),
      1 - w u = Complex.exp (I * (2 * (u : ℂ))) * w u := fun u hu ↦ by
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    have hne : 1 + Complex.exp (I * (2 * (u : ℂ))) ≠ 0 := by
      rw [hw_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
    dsimp only [w]
    rw [show I * (2 * (u : ℂ)) = I * (u : ℂ) * 2 by ring] at hne ⊢
    field_simp [hne]; ring
  have hw_slit : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4), w u ∈ Complex.slitPlane := fun u hu ↦ by
    refine Or.inl ?_
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    rw [hw_polar u hu, mul_comm I, Complex.exp_ofReal_mul_I, Real.cos_neg]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact mul_pos (inv_pos.mpr (by positivity)) hcos
  have h1w_slit : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4), 1 - w u ∈ Complex.slitPlane := fun u hu ↦ by
    refine Or.inl ?_
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    rw [hw_sub u hu, hw_polar u hu, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc,
      ← Complex.exp_add, show I * (2 * (u : ℂ)) + I * ((-u : ℝ) : ℂ) = ((u : ℝ) : ℂ) * I by
        push_cast; ring, Complex.exp_ofReal_mul_I]
    simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact mul_pos (inv_pos.mpr (by positivity)) hcos
  have hlog_w : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4),
      Complex.log (w u) = ((-Real.log (2 * Real.cos u) : ℝ) : ℂ) + ((-u : ℝ) : ℂ) * I :=
    fun u hu ↦ by
      have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [hw_polar u hu,
        complex_log_of_re_im (r := (2 * Real.cos u)⁻¹) (θ := -u) (by positivity)
          ⟨by linarith [hu.2, Real.pi_pos], by linarith [hu.1, Real.pi_pos]⟩
          (by rw [mul_comm I, Complex.exp_ofReal_mul_I]
              simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im]
              ring)
          (by rw [mul_comm I, Complex.exp_ofReal_mul_I]
              simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.I_re, Complex.I_im]
              ring),
        Real.log_inv, Complex.ofReal_neg]
  have hlog_1w : ∀ u ∈ Icc (0 : ℝ) (Real.pi / 4),
      Complex.log (1 - w u) = ((-Real.log (2 * Real.cos u) : ℝ) : ℂ) + ((u : ℝ) : ℂ) * I :=
    fun u hu ↦ by
      have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [hw_sub u hu, hw_polar u hu, ← mul_assoc, mul_comm (Complex.exp _) _, mul_assoc,
        ← Complex.exp_add, show I * (2 * (u : ℂ)) + I * ((-u : ℝ) : ℂ) = ((u : ℝ) : ℂ) * I by
          push_cast; ring,
        complex_log_of_re_im (r := (2 * Real.cos u)⁻¹) (θ := u) (by positivity)
          ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
          (by rw [Complex.exp_ofReal_mul_I, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
                Complex.ofReal_im]; ring)
          (by rw [Complex.exp_ofReal_mul_I, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
                Complex.ofReal_re]; ring),
        Real.log_inv, Complex.ofReal_neg]
  let Φc : ℝ → ℂ := fun u ↦
    1 / 3 * (Complex.log (w u)) ^ 3 + 2 * multiplePolylog [3] (w u) -
      2 * Complex.log (w u) * multiplePolylog [2] (w u) -
      (Complex.log (w u)) ^ 2 * Complex.log (1 - w u)
  let Φ : ℝ → ℝ := fun u ↦ (Φc u).im
  have hw_cont : ContinuousOn w (Icc 0 (Real.pi / 4)) := by
    refine ContinuousOn.inv₀ (by fun_prop) fun u hu h ↦ ?_
    have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
      ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
    rw [hw_eq] at h
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _) h
  have hΦ_cont : ContinuousOn Φ (Icc 0 (Real.pi / 4)) := by
    refine Complex.continuous_im.continuousOn.comp ?_ fun _ _ ↦ mem_univ _
    have hlw : ContinuousOn (fun u ↦ Complex.log (w u)) (Icc 0 (Real.pi / 4)) :=
      hw_cont.clog hw_slit
    have hl1w : ContinuousOn (fun u ↦ Complex.log (1 - w u)) (Icc 0 (Real.pi / 4)) :=
      (continuousOn_const.sub hw_cont).clog h1w_slit
    have hli3 : ContinuousOn (fun u ↦ multiplePolylog [3] (w u)) (Icc 0 (Real.pi / 4)) :=
      (MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one (by decide) 0).comp
        hw_cont fun u hu ↦
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hw_lt_one u hu).le)
    have hli2 : ContinuousOn (fun u ↦ multiplePolylog [2] (w u)) (Icc 0 (Real.pi / 4)) :=
      (MultipleZeta.continuousOn_multiplePolylog_cons_replicate_one le_rfl 0).comp
        hw_cont fun u hu ↦
          Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hw_lt_one u hu).le)
    exact (((continuousOn_const.mul (hlw.pow 3)).add (continuousOn_const.mul hli3)).sub
      ((continuousOn_const.mul hlw).mul hli2)).sub ((hlw.pow 2).mul hl1w)
  have hΦ_deriv : ∀ u ∈ Ioo (0 : ℝ) (Real.pi / 4),
      HasDerivAt Φ (-2 * ((Real.log (2 * Real.cos u)) ^ 2 - u ^ 2)) u := fun u hu ↦ by
    have huI : u ∈ Icc (0 : ℝ) (Real.pi / 4) := ⟨hu.1.le, hu.2.le⟩
    have h1exp : 1 + Complex.exp (I * (2 * (u : ℂ))) ≠ 0 := by
      have hcos : 0 < Real.cos u := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hu.1, Real.pi_pos], by linarith [hu.2, Real.pi_pos]⟩
      rw [hw_eq]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) (Complex.exp_ne_zero _)
    have hdw : HasDerivAt w (-2 * I * w u * (1 - w u)) u := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + Complex.exp (I * (2 * (t : ℂ))))
          (2 * I * Complex.exp (I * (2 * (u : ℂ)))) u := by
        have hd0 :=
          (((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul 2).const_mul I).cexp.const_add (1 : ℂ)
        refine hd0.congr_deriv ?_; simp only [Complex.ofRealCLM_apply, Complex.ofReal_one]; ring
      refine (hd1.inv h1exp).congr_deriv ?_
      rw [hw_sub u huI]; dsimp only [w]; field_simp [h1exp]
    have hdlw : HasDerivAt (fun t ↦ Complex.log (w t)) (-2 * I * (1 - w u)) u := by
      refine (hdw.clog_real (hw_slit u huI)).congr_deriv ?_
      have hwn := hw_ne u huI; field_simp [hwn]
    have hdl1w : HasDerivAt (fun t ↦ Complex.log (1 - w t)) (2 * I * w u) u := by
      have h1wn : 1 - w u ≠ 0 := by
        rw [hw_sub u huI]; exact mul_ne_zero (Complex.exp_ne_zero _) (hw_ne u huI)
      refine ((hdw.const_sub (1 : ℂ)).clog_real (h1w_slit u huI)).congr_deriv ?_
      field_simp [h1wn]
    have hdli3 : HasDerivAt (fun t ↦ multiplePolylog [3] (w t))
        (-2 * I * (1 - w u) * multiplePolylog [2] (w u)) u := by
      have hd := (MultipleZeta.hasDerivAt_multiplePolylog_cons_replicate_one (k := 2)
        (by decide) 0 (hw_lt_one u huI) (hw_ne u huI)).scomp u hdw
      refine hd.congr_deriv ?_
      dsimp only [List.replicate_zero, smul_eq_mul]
      have hwn := hw_ne u huI; field_simp [hwn]
    have hdli2 : HasDerivAt (fun t ↦ multiplePolylog [2] (w t))
        (2 * I * (1 - w u) * Complex.log (1 - w u)) u := by
      have hd := (MultipleZeta.hasDerivAt_multiplePolylog_cons_replicate_one (k := 1)
        le_rfl 0 (hw_lt_one u huI) (hw_ne u huI)).scomp u hdw
      refine hd.congr_deriv ?_
      dsimp only [List.replicate_zero, smul_eq_mul]
      rw [show multiplePolylog [1] (w u) = multiplePolylog (List.replicate 1 1) (w u) by simp,
        MultipleZeta.multiplePolylog_replicate_one 1 (hw_lt_one u huI)]
      simp only [pow_one]
      have hwn := hw_ne u huI; field_simp [hwn]; ring
    have hdΦc : HasDerivAt Φc (-2 * I * (Complex.log (w u)) ^ 2) u := by
      dsimp only [Φc]
      have ht1 : HasDerivAt (fun t ↦ (1 / 3 : ℂ) * (Complex.log (w t)) ^ 3)
          ((Complex.log (w u)) ^ 2 * (-2 * I * (1 - w u))) u :=
        ((hdlw.pow 3).const_mul (1 / 3 : ℂ)).congr_deriv (by
          simp only [show 3 - 1 = 2 by rfl, Nat.cast_ofNat]; ring)
      have ht2 := hdli3.const_mul (2 : ℂ)
      have ht3 : HasDerivAt (fun t ↦ (2 : ℂ) * Complex.log (w t) * multiplePolylog [2] (w t))
          ((2 : ℂ) * (-2 * I * (1 - w u)) * multiplePolylog [2] (w u) +
            (2 : ℂ) * Complex.log (w u) * (2 * I * (1 - w u) * Complex.log (1 - w u))) u :=
        ((hdlw.const_mul (2 : ℂ)).mul hdli2).congr_deriv (by ring)
      have ht4 : HasDerivAt (fun t ↦ (Complex.log (w t)) ^ 2 * Complex.log (1 - w t))
          (2 * Complex.log (w u) * (-2 * I * (1 - w u)) * Complex.log (1 - w u) +
            (Complex.log (w u)) ^ 2 * (2 * I * w u)) u :=
        (((hdlw.pow 2).mul hdl1w)).congr_deriv (by
          simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.cast_ofNat, Pi.pow_apply])
      have hsum := ((ht1.add ht2).sub ht3).sub ht4
      exact hsum.congr_deriv (by ring)
    refine (Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hdΦc).congr_deriv ?_
    simp only [Complex.imCLM_apply]
    rw [hlog_w u huI, sq, complex_add_mul_I_mul,
      show (-2 : ℂ) * I = ((0 : ℝ) : ℂ) + ((-2 : ℝ) : ℂ) * I by push_cast; ring,
      complex_add_mul_I_mul, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.ofReal_re, Complex.I_re, Complex.I_im]
    ring
  have hint_sq : IntervalIntegrable (fun u : ℝ ↦ (Real.log (2 * Real.cos u)) ^ 2)
      volume 0 (Real.pi / 4) :=
    ContinuousOn.intervalIntegrable_of_Icc (by positivity)
      ((ContinuousOn.log (by fun_prop) fun u (hθ : u ∈ Icc (0 : ℝ) (Real.pi / 4)) ↦ by
        have hcp := Real.cos_pos_of_mem_Ioo (x := u)
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        positivity).pow 2)
  have hint_u2 : IntervalIntegrable (fun u : ℝ ↦ u ^ 2) volume 0 (Real.pi / 4) :=
    (continuous_pow 2).intervalIntegrable 0 (Real.pi / 4)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by positivity) hΦ_cont
    hΦ_deriv ((hint_sq.sub hint_u2).const_mul (-2))
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint_sq hint_u2,
    integral_pow] at hftc
  have hΦ0 : Φ 0 = 0 := by
    have hw0 : w 0 = ((1 / 2 : ℝ) : ℂ) := by dsimp only [w]; norm_num
    dsimp only [Φ, Φc]
    rw [hw0, show (1 : ℂ) - ((1 / 2 : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      MultipleZeta.multiplePolylog_singleton_ofReal,
      MultipleZeta.multiplePolylog_singleton_ofReal,
      ← Complex.ofReal_log (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    norm_num [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
  have hΦpi4 : Φ (Real.pi / 4) = -2 * paperW3 - DirichletBeta.catalanConstant * Real.log 2 +
      1 / 16 * Real.pi * (Real.log 2) ^ 2 + 3 / 64 * Real.pi ^ 3 := by
    have hmem : Real.pi / 4 ∈ Icc (0 : ℝ) (Real.pi / 4) := ⟨by positivity, le_rfl⟩
    have hwpi4 : w (Real.pi / 4) = starRingEnd ℂ ((1 + I) / 2) := by
      dsimp only [w]
      rw [show I * (2 * ((Real.pi / 4 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * I by
          push_cast; ring, Complex.exp_ofReal_mul_I, Real.cos_pi_div_two, Real.sin_pi_div_two]
      norm_num [Complex.ext_iff, Complex.inv_re, Complex.inv_im, Complex.normSq_apply, map_ofNat]
    have hlog_pi4 : Real.log (2 * Real.cos (Real.pi / 4)) = Real.log 2 / 2 := by
      rw [Real.cos_pi_div_four, show 2 * (Real.sqrt 2 / 2) = Real.sqrt 2 by ring,
        Real.log_sqrt zero_le_two]
    have hnorm1I : ‖(1 + I) / 2‖ ≤ 1 := by
      rw [norm_div, Complex.norm_ofNat]
      have hsq : ‖(1 + I : ℂ)‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      nlinarith [norm_nonneg (1 + I : ℂ)]
    have hli3 : (multiplePolylog [3] (w (Real.pi / 4))).im = -paperW3 := by
      rw [hwpi4, MultipleZeta.multiplePolylog_conj [3] ((1 + I) / 2), Complex.conj_im,
        MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 1 hnorm1I,
        show ((1 + 2 : ℕ) : ℤ) = 3 by rfl, paperW3_def]
    have hli2 : multiplePolylog [2] (w (Real.pi / 4)) =
        ((Real.pi ^ 2 / 12 - 1 / 8 * (Real.log 2) ^ 2 - Real.pi ^ 2 / 32 : ℝ) : ℂ) +
          ((-(DirichletBeta.catalanConstant - Real.pi / 8 * Real.log 2) : ℝ) : ℂ) * I := by
      rw [hwpi4, MultipleZeta.multiplePolylog_conj [2] ((1 + I) / 2),
        MultipleZeta.multiplePolylog_singleton_add_two_eq_tauCeti 0 hnorm1I,
        show ((0 + 2 : ℕ) : ℤ) = 2 by rfl]
      exact Complex.ext
        (by rw [Complex.conj_re, re_polylog_two_one_add_I_div_two, Complex.add_re,
              Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; ring)
        (by rw [Complex.conj_im, im_polylog_two_one_add_I_div_two, Complex.add_im,
              Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
              Complex.I_re, Complex.I_im]; ring)
    dsimp only [Φ, Φc]
    rw [hlog_w _ hmem, hlog_1w _ hmem, hlog_pi4, hli2,
      show (1 / 3 : ℂ) = ((1 / 3 : ℝ) : ℂ) by push_cast; norm_num,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by push_cast; norm_num]
    simp only [Complex.sub_im, Complex.add_im, Complex.add_re, Complex.mul_im, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      hli3, show (3 : ℕ) = 2 + 1 by rfl, pow_succ]
    norm_num
    ring
  rw [hΦpi4, hΦ0, show ((Real.pi / 4) ^ (2 + 1) - 0 ^ (2 + 1)) / (((2 : ℕ) : ℝ) + 1) =
    Real.pi ^ 3 / 192 by norm_num; ring] at hftc
  linarith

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

/-! ### Lemma `\label{PTH1}` (Lines 213–224) -/

/-- Lemma `\label{PTH1}` (`\eqref{EQPTH1.1}`): closed form for $I(2k + 2, 2, 0, 0)$. -/
theorem lemma_PTH1_even (k : ℕ) :
    paperI (2 * k + 2) 2 0 0 =
      1 / (2 * (2 * (k : ℝ) + 1)) *
        (Real.pi ^ 2 / 8 -
          (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) + 2))) -
          (-1 : ℝ) ^ k * (2 * DirichletBeta.catalanConstant) +
          (-1 : ℝ) ^ k * Real.pi * Real.log 2 / 2) := by
  rw [paperI_add_eq_integral (2 * k) 2 0 0]
  simp only [pow_zero, mul_one, div_one]
  rw [ibp_pow_mul_arctan_sq (2 * k)]
  have hcongr :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * Real.arctan x / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1,
          ((∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * Real.arctan x)) +
            (-1 : ℝ) ^ k * (x * Real.arctan x / (1 + x ^ 2))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpf := congrArg (fun t : ℝ ↦ t * Real.arctan x) (pow_two_mul_add_one_div_one_add_sq k x)
    rw [add_mul, Finset.sum_mul] at hpf
    calc
      x ^ (2 * k + 1) * Real.arctan x / (1 + x ^ 2)
        = x ^ (2 * k + 1) / (1 + x ^ 2) * Real.arctan x := by ring
      _ = (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 1 - 2 * j) * Real.arctan x) +
            (-1 : ℝ) ^ k * (x / (1 + x ^ 2)) * Real.arctan x := hpf
      _ = (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * Real.arctan x)) +
            (-1 : ℝ) ^ k * (x * Real.arctan x / (1 + x ^ 2)) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · ring
  have hint_sum :
      IntervalIntegrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 k,
          (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 1 - 2 * j) * Real.arctan x)) volume 0 1 :=
    intervalIntegrable_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      ((intervalIntegrable_pow_mul_log_pow_arctan (2 * k + 1 - 2 * j) 0 1).congr fun _ _ ↦ by
        simp only [pow_zero, mul_one, pow_one]).const_mul ((-1 : ℝ) ^ (j + 1))
  have hint_tail :
      IntervalIntegrable (fun x : ℝ ↦ (-1 : ℝ) ^ k * (x * Real.arctan x / (1 + x ^ 2)))
        volume 0 1 :=
    ((intervalIntegrable_pow_mul_log_pow_arctan_div 1 0 1).congr fun _ _ ↦ by
      simp only [pow_one, pow_zero, mul_one]).const_mul ((-1 : ℝ) ^ k)
  rw [hcongr, intervalIntegral.integral_add hint_sum hint_tail,
    intervalIntegral_finset_sum_fun (Finset.Icc 1 k) fun j _ ↦
      ((intervalIntegrable_pow_mul_log_pow_arctan (2 * k + 1 - 2 * j) 0 1).congr fun _ _ ↦ by
        simp only [pow_zero, mul_one, pow_one]).const_mul ((-1 : ℝ) ^ (j + 1)),
    intervalIntegral.integral_const_mul, eval_integral_mul_arctan_div_one_add_sq]
  have hsum_eval :
      (∑ i ∈ Finset.Icc 1 k,
          ∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ (i + 1) * (x ^ (2 * k + 1 - 2 * i) * Real.arctan x)) =
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
            (4 * (2 * (k : ℝ) - 2 * (j : ℝ) + 2))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [intervalIntegral.integral_const_mul, eval_integral_pow_mul_arctan]
    have hcast : ((2 * k + 1 - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) + 1 - 2 * (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [hcast]
    congr 1
    congr 1
    · congr 2 <;> congr 1 <;> ring
    · ring
  rw [hsum_eval]
  have hmul4 :
      4 * (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
            (4 * (2 * (k : ℝ) - 2 * (j : ℝ) + 2)))) =
        ∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
              fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
            (2 * (k : ℝ) - 2 * (j : ℝ) + 2)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    rw [← mul_div_assoc, mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)]
  rw [← hmul4]
  push_cast
  field_simp
  ring

/-- Explicit integral form of Lemma `\label{PTH1}` (`\eqref{EQPTH1.1}`) for
$\int_0^1 x^{2k} (\arctan x)^2\,dx$. -/
theorem integral_pow_two_mul_mul_arctan_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k) * (Real.arctan x) ^ 2 =
      1 / (2 * (2 * (k : ℝ) + 1)) *
        (Real.pi ^ 2 / 8 -
          (∑ j ∈ Finset.Icc 1 k, (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) - 1) / 4) -
                fracHarmonic ((2 * (k : ℝ) - 2 * (j : ℝ) + 1) / 4)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) + 2))) -
          (-1 : ℝ) ^ k * (2 * DirichletBeta.catalanConstant) +
          (-1 : ℝ) ^ k * Real.pi * Real.log 2 / 2) := by
  simpa only [pow_zero, mul_one, div_one] using
    (paperI_add_eq_integral (2 * k) 2 0 0).symm.trans (lemma_PTH1_even k)

/-- Lemma `\label{PTH1}` (`\eqref{EQPTH1.2}`): closed form for $I(2k + 3, 2, 0, 0)$. -/
theorem lemma_PTH1_odd (k : ℕ) :
    paperI (2 * k + 3) 2 0 0 =
      1 / (4 * ((k : ℝ) + 1)) *
        (Real.pi ^ 2 / 8 -
          (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) -
          Real.pi ^ 2 * (-1 : ℝ) ^ (k + 1) / 8) := by
  have ha : 2 * k + 3 = (2 * k + 1) + 2 := by omega
  rw [ha, paperI_add_eq_integral (2 * k + 1) 2 0 0]
  simp only [pow_zero, mul_one, div_one]
  rw [ibp_pow_mul_arctan_sq (2 * k + 1)]
  have hcongr :
      (∫ x in (0 : ℝ)..1, x ^ (2 * k + 1 + 1) * Real.arctan x / (1 + x ^ 2)) =
        ∫ x in (0 : ℝ)..1,
          ((∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 2 - 2 * j) * Real.arctan x)) +
            (-1 : ℝ) ^ (k + 1) * (Real.arctan x / (1 + x ^ 2))) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    have hpf := congrArg (fun t : ℝ ↦ t * Real.arctan x) (pow_two_mul_add_two_div_one_add_sq k x)
    rw [add_mul, Finset.sum_mul] at hpf
    calc
      x ^ (2 * k + 1 + 1) * Real.arctan x / (1 + x ^ 2)
        = x ^ (2 * k + 2) / (1 + x ^ 2) * Real.arctan x := by
          rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega]; ring
      _ = (∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) * x ^ (2 * k + 2 - 2 * j) * Real.arctan x) +
            (-1 : ℝ) ^ (k + 1) * (1 / (1 + x ^ 2)) * Real.arctan x := hpf
      _ = (∑ j ∈ Finset.Icc 1 (k + 1),
              (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 2 - 2 * j) * Real.arctan x)) +
            (-1 : ℝ) ^ (k + 1) * (Real.arctan x / (1 + x ^ 2)) := by
          congr 1
          · exact Finset.sum_congr rfl fun j _ ↦ by ring
          · ring
  have hint_sum :
      IntervalIntegrable
        (fun x : ℝ ↦ ∑ j ∈ Finset.Icc 1 (k + 1),
          (-1 : ℝ) ^ (j + 1) * (x ^ (2 * k + 2 - 2 * j) * Real.arctan x)) volume 0 1 :=
    intervalIntegrable_finset_sum_fun (Finset.Icc 1 (k + 1)) fun j _ ↦
      ((intervalIntegrable_pow_mul_log_pow_arctan (2 * k + 2 - 2 * j) 0 1).congr fun _ _ ↦ by
        simp only [pow_zero, mul_one, pow_one]).const_mul ((-1 : ℝ) ^ (j + 1))
  have hint_tail :
      IntervalIntegrable (fun x : ℝ ↦ (-1 : ℝ) ^ (k + 1) * (Real.arctan x / (1 + x ^ 2)))
        volume 0 1 :=
    ((intervalIntegrable_pow_mul_log_pow_arctan_div 0 0 1).congr fun _ _ ↦ by
      simp only [pow_zero, one_mul, pow_one]).const_mul ((-1 : ℝ) ^ (k + 1))
  rw [hcongr, intervalIntegral.integral_add hint_sum hint_tail,
    intervalIntegral_finset_sum_fun (Finset.Icc 1 (k + 1)) fun j _ ↦
      ((intervalIntegrable_pow_mul_log_pow_arctan (2 * k + 2 - 2 * j) 0 1).congr fun _ _ ↦ by
        simp only [pow_zero, mul_one, pow_one]).const_mul ((-1 : ℝ) ^ (j + 1)),
    intervalIntegral.integral_const_mul, eval_integral_arctan_div_one_add_sq]
  have hsum_eval :
      (∑ i ∈ Finset.Icc 1 (k + 1),
          ∫ x in (0 : ℝ)..1, (-1 : ℝ) ^ (i + 1) * (x ^ (2 * k + 2 - 2 * i) * Real.arctan x)) =
        ∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
              fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
            (4 * (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    rw [intervalIntegral.integral_const_mul, eval_integral_pow_mul_arctan]
    have hcast : ((2 * k + 2 - 2 * j : ℕ) : ℝ) = 2 * (k : ℝ) + 2 - 2 * (j : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hnum :
        Real.pi + fracHarmonic ((2 * (k : ℝ) + 2 - 2 * (j : ℝ) - 2) / 4) -
          fracHarmonic ((2 * (k : ℝ) + 2 - 2 * (j : ℝ)) / 4) =
        Real.pi + fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
          fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2) := by
      congr 1
      · congr 1
        congr 1
        ring
      · congr 1
        ring
    rw [hcast, hnum]
    congr 2
    ring
  rw [hsum_eval]
  have hmul4 :
      4 * (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
              fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
            (4 * (2 * (k : ℝ) - 2 * (j : ℝ) + 3)))) =
        ∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
          ((Real.pi +
              fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
              fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
            (2 * (k : ℝ) - 2 * (j : ℝ) + 3)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm]
    congr 1
    rw [← mul_div_assoc, mul_div_mul_left _ _ (four_ne_zero : (4 : ℝ) ≠ 0)]
  rw [← hmul4]
  push_cast
  field_simp
  ring

/-- Explicit integral form of Lemma `\label{PTH1}` (`\eqref{EQPTH1.2}`) for
$\int_0^1 x^{2k+1} (\arctan x)^2\,dx$. -/
theorem integral_pow_two_mul_add_one_mul_arctan_sq (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ (2 * k + 1) * (Real.arctan x) ^ 2 =
      1 / (4 * ((k : ℝ) + 1)) *
        (Real.pi ^ 2 / 8 -
          (∑ j ∈ Finset.Icc 1 (k + 1), (-1 : ℝ) ^ (j + 1) *
            ((Real.pi +
                fracHarmonic (((k : ℝ) - (j : ℝ)) / 2) -
                fracHarmonic (((k : ℝ) - (j : ℝ) + 1) / 2)) /
              (2 * (k : ℝ) - 2 * (j : ℝ) + 3))) -
          Real.pi ^ 2 * (-1 : ℝ) ^ (k + 1) / 8) := by
  have ha : 2 * k + 3 = (2 * k + 1) + 2 := by omega
  have h := (paperI_add_eq_integral (2 * k + 1) 2 0 0).symm.trans (ha ▸ lemma_PTH1_odd k)
  simpa only [pow_zero, mul_one, div_one] using h

end Papers.arxiv_2308_01583
