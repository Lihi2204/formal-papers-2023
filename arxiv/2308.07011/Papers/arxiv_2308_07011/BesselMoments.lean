module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Walter Van Assche, "Unique special solution for
discrete Painlevé II", arXiv:2308.07011 (v1), https://arxiv.org/abs/2308.07011 (DOI:
10.1080/10236198.2023.2294919). Original paper copyright (c) 2023 Walter Van Assche, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See Papers/arxiv-2308.07011/README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.UnitCircle
public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.SecondKind
public import Mathlib.Algebra.Polynomial.Derivative
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Integral
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.Polynomial

/-!
# Bessel Moment Recurrence, Asymptotics, and the Periwal–Shevitz Circle Measure

This module formalizes the Bessel moment recurrence, Casoratian basis characterization, fixed-`t`
large-order asymptotics, bounded-solution uniqueness, and Periwal–Shevitz unit-circle measure
machinery for `arXiv:2308.07011v1`:

* **Three-term Bessel moment recurrence and two-dimensional solution space**: the natural-indexed
  moment recurrence `IsPainleveMomentSeq` and its integer-indexed counterpart
  `IsIntPainleveMomentSeq`, solved by $I_n(t)$, $(-1)^n K_n(t)$ ($t > 0$), and
  `signedBesselK` ($t \ne 0$), with Casoratian $-1 / t$ and two-parameter
  basis characterizations `isPainleveMomentSeq_iff_exists_linear_comb` and
  `isPainleveMomentSeq_iff_exists_besselI_besselK`.
* **Fixed-`t` large-order asymptotics and bounded moment uniqueness**: the $[0, \pi]$ integral
  representation (`besselI_nat_eq_integral_zero_pi`) and bound
  $|I_n(t)| \le I_0(t)$, DLMF 10.41.1 (`isEquivalent_besselI_nat_atTop`) and
  10.41.2 (`isEquivalent_besselK_nat_atTop`), divergence of
  $|\widetilde{K}_n(t)|$, and bounded-solution uniqueness
  `eq_besselI_div_of_isPainleveMomentSeq`.
* **Periwal–Shevitz unit-circle measure**: the positive density
  `periwalShevitzDensity` and probability measure
  `periwalShevitzMeasure` on `Circle`, integer Fourier moments
  `integral_zpow_periwalShevitzMeasure`, strict $L^2$ polynomial positivity
  `integral_norm_sq_eval_periwalShevitzMeasure_pos`, and the circle derivative
  identity `integral_derivative_mul_conj_periwalShevitzMeasure`.

## Main declarations

* `IsPainleveMomentSeq`, `isPainleveMomentSeq_iff_succ`,
  `IsIntPainleveMomentSeq`,
  `IsIntPainleveMomentSeq.isPainleveMomentSeq_re`,
  `eq_of_isPainleveMomentSeq_eq_zero_one`.
* `isPainleveMomentSeq_besselI`,
  `isIntPainleveMomentSeq_besselI`,
  `isPainleveMomentSeq_alt_besselK`,
  `signedBesselK`, `isPainleveMomentSeq_signedBesselK`,
  `casoratian_besselI_alt_besselK`,
  `casoratian_besselI_signedBesselK`,
  `isPainleveMomentSeq_iff_exists_linear_comb`,
  `existsUnique_linear_comb_of_isPainleveMomentSeq`,
  `isPainleveMomentSeq_iff_exists_besselI_besselK`,
  `existsUnique_besselI_besselK_of_isPainleveMomentSeq`.
* `besselI_nat_eq_integral_zero_pi`,
  `abs_besselI_nat_le_besselI_zero`,
  `isEquivalent_besselI_nat_atTop`,
  `tendsto_besselI_nat_zero`,
  `isEquivalent_besselK_nat_atTop`,
  `isEquivalent_besselK_nat_atTop_zpow`,
  `tendsto_besselK_nat_atTop`,
  `tendsto_abs_signedBesselK_atTop`,
  `eq_besselI_div_of_isPainleveMomentSeq`,
  `eq_besselI_div_of_isPainleveMomentSeq_one`.
* `periwalShevitzDensity`, `periwalShevitzMeasure`,
  `periwalShevitzDensity_pos`,
  `exp_neg_abs_div_le_periwalShevitzDensity`,
  `integral_zpow_periwalShevitzMeasure`,
  `integral_zpow_periwalShevitzMeasure_natAbs`,
  `isProbabilityMeasure_periwalShevitzMeasure`,
  `integral_norm_sq_eval_periwalShevitzMeasure_pos`,
  `integral_derivative_mul_conj_periwalShevitzMeasure`.

## Source correspondence

`main.tex` (`arXiv:2308.07011v1`):
* Section 2 (`\label{lem2}`, `\eqref{murec}`, `main.tex:188-199`) and Section 3 Bessel recurrence
  and general solution (`main.tex:239-246`): `IsPainleveMomentSeq`,
  `isPainleveMomentSeq_iff_succ`, `IsIntPainleveMomentSeq`,
  `isPainleveMomentSeq_besselI`,
  `isIntPainleveMomentSeq_besselI`,
  `isPainleveMomentSeq_alt_besselK`, `signedBesselK`,
  `isPainleveMomentSeq_signedBesselK`,
  `casoratian_besselI_signedBesselK`,
  `isPainleveMomentSeq_iff_exists_linear_comb`,
  `isPainleveMomentSeq_iff_exists_besselI_besselK`.
* Section 3 fixed-`t` large-order asymptotics and bounded-solution uniqueness (`main.tex:246-257`):
  `besselI_nat_eq_integral_zero_pi`,
  `abs_besselI_nat_le_besselI_zero`,
  `isEquivalent_besselI_nat_atTop`,
  `tendsto_besselI_nat_zero`,
  `isEquivalent_besselK_nat_atTop`,
  `isEquivalent_besselK_nat_atTop_zpow`,
  `tendsto_besselK_nat_atTop`,
  `tendsto_abs_signedBesselK_atTop`,
  `eq_besselI_div_of_isPainleveMomentSeq`,
  `eq_besselI_div_of_isPainleveMomentSeq_one`.
* Section 3 Periwal–Shevitz unit-circle measure (`main.tex:256-259`):
  `periwalShevitzDensity`, `periwalShevitzMeasure`,
  `periwalShevitzDensity_pos`,
  `exp_neg_abs_div_le_periwalShevitzDensity`,
  `integral_zpow_periwalShevitzMeasure`,
  `integral_zpow_periwalShevitzMeasure_natAbs`,
  `isProbabilityMeasure_periwalShevitzMeasure`,
  `integral_norm_sq_eval_periwalShevitzMeasure_pos`,
  `integral_derivative_mul_conj_periwalShevitzMeasure`.
-/

public section
noncomputable section
open scoped Polynomial

namespace Papers.arxiv_2308_07011

/-! ### 1. Three-term Bessel moment recurrence, Casoratian, and 2D general solution -/

section MomentRecurrenceAndBasis

/-- A real sequence `μ : ℕ → ℝ` satisfies the three-term Painlevé II moment recurrence with
parameter `t : ℝ` if $(n - 1)\mu_{n-1} + \frac{t}{2}(\mu_n - \mu_{n-2}) = 0$ for every $n \ge 2$. -/
def IsPainleveMomentSeq (t : ℝ) (μ : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 1) * μ (n - 1) + (t / 2) * (μ n - μ (n - 2)) = 0
theorem isPainleveMomentSeq_def (t : ℝ) (μ : ℕ → ℝ) :
    IsPainleveMomentSeq t μ =
      ∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 1) * μ (n - 1) + (t / 2) * (μ n - μ (n - 2)) = 0 := by rfl
@[simp, grind =] theorem isPainleveMomentSeq_iff (t : ℝ) (μ : ℕ → ℝ) :
    IsPainleveMomentSeq t μ ↔
      ∀ n : ℕ, 2 ≤ n → ((n : ℝ) - 1) * μ (n - 1) + (t / 2) * (μ n - μ (n - 2)) = 0 := by rfl

/-- Shifted index characterization of `IsPainleveMomentSeq`:
$(m + 1)\mu_{m+1} = \frac{t}{2}(\mu_m - \mu_{m+2})$ for every $m \in \mathbb{N}$. -/
theorem isPainleveMomentSeq_iff_succ (t : ℝ) (μ : ℕ → ℝ) :
    IsPainleveMomentSeq t μ ↔
      ∀ m : ℕ, ((m : ℝ) + 1) * μ (m + 1) = (t / 2) * (μ m - μ (m + 2)) := by
  rw [isPainleveMomentSeq_iff]
  refine ⟨fun h m ↦ ?_, fun h n hn ↦ ?_⟩
  · have hm := h (m + 2) (by omega)
    rw [show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega] at hm; linarith
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [show ((m + 2 : ℕ) : ℝ) - 1 = (m : ℝ) + 1 by push_cast; ring,
      show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; linarith [h m]

/-- Linear combinations of solutions to `IsPainleveMomentSeq t` satisfy `IsPainleveMomentSeq t`. -/
theorem IsPainleveMomentSeq.linear_comb {t : ℝ} {μ₁ μ₂ : ℕ → ℝ}
    (h₁ : IsPainleveMomentSeq t μ₁) (h₂ : IsPainleveMomentSeq t μ₂) (C₁ C₂ : ℝ) :
    IsPainleveMomentSeq t (fun n ↦ C₁ * μ₁ n + C₂ * μ₂ n) := by
  rw [isPainleveMomentSeq_iff_succ] at h₁ h₂ ⊢
  exact fun m ↦ by linear_combination C₁ * h₁ m + C₂ * h₂ m

/-- For `t ≠ 0`, any two solutions of `IsPainleveMomentSeq t` agreeing at `n = 0` and `n = 1`
agree for all `n : ℕ`. -/
theorem eq_of_isPainleveMomentSeq_eq_zero_one {t : ℝ} (ht : t ≠ 0) {μ₁ μ₂ : ℕ → ℝ}
    (h₁ : IsPainleveMomentSeq t μ₁) (h₂ : IsPainleveMomentSeq t μ₂)
    (h0 : μ₁ 0 = μ₂ 0) (h1 : μ₁ 1 = μ₂ 1) (n : ℕ) : μ₁ n = μ₂ n := by
  rw [isPainleveMomentSeq_iff_succ] at h₁ h₂
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact h0
    · exact h1
    · have hstep : (t / 2) * (μ₁ (m + 2) - μ₂ (m + 2)) = 0 := by
        linear_combination h₁ m - h₂ m - ((m : ℝ) + 1) * ih (m + 1) (by omega) +
          (t / 2) * ih m (by omega)
      linarith [(mul_eq_zero.mp hstep).resolve_left (div_ne_zero ht two_ne_zero)]

/-- A two-sided complex sequence `μ : ℤ → ℂ` satisfies the integer Painlevé II moment recurrence
with parameter `t : ℝ` if $(n - 1)\mu_{n-1} + \frac{t}{2}(\mu_n - \mu_{n-2}) = 0$ for all
$n \in \mathbb{Z}$. -/
def IsIntPainleveMomentSeq (t : ℝ) (μ : ℤ → ℂ) : Prop :=
  ∀ n : ℤ, ((n : ℂ) - 1) * μ (n - 1) + ((t : ℂ) / 2) * (μ n - μ (n - 2)) = 0
theorem isIntPainleveMomentSeq_def (t : ℝ) (μ : ℤ → ℂ) :
    IsIntPainleveMomentSeq t μ =
      ∀ n : ℤ, ((n : ℂ) - 1) * μ (n - 1) + ((t : ℂ) / 2) * (μ n - μ (n - 2)) = 0 := by rfl
@[simp, grind =] theorem isIntPainleveMomentSeq_iff (t : ℝ) (μ : ℤ → ℂ) :
    IsIntPainleveMomentSeq t μ ↔
      ∀ n : ℤ, ((n : ℂ) - 1) * μ (n - 1) + ((t : ℂ) / 2) * (μ n - μ (n - 2)) = 0 := by rfl

/-- Scalar multiples of solutions to `IsIntPainleveMomentSeq t` satisfy
`IsIntPainleveMomentSeq t`. -/
theorem IsIntPainleveMomentSeq.const_mul {t : ℝ} {μ : ℤ → ℂ}
    (hμ : IsIntPainleveMomentSeq t μ) (c : ℂ) :
    IsIntPainleveMomentSeq t (fun n ↦ c * μ n) := by
  rw [isIntPainleveMomentSeq_iff] at hμ ⊢; exact fun n ↦ by linear_combination c * hμ n

/-- Restricting the real part of a solution `μ : ℤ → ℂ` of `IsIntPainleveMomentSeq t` to `ℕ`
produces a solution of `IsPainleveMomentSeq t`. -/
theorem IsIntPainleveMomentSeq.isPainleveMomentSeq_re {t : ℝ} {μ : ℤ → ℂ}
    (hμ : IsIntPainleveMomentSeq t μ) : IsPainleveMomentSeq t (fun n : ℕ ↦ (μ n).re) := by
  rw [isPainleveMomentSeq_iff]; intro n hn
  have h := congrArg Complex.re (hμ (n : ℤ))
  rwa [show ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) by omega,
    show ((n : ℤ) - 2) = ((n - 2 : ℕ) : ℤ) by omega,
    show (((n : ℤ) : ℂ) - 1) = (((n : ℝ) - 1 : ℝ) : ℂ) by push_cast; ring,
    show ((t : ℂ) / 2) = ((t / 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul, Complex.sub_re,
    Complex.zero_re] at h

/-- If `μ : ℤ → ℂ` satisfies `IsIntPainleveMomentSeq t μ` and has zero imaginary part on `ℕ`, then
`fun n : ℕ ↦ (μ n).re` satisfies `IsPainleveMomentSeq t` and lifts back to `μ` on `ℕ`. -/
theorem isPainleveMomentSeq_re_of_im_eq_zero {t : ℝ} {μ : ℤ → ℂ}
    (hμ : IsIntPainleveMomentSeq t μ) (him : ∀ n : ℕ, (μ n).im = 0) :
    IsPainleveMomentSeq t (fun n : ℕ ↦ (μ n).re) ∧ ∀ n : ℕ, μ n = ((μ n).re : ℂ) :=
  ⟨hμ.isPainleveMomentSeq_re, fun n ↦ Complex.ext rfl (by simpa using him n)⟩

/-- The modified Bessel sequence `n ↦ Real.besselI n t` satisfies `IsPainleveMomentSeq t` for
every `t : ℝ`. -/
theorem isPainleveMomentSeq_besselI (t : ℝ) :
    IsPainleveMomentSeq t (fun n : ℕ ↦ Real.besselI (n : ℝ) t) := by
  rw [isPainleveMomentSeq_iff_succ]; intro m
  have h := Real.two_mul_self_mul_besselI ((m + 1 : ℕ) : ℝ) t
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at h
  rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]; linear_combination h / 2

/-- The integer-order modified Bessel sequence `n ↦ (Real.besselI n t : ℂ)` satisfies
`IsIntPainleveMomentSeq t` for every `t : ℝ`. -/
theorem isIntPainleveMomentSeq_besselI (t : ℝ) :
    IsIntPainleveMomentSeq t (fun n : ℤ ↦ (Real.besselI (n : ℝ) t : ℂ)) := by
  rw [isIntPainleveMomentSeq_iff]; intro n
  have h := Real.two_mul_self_mul_besselI ((n - 1 : ℤ) : ℝ) t
  rw [show ((n - 1 : ℤ) : ℝ) - 1 = ((n - 2 : ℤ) : ℝ) by push_cast; ring,
    show ((n - 1 : ℤ) : ℝ) + 1 = (n : ℝ) by push_cast; ring] at h
  have hreal : ((n : ℝ) - 1) * Real.besselI ((n - 1 : ℤ) : ℝ) t +
      (t / 2) * (Real.besselI (n : ℝ) t - Real.besselI ((n - 2 : ℤ) : ℝ) t) = 0 := by
    rw [show (n : ℝ) - 1 = ((n - 1 : ℤ) : ℝ) by push_cast; ring]; linear_combination h / 2
  exact_mod_cast hreal

/-- For `0 < t`, the alternating Macdonald Bessel sequence `n ↦ (-1)^n * Real.besselK n t`
satisfies `IsPainleveMomentSeq t`. -/
theorem isPainleveMomentSeq_alt_besselK {t : ℝ} (ht : 0 < t) :
    IsPainleveMomentSeq t (fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.besselK (n : ℝ) t) := by
  rw [isPainleveMomentSeq_iff_succ]; intro m
  have h := Real.besselK_add_one_sub_besselK_sub_one ((m + 1 : ℕ) : ℝ) ht
  rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
    show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at h
  have hmul : ((m : ℝ) + 1) * Real.besselK ((m + 1 : ℕ) : ℝ) t =
      (t / 2) * (Real.besselK ((m + 2 : ℕ) : ℝ) t - Real.besselK (m : ℝ) t) := by
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [ht.ne'] at h ⊢; linarith
  rw [show (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) by rw [pow_succ]; ring,
    show (-1 : ℝ) ^ (m + 2) = (-1 : ℝ) ^ m by rw [pow_add]; norm_num]
  linear_combination -((-1 : ℝ) ^ m) * hmul

/-- Sign-adapted Macdonald Bessel sequence `(-t / |t|)^n * K_n(|t|)` providing a second linearly
independent solution of `IsPainleveMomentSeq t` for every `t ≠ 0`. -/
def signedBesselK (t : ℝ) (n : ℕ) : ℝ := (-t / |t|) ^ n * Real.besselK (n : ℝ) |t|
theorem signedBesselK_def (t : ℝ) (n : ℕ) :
    signedBesselK t n = (-t / |t|) ^ n * Real.besselK (n : ℝ) |t| := by rfl
@[simp, grind =] theorem signedBesselK_zero (t : ℝ) :
    signedBesselK t 0 = Real.besselK 0 |t| := by simp [signedBesselK_def]

/-- For `0 < t`, `signedBesselK t n` equals `(-1)^n * Real.besselK n t`. -/
theorem signedBesselK_of_pos {t : ℝ} (ht : 0 < t) (n : ℕ) :
    signedBesselK t n = (-1 : ℝ) ^ n * Real.besselK (n : ℝ) t := by
  rw [signedBesselK_def, abs_of_pos ht, neg_div_self ht.ne']

/-- For `t < 0`, `signedBesselK t n` equals `Real.besselK n (-t)`. -/
theorem signedBesselK_of_neg {t : ℝ} (ht : t < 0) (n : ℕ) :
    signedBesselK t n = Real.besselK (n : ℝ) (-t) := by
  rw [signedBesselK_def, abs_of_neg ht, div_self (neg_pos.mpr ht).ne', one_pow, one_mul]

/-- For `t ≠ 0`, `|signedBesselK t n| = Real.besselK n |t|`. -/
theorem abs_signedBesselK {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    |signedBesselK t n| = Real.besselK (n : ℝ) |t| := by
  have habs : 0 < |t| := abs_pos.mpr ht
  rw [signedBesselK_def, abs_mul, abs_pow, abs_div, abs_neg, abs_abs, div_self habs.ne', one_pow,
    one_mul, abs_of_pos (Real.besselK_pos (n : ℝ) habs)]

/-- For `t ≠ 0`, `signedBesselK t` satisfies `IsPainleveMomentSeq t`. -/
theorem isPainleveMomentSeq_signedBesselK {t : ℝ} (ht : t ≠ 0) :
    IsPainleveMomentSeq t (signedBesselK t) := by
  rcases ht.lt_or_gt with hneg | hpos
  · have hs : 0 < -t := neg_pos.mpr hneg
    rw [show signedBesselK t = fun n : ℕ ↦ Real.besselK (n : ℝ) (-t) from
      funext (signedBesselK_of_neg hneg), isPainleveMomentSeq_iff_succ]; intro m
    have h := Real.besselK_add_one_sub_besselK_sub_one ((m + 1 : ℕ) : ℝ) hs
    rw [show ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) by push_cast; ring,
      show ((m + 1 : ℕ) : ℝ) + 1 = ((m + 2 : ℕ) : ℝ) by push_cast; ring] at h
    rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    field_simp [hs.ne', ht] at h ⊢; linarith
  · rw [show signedBesselK t = fun n : ℕ ↦ (-1 : ℝ) ^ n * Real.besselK (n : ℝ) t from
      funext (signedBesselK_of_pos hpos)]
    exact isPainleveMomentSeq_alt_besselK hpos

/-- Casoratian of `I_n(t)` and `(-1)^n K_n(t)` at `n = 0, 1` for `0 < t`. -/
theorem casoratian_besselI_alt_besselK {t : ℝ} (ht : 0 < t) :
    Real.besselI 0 t * ((-1 : ℝ) ^ 1 * Real.besselK 1 t) -
      Real.besselI 1 t * ((-1 : ℝ) ^ 0 * Real.besselK 0 t) = -1 / t := by
  have hlom := Real.besselI_mul_besselK_add_one_add 0 ht
  rw [zero_add] at hlom; linear_combination -hlom

/-- Casoratian of `Real.besselI n t` and `signedBesselK t n` at `n = 0, 1` for `t ≠ 0`:
$I_0(t)\widetilde{K}_1(t) - I_1(t)\widetilde{K}_0(t) = -1 / t$. -/
theorem casoratian_besselI_signedBesselK {t : ℝ} (ht : t ≠ 0) :
    Real.besselI 0 t * signedBesselK t 1 - Real.besselI 1 t * signedBesselK t 0 = -1 / t := by
  rcases ht.lt_or_gt with hneg | hpos
  · set s : ℝ := -t
    have hs : 0 < s := neg_pos.mpr hneg
    rw [signedBesselK_of_neg hneg 1, signedBesselK_of_neg hneg 0, Nat.cast_zero, Nat.cast_one]
    have hI0 : Real.besselI 0 (-s) = Real.besselI 0 s := by simpa using Real.besselI_int_neg 0 s
    have hI1 : Real.besselI 1 (-s) = -Real.besselI 1 s := by simpa using Real.besselI_int_neg 1 s
    have hlom := Real.besselI_mul_besselK_add_one_add 0 hs; rw [zero_add] at hlom
    change Real.besselI 0 t * Real.besselK 1 s - Real.besselI 1 t * Real.besselK 0 s = -1 / t
    rw [show t = -s by dsimp [s]; ring, hI0, hI1, show -1 / -s = 1 / s by field_simp [hs.ne']]
    linarith
  · rw [signedBesselK_of_pos hpos 1, signedBesselK_of_pos hpos 0]
    simpa using casoratian_besselI_alt_besselK hpos

/-- For `t ≠ 0`, `μ : ℕ → ℝ` satisfies `IsPainleveMomentSeq t μ` if and only if `μ` is a linear
combination of `n ↦ Real.besselI n t` and `signedBesselK t`. -/
theorem isPainleveMomentSeq_iff_exists_linear_comb {t : ℝ} (ht : t ≠ 0) (μ : ℕ → ℝ) :
    IsPainleveMomentSeq t μ ↔
      ∃ C₁ C₂ : ℝ, ∀ n : ℕ, μ n = C₁ * Real.besselI (n : ℝ) t + C₂ * signedBesselK t n := by
  refine ⟨fun hμ ↦ ?_, ?_⟩
  · have hcas' : t * (Real.besselI 0 t * signedBesselK t 1 -
        Real.besselI 1 t * signedBesselK t 0) = -1 := by
      rw [casoratian_besselI_signedBesselK ht]; field_simp [ht]
    let C₁ : ℝ := -t * (μ 0 * signedBesselK t 1 - μ 1 * signedBesselK t 0)
    let C₂ : ℝ := -t * (Real.besselI 0 t * μ 1 - Real.besselI 1 t * μ 0)
    refine ⟨C₁, C₂, fun n ↦ eq_of_isPainleveMomentSeq_eq_zero_one ht hμ
      ((isPainleveMomentSeq_besselI t).linear_comb (isPainleveMomentSeq_signedBesselK ht) C₁ C₂)
      ?_ ?_ n⟩
    · dsimp [C₁, C₂]; simp only [Nat.cast_zero]; linear_combination μ 0 * hcas'
    · dsimp [C₁, C₂]; simp only [Nat.cast_one]; linear_combination μ 1 * hcas'
  · rintro ⟨C₁, C₂, hC⟩
    rw [show μ = fun n : ℕ ↦ C₁ * Real.besselI (n : ℝ) t + C₂ * signedBesselK t n from funext hC]
    exact (isPainleveMomentSeq_besselI t).linear_comb (isPainleveMomentSeq_signedBesselK ht) C₁ C₂

/-- Unique coefficient representation of any solution of `IsPainleveMomentSeq t` (`t ≠ 0`) in the
basis `{I_n(t), signedBesselK t n}`. -/
theorem existsUnique_linear_comb_of_isPainleveMomentSeq {t : ℝ} (ht : t ≠ 0) {μ : ℕ → ℝ}
    (hμ : IsPainleveMomentSeq t μ) :
    ∃! p : ℝ × ℝ, ∀ n : ℕ, μ n = p.1 * Real.besselI (n : ℝ) t + p.2 * signedBesselK t n := by
  obtain ⟨C₁, C₂, hC⟩ := (isPainleveMomentSeq_iff_exists_linear_comb ht μ).mp hμ
  refine ⟨(C₁, C₂), hC, fun ⟨D₁, D₂⟩ hD ↦ ?_⟩
  have hcas' : t * (Real.besselI 0 t * signedBesselK t 1 -
      Real.besselI 1 t * signedBesselK t 0) = -1 := by
    rw [casoratian_besselI_signedBesselK ht]; field_simp [ht]
  have hc0 := hC 0; have hd0 := hD 0; simp only [Nat.cast_zero] at hc0 hd0
  have hc1 := hC 1; have hd1 := hD 1; simp only [Nat.cast_one] at hc1 hd1
  have h0 : (D₁ - C₁) * Real.besselI 0 t + (D₂ - C₂) * signedBesselK t 0 = 0 := by linarith
  have h1 : (D₁ - C₁) * Real.besselI 1 t + (D₂ - C₂) * signedBesselK t 1 = 0 := by linarith
  ext
  · linear_combination -t * signedBesselK t 1 * h0 + t * signedBesselK t 0 * h1 + (D₁ - C₁) * hcas'
  · linear_combination t * Real.besselI 1 t * h0 - t * Real.besselI 0 t * h1 + (D₂ - C₂) * hcas'

/-- For `0 < t`, `μ : ℕ → ℝ` satisfies `IsPainleveMomentSeq t μ` if and only if
$\mu_n = C_1 I_n(t) + C_2 (-1)^n K_n(t)$ for some constants `C₁, C₂ : ℝ`. -/
theorem isPainleveMomentSeq_iff_exists_besselI_besselK {t : ℝ} (ht : 0 < t) (μ : ℕ → ℝ) :
    IsPainleveMomentSeq t μ ↔
      ∃ C₁ C₂ : ℝ, ∀ n : ℕ,
        μ n = C₁ * Real.besselI (n : ℝ) t + C₂ * ((-1 : ℝ) ^ n * Real.besselK (n : ℝ) t) := by
  rw [isPainleveMomentSeq_iff_exists_linear_comb ht.ne']; simp_rw [signedBesselK_of_pos ht]

/-- Unique coefficient representation in the basis `{I_n(t), (-1)^n K_n(t)}` for `0 < t`. -/
theorem existsUnique_besselI_besselK_of_isPainleveMomentSeq {t : ℝ} (ht : 0 < t) {μ : ℕ → ℝ}
    (hμ : IsPainleveMomentSeq t μ) :
    ∃! p : ℝ × ℝ, ∀ n : ℕ,
      μ n = p.1 * Real.besselI (n : ℝ) t + p.2 * ((-1 : ℝ) ^ n * Real.besselK (n : ℝ) t) := by
  simpa only [signedBesselK_of_pos ht] using
    existsUnique_linear_comb_of_isPainleveMomentSeq ht.ne' hμ

end MomentRecurrenceAndBasis

/-! ### 2. Fixed-`t` large-order asymptotics and bounded moment uniqueness -/

section AsymptoticsAndUniqueness

/-- Parseval integral representation $I_n(t) = \frac{1}{\pi} \int_0^\pi e^{t \cos\theta}
\cos(n\theta)\,d\theta$ for all `t : ℝ` and `n : ℕ`. -/
theorem besselI_nat_eq_integral_zero_pi (t : ℝ) (n : ℕ) :
    Real.besselI (n : ℝ) t =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, Real.exp (t * Real.cos θ) * Real.cos ((n : ℝ) * θ) :=
  by simpa using Real.besselI_int_eq_integral (n : ℤ) t

/-- Uniform moment bound $|I_n(t)| \le I_0(t)$ for all `t : ℝ` and `n : ℕ`. -/
theorem abs_besselI_nat_le_besselI_zero (t : ℝ) (n : ℕ) :
    |Real.besselI (n : ℝ) t| ≤ Real.besselI 0 t := by
  rw [besselI_nat_eq_integral_zero_pi, Real.besselI_zero_eq_integral, abs_mul,
    abs_of_pos (one_div_pos.mpr Real.pi_pos)]
  refine mul_le_mul_of_nonneg_left
    ((intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le).trans ?_) (by positivity)
  refine intervalIntegral.integral_mono_on Real.pi_pos.le
    ((by fun_prop : Continuous fun θ : ℝ ↦
      |Real.exp (t * Real.cos θ) * Real.cos ((n : ℝ) * θ)|).intervalIntegrable 0 Real.pi)
    ((by fun_prop : Continuous fun θ : ℝ ↦ Real.exp (t * Real.cos θ)).intervalIntegrable 0 Real.pi)
    fun θ _ ↦ ?_
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- Uniform integer-order bound $|I_k(t)| \le I_0(t)$ for all `t : ℝ` and `k : ℤ`. -/
theorem abs_besselI_int_le_besselI_zero (t : ℝ) (k : ℤ) :
    |Real.besselI (k : ℝ) t| ≤ Real.besselI 0 t := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simpa using abs_besselI_nat_le_besselI_zero t n
  · rw [show ((- (n : ℤ) : ℤ) : ℝ) = -((n : ℤ) : ℝ) by push_cast; ring, Real.besselI_neg_int,
      Int.cast_natCast]
    exact abs_besselI_nat_le_besselI_zero t n

private lemma hasSum_besselI_div_leading {t : ℝ} (ht : t ≠ 0) (n : ℕ) :
    HasSum
      (fun j : ℕ ↦ ((t / 2) ^ 2) ^ (j + 1) *
        ((n.factorial : ℝ) / (((j + 1).factorial : ℝ) * ((j + 1 + n).factorial : ℝ))))
      (Real.besselI (n : ℝ) t / ((t / 2) ^ n / (n.factorial : ℝ)) - 1) := by
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hpow_ne : (t / 2) ^ n ≠ 0 := pow_ne_zero n (div_ne_zero ht two_ne_zero)
  have hsum : HasSum
      (fun j : ℕ ↦ ((t / 2) ^ 2) ^ j *
        ((n.factorial : ℝ) / ((j.factorial : ℝ) * ((j + n).factorial : ℝ))))
      (Real.besselI (n : ℝ) t / ((t / 2) ^ n / (n.factorial : ℝ))) :=
    ((Real.hasSum_besselI_natCast n t).div_const ((t / 2) ^ n / (n.factorial : ℝ))).congr_fun
      fun j ↦ by rw [pow_add, pow_mul]; field_simp [hpow_ne, hfac_ne]
  simpa only [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, zero_add, one_mul,
    div_self hfac_ne] using (hasSum_nat_add_iff' 1).mpr hsum

private lemma isEquivalent_besselI_pow_div_factorial {t : ℝ} (ht : t ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.besselI (n : ℝ) t) (fun n : ℕ ↦ (t / 2) ^ n / (n.factorial : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hsub_zero : Filter.Tendsto
      (fun n : ℕ ↦ Real.besselI (n : ℝ) t / ((t / 2) ^ n / (n.factorial : ℝ)) - 1)
      Filter.atTop (nhds 0) := by
    have hub_tendsto : Filter.Tendsto
        (fun n : ℕ ↦ ((t / 2) ^ 2 / ((n : ℝ) + 1)) * Real.besselI 0 t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (1 : ℝ)
          tendsto_natCast_atTop_atTop)).mul_const (Real.besselI 0 t)
    refine squeeze_zero (fun n ↦ (hasSum_besselI_div_leading ht n).nonneg (fun _ ↦ by positivity))
      (fun n ↦ ?_) hub_tendsto
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hI0_sum : HasSum
        (fun j : ℕ ↦ ((t / 2) ^ 2 / ((n : ℝ) + 1)) *
          (((t / 2) ^ 2) ^ j / ((j.factorial : ℝ) * (j.factorial : ℝ))))
        (((t / 2) ^ 2 / ((n : ℝ) + 1)) * Real.besselI 0 t) := by
      have h0 : HasSum (fun j : ℕ ↦ (t / 2) ^ (2 * j + 0) / ((j.factorial : ℝ) * (j + 0).factorial))
          (Real.besselI 0 t) := by simpa using Real.hasSum_besselI_natCast 0 t
      exact (h0.mul_left ((t / 2) ^ 2 / ((n : ℝ) + 1))).congr_fun fun _ ↦ by
        simp only [add_zero, pow_mul]
    refine hasSum_le (fun j ↦ ?_) (hasSum_besselI_div_leading ht n) hI0_sum
    have hj_le : (j.factorial : ℝ) ≤ ((j + 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_succ j)
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (n + 1) j)
    rw [Nat.add_sub_cancel] at h
    have hc := Nat.choose_pos (Nat.le_add_left (n + 1) j)
    have hbinom : j.factorial * (n + 1).factorial ≤ (j + 1 + n).factorial := by
      rw [show j + 1 + n = j + (n + 1) by omega]; nlinarith
    have hjn_le : ((j.factorial : ℝ) * ((n : ℝ) + 1)) * (n.factorial : ℝ) ≤
        ((j + 1 + n).factorial : ℝ) := by
      simpa only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_assoc,
        mul_left_comm] using (Nat.cast_le (α := ℝ)).mpr hbinom
    have hden_le : ((j.factorial : ℝ) * (j.factorial : ℝ) * ((n : ℝ) + 1)) * (n.factorial : ℝ) ≤
        ((j + 1).factorial : ℝ) * ((j + 1 + n).factorial : ℝ) := by
      rw [show ((j.factorial : ℝ) * (j.factorial : ℝ) * ((n : ℝ) + 1)) * (n.factorial : ℝ) =
        (j.factorial : ℝ) * (((j.factorial : ℝ) * ((n : ℝ) + 1)) * (n.factorial : ℝ)) by ring]
      exact mul_le_mul hj_le hjn_le (by positivity) (by positivity)
    have hfrac : (n.factorial : ℝ) / (((j + 1).factorial : ℝ) * ((j + 1 + n).factorial : ℝ)) ≤
        1 / ((j.factorial : ℝ) * (j.factorial : ℝ) * ((n : ℝ) + 1)) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le).trans_eq <| by
        field_simp [hfac_ne, show (j.factorial : ℝ) ≠ 0 by positivity,
          show (n : ℝ) + 1 ≠ 0 by positivity]
    refine (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans_eq ?_
    rw [pow_succ]
    field_simp [show (j.factorial : ℝ) ≠ 0 by positivity, show (n : ℝ) + 1 ≠ 0 by positivity]
  have h1 := hsub_zero.add_const (1 : ℝ); rw [zero_add] at h1
  exact h1.congr fun _ ↦ by simp [Pi.div_apply]

/-- Fixed-`t` large-order asymptotic equivalence for `Real.besselI` (DLMF 10.41.1): for every
`t ≠ 0`, $I_n(t) \sim \frac{1}{\sqrt{2\pi n}}\left(\frac{e t}{2n}\right)^n$ as $n \to \infty$. -/
theorem isEquivalent_besselI_nat_atTop {t : ℝ} (ht : t ≠ 0) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.besselI (n : ℝ) t)
      (fun n : ℕ ↦ (1 / Real.sqrt (2 * Real.pi * (n : ℝ))) *
        (Real.exp 1 * t / (2 * (n : ℝ))) ^ n) := by
  refine ((isEquivalent_besselI_pow_div_factorial ht).trans
    (Asymptotics.IsEquivalent.refl.div Stirling.factorial_isEquivalent_stirling)).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  dsimp only [Pi.div_apply]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hpow : (t / 2) ^ n / ((n : ℝ) / Real.exp 1) ^ n = (Real.exp 1 * t / (2 * (n : ℝ))) ^ n := by
    rw [← div_pow]; congr 1; field_simp [hn_ne, hexp_ne]
  rw [show 2 * (n : ℝ) * Real.pi = 2 * Real.pi * (n : ℝ) by ring, ← hpow]
  field_simp [hn_ne, hexp_ne, (Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi * n)).ne']

/-- For every fixed `t : ℝ`, $I_n(t) \to 0$ as $n \to \infty$. -/
theorem tendsto_besselI_nat_zero (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ Real.besselI (n : ℝ) t) Filter.atTop (nhds 0) := by
  rcases eq_or_ne t 0 with rfl | ht
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    rw [Real.besselI_zero, ite_eq_right (Nat.cast_ne_zero.mpr (by omega) : (n : ℝ) ≠ 0)]
  · refine (isEquivalent_besselI_nat_atTop ht).symm.tendsto_nhds ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp 1 * |t|)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
    have hnN : N ≤ n := (le_max_left N 1).trans hn
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hsqrt_ge : 1 ≤ Real.sqrt (2 * Real.pi * (n : ℝ)) := by
      have hn1_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
      rw [Real.one_le_sqrt]; nlinarith [Real.two_le_pi]
    have h2n_pos : 0 < 2 * (n : ℝ) := by positivity
    have hbase : |Real.exp 1 * t / (2 * (n : ℝ))| ≤ 1 / 2 := by
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos 1), abs_of_pos h2n_pos, div_le_iff₀ h2n_pos]
      linarith [hN.trans_le (Nat.cast_le.mpr hnN)]
    rw [Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos (one_div_pos.mpr (Real.sqrt_pos.mpr (by positivity)))]
    exact (mul_le_mul (div_le_one_of_le₀ hsqrt_ge (by positivity))
      (pow_le_pow_left₀ (abs_nonneg _) hbase n) (by positivity) zero_le_one).trans_eq (one_mul _)

private lemma besselK_nat_eq_scaled_integral {t : ℝ} (ht : 0 < t) (n : ℕ) :
    Real.besselK (n : ℝ) t =
      (1 / 2) * ((t / 2) ^ n)⁻¹ *
        ∫ w in Set.Ioi (0 : ℝ), w ^ ((n : ℝ) - 1) * Real.exp (-w - t ^ 2 / (4 * w)) := by
  have ht2 : 0 < t / 2 := half_pos ht
  let F : ℝ → ℝ := fun w ↦ w ^ ((n : ℝ) - 1) * Real.exp (-w - t ^ 2 / (4 * w))
  have hsub := MeasureTheory.integral_comp_mul_left_Ioi F 0 ht2
  rw [mul_zero, smul_eq_mul] at hsub
  have hcongr : (∫ u in Set.Ioi (0 : ℝ), F (t / 2 * u)) =
      (t / 2) ^ ((n : ℝ) - 1) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((n : ℝ) - 1) * Real.exp (-(t / 2) * (u + u⁻¹)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    dsimp only [F]; rw [Real.mul_rpow ht2.le hu.le, mul_assoc]
    congr 2; congr 1; field_simp [ht.ne', hu.ne']; ring
  have hpow : (t / 2) * (t / 2) ^ ((n : ℝ) - 1) = (t / 2) ^ n := by
    rw [← Real.rpow_natCast, show (n : ℝ) = 1 + ((n : ℝ) - 1) by ring, Real.rpow_add ht2,
      Real.rpow_one]
    congr 2; ring
  rw [hcongr] at hsub
  have hint : ∫ w in Set.Ioi (0 : ℝ), F w =
      (t / 2) ^ n *
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((n : ℝ) - 1) * Real.exp (-(t / 2) * (u + u⁻¹)) := by
    rw [show ∫ w in Set.Ioi (0 : ℝ), F w = (t / 2) * ((t / 2)⁻¹ * ∫ w in Set.Ioi (0 : ℝ), F w) by
      rw [← mul_assoc, mul_inv_cancel₀ ht2.ne', one_mul], ← hsub, ← mul_assoc, hpow]
  rw [Real.besselK_eq_basset_integral (n : ℝ) ht, hint]; field_simp [(pow_pos ht2 n).ne']

private lemma integrableOn_scaled_basset (t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    MeasureTheory.IntegrableOn
      (fun w : ℝ ↦ w ^ ((n : ℝ) - 1) * Real.exp (-w - t ^ 2 / (4 * w))) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent (Nat.cast_pos.mpr hn)).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with w (hw : 0 < w)
  rw [Real.norm_eq_abs, abs_of_pos (by positivity), mul_comm (w ^ ((n : ℝ) - 1))]
  exact mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (by linarith [show 0 ≤ t ^ 2 / (4 * w) by positivity])) (by positivity)

private lemma gamma_nat_eq_factorial_sub_one {m : ℕ} (hm : 1 ≤ m) :
    Real.Gamma (m : ℝ) = ((m - 1).factorial : ℝ) := by
  rw [show (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 by rw [Nat.cast_sub hm, Nat.cast_one, sub_add_cancel],
    Real.Gamma_nat_eq_factorial]

private lemma isEquivalent_besselK_factorial {t : ℝ} (ht : 0 < t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.besselK (n : ℝ) t)
      (fun n : ℕ ↦ (1 / 2) * ((t / 2) ^ n)⁻¹ * ((n - 1).factorial : ℝ)) := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have ht2 : 0 < t / 2 := half_pos ht
  have hdiff_zero : Filter.Tendsto
      (fun n : ℕ ↦ 1 - Real.besselK (n : ℝ) t /
        ((1 / 2) * ((t / 2) ^ n)⁻¹ * ((n - 1).factorial : ℝ))) Filter.atTop (nhds 0) := by
    have hub_tendsto : Filter.Tendsto (fun n : ℕ ↦ (t ^ 2 / 4) / ((n : ℝ) - 1))
        Filter.atTop (nhds 0) :=
      ((tendsto_const_nhds (x := t ^ 2 / 4)).div_atTop
        (Filter.tendsto_atTop_add_const_right Filter.atTop (-1 : ℝ)
          tendsto_natCast_atTop_atTop)).congr fun _ ↦ by ring_nf
    refine squeeze_zero' ?_ ?_ hub_tendsto
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      rw [besselK_nat_eq_scaled_integral ht n, mul_div_mul_left _ _ (by positivity),
        ← gamma_nat_eq_factorial_sub_one (by omega : 1 ≤ n)]
      refine sub_nonneg.mpr ((div_le_one (Real.Gamma_pos_of_pos hn_pos)).mpr ?_)
      rw [Real.Gamma_eq_integral hn_pos]
      refine MeasureTheory.setIntegral_mono_on (integrableOn_scaled_basset t (by omega))
        (Real.GammaIntegral_convergent hn_pos) measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
      rw [mul_comm (w ^ ((n : ℝ) - 1))]
      exact mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by linarith [show 0 ≤ t ^ 2 / (4 * w) by positivity]))
        (by positivity)
    · filter_upwards [Filter.eventually_ge_atTop 2] with n hn
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
        have h2 : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.mpr hn; linarith
      have hgam_eq := gamma_nat_eq_factorial_sub_one (by omega : 1 ≤ n)
      have hgam1_eq : Real.Gamma ((n : ℝ) - 1) = ((n - 2).factorial : ℝ) := by
        rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
          gamma_nat_eq_factorial_sub_one (by omega), show n - 1 - 1 = n - 2 by omega]
      let F : ℝ → ℝ := fun w ↦ w ^ ((n : ℝ) - 1) * Real.exp (-w - t ^ 2 / (4 * w))
      have hF_int : MeasureTheory.IntegrableOn F (Set.Ioi 0) :=
        integrableOn_scaled_basset t (by omega)
      have hdiff_le : Real.Gamma (n : ℝ) - ∫ w in Set.Ioi (0 : ℝ), F w ≤
          (t ^ 2 / 4) * Real.Gamma ((n : ℝ) - 1) := by
        rw [Real.Gamma_eq_integral hn_pos, Real.Gamma_eq_integral hn1_pos,
          ← MeasureTheory.integral_sub (Real.GammaIntegral_convergent hn_pos) hF_int,
          ← MeasureTheory.integral_const_mul]
        refine MeasureTheory.setIntegral_mono_on
          ((Real.GammaIntegral_convergent hn_pos).sub hF_int)
          ((Real.GammaIntegral_convergent hn1_pos).const_mul (t ^ 2 / 4))
          measurableSet_Ioi fun w (hw : 0 < w) ↦ ?_
        dsimp only [F]
        have hexp_bd : 1 - Real.exp (-(t ^ 2 / (4 * w))) ≤ t ^ 2 / (4 * w) := by
          linarith [Real.add_one_le_exp (-(t ^ 2 / (4 * w)))]
        have hrpow : w ^ ((n : ℝ) - 1) * (t ^ 2 / (4 * w)) =
            (t ^ 2 / 4) * w ^ ((n : ℝ) - 1 - 1) := by
          have hw1 : w ^ ((n : ℝ) - 1 - 1) * w = w ^ ((n : ℝ) - 1) := by
            nth_rw 2 [← Real.rpow_one w]; rw [← Real.rpow_add hw, sub_add_cancel]
          rw [← hw1]; field_simp [hw.ne']
        rw [show Real.exp (-w) * w ^ ((n : ℝ) - 1) -
            w ^ ((n : ℝ) - 1) * Real.exp (-w - t ^ 2 / (4 * w)) =
          Real.exp (-w) * w ^ ((n : ℝ) - 1) * (1 - Real.exp (-(t ^ 2 / (4 * w)))) by
            rw [sub_eq_add_neg (-w), Real.exp_add]; ring]
        exact (mul_le_mul_of_nonneg_left hexp_bd (by positivity)).trans_eq
          (by linear_combination Real.exp (-w) * hrpow)
      rw [besselK_nat_eq_scaled_integral ht n, mul_div_mul_left _ _ (by positivity), ← hgam_eq]
      have hfac_rel : ((n - 1).factorial : ℝ) = ((n : ℝ) - 1) * ((n - 2).factorial : ℝ) := by
        rw [show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
        congr 1; rw [Nat.cast_add, Nat.cast_sub hn]; push_cast; ring
      have hgam_pos : 0 < Real.Gamma (n : ℝ) := Real.Gamma_pos_of_pos hn_pos
      rw [show 1 - (∫ w in Set.Ioi (0 : ℝ), F w) / Real.Gamma (n : ℝ) =
        (Real.Gamma (n : ℝ) - ∫ w in Set.Ioi (0 : ℝ), F w) / Real.Gamma (n : ℝ) by
          rw [sub_div, div_self hgam_pos.ne']]
      refine (div_le_div_of_nonneg_right hdiff_le hgam_pos.le).trans_eq ?_
      rw [hgam_eq, hgam1_eq, hfac_rel]
      field_simp [hn1_pos.ne', show ((n - 2).factorial : ℝ) ≠ 0 by positivity]
  have h1 := hdiff_zero.neg.add_const (1 : ℝ); rw [neg_zero, zero_add] at h1
  exact h1.congr fun _ ↦ by dsimp [Pi.div_apply]; ring

/-- Fixed-`t` large-order asymptotic equivalence for `Real.besselK` (DLMF 10.41.2): for every
`0 < t`, $K_n(t) \sim \sqrt{\frac{\pi}{2n}}\left(\frac{e t}{2n}\right)^{-n}$ as $n \to \infty$. -/
theorem isEquivalent_besselK_nat_atTop {t : ℝ} (ht : 0 < t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.besselK (n : ℝ) t)
      (fun n : ℕ ↦ Real.sqrt (Real.pi / (2 * (n : ℝ))) *
        ((Real.exp 1 * t / (2 * (n : ℝ))) ^ n)⁻¹) := by
  have hfac_div : Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ (1 / 2) * ((t / 2) ^ n)⁻¹ * ((n.factorial : ℝ) / (n : ℝ)))
      (fun n : ℕ ↦ (1 / 2) * ((t / 2) ^ n)⁻¹ *
        ((Real.sqrt (2 * (n : ℝ) * Real.pi) * ((n : ℝ) / Real.exp 1) ^ n) / (n : ℝ))) :=
    Asymptotics.IsEquivalent.refl.mul
      (Stirling.factorial_isEquivalent_stirling.div Asymptotics.IsEquivalent.refl)
  have hleft : (fun n : ℕ ↦ (1 / 2) * ((t / 2) ^ n)⁻¹ * ((n - 1).factorial : ℝ)) =ᶠ[Filter.atTop]
      (fun n : ℕ ↦ (1 / 2) * ((t / 2) ^ n)⁻¹ * ((n.factorial : ℝ) / (n : ℝ))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    congr 1; have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hsucc : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
    conv_rhs => rw [hsucc, Nat.factorial_succ, Nat.cast_mul, ← hsucc]
    field_simp [hn_ne]
  refine ((isEquivalent_besselK_factorial ht).trans
    (hfac_div.congr_left hleft.symm)).congr_right ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hexp_ne : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  have hsqrt : (1 / 2) * (Real.sqrt (2 * (n : ℝ) * Real.pi) / (n : ℝ)) =
      Real.sqrt (Real.pi / (2 * (n : ℝ))) :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hn_ne]
  have hpow : ((t / 2) ^ n)⁻¹ * ((n : ℝ) / Real.exp 1) ^ n =
      ((Real.exp 1 * t / (2 * (n : ℝ))) ^ n)⁻¹ := by
    rw [← inv_pow, ← mul_pow, ← inv_pow]; congr 1; field_simp [hn_ne, hexp_ne, ht.ne']
  linear_combination ((t / 2) ^ n)⁻¹ * ((n : ℝ) / Real.exp 1) ^ n * hsqrt +
    Real.sqrt (Real.pi / (2 * (n : ℝ))) * hpow

/-- Integer-power (`-(n : ℤ)`) formulation of DLMF 10.41.2 for `0 < t`. -/
theorem isEquivalent_besselK_nat_atTop_zpow {t : ℝ} (ht : 0 < t) :
    Asymptotics.IsEquivalent Filter.atTop
      (fun n : ℕ ↦ Real.besselK (n : ℝ) t)
      (fun n : ℕ ↦ Real.sqrt (Real.pi / (2 * (n : ℝ))) *
        (Real.exp 1 * t / (2 * (n : ℝ))) ^ (-(n : ℤ))) :=
  (isEquivalent_besselK_nat_atTop ht).congr_right (Filter.Eventually.of_forall fun _ ↦ by
    dsimp only; rw [zpow_neg, zpow_natCast])

/-- For every fixed `0 < t`, $K_n(t) \to +\infty$ as $n \to \infty$. -/
theorem tendsto_besselK_nat_atTop {t : ℝ} (ht : 0 < t) :
    Filter.Tendsto (fun n : ℕ ↦ Real.besselK (n : ℝ) t) Filter.atTop Filter.atTop := by
  refine (isEquivalent_besselK_nat_atTop ht).symm.tendsto_atTop ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * Real.exp 1 * t)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop (Real.sqrt_pos.mpr (by positivity : 0 < Real.pi / 2))
      (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))))
  filter_upwards [Filter.eventually_ge_atTop (max N 1)] with n hn
  have hnN : N ≤ n := (le_max_left N 1).trans hn
  have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hbase_le : Real.exp 1 * t / (2 * (n : ℝ)) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith [hN.trans_le (Nat.cast_le.mpr hnN)]
  have hbase_pos : 0 < Real.exp 1 * t / (2 * (n : ℝ)) := by positivity
  have hpow_ge : (4 : ℝ) ^ n ≤ ((Real.exp 1 * t / (2 * (n : ℝ))) ^ n)⁻¹ := by
    simpa [inv_pow] using inv_anti₀ (pow_pos hbase_pos n) (pow_le_pow_left₀ hbase_pos.le hbase_le n)
  have hn_le_two_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hrew : Real.sqrt (Real.pi / (2 * (n : ℝ))) =
      Real.sqrt (Real.pi / 2) / Real.sqrt (n : ℝ) := by
    rw [show Real.pi / (2 * (n : ℝ)) = (Real.pi / 2) / (n : ℝ) by ring,
      Real.sqrt_div (by positivity)]
  have hsqrt_ge : Real.sqrt (Real.pi / 2) / (2 : ℝ) ^ n ≤
      Real.sqrt (Real.pi / (2 * (n : ℝ))) := by
    rw [hrew]
    refine div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hn_pos) ?_
    have hn1_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn1
    exact (Real.sqrt_le_iff.mpr ⟨hn_pos.le, by nlinarith⟩).trans hn_le_two_pow
  rw [show Real.sqrt (Real.pi / 2) * (2 : ℝ) ^ n =
    (Real.sqrt (Real.pi / 2) / (2 : ℝ) ^ n) * (4 : ℝ) ^ n by
      rw [show (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n by rw [← mul_pow]; norm_num]
      field_simp [show (2 : ℝ) ^ n ≠ 0 by positivity]]
  exact mul_le_mul hsqrt_ge hpow_ge (by positivity) (by positivity)

/-- For every fixed `t ≠ 0`, $|\widetilde{K}_n(t)| \to +\infty$ as $n \to \infty$. -/
theorem tendsto_abs_signedBesselK_atTop {t : ℝ} (ht : t ≠ 0) :
    Filter.Tendsto (fun n : ℕ ↦ |signedBesselK t n|) Filter.atTop Filter.atTop := by
  simp_rw [abs_signedBesselK ht]; exact tendsto_besselK_nat_atTop (abs_pos.mpr ht)

/-- **Unique bounded solution of the Painlevé II moment recurrence**: for `t ≠ 0`, any bounded
sequence `μ : ℕ → ℝ` satisfying `IsPainleveMomentSeq t μ` is given by
$\mu_n = \mu_0 \frac{I_n(t)}{I_0(t)}$ for all `n : ℕ`. -/
theorem eq_besselI_div_of_isPainleveMomentSeq {t : ℝ} (ht : t ≠ 0) {μ : ℕ → ℝ}
    (hrec : IsPainleveMomentSeq t μ) (hbdd : ∃ M : ℝ, ∀ n : ℕ, |μ n| ≤ M) (n : ℕ) :
    μ n = μ 0 * (Real.besselI (n : ℝ) t / Real.besselI 0 t) := by
  obtain ⟨C₁, C₂, hC⟩ := (isPainleveMomentSeq_iff_exists_linear_comb ht μ).mp hrec
  obtain ⟨M, hM⟩ := hbdd
  have hC₂ : C₂ = 0 := by
    by_contra hne
    have habsC₂ : 0 < |C₂| := abs_pos.mpr hne
    set B : ℝ := (M + |C₁| * Real.besselI 0 t) / |C₂|
    obtain ⟨N, hN⟩ := (Filter.tendsto_atTop.mp (tendsto_abs_signedBesselK_atTop ht) (B + 1)).exists
    have hupper : |C₂| * |signedBesselK t N| ≤ M + |C₁| * Real.besselI 0 t := by
      rw [← abs_mul, show C₂ * signedBesselK t N = μ N - C₁ * Real.besselI (N : ℝ) t by
        linarith [hC N]]
      exact (abs_sub _ _).trans <| add_le_add (hM N) <| by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_besselI_nat_le_besselI_zero t N) (abs_nonneg C₁)
    linarith [(le_div_iff₀' habsC₂).mpr hupper]
  have h0 := hC 0
  rw [hC₂, zero_mul, add_zero, Nat.cast_zero] at h0
  rw [hC n, hC₂, zero_mul, add_zero, h0]; field_simp [(Real.besselI_zero_left_pos t).ne']

/-- Normalized bounded-moment uniqueness: if `t ≠ 0`, `IsPainleveMomentSeq t μ`, `μ 0 = 1`, and
`∀ n, |μ n| ≤ 1`, then $\mu_n = I_n(t) / I_0(t)$ for all `n : ℕ`. -/
theorem eq_besselI_div_of_isPainleveMomentSeq_one {t : ℝ} (ht : t ≠ 0) {μ : ℕ → ℝ}
    (hrec : IsPainleveMomentSeq t μ) (h0 : μ 0 = 1) (hbdd : ∀ n : ℕ, |μ n| ≤ 1) (n : ℕ) :
    μ n = Real.besselI (n : ℝ) t / Real.besselI 0 t := by
  simpa [h0] using eq_besselI_div_of_isPainleveMomentSeq ht hrec ⟨1, hbdd⟩ n

end AsymptoticsAndUniqueness

/-! ### 3. Periwal–Shevitz unit-circle measure, moments, `L²` positivity, and derivative identity -/

section PeriwalShevitzMeasure

/-- Normalized Periwal–Shevitz density $\frac{e^{t \mathrm{Re}\, z}}{I_0(t)}$ with respect to
normalized arc length on the unit circle. -/
def periwalShevitzDensity (t : ℝ) (z : ℂ) : ℝ := Real.exp (t * z.re) / Real.besselI 0 t
theorem periwalShevitzDensity_def (t : ℝ) (z : ℂ) :
    periwalShevitzDensity t z = Real.exp (t * z.re) / Real.besselI 0 t := by rfl
@[simp, grind =] theorem periwalShevitzDensity_zero_left (z : ℂ) :
    periwalShevitzDensity 0 z = 1 := by simp [periwalShevitzDensity_def]

/-- Strict positivity of `periwalShevitzDensity t z` for all `t : ℝ` and `z : ℂ`. -/
theorem periwalShevitzDensity_pos (t : ℝ) (z : ℂ) : 0 < periwalShevitzDensity t z :=
  div_pos (Real.exp_pos _) (Real.besselI_zero_left_pos t)

/-- Continuity of `periwalShevitzDensity t` on `ℂ`. -/
@[fun_prop]
theorem continuous_periwalShevitzDensity (t : ℝ) : Continuous (periwalShevitzDensity t) := by
  rw [show periwalShevitzDensity t = fun z : ℂ ↦ Real.exp (t * z.re) / Real.besselI 0 t from
    funext (periwalShevitzDensity_def t)]; fun_prop

private lemma continuous_circleMap_unit : Continuous (circleMap 0 1) := by fun_prop

/-- Uniform positive lower bound $e^{-|t|} / I_0(t) \le \text{periwalShevitzDensity } t\ z$ on the
unit circle `Metric.sphere (0 : ℂ) 1`. -/
theorem exp_neg_abs_div_le_periwalShevitzDensity (t : ℝ) {z : ℂ}
    (hz : z ∈ Metric.sphere (0 : ℂ) 1) :
    Real.exp (-|t|) / Real.besselI 0 t ≤ periwalShevitzDensity t z := by
  rw [periwalShevitzDensity_def]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.besselI_zero_left_pos t).le
  have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans_eq (mem_sphere_zero_iff_norm.mp hz)
  have habs : |t * z.re| ≤ |t| := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left hre (abs_nonneg t)).trans_eq (mul_one |t|)
  linarith [neg_abs_le (t * z.re)]

/-- Unit-circle specialization of `exp_neg_abs_div_le_periwalShevitzDensity` for `z : Circle`. -/
theorem exp_neg_abs_div_le_periwalShevitzDensity_circle (t : ℝ) (z : Circle) :
    Real.exp (-|t|) / Real.besselI 0 t ≤ periwalShevitzDensity t (z : ℂ) :=
  exp_neg_abs_div_le_periwalShevitzDensity t z.2

/-- The Periwal–Shevitz measure on `Circle` with density `periwalShevitzDensity t` relative to
normalized arc length. -/
def periwalShevitzMeasure (t : ℝ) : MeasureTheory.Measure Circle :=
  TauCeti.circleDensityMeasure (periwalShevitzDensity t)
theorem periwalShevitzMeasure_def (t : ℝ) :
    periwalShevitzMeasure t = TauCeti.circleDensityMeasure (periwalShevitzDensity t) := by rfl

/-- Integer Fourier moments of `periwalShevitzMeasure t` in terms of `k.natAbs`:
$\int_{S^1} z^k \, d\nu_t(z) = I_{|k|}(t) / I_0(t)$ for all `t : ℝ` and `k : ℤ`. -/
theorem integral_zpow_periwalShevitzMeasure_natAbs (t : ℝ) (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂periwalShevitzMeasure t =
      ((Real.besselI (k.natAbs : ℝ) t / Real.besselI 0 t : ℝ) : ℂ) := by
  have hmeas : MeasureTheory.AEStronglyMeasurable
      (fun θ ↦ periwalShevitzDensity t (circleMap 0 1 θ))
      (MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))) :=
    ((continuous_periwalShevitzDensity t).comp continuous_circleMap_unit).aestronglyMeasurable
  rw [periwalShevitzMeasure_def,
    TauCeti.integral_circleDensityMeasure hmeas (fun z _ ↦ (periwalShevitzDensity_pos t z).le)
      (fun ζ : ℂ ↦ ζ ^ k), Real.circleAverage_def]
  let h : ℝ → ℂ := fun θ ↦
    (Real.exp (t * Real.cos θ) : ℂ) * Complex.exp ((k : ℂ) * (θ : ℂ) * Complex.I)
  have hcongr : ∫ θ in (0 : ℝ)..(2 * Real.pi),
        periwalShevitzDensity t (circleMap 0 1 θ) • (circleMap 0 1 θ) ^ k =
      ((Real.besselI 0 t)⁻¹ : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [h]
    rw [periwalShevitzDensity_def, circleMap_zero_re, one_mul, circleMap_zero_zpow, one_zpow,
      circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_mul, Complex.ofReal_intCast,
      Complex.real_smul, Complex.ofReal_div]; ring
  have hper : Function.Periodic h (2 * Real.pi) := fun θ ↦ by
    dsimp only [h]
    rw [Real.cos_add_two_pi, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
      show (k : ℂ) * ((θ : ℂ) + 2 * (Real.pi : ℂ)) * Complex.I =
        (k : ℂ) * (θ : ℂ) * Complex.I + k * (2 * (Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hshift : ∫ θ in (0 : ℝ)..(2 * Real.pi), h θ = ∫ θ in (-Real.pi)..Real.pi, h θ := by
    simpa [zero_add, show (-Real.pi : ℝ) + 2 * Real.pi = Real.pi by ring] using
      hper.intervalIntegral_add_eq 0 (-Real.pi)
  rw [hcongr, hshift, show ∫ θ in (-Real.pi)..Real.pi, h θ =
    2 * (Real.pi : ℂ) * (Real.besselI (k.natAbs : ℝ) t : ℂ) from
      Real.integral_exp_mul_cos_mul_cexp t k, Complex.real_smul]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hI0 : (Real.besselI 0 t : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.besselI_zero_left_pos t).ne'
  push_cast; field_simp [hpi, hI0]

/-- Integer Fourier moments of `periwalShevitzMeasure t`:
$\int_{S^1} z^k \, d\nu_t(z) = I_k(t) / I_0(t)$ for all `t : ℝ` and `k : ℤ`. -/
theorem integral_zpow_periwalShevitzMeasure (t : ℝ) (k : ℤ) :
    ∫ z : Circle, (z : ℂ) ^ k ∂periwalShevitzMeasure t =
      ((Real.besselI (k : ℝ) t / Real.besselI 0 t : ℝ) : ℂ) := by
  rw [integral_zpow_periwalShevitzMeasure_natAbs]; congr 2
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · simp
  · rw [Int.natAbs_neg, Int.natAbs_natCast,
      show ((- (m : ℤ) : ℤ) : ℝ) = -((m : ℤ) : ℝ) by push_cast; ring,
      Real.besselI_neg_int, Int.cast_natCast]

/-- Natural-power moments of `periwalShevitzMeasure t`:
$\int_{S^1} z^n \, d\nu_t(z) = I_n(t) / I_0(t)$ for all `t : ℝ` and `n : ℕ`. -/
theorem integral_pow_periwalShevitzMeasure (t : ℝ) (n : ℕ) :
    ∫ z : Circle, (z : ℂ) ^ n ∂periwalShevitzMeasure t =
      ((Real.besselI (n : ℝ) t / Real.besselI 0 t : ℝ) : ℂ) := by
  simpa using integral_zpow_periwalShevitzMeasure t (n : ℤ)

/-- `periwalShevitzMeasure t` is a probability measure on `Circle` for every `t : ℝ`. -/
instance isProbabilityMeasure_periwalShevitzMeasure (t : ℝ) :
    MeasureTheory.IsProbabilityMeasure (periwalShevitzMeasure t) := by
  have hcont : Continuous fun θ : ℝ ↦ periwalShevitzDensity t (circleMap 0 1 θ) :=
    (continuous_periwalShevitzDensity t).comp continuous_circleMap_unit
  have hfin : MeasureTheory.IsFiniteMeasure (periwalShevitzMeasure t) := by
    rw [periwalShevitzMeasure_def]
    exact TauCeti.isFiniteMeasure_circleDensityMeasure (hcont.intervalIntegrable 0 (2 * Real.pi))
  refine ⟨?_⟩
  have h0 := integral_zpow_periwalShevitzMeasure t 0
  simp only [zpow_zero, Int.cast_zero, div_self (Real.besselI_zero_left_pos t).ne',
    Complex.ofReal_one, MeasureTheory.integral_const, Complex.real_smul, mul_one] at h0
  have hreal : (periwalShevitzMeasure t).real Set.univ = 1 := Complex.ofReal_injective h0
  rw [MeasureTheory.Measure.real_def] at hreal
  rw [← ENNReal.ofReal_toReal (MeasureTheory.measure_ne_top (periwalShevitzMeasure t) Set.univ),
    hreal, ENNReal.ofReal_one]

/-- The integer moments of `periwalShevitzMeasure t` satisfy `IsIntPainleveMomentSeq t`. -/
theorem isIntPainleveMomentSeq_periwalShevitzMeasure (t : ℝ) :
    IsIntPainleveMomentSeq t (fun k : ℤ ↦ ∫ z : Circle, (z : ℂ) ^ k ∂periwalShevitzMeasure t) := by
  simp_rw [integral_zpow_periwalShevitzMeasure, Complex.ofReal_div, div_eq_inv_mul]
  exact (isIntPainleveMomentSeq_besselI t).const_mul ((Real.besselI 0 t : ℂ)⁻¹)

/-- For every `t : ℝ`, `periwalShevitzMeasure t` has infinite topological support on `Circle`. -/
theorem infinite_support_periwalShevitzMeasure (t : ℝ) :
    (periwalShevitzMeasure t).support.Infinite := by
  rw [periwalShevitzMeasure_def]
  exact MeasureTheory.infinite_support_circleDensityMeasure (continuous_periwalShevitzDensity t)
    fun z _ ↦ periwalShevitzDensity_pos t z

/-- Strict `L²` positivity for nonzero complex polynomials with respect to
`periwalShevitzMeasure t`: if `P ≠ 0`, then $\int_{S^1} |P(z)|^2 \, d\nu_t(z) > 0$. -/
theorem integral_norm_sq_eval_periwalShevitzMeasure_pos (t : ℝ) {P : ℂ[X]} (hP : P ≠ 0) :
    0 < ∫ z : Circle, ‖P.eval (z : ℂ)‖ ^ 2 ∂periwalShevitzMeasure t := by
  have hpos := MeasureTheory.circlePolyInner_self_pos (infinite_support_periwalShevitzMeasure t) hP
  have hre : (MeasureTheory.circlePolyInner (periwalShevitzMeasure t) P P).re =
      ∫ z : Circle, (P.eval (z : ℂ) * starRingEnd ℂ (P.eval (z : ℂ))).re
        ∂periwalShevitzMeasure t := by
    rw [MeasureTheory.circlePolyInner_def]
    exact (Complex.reCLM.integral_comp_comm
      (MeasureTheory.integrable_mul_star_eval_circle (periwalShevitzMeasure t) P P)).symm
  have hfun : (fun z : Circle ↦ (P.eval (z : ℂ) * starRingEnd ℂ (P.eval (z : ℂ))).re) =
      fun z : Circle ↦ ‖P.eval (z : ℂ)‖ ^ 2 := by
    ext z; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rwa [hre, hfun] at hpos

private lemma conj_eval_X_pow_circle (m : ℕ) (z : Circle) :
    starRingEnd ℂ ((Polynomial.X ^ m : ℂ[X]).eval (z : ℂ)) = (z : ℂ) ^ (-(m : ℤ)) := by
  rw [Polynomial.eval_pow, Polynomial.eval_X, map_pow, ← Circle.coe_inv_eq_conj, Circle.coe_inv,
    zpow_neg, zpow_natCast, inv_pow]

private lemma continuous_circle_coe : Continuous (fun z : Circle ↦ (z : ℂ)) :=
  continuous_subtype_val

private lemma integrable_eval_mul_conj_periwalShevitzMeasure (t : ℝ) (A B : ℂ[X]) :
    MeasureTheory.Integrable
      (fun z : Circle ↦ A.eval (z : ℂ) * starRingEnd ℂ (B.eval (z : ℂ)))
      (periwalShevitzMeasure t) :=
  ((A.continuous.comp continuous_circle_coe).mul
    (Complex.continuous_conj.comp
      (B.continuous.comp continuous_circle_coe))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integral_eval_mul_conj_add_left (t : ℝ) (A₁ A₂ B : ℂ[X]) :
    ∫ z : Circle, (A₁ + A₂).eval (z : ℂ) * starRingEnd ℂ (B.eval (z : ℂ))
        ∂periwalShevitzMeasure t =
      (∫ z : Circle, A₁.eval (z : ℂ) * starRingEnd ℂ (B.eval (z : ℂ)) ∂periwalShevitzMeasure t) +
        ∫ z : Circle, A₂.eval (z : ℂ) * starRingEnd ℂ (B.eval (z : ℂ))
          ∂periwalShevitzMeasure t := by
  rw [← MeasureTheory.integral_add
    (integrable_eval_mul_conj_periwalShevitzMeasure t A₁ B)
    (integrable_eval_mul_conj_periwalShevitzMeasure t A₂ B)]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [add_mul])

private lemma integral_eval_mul_conj_add_right (t : ℝ) (A B₁ B₂ : ℂ[X]) :
    ∫ z : Circle, A.eval (z : ℂ) * starRingEnd ℂ ((B₁ + B₂).eval (z : ℂ))
        ∂periwalShevitzMeasure t =
      (∫ z : Circle, A.eval (z : ℂ) * starRingEnd ℂ (B₁.eval (z : ℂ)) ∂periwalShevitzMeasure t) +
        ∫ z : Circle, A.eval (z : ℂ) * starRingEnd ℂ (B₂.eval (z : ℂ))
          ∂periwalShevitzMeasure t := by
  rw [← MeasureTheory.integral_add
    (integrable_eval_mul_conj_periwalShevitzMeasure t A B₁)
    (integrable_eval_mul_conj_periwalShevitzMeasure t A B₂)]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp [mul_add])

private lemma integral_eval_mul_conj_sub_right (t : ℝ) (A B₁ B₂ : ℂ[X]) :
    ∫ z : Circle, A.eval (z : ℂ) * starRingEnd ℂ ((B₁ - B₂).eval (z : ℂ))
        ∂periwalShevitzMeasure t =
      (∫ z : Circle, A.eval (z : ℂ) * starRingEnd ℂ (B₁.eval (z : ℂ)) ∂periwalShevitzMeasure t) -
        ∫ z : Circle, A.eval (z : ℂ) * starRingEnd ℂ (B₂.eval (z : ℂ))
          ∂periwalShevitzMeasure t := by
  rw [show B₁ - B₂ = B₁ + -B₂ by ring, integral_eval_mul_conj_add_right, sub_eq_add_neg]
  congr 1; rw [← MeasureTheory.integral_neg]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by simp)

private lemma integral_C_mul_X_pow_conj_periwalShevitzMeasure (t : ℝ) (a b : ℂ) (p q : ℕ) :
    ∫ z : Circle, (Polynomial.C a * Polynomial.X ^ p).eval (z : ℂ) *
        starRingEnd ℂ ((Polynomial.C b * Polynomial.X ^ q).eval (z : ℂ))
        ∂periwalShevitzMeasure t =
      (a * starRingEnd ℂ b) *
        ∫ z : Circle, (z : ℂ) ^ ((p : ℤ) - (q : ℤ)) ∂periwalShevitzMeasure t := by
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_C, map_mul,
    conj_eval_X_pow_circle q z, Polynomial.eval_pow, Polynomial.eval_X, ← zpow_natCast (z : ℂ) p,
    show (a * (z : ℂ) ^ (p : ℤ)) * (starRingEnd ℂ b * (z : ℂ) ^ (-(q : ℤ))) =
      (a * starRingEnd ℂ b) * ((z : ℂ) ^ (p : ℤ) * (z : ℂ) ^ (-(q : ℤ))) by ring,
    ← zpow_add₀ z.coe_ne_zero, sub_eq_add_neg]

/-- **Periwal–Shevitz circle derivative identity**: for all `t : ℝ` and `P, Q : ℂ[X]`,
$$\int_{S^1} P'(z)\overline{Q(z)}\,d\nu_t(z) =
  \int_{S^1} P(z)\overline{\bigl(z(zQ(z))' + \tfrac{t}{2}(z^2 Q(z) - Q(z))\bigr)}\,d\nu_t(z).$$ -/
theorem integral_derivative_mul_conj_periwalShevitzMeasure (t : ℝ) (P Q : ℂ[X]) :
    ∫ z : Circle, P.derivative.eval (z : ℂ) * starRingEnd ℂ (Q.eval (z : ℂ))
        ∂periwalShevitzMeasure t =
      ∫ z : Circle, P.eval (z : ℂ) *
        starRingEnd ℂ
          ((Polynomial.X * (Polynomial.X * Q).derivative +
              Polynomial.C ((t / 2 : ℝ) : ℂ) * (Polynomial.X ^ 2 * Q - Q)).eval (z : ℂ))
        ∂periwalShevitzMeasure t := by
  let D : ℂ[X] → ℂ[X] := fun R ↦
    Polynomial.X * (Polynomial.X * R).derivative +
      Polynomial.C ((t / 2 : ℝ) : ℂ) * (Polynomial.X ^ 2 * R - R)
  change ∫ z : Circle, P.derivative.eval (z : ℂ) * starRingEnd ℂ (Q.eval (z : ℂ))
      ∂periwalShevitzMeasure t =
    ∫ z : Circle, P.eval (z : ℂ) * starRingEnd ℂ ((D Q).eval (z : ℂ)) ∂periwalShevitzMeasure t
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [Polynomial.derivative_add, integral_eval_mul_conj_add_left,
      integral_eval_mul_conj_add_left, ih₁, ih₂]
  | monomial n a =>
    induction Q using Polynomial.induction_on' with
    | add Q₁ Q₂ ihQ₁ ihQ₂ =>
      have hDQ : D (Q₁ + Q₂) = D Q₁ + D Q₂ := by
        dsimp [D]; rw [mul_add, Polynomial.derivative_add]; ring
      rw [hDQ, integral_eval_mul_conj_add_right, integral_eval_mul_conj_add_right, ihQ₁, ihQ₂]
    | monomial m b =>
      set k : ℤ := (n : ℤ) - (m : ℤ)
      have hL_eq : (∫ z : Circle, (Polynomial.monomial n a).derivative.eval (z : ℂ) *
            starRingEnd ℂ ((Polynomial.monomial m b).eval (z : ℂ)) ∂periwalShevitzMeasure t) =
          (a * starRingEnd ℂ b * (n : ℂ)) *
            ∫ z : Circle, (z : ℂ) ^ (k - 1) ∂periwalShevitzMeasure t := by
        rcases n with _ | n'
        · simp [Polynomial.monomial_zero_left]
        · have hd : (Polynomial.monomial (n' + 1) a).derivative =
              Polynomial.C (a * ((n' + 1 : ℕ) : ℂ)) * Polynomial.X ^ n' := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.derivative_C_mul,
              Polynomial.derivative_X_pow, Nat.add_sub_cancel, ← mul_assoc, ← Polynomial.C_mul]
          rw [hd, ← Polynomial.C_mul_X_pow_eq_monomial,
            integral_C_mul_X_pow_conj_periwalShevitzMeasure,
            show (n' : ℤ) - (m : ℤ) = k - 1 by dsimp [k]; omega]
          push_cast; ring
      have hDm : D (Polynomial.monomial m b) =
          Polynomial.C (b * ((m : ℂ) + 1)) * Polynomial.X ^ (m + 1) +
            (Polynomial.C (b * ((t / 2 : ℝ) : ℂ)) * Polynomial.X ^ (m + 2) -
              Polynomial.C (b * ((t / 2 : ℝ) : ℂ)) * Polynomial.X ^ m) := by
        dsimp [D]
        rw [← Polynomial.C_mul_X_pow_eq_monomial,
          show Polynomial.X * (Polynomial.C b * Polynomial.X ^ m) =
            Polynomial.C b * Polynomial.X ^ (m + 1) by ring,
          Polynomial.derivative_C_mul, Polynomial.derivative_X_pow, Nat.add_sub_cancel,
          Nat.cast_add, Nat.cast_one]
        simp only [Polynomial.C_mul]; ring
      rw [hL_eq, hDm, ← Polynomial.C_mul_X_pow_eq_monomial, integral_eval_mul_conj_add_right,
        integral_eval_mul_conj_sub_right, integral_C_mul_X_pow_conj_periwalShevitzMeasure,
        integral_C_mul_X_pow_conj_periwalShevitzMeasure,
        integral_C_mul_X_pow_conj_periwalShevitzMeasure,
        show (n : ℤ) - ((m + 1 : ℕ) : ℤ) = k - 1 by dsimp [k]; omega,
        show (n : ℤ) - ((m + 2 : ℕ) : ℤ) = k - 2 by dsimp [k]; omega,
        show (n : ℤ) - (m : ℤ) = k from rfl]
      simp only [map_mul, map_add, map_natCast, map_one, Complex.conj_ofReal]
      simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
      have hrec := isIntPainleveMomentSeq_periwalShevitzMeasure t k; dsimp only at hrec
      rw [show (k : ℂ) = (n : ℂ) - (m : ℂ) by dsimp [k]; push_cast; ring] at hrec
      linear_combination a * starRingEnd ℂ b * hrec

end PeriwalShevitzMeasure

end Papers.arxiv_2308_07011
