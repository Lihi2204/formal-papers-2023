module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2307_09599.Defs

import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worked Example with Four Limit Cycles

Formalizes Section 4 of de Abreu and Martins (`arXiv:2307.09599`), constructing a discontinuous
generalized Liénard system of degrees $(n, m) = (4, 2)$ that attains the sharp upper bound of
four hyperbolic limit cycles bifurcating from the linear center. All results are proved under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.09599».integral_sin_sq_zero_two_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_sq_mul_sin_sq_zero_two_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_four_mul_sin_sq_zero_two_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_pow_odd_mul_sin_sq_zero_two_pi`,
  `Papers.«arxiv-2307.09599».integral_sin_zero_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_mul_sin_zero_pi`,
  `Papers.«arxiv-2307.09599».integral_cos_sq_mul_sin_zero_pi`: exact low-order trigonometric
  integrals on $[0, 2\pi]$ and $[0, \pi]$.
* `Papers.«arxiv-2307.09599».exampleGeneralF`, `Papers.«arxiv-2307.09599».exampleGeneralG`,
  `Papers.«arxiv-2307.09599».example_averagedFunc_eq`,
  `Papers.«arxiv-2307.09599».erratum_example_averagedFunc_stray_eps_counterexample`: general
  degree-$(4, 2)$ polynomials, their first-order averaged function $F_0(r)$, and a counterexample
  showing the leading $\varepsilon$ factor in `main.tex:323` is extraneous.
* `Papers.«arxiv-2307.09599».example_roots_linear_system_iff`: equivalence between forcing roots
  at $r = 1, 2, 3, 4$ and the explicit coefficient relations.
* `Papers.«arxiv-2307.09599».exampleFourCyclesF`, `Papers.«arxiv-2307.09599».exampleFourCyclesG`,
  `Papers.«arxiv-2307.09599».exampleFourCycles_averagedFunc_factor`,
  `Papers.«arxiv-2307.09599».exampleFourCycles_pos_roots_iff`,
  `Papers.«arxiv-2307.09599».exampleFourCycles_hasDerivAt`,
  `Papers.«arxiv-2307.09599».exampleFourCycles_deriv_at_roots`,
  `Papers.«arxiv-2307.09599».exampleFourCycles_sign_intervals`: specialization $b_2 = 1$,
  $a_1 = a_3 = b_1 = 0$, factored form of $F_0(r)$, simple positive roots at $r = 1, 2, 3, 4$,
  alternating derivative signs (unstable/stable/unstable/stable), and interval signs.

## Source correspondence

- `main.tex` (`arXiv:2307.09599`), Section 4 (`main.tex:304-361`):
  - General degree-$(4, 2)$ system and $F_0(r)$ (`main.tex:308-324`):
    `exampleGeneralF`, `exampleGeneralG`, `example_averagedFunc_eq`,
    `erratum_example_averagedFunc_stray_eps_counterexample`.
  - Root-forcing linear system `\eqref{roots-aver-ex}` (`main.tex:326-337`):
    `example_roots_linear_system_iff`.
  - Specialized system `\eqref{ex-4-cycles}` and stability analysis (`main.tex:339-352`):
    `exampleFourCyclesF`, `exampleFourCyclesG`, `exampleFourCyclesF_natDegree`,
    `exampleFourCyclesG_natDegree`, `exampleFourCycles_averagedFunc_factor`,
    `exampleFourCycles_pos_roots_iff`, `exampleFourCycles_hasDerivAt`,
    `exampleFourCycles_deriv_at_roots`, `exampleFourCycles_sign_intervals`.

-/

public section

noncomputable section

open MeasureTheory Polynomial Real Set

namespace Papers.arxiv_2307_09599

/-! ### 1. Low-Order Trigonometric Integrals on $[0, 2\pi]$ and $[0, \pi]$ -/

/-- $\int_0^{2\pi} \sin^2\theta\,d\theta = \pi$. -/
theorem integral_sin_sq_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 = Real.pi := by
  rw [integral_sin_sq]
  simp

/-- $\int_0^{2\pi} \cos^2\theta \sin^2\theta\,d\theta = \frac{\pi}{4}$. -/
theorem integral_cos_sq_mul_sin_sq_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 2 = Real.pi / 4 := by
  have hcomm :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin θ ^ 2 * Real.cos θ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  rw [hcomm, integral_sin_sq_mul_cos_sq]
  have hsin : Real.sin (4 * (2 * Real.pi)) = 0 := by
    have : 4 * (2 * Real.pi) = ((8 : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  simp [hsin]
  ring

private theorem integral_cos_four_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 = 3 * Real.pi / 4 := by
  have h4 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 + 2)) =
      (Real.cos (2 * Real.pi) ^ 3 * Real.sin (2 * Real.pi) -
        Real.cos 0 ^ 3 * Real.sin 0) / 4 +
      (3 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 := by
    convert integral_cos_pow (n := 2) (a := (0 : ℝ)) (b := 2 * Real.pi) using 1
    norm_num
  have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 2 = Real.pi := by
    rw [integral_cos_sq]
    simp
  rw [h4, h2]
  simp
  ring

private theorem integral_cos_six_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 6 = 5 * Real.pi / 8 := by
  have h6 : (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (4 + 2)) =
      (Real.cos (2 * Real.pi) ^ 5 * Real.sin (2 * Real.pi) -
        Real.cos 0 ^ 5 * Real.sin 0) / 6 +
      (5 / 6 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 := by
    convert integral_cos_pow (n := 4) (a := (0 : ℝ)) (b := 2 * Real.pi) using 1
    norm_num
  rw [h6, integral_cos_four_zero_two_pi]
  simp
  ring

/-- $\int_0^{2\pi} \cos^4\theta \sin^2\theta\,d\theta = \frac{\pi}{8}$. -/
theorem integral_cos_four_mul_sin_sq_zero_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 * Real.sin θ ^ 2 = Real.pi / 8 := by
  have hrewrite :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ 4 * Real.sin θ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ ^ 4 - Real.cos θ ^ 6) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [Real.sin_sq]
    ring
  rw [hrewrite, intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_four_zero_two_pi, integral_cos_six_zero_two_pi]
  ring

/-- $\int_0^{2\pi} \cos^{2k+1}\theta \sin^2\theta\,d\theta = 0$ for every $k \in \mathbb{N}$. -/
theorem integral_cos_pow_odd_mul_sin_sq_zero_two_pi (k : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ 2 = 0 := by
  let F : ℝ → ℝ := fun θ ↦
    ∑ i ∈ Finset.range (k + 1),
      ((-1 : ℝ) ^ i * (k.choose i : ℝ) / ((2 * i + 3 : ℕ) : ℝ)) *
        Real.sin θ ^ (2 * i + 3)
  have hderiv :
      ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt F (Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ 2) θ := by
    intro θ _
    have hterm :
        ∀ i ∈ Finset.range (k + 1),
          HasDerivAt
            (fun t : ℝ ↦
              ((-1 : ℝ) ^ i * (k.choose i : ℝ) / ((2 * i + 3 : ℕ) : ℝ)) *
                Real.sin t ^ (2 * i + 3))
            (((-Real.sin θ ^ 2) ^ i * 1 ^ (k - i) * (k.choose i : ℝ)) *
              Real.sin θ ^ 2 * Real.cos θ) θ := by
      intro i _
      have hsin_pow :
          HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (2 * i + 3))
            (((2 * i + 3 : ℕ) : ℝ) * Real.sin θ ^ (2 * i + 2) * Real.cos θ) θ := by
        have hsub : 2 * i + 3 - 1 = 2 * i + 2 := rfl
        convert (Real.hasDerivAt_sin θ).pow (2 * i + 3) using 1
        simp [hsub]
      have hne : ((2 * i + 3 : ℕ) : ℝ) ≠ 0 := by positivity
      convert hsin_pow.const_mul
        ((-1 : ℝ) ^ i * (k.choose i : ℝ) / ((2 * i + 3 : ℕ) : ℝ)) using 1
      have hpow_even : (-Real.sin θ ^ 2) ^ i = (-1 : ℝ) ^ i * Real.sin θ ^ (2 * i) := by
        rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul]
      rw [hpow_even, one_pow, mul_one]
      have hsplit : Real.sin θ ^ (2 * i + 2) = Real.sin θ ^ (2 * i) * Real.sin θ ^ 2 := by
        rw [pow_add]
      rw [hsplit]
      field_simp [hne]
    have hsum := HasDerivAt.sum fun i hi ↦ hterm i hi
    convert hsum using 1
    · ext t
      simp [F]
    · rw [← Finset.sum_mul, ← Finset.sum_mul, ← add_pow]
      have hcos2 : -Real.sin θ ^ 2 + 1 = Real.cos θ ^ 2 := by
        rw [Real.sin_sq]
        ring
      rw [hcos2, ← pow_mul, pow_succ]
      ring
  have hint :
      IntervalIntegrable (fun θ ↦ Real.cos θ ^ (2 * k + 1) * Real.sin θ ^ 2)
        volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp [F]

/-- $\int_0^{\pi} \sin\theta\,d\theta = 2$. -/
theorem integral_sin_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
  rw [integral_sin]
  norm_num

/-- $\int_0^{\pi} \cos\theta \sin\theta\,d\theta = 0$. -/
theorem integral_cos_mul_sin_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ = 0 := by
  have hcomm :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ :=
    intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  have hderiv :
      ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
        HasDerivAt (fun t ↦ Real.sin t ^ 2 / 2) (Real.sin θ * Real.cos θ) θ := by
    intro θ _
    convert ((Real.hasDerivAt_sin θ).pow 2).div_const 2 using 1
    ring
  have hint : IntervalIntegrable (fun θ ↦ Real.sin θ * Real.cos θ) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp

/-- $\int_0^{\pi} \cos^2\theta \sin\theta\,d\theta = \frac{2}{3}$. -/
theorem integral_cos_sq_mul_sin_zero_pi :
    ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ = 2 / 3 := by
  have hcomm :
      (∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ) =
        ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * Real.cos θ ^ 2 :=
    intervalIntegral.integral_congr fun θ _ ↦ mul_comm _ _
  rw [hcomm, integral_sin_mul_cos_sq]
  norm_num

/-! ### 2. Degree-$(4, 2)$ Polynomials and First-Order Averaged Function -/

/-- General polynomial $f(x) = a_0 + a_1 x + a_2 x^2 + a_3 x^3 + a_4 x^4$ of degree at most $4$. -/
def exampleGeneralF (a₀ a₁ a₂ a₃ a₄ : ℝ) : ℝ[X] :=
  C a₀ + C a₁ * X + C a₂ * X ^ 2 + C a₃ * X ^ 3 + C a₄ * X ^ 4

@[simp]
theorem exampleGeneralF_eval (a₀ a₁ a₂ a₃ a₄ x : ℝ) :
    (exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval x =
      a₀ + a₁ * x + a₂ * x ^ 2 + a₃ * x ^ 3 + a₄ * x ^ 4 := by
  simp [exampleGeneralF]

/-- General polynomial $g(x) = b_0 + b_1 x + b_2 x^2$ of degree at most $2$. -/
def exampleGeneralG (b₀ b₁ b₂ : ℝ) : ℝ[X] :=
  C b₀ + C b₁ * X + C b₂ * X ^ 2

@[simp]
theorem exampleGeneralG_eval (b₀ b₁ b₂ x : ℝ) :
    (exampleGeneralG b₀ b₁ b₂).eval x = b₀ + b₁ * x + b₂ * x ^ 2 := by
  simp [exampleGeneralG]

private theorem integral_exampleGeneralF_part
    (a₀ a₁ a₂ a₃ a₄ r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * ((exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval (r * Real.cos θ) * (r * Real.sin θ))) =
      r * Real.pi * (a₀ + a₂ * r ^ 2 / 4 + a₄ * r ^ 4 / 8) := by
  have hexpand :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ *
          ((exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval (r * Real.cos θ) * (r * Real.sin θ))) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ((a₀ * r) * Real.sin θ ^ 2 +
            (a₁ * r ^ 2) * (Real.cos θ ^ (2 * 0 + 1) * Real.sin θ ^ 2) +
            (a₂ * r ^ 3) * (Real.cos θ ^ 2 * Real.sin θ ^ 2) +
            (a₃ * r ^ 4) * (Real.cos θ ^ (2 * 1 + 1) * Real.sin θ ^ 2) +
            (a₄ * r ^ 5) * (Real.cos θ ^ 4 * Real.sin θ ^ 2)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [exampleGeneralF_eval]
    ring
  have hc0 : IntervalIntegrable (fun θ ↦ (a₀ * r) * Real.sin θ ^ 2) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc1 :
      IntervalIntegrable (fun θ ↦ (a₁ * r ^ 2) * (Real.cos θ ^ (2 * 0 + 1) * Real.sin θ ^ 2))
        volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc2 :
      IntervalIntegrable (fun θ ↦ (a₂ * r ^ 3) * (Real.cos θ ^ 2 * Real.sin θ ^ 2))
        volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc3 :
      IntervalIntegrable (fun θ ↦ (a₃ * r ^ 4) * (Real.cos θ ^ (2 * 1 + 1) * Real.sin θ ^ 2))
        volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc4 :
      IntervalIntegrable (fun θ ↦ (a₄ * r ^ 5) * (Real.cos θ ^ 4 * Real.sin θ ^ 2))
        volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hexpand,
    intervalIntegral.integral_add (((hc0.add hc1).add hc2).add hc3) hc4,
    intervalIntegral.integral_add ((hc0.add hc1).add hc2) hc3,
    intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sin_sq_zero_two_pi, integral_cos_pow_odd_mul_sin_sq_zero_two_pi 0,
    integral_cos_sq_mul_sin_sq_zero_two_pi, integral_cos_pow_odd_mul_sin_sq_zero_two_pi 1,
    integral_cos_four_mul_sin_sq_zero_two_pi]
  ring

private theorem integral_exampleGeneralG_zero_pi (b₀ b₁ b₂ r : ℝ) :
    (∫ θ in (0 : ℝ)..Real.pi,
      Real.sin θ * (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)) =
      2 * b₀ + 2 * b₂ * r ^ 2 / 3 := by
  have hexpand :
      (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (b₀ * Real.sin θ + (b₁ * r) * (Real.cos θ * Real.sin θ) +
            (b₂ * r ^ 2) * (Real.cos θ ^ 2 * Real.sin θ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [exampleGeneralG_eval]
    ring
  have hc0 : IntervalIntegrable (fun θ ↦ b₀ * Real.sin θ) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc1 : IntervalIntegrable (fun θ ↦ (b₁ * r) * (Real.cos θ * Real.sin θ)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hc2 :
      IntervalIntegrable (fun θ ↦ (b₂ * r ^ 2) * (Real.cos θ ^ 2 * Real.sin θ)) volume 0 Real.pi :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hexpand,
    intervalIntegral.integral_add (hc0.add hc1) hc2,
    intervalIntegral.integral_add hc0 hc1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    integral_sin_zero_pi, integral_cos_mul_sin_zero_pi, integral_cos_sq_mul_sin_zero_pi]
  ring

private theorem intervalIntegrable_exampleGeneralG_sign_zero_pi
    (b₀ b₁ b₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable
      (fun θ ↦ Real.sin θ * (Real.sign (r * Real.sin θ) *
        (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)))
      volume 0 Real.pi := by
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hcont :
      Continuous (fun θ ↦ Real.sin θ *
        (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)) := by
    simp only [exampleGeneralG_eval]
    fun_prop
  refine (hcont.intervalIntegrable 0 Real.pi).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
  rw [Set.uIoc_of_le hpi_le] at hθ
  by_cases hθ_pi : θ = Real.pi
  · subst hθ_pi
    simp
  · have hsin_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθ_pi)
    have hsign : Real.sign (r * Real.sin θ) = 1 := Real.sign_of_pos (mul_pos hr hsin_pos)
    simp [hsign]

private theorem intervalIntegrable_exampleGeneralG_sign_pi_two_pi
    (b₀ b₁ b₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable
      (fun θ ↦ Real.sin θ * (Real.sign (r * Real.sin θ) *
        (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)))
      volume Real.pi (2 * Real.pi) := by
  have h2pi_le : Real.pi ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hcont :
      Continuous (fun θ ↦ -Real.sin θ *
        (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)) := by
    simp only [exampleGeneralG_eval]
    fun_prop
  refine (hcont.intervalIntegrable Real.pi (2 * Real.pi)).congr_ae ?_
  rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_uIoc]
  refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
  rw [Set.uIoc_of_le h2pi_le] at hθ
  by_cases hθ_2pi : θ = 2 * Real.pi
  · subst hθ_2pi
    simp
  · have hsub_pos : 0 < Real.sin (θ - Real.pi) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1)
        (by linarith [lt_of_le_of_ne hθ.2 hθ_2pi])
    have hsin_neg : Real.sin θ < 0 := by
      rw [Real.sin_sub_pi] at hsub_pos
      linarith
    have hsign : Real.sign (r * Real.sin θ) = -1 :=
      Real.sign_of_neg (mul_neg_of_pos_of_neg hr hsin_neg)
    rw [hsign]
    ring

private theorem integral_exampleGeneralG_sign_part
    (b₀ b₁ b₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Real.sin θ * (Real.sign (r * Real.sin θ) *
        (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) =
      4 * b₀ + 4 * b₂ * r ^ 2 / 3 := by
  have hpi_le : (0 : ℝ) ≤ Real.pi := Real.pi_pos.le
  have hsplit :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.sin θ * (Real.sign (r * Real.sin θ) *
          (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) =
        (∫ θ in (0 : ℝ)..Real.pi,
          Real.sin θ * (Real.sign (r * Real.sin θ) *
            (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) +
        (∫ θ in Real.pi..(2 * Real.pi),
          Real.sin θ * (Real.sign (r * Real.sin θ) *
            (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_exampleGeneralG_sign_zero_pi b₀ b₁ b₂ hr)
      (intervalIntegrable_exampleGeneralG_sign_pi_two_pi b₀ b₁ b₂ hr)).symm
  have hfirst :
      (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ * (Real.sign (r * Real.sin θ) *
          (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) =
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin θ * (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ) := by
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le hpi_le] at hθ
    by_cases hθ_pi : θ = Real.pi
    · subst hθ_pi
      simp
    · have hsin_pos : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (lt_of_le_of_ne hθ.2 hθ_pi)
      have hsign : Real.sign (r * Real.sin θ) = 1 := Real.sign_of_pos (mul_pos hr hsin_pos)
      simp [hsign]
  have hshift :
      (∫ θ in Real.pi..(2 * Real.pi),
        Real.sin θ * (Real.sign (r * Real.sin θ) *
          (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) =
        ∫ u in (0 : ℝ)..Real.pi,
          Real.sin (u + Real.pi) * (Real.sign (r * Real.sin (u + Real.pi)) *
            (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos (u + Real.pi))) := by
    have hcomp :=
      intervalIntegral.integral_comp_add_right
        (fun θ ↦ Real.sin θ * (Real.sign (r * Real.sin θ) *
          (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)))
        Real.pi (a := (0 : ℝ)) (b := Real.pi)
    simpa [zero_add, two_mul] using hcomp.symm
  have hsecond :
      (∫ θ in Real.pi..(2 * Real.pi),
        Real.sin θ * (Real.sign (r * Real.sin θ) *
          (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) =
        ∫ u in (0 : ℝ)..Real.pi,
          Real.sin u * (exampleGeneralG b₀ (-b₁) b₂).eval (r * Real.cos u) := by
    rw [hshift]
    refine intervalIntegral.integral_congr_ae ?_
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le hpi_le] at hu
    by_cases hu_pi : u = Real.pi
    · subst hu_pi
      simp
    · have hsin_pos : 0 < Real.sin u :=
        Real.sin_pos_of_pos_of_lt_pi hu.1 (lt_of_le_of_ne hu.2 hu_pi)
      have hsign : Real.sign (r * -Real.sin u) = -1 :=
        Real.sign_of_neg (mul_neg_of_pos_of_neg hr (neg_lt_zero.mpr hsin_pos))
      simp only [Real.sin_add_pi, Real.cos_add_pi, hsign, exampleGeneralG_eval]
      ring
  rw [hsplit, hfirst, hsecond,
    integral_exampleGeneralG_zero_pi b₀ b₁ b₂ r,
    integral_exampleGeneralG_zero_pi b₀ (-b₁) b₂ r]
  ring

/-- Exact closed-form evaluation of the first-order averaged function $F_0(r)$ for the general
degree-$(4, 2)$ system in Section 4 (`main.tex:323`). -/
theorem example_averagedFunc_eq (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ : ℝ) {r : ℝ} (hr : 0 < r) :
    averagedFunc (exampleGeneralF a₀ a₁ a₂ a₃ a₄) (exampleGeneralG b₀ b₁ b₂) r =
      (r * (3 * Real.pi * (8 * a₀ + 2 * a₂ * r ^ 2 + a₄ * r ^ 4) + 32 * b₂ * r) + 96 * b₀) /
        (48 * Real.pi) := by
  rw [averagedFunc_def]
  have hsplit :
      (∫ θ in (0 : ℝ)..(2 * Real.pi),
        firstOrderAvgIntegrand (exampleGeneralF a₀ a₁ a₂ a₃ a₄) (exampleGeneralG b₀ b₁ b₂) r θ) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ *
            ((exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval (r * Real.cos θ) * (r * Real.sin θ))) +
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          Real.sin θ * (Real.sign (r * Real.sin θ) *
            (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) := by
    have hcongr :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          firstOrderAvgIntegrand (exampleGeneralF a₀ a₁ a₂ a₃ a₄) (exampleGeneralG b₀ b₁ b₂) r θ) =
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (Real.sin θ *
              ((exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval (r * Real.cos θ) * (r * Real.sin θ)) +
            Real.sin θ * (Real.sign (r * Real.sin θ) *
              (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ))) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      simp only [firstOrderAvgIntegrand_apply, polarPerturbation_apply]
      ring
    have hf_cont :
        Continuous (fun θ ↦ Real.sin θ *
          ((exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval (r * Real.cos θ) * (r * Real.sin θ))) := by
      simp only [exampleGeneralF_eval]
      fun_prop
    have hf_int :
        IntervalIntegrable
          (fun θ ↦ Real.sin θ *
            ((exampleGeneralF a₀ a₁ a₂ a₃ a₄).eval (r * Real.cos θ) * (r * Real.sin θ)))
          volume 0 (2 * Real.pi) :=
      hf_cont.intervalIntegrable 0 (2 * Real.pi)
    have hg_int :
        IntervalIntegrable
          (fun θ ↦ Real.sin θ * (Real.sign (r * Real.sin θ) *
            (exampleGeneralG b₀ b₁ b₂).eval (r * Real.cos θ)))
          volume 0 (2 * Real.pi) :=
      (intervalIntegrable_exampleGeneralG_sign_zero_pi b₀ b₁ b₂ hr).trans
        (intervalIntegrable_exampleGeneralG_sign_pi_two_pi b₀ b₁ b₂ hr)
    rw [hcongr, intervalIntegral.integral_add hf_int hg_int]
  rw [hsplit, integral_exampleGeneralF_part, integral_exampleGeneralG_sign_part b₀ b₁ b₂ hr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Counterexample showing the leading factor of $\varepsilon$ in `main.tex:323` is extraneous:
for $a_0 = a_2 = a_4 = b_0 = 0$, $b_2 = 1$, $r = 1$, and $\varepsilon = 2$,
$F_0(1) = \frac{2}{3\pi} \neq 2 \cdot \frac{2}{3\pi}$. -/
theorem erratum_example_averagedFunc_stray_eps_counterexample :
    averagedFunc (exampleGeneralF 0 0 0 0 0) (exampleGeneralG 0 0 1) 1 = 2 / (3 * Real.pi) ∧
      averagedFunc (exampleGeneralF 0 0 0 0 0) (exampleGeneralG 0 0 1) 1 ≠
        (2 : ℝ) * ((1 * (3 * Real.pi * (8 * 0 + 2 * 0 * 1 ^ 2 + 0 * 1 ^ 4) + 32 * 1 * 1) +
          96 * 0) / (48 * Real.pi)) := by
  have heq :
      averagedFunc (exampleGeneralF 0 0 0 0 0) (exampleGeneralG 0 0 1) 1 = 2 / (3 * Real.pi) := by
    rw [example_averagedFunc_eq _ _ _ _ _ _ _ _ one_pos]
    have hpi := Real.pi_ne_zero
    field_simp [hpi]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq]
  have hpi := Real.pi_pos
  intro hcontra
  have hmul := congrArg (fun x : ℝ ↦ x * (48 * Real.pi)) hcontra
  field_simp [hpi.ne'] at hmul
  linarith

/-! ### 3. Root-Forcing Linear System at $r = 1, 2, 3, 4$ -/

/-- Forcing $F_0(1) = F_0(2) = F_0(3) = F_0(4) = 0$ uniquely determines $a_0, a_2, a_4, b_0$
in terms of $b_2$ (`\eqref{roots-aver-ex}`, `main.tex:326-337`). -/
theorem example_roots_linear_system_iff (a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ : ℝ) :
    let F₀ := averagedFunc (exampleGeneralF a₀ a₁ a₂ a₃ a₄) (exampleGeneralG b₀ b₁ b₂)
    (F₀ 1 = 0 ∧ F₀ 2 = 0 ∧ F₀ 3 = 0 ∧ F₀ 4 = 0) ↔
      (a₀ = -476 * b₂ / (225 * Real.pi) ∧
       a₂ = -52 * b₂ / (45 * Real.pi) ∧
       a₄ = 8 * b₂ / (225 * Real.pi) ∧
       b₀ = 4 * b₂ / 15) := by
  dsimp only
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h48pi : (48 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hpi
  rw [example_averagedFunc_eq a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ (by norm_num : (0 : ℝ) < 1),
    example_averagedFunc_eq a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ (by norm_num : (0 : ℝ) < 2),
    example_averagedFunc_eq a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ (by norm_num : (0 : ℝ) < 3),
    example_averagedFunc_eq a₀ a₁ a₂ a₃ a₄ b₀ b₁ b₂ (by norm_num : (0 : ℝ) < 4)]
  simp only [div_eq_zero_iff, h48pi, or_false]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have e1 :
        24 * Real.pi * a₀ + 6 * Real.pi * a₂ + 3 * Real.pi * a₄ + 96 * b₀ + 32 * b₂ = 0 := by
      linarith
    have e2 :
        48 * Real.pi * a₀ + 48 * Real.pi * a₂ + 96 * Real.pi * a₄ + 96 * b₀ + 128 * b₂ = 0 := by
      linarith
    have e3 :
        72 * Real.pi * a₀ + 162 * Real.pi * a₂ + 729 * Real.pi * a₄ + 96 * b₀ + 288 * b₂ = 0 := by
      linarith
    have e4 :
        96 * Real.pi * a₀ + 384 * Real.pi * a₂ + 3072 * Real.pi * a₄ + 96 * b₀ + 512 * b₂ = 0 := by
      linarith
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_div_iff (mul_ne_zero (by norm_num) hpi)]
      linarith
    · rw [eq_div_iff (mul_ne_zero (by norm_num) hpi)]
      linarith
    · rw [eq_div_iff (mul_ne_zero (by norm_num) hpi)]
      linarith
    · linarith
  · rintro ⟨ha₀, ha₂, ha₄, hb₀⟩
    subst ha₀ ha₂ ha₄ hb₀
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp [hpi]; ring

/-! ### 4. Specialized Four-Limit-Cycle System and Stability Analysis -/

/-- Specialized polynomial $f(x) = \frac{8 x^4}{225\pi} - \frac{52 x^2}{45\pi} - \frac{476}{225\pi}$
for the four-limit-cycle system `\eqref{ex-4-cycles}` (`main.tex:339-343`). -/
def exampleFourCyclesF : ℝ[X] :=
  exampleGeneralF (-476 / (225 * Real.pi)) 0 (-52 / (45 * Real.pi)) 0 (8 / (225 * Real.pi))

@[simp]
theorem exampleFourCyclesF_eval (x : ℝ) :
    exampleFourCyclesF.eval x =
      -476 / (225 * Real.pi) + -52 / (45 * Real.pi) * x ^ 2 + 8 / (225 * Real.pi) * x ^ 4 := by
  simp [exampleFourCyclesF]

/-- Specialized polynomial $g(x) = x^2 + \frac{4}{15}$ for the four-limit-cycle system
`\eqref{ex-4-cycles}` (`main.tex:339-343`). -/
def exampleFourCyclesG : ℝ[X] :=
  exampleGeneralG (4 / 15) 0 1

@[simp]
theorem exampleFourCyclesG_eval (x : ℝ) :
    exampleFourCyclesG.eval x = 4 / 15 + x ^ 2 := by
  simp [exampleFourCyclesG]

/-- The specialized polynomial `exampleFourCyclesF` has degree $4$. -/
theorem exampleFourCyclesF_natDegree :
    exampleFourCyclesF.natDegree = 4 := by
  have ha₄ : (8 / (225 * Real.pi) : ℝ) ≠ 0 :=
    div_ne_zero (by norm_num) (mul_ne_zero (by norm_num) Real.pi_ne_zero)
  have hlead : (C (8 / (225 * Real.pi)) * X ^ 4 : ℝ[X]).natDegree = 4 :=
    natDegree_C_mul_X_pow 4 _ ha₄
  have hlow :
      (C (-476 / (225 * Real.pi)) + C (0 : ℝ) * X + C (-52 / (45 * Real.pi)) * X ^ 2 +
        C (0 : ℝ) * X ^ 3 : ℝ[X]).natDegree <
        (C (8 / (225 * Real.pi)) * X ^ 4 : ℝ[X]).natDegree := by
    rw [hlead]
    simp only [map_zero, zero_mul, add_zero]
    refine lt_of_le_of_lt (natDegree_add_le _ _) (max_lt ?_ ?_)
    · rw [natDegree_C]
      norm_num
    · exact lt_of_le_of_lt (natDegree_C_mul_X_pow_le _ _) (by norm_num)
  calc
    exampleFourCyclesF.natDegree =
        (C (8 / (225 * Real.pi)) * X ^ 4 : ℝ[X]).natDegree := by
      rw [exampleFourCyclesF, exampleGeneralF]
      exact natDegree_add_eq_right_of_natDegree_lt hlow
    _ = 4 := hlead

/-- The specialized polynomial `exampleFourCyclesG` has degree $2$. -/
theorem exampleFourCyclesG_natDegree :
    exampleFourCyclesG.natDegree = 2 := by
  have hlead : (C (1 : ℝ) * X ^ 2 : ℝ[X]).natDegree = 2 :=
    natDegree_C_mul_X_pow 2 1 one_ne_zero
  have hlow :
      (C (4 / 15 : ℝ) + C (0 : ℝ) * X : ℝ[X]).natDegree <
        (C (1 : ℝ) * X ^ 2 : ℝ[X]).natDegree := by
    rw [hlead]
    simp only [map_zero, zero_mul, add_zero, natDegree_C]
    norm_num
  calc
    exampleFourCyclesG.natDegree = (C (1 : ℝ) * X ^ 2 : ℝ[X]).natDegree := by
      rw [exampleFourCyclesG, exampleGeneralG]
      exact natDegree_add_eq_right_of_natDegree_lt hlow
    _ = 2 := hlead

/-- Factored form of the averaged function on $r > 0$:
$$F_0(r) = \frac{(r - 1)(r - 2)(r - 3)(r - 4)(r + 10)}{450\pi}.$$ -/
theorem exampleFourCycles_averagedFunc_factor {r : ℝ} (hr : 0 < r) :
    averagedFunc exampleFourCyclesF exampleFourCyclesG r =
      (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) / (450 * Real.pi) := by
  rw [exampleFourCyclesF, exampleFourCyclesG,
    example_averagedFunc_eq _ _ _ _ _ _ _ _ hr]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- The positive roots of $F_0(r)$ for the specialized system are precisely $r = 1, 2, 3, 4$. -/
theorem exampleFourCycles_pos_roots_iff {r : ℝ} (hr : 0 < r) :
    averagedFunc exampleFourCyclesF exampleFourCyclesG r = 0 ↔
      r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by
  rw [exampleFourCycles_averagedFunc_factor hr]
  have hden : (450 * Real.pi : ℝ) ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
  have hr10 : r + 10 ≠ 0 := by linarith
  simp only [div_eq_zero_iff, hden, or_false, mul_eq_zero, hr10, sub_eq_zero]
  tauto

/-- Exact derivative of $F_0(r)$ at every $r > 0$:
$$F_0'(r) = \frac{5 r^4 - 195 r^2 + 600 r - 476}{450\pi}.$$ -/
theorem exampleFourCycles_hasDerivAt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG)
      ((5 * r ^ 4 - 195 * r ^ 2 + 600 * r - 476) / (450 * Real.pi)) r := by
  let Q : ℝ → ℝ := fun s ↦ (s - 1) * (s - 2) * (s - 3) * (s - 4) * (s + 10) / (450 * Real.pi)
  have hQ : HasDerivAt Q ((5 * r ^ 4 - 195 * r ^ 2 + 600 * r - 476) / (450 * Real.pi)) r := by
    have hd1 : HasDerivAt (fun s : ℝ ↦ s - 1) 1 r := (hasDerivAt_id r).sub_const 1
    have hd2 : HasDerivAt (fun s : ℝ ↦ s - 2) 1 r := (hasDerivAt_id r).sub_const 2
    have hd3 : HasDerivAt (fun s : ℝ ↦ s - 3) 1 r := (hasDerivAt_id r).sub_const 3
    have hd4 : HasDerivAt (fun s : ℝ ↦ s - 4) 1 r := (hasDerivAt_id r).sub_const 4
    have hd5 : HasDerivAt (fun s : ℝ ↦ s + 10) 1 r := (hasDerivAt_id r).add_const 10
    have hprod := (((hd1.mul hd2).mul hd3).mul hd4).mul hd5
    convert hprod.div_const (450 * Real.pi) using 1
    simp only [Pi.mul_apply]
    ring
  have hev : averagedFunc exampleFourCyclesF exampleFourCyclesG =ᶠ[nhds r] Q := by
    filter_upwards [Ioi_mem_nhds hr] with s hs
    exact exampleFourCycles_averagedFunc_factor hs
  exact hQ.congr_of_eventuallyEq hev

/-- Exact derivative values and alternating strict signs at the four positive roots
$r = 1, 2, 3, 4$, corresponding to unstable, stable, unstable, and stable limit cycles
(`main.tex:352`). -/
theorem exampleFourCycles_deriv_at_roots :
    HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG) (-11 / (75 * Real.pi)) 1 ∧
    HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG) (4 / (75 * Real.pi)) 2 ∧
    HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG) (-13 / (225 * Real.pi)) 3 ∧
    HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG) (14 / (75 * Real.pi)) 4 ∧
    deriv (averagedFunc exampleFourCyclesF exampleFourCyclesG) 1 < 0 ∧
    0 < deriv (averagedFunc exampleFourCyclesF exampleFourCyclesG) 2 ∧
    deriv (averagedFunc exampleFourCyclesF exampleFourCyclesG) 3 < 0 ∧
    0 < deriv (averagedFunc exampleFourCyclesF exampleFourCyclesG) 4 := by
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd1 :
      HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG)
        (-11 / (75 * Real.pi)) 1 := by
    convert exampleFourCycles_hasDerivAt (by norm_num : (0 : ℝ) < 1) using 1
    field_simp [hpi]
    ring
  have hd2 :
      HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG)
        (4 / (75 * Real.pi)) 2 := by
    convert exampleFourCycles_hasDerivAt (by norm_num : (0 : ℝ) < 2) using 1
    field_simp [hpi]
    ring
  have hd3 :
      HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG)
        (-13 / (225 * Real.pi)) 3 := by
    convert exampleFourCycles_hasDerivAt (by norm_num : (0 : ℝ) < 3) using 1
    field_simp [hpi]
    ring
  have hd4 :
      HasDerivAt (averagedFunc exampleFourCyclesF exampleFourCyclesG)
        (14 / (75 * Real.pi)) 4 := by
    convert exampleFourCycles_hasDerivAt (by norm_num : (0 : ℝ) < 4) using 1
    field_simp [hpi]
    ring
  refine ⟨hd1, hd2, hd3, hd4, ?_, ?_, ?_, ?_⟩
  · rw [hd1.deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · rw [hd2.deriv]
    positivity
  · rw [hd3.deriv]
    exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  · rw [hd4.deriv]
    positivity

/-- Exact sign profile of $F_0(r)$ across the five intervals $(0, 1)$, $(1, 2)$, $(2, 3)$,
$(3, 4)$, and $(4, \infty)$ (`main.tex:352`): positive on $(0, 1) \cup (2, 3) \cup (4, \infty)$
(inward radial drift for $\varepsilon > 0$) and negative on $(1, 2) \cup (3, 4)$ (outward drift). -/
theorem exampleFourCycles_sign_intervals :
    (∀ r ∈ Set.Ioo (0 : ℝ) 1, 0 < averagedFunc exampleFourCyclesF exampleFourCyclesG r) ∧
    (∀ r ∈ Set.Ioo (1 : ℝ) 2, averagedFunc exampleFourCyclesF exampleFourCyclesG r < 0) ∧
    (∀ r ∈ Set.Ioo (2 : ℝ) 3, 0 < averagedFunc exampleFourCyclesF exampleFourCyclesG r) ∧
    (∀ r ∈ Set.Ioo (3 : ℝ) 4, averagedFunc exampleFourCyclesF exampleFourCyclesG r < 0) ∧
    (∀ r ∈ Set.Ioi (4 : ℝ), 0 < averagedFunc exampleFourCyclesF exampleFourCyclesG r) := by
  have hden : 0 < (450 * Real.pi : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    rw [exampleFourCycles_averagedFunc_factor hr.1]
    have hnum : 0 < (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) := by
      have ha : 0 < (r - 1) * (r - 2) :=
        mul_pos_of_neg_of_neg (by linarith [hr.2]) (by linarith [hr.2])
      have hb : 0 < (r - 3) * (r - 4) :=
        mul_pos_of_neg_of_neg (by linarith [hr.2]) (by linarith [hr.2])
      have hc : 0 < r + 10 := by linarith [hr.1]
      calc 0 < ((r - 1) * (r - 2)) * ((r - 3) * (r - 4)) * (r + 10) := by positivity
        _ = (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) := by ring
    exact div_pos hnum hden
  · intro r hr
    rw [exampleFourCycles_averagedFunc_factor (by linarith [hr.1])]
    have hnum : (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) < 0 := by
      have h1 : 0 < r - 1 := by linarith [hr.1]
      have h2 : r - 2 < 0 := by linarith [hr.2]
      have h34 : 0 < (r - 3) * (r - 4) :=
        mul_pos_of_neg_of_neg (by linarith [hr.2]) (by linarith [hr.2])
      have h5 : 0 < r + 10 := by linarith [hr.1]
      have h12 : (r - 1) * (r - 2) < 0 := mul_neg_of_pos_of_neg h1 h2
      have h1234 : (r - 1) * (r - 2) * (r - 3) * (r - 4) < 0 := by
        calc (r - 1) * (r - 2) * (r - 3) * (r - 4)
            = ((r - 1) * (r - 2)) * ((r - 3) * (r - 4)) := by ring
          _ < 0 := mul_neg_of_neg_of_pos h12 h34
      exact mul_neg_of_neg_of_pos h1234 h5
    exact div_neg_of_neg_of_pos hnum hden
  · intro r hr
    rw [exampleFourCycles_averagedFunc_factor (by linarith [hr.1])]
    have hnum : 0 < (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) := by
      have h1 : 0 < r - 1 := by linarith [hr.1]
      have h2 : 0 < r - 2 := by linarith [hr.1]
      have h34 : 0 < (r - 3) * (r - 4) :=
        mul_pos_of_neg_of_neg (by linarith [hr.2]) (by linarith [hr.2])
      have h5 : 0 < r + 10 := by linarith [hr.1]
      calc 0 < (r - 1) * (r - 2) * ((r - 3) * (r - 4)) * (r + 10) := by positivity
        _ = (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) := by ring
    exact div_pos hnum hden
  · intro r hr
    rw [exampleFourCycles_averagedFunc_factor (by linarith [hr.1])]
    have hnum : (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) < 0 := by
      have h1 : 0 < r - 1 := by linarith [hr.1]
      have h2 : 0 < r - 2 := by linarith [hr.1]
      have h3 : 0 < r - 3 := by linarith [hr.1]
      have h4 : r - 4 < 0 := by linarith [hr.2]
      have h5 : 0 < r + 10 := by linarith [hr.1]
      have h123 : 0 < (r - 1) * (r - 2) * (r - 3) := by positivity
      have h1234 : (r - 1) * (r - 2) * (r - 3) * (r - 4) < 0 := mul_neg_of_pos_of_neg h123 h4
      exact mul_neg_of_neg_of_pos h1234 h5
    exact div_neg_of_neg_of_pos hnum hden
  · intro r hr
    rw [Set.mem_Ioi] at hr
    rw [exampleFourCycles_averagedFunc_factor (by linarith)]
    have hnum : 0 < (r - 1) * (r - 2) * (r - 3) * (r - 4) * (r + 10) := by
      have h1 : 0 < r - 1 := by linarith
      have h2 : 0 < r - 2 := by linarith
      have h3 : 0 < r - 3 := by linarith
      have h4 : 0 < r - 4 := by linarith
      have h5 : 0 < r + 10 := by linarith
      positivity
    exact div_pos hnum hden

end Papers.arxiv_2307_09599
