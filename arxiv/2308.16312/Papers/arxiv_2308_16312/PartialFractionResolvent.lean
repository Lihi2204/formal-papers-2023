module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Aycock, "On Euler's Solution of
   the simple Difference Equation", arXiv:2308.16312 (v1), https://arxiv.org/abs/2308.16312,
   DOI: https://doi.org/10.56031/2693-9908.1058. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_16312.FiniteOrderODE

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ZetaValues

/-!
# Linear Counterexample, Partial Fractions, and Resolvent Iterated Integrals

Formalization of Subsection 3.1 and the partial-fraction, Laurent-comparison, and iterated-integral
ingredients of Subsections 3.2–3.3 of Alexander Aycock, *"On Euler's Solution of the simple
Difference Equation"* (`arXiv:2308.16312v1`).

## Main declarations

- `Papers.«arxiv-2308.16312».linearDiffGeneralSol`: exact general solution
  $f(x) = \frac{1}{2}x(x-1) + h(x)$ of $f(x+1) - f(x) = x$.
- `Papers.«arxiv-2308.16312».forwardDiff_eulerLinearCandidate`: Euler's uncorrected series applied
  to $g(x) = x$ yields $\Delta f(x) = x + \frac{1}{2}$, off by $-\frac{x}{2}$ from the true
  solution.
- `Papers.«arxiv-2308.16312».hasSum_inv_exp_sub_one`: partial fraction expansion
  $\frac{1}{e^z - 1} = -\frac{1}{2} + \frac{1}{z} + \sum_{k=1}^\infty
  (\frac{1}{z - 2\pi i k} + \frac{1}{z + 2\pi i k})$ for $z \notin 2\pi i\mathbb{Z}$.
- `Papers.«arxiv-2308.16312».laurent_remainder_eq_neg_half`: Laurent expansion comparison at $z = 0$
  uniquely identifies the constant term $R(0) = -\frac{1}{2}$.
- `Papers.«arxiv-2308.16312».iteratedIntegral_succ_eq_cauchy`: Cauchy's $n$-fold iterated integral
  formula $(\int_a^x)^n g = \int_a^x \frac{(x-t)^{n-1}}{(n-1)!} g(t)\,dt$.
- `Papers.«arxiv-2308.16312».hasSum_resolvent_kernel`: resolvent kernel series
  $\sum_{n=0}^\infty \alpha^n (\int_a^x)^{n+1} g = \int_a^x e^{\alpha(x-t)} g(t)\,dt$.

## Source correspondence

- `eq: Example Linear Difference` (`main.tex:138`), `eq: Solution Linear Difference`
  (`main.tex:144`): `linearDiffGeneralSol`, `forwardDiff_linearDiffGeneralSol_iff`.
- Subsection 3.1 (`main.tex:151–176`): `exp_mul_integral_id_mul_exp`, `hasSum_basel_symm`,
  `eulerLinearCandidate`, `forwardDiff_eulerLinearCandidate`.
- `eq: Partial Fraction Decomposition` (`main.tex:199`): `hasSum_inv_exp_sub_one`.
- `eq: Iterated integral` (`main.tex:216`) and resolvent series (`main.tex:222`):
  `iteratedIntegral`, `iteratedIntegral_succ_eq_cauchy`, `hasSum_resolvent_kernel`.
- `eq: Partial Fraction Euler` (`main.tex:239`), `eq: Direct Expansion` (`main.tex:245`):
  `tendsto_inv_exp_sub_one_sub_inv`, `laurent_remainder_eq_neg_half`.
-/

namespace Papers.arxiv_2308_16312

open scoped BigOperators Topology
open Complex Filter MeasureTheory Set intervalIntegral

public section

/-! ### Subsection 3.1: Example of Linearly Increasing Differences -/

/-- General solution $f(x) = \frac{1}{2} x (x - 1) + h(x)$ of the linear difference equation
$f(x + 1) - f(x) = x$ (`eq: Solution Linear Difference`). -/
@[expose] noncomputable def linearDiffGeneralSol (h : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * ((x : ℂ) - 1) / 2 + h x

lemma linearDiffGeneralSol_def (h : ℝ → ℂ) (x : ℝ) :
    linearDiffGeneralSol h x = (x : ℂ) * ((x : ℂ) - 1) / 2 + h x := rfl

/-- $f(x) = \frac{1}{2} x (x - 1) + h(x)$ solves $f(x + 1) - f(x) = x$
(`eq: Example Linear Difference`) if and only if $h$ is $1$-periodic. -/
theorem forwardDiff_linearDiffGeneralSol_iff (h : ℝ → ℂ) :
    (∀ x : ℝ, forwardDiff (linearDiffGeneralSol h) x = (x : ℂ)) ↔ IsPeriodicOne h := by
  simp only [forwardDiff_def, linearDiffGeneralSol_def, isPeriodicOne_iff, ofReal_add, ofReal_one]
  constructor
  · intro H x
    have hx := H x
    linear_combination hx
  · intro H x
    rw [H x]
    ring

/-- Integration-by-parts evaluation for $g(t) = t$ (`main.tex:151`): for
$k \in \mathbb{Z} \setminus \{0\}$,
$e^{-2\pi i k x} \int_0^x t e^{2\pi i k t}\,dt =
\frac{1 - 2\pi i k x}{4\pi^2 k^2} - \frac{e^{-2\pi i k x}}{4\pi^2 k^2}$. -/
theorem exp_mul_integral_id_mul_exp (k : ℤ) (hk : k ≠ 0) (x : ℝ) :
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        ∫ t in (0 : ℝ)..x, (t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      (1 - 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) -
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
  set α : ℂ := 2 * Real.pi * Complex.I * (k : ℂ)
  have hα : α ≠ 0 := by
    dsimp [α]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero))
      I_ne_zero) (Int.cast_ne_zero.mpr hk)
  let F : ℝ → ℂ := fun t ↦ ((t : ℂ) / α - 1 / α ^ 2) * Complex.exp (α * (t : ℂ))
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) x,
      HasDerivAt F ((t : ℂ) * Complex.exp (α * (t : ℂ))) t := by
    intro t _
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ) / α - 1 / α ^ 2) (1 / α) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp).div_const α).sub_const (1 / α ^ 2)
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (α * (s : ℂ)))
        (Complex.exp (α * (t : ℂ)) * α) t := by
      have hlin : HasDerivAt (fun s : ℝ ↦ α * (s : ℂ)) (α * 1) t :=
        ((hasDerivAt_id t).ofReal_comp).const_mul α
      rw [mul_one] at hlin
      exact (Complex.hasDerivAt_exp (α * (t : ℂ))).comp t hlin
    have hprod := ht.mul hexp
    have hval : 1 / α * Complex.exp (α * (t : ℂ)) +
        ((t : ℂ) / α - 1 / α ^ 2) * (Complex.exp (α * (t : ℂ)) * α) =
        (t : ℂ) * Complex.exp (α * (t : ℂ)) := by
      field_simp [hα]
      ring
    rwa [hval] at hprod
  have hint : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) * Complex.exp (α * (t : ℂ))) volume 0 x := by
    refine Continuous.intervalIntegrable ?_ 0 x
    exact Complex.continuous_ofReal.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  rw [integral_eq_sub_of_hasDerivAt hderiv hint]
  have hα2 : α ^ 2 = -(4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
    dsimp [α]
    calc (2 * (Real.pi : ℂ) * I * (k : ℂ)) ^ 2
        = 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * I ^ 2 := by ring
      _ = -(4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by rw [I_sq]; ring
  have hexp_mul : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      Complex.exp (α * (x : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ) + α * (x : ℂ) = 0 := by
      dsimp [α]
      ring
    rw [hzero, Complex.exp_zero]
  dsimp [F]
  simp only [zero_div, zero_sub, mul_zero, Complex.exp_zero, mul_one, sub_neg_eq_add]
  calc
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        (((x : ℂ) / α - 1 / α ^ 2) * Complex.exp (α * (x : ℂ)) + 1 / α ^ 2)
      = ((x : ℂ) / α - 1 / α ^ 2) *
          (Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
            Complex.exp (α * (x : ℂ))) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) * (1 / α ^ 2) := by ring
    _ = ((x : ℂ) / α - 1 / α ^ 2) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) / α ^ 2 := by
        rw [hexp_mul, mul_one, mul_one_div]
    _ = (1 - 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
          (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) -
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
          (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
        have hxα : (x : ℂ) / α = -(2 * (Real.pi : ℂ) * I * (k : ℂ) * (x : ℂ)) /
            (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
          have hαx : (x : ℂ) / α = (α * (x : ℂ)) / α ^ 2 := by
            field_simp [hα]
          rw [hαx, hα2]
          dsimp [α]
          ring
        rw [hxα, hα2]
        ring

/-- Basel series identity $\sum_{k=1}^\infty \frac{1}{2\pi^2 k^2} = \frac{1}{12}$
(`main.tex:166`). -/
theorem hasSum_basel_symm :
    HasSum (fun k : ℕ+ ↦ (1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)) (1 / 12 : ℂ) := by
  have hzeta : HasSum (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    have h0 : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
      refine (hasSum_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr ?_
      simpa using hasSum_zeta_two
    have heq : (fun n : ℕ+ ↦ (1 : ℝ) / (n : ℝ) ^ 2) =
        (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2) ∘ Equiv.pnatEquivNat := by
      ext k
      simp only [Function.comp_apply, Equiv.pnatEquivNat]
      congr 2
      exact_mod_cast (Nat.sub_add_cancel k.pos).symm
    rw [heq]
    exact (Equiv.hasSum_iff Equiv.pnatEquivNat).mpr h0
  have hzetaC : HasSum (fun n : ℕ+ ↦ (1 : ℂ) / (n : ℂ) ^ 2) ((Real.pi : ℂ) ^ 2 / 6) := by
    have hmap := Complex.ofRealCLM.hasSum hzeta
    simpa using hmap
  have hmul := hzetaC.mul_left ((1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2))
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  convert hmul using 1
  · ext k
    ring
  · field_simp [hpi]
    ring

/-- Symmetric $k$-th mode in Euler's uncorrected series for $g(x) = x$ (`main.tex:156`). -/
@[expose] noncomputable def eulerLinearPairTerm (k : ℕ+) (x : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      (∫ t in (0 : ℝ)..x, (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ))) +
    Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      (∫ t in (0 : ℝ)..x, (t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)))

lemma eulerLinearPairTerm_eq (k : ℕ+) (x : ℝ) :
    eulerLinearPairTerm k x =
      (1 : ℂ) / (2 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) -
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
  have hk_pos : (k : ℤ) ≠ 0 := Int.ofNat_ne_zero.mpr k.ne_zero
  have hk_neg : (-(k : ℤ)) ≠ 0 := neg_ne_zero.mpr hk_pos
  have hpos := exp_mul_integral_id_mul_exp (k : ℤ) hk_pos x
  have hpos' : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      ∫ t in (0 : ℝ)..x, (t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      (1 - 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) -
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
    simpa using hpos
  have hneg' : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
      ∫ t in (0 : ℝ)..x, (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
      (1 + 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) -
      Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
    have h0 := exp_mul_integral_id_mul_exp (-(k : ℤ)) hk_neg x
    simp only [Int.cast_neg] at h0
    have hneg_lhs : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) *
        ∫ t in (0 : ℝ)..x, (t : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (t : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * -((k : ℤ) : ℂ) * (x : ℂ)) *
          ∫ t in (0 : ℝ)..x,
            (t : ℂ) * Complex.exp (2 * Real.pi * Complex.I * -((k : ℤ) : ℂ) * (t : ℂ)) := by
      congr 1
      · congr 1; push_cast; ring
      · refine intervalIntegral.integral_congr fun t _ ↦ ?_
        congr 2; push_cast; ring
    rw [hneg_lhs, h0]
    push_cast
    have hmul : -2 * (Real.pi : ℂ) * Complex.I * -((k : ℕ) : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * ((k : ℕ) : ℂ) := by ring
    rw [hmul]
    ring
  dsimp [eulerLinearPairTerm]
  rw [hneg', hpos']
  ring

/-- Euler's uncorrected candidate solution for $g(x) = x$ (`main.tex:156, 174`). -/
@[expose] noncomputable def eulerLinearCandidate (x : ℝ) : ℂ :=
  (x : ℂ) ^ 2 / 2 + ∑' k : ℕ+, eulerLinearPairTerm k x

private lemma summable_oscillating_basel (x : ℝ) :
    Summable (fun k : ℕ+ ↦
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) /
      (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2)) := by
  have hdom : Summable (fun k : ℕ+ ↦ (1 : ℝ) / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
    have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
    have hp : Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℕ) : ℝ) ^ 2) :=
      h0.comp_injective Subtype.coe_injective
    have hmul := hp.mul_left (1 / (2 * Real.pi ^ 2))
    convert hmul using 1
    ext k
    ring
  refine Summable.of_norm_bounded hdom fun k ↦ ?_
  have h1 : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : 2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have h2 : ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ = 1 := by
    have harg : -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) =
        ((-2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * I := by push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_div]
  have hnum : ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
      Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ ≤ 2 := by
    calc ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖
        ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ +
          ‖Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ := norm_add_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  have hden : ‖4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2‖ = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
    have hcast : 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 =
        ((4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hden]
  calc ‖Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))‖ /
        (4 * Real.pi ^ 2 * (k : ℝ) ^ 2)
      ≤ 2 / (4 * Real.pi ^ 2 * (k : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = 1 / (2 * Real.pi ^ 2 * (k : ℝ) ^ 2) := by ring

/-- Euler's uncorrected formula for $g(x) = x$ evaluates to $\frac{x^2}{2} + \frac{1}{12}$ plus a
$1$-periodic Fourier series, and therefore fails $f(x+1) - f(x) = x$ by $-\frac{x}{2}$
(`main.tex:174–176`). -/
theorem forwardDiff_eulerLinearCandidate (x : ℝ) :
    forwardDiff eulerLinearCandidate x = (x : ℂ) + 1 / 2 := by
  have hper : ∀ k : ℕ+,
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) =
      (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) +
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
    intro k
    have hp : Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
      have hsplit : 2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
          2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) +
            ((k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
      rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (k : ℤ), mul_one]
    have hm : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
      have hexp_neg : Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ)) = 1 := by
        have h0 := Complex.exp_int_mul_two_pi_mul_I (-(k : ℤ))
        convert h0 using 2
        push_cast; ring
      have hsplit : -2 * Real.pi * Complex.I * (k : ℂ) * ((x + 1 : ℝ) : ℂ) =
          -2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ) +
            -2 * Real.pi * Complex.I * (k : ℂ) := by push_cast; ring
      rw [hsplit, Complex.exp_add, hexp_neg, mul_one]
    rw [hp, hm]
  have heval : ∀ y : ℝ, eulerLinearCandidate y =
      (y : ℂ) ^ 2 / 2 + 1 / 12 -
        ∑' k : ℕ+, (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ)) +
          Complex.exp (-2 * Real.pi * Complex.I * (k : ℂ) * (y : ℂ))) /
        (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
    intro y
    dsimp [eulerLinearCandidate]
    simp_rw [eulerLinearPairTerm_eq]
    rw [Summable.tsum_sub hasSum_basel_symm.summable (summable_oscillating_basel y),
      hasSum_basel_symm.tsum_eq]
    ring
  rw [forwardDiff_def, heval (x + 1), heval x]
  simp_rw [hper]
  push_cast
  ring

/-! ### Partial Fractions, Laurent Comparison, and Resolvent Iterated Integrals -/

/-- Partial fraction decomposition of $\frac{1}{e^z - 1}$ (`eq: Partial Fraction Decomposition`):
for all $z \notin 2\pi i \mathbb{Z}$,
$\sum_{k=1}^\infty (\frac{1}{z - 2\pi i k} + \frac{1}{z + 2\pi i k}) =
\frac{1}{e^z - 1} + \frac{1}{2} - \frac{1}{z}$. -/
theorem hasSum_inv_exp_sub_one {z : ℂ} (hz : ∀ k : ℤ, z ≠ 2 * Real.pi * Complex.I * (k : ℂ)) :
    HasSum (fun k : ℕ+ ↦ 1 / (z - 2 * Real.pi * Complex.I * (k : ℂ)) +
        1 / (z + 2 * Real.pi * Complex.I * (k : ℂ)))
      (1 / (Complex.exp z - 1) + 1 / 2 - 1 / z) := by
  set w : ℂ := z / (2 * Real.pi * Complex.I)
  have h2pi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  have hw : w ∈ integerComplement := by
    rintro ⟨k, hk⟩
    apply hz k
    dsimp [w] at hk
    rw [eq_div_iff h2pi] at hk
    rw [← hk, mul_comm]
  have hcot := cot_series_rep hw
  have hsum_w : Summable (fun k : ℕ+ ↦ 1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ))) := by
    have h0 := summable_cotTerm hw
    have heq : (fun k : ℕ+ ↦ 1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ))) =
        cotTerm w ∘ Equiv.pnatEquivNat := by
      ext k
      have hk : ((k.natPred : ℂ) + 1) = (k : ℂ) := by
        exact_mod_cast Nat.sub_add_cancel k.pos
      change 1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ)) =
        1 / (w - ((k.natPred : ℂ) + 1)) + 1 / (w + ((k.natPred : ℂ) + 1))
      rw [hk]
    rw [heq]
    exact (Equiv.summable_iff Equiv.pnatEquivNat).mpr h0
  have hhs_w : HasSum (fun k : ℕ+ ↦ 1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ)))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) - 1 / w) := by
    have h1 := hsum_w.hasSum
    have hts : ∑' k : ℕ+, (1 / (w - (k : ℂ)) + 1 / (w + (k : ℂ))) =
        (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) - 1 / w := by
      linear_combination -hcot
    rwa [hts] at h1
  have hcot_exp : (Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * w) =
      2 * Real.pi * Complex.I * (1 / 2 + 1 / (Complex.exp z - 1)) := by
    have hpiw : (Real.pi : ℂ) * w = z / (2 * I) := by
      dsimp [w]
      have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp [hpi, I_ne_zero]
    rw [hpiw, Complex.cot_eq_exp_ratio]
    have h2iw : 2 * I * (z / (2 * I)) = z := by
      field_simp [I_ne_zero]
    rw [h2iw]
    have hexp_ne : Complex.exp z - 1 ≠ 0 := by
      intro h0
      rw [sub_eq_zero, Complex.exp_eq_one_iff] at h0
      obtain ⟨k, hk⟩ := h0
      exact hz k (by rw [hk]; ring)
    have h1sub : 1 - Complex.exp z ≠ 0 := fun h0 ↦ hexp_ne (by linear_combination -h0)
    field_simp [I_ne_zero, hexp_ne, h1sub]
    ring_nf
    rw [I_sq]
    ring
  have hmul := hhs_w.mul_left ((2 * Real.pi * Complex.I)⁻¹)
  convert hmul using 1
  · ext k
    dsimp [w]
    field_simp [h2pi]
  · rw [hcot_exp]
    dsimp [w]
    field_simp [h2pi]
    ring

/-- Laurent behavior at the simple pole $z = 0$ (`eq: Direct Expansion`):
$\frac{1}{e^z - 1} - \frac{1}{z} \to -\frac{1}{2}$ as $z \to 0$ ($z \ne 0$). -/
theorem tendsto_inv_exp_sub_one_sub_inv :
    Tendsto (fun z : ℂ ↦ 1 / (Complex.exp z - 1) - 1 / z) (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
  have hexp0 : HasDerivAt Complex.exp 1 0 := by simpa using Complex.hasDerivAt_exp 0
  have h1 : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1) / z) (𝓝[≠] 0) (𝓝 1) := by
    have hs := (hexp0.sub_const 1).tendsto_slope
    refine hs.congr fun z ↦ ?_
    simp [slope_def_field, div_eq_inv_mul]
  have hexp2 : Tendsto (fun z : ℂ ↦ (Complex.exp z - 1 - z) / z ^ 2) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    have htay : ∀ z : ℂ, ‖z‖ ≤ 1 →
        ‖Complex.exp z - 1 - z - z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 := by
      intro z hz
      have hb := Complex.exp_bound hz (n := 3) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.factorial_succ] at hb
      norm_num at hb
      have hnonneg : 0 ≤ ‖z‖ ^ 3 := pow_nonneg (norm_nonneg z) 3
      calc ‖Complex.exp z - 1 - z - z ^ 2 / 2‖
          = ‖Complex.exp z - (1 + z + z ^ 2 / 2)‖ := by congr 1; ring
        _ ≤ ‖z‖ ^ 3 * (2 / 9) := hb
        _ ≤ ‖z‖ ^ 3 := by linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hev_ball : ∀ᶠ z : ℂ in 𝓝[≠] 0, dist z 0 < min 1 (ε / 2) :=
      eventually_nhdsWithin_of_eventually_nhds
        (Metric.eventually_nhds_iff.mpr ⟨min 1 (ε / 2), lt_min zero_lt_one (half_pos hε),
          fun {z} hz ↦ hz⟩)
    filter_upwards [eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) ↦ hz, hev_ball] with z hz0 hz
    simp only [dist_zero_right] at hz
    have hz1 : ‖z‖ ≤ 1 := le_of_lt (lt_of_lt_of_le hz (min_le_left _ _))
    have hbd := htay z hz1
    have hrew : (Complex.exp z - 1 - z) / z ^ 2 - 1 / 2 =
        (Complex.exp z - 1 - z - z ^ 2 / 2) / z ^ 2 := by
      field_simp [hz0]
    rw [Complex.dist_eq, hrew, norm_div, norm_pow]
    have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    calc ‖Complex.exp z - 1 - z - z ^ 2 / 2‖ / ‖z‖ ^ 2
        ≤ ‖z‖ ^ 3 / ‖z‖ ^ 2 := div_le_div_of_nonneg_right hbd (sq_nonneg _)
      _ = ‖z‖ := by field_simp [hzpos.ne']
      _ < ε / 2 := lt_of_lt_of_le hz (min_le_right _ _)
      _ < ε := half_lt_self hε
  have hinv : Tendsto (fun z : ℂ ↦ z / (Complex.exp z - 1)) (𝓝[≠] 0) (𝓝 1) := by
    have h := h1.inv₀ one_ne_zero
    rw [inv_one] at h
    convert h using 1
    ext z
    simp
  have hprod : Tendsto (fun z : ℂ ↦ -((Complex.exp z - 1 - z) / z ^ 2) *
      (z / (Complex.exp z - 1))) (𝓝[≠] 0) (𝓝 (-(1 / 2) * 1)) :=
    (hexp2.neg).mul hinv
  have hlim_eq : -(1 / 2 : ℂ) * 1 = -1 / 2 := by ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  have hev_one : ∀ᶠ z : ℂ in 𝓝[≠] 0, dist z 0 < 1 :=
    eventually_nhdsWithin_of_eventually_nhds
      (Metric.eventually_nhds_iff.mpr ⟨1, zero_lt_one, fun {z} hz ↦ hz⟩)
  filter_upwards [eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) ↦ hz, hev_one] with z hz0 hz
  simp only [dist_zero_right] at hz
  have hexp_ne : Complex.exp z - 1 ≠ 0 := by
    intro h0
    have hb := Complex.exp_bound (le_of_lt hz) (n := 2) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.cast_ofNat, Nat.factorial_succ] at hb
    norm_num at hb
    have hnorm : ‖Complex.exp z - 1 - z‖ ≤ ‖z‖ ^ 2 * (3 / 4) := by
      convert hb using 2
      ring
    rw [h0, zero_sub, norm_neg] at hnorm
    have hlt : ‖z‖ < ‖z‖ := by nlinarith [norm_pos_iff.mpr hz0]
    exact lt_irrefl _ hlt
  field_simp [hz0, hexp_ne]
  ring

/-- Laurent comparison around $z = 0$ (`eq: Partial Fraction Euler` & `eq: Direct Expansion`,
`main.tex:239–248`): any remainder $R(z)$ continuous at $0$ in
$\frac{1}{e^z - 1} = R(z) + \frac{1}{z} + \sum_{k=1}^\infty
(\frac{1}{z - 2\pi i k} + \frac{1}{z + 2\pi i k})$ must satisfy $R(0) = -\frac{1}{2}$. -/
theorem laurent_remainder_eq_neg_half {R : ℂ → ℂ} (hRcont : ContinuousAt R 0)
    (hRid : ∀ z : ℂ, z ≠ 0 → ‖z‖ < Real.pi →
      1 / (Complex.exp z - 1) = R z + 1 / z +
        ∑' k : ℕ+, (1 / (z - 2 * Real.pi * Complex.I * (k : ℂ)) +
          1 / (z + 2 * Real.pi * Complex.I * (k : ℂ)))) :
    R 0 = -1 / 2 := by
  have hsum0 : Tendsto (fun z : ℂ ↦
      ∑' k : ℕ+, (1 / (z - 2 * Real.pi * Complex.I * (k : ℂ)) +
        1 / (z + 2 * Real.pi * Complex.I * (k : ℂ)))) (𝓝[≠] 0) (𝓝 0) := by
    have hdom : Summable (fun k : ℕ+ ↦ 2 * Real.pi / (3 * Real.pi ^ 2 * (k : ℝ) ^ 2)) := by
      have h0 : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) := hasSum_zeta_two.summable
      have hp : Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℕ) : ℝ) ^ 2) :=
        h0.comp_injective Subtype.coe_injective
      have hmul := hp.mul_left (2 * Real.pi / (3 * Real.pi ^ 2))
      convert hmul using 1
      ext k
      ring
    have hcont_tsum : ContinuousOn (fun z : ℂ ↦
        ∑' k : ℕ+, (1 / (z - 2 * Real.pi * Complex.I * (k : ℂ)) +
          1 / (z + 2 * Real.pi * Complex.I * (k : ℂ)))) (Metric.ball 0 Real.pi) := by
      refine continuousOn_tsum (fun k ↦ ?_) hdom (fun k z hz ↦ ?_)
      · refine ContinuousOn.add ?_ ?_
        · refine continuousOn_const.div (continuous_id.sub continuous_const).continuousOn
            fun z hz h0 ↦ ?_
          simp only [Metric.mem_ball, dist_zero_right] at hz
          rw [sub_eq_zero] at h0
          have hnorm : ‖z‖ = 2 * Real.pi * (k : ℝ) := by
            rw [h0, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
          nlinarith [Real.pi_pos]
        · refine continuousOn_const.div (continuous_id.add continuous_const).continuousOn
            fun z hz h0 ↦ ?_
          simp only [Metric.mem_ball, dist_zero_right] at hz
          rw [add_eq_zero_iff_eq_neg] at h0
          have hnorm : ‖z‖ = 2 * Real.pi * (k : ℝ) := by
            rw [h0, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one]
          have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
          nlinarith [Real.pi_pos]
      · simp only [Metric.mem_ball, dist_zero_right] at hz
        have hpair : 1 / (z - 2 * Real.pi * Complex.I * (k : ℂ)) +
            1 / (z + 2 * Real.pi * Complex.I * (k : ℂ)) =
            2 * z / (z ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) := by
          have h1 : z - 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
            intro h0
            rw [sub_eq_zero] at h0
            have hnorm : ‖z‖ = 2 * Real.pi * (k : ℝ) := by
              rw [h0, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
            nlinarith [Real.pi_pos]
          have h2 : z + 2 * Real.pi * Complex.I * (k : ℂ) ≠ 0 := by
            intro h0
            rw [add_eq_zero_iff_eq_neg] at h0
            have hnorm : ‖z‖ = 2 * Real.pi * (k : ℝ) := by
              rw [h0, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
                Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, Complex.norm_natCast, mul_one]
            have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
            nlinarith [Real.pi_pos]
          rw [div_add_div _ _ h1 h2]
          congr 1
          · ring
          · calc (z - 2 * Real.pi * Complex.I * (k : ℂ)) * (z + 2 * Real.pi * Complex.I * (k : ℂ))
                = z ^ 2 - 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 * I ^ 2 := by ring
              _ = z ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 := by rw [I_sq]; ring
        rw [hpair, norm_div, norm_mul, Complex.norm_ofNat]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr k.pos
        have hden : 3 * Real.pi ^ 2 * (k : ℝ) ^ 2 ≤
            ‖z ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2‖ := by
          have h4 : ‖4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2‖ = 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 := by
            have hc : 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2 =
                ((4 * Real.pi ^ 2 * (k : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; ring
            rw [hc, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
          have hz2 : ‖z ^ 2‖ ≤ Real.pi ^ 2 * (k : ℝ) ^ 2 := by
            rw [norm_pow]
            nlinarith [norm_nonneg z, Real.pi_pos, sq_nonneg ((k : ℝ) - 1)]
          have htri := norm_sub_norm_le (4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2) (-z ^ 2)
          rw [sub_neg_eq_add, add_comm, norm_neg, h4] at htri
          linarith
        calc 2 * ‖z‖ / ‖z ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2‖
            ≤ 2 * Real.pi / ‖z ^ 2 + 4 * (Real.pi : ℂ) ^ 2 * (k : ℂ) ^ 2‖ :=
              div_le_div_of_nonneg_right (by linarith) (norm_nonneg _)
          _ ≤ 2 * Real.pi / (3 * Real.pi ^ 2 * (k : ℝ) ^ 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden
    have hcont0 := (hcont_tsum.continuousAt (Metric.ball_mem_nhds 0 Real.pi_pos)).tendsto
    have hval0 : ∑' k : ℕ+, (1 / ((0 : ℂ) - 2 * Real.pi * Complex.I * (k : ℂ)) +
        1 / ((0 : ℂ) + 2 * Real.pi * Complex.I * (k : ℂ))) = 0 := by
      simp [div_neg]
    rw [hval0] at hcont0
    exact hcont0.mono_left nhdsWithin_le_nhds
  have hR_lim : Tendsto R (𝓝[≠] 0) (𝓝 (-1 / 2)) := by
    have hsub := tendsto_inv_exp_sub_one_sub_inv.sub hsum0
    rw [sub_zero] at hsub
    refine hsub.congr' ?_
    have hev_pi : ∀ᶠ z : ℂ in 𝓝[≠] 0, dist z 0 < Real.pi :=
      eventually_nhdsWithin_of_eventually_nhds
        (Metric.eventually_nhds_iff.mpr ⟨Real.pi, Real.pi_pos, fun {z} hz ↦ hz⟩)
    filter_upwards [eventually_nhdsWithin_of_forall fun z (hz : z ≠ 0) ↦ hz, hev_pi] with z hz0 hz
    simp only [dist_zero_right] at hz
    rw [hRid z hz0 hz]
    ring
  exact tendsto_nhds_unique (hRcont.tendsto.mono_left nhdsWithin_le_nhds) hR_lim

/-- $n$-times iterated antiderivative $\int_a^x \cdots \int_a^{t_2} g(t_1)\,dt_1 \cdots dt_n$
(`eq: Iterated integral`). -/
@[expose] noncomputable def iteratedIntegral (a : ℝ) : ℕ → (ℝ → ℂ) → (ℝ → ℂ)
  | 0, g => g
  | n + 1, g => fun x ↦ ∫ t in a..x, iteratedIntegral a n g t

@[simp]
lemma iteratedIntegral_zero (a : ℝ) (g : ℝ → ℂ) (x : ℝ) :
    iteratedIntegral a 0 g x = g x := rfl

lemma iteratedIntegral_succ (a : ℝ) (n : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    iteratedIntegral a (n + 1) g x = ∫ t in a..x, iteratedIntegral a n g t := rfl

private lemma continuous_iteratedIntegral (a : ℝ) (n : ℕ) {g : ℝ → ℂ} (hg : Continuous g) :
    Continuous (iteratedIntegral a n g) := by
  induction n with
  | zero => exact hg
  | succ n ih => exact intervalIntegral.continuous_primitive ih.intervalIntegrable a

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ) (a b : ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ t in a..b, ∑ i ∈ s, f i t) = ∑ i ∈ s, ∫ t in a..b, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    have hcongr : (fun t : ℝ ↦ ∑ j ∈ insert i s, f j t) =
        (fun t : ℝ ↦ f i t + (∑ j ∈ s, f j) t) := by
      ext t
      rw [Finset.sum_insert his, Finset.sum_apply]
    have hsum_eq : (∫ x : ℝ in a..b, (∑ j ∈ s, f j) x) = ∫ t : ℝ in a..b, ∑ j ∈ s, f j t :=
      intervalIntegral.integral_congr fun t _ ↦ Finset.sum_apply t s f
    rw [hcongr, intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s))
      (IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      Finset.sum_insert his, hsum_eq, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Cauchy's $n$-fold iterated integral formula (`eq: Iterated integral`, `main.tex:216`):
$(\int_a^x)^{n+1} g = \int_a^x \frac{(x - t)^n}{n!} g(t)\,dt$. -/
theorem iteratedIntegral_succ_eq_cauchy (a : ℝ) (n : ℕ) {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    iteratedIntegral a (n + 1) g x =
      ∫ t in a..x, ((x - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t := by
  induction n generalizing x with
  | zero => simp [iteratedIntegral_succ]
  | succ n ih =>
    let F : ℝ → ℂ := fun y ↦
      ∫ t in a..y, ((y - t : ℝ) : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) * g t
    let G : ℝ → ℂ := fun y ↦ iteratedIntegral a (n + 2) g y
    have hF_bin : ∀ y : ℝ, F y =
        (1 / ((n + 1).factorial : ℂ)) * ∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : ℂ) * (y : ℂ) ^ j *
            ∫ t in a..y, (-(t : ℂ)) ^ (n + 1 - j) * g t := by
      intro y
      dsimp [F]
      have hcongr : (fun t : ℝ ↦ ((y - t : ℝ) : ℂ) ^ (n + 1) / ((n + 1).factorial : ℂ) * g t) =
          fun t : ℝ ↦ (1 / ((n + 1).factorial : ℂ)) * ∑ j ∈ Finset.range (n + 2),
            (((n + 1).choose j : ℂ) * (y : ℂ) ^ j) * ((-(t : ℂ)) ^ (n + 1 - j) * g t) := by
        ext t
        have hbin : ((y - t : ℝ) : ℂ) ^ (n + 1) =
            ∑ j ∈ Finset.range (n + 2),
              (y : ℂ) ^ j * (-(t : ℂ)) ^ (n + 1 - j) * ((n + 1).choose j : ℂ) := by
          rw [ofReal_sub, sub_eq_add_neg, add_pow]
        rw [hbin, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hcongr, intervalIntegral.integral_const_mul]
      refine congrArg ((1 / ((n + 1).factorial : ℂ)) * ·) ?_
      rw [intervalIntegral_finset_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul]
      · intro j _
        exact Continuous.intervalIntegrable (by fun_prop) a y
    have hF_deriv : ∀ y : ℝ, HasDerivAt F
        (∫ t in a..y, ((y - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t) y := by
      intro y
      have heqF : F = fun y : ℝ ↦ (1 / ((n + 1).factorial : ℂ)) * ∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : ℂ) * (y : ℂ) ^ j *
            ∫ t in a..y, (-(t : ℂ)) ^ (n + 1 - j) * g t := funext hF_bin
      rw [heqF]
      have hterm : ∀ j ∈ Finset.range (n + 2),
          HasDerivAt (fun u : ℝ ↦ ((n + 1).choose j : ℂ) * (u : ℂ) ^ j *
              ∫ t in a..u, (-(t : ℂ)) ^ (n + 1 - j) * g t)
            (((n + 1).choose j : ℂ) * ((j : ℂ) * (y : ℂ) ^ (j - 1)) *
                (∫ t in a..y, (-(t : ℂ)) ^ (n + 1 - j) * g t) +
              ((n + 1).choose j : ℂ) * (y : ℂ) ^ j *
                ((-(y : ℂ)) ^ (n + 1 - j) * g y)) y := by
        intro j _
        have h1 : HasDerivAt (fun u : ℝ ↦ ((n + 1).choose j : ℂ) * (u : ℂ) ^ j)
            (((n + 1).choose j : ℂ) * ((j : ℂ) * (y : ℂ) ^ (j - 1))) y := by
          have hp := ((hasDerivAt_id y).ofReal_comp).pow j
          simpa using hp.const_mul ((n + 1).choose j : ℂ)
        have hcontj : Continuous (fun t : ℝ ↦ (-(t : ℂ)) ^ (n + 1 - j) * g t) :=
          (Complex.continuous_ofReal.neg.pow _).mul hg
        have h2 : HasDerivAt (fun u : ℝ ↦ ∫ t in a..u, (-(t : ℂ)) ^ (n + 1 - j) * g t)
            ((-(y : ℂ)) ^ (n + 1 - j) * g y) y :=
          integral_hasDerivAt_right (hcontj.intervalIntegrable a y)
            (hcontj.stronglyMeasurableAtFilter _ _) hcontj.continuousAt
        convert h1.mul h2 using 1
      have hsum : HasDerivAt (fun u : ℝ ↦ ∑ j ∈ Finset.range (n + 2),
          ((n + 1).choose j : ℂ) * (u : ℂ) ^ j *
            ∫ t in a..u, (-(t : ℂ)) ^ (n + 1 - j) * g t)
          (∑ j ∈ Finset.range (n + 2),
            (((n + 1).choose j : ℂ) * ((j : ℂ) * (y : ℂ) ^ (j - 1)) *
                (∫ t in a..y, (-(t : ℂ)) ^ (n + 1 - j) * g t) +
              ((n + 1).choose j : ℂ) * (y : ℂ) ^ j *
                ((-(y : ℂ)) ^ (n + 1 - j) * g y))) y := by
        convert HasDerivAt.sum (u := Finset.range (n + 2)) hterm using 1
        ext u; simp
      have hscaled := hsum.const_mul (1 / ((n + 1).factorial : ℂ))
      have hsimpl : (1 / ((n + 1).factorial : ℂ)) *
          ∑ j ∈ Finset.range (n + 2),
            (((n + 1).choose j : ℂ) * ((j : ℂ) * (y : ℂ) ^ (j - 1)) *
                (∫ t in a..y, (-(t : ℂ)) ^ (n + 1 - j) * g t) +
              ((n + 1).choose j : ℂ) * (y : ℂ) ^ j *
                ((-(y : ℂ)) ^ (n + 1 - j) * g y)) =
          ∫ t in a..y, ((y - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t := by
        rw [Finset.sum_add_distrib]
        have hvanish : ∑ j ∈ Finset.range (n + 2),
            ((n + 1).choose j : ℂ) * (y : ℂ) ^ j * ((-(y : ℂ)) ^ (n + 1 - j) * g y) = 0 := by
          have hbin0 : (∑ j ∈ Finset.range (n + 2),
              (y : ℂ) ^ j * (-(y : ℂ)) ^ (n + 1 - j) * ((n + 1).choose j : ℂ)) * g y = 0 := by
            rw [← add_pow, add_neg_cancel, zero_pow (Nat.succ_ne_zero n), zero_mul]
          convert hbin0 using 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hvanish, add_zero, Finset.sum_range_succ']
        simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
        have hbin_n : (1 / ((n + 1).factorial : ℂ)) *
            ∑ m ∈ Finset.range (n + 1),
              ((n + 1).choose (m + 1) : ℂ) * (((m + 1 : ℕ) : ℂ) * (y : ℂ) ^ m) *
                (∫ t in a..y, (-(t : ℂ)) ^ (n + 1 - (m + 1)) * g t) =
            (1 / (n.factorial : ℂ)) * ∑ m ∈ Finset.range (n + 1),
              ((n.choose m : ℂ) * (y : ℂ) ^ m) *
                ∫ t in a..y, (-(t : ℂ)) ^ (n - m) * g t := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          have hchoose : ((n + 1).choose (m + 1) : ℂ) * ((m + 1 : ℕ) : ℂ) =
              ((n + 1 : ℕ) : ℂ) * (n.choose m : ℂ) := by
            exact_mod_cast (Nat.add_one_mul_choose_eq n m).symm
          have hfact : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
            exact_mod_cast Nat.factorial_succ n
          have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
          have hfact0 : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
          simp only [Nat.succ_sub_succ_eq_sub]
          rw [hfact, ← mul_assoc _ ((m + 1 : ℕ) : ℂ), hchoose]
          field_simp [hn1, hfact0]
        simp only [Nat.add_sub_cancel]
        rw [hbin_n]
        have hcongr2 : (fun t : ℝ ↦ ((y - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t) =
            fun t : ℝ ↦ (1 / (n.factorial : ℂ)) * ∑ m ∈ Finset.range (n + 1),
              ((n.choose m : ℂ) * (y : ℂ) ^ m) * ((-(t : ℂ)) ^ (n - m) * g t) := by
          ext t
          have hbin : ((y - t : ℝ) : ℂ) ^ n =
              ∑ m ∈ Finset.range (n + 1),
                (y : ℂ) ^ m * (-(t : ℂ)) ^ (n - m) * (n.choose m : ℂ) := by
            rw [ofReal_sub, sub_eq_add_neg, add_pow]
          rw [hbin, Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hcongr2, intervalIntegral.integral_const_mul, intervalIntegral_finset_sum]
        · refine congrArg ((1 / (n.factorial : ℂ)) * ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
          rw [intervalIntegral.integral_const_mul]
        · intro m _
          exact Continuous.intervalIntegrable (by fun_prop) a y
      rwa [hsimpl] at hscaled
    have hG_deriv : ∀ y : ℝ, HasDerivAt G
        (∫ t in a..y, ((y - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t) y := by
      intro y
      have hcongr_G : G = fun u : ℝ ↦
          ∫ s in a..u, ∫ t in a..s, ((s - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t := by
        ext u
        dsimp [G, iteratedIntegral_succ]
        exact intervalIntegral.integral_congr fun s _ ↦ ih s
      have hcont' : Continuous
          (fun s : ℝ ↦ ∫ t in a..s, ((s - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t) := by
        have hfn : (fun s : ℝ ↦ ∫ t in a..s, ((s - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t) =
            iteratedIntegral a (n + 1) g := (funext ih).symm
        rw [hfn]
        exact continuous_iteratedIntegral a (n + 1) hg
      rw [hcongr_G]
      exact integral_hasDerivAt_right (hcont'.intervalIntegrable a y)
        (hcont'.stronglyMeasurableAtFilter _ _) hcont'.continuousAt
    have hdiff_const : ∀ y : ℝ, F y - G y = F a - G a := by
      intro y
      have hd : ∀ z ∈ Set.univ, HasDerivAt (fun u ↦ F u - G u) 0 z := fun z _ ↦ by
        convert (hF_deriv z).sub (hG_deriv z) using 1
        ring
      exact is_const_of_deriv_eq_zero (fun z ↦ (hd z trivial).differentiableAt)
        (fun z ↦ (hd z trivial).deriv) y a
    have hFa : F a = 0 := by simp [F]
    have hGa : G a = 0 := by simp [G, iteratedIntegral_succ]
    have hFG := hdiff_const x
    rw [hFa, hGa, sub_zero, sub_eq_zero] at hFG
    exact hFG.symm

/-- Formal resolvent kernel series (`main.tex:222`):
$\sum_{n=0}^\infty \alpha^n (\int_a^x)^{n+1} g = \int_a^x e^{\alpha (x - t)} g(t)\,dt$. -/
theorem hasSum_resolvent_kernel (α : ℂ) (a : ℝ) {g : ℝ → ℂ} (hg : Continuous g) (x : ℝ) :
    HasSum (fun n : ℕ ↦ α ^ n * iteratedIntegral a (n + 1) g x)
      (∫ t in a..x, Complex.exp (α * ((x - t : ℝ) : ℂ)) * g t) := by
  simp_rw [iteratedIntegral_succ_eq_cauchy a _ hg x]
  have h1 : ∀ n : ℕ, α ^ n * ∫ t in a..x, ((x - t : ℝ) : ℂ) ^ n / (n.factorial : ℂ) * g t =
      ∫ t in a..x, (α * ((x - t : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) * g t := by
    intro n
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_pow]
    ring
  simp_rw [h1]
  obtain ⟨M, hM⟩ := (isCompact_uIcc (a := a) (b := x)).exists_bound_of_continuousOn hg.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg (g a)) (hM a (left_mem_uIcc (a := a) (b := x)))
  let R : ℝ := ‖α‖ * |x - a|
  have hdom : Summable (fun n : ℕ ↦ (R ^ n / (n.factorial : ℝ)) * M) :=
    (Real.summable_pow_div_factorial R).mul_right M
  have hmeas : ∀ n : ℕ,
      AEStronglyMeasurable (fun t : ℝ ↦ (α * ((x - t : ℝ) : ℂ)) ^ n / (n.factorial : ℂ) * g t)
        (volume.restrict (uIoc a x)) := fun n ↦
    Continuous.aestronglyMeasurable (by fun_prop)
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (μ := volume)
    (fun n _ ↦ (R ^ n / (n.factorial : ℝ)) * M)
    hmeas
    (fun n ↦ Filter.Eventually.of_forall fun t ht ↦ ?_)
    (Filter.Eventually.of_forall fun _ _ ↦ hdom)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun t _ ↦ ?_)
  · rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    have hgt : ‖g t‖ ≤ M := hM t (uIoc_subset_uIcc ht)
    have hxt : ‖α * ((x - t : ℝ) : ℂ)‖ ≤ R := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg α)
      have ht_mem := uIoc_subset_uIcc ht
      rcases le_total a x with hax | hxa
      · rw [uIcc_of_le hax] at ht_mem
        rw [abs_of_nonneg (by linarith [ht_mem.2]), abs_of_nonneg (by linarith)]
        linarith [ht_mem.1]
      · rw [uIcc_of_ge hxa] at ht_mem
        rw [abs_of_nonpos (by linarith [ht_mem.1]), abs_of_nonpos (by linarith)]
        linarith [ht_mem.2]
    exact mul_le_mul (div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hxt n)
      (Nat.cast_nonneg _)) hgt (norm_nonneg _) (by positivity)
  · have hexp0 : HasSum (fun n : ℕ ↦ (α * ((x - t : ℝ) : ℂ)) ^ n / (n.factorial : ℂ))
        (Complex.exp (α * ((x - t : ℝ) : ℂ))) := by
      rw [Complex.exp_eq_exp_ℂ]
      simpa [NormedSpace.expSeries, FormalMultilinearSeries.coeff, smul_eq_mul,
        div_eq_mul_inv, mul_comm] using
        NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (𝔸 := ℂ) (α * ((x - t : ℝ) : ℂ))
    have hexp := hexp0.mul_right (g t)
    convert hexp using 1

end

end Papers.arxiv_2308_16312
