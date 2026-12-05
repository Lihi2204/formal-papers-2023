module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shannon Starr, Erik Wu, "Online minimum
   search for Brownian motion and the Cauchy process: Multiple approaches", arXiv:2312.17705,
   https://arxiv.org/abs/2312.17705. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.Bridge
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Cauchy
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Independence
import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Potential Search Methods: Golden Section Search, Brownian Bridge Interpolation, and MCB

This module formalizes Section 2 ("Potential Search Methods") of Starr and Wu (2023) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Golden Section Search (Section 2.1)**: point-reuse identities and symmetry via
   `Real.goldenRatio`, geometric length contraction `(b - a) / φ ^ k`, unimodal minimizer
   containment, and midpoint convergence.
2. **Brownian bridge conditional interpolation and Iterative GSS (Section 2.2)**: exact mean,
   variance `((s - r) * (1 - s) / (1 - r))`, centered Gaussian law, orthogonality and independence
   of `bridgeInterpResidual W r s` from `(W r, W 1)`, distributional representation via an
   independent standard normal variable, link to `ProbabilityTheory.brownianBridge`, and
   accuracy/convergence of `iteratedGssEstimate`.
3. **Monte Carlo Bisection and Cauchy bridge integral (Sections 2.4–2.5)**: exact derivative and
   improper integral `= 1` for `f_1(u + v) * f_1(u - v) / f_2(2 * u)` and its closed-form
   antiderivative `cauchyBridgeCDF` (noting that the source display with `f_2(u - v)` fails to
   integrate to `1`), together with dyadic bisection midpoint grid membership, upper-bound
   properties of `mcbEstimate`, and trial coverage probability.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_17705

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology goldenRatio

/-! ### Section 2.1: Golden Section Search -/

section GoldenSectionSearch

/-- Reciprocal golden-ratio identity `φ⁻¹ + (φ ^ 2)⁻¹ = 1`. -/
theorem goldenRatio_inv_add_inv_sq : φ⁻¹ + (φ ^ 2)⁻¹ = 1 := by
  have key : ∀ p : ℝ, p ≠ 0 → p ^ 2 = p + 1 → p⁻¹ + (p ^ 2)⁻¹ = 1 := fun p hp h2 ↦ by
    field_simp; linarith
  exact key φ Real.goldenRatio_ne_zero Real.goldenRatio_sq

/-- Since `1 < φ`, the squared reciprocal `(φ ^ 2)⁻¹` is strictly less than `φ⁻¹`. -/
theorem goldenRatio_inv_sq_lt_inv : (φ ^ 2)⁻¹ < φ⁻¹ := by
  have hpos : 0 < φ := Real.goldenRatio_pos
  have h1 : 1 < φ := Real.one_lt_goldenRatio
  exact inv_strictAnti₀ hpos (by nlinarith)

/-- Left interior probe point `a + (b - a) / φ ^ 2` of Golden Section Search on `[a, b]`. -/
def gssLeftPoint (a b : ℝ) : ℝ :=
  a + (b - a) / φ ^ 2

/-- Definitional unfolding of `gssLeftPoint`. -/
theorem gssLeftPoint_def (a b : ℝ) : gssLeftPoint a b = a + (b - a) / φ ^ 2 := by rfl

/-- Right interior probe point `a + (b - a) / φ` of Golden Section Search on `[a, b]`. -/
def gssRightPoint (a b : ℝ) : ℝ :=
  a + (b - a) / φ

/-- Definitional unfolding of `gssRightPoint`. -/
theorem gssRightPoint_def (a b : ℝ) : gssRightPoint a b = a + (b - a) / φ := by rfl

/-- Point-reuse identity for a left move `[a, gssRightPoint a b]`: its right probe point equals
`gssLeftPoint a b`. -/
theorem gssRightPoint_gssRightPoint (a b : ℝ) :
    gssRightPoint a (gssRightPoint a b) = gssLeftPoint a b := by
  rw [gssRightPoint_def, gssRightPoint_def, gssLeftPoint_def]
  have key : ∀ p : ℝ, a + (a + (b - a) / p - a) / p = a + (b - a) / p ^ 2 := fun p ↦ by ring
  exact key φ

/-- Point-reuse identity for a right move `[gssLeftPoint a b, b]`: its left probe point equals
`gssRightPoint a b`. -/
theorem gssLeftPoint_gssLeftPoint (a b : ℝ) :
    gssLeftPoint (gssLeftPoint a b) b = gssRightPoint a b := by
  rw [gssLeftPoint_def, gssLeftPoint_def, gssRightPoint_def]
  have key : ∀ p : ℝ, p ≠ 0 → p ^ 2 = p + 1 →
      a + (b - a) / p ^ 2 + (b - (a + (b - a) / p ^ 2)) / p ^ 2 = a + (b - a) / p := by
    intro p hp0 hp2
    have h1 : p⁻¹ + (p ^ 2)⁻¹ = 1 := by field_simp; linarith
    have h2 : (p ^ 2)⁻¹ = 1 - p⁻¹ := by linarith
    have h3 : (1 - p⁻¹) * (1 - (1 - p⁻¹)) = p⁻¹ - (1 - p⁻¹) := by
      calc
        (1 - p⁻¹) * (1 - (1 - p⁻¹)) = (1 - p⁻¹) * p⁻¹ := by ring
        _ = p⁻¹ - (p ^ 2)⁻¹ := by rw [sub_mul, one_mul, ← sq, ← inv_pow]
        _ = p⁻¹ - (1 - p⁻¹) := by rw [h2]
    calc
      a + (b - a) / p ^ 2 + (b - (a + (b - a) / p ^ 2)) / p ^ 2
          = a + (b - a) * ((p ^ 2)⁻¹ + (1 - (p ^ 2)⁻¹) * (p ^ 2)⁻¹) := by ring
      _ = a + (b - a) * ((1 - p⁻¹) + (1 - (1 - p⁻¹)) * (1 - p⁻¹)) := by rw [h2]
      _ = a + (b - a) * ((1 - p⁻¹) + (p⁻¹ - (1 - p⁻¹))) := by
          rw [mul_comm (1 - (1 - p⁻¹)), h3]
      _ = a + (b - a) / p := by ring
  exact key φ Real.goldenRatio_ne_zero Real.goldenRatio_sq

/-- Symmetry of Golden Section probe points about the interval midpoint:
`gssLeftPoint a b - a = b - gssRightPoint a b`. -/
theorem gssLeftPoint_sub_left (a b : ℝ) :
    gssLeftPoint a b - a = b - gssRightPoint a b := by
  rw [gssLeftPoint_def, gssRightPoint_def]
  have key : ∀ p : ℝ, p ≠ 0 → p ^ 2 = p + 1 →
      a + (b - a) / p ^ 2 - a = b - (a + (b - a) / p) := by
    intro p hp0 hp2
    have h1 : p⁻¹ + (p ^ 2)⁻¹ = 1 := by field_simp; linarith
    simp only [div_eq_mul_inv]
    linear_combination (b - a) * h1
  exact key φ Real.goldenRatio_ne_zero Real.goldenRatio_sq

/-- For `a < b`, the left probe point satisfies `a < gssLeftPoint a b`. -/
theorem lt_gssLeftPoint {a b : ℝ} (hab : a < b) : a < gssLeftPoint a b := by
  rw [gssLeftPoint_def]
  have hpos : 0 < (b - a) / φ ^ 2 := div_pos (sub_pos.mpr hab) (sq_pos_of_pos Real.goldenRatio_pos)
  linarith

/-- For `a < b`, `gssLeftPoint a b < gssRightPoint a b`. -/
theorem gssLeftPoint_lt_gssRightPoint {a b : ℝ} (hab : a < b) :
    gssLeftPoint a b < gssRightPoint a b := by
  rw [gssLeftPoint_def, gssRightPoint_def]
  have hmul : (b - a) * (φ ^ 2)⁻¹ < (b - a) * φ⁻¹ :=
    mul_lt_mul_of_pos_left goldenRatio_inv_sq_lt_inv (sub_pos.mpr hab)
  simpa [div_eq_mul_inv] using add_lt_add_right hmul a

/-- For `a < b`, the right probe point satisfies `gssRightPoint a b < b`. -/
theorem gssRightPoint_lt {a b : ℝ} (hab : a < b) : gssRightPoint a b < b := by
  have h1 : 0 < gssLeftPoint a b - a := sub_pos.mpr (lt_gssLeftPoint hab)
  rw [gssLeftPoint_sub_left] at h1
  linarith

/-- For `a ≤ b`, `a ≤ gssLeftPoint a b`. -/
theorem le_gssLeftPoint {a b : ℝ} (hab : a ≤ b) : a ≤ gssLeftPoint a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [gssLeftPoint_def]
  · exact (lt_gssLeftPoint hlt).le

/-- For `a ≤ b`, `gssLeftPoint a b ≤ gssRightPoint a b`. -/
theorem gssLeftPoint_le_gssRightPoint {a b : ℝ} (hab : a ≤ b) :
    gssLeftPoint a b ≤ gssRightPoint a b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [gssLeftPoint_def, gssRightPoint_def]
  · exact (gssLeftPoint_lt_gssRightPoint hlt).le

/-- For `a ≤ b`, `gssRightPoint a b ≤ b`. -/
theorem gssRightPoint_le {a b : ℝ} (hab : a ≤ b) : gssRightPoint a b ≤ b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [gssRightPoint_def]
  · exact (gssRightPoint_lt hlt).le

/-- One Golden Section Search step on `[a, b]` for objective `f`. -/
def gssStep (f : ℝ → ℝ) (a b : ℝ) : ℝ × ℝ :=
  if f (gssLeftPoint a b) ≤ f (gssRightPoint a b) then
    (a, gssRightPoint a b)
  else
    (gssLeftPoint a b, b)

/-- Definitional unfolding of `gssStep`. -/
theorem gssStep_def (f : ℝ → ℝ) (a b : ℝ) :
    gssStep f a b =
      if f (gssLeftPoint a b) ≤ f (gssRightPoint a b) then
        (a, gssRightPoint a b)
      else
        (gssLeftPoint a b, b) := by rfl

/-- Iterated Golden Section Search intervals `(a_k, b_k)` after `k` steps starting from `(a, b)`. -/
def gssIter (f : ℝ → ℝ) (a b : ℝ) : ℕ → ℝ × ℝ
  | 0 => (a, b)
  | k + 1 =>
      let p := gssIter f a b k
      gssStep f p.1 p.2

/-- Base case `k = 0` of `gssIter`. -/
@[simp] theorem gssIter_zero (f : ℝ → ℝ) (a b : ℝ) : gssIter f a b 0 = (a, b) := by rfl

/-- Recursive step of `gssIter`. -/
@[simp]
theorem gssIter_succ (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    gssIter f a b (k + 1) = gssStep f (gssIter f a b k).1 (gssIter f a b k).2 := by rfl

private lemma gssStep_length (f : ℝ → ℝ) (a b : ℝ) :
    (gssStep f a b).2 - (gssStep f a b).1 = (b - a) / φ := by
  rw [gssStep_def]
  split_ifs
  · rw [gssRightPoint_def]; ring
  · rw [gssLeftPoint_def]
    have key : ∀ p : ℝ, p ≠ 0 → p ^ 2 = p + 1 →
        b - (a + (b - a) / p ^ 2) = (b - a) / p := by
      intro p hp0 hp2
      have h1 : p⁻¹ + (p ^ 2)⁻¹ = 1 := by field_simp; linarith
      simp only [div_eq_mul_inv]
      linear_combination -(b - a) * h1
    exact key φ Real.goldenRatio_ne_zero Real.goldenRatio_sq

/-- Exact interval length after `k` Golden Section Search iterations:
`b_k - a_k = (b - a) / φ ^ k`. -/
theorem gssIter_length (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    (gssIter f a b k).2 - (gssIter f a b k).1 = (b - a) / φ ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [gssIter_succ, gssStep_length, ih, div_div, pow_succ]

/-- Every Golden Section Search iterate remains nested inside `[a, b]` when `a ≤ b`. -/
theorem gssIter_subinterval (f : ℝ → ℝ) {a b : ℝ} (hab : a ≤ b) (k : ℕ) :
    a ≤ (gssIter f a b k).1 ∧
      (gssIter f a b k).1 ≤ (gssIter f a b k).2 ∧
      (gssIter f a b k).2 ≤ b := by
  induction k with
  | zero => exact ⟨le_rfl, hab, le_rfl⟩
  | succ k ih =>
      rcases ih with ⟨ha, hle, hb⟩
      rw [gssIter_succ, gssStep_def]
      split_ifs
      · exact ⟨ha, (le_gssLeftPoint hle).trans (gssLeftPoint_le_gssRightPoint hle),
          (gssRightPoint_le hle).trans hb⟩
      · exact ⟨ha.trans (le_gssLeftPoint hle),
          (gssLeftPoint_le_gssRightPoint hle).trans (gssRightPoint_le hle), hb⟩

/-- Unimodality of `f` on `[a, b]` with minimizer at `x₀`: `f` is antitone on `[a, x₀]` and
monotone on `[x₀, b]`. -/
def IsUnimodalAt (f : ℝ → ℝ) (a b x₀ : ℝ) : Prop :=
  x₀ ∈ Set.Icc a b ∧ AntitoneOn f (Set.Icc a x₀) ∧ MonotoneOn f (Set.Icc x₀ b)

/-- Definitional unfolding of `IsUnimodalAt`. -/
theorem isUnimodalAt_def (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsUnimodalAt f a b x₀ ↔
      x₀ ∈ Set.Icc a b ∧ AntitoneOn f (Set.Icc a x₀) ∧ MonotoneOn f (Set.Icc x₀ b) := by rfl

/-- Unimodality of `f` on `[a, b]`. -/
def IsUnimodalOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ x₀, IsUnimodalAt f a b x₀

/-- Definitional unfolding of `IsUnimodalOn`. -/
theorem isUnimodalOn_def (f : ℝ → ℝ) (a b : ℝ) :
    IsUnimodalOn f a b ↔ ∃ x₀, IsUnimodalAt f a b x₀ := by rfl

/-- Strict unimodality of `f` on `[a, b]` at `x₀`: `f` is strictly decreasing on `[a, x₀]` and
strictly increasing on `[x₀, b]`. -/
def IsStrictUnimodalAt (f : ℝ → ℝ) (a b x₀ : ℝ) : Prop :=
  x₀ ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a x₀) ∧ StrictMonoOn f (Set.Icc x₀ b)

/-- Definitional unfolding of `IsStrictUnimodalAt`. -/
theorem isStrictUnimodalAt_def (f : ℝ → ℝ) (a b x₀ : ℝ) :
    IsStrictUnimodalAt f a b x₀ ↔
      x₀ ∈ Set.Icc a b ∧ StrictAntiOn f (Set.Icc a x₀) ∧ StrictMonoOn f (Set.Icc x₀ b) := by rfl

/-- Strict unimodality of `f` on `[a, b]`. -/
def IsStrictUnimodalOn (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ x₀, IsStrictUnimodalAt f a b x₀

/-- Definitional unfolding of `IsStrictUnimodalOn`. -/
theorem isStrictUnimodalOn_def (f : ℝ → ℝ) (a b : ℝ) :
    IsStrictUnimodalOn f a b ↔ ∃ x₀, IsStrictUnimodalAt f a b x₀ := by rfl

/-- A strictly unimodal function at `x₀` is unimodal at `x₀`. -/
theorem IsStrictUnimodalAt.isUnimodalAt {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsStrictUnimodalAt f a b x₀) : IsUnimodalAt f a b x₀ :=
  ⟨hf.1, hf.2.1.antitoneOn, hf.2.2.monotoneOn⟩

/-- At a strictly unimodal point `x₀ ∈ [a, b]`, `x₀` is the unique global minimizer on `[a, b]`. -/
theorem IsStrictUnimodalAt.lt_of_ne {f : ℝ → ℝ} {a b x₀ y : ℝ}
    (hf : IsStrictUnimodalAt f a b x₀) (hy : y ∈ Set.Icc a b) (hne : y ≠ x₀) :
    f x₀ < f y := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hf.2.1 ⟨hy.1, hlt.le⟩ ⟨hf.1.1, le_rfl⟩ hlt
  · exact hf.2.2 ⟨le_rfl, hf.1.2⟩ ⟨hgt.le, hy.2⟩ hgt

private lemma gssStep_mem_of_isUnimodalAt_ne {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsUnimodalAt f a b x₀) (hne : f (gssLeftPoint a b) ≠ f (gssRightPoint a b)) :
    x₀ ∈ Set.Icc (gssStep f a b).1 (gssStep f a b).2 := by
  have hab : a ≤ b := hf.1.1.trans hf.1.2
  have ht1 : a ≤ gssLeftPoint a b := le_gssLeftPoint hab
  have ht12 : gssLeftPoint a b ≤ gssRightPoint a b := gssLeftPoint_le_gssRightPoint hab
  have ht2 : gssRightPoint a b ≤ b := gssRightPoint_le hab
  rw [gssStep_def]
  split_ifs with hle
  · have hlt : f (gssLeftPoint a b) < f (gssRightPoint a b) := lt_of_le_of_ne hle hne
    refine ⟨hf.1.1, ?_⟩
    by_contra hx; push Not at hx
    exact hlt.not_ge (hf.2.1 ⟨ht1, ht12.trans hx.le⟩ ⟨ht1.trans ht12, hx.le⟩ ht12)
  · have hlt : f (gssRightPoint a b) < f (gssLeftPoint a b) := lt_of_not_ge hle
    refine ⟨?_, hf.1.2⟩
    by_contra hx; push Not at hx
    exact hlt.not_ge (hf.2.2 ⟨hx.le, ht12.trans ht2⟩ ⟨hx.le.trans ht12, ht2⟩ ht12)

/-- Under unimodality at `x₀` and distinct probe values at prior steps, `x₀` remains inside
`gssIter f a b k`. -/
theorem gssIter_mem_minimizer_of_ne {f : ℝ → ℝ} {a b x₀ : ℝ} (hf : IsUnimodalAt f a b x₀)
    {k : ℕ}
    (hne : ∀ j < k,
      f (gssLeftPoint (gssIter f a b j).1 (gssIter f a b j).2) ≠
        f (gssRightPoint (gssIter f a b j).1 (gssIter f a b j).2)) :
    x₀ ∈ Set.Icc (gssIter f a b k).1 (gssIter f a b k).2 := by
  have hsub : ∀ j ≤ k, IsUnimodalAt f (gssIter f a b j).1 (gssIter f a b j).2 x₀ := by
    intro j hj
    induction j with
    | zero => simpa using hf
    | succ j ih =>
        have hmem := gssStep_mem_of_isUnimodalAt_ne (ih (Nat.le_of_succ_le hj))
          (hne j (Nat.lt_of_succ_le hj))
        have hbounds := gssIter_subinterval f (hf.1.1.trans hf.1.2) (j + 1)
        exact ⟨hmem, hf.2.1.mono (Set.Icc_subset_Icc_left hbounds.1),
          hf.2.2.mono (Set.Icc_subset_Icc_right hbounds.2.2)⟩
  exact (hsub k le_rfl).1

private lemma gssStep_mem_of_isStrictUnimodalAt {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsStrictUnimodalAt f a b x₀) :
    x₀ ∈ Set.Icc (gssStep f a b).1 (gssStep f a b).2 := by
  have hab : a ≤ b := hf.1.1.trans hf.1.2
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [gssStep_def]
    split_ifs <;> simpa [gssLeftPoint_def, gssRightPoint_def] using hf.1
  · have ht1 : a ≤ gssLeftPoint a b := le_gssLeftPoint hab
    have ht12 : gssLeftPoint a b < gssRightPoint a b := gssLeftPoint_lt_gssRightPoint hlt
    have ht2 : gssRightPoint a b ≤ b := gssRightPoint_le hab
    rw [gssStep_def]
    split_ifs with hle
    · refine ⟨hf.1.1, ?_⟩
      by_contra hx; push Not at hx
      exact hle.not_gt (hf.2.1 ⟨ht1, ht12.le.trans hx.le⟩ ⟨ht1.trans ht12.le, hx.le⟩ ht12)
    · refine ⟨?_, hf.1.2⟩
      by_contra hx; push Not at hx
      exact hle (hf.2.2 ⟨hx.le, ht12.le.trans ht2⟩ ⟨hx.le.trans ht12.le, ht2⟩ ht12).le

/-- Under strict unimodality at `x₀`, `x₀` lies in `gssIter f a b k` for every `k : ℕ`. -/
theorem gssIter_mem_minimizer {f : ℝ → ℝ} {a b x₀ : ℝ} (hf : IsStrictUnimodalAt f a b x₀)
    (k : ℕ) :
    x₀ ∈ Set.Icc (gssIter f a b k).1 (gssIter f a b k).2 := by
  have hsub : ∀ j, IsStrictUnimodalAt f (gssIter f a b j).1 (gssIter f a b j).2 x₀ := by
    intro j
    induction j with
    | zero => simpa using hf
    | succ j ih =>
        have hmem := gssStep_mem_of_isStrictUnimodalAt ih
        have hbounds := gssIter_subinterval f (hf.1.1.trans hf.1.2) (j + 1)
        exact ⟨hmem, hf.2.1.mono (Set.Icc_subset_Icc_left hbounds.1),
          hf.2.2.mono (Set.Icc_subset_Icc_right hbounds.2.2)⟩
  exact (hsub k).1

/-- Midpoint of the `k`-th Golden Section Search interval on `[a, b]`. -/
def gssMidpoint (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) : ℝ :=
  ((gssIter f a b k).1 + (gssIter f a b k).2) / 2

/-- Definitional unfolding of `gssMidpoint`. -/
theorem gssMidpoint_def (f : ℝ → ℝ) (a b : ℝ) (k : ℕ) :
    gssMidpoint f a b k = ((gssIter f a b k).1 + (gssIter f a b k).2) / 2 := by rfl

/-- Distance from `gssMidpoint f a b k` to any point in the `k`-th GSS interval is at most
`(b - a) / (2 * φ ^ k)`. -/
theorem dist_gssMidpoint_le (f : ℝ → ℝ) {a b x : ℝ} (k : ℕ)
    (hx : x ∈ Set.Icc (gssIter f a b k).1 (gssIter f a b k).2) :
    |gssMidpoint f a b k - x| ≤ (b - a) / (2 * φ ^ k) := by
  have hlen : (gssIter f a b k).2 - (gssIter f a b k).1 = (b - a) / φ ^ k :=
    gssIter_length f a b k
  have hhalf : (b - a) / (2 * φ ^ k) = ((gssIter f a b k).2 - (gssIter f a b k).1) / 2 := by
    rw [hlen]; ring
  rw [hhalf, gssMidpoint_def, abs_le]
  constructor <;> linarith [hx.1, hx.2]

/-- If `x₀` lies in every `k`-th GSS interval, then `gssMidpoint f a b` converges to `x₀`. -/
theorem tendsto_gssIter_midpoint_of_mem {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hx : ∀ k, x₀ ∈ Set.Icc (gssIter f a b k).1 (gssIter f a b k).2) :
    Tendsto (gssMidpoint f a b) atTop (𝓝 x₀) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun k ↦ by simpa [Real.norm_eq_abs] using dist_gssMidpoint_le f k (hx k)) ?_
  have hpow : Tendsto (fun k : ℕ ↦ (φ⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr Real.goldenRatio_pos.le)
      (inv_lt_one_of_one_lt₀ Real.one_lt_goldenRatio)
  have heq : (fun k : ℕ ↦ (b - a) / (2 * φ ^ k)) = fun k : ℕ ↦ ((b - a) / 2) * (φ⁻¹) ^ k := by
    ext k; rw [inv_pow]; ring
  rw [heq]
  simpa using hpow.const_mul ((b - a) / 2)

/-- Convergence of `gssMidpoint` to the unique minimizer `x₀` of a strictly unimodal function. -/
theorem tendsto_gssIter_midpoint {f : ℝ → ℝ} {a b x₀ : ℝ} (hf : IsStrictUnimodalAt f a b x₀) :
    Tendsto (gssMidpoint f a b) atTop (𝓝 x₀) :=
  tendsto_gssIter_midpoint_of_mem (gssIter_mem_minimizer hf)

/-- Convergence of `gssMidpoint` to `x₀` for a unimodal function with distinct probe values. -/
theorem tendsto_gssIter_midpoint_of_isUnimodalAt {f : ℝ → ℝ} {a b x₀ : ℝ}
    (hf : IsUnimodalAt f a b x₀)
    (hne : ∀ j : ℕ,
      f (gssLeftPoint (gssIter f a b j).1 (gssIter f a b j).2) ≠
        f (gssRightPoint (gssIter f a b j).1 (gssIter f a b j).2)) :
    Tendsto (gssMidpoint f a b) atTop (𝓝 x₀) :=
  tendsto_gssIter_midpoint_of_mem fun _ ↦ gssIter_mem_minimizer_of_ne hf fun j _ ↦ hne j

end GoldenSectionSearch

/-! ### Section 2.2: Brownian Bridge Conditional Interpolation and Iterative GSS -/

section BrownianBridgeInterpolation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}

/-- Conditional Brownian bridge interpolation residual at time `s` given `(r, W r)` and
`(1, W 1)`. -/
def bridgeInterpResidual (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (ω : Ω) : ℝ :=
  W s ω - (W r ω + ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * (W 1 ω - W r ω))

/-- Definitional unfolding of `bridgeInterpResidual`. -/
theorem bridgeInterpResidual_def (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (ω : Ω) :
    bridgeInterpResidual W r s ω =
      W s ω - (W r ω + ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * (W 1 ω - W r ω)) := by rfl

/-- At `r = 0`, `bridgeInterpResidual W 0 s` simplifies to
`W s ω - (W 0 ω + s * (W 1 ω - W 0 ω))`. -/
theorem bridgeInterpResidual_zero_left (W : ℝ≥0 → Ω → ℝ) (s : ℝ≥0) (ω : Ω) :
    bridgeInterpResidual W 0 s ω = W s ω - (W 0 ω + (s : ℝ) * (W 1 ω - W 0 ω)) := by
  simp [bridgeInterpResidual_def]

/-- For `s ≤ 1`, when `W 0 ω = 0`, `bridgeInterpResidual W 0 s ω` coincides with
`brownianBridge 1 W s ω`. -/
theorem bridgeInterpResidual_zero_eq_brownianBridge {s : ℝ≥0} (hs1 : s ≤ 1) {ω : Ω}
    (h0 : W 0 ω = 0) :
    bridgeInterpResidual W 0 s ω = brownianBridge 1 W s ω := by
  rw [bridgeInterpResidual_zero_left, h0, sub_zero, zero_add,
    brownianBridge_of_le zero_lt_one hs1]
  simp

/-- Nonnegativity of the conditional interpolation variance `((s - r) * (1 - s) / (1 - r))`. -/
theorem bridgeInterpVariance_nonneg {r s : ℝ≥0} (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1) :
    0 ≤ ((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ)) := by
  have hsr : (0 : ℝ) ≤ (s : ℝ) - (r : ℝ) := sub_nonneg.mpr (NNReal.coe_le_coe.mpr hrs)
  have h1s : (0 : ℝ) ≤ 1 - (s : ℝ) := sub_nonneg.mpr (by exact_mod_cast hs1)
  have h1r : (0 : ℝ) < 1 - (r : ℝ) := sub_pos.mpr (by exact_mod_cast hr1)
  exact div_nonneg (mul_nonneg hsr h1s) h1r.le

private lemma bridgeInterpResidual_eq_sub (W : ℝ≥0 → Ω → ℝ) (r s : ℝ≥0) (ω : Ω) :
    bridgeInterpResidual W r s ω =
      (W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) -
        ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω := by
  rw [bridgeInterpResidual_def]; ring

private lemma bridgeInterpResidual_memLp_two (hW : IsPreBrownianReal W P) (r s : ℝ≥0) :
    MemLp (bridgeInterpResidual W r s) 2 P := by
  have hL2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have heq : bridgeInterpResidual W r s =
      fun ω ↦ (W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) -
        ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω :=
    funext (bridgeInterpResidual_eq_sub W r s)
  rw [heq]
  exact ((hL2 s).sub ((hL2 r).const_mul _)).sub ((hL2 1).const_mul _)

private lemma isGaussianProcess_bridgeInterp_joint (hW : IsPreBrownianReal W P) (r s : ℝ≥0) :
    IsGaussianProcess
      (Sum.elim (fun (_ : Unit) ↦ bridgeInterpResidual W r s)
        (fun (b : Bool) ω ↦ if b then W r ω else W 1 ω)) P := by
  apply hW.isGaussianProcess.of_isGaussianProcess
  rintro (_ | b)
  · classical
    let α : ℝ := ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))
    exact ⟨{r, s, 1},
      { toFun := fun x ↦ x ⟨s, by simp⟩ - (1 - α) * x ⟨r, by simp⟩ - α * x ⟨1, by simp⟩
        map_add' := fun x y ↦ by simp; ring
        map_smul' := fun c x ↦ by simp; ring },
      fun ω ↦ by simp [Sum.elim_inl, bridgeInterpResidual_eq_sub W r s ω, α]⟩
  · cases b
    · exact ⟨{1},
        { toFun := fun x ↦ x ⟨1, by simp⟩
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp },
        by simp⟩
    · exact ⟨{r},
        { toFun := fun x ↦ x ⟨r, by simp⟩
          map_add' := fun _ _ ↦ by simp
          map_smul' := fun _ _ ↦ by simp },
        by simp⟩

/-- Exact expectation `P[bridgeInterpResidual W r s] = 0` for any pre-Brownian motion `W`. -/
@[simp]
theorem integral_bridgeInterpResidual (hW : IsPreBrownianReal W P) (r s : ℝ≥0) :
    P[bridgeInterpResidual W r s] = 0 := by
  have hint (u : ℝ≥0) : Integrable (W u) P := hW.integrable_eval u
  have h1 : Integrable (fun ω ↦ W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) P :=
    (hint s).sub ((hint r).const_mul _)
  have h2 : Integrable (fun ω ↦ ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω) P :=
    (hint 1).const_mul _
  have heq : bridgeInterpResidual W r s =
      fun ω ↦ (W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) -
        ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω :=
    funext (bridgeInterpResidual_eq_sub W r s)
  rw [heq, integral_sub h1 h2, integral_sub (hint s) ((hint r).const_mul _),
    integral_const_mul, integral_const_mul, hW.integral_eval, hW.integral_eval, hW.integral_eval]
  ring

/-- For `r ≤ s` and `r ≤ 1`, `bridgeInterpResidual W r s` is uncorrelated with `W r`. -/
theorem covariance_bridgeInterpResidual_left (hW : IsPreBrownianReal W P) {r s : ℝ≥0}
    (hrs : r ≤ s) (hr1 : r ≤ 1) :
    cov[bridgeInterpResidual W r s, W r; P] = 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have hL2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have h1 : MemLp (fun ω ↦ W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) 2 P :=
    (hL2 s).sub ((hL2 r).const_mul _)
  have h2 : MemLp (fun ω ↦ ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω) 2 P :=
    (hL2 1).const_mul _
  have heq : bridgeInterpResidual W r s =
      fun ω ↦ (W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) -
        ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω :=
    funext (bridgeInterpResidual_eq_sub W r s)
  rw [heq, covariance_fun_sub_left h1 h2 (hL2 r),
    covariance_fun_sub_left (hL2 s) ((hL2 r).const_mul _) (hL2 r),
    covariance_const_mul_left, covariance_const_mul_left,
    hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
    min_eq_right hrs, min_self, min_eq_right hr1]
  ring

/-- For `r ≤ s ≤ 1` and `r < 1`, `bridgeInterpResidual W r s` is uncorrelated with `W 1`. -/
theorem covariance_bridgeInterpResidual_one (hW : IsPreBrownianReal W P) {r s : ℝ≥0}
    (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1) :
    cov[bridgeInterpResidual W r s, W 1; P] = 0 := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h1r : (1 : ℝ) - (r : ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hr1)).ne'
  have hL2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have h1 : MemLp (fun ω ↦ W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) 2 P :=
    (hL2 s).sub ((hL2 r).const_mul _)
  have h2 : MemLp (fun ω ↦ ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω) 2 P :=
    (hL2 1).const_mul _
  have heq : bridgeInterpResidual W r s =
      fun ω ↦ (W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) -
        ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω :=
    funext (bridgeInterpResidual_eq_sub W r s)
  rw [heq, covariance_fun_sub_left h1 h2 (hL2 1),
    covariance_fun_sub_left (hL2 s) ((hL2 r).const_mul _) (hL2 1),
    covariance_const_mul_left, covariance_const_mul_left,
    hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
    min_eq_left hs1, min_eq_left (hrs.trans hs1), min_self]
  push_cast; field_simp [h1r]; ring

/-- Exact conditional variance `((s - r) * (1 - s) / (1 - r))` of `bridgeInterpResidual W r s`. -/
theorem variance_bridgeInterpResidual (hW : IsPreBrownianReal W P) {r s : ℝ≥0}
    (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1) :
    Var[bridgeInterpResidual W r s; P] = ((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ)) := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have h1r : (1 : ℝ) - (r : ℝ) ≠ 0 := (sub_pos.mpr (by exact_mod_cast hr1)).ne'
  have hL2 (u : ℝ≥0) : MemLp (W u) 2 P := (hW.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
  have hR2 : MemLp (bridgeInterpResidual W r s) 2 P := bridgeInterpResidual_memLp_two hW r s
  have h1 : MemLp (fun ω ↦ W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) 2 P :=
    (hL2 s).sub ((hL2 r).const_mul _)
  have h2 : MemLp (fun ω ↦ ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω) 2 P :=
    (hL2 1).const_mul _
  have h_eq : bridgeInterpResidual W r s =
      fun ω ↦ (W s ω - (1 - ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))) * W r ω) -
        ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * W 1 ω :=
    funext (bridgeInterpResidual_eq_sub W r s)
  rw [← covariance_self hR2.aemeasurable]
  conv_lhs => arg 2; rw [h_eq]
  rw [covariance_fun_sub_right hR2 h1 h2,
    covariance_fun_sub_right hR2 (hL2 s) ((hL2 r).const_mul _),
    covariance_const_mul_right, covariance_const_mul_right,
    covariance_bridgeInterpResidual_left hW hrs hr1.le,
    covariance_bridgeInterpResidual_one hW hrs hs1 hr1,
    mul_zero, sub_zero, mul_zero, sub_zero]
  conv_lhs => arg 1; rw [h_eq]
  rw [covariance_fun_sub_left h1 h2 (hL2 s),
    covariance_fun_sub_left (hL2 s) ((hL2 r).const_mul _) (hL2 s),
    covariance_const_mul_left, covariance_const_mul_left,
    hW.covariance_eval, hW.covariance_eval, hW.covariance_eval,
    min_self, min_eq_left hrs, min_eq_right hs1]
  field_simp [h1r]; ring

/-- Centered Gaussian law of `bridgeInterpResidual W r s` with variance
`(s - r) * (1 - s) / (1 - r)`. -/
theorem hasLaw_bridgeInterpResidual (hW : IsPreBrownianReal W P) {r s : ℝ≥0}
    (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1) :
    HasLaw (bridgeInterpResidual W r s)
      (gaussianReal 0
        ⟨((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ)),
          bridgeInterpVariance_nonneg hrs hs1 hr1⟩) P := by
  have hgauss := (isGaussianProcess_bridgeInterp_joint hW r s).hasGaussianLaw_eval (Sum.inl ())
  simp only [Sum.elim_inl] at hgauss
  refine ⟨hgauss.aemeasurable, ?_⟩
  rw [hgauss.map_eq_gaussianReal, integral_bridgeInterpResidual hW r s]
  have hv : Var[bridgeInterpResidual W r s; P].toNNReal =
      ⟨((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ)),
        bridgeInterpVariance_nonneg hrs hs1 hr1⟩ := by
    apply Subtype.ext
    rw [variance_bridgeInterpResidual hW hrs hs1 hr1]
    exact Real.coe_toNNReal _ (bridgeInterpVariance_nonneg hrs hs1 hr1)
  rw [hv]

/-- Independence of `bridgeInterpResidual W r s` from the conditioning pair `(W r, W 1)`. -/
theorem indepFun_bridgeInterpResidual_pair (hW : IsPreBrownianReal W P) {r s : ℝ≥0}
    (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1) :
    IndepFun (bridgeInterpResidual W r s) (fun ω ↦ (W r ω, W 1 ω)) P := by
  have hjoint := isGaussianProcess_bridgeInterp_joint hW r s
  have hind :
      IndepFun (fun ω (_ : Unit) ↦ bridgeInterpResidual W r s ω)
        (fun ω (b : Bool) ↦ if b then W r ω else W 1 ω) P := by
    refine IsGaussianProcess.indepFun_of_covariance_eq_zero hjoint
      (fun _ ↦ hjoint.aemeasurable (.inl ())) (fun b ↦ hjoint.aemeasurable (.inr b)) ?_
    rintro _ b; cases b
    · exact covariance_bridgeInterpResidual_one hW hrs hs1 hr1
    · exact covariance_bridgeInterpResidual_left hW hrs hr1.le
  exact hind.comp (measurable_pi_apply ())
    ((measurable_pi_apply true).prodMk (measurable_pi_apply false))

/-- Special case `r = 0`: `W s - s * W 1` is independent of `W 1` for `s ≤ 1`. -/
theorem indepFun_sub_mul_eval_one (hW : IsPreBrownianReal W P) {s : ℝ≥0} (hs1 : s ≤ 1) :
    IndepFun (fun ω ↦ W s ω - (s : ℝ) * W 1 ω) (W 1) P := by
  have hind : IndepFun (fun ω ↦ brownianBridge 1 W s ω) (W 1) P :=
    (indepFun_brownianBridge_eval hW zero_lt_one).comp (measurable_pi_apply s) measurable_id
  simpa [brownianBridge_of_le zero_lt_one hs1] using hind

/-- Joint distributional representation (eq (1)): `(W r, W s, W 1)` has the same distribution as
`(W' r, W' r + (s - r) / (1 - r) * (W' 1 - W' r) + √((s - r) * (1 - s) / (1 - r)) * U, W' 1)`
whenever `U ~ N(0, 1)` is independent of `(W' r, W' 1)`. -/
theorem identDistrib_bridgeInterp_triple {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {W' : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P)
    (hW' : IsPreBrownianReal W' P') {r s : ℝ≥0} (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1)
    {U : Ω' → ℝ} (hU : HasLaw U (gaussianReal 0 1) P')
    (hU_ind : IndepFun U (fun ω ↦ (W' r ω, W' 1 ω)) P') :
    IdentDistrib (fun ω ↦ (W r ω, W s ω, W 1 ω))
      (fun ω ↦
        (W' r ω,
          W' r ω + ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * (W' 1 ω - W' r ω) +
            √(((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ))) * U ω,
          W' 1 ω)) P P' := by
  have := hW.isGaussianProcess.isProbabilityMeasure
  have := hW'.isGaussianProcess.isProbabilityMeasure
  let α : ℝ := ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ))
  let v : ℝ≥0 :=
    ⟨((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ)),
      bridgeInterpVariance_nonneg hrs hs1 hr1⟩
  let R : Ω → ℝ := bridgeInterpResidual W r s
  let X : Ω → ℝ × ℝ := fun ω ↦ (W r ω, W 1 ω)
  let R' : Ω' → ℝ := fun ω ↦ √(v : ℝ) * U ω
  let X' : Ω' → ℝ × ℝ := fun ω ↦ (W' r ω, W' 1 ω)
  have hR_law : HasLaw R (gaussianReal 0 v) P := hasLaw_bridgeInterpResidual hW hrs hs1 hr1
  have hR'_law : HasLaw R' (gaussianReal 0 v) P' := by
    have hv_eq : (⟨(√(v : ℝ)) ^ 2, sq_nonneg _⟩ * 1 : ℝ≥0) = v := by
      apply Subtype.ext
      change (√(v : ℝ)) ^ 2 * 1 = (v : ℝ)
      rw [mul_one, Real.sq_sqrt (NNReal.coe_nonneg v)]
    simpa [R', hv_eq] using gaussianReal_const_mul hU (√(v : ℝ))
  have hX_ident : IdentDistrib X X' P P' := by
    have hpair := (hW.hasLaw {r, 1}).identDistrib (hW'.hasLaw {r, 1})
    have hproj : Measurable (fun f : ({r, 1} : Finset ℝ≥0) → ℝ ↦
        (f ⟨r, by simp⟩, f ⟨1, by simp⟩)) :=
      (measurable_pi_apply _).prodMk (measurable_pi_apply _)
    simpa [Function.comp_def, X, X'] using hpair.comp hproj
  have hRX_ind : IndepFun R X P := indepFun_bridgeInterpResidual_pair hW hrs hs1 hr1
  have hRX'_ind : IndepFun R' X' P' :=
    hU_ind.comp (measurable_const_mul (√(v : ℝ))) measurable_id
  have hpair_ident : IdentDistrib (fun ω ↦ (R ω, X ω)) (fun ω ↦ (R' ω, X' ω)) P P' := by
    refine ⟨hR_law.aemeasurable.prodMk hX_ident.aemeasurable_fst,
      hR'_law.aemeasurable.prodMk hX_ident.aemeasurable_snd, ?_⟩
    rw [hRX_ind.map_prod_eq_prod_map_map hR_law.aemeasurable hX_ident.aemeasurable_fst,
      hRX'_ind.map_prod_eq_prod_map_map hR'_law.aemeasurable hX_ident.aemeasurable_snd,
      (hR_law.identDistrib hR'_law).map_eq, hX_ident.map_eq]
  let Φ : ℝ × (ℝ × ℝ) → ℝ × ℝ × ℝ := fun p ↦ (p.2.1, p.2.1 + α * (p.2.2 - p.2.1) + p.1, p.2.2)
  have hcomp := hpair_ident.comp (by fun_prop : Measurable Φ)
  have hL : (Φ ∘ fun ω ↦ (R ω, X ω)) = fun ω ↦ (W r ω, W s ω, W 1 ω) := by
    ext ω <;> simp [Φ, R, X, bridgeInterpResidual_def, α]
  have hR : (Φ ∘ fun ω ↦ (R' ω, X' ω)) =
      fun ω ↦ (W' r ω, W' r ω + α * (W' 1 ω - W' r ω) + √(v : ℝ) * U ω, W' 1 ω) := rfl
  rw [hL, hR] at hcomp
  exact hcomp

/-- Marginal distributional identity (eq (1)) for conditional Brownian bridge interpolation. -/
theorem identDistrib_bridgeInterp {Ω' : Type*} {mΩ' : MeasurableSpace Ω'}
    {P' : Measure Ω'} {W' : ℝ≥0 → Ω' → ℝ} (hW : IsPreBrownianReal W P)
    (hW' : IsPreBrownianReal W' P') {r s : ℝ≥0} (hrs : r ≤ s) (hs1 : s ≤ 1) (hr1 : r < 1)
    {U : Ω' → ℝ} (hU : HasLaw U (gaussianReal 0 1) P')
    (hU_ind : IndepFun U (fun ω ↦ (W' r ω, W' 1 ω)) P') :
    IdentDistrib (W s)
      (fun ω ↦
        W' r ω + ((s : ℝ) - (r : ℝ)) / (1 - (r : ℝ)) * (W' 1 ω - W' r ω) +
          √(((s : ℝ) - (r : ℝ)) * (1 - (s : ℝ)) / (1 - (r : ℝ))) * U ω) P P' :=
  (identDistrib_bridgeInterp_triple hW hW' hrs hs1 hr1 hU hU_ind).comp
    (measurable_fst.comp measurable_snd)

end BrownianBridgeInterpolation

section IterativeGSS

/-- Minimum of `f` over the first `k + 1` grid points `j / 2 ^ m` (`0 ≤ j ≤ k`) of a `2 ^ m`-part
dyadic partition of `[0, 1]`. -/
def dyadicPartitionMin (f : ℝ → ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => f 0
  | k + 1 => min (dyadicPartitionMin f m k) (f (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m))

/-- Definitional unfolding of `dyadicPartitionMin` at `0`. -/
@[simp] theorem dyadicPartitionMin_zero (f : ℝ → ℝ) (m : ℕ) :
    dyadicPartitionMin f m 0 = f 0 := by rfl

/-- Recursive unfolding of `dyadicPartitionMin`. -/
@[simp] theorem dyadicPartitionMin_succ (f : ℝ → ℝ) (m k : ℕ) :
    dyadicPartitionMin f m (k + 1) =
      min (dyadicPartitionMin f m k) (f (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) := by rfl

/-- `dyadicPartitionMin f m k` bounds `f (j / 2 ^ m)` from below for every `j ≤ k`. -/
theorem dyadicPartitionMin_le (f : ℝ → ℝ) (m : ℕ) {j k : ℕ} (hjk : j ≤ k) :
    dyadicPartitionMin f m k ≤ f ((j : ℝ) / (2 : ℝ) ^ m) := by
  induction k with
  | zero => obtain rfl : j = 0 := Nat.le_zero.mp hjk; simp
  | succ k ih =>
      rw [dyadicPartitionMin_succ]
      rcases Nat.lt_or_eq_of_le hjk with hlt | rfl
      · exact (min_le_left _ _).trans (ih (Nat.lt_succ_iff.mp hlt))
      · exact min_le_right _ _

/-- `dyadicPartitionMin f m k` is attained at some grid point `j / 2 ^ m` with `j ≤ k`. -/
theorem exists_dyadicPartitionMin_eq (f : ℝ → ℝ) (m k : ℕ) :
    ∃ j : ℕ, j ≤ k ∧ dyadicPartitionMin f m k = f ((j : ℝ) / (2 : ℝ) ^ m) := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
      rcases ih with ⟨j, hjk, hj⟩
      rw [dyadicPartitionMin_succ]
      rcases le_total (dyadicPartitionMin f m k) (f (((k + 1 : ℕ) : ℝ) / (2 : ℝ) ^ m)) with h | h
      · exact ⟨j, hjk.trans (Nat.le_succ k), by rw [min_eq_left h, hj]⟩
      · exact ⟨k + 1, le_rfl, min_eq_right h⟩

/-- Running minimum of `f 0`, `f 1`, and the first `k` Golden Section Search subinterval midpoints
of length `2 ^ (-m)` after `steps` iterations. -/
def subintervalGssMin (f : ℝ → ℝ) (m steps : ℕ) : ℕ → ℝ
  | 0 => min (f 0) (f 1)
  | k + 1 =>
      min (subintervalGssMin f m steps k)
        (f (gssMidpoint f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) steps))

/-- Definitional unfolding of `subintervalGssMin` at `0`. -/
@[simp] theorem subintervalGssMin_zero (f : ℝ → ℝ) (m steps : ℕ) :
    subintervalGssMin f m steps 0 = min (f 0) (f 1) := by rfl

/-- Recursive unfolding of `subintervalGssMin`. -/
@[simp] theorem subintervalGssMin_succ (f : ℝ → ℝ) (m steps k : ℕ) :
    subintervalGssMin f m steps (k + 1) =
      min (subintervalGssMin f m steps k)
        (f (gssMidpoint f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) steps)) := by rfl

/-- Iterative Golden Section Search estimate over `2 ^ m` dyadic subintervals of `[0, 1]` with
`steps` GSS steps per subinterval, including endpoints `f 0` and `f 1`. -/
def iteratedGssEstimate (f : ℝ → ℝ) (m steps : ℕ) : ℝ :=
  subintervalGssMin f m steps (2 ^ m)

/-- Definitional unfolding of `iteratedGssEstimate`. -/
theorem iteratedGssEstimate_def (f : ℝ → ℝ) (m steps : ℕ) :
    iteratedGssEstimate f m steps = subintervalGssMin f m steps (2 ^ m) := by rfl

private lemma subintervalGssMin_le_zero (f : ℝ → ℝ) (m steps k : ℕ) :
    subintervalGssMin f m steps k ≤ f 0 := by
  induction k with
  | zero => exact min_le_left _ _
  | succ _ ih => exact (min_le_left _ _).trans ih

private lemma subintervalGssMin_le_one (f : ℝ → ℝ) (m steps k : ℕ) :
    subintervalGssMin f m steps k ≤ f 1 := by
  induction k with
  | zero => exact min_le_right _ _
  | succ _ ih => exact (min_le_left _ _).trans ih

private lemma subintervalGssMin_le_of_lt (f : ℝ → ℝ) (m steps : ℕ) {j k : ℕ} (hjk : j < k) :
    subintervalGssMin f m steps k ≤
      f (gssMidpoint f ((j : ℝ) / (2 : ℝ) ^ m) (((j : ℝ) + 1) / (2 : ℝ) ^ m) steps) := by
  induction k with
  | zero => exact absurd hjk (Nat.not_lt_zero j)
  | succ k ih =>
      rw [subintervalGssMin_succ]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hjk with hlt | rfl
      · exact (min_le_left _ _).trans (ih hlt)
      · exact min_le_right _ _

/-- `iteratedGssEstimate` bounds `f 0` from below. -/
theorem iteratedGssEstimate_le_zero (f : ℝ → ℝ) (m steps : ℕ) :
    iteratedGssEstimate f m steps ≤ f 0 :=
  subintervalGssMin_le_zero f m steps (2 ^ m)

/-- `iteratedGssEstimate` bounds `f 1` from below. -/
theorem iteratedGssEstimate_le_one (f : ℝ → ℝ) (m steps : ℕ) :
    iteratedGssEstimate f m steps ≤ f 1 :=
  subintervalGssMin_le_one f m steps (2 ^ m)

/-- `iteratedGssEstimate` bounds every `k`-th subinterval GSS midpoint value (`k < 2 ^ m`). -/
theorem iteratedGssEstimate_le_subinterval (f : ℝ → ℝ) (m steps : ℕ) {k : ℕ} (hk : k < 2 ^ m) :
    iteratedGssEstimate f m steps ≤
      f (gssMidpoint f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) steps) :=
  subintervalGssMin_le_of_lt f m steps hk

private lemma exists_subintervalGssMin_eq (f : ℝ → ℝ) (m steps k : ℕ) (hk : k ≤ 2 ^ m) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, subintervalGssMin f m steps k = f x := by
  induction k with
  | zero =>
      rcases le_total (f 0) (f 1) with h01 | h10
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [min_eq_left h01]⟩
      · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [min_eq_right h10]⟩
  | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨x, hx, hfx⟩
      rw [subintervalGssMin_succ]
      let a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
      let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ m
      let y : ℝ := gssMidpoint f a b steps
      rcases le_total (subintervalGssMin f m steps k) (f y) with hle | hge
      · exact ⟨x, hx, by rw [min_eq_left hle, hfx]⟩
      · have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
        have hsub := gssIter_subinterval f hab steps
        have ha0 : 0 ≤ a := by positivity
        have hb1 : b ≤ 1 := by
          dsimp [b]; rw [div_le_one (by positivity)]; exact_mod_cast hk
        exact ⟨y, ⟨by dsimp [y, gssMidpoint]; linarith [ha0, hsub.1, hsub.2.1],
          by dsimp [y, gssMidpoint]; linarith [hb1, hsub.2.1, hsub.2.2]⟩, min_eq_right hge⟩

/-- `iteratedGssEstimate f m steps` is attained at some point `x ∈ [0, 1]`. -/
theorem exists_iteratedGssEstimate_eq (f : ℝ → ℝ) (m steps : ℕ) :
    ∃ x ∈ Set.Icc (0 : ℝ) 1, iteratedGssEstimate f m steps = f x :=
  exists_subintervalGssMin_eq f m steps (2 ^ m) le_rfl

private lemma exists_dyadic_subinterval_mem (m : ℕ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∃ k : ℕ, k < 2 ^ m ∧
      x ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases eq_or_lt_of_le hx.2 with rfl | hx1
  · refine ⟨2 ^ m - 1, Nat.sub_lt (by positivity) Nat.one_pos, ?_, ?_⟩
    · rw [div_le_one h2pos]; exact_mod_cast Nat.sub_le (2 ^ m) 1
    · have hk1 : ((2 ^ m - 1 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ m := by
        exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow : 1 ≤ 2 ^ m)
      rw [hk1, div_self h2pos.ne']
  · let k : ℕ := Nat.floor (x * (2 : ℝ) ^ m)
    have hk_nonneg : 0 ≤ x * (2 : ℝ) ^ m := mul_nonneg hx.1 h2pos.le
    have hk_lt : k < 2 ^ m := by
      dsimp [k]
      exact_mod_cast (Nat.floor_le hk_nonneg).trans_lt ((mul_lt_iff_lt_one_left h2pos).mpr hx1)
    exact ⟨k, hk_lt, (div_le_iff₀ h2pos).mpr (Nat.floor_le hk_nonneg),
      (le_div_iff₀ h2pos).mpr (Nat.lt_floor_add_one (x * (2 : ℝ) ^ m)).le⟩

/-- Mesh accuracy bound for `iteratedGssEstimate` at scale `2 ^ (-m)` on `[0, 1]`. -/
theorem iteratedGssEstimate_sub_le_of_modulus (f : ℝ → ℝ) (m steps : ℕ) {δ x₀ : ℝ}
    (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmod : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      |x - y| ≤ (2 : ℝ)⁻¹ ^ m → |f x - f y| ≤ δ) :
    iteratedGssEstimate f m steps - f x₀ ≤ δ := by
  obtain ⟨k, hk, hxk⟩ := exists_dyadic_subinterval_mem m hx₀
  let a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
  let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ m
  let y : ℝ := gssMidpoint f a b steps
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hsub := gssIter_subinterval f hab steps
  have hy_sub : y ∈ Set.Icc a b :=
    ⟨by dsimp [y, gssMidpoint]; linarith [hsub.1, hsub.2.1],
     by dsimp [y, gssMidpoint]; linarith [hsub.2.1, hsub.2.2]⟩
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_trans (by dsimp [a]; positivity) hy_sub.1,
     hy_sub.2.trans (by dsimp [b]; rw [div_le_one (by positivity)]; exact_mod_cast hk)⟩
  have hdist : |y - x₀| ≤ (2 : ℝ)⁻¹ ^ m := by
    have hlen : b - a = (2 : ℝ)⁻¹ ^ m := by dsimp [a, b]; rw [inv_pow]; ring
    rw [abs_le]; constructor <;> linarith [hy_sub.1, hy_sub.2, hxk.1, hxk.2, hlen]
  have hosc := hmod y hy01 x₀ hx₀ hdist
  have hest := iteratedGssEstimate_le_subinterval f m steps hk
  linarith [(abs_le.mp hosc).2]

/-- Local-unimodal accuracy bound combining dyadic mesh `2 ^ (-m)` and GSS contraction
`φ ^ (-steps)`. -/
theorem iteratedGssEstimate_sub_le_of_local_unimodal (f : ℝ → ℝ) (m steps k : ℕ)
    (hk : k < 2 ^ m) {δ x₀ : ℝ}
    (huni : IsStrictUnimodalAt f ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m) x₀)
    (hmod : ∀ x ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (((k : ℝ) + 1) / (2 : ℝ) ^ m),
      |x - x₀| ≤ (2 : ℝ)⁻¹ ^ m * (φ⁻¹ ^ steps) / 2 → |f x - f x₀| ≤ δ) :
    iteratedGssEstimate f m steps - f x₀ ≤ δ := by
  let a : ℝ := (k : ℝ) / (2 : ℝ) ^ m
  let b : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ m
  let y : ℝ := gssMidpoint f a b steps
  have hab : a ≤ b := by dsimp [a, b]; gcongr; linarith
  have hsub := gssIter_subinterval f hab steps
  have hy_sub : y ∈ Set.Icc a b :=
    ⟨by dsimp [y, gssMidpoint]; linarith [hsub.1, hsub.2.1],
     by dsimp [y, gssMidpoint]; linarith [hsub.2.1, hsub.2.2]⟩
  have hdist : |y - x₀| ≤ (2 : ℝ)⁻¹ ^ m * (φ⁻¹ ^ steps) / 2 := by
    have hd := dist_gssMidpoint_le f steps (gssIter_mem_minimizer huni steps)
    have hlen : (b - a) / (2 * φ ^ steps) = (2 : ℝ)⁻¹ ^ m * (φ⁻¹ ^ steps) / 2 := by
      dsimp [a, b]; rw [inv_pow, inv_pow]; ring
    linarith
  have hosc := hmod y hy_sub hdist
  have hest := iteratedGssEstimate_le_subinterval f m steps hk
  linarith [(abs_le.mp hosc).2]

/-- Convergence of `iteratedGssEstimate f m (steps m)` as `m → ∞` to the global minimum `f x₀`
for any function `f` continuous on `[0, 1]` and any GSS step schedule `steps`. -/
theorem tendsto_iteratedGssEstimate_of_continuousOn {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1) (hmin : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x₀ ≤ f x)
    (steps : ℕ → ℕ) :
    Tendsto (fun m ↦ iteratedGssEstimate f m (steps m)) atTop (𝓝 (f x₀)) := by
  have hunif : UniformContinuousOn f (Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one hδ (by norm_num : (2 : ℝ)⁻¹ < 1)
  refine ⟨M, fun m hm ↦ ?_⟩
  have hpow_le : (2 : ℝ)⁻¹ ^ m ≤ (2 : ℝ)⁻¹ ^ M :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
  have hupper : iteratedGssEstimate f m (steps m) - f x₀ ≤ ε / 2 := by
    refine iteratedGssEstimate_sub_le_of_modulus f m (steps m) hx₀ fun x hx y hy hxy ↦ ?_
    have hdist : dist x y < δ := by rw [Real.dist_eq]; exact hxy.trans_lt (hpow_le.trans_lt hM)
    have hdf := hδ_unif x hx y hy hdist
    rw [Real.dist_eq] at hdf; exact hdf.le
  obtain ⟨y, hy, hest⟩ := exists_iteratedGssEstimate_eq f m (steps m)
  have hlower : f x₀ ≤ iteratedGssEstimate f m (steps m) := by rw [hest]; exact hmin y hy
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlower)]
  linarith

end IterativeGSS

/-! ### Section 2.4–2.5: Cauchy Process Bridge Integral and Monte Carlo Bisection -/

section CauchyBridgeIntegral

/-- True Cauchy process bridge transition integrand `f_1(u + v) * f_1(u - v) / f_2(2 * u)`
corresponding to eq (321) in the source paper (where eq (317) misprints `f_2(u - v)`). -/
def cauchyBridgeKernel (u v : ℝ) : ℝ :=
  cauchyPDFReal 0 1 (u + v) * cauchyPDFReal 0 1 (u - v) / cauchyPDFReal 0 2 (2 * u)

/-- Definitional unfolding of `cauchyBridgeKernel`. -/
theorem cauchyBridgeKernel_def (u v : ℝ) :
    cauchyBridgeKernel u v =
      cauchyPDFReal 0 1 (u + v) * cauchyPDFReal 0 1 (u - v) / cauchyPDFReal 0 2 (2 * u) := by rfl

/-- Closed algebraic form of `cauchyBridgeKernel`. -/
theorem cauchyBridgeKernel_eq (u v : ℝ) :
    cauchyBridgeKernel u v =
      2 * (u ^ 2 + 1) / (Real.pi * (((u + v) ^ 2 + 1) * ((u - v) ^ 2 + 1))) := by
  rw [cauchyBridgeKernel_def, cauchyPDFReal_def, cauchyPDFReal_def, cauchyPDFReal_def]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hd1 : (u + v) ^ 2 + 1 ≠ 0 := by positivity
  have hd2 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
  have hd3 : (2 * u) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2 ≠ 0 := by positivity
  simp only [sub_zero, NNReal.coe_one, NNReal.coe_ofNat, one_pow, mul_one]
  field_simp [hpi, hd1, hd2, hd3]

/-- `cauchyBridgeKernel u v` is strictly positive everywhere. -/
theorem cauchyBridgeKernel_pos (u v : ℝ) : 0 < cauchyBridgeKernel u v := by
  rw [cauchyBridgeKernel_eq]; positivity [Real.pi_pos]

/-- `cauchyBridgeKernel u v` is nonnegative everywhere. -/
theorem cauchyBridgeKernel_nonneg (u v : ℝ) : 0 ≤ cauchyBridgeKernel u v :=
  (cauchyBridgeKernel_pos u v).le

/-- Explicit antiderivative `G(u, v)` from eq (321) of the source paper (`u ≠ 0`). -/
def cauchyBridgeCDF (u v : ℝ) : ℝ :=
  (4 * u * Real.pi)⁻¹ *
      (-Real.log (u ^ 2 - 2 * u * v + v ^ 2 + 1) +
        Real.log (u ^ 2 + 2 * u * v + v ^ 2 + 1) -
        2 * u * Real.arctan (u - v) +
        2 * u * Real.arctan (u + v)) +
    1 / 2

/-- Definitional unfolding of `cauchyBridgeCDF`. -/
theorem cauchyBridgeCDF_def (u v : ℝ) :
    cauchyBridgeCDF u v =
      (4 * u * Real.pi)⁻¹ *
          (-Real.log (u ^ 2 - 2 * u * v + v ^ 2 + 1) +
            Real.log (u ^ 2 + 2 * u * v + v ^ 2 + 1) -
            2 * u * Real.arctan (u - v) +
            2 * u * Real.arctan (u + v)) +
        1 / 2 := by rfl

/-- Exact derivative of `cauchyBridgeCDF u` with respect to `v` for all `u ≠ 0`. -/
theorem hasDerivAt_cauchyBridgeCDF {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    HasDerivAt (cauchyBridgeCDF u) (cauchyBridgeKernel u v) v := by
  have hq1_pos : 0 < u ^ 2 - 2 * u * v + v ^ 2 + 1 := by
    rw [show u ^ 2 - 2 * u * v + v ^ 2 + 1 = (u - v) ^ 2 + 1 by ring]; positivity
  have hq2_pos : 0 < u ^ 2 + 2 * u * v + v ^ 2 + 1 := by
    rw [show u ^ 2 + 2 * u * v + v ^ 2 + 1 = (u + v) ^ 2 + 1 by ring]; positivity
  have hpoly1 : HasDerivAt (fun x : ℝ ↦ u ^ 2 - 2 * u * x + x ^ 2 + 1) (-2 * u + 2 * v) v :=
    ((((hasDerivAt_const v (u ^ 2)).fun_sub ((hasDerivAt_id' v).const_mul (2 * u))).fun_add
      ((hasDerivAt_id' v).pow 2)).fun_add (hasDerivAt_const v 1)).congr_deriv (by ring)
  have hpoly2 : HasDerivAt (fun x : ℝ ↦ u ^ 2 + 2 * u * x + x ^ 2 + 1) (2 * u + 2 * v) v :=
    ((((hasDerivAt_const v (u ^ 2)).fun_add ((hasDerivAt_id' v).const_mul (2 * u))).fun_add
      ((hasDerivAt_id' v).pow 2)).fun_add (hasDerivAt_const v 1)).congr_deriv (by ring)
  have hatan1 : HasDerivAt (fun x : ℝ ↦ 2 * u * Real.arctan (u - x))
      (2 * u * (1 / (1 + (u - v) ^ 2) * (-1))) v :=
    (((hasDerivAt_const v u).fun_sub (hasDerivAt_id' v)).congr_deriv (by ring)).arctan.const_mul
      (2 * u)
  have hatan2 : HasDerivAt (fun x : ℝ ↦ 2 * u * Real.arctan (u + x))
      (2 * u * (1 / (1 + (u + v) ^ 2) * 1)) v :=
    (((hasDerivAt_const v u).fun_add (hasDerivAt_id' v)).congr_deriv (by ring)).arctan.const_mul
      (2 * u)
  have htot := ((((hpoly1.log hq1_pos.ne').neg.fun_add (hpoly2.log hq2_pos.ne')).fun_sub
    hatan1).fun_add hatan2).const_mul (4 * u * Real.pi)⁻¹ |>.fun_add (hasDerivAt_const v (1 / 2))
  simp only [Pi.neg_apply] at htot
  rw [show (fun x : ℝ ↦ (4 * u * Real.pi)⁻¹ *
      (-Real.log (u ^ 2 - 2 * u * x + x ^ 2 + 1) + Real.log (u ^ 2 + 2 * u * x + x ^ 2 + 1) -
        2 * u * Real.arctan (u - x) + 2 * u * Real.arctan (u + x)) + 1 / 2) =
      cauchyBridgeCDF u from funext (cauchyBridgeCDF_def u)] at htot
  convert htot using 1
  rw [cauchyBridgeKernel_eq,
    show u ^ 2 - 2 * u * v + v ^ 2 + 1 = (u - v) ^ 2 + 1 by ring,
    show u ^ 2 + 2 * u * v + v ^ 2 + 1 = (u + v) ^ 2 + 1 by ring]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h1 : (u + v) ^ 2 + 1 ≠ 0 := by positivity
  have h2 : (u - v) ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hu, hpi, h1, h2]
  ring

private lemma tendsto_log_ratio_zero (u : ℝ) {l : Filter ℝ}
    (hl : Tendsto (fun v : ℝ ↦ v⁻¹) l (𝓝 0)) (hne : ∀ᶠ v in l, v ≠ 0) :
    Tendsto
      (fun v : ℝ ↦
        -Real.log (u ^ 2 - 2 * u * v + v ^ 2 + 1) +
          Real.log (u ^ 2 + 2 * u * v + v ^ 2 + 1)) l (𝓝 0) := by
  have hinv2 : Tendsto (fun v : ℝ ↦ (v ^ 2)⁻¹) l (𝓝 0) := by
    simpa [sq, mul_inv] using hl.mul hl
  have hnum : Tendsto (fun v : ℝ ↦ (u ^ 2 + 1) * (v ^ 2)⁻¹ + 2 * u * v⁻¹ + 1) l (𝓝 1) := by
    simpa using ((hinv2.const_mul (u ^ 2 + 1)).add (hl.const_mul (2 * u))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hden : Tendsto (fun v : ℝ ↦ (u ^ 2 + 1) * (v ^ 2)⁻¹ - 2 * u * v⁻¹ + 1) l (𝓝 1) := by
    simpa using ((hinv2.const_mul (u ^ 2 + 1)).sub (hl.const_mul (2 * u))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
  have hquot : Tendsto (fun v : ℝ ↦ ((u ^ 2 + 1) * (v ^ 2)⁻¹ + 2 * u * v⁻¹ + 1) /
      ((u ^ 2 + 1) * (v ^ 2)⁻¹ - 2 * u * v⁻¹ + 1)) l (𝓝 1) := by
    have hq := hnum.div hden one_ne_zero
    rw [div_one] at hq
    exact hq.congr fun _ ↦ rfl
  have hlog : Tendsto (fun v : ℝ ↦ Real.log (((u ^ 2 + 1) * (v ^ 2)⁻¹ + 2 * u * v⁻¹ + 1) /
      ((u ^ 2 + 1) * (v ^ 2)⁻¹ - 2 * u * v⁻¹ + 1))) l (𝓝 0) := by
    have hl1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hquot
    rw [Real.log_one] at hl1
    exact hl1.congr fun _ ↦ rfl
  refine hlog.congr' ?_
  filter_upwards [hne] with v hv
  have hq1_pos : 0 < u ^ 2 - 2 * u * v + v ^ 2 + 1 := by
    rw [show u ^ 2 - 2 * u * v + v ^ 2 + 1 = (u - v) ^ 2 + 1 by ring]; positivity
  have hq2_pos : 0 < u ^ 2 + 2 * u * v + v ^ 2 + 1 := by
    rw [show u ^ 2 + 2 * u * v + v ^ 2 + 1 = (u + v) ^ 2 + 1 by ring]; positivity
  rw [neg_add_eq_sub, ← Real.log_div hq2_pos.ne' hq1_pos.ne']
  congr 1; field_simp [hv]; ring

/-- Limit of `cauchyBridgeCDF u v` as `v → -∞` is `0` for all `u ≠ 0`. -/
theorem tendsto_cauchyBridgeCDF_atBot {u : ℝ} (hu : u ≠ 0) :
    Tendsto (cauchyBridgeCDF u) atBot (𝓝 0) := by
  have hlog := tendsto_log_ratio_zero u tendsto_inv_atBot_zero (eventually_ne_atBot 0)
  have hu_sub : Tendsto (fun v : ℝ ↦ u - v) atBot atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left atBot u tendsto_neg_atBot_atTop
  have hat1 : Tendsto (fun v : ℝ ↦ Real.arctan (u - v)) atBot (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp hu_sub
  have hat2 : Tendsto (fun v : ℝ ↦ Real.arctan (u + v)) atBot (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp
      (tendsto_atBot_add_const_left atBot u tendsto_id)
  have hcomb := ((hlog.sub (hat1.const_mul (2 * u))).add (hat2.const_mul (2 * u))).const_mul
    (4 * u * Real.pi)⁻¹ |>.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hval : (4 * u * Real.pi)⁻¹ *
      (0 - 2 * u * (Real.pi / 2) + 2 * u * (-(Real.pi / 2))) + 1 / 2 = 0 := by
    field_simp [hu, Real.pi_ne_zero]; ring
  rw [hval] at hcomb
  exact hcomb.congr fun v ↦ by rw [cauchyBridgeCDF_def]

/-- Limit of `cauchyBridgeCDF u v` as `v → +∞` is `1` for all `u ≠ 0`. -/
theorem tendsto_cauchyBridgeCDF_atTop {u : ℝ} (hu : u ≠ 0) :
    Tendsto (cauchyBridgeCDF u) atTop (𝓝 1) := by
  have hlog := tendsto_log_ratio_zero u tendsto_inv_atTop_zero (eventually_ne_atTop 0)
  have hu_sub : Tendsto (fun v : ℝ ↦ u - v) atTop atBot := by
    simpa [sub_eq_add_neg] using tendsto_atBot_add_const_left atTop u tendsto_neg_atTop_atBot
  have hat1 : Tendsto (fun v : ℝ ↦ Real.arctan (u - v)) atTop (𝓝 (-(Real.pi / 2))) :=
    (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp hu_sub
  have hat2 : Tendsto (fun v : ℝ ↦ Real.arctan (u + v)) atTop (𝓝 (Real.pi / 2)) :=
    (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
      (tendsto_atTop_add_const_left atTop u tendsto_id)
  have hcomb := ((hlog.sub (hat1.const_mul (2 * u))).add (hat2.const_mul (2 * u))).const_mul
    (4 * u * Real.pi)⁻¹ |>.add (tendsto_const_nhds (x := (1 / 2 : ℝ)))
  have hval : (4 * u * Real.pi)⁻¹ *
      (0 - 2 * u * (-(Real.pi / 2)) + 2 * u * (Real.pi / 2)) + 1 / 2 = 1 := by
    field_simp [hu, Real.pi_ne_zero]; ring
  rw [hval] at hcomb
  exact hcomb.congr fun v ↦ by rw [cauchyBridgeCDF_def]

/-- Integrability of `cauchyBridgeKernel u` on `ℝ` for every `u : ℝ`. -/
theorem integrable_cauchyBridgeKernel (u : ℝ) : Integrable (cauchyBridgeKernel u) := by
  have hcont : Continuous (cauchyBridgeKernel u) := by
    rw [show cauchyBridgeKernel u =
        fun v ↦ 2 * (u ^ 2 + 1) / (Real.pi * (((u + v) ^ 2 + 1) * ((u - v) ^ 2 + 1))) from
      funext (cauchyBridgeKernel_eq u)]
    refine continuous_const.div (by fun_prop) fun v ↦ by positivity [Real.pi_pos]
  have hmaj : Integrable (fun v : ℝ ↦ (Real.pi⁻¹ / cauchyPDFReal 0 2 (2 * u)) *
      cauchyPDFReal (-u) 1 v) :=
    (integrable_cauchyPDFReal (-u) (γ := 1)).const_mul _
  refine hmaj.mono' hcont.aestronglyMeasurable (ae_of_all _ fun v ↦ ?_)
  rw [Real.norm_of_nonneg (cauchyBridgeKernel_nonneg u v), cauchyBridgeKernel_def]
  have hden : 0 < cauchyPDFReal 0 2 (2 * u) := cauchyPDF_pos 0 two_ne_zero (2 * u)
  have h1 : cauchyPDFReal 0 1 (u + v) = cauchyPDFReal (-u) 1 v := by
    rw [cauchyPDFReal_def, cauchyPDFReal_def]; congr 2; ring
  have h2 : cauchyPDFReal 0 1 (u - v) ≤ Real.pi⁻¹ := by
    rw [cauchyPDFReal_def]
    simp only [sub_zero, NNReal.coe_one, mul_one, one_pow]
    have hinv : ((u - v) ^ 2 + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg (u - v)])
    nlinarith [Real.pi_pos, inv_pos.mpr Real.pi_pos]
  rw [h1]
  have h3 := mul_le_mul_of_nonneg_left h2 (cauchyPDF_pos (-u) one_ne_zero v).le
  calc
    cauchyPDFReal (-u) 1 v * cauchyPDFReal 0 1 (u - v) / cauchyPDFReal 0 2 (2 * u) ≤
        cauchyPDFReal (-u) 1 v * Real.pi⁻¹ / cauchyPDFReal 0 2 (2 * u) :=
      div_le_div_of_nonneg_right h3 hden.le
    _ = (Real.pi⁻¹ / cauchyPDFReal 0 2 (2 * u)) * cauchyPDFReal (-u) 1 v := by ring

/-- Left half-line integral of `cauchyBridgeKernel u` equals `cauchyBridgeCDF u v₀` for `u ≠ 0`. -/
theorem setIntegral_Iic_cauchyBridgeKernel {u : ℝ} (hu : u ≠ 0) (v₀ : ℝ) :
    ∫ v in Set.Iic v₀, cauchyBridgeKernel u v = cauchyBridgeCDF u v₀ := by
  simpa using integral_Iic_of_hasDerivAt_of_tendsto' (a := v₀)
    (fun v _ ↦ hasDerivAt_cauchyBridgeCDF hu v)
    (integrable_cauchyBridgeKernel u).integrableOn
    (tendsto_cauchyBridgeCDF_atBot hu)

/-- Improper integral of `cauchyBridgeKernel u` over `ℝ` equals `1` for `u ≠ 0`. -/
theorem integral_cauchyBridgeKernel_of_ne_zero {u : ℝ} (hu : u ≠ 0) :
    ∫ v, cauchyBridgeKernel u v = 1 := by
  simpa using integral_of_hasDerivAt_of_tendsto (hasDerivAt_cauchyBridgeCDF hu)
    (integrable_cauchyBridgeKernel u) (tendsto_cauchyBridgeCDF_atBot hu)
    (tendsto_cauchyBridgeCDF_atTop hu)

private lemma tendsto_rat_zero {l : Filter ℝ} (hl : Tendsto (fun v : ℝ ↦ v⁻¹) l (𝓝 0))
    (hne : ∀ᶠ v in l, v ≠ 0) :
    Tendsto (fun v : ℝ ↦ v / (Real.pi * (v ^ 2 + 1))) l (𝓝 0) := by
  have heq : (fun v : ℝ ↦ v / (Real.pi * (v ^ 2 + 1))) =ᶠ[l]
      fun v ↦ v⁻¹ / (Real.pi * (1 + (v ^ 2)⁻¹)) := by
    filter_upwards [hne] with v hv; field_simp [hv]
  have hsq : Tendsto (fun v : ℝ ↦ (v ^ 2)⁻¹) l (𝓝 0) := by
    simpa [sq, mul_inv] using hl.mul hl
  have hlim : Tendsto (fun v : ℝ ↦ v⁻¹ / (Real.pi * (1 + (v ^ 2)⁻¹))) l (𝓝 0) := by
    have h1 := hl.div (((tendsto_const_nhds (x := (1 : ℝ))).add hsq).const_mul Real.pi)
      (by positivity [Real.pi_pos])
    rw [zero_div] at h1
    exact h1.congr fun v ↦ by simp [Pi.div_apply, mul_add]
  exact hlim.congr' heq.symm

/-- Improper integral of `cauchyBridgeKernel u` over `ℝ` equals `1` for every `u : ℝ`. -/
theorem integral_cauchyBridgeKernel (u : ℝ) : ∫ v, cauchyBridgeKernel u v = 1 := by
  rcases ne_or_eq u 0 with hu | rfl
  · exact integral_cauchyBridgeKernel_of_ne_zero hu
  let F : ℝ → ℝ := fun v ↦ 1 / 2 + Real.arctan v / Real.pi + v / (Real.pi * (v ^ 2 + 1))
  have hderiv : ∀ v : ℝ, HasDerivAt F (cauchyBridgeKernel 0 v) v := by
    intro v
    have hd1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) + Real.arctan x / Real.pi)
        ((1 + v ^ 2)⁻¹ / Real.pi) v :=
      ((Real.hasDerivAt_arctan' v).div_const Real.pi).const_add (1 / 2)
    have hden : HasDerivAt (fun x : ℝ ↦ Real.pi * (x ^ 2 + 1)) (Real.pi * (2 * v)) v := by
      simpa using (((hasDerivAt_id' v).pow 2).add (hasDerivAt_const v 1)).const_mul Real.pi
    have hd2 := (hasDerivAt_id' v).div hden (by positivity [Real.pi_pos])
    convert hd1.add hd2 using 1
    rw [cauchyBridgeKernel_eq]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hv1 : v ^ 2 + 1 ≠ 0 := by positivity
    field_simp [hpi, hv1]; ring
  have hbot : Tendsto F atBot (𝓝 0) := by
    have h1 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).div_const Real.pi)).add
      (tendsto_rat_zero tendsto_inv_atBot_zero (eventually_ne_atBot 0))
    have hval : 1 / 2 + -(Real.pi / 2) / Real.pi + 0 = 0 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hval] at h1; exact h1
  have htop : Tendsto F atTop (𝓝 1) := by
    have h1 := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).div_const Real.pi)).add
      (tendsto_rat_zero tendsto_inv_atTop_zero (eventually_ne_atTop 0))
    have hval : 1 / 2 + (Real.pi / 2) / Real.pi + 0 = 1 := by
      field_simp [Real.pi_ne_zero]; ring
    rw [hval] at h1; exact h1
  simpa using integral_of_hasDerivAt_of_tendsto hderiv (integrable_cauchyBridgeKernel 0) hbot htop

/-- Discrepancy witness for the `f_2(u - v)` misprint in eq (317) of `main.tex`: at `u = 0`,
`f_1(0 + v) * f_2(0 - v) / f_2(0)` integrates to strictly less than `1`. -/
theorem cauchyBridgeKernel_typo_integral_ne_one :
    ∫ v : ℝ, cauchyPDFReal 0 1 (0 + v) * cauchyPDFReal 0 2 (0 - v) / cauchyPDFReal 0 2 (2 * 0) ≠
      1 := by
  let g : ℝ → ℝ :=
    fun v ↦ cauchyPDFReal 0 1 (0 + v) * cauchyPDFReal 0 2 (0 - v) / cauchyPDFReal 0 2 (2 * 0)
  have hg_eq : ∀ v : ℝ, g v = cauchyPDFReal 0 1 v * (4 / (v ^ 2 + 4)) := by
    intro v
    simp only [g, zero_add, zero_sub, mul_zero, cauchyPDFReal_def, sub_zero, NNReal.coe_one,
      NNReal.coe_ofNat]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hv1 : v ^ 2 + (1 : ℝ) ^ 2 ≠ 0 := by positivity
    have hv2 : (-v) ^ 2 + (2 : ℝ) ^ 2 ≠ 0 := by positivity
    have hv0 : (0 : ℝ) ^ 2 + (2 : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [hpi, hv1, hv2, hv0]; ring
  have hg_cont : Continuous g := by
    rw [show g = fun v ↦ cauchyPDFReal 0 1 v * (4 / (v ^ 2 + 4)) from funext hg_eq]
    exact (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous.mul
      (continuous_const.div (by fun_prop) fun v ↦ by positivity)
  have hle_one : ∀ v : ℝ, (4 : ℝ) / (v ^ 2 + 4) ≤ 1 := fun v ↦
    (div_le_one (by positivity)).mpr (by linarith [sq_nonneg v])
  have hg_int : Integrable g := by
    refine (integrable_cauchyPDFReal 0 (γ := 1)).mono' hg_cont.aestronglyMeasurable
      (ae_of_all _ fun v ↦ ?_)
    rw [hg_eq, Real.norm_of_nonneg (mul_nonneg (cauchyPDF_pos 0 one_ne_zero v).le (by positivity))]
    exact mul_le_of_le_one_right (cauchyPDF_pos 0 one_ne_zero v).le (hle_one v)
  have hdiff_cont : Continuous (fun v : ℝ ↦ cauchyPDFReal 0 1 v - g v) :=
    (TauCeti.Probability.contDiff_cauchyPDFReal 0 1 (n := 0)).continuous.sub hg_cont
  have hdiff_nonneg : ∀ v : ℝ, 0 ≤ cauchyPDFReal 0 1 v - g v := fun v ↦ by
    rw [hg_eq, sub_nonneg]
    exact mul_le_of_le_one_right (cauchyPDF_pos 0 one_ne_zero v).le (hle_one v)
  have hdiff_pos1 : 0 < cauchyPDFReal 0 1 1 - g 1 := by
    rw [hg_eq]; nlinarith [cauchyPDF_pos 0 one_ne_zero 1]
  have hint_pos : 0 < ∫ v : ℝ, cauchyPDFReal 0 1 v - g v :=
    (integral_pos_iff_support_of_nonneg hdiff_nonneg
      ((integrable_cauchyPDFReal 0 (γ := 1)).sub hg_int)).mpr <| by
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hdiff_cont.continuousAt _ hdiff_pos1
      have hsub : Metric.ball (1 : ℝ) r ⊆ Function.support (fun v ↦ cauchyPDFReal 0 1 v - g v) :=
        fun v hv ↦ ne_of_gt (by linarith [(abs_lt.mp (by simpa [Real.dist_eq] using hball hv)).1])
      exact Measure.measure_pos_of_nonempty_interior _
        ⟨1, mem_interior.mpr ⟨Metric.ball 1 r, hsub, Metric.isOpen_ball, Metric.mem_ball_self hr⟩⟩
  rw [integral_sub (integrable_cauchyPDFReal 0 (γ := 1)) hg_int,
    integral_cauchyPDFReal_eq_one 0 one_ne_zero] at hint_pos
  change ∫ v : ℝ, g v ≠ 1
  linarith

end CauchyBridgeIntegral

section MonteCarloBisection

/-- Dyadic subinterval `[a, b] ⊆ [0, 1]` selected by left (`false`) / right (`true`) bisections. -/
def dyadicInterval : List Bool → ℝ × ℝ
  | [] => (0, 1)
  | false :: rest => let p := dyadicInterval rest; (p.1 / 2, p.2 / 2)
  | true :: rest => let p := dyadicInterval rest; ((1 + p.1) / 2, (1 + p.2) / 2)

/-- Integer cell index in `{0, ..., 2 ^ bits.length - 1}` for `dyadicInterval bits`. -/
def dyadicIndex : List Bool → ℕ
  | [] => 0
  | false :: rest => dyadicIndex rest
  | true :: rest => 2 ^ rest.length + dyadicIndex rest

/-- Midpoint `(t₀ + t₁) / 2` of the dyadic interval selected by `bits`. -/
def dyadicIntervalMid (bits : List Bool) : ℝ :=
  let p := dyadicInterval bits
  (p.1 + p.2) / 2

/-- Definitional unfolding of `dyadicIntervalMid`. -/
theorem dyadicIntervalMid_def (bits : List Bool) :
    dyadicIntervalMid bits = ((dyadicInterval bits).1 + (dyadicInterval bits).2) / 2 := by rfl

/-- `dyadicIndex bits` is strictly less than `2 ^ bits.length`. -/
theorem dyadicIndex_lt_two_pow (bits : List Bool) : dyadicIndex bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [dyadicIndex]
  | cons b rest ih => cases b <;> simp only [dyadicIndex, List.length_cons, pow_succ'] <;> omega

/-- Left endpoint of `dyadicInterval bits` equals `dyadicIndex bits / 2 ^ bits.length`. -/
theorem dyadicInterval_fst (bits : List Bool) :
    (dyadicInterval bits).1 = (dyadicIndex bits : ℝ) / (2 : ℝ) ^ bits.length := by
  induction bits with
  | nil => simp [dyadicInterval, dyadicIndex]
  | cons b rest ih =>
      cases b
      · simp only [dyadicInterval, dyadicIndex, List.length_cons, pow_succ']; rw [ih]; ring
      · simp only [dyadicInterval, dyadicIndex, List.length_cons, pow_succ', Nat.cast_add,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [ih]; field_simp

/-- Right endpoint of `dyadicInterval bits` equals `(dyadicIndex bits + 1) / 2 ^ bits.length`. -/
theorem dyadicInterval_snd (bits : List Bool) :
    (dyadicInterval bits).2 = ((dyadicIndex bits : ℝ) + 1) / (2 : ℝ) ^ bits.length := by
  induction bits with
  | nil => simp [dyadicInterval, dyadicIndex]
  | cons b rest ih =>
      cases b
      · simp only [dyadicInterval, dyadicIndex, List.length_cons, pow_succ']; rw [ih]; ring
      · simp only [dyadicInterval, dyadicIndex, List.length_cons, pow_succ', Nat.cast_add,
          Nat.cast_pow, Nat.cast_ofNat]
        rw [ih]; field_simp; ring

/-- Closed form of `dyadicIntervalMid`: `(2 * dyadicIndex bits + 1) / 2 ^ (bits.length + 1)`. -/
theorem dyadicIntervalMid_eq (bits : List Bool) :
    dyadicIntervalMid bits =
      (2 * (dyadicIndex bits : ℝ) + 1) / (2 : ℝ) ^ (bits.length + 1) := by
  rw [dyadicIntervalMid_def, dyadicInterval_fst, dyadicInterval_snd, pow_succ']; ring

/-- Every dyadic bisection midpoint lies in `[0, 1]`. -/
theorem dyadicIntervalMid_mem_Icc (bits : List Bool) :
    dyadicIntervalMid bits ∈ Set.Icc (0 : ℝ) 1 := by
  rw [dyadicIntervalMid_eq]
  have hlt : dyadicIndex bits < 2 ^ bits.length := dyadicIndex_lt_two_pow bits
  have hle : (2 * (dyadicIndex bits : ℝ) + 1) ≤ (2 : ℝ) ^ (bits.length + 1) := by
    exact_mod_cast (show 2 * dyadicIndex bits + 1 ≤ 2 ^ (bits.length + 1) by rw [pow_succ']; omega)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hle⟩

/-- When `bits.length ≤ l`, both endpoints of `dyadicInterval bits` lie on the `2 ^ (-l)` grid. -/
theorem dyadicInterval_endpoints_on_grid (bits : List Bool) {l : ℕ} (hl : bits.length ≤ l) :
    (∃ j : ℕ, j ≤ 2 ^ l ∧ (dyadicInterval bits).1 = (j : ℝ) / (2 : ℝ) ^ l) ∧
      (∃ j : ℕ, j ≤ 2 ^ l ∧ (dyadicInterval bits).2 = (j : ℝ) / (2 : ℝ) ^ l) := by
  have hpow : (2 : ℝ) ^ (l - bits.length) * (2 : ℝ) ^ bits.length = (2 : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl]
  have hlt : dyadicIndex bits < 2 ^ bits.length := dyadicIndex_lt_two_pow bits
  constructor
  · refine ⟨dyadicIndex bits * 2 ^ (l - bits.length), ?_, ?_⟩
    · calc
        dyadicIndex bits * 2 ^ (l - bits.length) ≤ 2 ^ bits.length * 2 ^ (l - bits.length) :=
          Nat.mul_le_mul_right _ hlt.le
        _ = 2 ^ l := by rw [← pow_add, Nat.add_sub_cancel' hl]
    · rw [dyadicInterval_fst]; push_cast; rw [← hpow]; field_simp
  · refine ⟨(dyadicIndex bits + 1) * 2 ^ (l - bits.length), ?_, ?_⟩
    · calc
        (dyadicIndex bits + 1) * 2 ^ (l - bits.length) ≤
            2 ^ bits.length * 2 ^ (l - bits.length) := Nat.mul_le_mul_right _ hlt
        _ = 2 ^ l := by rw [← pow_add, Nat.add_sub_cancel' hl]
    · rw [dyadicInterval_snd]; push_cast; rw [← hpow]; field_simp

/-- When `bits.length < l`, `dyadicIntervalMid bits` lies directly on the `2 ^ (-l)` grid. -/
theorem dyadicIntervalMid_on_grid (bits : List Bool) {l : ℕ} (hl : bits.length < l) :
    ∃ j : ℕ, j ≤ 2 ^ l ∧ dyadicIntervalMid bits = (j : ℝ) / (2 : ℝ) ^ l := by
  have hl1 : bits.length + 1 ≤ l := hl
  have hpow : (2 : ℝ) ^ (l - (bits.length + 1)) * (2 : ℝ) ^ (bits.length + 1) = (2 : ℝ) ^ l := by
    rw [← pow_add, Nat.sub_add_cancel hl1]
  have hlt : dyadicIndex bits < 2 ^ bits.length := dyadicIndex_lt_two_pow bits
  refine ⟨(2 * dyadicIndex bits + 1) * 2 ^ (l - (bits.length + 1)), ?_, ?_⟩
  · have h2 : 2 * dyadicIndex bits + 1 ≤ 2 ^ (bits.length + 1) := by rw [pow_succ']; omega
    calc
      (2 * dyadicIndex bits + 1) * 2 ^ (l - (bits.length + 1)) ≤
          2 ^ (bits.length + 1) * 2 ^ (l - (bits.length + 1)) := Nat.mul_le_mul_right _ h2
      _ = 2 ^ l := by rw [← pow_add, Nat.add_sub_cancel' hl1]
  · rw [dyadicIntervalMid_eq]; push_cast; rw [← hpow]; field_simp

/-- When `bits.length ≤ l`, `dyadicIntervalMid bits` lies on the `2 ^ (-(l + 1))` grid. -/
theorem dyadicIntervalMid_on_half_grid (bits : List Bool) {l : ℕ} (hl : bits.length ≤ l) :
    ∃ j : ℕ, j ≤ 2 ^ (l + 1) ∧ dyadicIntervalMid bits = (j : ℝ) / (2 : ℝ) ^ (l + 1) :=
  dyadicIntervalMid_on_grid bits (Nat.lt_succ_of_le hl)

/-- Monte Carlo Bisection (MCB) estimate: minimum of `f` evaluated at `g` dyadic bisection
midpoints (`g > 0`). -/
def mcbEstimate (f : ℝ → ℝ) {g : ℕ} [NeZero g] (samples : Fin g → List Bool) : ℝ :=
  (Finset.univ : Finset (Fin g)).inf' Finset.univ_nonempty
    (fun i ↦ f (dyadicIntervalMid (samples i)))

/-- Definitional unfolding of `mcbEstimate`. -/
theorem mcbEstimate_def (f : ℝ → ℝ) {g : ℕ} [NeZero g] (samples : Fin g → List Bool) :
    mcbEstimate f samples =
      (Finset.univ : Finset (Fin g)).inf' Finset.univ_nonempty
        (fun i ↦ f (dyadicIntervalMid (samples i))) := by rfl

/-- `mcbEstimate` bounds every sampled midpoint value from below. -/
theorem mcbEstimate_le (f : ℝ → ℝ) {g : ℕ} [NeZero g] (samples : Fin g → List Bool) (i : Fin g) :
    mcbEstimate f samples ≤ f (dyadicIntervalMid (samples i)) := by
  rw [mcbEstimate_def]; exact Finset.inf'_le _ (Finset.mem_univ i)

/-- `mcbEstimate` is attained at one of the `g` sampled midpoints. -/
theorem exists_mcbEstimate_eq (f : ℝ → ℝ) {g : ℕ} [NeZero g] (samples : Fin g → List Bool) :
    ∃ i : Fin g, mcbEstimate f samples = f (dyadicIntervalMid (samples i)) := by
  rw [mcbEstimate_def]
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i : Fin g ↦ f (dyadicIntervalMid (samples i)))
  exact ⟨i, hi⟩

/-- The `2 ^ (-l)` grid minimum bounds `mcbEstimate` from below whenever every sample has depth
`< l`. -/
theorem dyadicPartitionMin_le_mcbEstimate (f : ℝ → ℝ) {g l : ℕ} [NeZero g]
    (samples : Fin g → List Bool) (hl : ∀ i : Fin g, (samples i).length < l) :
    dyadicPartitionMin f l (2 ^ l) ≤ mcbEstimate f samples := by
  obtain ⟨i, hi⟩ := exists_mcbEstimate_eq f samples
  obtain ⟨j, hj, hmid⟩ := dyadicIntervalMid_on_grid (samples i) (hl i)
  rw [hi, hmid]
  exact dyadicPartitionMin_le f l hj

/-- For sample depths `≤ l` (including `r = l`), the `2 ^ (-(l + 1))` grid minimum bounds
`mcbEstimate` from below. -/
theorem dyadicPartitionMin_succ_le_mcbEstimate (f : ℝ → ℝ) {g l : ℕ} [NeZero g]
    (samples : Fin g → List Bool) (hl : ∀ i : Fin g, (samples i).length ≤ l) :
    dyadicPartitionMin f (l + 1) (2 ^ (l + 1)) ≤ mcbEstimate f samples :=
  dyadicPartitionMin_le_mcbEstimate f samples fun i ↦ Nat.lt_succ_of_le (hl i)

private lemma exists_bitVec_dyadicIndex :
    ∀ (r k : ℕ), k < 2 ^ r → ∃ c : Fin r → Bool, dyadicIndex (List.ofFn c) = k
  | 0, k, hk => by
      obtain rfl : k = 0 := by simpa using hk
      exact ⟨Fin.elim0, by simp [dyadicIndex]⟩
  | r + 1, k, hk => by
      by_cases hlt : k < 2 ^ r
      · obtain ⟨c, hc⟩ := exists_bitVec_dyadicIndex r k hlt
        exact ⟨Fin.cons false c, by simp [List.ofFn_succ, dyadicIndex, hc]⟩
      · have hsub : k - 2 ^ r < 2 ^ r := by rw [pow_succ'] at hk; omega
        obtain ⟨c, hc⟩ := exists_bitVec_dyadicIndex r (k - 2 ^ r) hsub
        refine ⟨Fin.cons true c, ?_⟩
        simp only [List.ofFn_succ, dyadicIndex, List.length_ofFn, Fin.cons_zero, Fin.cons_succ, hc]
        omega

/-- Probabilistic coverage bound for Monte Carlo Bisection: if `X : Fin g → Ω → (Fin r → Bool)` are
independent uniform length-`r` bitstrings and `x₀ ∈ [0, 1]`, the probability that all `g` trials
miss the target cell `[k / 2 ^ r, (k + 1) / 2 ^ r]` containing `x₀` is `(1 - 2⁻¹ ^ r) ^ g`; on the
complementary event, `mcbEstimate f (fun i ↦ List.ofFn (X i ω)) - f x₀ ≤ δ`. -/
theorem mcb_hit_prob_bound {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {g r : ℕ} [NeZero g] (X : Fin g → Ω → (Fin r → Bool))
    (hind : iIndepFun X P) (hmeas : ∀ i, Measurable (X i))
    (hunif : ∀ i (c : Fin r → Bool), P (X i ⁻¹' {c}) = (2 : ℝ≥0∞)⁻¹ ^ r)
    {f : ℝ → ℝ} {x₀ δ : ℝ} (hx₀ : x₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmod : ∀ y ∈ Set.Icc (0 : ℝ) 1, |y - x₀| ≤ (2 : ℝ)⁻¹ ^ r → |f y - f x₀| ≤ δ) :
    ∃ E : Set Ω, MeasurableSet E ∧
      P Eᶜ = (1 - (2 : ℝ≥0∞)⁻¹ ^ r) ^ g ∧
      ∀ ω ∈ E, mcbEstimate f (fun i ↦ List.ofFn (X i ω)) - f x₀ ≤ δ := by
  have := hind.isProbabilityMeasure
  obtain ⟨k, hk, hxk⟩ := exists_dyadic_subinterval_mem r hx₀
  obtain ⟨c, hc⟩ := exists_bitVec_dyadicIndex r k hk
  let E : Set Ω := ⋃ i : Fin g, X i ⁻¹' {c}
  have hE_meas : MeasurableSet E :=
    MeasurableSet.iUnion fun i ↦ (hmeas i) (MeasurableSet.singleton c)
  have hcompl : Eᶜ = ⋂ i : Fin g, (X i ⁻¹' {c})ᶜ := by simp [E, Set.compl_iUnion]
  have hterm (i : Fin g) : P (X i ⁻¹' {c})ᶜ = 1 - (2 : ℝ≥0∞)⁻¹ ^ r := by
    rw [measure_compl ((hmeas i) (MeasurableSet.singleton c)) (measure_ne_top P _),
      measure_univ, hunif i c]
  have hprob : P Eᶜ = (1 - (2 : ℝ≥0∞)⁻¹ ^ r) ^ g := by
    rw [hcompl, hind.meas_iInter fun i ↦
      ⟨{c}ᶜ, (MeasurableSet.singleton c).compl, Set.preimage_compl⟩]
    simp [hterm]
  refine ⟨E, hE_meas, hprob, fun ω hω ↦ ?_⟩
  simp only [E, Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff] at hω
  rcases hω with ⟨i, hxi⟩
  let y : ℝ := dyadicIntervalMid (List.ofFn (X i ω))
  have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := dyadicIntervalMid_mem_Icc _
  have hy_cell : y ∈ Set.Icc ((k : ℝ) / (2 : ℝ) ^ r) (((k : ℝ) + 1) / (2 : ℝ) ^ r) := by
    dsimp [y]
    rw [dyadicIntervalMid_eq, List.length_ofFn, hxi, hc, pow_succ']
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
    constructor
    · rw [div_le_div_iff₀ h2pos (by positivity)]; nlinarith
    · rw [div_le_div_iff₀ (by positivity) h2pos]; nlinarith
  have hdist : |y - x₀| ≤ (2 : ℝ)⁻¹ ^ r := by
    have hlen : ((k : ℝ) + 1) / (2 : ℝ) ^ r - (k : ℝ) / (2 : ℝ) ^ r = (2 : ℝ)⁻¹ ^ r := by
      rw [inv_pow]; ring
    rw [abs_le]; constructor <;> linarith [hy_cell.1, hy_cell.2, hxk.1, hxk.2, hlen]
  have hosc := hmod y hy01 hdist
  have hest := mcbEstimate_le f (fun j ↦ List.ofFn (X j ω)) i
  linarith [(abs_le.mp hosc).2]

end MonteCarloBisection

end Papers.arxiv_2312_17705
