module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "Characterization of the
   Bernoulli polynomials via the Raabe functional equation", arXiv:2303.14492 (v1),
   https://arxiv.org/abs/2303.14492. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2303_14492.Defs

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trigonometric Partial Sums and Fourier-Series Expansion API

This module provides the symmetric trigonometric partial sums, the $L^1([0, 1])$ Fourier-series
expansion predicate `HasTrigFourierExpansionOn`, trigonometric orthogonality identities on
$[0, 1]$, and a dominated-convergence constructor for absolutely summable trigonometric series,
together with the triviality of $(\mathbb{E}_{n, 1})$, following `arXiv:2303.14492v1` under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2303_14492.satisfiesRaabe_one`,
  `Papers.arxiv_2303_14492.satisfiesRaabeOn_one`: triviality of $(\mathbb{E}_{n, 1})$.
- `Papers.arxiv_2303_14492.trigPartialSum`: symmetric trigonometric partial sum of order $N$.
- `Papers.arxiv_2303_14492.HasTrigFourierExpansionOn`: $L^1([0, 1])$ Fourier-series
  expandability on a domain $S \subseteq \mathbb{R}$.
- `Papers.arxiv_2303_14492.hasTrigFourierExpansionOn_of_summable`: constructor from an
  absolutely summable trigonometric series.

## Source correspondence

- Equation `(\E_{n, 1})` remark (`main.tex:121`): `satisfiesRaabe_one`, `satisfiesRaabeOn_one`.
- Trigonometric Fourier expansion setup (`main.tex:408-474`): `trigPartialSum`,
  `HasTrigFourierExpansionOn`, `hasTrigFourierExpansionOn_of_summable`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators Interval Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2303_14492

/-- Equation $(\mathbb{E}_{n, 1})$ holds trivially for every $n \in \mathbb{N}_0$ and every
function $f : \mathbb{k} \to \mathbb{k}$. -/
theorem satisfiesRaabe_one (𝕜 : Type*) [Field 𝕜] (n : ℕ) (f : 𝕜 → 𝕜) :
    SatisfiesRaabe 𝕜 n 1 f := by
  rw [satisfiesRaabe_def]
  intro x
  simp

/-- Restricted Equation $(\mathbb{E}_{n, 1})$ holds trivially on any subset $S \subseteq
\mathbb{R}$. -/
theorem satisfiesRaabeOn_one (S : Set ℝ) (n : ℕ) (f : ℝ → ℝ) :
    SatisfiesRaabeOn S n 1 f := by
  rw [satisfiesRaabeOn_def]
  intro x _
  simp

/-- Symmetric trigonometric partial sum of order $N$ with constant term $a_0$ and cosine/sine
coefficients $A_k, B_k$ for $1 \le k \le N$. -/
def trigPartialSum (a₀ : ℝ) (A B : ℕ → ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  a₀ + ∑ k ∈ Finset.Icc 1 N,
    (A k * Real.cos (2 * Real.pi * (k : ℝ) * x) + B k * Real.sin (2 * Real.pi * (k : ℝ) * x))

theorem trigPartialSum_def (a₀ : ℝ) (A B : ℕ → ℝ) :
    trigPartialSum a₀ A B = fun N x ↦ a₀ + ∑ k ∈ Finset.Icc 1 N,
      (A k * Real.cos (2 * Real.pi * (k : ℝ) * x) +
        B k * Real.sin (2 * Real.pi * (k : ℝ) * x)) := by
  rfl

@[simp]
theorem trigPartialSum_apply (a₀ : ℝ) (A B : ℕ → ℝ) (N : ℕ) (x : ℝ) :
    trigPartialSum a₀ A B N x = a₀ + ∑ k ∈ Finset.Icc 1 N,
      (A k * Real.cos (2 * Real.pi * (k : ℝ) * x) +
        B k * Real.sin (2 * Real.pi * (k : ℝ) * x)) := by
  rfl

theorem trigPartialSum_zero (a₀ : ℝ) (A B : ℕ → ℝ) (x : ℝ) :
    trigPartialSum a₀ A B 0 x = a₀ := by
  simp [trigPartialSum_apply]

/-- Predicate expressing that $f : \mathbb{R} \to \mathbb{R}$ is $L^1([0, 1])$-integrable with
Fourier coefficients $(a_0, A, B)$ whose symmetric trigonometric partial sums converge pointwise
to $f(x)$ for every $x \in S$. -/
def HasTrigFourierExpansionOn (S : Set ℝ) (f : ℝ → ℝ) (a₀ : ℝ) (A B : ℕ → ℝ) : Prop :=
  IntervalIntegrable f MeasureTheory.volume 0 1 ∧
  a₀ = ∫ t in (0 : ℝ)..1, f t ∧
  (∀ k : ℕ, 1 ≤ k → A k = 2 * ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (k : ℝ) * t)) ∧
  (∀ k : ℕ, 1 ≤ k → B k = 2 * ∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * (k : ℝ) * t)) ∧
  ∀ x ∈ S, Filter.Tendsto (fun N : ℕ ↦ trigPartialSum a₀ A B N x) Filter.atTop (nhds (f x))

theorem hasTrigFourierExpansionOn_def (S : Set ℝ) (f : ℝ → ℝ) (a₀ : ℝ) (A B : ℕ → ℝ) :
    HasTrigFourierExpansionOn S f a₀ A B ↔
      IntervalIntegrable f MeasureTheory.volume 0 1 ∧
      a₀ = ∫ t in (0 : ℝ)..1, f t ∧
      (∀ k : ℕ, 1 ≤ k → A k = 2 * ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (k : ℝ) * t)) ∧
      (∀ k : ℕ, 1 ≤ k → B k = 2 * ∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * (k : ℝ) * t)) ∧
      ∀ x ∈ S, Filter.Tendsto (fun N : ℕ ↦ trigPartialSum a₀ A B N x) Filter.atTop (nhds (f x)) :=
  Iff.rfl

@[simp]
theorem hasTrigFourierExpansionOn_iff (S : Set ℝ) (f : ℝ → ℝ) (a₀ : ℝ) (A B : ℕ → ℝ) :
    HasTrigFourierExpansionOn S f a₀ A B ↔
      IntervalIntegrable f MeasureTheory.volume 0 1 ∧
      a₀ = ∫ t in (0 : ℝ)..1, f t ∧
      (∀ k : ℕ, 1 ≤ k → A k = 2 * ∫ t in (0 : ℝ)..1, f t * Real.cos (2 * Real.pi * (k : ℝ) * t)) ∧
      (∀ k : ℕ, 1 ≤ k → B k = 2 * ∫ t in (0 : ℝ)..1, f t * Real.sin (2 * Real.pi * (k : ℝ) * t)) ∧
      ∀ x ∈ S, Filter.Tendsto (fun N : ℕ ↦ trigPartialSum a₀ A B N x) Filter.atTop (nhds (f x)) :=
  Iff.rfl

/-- Reindexing identity from `Finset.Icc 1 N` to `Finset.range N`. -/
theorem sum_Icc_one_eq_sum_range {α : Type*} [AddCommMonoid α] (F : ℕ → α) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, F k = ∑ k ∈ Finset.range N, F (k + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 N), Finset.sum_range_succ, ih]

/-- Unit-interval integral of $\cos(2\pi m t)$ for $m \in \mathbb{Z}$. -/
theorem integral_cos_two_pi_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.cos (2 * Real.pi * (m : ℝ) * t) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · subst hm; simp
  · set ω : ℝ := 2 * Real.pi * (m : ℝ)
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
      intro t
      exact (((Real.hasDerivAt_sin (ω * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul ω)).div_const ω).congr_deriv
        (by field_simp [hω])
    have heq : (fun t : ℝ ↦ Real.cos (2 * Real.pi * (m : ℝ) * t)) = fun t : ℝ ↦ Real.cos (ω * t) :=
      funext fun t ↦ by dsimp [ω]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have h1 : Real.sin (ω * 1) = 0 := by
      rw [show ω * 1 = ((2 * m : ℤ) : ℝ) * Real.pi by dsimp [ω]; push_cast; ring]
      exact Real.sin_int_mul_pi (2 * m)
    rw [mul_one] at h1
    simp [h1]

/-- Unit-interval integral of $\sin(2\pi m t)$ for $m \in \mathbb{Z}$. -/
theorem integral_sin_two_pi_int (m : ℤ) :
    ∫ t in (0 : ℝ)..1, Real.sin (2 * Real.pi * (m : ℝ) * t) = 0 := by
  by_cases hm : m = 0
  · subst hm; simp
  · set ω : ℝ := 2 * Real.pi * (m : ℝ)
    have hω : ω ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) (Int.cast_ne_zero.mpr hm)
    have hd : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ -Real.cos (ω * s) / ω) (Real.sin (ω * t)) t := by
      intro t
      exact (((Real.hasDerivAt_cos (ω * t)).comp t
        (by simpa using (hasDerivAt_id' t).const_mul ω)).neg.div_const ω).congr_deriv
        (by field_simp [hω])
    have heq : (fun t : ℝ ↦ Real.sin (2 * Real.pi * (m : ℝ) * t)) = fun t : ℝ ↦ Real.sin (ω * t) :=
      funext fun t ↦ by dsimp [ω]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have h1 : Real.cos (ω * 1) = 1 := by
      rw [show ω * 1 = 0 + (m : ℝ) * (2 * Real.pi) by dsimp [ω]; ring,
        Real.cos_add_int_mul_two_pi, Real.cos_zero]
    rw [mul_one] at h1
    simp [h1]

private lemma two_mul_integral_cos_mul_cos {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    2 * (∫ t in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * (j : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      if j = k then 1 else 0 := by
  have hprod : (fun t : ℝ ↦
      Real.cos (2 * Real.pi * (j : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      fun t : ℝ ↦ (Real.cos (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) +
        Real.cos (2 * Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have hsub : 2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (j : ℝ) * t - 2 * Real.pi * (k : ℝ) * t := by push_cast; ring
    have hadd : 2 * Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (j : ℝ) * t + 2 * Real.pi * (k : ℝ) * t := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  rw [hprod, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_cos_two_pi_int, integral_cos_two_pi_int]
  have hadd_ne : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hsub_eq : ((j : ℤ) - (k : ℤ) = 0) ↔ j = k := by omega
  simp only [hadd_ne, ↓reduceIte, hsub_eq, add_zero]
  split_ifs <;> norm_num

private lemma two_mul_integral_sin_mul_sin {j k : ℕ} (hj : 1 ≤ j) (hk : 1 ≤ k) :
    2 * (∫ t in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * (j : ℝ) * t) * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
      if j = k then 1 else 0 := by
  have hprod : (fun t : ℝ ↦
      Real.sin (2 * Real.pi * (j : ℝ) * t) * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
      fun t : ℝ ↦ (Real.cos (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t) -
        Real.cos (2 * Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have hsub : 2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (j : ℝ) * t - 2 * Real.pi * (k : ℝ) * t := by push_cast; ring
    have hadd : 2 * Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (j : ℝ) * t + 2 * Real.pi * (k : ℝ) * t := by push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]; ring
  rw [hprod, intervalIntegral.integral_div,
    intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_cos_two_pi_int, integral_cos_two_pi_int]
  have hadd_ne : (j : ℤ) + (k : ℤ) ≠ 0 := by omega
  have hsub_eq : ((j : ℤ) - (k : ℤ) = 0) ↔ j = k := by omega
  simp only [hadd_ne, ↓reduceIte, hsub_eq, sub_zero]
  split_ifs <;> norm_num

private lemma integral_sin_mul_cos (j k : ℕ) :
    ∫ t in (0 : ℝ)..1,
      Real.sin (2 * Real.pi * (j : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t) = 0 := by
  have hprod : (fun t : ℝ ↦
      Real.sin (2 * Real.pi * (j : ℝ) * t) * Real.cos (2 * Real.pi * (k : ℝ) * t)) =
      fun t : ℝ ↦ (Real.sin (2 * Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t) +
        Real.sin (2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t)) / 2 := by
    ext t
    have hsub : 2 * Real.pi * (((j : ℤ) - (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (j : ℝ) * t - 2 * Real.pi * (k : ℝ) * t := by push_cast; ring
    have hadd : 2 * Real.pi * (((j : ℤ) + (k : ℤ) : ℤ) : ℝ) * t =
        2 * Real.pi * (j : ℝ) * t + 2 * Real.pi * (k : ℝ) * t := by push_cast; ring
    rw [hsub, hadd, Real.sin_sub, Real.sin_add]; ring
  rw [hprod, intervalIntegral.integral_div,
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) 0 1)
      (Continuous.intervalIntegrable (by fun_prop) 0 1),
    integral_sin_two_pi_int, integral_sin_two_pi_int]
  simp

private lemma integral_cos_mul_sin (j k : ℕ) :
    ∫ t in (0 : ℝ)..1,
      Real.cos (2 * Real.pi * (j : ℝ) * t) * Real.sin (2 * Real.pi * (k : ℝ) * t) = 0 := by
  have hcomm : (fun t : ℝ ↦
      Real.cos (2 * Real.pi * (j : ℝ) * t) * Real.sin (2 * Real.pi * (k : ℝ) * t)) =
      fun t : ℝ ↦ Real.sin (2 * Real.pi * (k : ℝ) * t) * Real.cos (2 * Real.pi * (j : ℝ) * t) :=
    funext fun t ↦ mul_comm _ _
  rw [hcomm, integral_sin_mul_cos]

/-- Constructor for `HasTrigFourierExpansionOn`: any function defined by an absolutely summable
trigonometric series $\sum_{k \ge 1} (\lvert A_k\rvert + \lvert B_k\rvert) < \infty$ is
continuous, $L^1([0, 1])$-integrable, and has $(a_0, A, B)$ as its exact Fourier coefficients. -/
theorem hasTrigFourierExpansionOn_of_summable (S : Set ℝ) {f : ℝ → ℝ} {a₀ : ℝ} {A B : ℕ → ℝ}
    (hsum : Summable (fun k : ℕ ↦ |A (k + 1)| + |B (k + 1)|))
    (hf : ∀ x : ℝ, f x = a₀ + ∑' k : ℕ,
      (A (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) +
       B (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x))) :
    HasTrigFourierExpansionOn S f a₀ A B := by
  let g : ℕ → ℝ → ℝ := fun k x ↦
    A (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) +
    B (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)
  have hg_bound : ∀ k : ℕ, ∀ x : ℝ, ‖g k x‖ ≤ |A (k + 1)| + |B (k + 1)| := by
    intro k x
    rw [Real.norm_eq_abs]
    calc |A (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) +
          B (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)|
        ≤ |A (k + 1) * Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)| +
          |B (k + 1) * Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)| := abs_add_le _ _
      _ = |A (k + 1)| * |Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)| +
          |B (k + 1)| * |Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x)| := by
          rw [abs_mul, abs_mul]
      _ ≤ |A (k + 1)| * 1 + |B (k + 1)| * 1 := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact Real.abs_sin_le_one _
      _ = |A (k + 1)| + |B (k + 1)| := by ring
  have hg_sum : ∀ x : ℝ, Summable (fun k : ℕ ↦ g k x) :=
    fun x ↦ Summable.of_norm_bounded hsum (fun k ↦ hg_bound k x)
  have hcont_sum : Continuous (fun x : ℝ ↦ ∑' k : ℕ, g k x) :=
    continuous_tsum (fun k ↦ by dsimp [g]; fun_prop) hsum hg_bound
  have hf_cont : Continuous f := by
    rw [funext hf]
    exact continuous_const.add hcont_sum
  have hint_f : IntervalIntegrable f volume 0 1 := hf_cont.intervalIntegrable 0 1
  have hint_sum : IntervalIntegrable (fun x : ℝ ↦ ∑' k : ℕ, g k x) volume 0 1 :=
    hcont_sum.intervalIntegrable 0 1
  have hhasSum_int : ∀ (w : ℝ → ℝ), Continuous w → (∀ t : ℝ, |w t| ≤ 1) →
      HasSum (fun k : ℕ ↦ ∫ t in (0 : ℝ)..1, g k t * w t)
        (∫ t in (0 : ℝ)..1, (∑' k : ℕ, g k t) * w t) := by
    intro w hw_cont hw_le
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun k _ ↦ |A (k + 1)| + |B (k + 1)|)
      (fun k ↦ (Continuous.mul (by dsimp [g]; fun_prop) hw_cont).aestronglyMeasurable)
      (fun k ↦ Filter.Eventually.of_forall fun t _ ↦ ?_)
      (Filter.Eventually.of_forall fun _ _ ↦ hsum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun t _ ↦ ((hg_sum t).hasSum.mul_right (w t)))
    rw [norm_mul, Real.norm_eq_abs]
    calc ‖g k t‖ * |w t| ≤ (|A (k + 1)| + |B (k + 1)|) * 1 :=
          mul_le_mul (hg_bound k t) (hw_le t) (abs_nonneg _) (by positivity)
      _ = |A (k + 1)| + |B (k + 1)| := mul_one _
  refine ⟨hint_f, ?_, ?_, ?_, ?_⟩
  · have hf_int : ∫ t in (0 : ℝ)..1, f t = a₀ + ∫ t in (0 : ℝ)..1, ∑' k : ℕ, g k t := by
      rw [funext hf, intervalIntegral.integral_add intervalIntegrable_const hint_sum,
        intervalIntegral.integral_const, smul_eq_mul]
      ring
    have h0 := hhasSum_int (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)
    simp only [mul_one] at h0
    have hterm0 : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, g k t = 0 := by
      intro k
      dsimp [g]
      rw [intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by fun_prop) 0 1)
        (Continuous.intervalIntegrable (by fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hc := integral_cos_two_pi_int ((k + 1 : ℕ) : ℤ)
      have hs := integral_sin_two_pi_int ((k + 1 : ℕ) : ℤ)
      simp only [Int.cast_natCast, Nat.cast_eq_zero, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte] at hc hs
      rw [hc, hs]; ring
    simp only [hterm0] at h0
    rw [hf_int, h0.tsum_eq.symm, tsum_zero, add_zero]
  · intro m hm
    let w : ℝ → ℝ := fun t ↦ Real.cos (2 * Real.pi * (m : ℝ) * t)
    have hw_cont : Continuous w := by dsimp [w]; fun_prop
    have hf_int : ∫ t in (0 : ℝ)..1, f t * w t =
        a₀ * (∫ t in (0 : ℝ)..1, w t) + ∫ t in (0 : ℝ)..1, (∑' k : ℕ, g k t) * w t := by
      have hfw : (fun t : ℝ ↦ f t * w t) = fun t : ℝ ↦ a₀ * w t + (∑' k : ℕ, g k t) * w t :=
        funext fun t ↦ by rw [hf t, add_mul]
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ a₀ * w t) volume 0 1 :=
        (continuous_const.mul hw_cont).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (∑' k : ℕ, g k t) * w t) volume 0 1 :=
        (hcont_sum.mul hw_cont).intervalIntegrable 0 1
      rw [hfw, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have hw0 : ∫ t in (0 : ℝ)..1, w t = 0 := by
      dsimp [w]
      have hc := integral_cos_two_pi_int (m : ℤ)
      have hm0 : (m : ℤ) ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ (hm0 h).elim] at hc
      simpa using hc
    have hsum_m := hhasSum_int w hw_cont (fun t ↦ Real.abs_cos_le_one _)
    have hterm_m : ∀ k : ℕ, 2 * (∫ t in (0 : ℝ)..1, g k t * w t) =
        if k + 1 = m then A m else 0 := by
      intro k
      have hexp : (fun t : ℝ ↦ g k t * w t) = fun t : ℝ ↦
          A (k + 1) * (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * w t) +
          B (k + 1) * (Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * w t) :=
        funext fun t ↦ by dsimp [g]; ring
      rw [hexp, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp [w]; fun_prop) 0 1)
        (Continuous.intervalIntegrable (by dsimp [w]; fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hcc := two_mul_integral_cos_mul_cos (Nat.le_add_left 1 k) hm
      have hsc := integral_sin_mul_cos (k + 1) m
      dsimp [w]
      rw [hsc, mul_zero, add_zero, show 2 * (A (k + 1) * ∫ t in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * Real.cos (2 * Real.pi * (m : ℝ) * t)) =
        A (k + 1) * (2 * ∫ t in (0 : ℝ)..1,
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * Real.cos (2 * Real.pi * (m : ℝ) * t)) by
        ring, hcc]
      split_ifs with hkm
      · subst hkm; ring
      · ring
    have h2 := hsum_m.mul_left 2
    simp only [hterm_m] at h2
    have hsingle : HasSum (fun k : ℕ ↦ if k + 1 = m then A m else 0) (A m) := by
      have heq : (fun k : ℕ ↦ if k + 1 = m then A m else 0) =
          fun k : ℕ ↦ if k = m - 1 then A m else 0 :=
        funext fun k ↦ by
          have hk : (k + 1 = m) ↔ (k = m - 1) := by omega
          simp [hk]
      rw [heq]
      exact hasSum_ite_eq (m - 1) (A m)
    rw [hf_int, hw0, mul_zero, zero_add]
    exact hsingle.unique h2
  · intro m hm
    let w : ℝ → ℝ := fun t ↦ Real.sin (2 * Real.pi * (m : ℝ) * t)
    have hw_cont : Continuous w := by dsimp [w]; fun_prop
    have hf_int : ∫ t in (0 : ℝ)..1, f t * w t =
        a₀ * (∫ t in (0 : ℝ)..1, w t) + ∫ t in (0 : ℝ)..1, (∑' k : ℕ, g k t) * w t := by
      have hfw : (fun t : ℝ ↦ f t * w t) = fun t : ℝ ↦ a₀ * w t + (∑' k : ℕ, g k t) * w t :=
        funext fun t ↦ by rw [hf t, add_mul]
      have hint1 : IntervalIntegrable (fun t : ℝ ↦ a₀ * w t) volume 0 1 :=
        (continuous_const.mul hw_cont).intervalIntegrable 0 1
      have hint2 : IntervalIntegrable (fun t : ℝ ↦ (∑' k : ℕ, g k t) * w t) volume 0 1 :=
        (hcont_sum.mul hw_cont).intervalIntegrable 0 1
      rw [hfw, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_const_mul]
    have hw0 : ∫ t in (0 : ℝ)..1, w t = 0 := by
      dsimp [w]
      simpa using integral_sin_two_pi_int (m : ℤ)
    have hsum_m := hhasSum_int w hw_cont (fun t ↦ Real.abs_sin_le_one _)
    have hterm_m : ∀ k : ℕ, 2 * (∫ t in (0 : ℝ)..1, g k t * w t) =
        if k + 1 = m then B m else 0 := by
      intro k
      have hexp : (fun t : ℝ ↦ g k t * w t) = fun t : ℝ ↦
          A (k + 1) * (Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * w t) +
          B (k + 1) * (Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * w t) :=
        funext fun t ↦ by dsimp [g]; ring
      rw [hexp, intervalIntegral.integral_add
        (Continuous.intervalIntegrable (by dsimp [w]; fun_prop) 0 1)
        (Continuous.intervalIntegrable (by dsimp [w]; fun_prop) 0 1),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      have hss := two_mul_integral_sin_mul_sin (Nat.le_add_left 1 k) hm
      have hcs := integral_cos_mul_sin (k + 1) m
      dsimp [w]
      rw [hcs, mul_zero, zero_add, show 2 * (B (k + 1) * ∫ t in (0 : ℝ)..1,
        Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * Real.sin (2 * Real.pi * (m : ℝ) * t)) =
        B (k + 1) * (2 * ∫ t in (0 : ℝ)..1,
        Real.sin (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * t) * Real.sin (2 * Real.pi * (m : ℝ) * t)) by
        ring, hss]
      split_ifs with hkm
      · subst hkm; ring
      · ring
    have h2 := hsum_m.mul_left 2
    simp only [hterm_m] at h2
    have hsingle : HasSum (fun k : ℕ ↦ if k + 1 = m then B m else 0) (B m) := by
      have heq : (fun k : ℕ ↦ if k + 1 = m then B m else 0) =
          fun k : ℕ ↦ if k = m - 1 then B m else 0 :=
        funext fun k ↦ by
          have hk : (k + 1 = m) ↔ (k = m - 1) := by omega
          simp [hk]
      rw [heq]
      exact hasSum_ite_eq (m - 1) (B m)
    rw [hf_int, hw0, mul_zero, zero_add]
    exact hsingle.unique h2
  · intro x _
    rw [hf x]
    have hconv := (hg_sum x).hasSum.tendsto_sum_nat
    have hadd := (tendsto_const_nhds (x := a₀)).add hconv
    refine hadd.congr fun N ↦ ?_
    rw [trigPartialSum_apply, sum_Icc_one_eq_sum_range]

end Papers.arxiv_2303_14492
