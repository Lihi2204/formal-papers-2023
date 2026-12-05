module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Chen, C. Deng, M. H. Duong, T. A. Han,
   "On the number of equilibria of the replicator-mutator dynamics for noisy social dilemmas",
   arXiv:2303.16558 (v1), https://arxiv.org/abs/2303.16558. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Gaussian Tail Probabilities and Error-Function Helpers

This module provides Gaussian law tail and interval probability formulas in terms of
`TauCeti.Real.erf`, null-singleton invariance under finite symmetric differences, complement and
disjoint-union rules, calculus and asymptotic properties of `z ↦ 1 / 2 - 1 / 2 * erf z`, and
alternating Taylor-series numerical enclosures at benchmark points.

## Main declarations

* `Papers.«arxiv-2303.16558».probReal_gt_of_hasLaw_gaussianReal` and
  `Papers.«arxiv-2303.16558».probReal_ge_of_hasLaw_gaussianReal` — upper-tail probabilities
  `P.real {ω | a < X ω}` and `P.real {ω | a ≤ X ω}` equal to
  `1 / 2 - 1 / 2 * erf ((a - m) / (s * √2))` for `X ∼ N(m, s^2)`.
* `Papers.«arxiv-2303.16558».probReal_lt_of_hasLaw_gaussianReal` and
  `Papers.«arxiv-2303.16558».probReal_le_of_hasLaw_gaussianReal` — lower-tail probabilities
  `P.real {ω | X ω < b}` and `P.real {ω | X ω ≤ b}` equal to
  `1 / 2 + 1 / 2 * erf ((b - m) / (s * √2))`.
* `Papers.«arxiv-2303.16558».probReal_mem_Ioo_of_hasLaw_gaussianReal` — open-interval probability
  for `a ≤ b`.
* `Papers.«arxiv-2303.16558».probReal_congr_set_of_hasLaw_gaussianReal` — invariance of Gaussian
  event probabilities under finite set differences.
* `Papers.«arxiv-2303.16558».probReal_compl_of_hasLaw_gaussianReal` and
  `Papers.«arxiv-2303.16558».probReal_union_disjoint_of_hasLaw_gaussianReal` — complement and
  disjoint-union probability identities for measurable real events.
* `Papers.«arxiv-2303.16558».halfSubHalfErf` — the normalized upper-tail profile
  `z ↦ 1 / 2 - 1 / 2 * erf z`, with its reflection identity `halfSubHalfErf_neg`, derivative,
  chain rule, strict antitonicity, limits at `±∞`, half-value comparison bounds, and 3- and
  4-decimal Taylor enclosures at `±(1 / 2) / √2`, `-1 / √2`, and `-2 / √2`.

## Source correspondence

* Section 3.2 (Eq. (12) and Lemma 1) and Section 3.3 of Chen, Deng, Duong, and Han
  (`arXiv:2303.16558v1`): Gaussian tail and interval formulas for equilibrium probabilities `p₂`
  and `p₃` when `T ∼ N(T₀, σ²)`, null-set invariance at discriminant roots, derivative with
  respect to the mutation rate `q`, and small-mutation limits as `q → 0`.
* Section 4.1 (Eq. (22) and Lemma 2) and Section 4.2 of Chen, Deng, Duong, and Han
  (`arXiv:2303.16558v1`): Gaussian tail and interval formulas, monotonicity bounds, and benchmark
  numerical enclosures when `S ∼ N(S₀, η²)`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory
open scoped Topology NNReal

namespace Papers.arxiv_2303_16558

private lemma sqrt_two_mul_sq {s : ℝ} (hs : 0 < s) :
    Real.sqrt (2 * s ^ 2) = s * Real.sqrt 2 := by
  rw [mul_comm 2 (s ^ 2), Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]

/-! ### Gaussian law tail and interval probability formulas -/

/-- The upper-tail probability `P(a < X)` for a real Gaussian random variable `X ∼ N(m, s^2)`
with `s > 0`, expressed in terms of `TauCeti.Real.erf`. -/
theorem probReal_gt_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    (a : ℝ) :
    P.real {ω | a < X ω} = 1 / 2 - 1 / 2 * TauCeti.Real.erf ((a - m) / (s * Real.sqrt 2)) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hX' : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) P := hX
  have hv : v ≠ 0 := fun h => (sq_pos_of_pos hs).ne' (congrArg NNReal.toReal h)
  rw [hX'.measureReal_eq (p := fun y : ℝ => a < y) measurableSet_Ioi]
  change (ProbabilityTheory.gaussianReal m v).real (Set.Ioi a) = _
  rw [TauCeti.Probability.measureReal_Ioi_gaussianReal m hv a,
    show (v : ℝ) = s ^ 2 from rfl, sqrt_two_mul_sq hs, TauCeti.Real.erfc_def]
  ring

/-- The lower-tail probability `P(X < b)` for a real Gaussian random variable `X ∼ N(m, s^2)`
with `s > 0`, expressed in terms of `TauCeti.Real.erf`. -/
theorem probReal_lt_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    (b : ℝ) :
    P.real {ω | X ω < b} = 1 / 2 + 1 / 2 * TauCeti.Real.erf ((b - m) / (s * Real.sqrt 2)) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hX' : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) P := hX
  have hv : v ≠ 0 := fun h => (sq_pos_of_pos hs).ne' (congrArg NNReal.toReal h)
  have : NullSingletonClass (ProbabilityTheory.gaussianReal m v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  have hdisj : Disjoint (Set.Iio b) {b} := Set.disjoint_singleton_right.2 (lt_irrefl b)
  have hunion :
      (ProbabilityTheory.gaussianReal m v).real (Set.Iic b) =
        (ProbabilityTheory.gaussianReal m v).real (Set.Iio b) +
          (ProbabilityTheory.gaussianReal m v).real {b} := by
    rw [← Set.Iio_union_right, measureReal_union hdisj (measurableSet_singleton b)]
  have hsing : (ProbabilityTheory.gaussianReal m v).real {b} = 0 := by
    simp [Measure.real, measure_singleton]
  have hcdf :
      (ProbabilityTheory.gaussianReal m v).real (Set.Iic b) =
        (1 + TauCeti.Real.erf ((b - m) / (s * Real.sqrt 2))) / 2 := by
    rw [← ProbabilityTheory.cdf_eq_real, TauCeti.Probability.cdf_gaussianReal_eq m hv b,
      show (v : ℝ) = s ^ 2 from rfl, sqrt_two_mul_sq hs]
  rw [hX'.measureReal_eq (p := fun y : ℝ => y < b) measurableSet_Iio]
  change (ProbabilityTheory.gaussianReal m v).real (Set.Iio b) = _
  linarith

/-- The open-interval probability `P(a < X ∧ X < b)` for a real Gaussian random variable
`X ∼ N(m, s^2)` with `s > 0` and `a ≤ b`, expressed in terms of `TauCeti.Real.erf`. -/
theorem probReal_mem_Ioo_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    {a b : ℝ} (hab : a ≤ b) :
    P.real {ω | a < X ω ∧ X ω < b} =
      1 / 2 * (TauCeti.Real.erf ((b - m) / (s * Real.sqrt 2)) -
        TauCeti.Real.erf ((a - m) / (s * Real.sqrt 2))) := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hX' : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) P := hX
  have hv : v ≠ 0 := fun h => (sq_pos_of_pos hs).ne' (congrArg NNReal.toReal h)
  rw [hX'.measureReal_eq (p := fun y : ℝ => a < y ∧ y < b) measurableSet_Ioo]
  change (ProbabilityTheory.gaussianReal m v).real (Set.Ioo a b) = _
  rw [TauCeti.Probability.measureReal_gaussianReal_eq_cdf_zero_one m hv hab Subset.rfl
      Set.Ioo_subset_Icc_self,
    TauCeti.Probability.cdf_gaussianReal_zero_one,
    TauCeti.Probability.cdf_gaussianReal_zero_one]
  change (1 + TauCeti.Real.erf ((b - m) / Real.sqrt (s ^ 2) / Real.sqrt 2)) / 2 -
    (1 + TauCeti.Real.erf ((a - m) / Real.sqrt (s ^ 2) / Real.sqrt 2)) / 2 = _
  rw [div_div, div_div, Real.sqrt_sq hs.le]
  ring

/-- Two measurable real events differing by a finite set have equal probability under a Gaussian
random variable with positive variance. -/
theorem probReal_congr_set_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : (symmDiff A B).Finite) :
    P.real {ω | X ω ∈ A} = P.real {ω | X ω ∈ B} := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hX' : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) P := hX
  have hv : v ≠ 0 := fun h => (sq_pos_of_pos hs).ne' (congrArg NNReal.toReal h)
  have : NullSingletonClass (ProbabilityTheory.gaussianReal m v) :=
    ProbabilityTheory.nullSingletonClass_gaussianReal hv
  rw [hX'.measureReal_eq (p := fun y : ℝ => y ∈ A) hA,
    hX'.measureReal_eq (p := fun y : ℝ => y ∈ B) hB]
  refine measureReal_congr (ae_eq_set.2 ⟨?_, ?_⟩)
  · refine measure_mono_null ?_ (hAB.measure_zero _)
    rw [Set.symmDiff_def]
    exact Set.subset_union_left
  · refine measure_mono_null ?_ (hAB.measure_zero _)
    rw [Set.symmDiff_def]
    exact Set.subset_union_right

/-- The closed upper-tail probability `P(a ≤ X)` for a real Gaussian random variable
`X ∼ N(m, s^2)` with `s > 0`, expressed in terms of `TauCeti.Real.erf`. -/
theorem probReal_ge_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    (a : ℝ) :
    P.real {ω | a ≤ X ω} = 1 / 2 - 1 / 2 * TauCeti.Real.erf ((a - m) / (s * Real.sqrt 2)) := by
  have hfin : (symmDiff (Set.Ici a) (Set.Ioi a)).Finite := by
    refine (Set.finite_singleton a).subset fun x hx => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_antisymm (not_lt.1 h2) h1
    · exact absurd h1.le h2
  rw [← probReal_gt_of_hasLaw_gaussianReal hs hX a]
  exact probReal_congr_set_of_hasLaw_gaussianReal hs hX measurableSet_Ici measurableSet_Ioi hfin

/-- The closed lower-tail probability `P(X ≤ b)` for a real Gaussian random variable
`X ∼ N(m, s^2)` with `s > 0`, expressed in terms of `TauCeti.Real.erf`. -/
theorem probReal_le_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ} (hs : 0 < s)
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    (b : ℝ) :
    P.real {ω | X ω ≤ b} = 1 / 2 + 1 / 2 * TauCeti.Real.erf ((b - m) / (s * Real.sqrt 2)) := by
  have hfin : (symmDiff (Set.Iic b) (Set.Iio b)).Finite := by
    refine (Set.finite_singleton b).subset fun x hx => ?_
    rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact le_antisymm h1 (not_lt.1 h2)
    · exact absurd h1.le h2
  rw [← probReal_lt_of_hasLaw_gaussianReal hs hX b]
  exact probReal_congr_set_of_hasLaw_gaussianReal hs hX measurableSet_Iic measurableSet_Iio hfin

/-- Complement rule for the probability of a measurable real event under a Gaussian random
variable. -/
theorem probReal_compl_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {m s : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    {A : Set ℝ} (hA : MeasurableSet A) :
    P.real {ω | X ω ∉ A} = 1 - P.real {ω | X ω ∈ A} := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hX' : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) P := hX
  have : IsProbabilityMeasure P := hX'.isProbabilityMeasure
  exact probReal_compl_eq_one_sub₀ (hX'.aemeasurable.nullMeasurable hA)

/-- Finite additivity of the probability of disjoint measurable real events under a Gaussian random
variable. -/
theorem probReal_union_disjoint_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {m s : ℝ}
    (hX : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m ⟨s ^ 2, sq_nonneg s⟩) P)
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : Disjoint A B) :
    P.real {ω | X ω ∈ A ∪ B} = P.real {ω | X ω ∈ A} + P.real {ω | X ω ∈ B} := by
  let v : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩
  have hX' : ProbabilityTheory.HasLaw X (ProbabilityTheory.gaussianReal m v) P := hX
  rw [hX'.measureReal_eq (p := fun y : ℝ => y ∈ A ∪ B) (hA.union hB),
    hX'.measureReal_eq (p := fun y : ℝ => y ∈ A) hA,
    hX'.measureReal_eq (p := fun y : ℝ => y ∈ B) hB]
  exact measureReal_union hAB hB

/-! ### Calculus and asymptotic properties of `1 / 2 - 1 / 2 * erf z` -/

/-- The normalized upper-tail error-function profile `z ↦ 1 / 2 - 1 / 2 * erf z`. -/
def halfSubHalfErf (z : ℝ) : ℝ :=
  1 / 2 - 1 / 2 * TauCeti.Real.erf z

/-- Unfolding lemma for `halfSubHalfErf`. -/
theorem halfSubHalfErf_def (z : ℝ) :
    halfSubHalfErf z = 1 / 2 - 1 / 2 * TauCeti.Real.erf z := by
  rfl

/-- Reflection identity `halfSubHalfErf (-x) = 1 - halfSubHalfErf x`. -/
theorem halfSubHalfErf_neg (x : ℝ) :
    halfSubHalfErf (-x) = 1 - halfSubHalfErf x := by
  rw [halfSubHalfErf_def, halfSubHalfErf_def, TauCeti.Real.erf_neg]
  ring

/-- Derivative of `halfSubHalfErf`: `(d/dz)(1 / 2 - 1 / 2 * erf z) = -(1 / √π * exp (-z ^ 2))`. -/
theorem hasDerivAt_halfSubHalfErf (z : ℝ) :
    HasDerivAt halfSubHalfErf (-(1 / Real.sqrt Real.pi * Real.exp (-z ^ 2))) z := by
  rw [show halfSubHalfErf = fun x => 1 / 2 - 1 / 2 * TauCeti.Real.erf x from
    funext halfSubHalfErf_def]
  convert ((TauCeti.Real.hasDerivAt_erf z).const_mul (1 / 2 : ℝ)).const_sub (1 / 2 : ℝ) using 1
  ring

/-- Chain rule for `halfSubHalfErf` composed with a differentiable real function. -/
theorem hasDerivAt_halfSubHalfErf_comp {f : ℝ → ℝ} {f' q : ℝ} (hf : HasDerivAt f f' q) :
    HasDerivAt (fun t ↦ halfSubHalfErf (f t))
      (-(1 / Real.sqrt Real.pi * Real.exp (-(f q) ^ 2)) * f') q :=
  (hasDerivAt_halfSubHalfErf (f q)).comp q hf

/-- `halfSubHalfErf` is strictly decreasing on `ℝ`. -/
theorem strictAnti_halfSubHalfErf : StrictAnti halfSubHalfErf := fun _ _ hab => by
  rw [halfSubHalfErf_def, halfSubHalfErf_def]
  linarith [TauCeti.Real.strictMono_erf hab]

/-- `halfSubHalfErf z` tends to `0` as `z → +∞`. -/
theorem tendsto_halfSubHalfErf_atTop : Tendsto halfSubHalfErf atTop (𝓝 0) := by
  have h : Tendsto (fun z => 1 / 2 - 1 / 2 * TauCeti.Real.erf z) atTop (𝓝 (1 / 2 - 1 / 2 * 1)) :=
    tendsto_const_nhds.sub (TauCeti.Real.tendsto_erf_atTop.const_mul (1 / 2 : ℝ))
  norm_num at h
  exact h.congr fun z => (halfSubHalfErf_def z).symm

/-- `halfSubHalfErf z` tends to `1` as `z → -∞`. -/
theorem tendsto_halfSubHalfErf_atBot : Tendsto halfSubHalfErf atBot (𝓝 1) := by
  have h :
      Tendsto (fun z => 1 / 2 - 1 / 2 * TauCeti.Real.erf z) atBot (𝓝 (1 / 2 - 1 / 2 * (-1))) :=
    tendsto_const_nhds.sub (TauCeti.Real.tendsto_erf_atBot.const_mul (1 / 2 : ℝ))
  norm_num at h
  exact h.congr fun z => (halfSubHalfErf_def z).symm

/-- `halfSubHalfErf z` exceeds `1 / 2` for negative `z`. -/
theorem halfSubHalfErf_gt_half_of_neg {z : ℝ} (hz : z < 0) : 1 / 2 < halfSubHalfErf z := by
  rw [← neg_neg z, halfSubHalfErf_def, TauCeti.Real.erf_neg]
  linarith [TauCeti.Real.erf_pos (neg_pos.2 hz)]

/-- `halfSubHalfErf z` is strictly less than `1 / 2` for positive `z`. -/
theorem halfSubHalfErf_lt_half_of_pos {z : ℝ} (hz : 0 < z) : halfSubHalfErf z < 1 / 2 := by
  rw [halfSubHalfErf_def]
  linarith [TauCeti.Real.erf_pos hz]

/-! ### Alternating Taylor-series enclosures for `halfSubHalfErf` -/

private def expNegTaylor (n : ℕ) (u : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u ^ k / (Nat.factorial k : ℝ)

private theorem expNegTaylor_def (n : ℕ) (u : ℝ) :
    expNegTaylor n u = ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * u ^ k / (Nat.factorial k : ℝ) := by
  rfl

private theorem expNegTaylor_zero_arg : ∀ n : ℕ, expNegTaylor (n + 1) 0 = 1
  | 0 => by simp [expNegTaylor_def]
  | n + 1 => by
      rw [expNegTaylor_def, Finset.sum_range_succ, ← expNegTaylor_def, expNegTaylor_zero_arg n]
      simp

private theorem hasDerivAt_expNegTaylor : ∀ (n : ℕ) (u : ℝ),
    HasDerivAt (expNegTaylor (n + 1)) (-expNegTaylor n u) u
  | 0, u => by
      rw [show expNegTaylor 1 = fun _ : ℝ => (1 : ℝ) from
          funext fun _ => by simp [expNegTaylor_def], expNegTaylor_def]
      simp only [Finset.range_zero, Finset.sum_empty, neg_zero]
      exact hasDerivAt_const u (1 : ℝ)
  | n + 1, u => by
      have ih := hasDerivAt_expNegTaylor n u
      have hterm : HasDerivAt
          (fun x : ℝ => (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ))
          (-((-1 : ℝ) ^ n * u ^ n / (Nat.factorial n : ℝ))) u := by
        have hpow : HasDerivAt (fun x : ℝ => x ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * u ^ n) u := by
          simpa using hasDerivAt_pow (n + 1) u
        convert (hpow.const_mul ((-1 : ℝ) ^ (n + 1))).div_const
          (Nat.factorial (n + 1) : ℝ) using 1
        have hfac : (Nat.factorial (n + 1) : ℝ) = (n + 1 : ℕ) * (Nat.factorial n : ℝ) := by
          exact_mod_cast Nat.factorial_succ n
        have hne1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero n)
        have hne2 : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
        rw [hfac, pow_succ]; field_simp
      rw [show expNegTaylor (n + 2) = fun x : ℝ => expNegTaylor (n + 1) x +
          (-1 : ℝ) ^ (n + 1) * x ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) from
        funext fun x => by rw [expNegTaylor_def, Finset.sum_range_succ, ← expNegTaylor_def]]
      convert ih.add hterm using 1
      rw [expNegTaylor_def, Finset.sum_range_succ, ← expNegTaylor_def]; ring

private theorem expNegTaylor_remainder_nonneg : ∀ (n : ℕ) {u : ℝ}, 0 ≤ u →
    0 ≤ (-1 : ℝ) ^ n * (Real.exp (-u) - expNegTaylor n u)
  | 0, u, _ => by
      simp only [pow_zero, one_mul, expNegTaylor_def, Finset.range_zero, Finset.sum_empty,
        sub_zero]
      exact (Real.exp_pos (-u)).le
  | n + 1, u, hu => by
      let f : ℝ → ℝ := fun x => (-1 : ℝ) ^ (n + 1) * (Real.exp (-x) - expNegTaylor (n + 1) x)
      have hf0 : f 0 = 0 := by simp [f, expNegTaylor_zero_arg]
      have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt f ((-1 : ℝ) ^ n * (Real.exp (-x) - expNegTaylor n x))
            (Set.Ici (0 : ℝ)) x := by
        intro x _
        have hexp : HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
          simpa using (hasDerivAt_id' x).neg.exp
        convert ((hexp.sub (hasDerivAt_expNegTaylor n x)).const_mul
          ((-1 : ℝ) ^ (n + 1))).hasDerivWithinAt using 1
        rw [pow_succ]; ring
      have hcont : Continuous f := by
        rw [show f = fun x => (-1 : ℝ) ^ (n + 1) * (Real.exp (-x) -
            ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * x ^ k / (Nat.factorial k : ℝ)) from
          funext fun x => by simp [f, expNegTaylor_def]]
        fun_prop
      have hmono : MonotoneOn f (Set.Ici (0 : ℝ)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont.continuousOn
          (fun x hx => by
            rw [interior_Ici] at hx ⊢
            exact (hderiv x (Set.Ioi_subset_Ici_self hx)).mono Set.Ioi_subset_Ici_self)
          (fun x hx => by
            rw [interior_Ici] at hx
            exact expNegTaylor_remainder_nonneg n (Set.Ioi_subset_Ici_self hx))
      simpa [f, hf0] using hmono (by simp : (0 : ℝ) ∈ Set.Ici 0) hu hu

private def erfTaylor (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n,
    (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))

private theorem erfTaylor_def (n : ℕ) (x : ℝ) :
    erfTaylor n x =
      ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) := by
  rfl

private theorem hasDerivAt_erfTaylor (n : ℕ) (t : ℝ) :
    HasDerivAt (erfTaylor n) (expNegTaylor n (t ^ 2)) t := by
  rw [expNegTaylor_def, show erfTaylor n = fun x : ℝ => ∑ k ∈ Finset.range n,
      (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) from
    funext (erfTaylor_def n)]
  refine HasDerivAt.fun_sum fun k _ => ?_
  have hpow : HasDerivAt (fun x : ℝ => x ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * t ^ (2 * k)) t := by simpa using hasDerivAt_pow (2 * k + 1) t
  convert (hpow.const_mul ((-1 : ℝ) ^ k)).div_const
    (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ)) using 1
  have hne1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero _)
  have hne2 : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k)
  rw [pow_mul]; field_simp

private theorem integral_rexp_neg_sq_bounds (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    erfTaylor (2 * m) x ≤ ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ∧
      ∫ t in (0 : ℝ)..x, Real.exp (-t ^ 2) ≤ erfTaylor (2 * m + 1) x := by
  have hcont_poly : ∀ n : ℕ, Continuous (fun t : ℝ => expNegTaylor n (t ^ 2)) := fun n => by
    rw [show (fun t : ℝ => expNegTaylor n (t ^ 2)) = fun t : ℝ => ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ k * (t ^ 2) ^ k / (Nat.factorial k : ℝ) from
      funext fun t => expNegTaylor_def n (t ^ 2)]
    fun_prop
  have hint_eq : ∀ n : ℕ, ∫ t in (0 : ℝ)..x, expNegTaylor n (t ^ 2) = erfTaylor n x := fun n => by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hasDerivAt_erfTaylor n t) ((hcont_poly n).intervalIntegrable 0 x)
    have h0 : erfTaylor n 0 = 0 := by simp [erfTaylor_def]
    simpa [h0] using h
  have hint_exp : IntervalIntegrable (fun t : ℝ => Real.exp (-t ^ 2)) MeasureTheory.volume 0 x :=
    (by fun_prop : Continuous fun t : ℝ => Real.exp (-t ^ 2)).intervalIntegrable 0 x
  refine ⟨?_, ?_⟩
  · rw [← hint_eq (2 * m)]
    refine intervalIntegral.integral_mono_on hx ((hcont_poly (2 * m)).intervalIntegrable 0 x)
      hint_exp fun t _ => ?_
    have hrem := expNegTaylor_remainder_nonneg (2 * m) (sq_nonneg t)
    rw [pow_mul, neg_one_sq, one_pow, one_mul, sub_nonneg] at hrem; exact hrem
  · rw [← hint_eq (2 * m + 1)]
    refine intervalIntegral.integral_mono_on hx hint_exp
      ((hcont_poly (2 * m + 1)).intervalIntegrable 0 x) fun t _ => ?_
    have hrem := expNegTaylor_remainder_nonneg (2 * m + 1) (sq_nonneg t)
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul] at hrem; linarith

private theorem sqrt_two_pi_bounds :
    (25066 : ℝ) / 10000 < Real.sqrt (2 * Real.pi) ∧
      Real.sqrt (2 * Real.pi) < (25067 : ℝ) / 10000 :=
  ⟨(Real.lt_sqrt (by norm_num)).2 (by have := Real.pi_gt_d6; norm_num at this ⊢; linarith),
    (Real.sqrt_lt' (by norm_num)).2 (by have := Real.pi_lt_d6; norm_num at this ⊢; linarith)⟩

private def erfSeriesTerm (r : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (r ^ 2 / 2) ^ k / (((2 * k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))

private theorem erfTaylor_div_sqrt_two (n : ℕ) (r : ℝ) :
    erfTaylor n (r / Real.sqrt 2) =
      (r / Real.sqrt 2) * ∑ k ∈ Finset.range n, erfSeriesTerm r k := by
  rw [erfTaylor_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [erfSeriesTerm, show (r / Real.sqrt 2) ^ (2 * k + 1) = (r / Real.sqrt 2) * (r ^ 2 / 2) ^ k by
    rw [pow_succ', pow_mul, div_pow, Real.sq_sqrt zero_le_two]]
  ring

private theorem halfSubHalfErf_div_sqrt_two_bounds {r a b : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hb : 0 < b) (hlo : a ≤ ∑ k ∈ Finset.range 10, erfSeriesTerm r k)
    (hhi : ∑ k ∈ Finset.range 11, erfSeriesTerm r k ≤ b) :
    1 / 2 - r * b / (25066 / 10000) ≤ halfSubHalfErf (r / Real.sqrt 2) ∧
      halfSubHalfErf (r / Real.sqrt 2) ≤ 1 / 2 - r * a / (25067 / 10000) := by
  have hx : 0 ≤ r / Real.sqrt 2 := div_nonneg hr.le (Real.sqrt_nonneg 2)
  obtain ⟨hint_lo, hint_hi⟩ := integral_rexp_neg_sq_bounds 5 hx
  rw [show 2 * 5 + 1 = 11 by norm_num] at hint_hi
  rw [erfTaylor_div_sqrt_two 10 r] at hint_lo; rw [erfTaylor_div_sqrt_two 11 r] at hint_hi
  have hprod : 2 / Real.sqrt Real.pi * (r / Real.sqrt 2) = 2 * r / Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_mul zero_le_two]
    have hπ : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.2 Real.pi_pos
    have h2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 two_pos
    field_simp
  obtain ⟨hspi_lo, hspi_hi⟩ := sqrt_two_pi_bounds
  have h2r_pos : 0 < 2 * r := by linarith
  have hspi_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have h2pi_pos : 0 < 2 / Real.sqrt Real.pi := div_pos two_pos (Real.sqrt_pos.2 Real.pi_pos)
  have herf_lo : 2 * r * a / (25067 / 10000) ≤ TauCeti.Real.erf (r / Real.sqrt 2) := by
    calc 2 * r * a / (25067 / 10000) = 2 * r / (25067 / 10000) * a := by ring
      _ ≤ 2 * r / Real.sqrt (2 * Real.pi) * a := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left h2r_pos.le hspi_pos hspi_hi.le) ha.le
      _ ≤ 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..(r / Real.sqrt 2), Real.exp (-t ^ 2) := by
          rw [← hprod, mul_assoc]; exact mul_le_mul_of_nonneg_left
            (le_trans (mul_le_mul_of_nonneg_left hlo hx) hint_lo) h2pi_pos.le
      _ = TauCeti.Real.erf (r / Real.sqrt 2) := (TauCeti.Real.erf_def (r / Real.sqrt 2)).symm
  have herf_hi : TauCeti.Real.erf (r / Real.sqrt 2) ≤ 2 * r * b / (25066 / 10000) := by
    calc TauCeti.Real.erf (r / Real.sqrt 2)
          = 2 / Real.sqrt Real.pi * ∫ t in (0 : ℝ)..(r / Real.sqrt 2), Real.exp (-t ^ 2) :=
            TauCeti.Real.erf_def (r / Real.sqrt 2)
      _ ≤ 2 * r / Real.sqrt (2 * Real.pi) * b := by
          rw [← hprod, mul_assoc]; exact mul_le_mul_of_nonneg_left
            (le_trans hint_hi (mul_le_mul_of_nonneg_left hhi hx)) h2pi_pos.le
      _ ≤ 2 * r / (25066 / 10000) * b := mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_left h2r_pos.le (by norm_num) hspi_lo.le) hb.le
      _ = 2 * r * b / (25066 / 10000) := by ring
  rw [halfSubHalfErf_def]; constructor <;> linarith

/-- Four-decimal numerical enclosure `0.3085 < halfSubHalfErf ((1 / 2) / √2) < 0.3086`. -/
theorem halfSubHalfErf_half_div_sqrt_two_bounds_d4 :
    (3085 : ℝ) / 10000 < halfSubHalfErf ((1 / 2) / Real.sqrt 2) ∧
      halfSubHalfErf ((1 / 2) / Real.sqrt 2) < (3086 : ℝ) / 10000 := by
  have h := halfSubHalfErf_div_sqrt_two_bounds (r := 1 / 2) (a := 9598 / 10000)
    (b := 9599 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by simp [erfSeriesTerm, Finset.sum_range_succ]; norm_num)
    (by simp [erfSeriesTerm, Finset.sum_range_succ]; norm_num)
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- Three-decimal numerical enclosure `0.308 < halfSubHalfErf ((1 / 2) / √2) < 0.309`. -/
theorem halfSubHalfErf_half_div_sqrt_two_bounds :
    (308 : ℝ) / 1000 < halfSubHalfErf ((1 / 2) / Real.sqrt 2) ∧
      halfSubHalfErf ((1 / 2) / Real.sqrt 2) < (309 : ℝ) / 1000 := by
  obtain ⟨hlo, hhi⟩ := halfSubHalfErf_half_div_sqrt_two_bounds_d4
  exact ⟨by linarith, by linarith⟩

/-- Four-decimal numerical enclosure `0.6914 < halfSubHalfErf (-(1 / 2) / √2) < 0.6915`. -/
theorem halfSubHalfErf_neg_half_div_sqrt_two_bounds_d4 :
    (6914 : ℝ) / 10000 < halfSubHalfErf (-(1 / 2) / Real.sqrt 2) ∧
      halfSubHalfErf (-(1 / 2) / Real.sqrt 2) < (6915 : ℝ) / 10000 := by
  rw [show -(1 / 2 : ℝ) / Real.sqrt 2 = -((1 / 2) / Real.sqrt 2) by ring, halfSubHalfErf_neg]
  obtain ⟨hlo, hhi⟩ := halfSubHalfErf_half_div_sqrt_two_bounds_d4
  exact ⟨by linarith, by linarith⟩

/-- Three-decimal numerical enclosure `0.691 < halfSubHalfErf (-(1 / 2) / √2) < 0.692`. -/
theorem halfSubHalfErf_neg_half_div_sqrt_two_bounds :
    (691 : ℝ) / 1000 < halfSubHalfErf (-(1 / 2) / Real.sqrt 2) ∧
      halfSubHalfErf (-(1 / 2) / Real.sqrt 2) < (692 : ℝ) / 1000 := by
  obtain ⟨hlo, hhi⟩ := halfSubHalfErf_neg_half_div_sqrt_two_bounds_d4
  exact ⟨by linarith, by linarith⟩

/-- Four-decimal numerical enclosure `0.8413 < halfSubHalfErf (-1 / √2) < 0.8414`. -/
theorem halfSubHalfErf_neg_one_div_sqrt_two_bounds_d4 :
    (8413 : ℝ) / 10000 < halfSubHalfErf (-1 / Real.sqrt 2) ∧
      halfSubHalfErf (-1 / Real.sqrt 2) < (8414 : ℝ) / 10000 := by
  have h := halfSubHalfErf_div_sqrt_two_bounds (r := 1) (a := 8556 / 10000)
    (b := 8557 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by simp [erfSeriesTerm, Finset.sum_range_succ]; norm_num)
    (by simp [erfSeriesTerm, Finset.sum_range_succ]; norm_num)
  rw [show (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) by ring, halfSubHalfErf_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Three-decimal numerical enclosure `0.841 < halfSubHalfErf (-1 / √2) < 0.842`. -/
theorem halfSubHalfErf_neg_one_div_sqrt_two_bounds :
    (841 : ℝ) / 1000 < halfSubHalfErf (-1 / Real.sqrt 2) ∧
      halfSubHalfErf (-1 / Real.sqrt 2) < (842 : ℝ) / 1000 := by
  obtain ⟨hlo, hhi⟩ := halfSubHalfErf_neg_one_div_sqrt_two_bounds_d4
  exact ⟨by linarith, by linarith⟩

/-- Four-decimal numerical enclosure `0.9772 < halfSubHalfErf (-2 / √2) < 0.9773`. -/
theorem halfSubHalfErf_neg_two_div_sqrt_two_bounds_d4 :
    (9772 : ℝ) / 10000 < halfSubHalfErf (-2 / Real.sqrt 2) ∧
      halfSubHalfErf (-2 / Real.sqrt 2) < (9773 : ℝ) / 10000 := by
  have h := halfSubHalfErf_div_sqrt_two_bounds (r := 2) (a := 5981 / 10000)
    (b := 5982 / 10000) (by norm_num) (by norm_num) (by norm_num)
    (by simp [erfSeriesTerm, Finset.sum_range_succ]; norm_num)
    (by simp [erfSeriesTerm, Finset.sum_range_succ]; norm_num)
  rw [show (-2 : ℝ) / Real.sqrt 2 = -(2 / Real.sqrt 2) by ring, halfSubHalfErf_neg]
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

/-- Three-decimal numerical enclosure `0.977 < halfSubHalfErf (-2 / √2) < 0.978`. -/
theorem halfSubHalfErf_neg_two_div_sqrt_two_bounds :
    (977 : ℝ) / 1000 < halfSubHalfErf (-2 / Real.sqrt 2) ∧
      halfSubHalfErf (-2 / Real.sqrt 2) < (978 : ℝ) / 1000 := by
  obtain ⟨hlo, hhi⟩ := halfSubHalfErf_neg_two_div_sqrt_two_bounds_d4
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2303_16558
