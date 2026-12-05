module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiba Nassar, Krzysztof Podgórski, "Splinets
   1.5.0 -- Periodic Splinets", arXiv:2302.07552v1, https://arxiv.org/abs/2302.07552. Original
   paper copyright (c) 2023 Hiba Nassar and Krzysztof Podgórski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.Basic
public import PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.Smoothness
public import PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.PeriodicLp

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Knot Extensions, Periodic B-Splines, and $C^{k-1}$ Smoothness

This module formalizes Section 3.1 ("Periodic B-splines", lines 101–152)
and the spline boundary, smoothness, and regular interior subspace conventions of Section 1 (lines
20–22, 44–45) and Section 3.2 (lines 177, 186) of Hiba Nassar and Krzysztof Podgórski, *Splinets
1.5.0 -- Periodic Splinets* (`arXiv:2302.07552v1`).

All canonical periodic knot, periodic B-spline, `C^{k-1}` regularity, endpoint derivative, and
`L²([ξ₀, ξ_{n+1}])` subspace results are recalled directly from
`PaperLib.NumericalAnalysis.Approximation.PeriodicBSpline.{Basic,Smoothness}` and
`PaperLib.NumericalAnalysis.Approximation.DyadicSplinet.PeriodicLp` under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`), alongside the regular interior B-spline
linear independence and `(n + 1 - k)`-dimensional subspace results, the paper-specific spacing
identities of Equation (4), and the counterexample for the printed left extra-knot index slip.

## Main declarations

* `periodicKnots`, `periodicKnots_add_nat`, `periodicKnots_sub_nat`, `periodicKnots_eq_of_le`,
  `strictMono_periodicKnots`, `monotone_periodicKnots`: `ℤ`-periodic knot lattice of period
  `T = ξ m - ξ 0`.
* `extendedKnots`, `strictMono_extendedKnots`, `extendedKnots_interior`,
  `extendedKnots_left_extra`, `extendedKnots_right_extra`, `extendedKnots_tail_interval_eq_head`:
  `n + 2k + 2` extended knot sequence (Equation (3)).
* `extendedKnots_right_first_sub`, `extendedKnots_left_last_sub`, `extendedKnots_right_sub`,
  `extendedKnots_left_sub`, `exists_counterexample_printed_left_extra_knot_spacing`: Section 3.1
  Equation (4) spacing identities and counterexample to the printed left-spacing index slip.
* `extendedBSpline`, `extendedBSpline_eq_zBasis`, `extendedBSpline_add_nat_add_period`:
  `n + k + 1` regular B-splines on `extendedKnots` and exact period-shift invariance.
* `periodicBSpline`, `periodicBSpline_regular_eq_basis`, `periodicBSpline_nonneg`,
  `periodicBSpline_le_one_of_mem_Ico`, `periodicBSpline_le_two`, `sum_periodicBSpline_eq_one`,
  `regularPeriodicBSpline_support_subset`, `extraPeriodicBSpline_support_subset`: the `n + 1`
  periodic B-splines on `[ξ₀, ξ_{n+1})`.
* `periodicBSplineExtension`, `periodicBSplineExtension_add_period`,
  `periodicBSplineExtension_eq_on_Ico`, `periodicBSplineExtension_mem_Icc_zero_one`,
  `sum_periodicBSplineExtension_eq_one`,
  `periodicBSplineExtension_eq_periodicSplineExtensionOfZBasis`: global `T`-periodic extensions
  taking values in `[0, 1]` and summing to `1`.
* `contDiff_periodicBSplineExtension`, `continuous_periodicBSplineExtension`,
  `iteratedDeriv_periodicBSplineExtension_endpoints`, `contDiff_sum_periodicBSplineExtension`,
  `iteratedDeriv_sum_periodicBSplineExtension_endpoints`, `contDiff_regularBSpline`,
  `iteratedDeriv_regularBSpline_left_eq_zero`, `iteratedDeriv_regularBSpline_right_eq_zero`,
  `exists_not_contDiff_one_periodicBSplineExtension`: global `C^{k-1}` smoothness, vanishing of
  regular interior B-spline derivatives of order `r < k` at `ξ₀` and `ξ_{n+1}` (matching
  Section 1 line 22 "up to this order (exclusive)"), periodic endpoint derivative matching, and
  sharpness at `k = 1`.
* `linearIndependent_periodicBSpline_on_Ico`, `periodicBSpline_memLp`, `periodicBSplineLp`,
  `coeFn_periodicBSplineLp`, `linearIndependent_periodicBSplineLp`, `periodicSplineLpSubspace`,
  `mem_periodicSplineLpSubspace_iff`, `finrank_periodicSplineLpSubspace`,
  `linearIndependent_regularBSpline_on_Ico`, `linearIndependent_regularBSplineLp`,
  `regularSplineLpSubspace`, `regularSplineLpSubspace_def`, `mem_regularSplineLpSubspace_iff`,
  `periodicBSplineLp_mem_regularSplineLpSubspace`, `coeFn_regularBSplineLp`,
  `regularSplineLpSubspace_le_periodicSplineLpSubspace`, `finrank_regularSplineLpSubspace`,
  `exists_periodicBSpline_cubic_witness`, `exists_periodicBSplineLp_orthogonal_witness`:
  pointwise and `L²([ξ₀, ξ_{n+1}])` linear independence, `(n + 1 - k)`-dimensional regular
  interior subspace and `(n + 1)`-dimensional periodic subspace, and non-vacuity witnesses.

## Source correspondence

`ARXIVPeriodic_Splinets.tex` (`arXiv:2302.07552v1`), Sections 1,
3.1, and 3.2:
* Order-`k` spline regularity `C^{k-1}`, zero endpoint derivatives up to order `k` exclusive,
  and `(n + 1 - k)`-dimensional regular interior B-spline space
  (Section 1, lines 20–22, 44–45; Section 3.2, lines 177, 186):
  `contDiff_periodicBSplineExtension`, `contDiff_sum_periodicBSplineExtension`,
  `iteratedDeriv_periodicBSplineExtension_endpoints`,
  `iteratedDeriv_sum_periodicBSplineExtension_endpoints`, `contDiff_regularBSpline`,
  `iteratedDeriv_regularBSpline_left_eq_zero`, `iteratedDeriv_regularBSpline_right_eq_zero`,
  `exists_not_contDiff_one_periodicBSplineExtension`, `linearIndependent_regularBSpline_on_Ico`,
  `linearIndependent_regularBSplineLp`, `regularSplineLpSubspace`,
  `regularSplineLpSubspace_le_periodicSplineLpSubspace`, `finrank_regularSplineLpSubspace`.
* Extended knot sequence (Equations (3)--(4), lines 105–121):
  `periodicKnots`, `extendedKnots`, `strictMono_extendedKnots`, `extendedKnots_interior`,
  `extendedKnots_left_extra`, `extendedKnots_right_extra`, `extendedKnots_right_first_sub`,
  `extendedKnots_left_last_sub`, `extendedKnots_right_sub`, `extendedKnots_left_sub`,
  `extendedKnots_tail_interval_eq_head`, `exists_counterexample_printed_left_extra_knot_spacing`.
* Extended B-splines, periodic B-splines, and dimension `n + 1` (lines 130–142):
  `extendedBSpline`, `extendedBSpline_add_nat_add_period`, `periodicBSpline`,
  `periodicBSplineExtension`, `periodicBSpline_nonneg`, `periodicBSpline_le_one_of_mem_Ico`,
  `sum_periodicBSpline_eq_one`, `sum_periodicBSplineExtension_eq_one`,
  `regularPeriodicBSpline_support_subset`, `extraPeriodicBSpline_support_subset`,
  `linearIndependent_periodicBSpline_on_Ico`, `periodicBSpline_memLp`, `periodicBSplineLp`,
  `linearIndependent_periodicBSplineLp`, `periodicSplineLpSubspace`,
  `finrank_periodicSplineLpSubspace`.

## Formalization notes

* Equation (4) (line 114): the printed left-extra-knot spacing
  `ξ'_{i+1} - ξ'_i = ξ_{n - k + i} - ξ_{n - k + i - 1}` is shifted by one index relative to
  `ξ'_{i+1} - ξ'_i = ξ_{n - k + i + 1} - ξ_{n - k + i}` (`extendedKnots_left_sub`), as shown by
  `exists_counterexample_printed_left_extra_knot_spacing`.
* Section 3.2 (lines 177, 186): prose mentions derivatives "up to the `k`th order" agreeing at
  endpoints; for splines of polynomial degree `k` (Section 1, lines 20–22, "up to this order
  (exclusive)"), global smoothness is `C^{k-1}` (`ContDiff ℝ (k - 1 : ℕ)`), which is sharp at
  `k = 1` (`exists_not_contDiff_one_periodicBSplineExtension`).
-/

public section

namespace Papers.arxiv_2302_07552

/-! ### 1. Periodic `ℤ`-Lattice and `n + 2k + 2` Extended Knots -/

/-- Periodic `ℤ`-indexed extension of a knot sequence `ξ : ℕ → ℝ` with `m` subintervals and
period `T = ξ m - ξ 0`. -/
noncomputable abbrev periodicKnots (ξ : ℕ → ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  BSpline.periodicKnots ξ m j

/-- Definitional formula for `periodicKnots`. -/
theorem periodicKnots_def (ξ : ℕ → ℝ) (m : ℕ) :
    periodicKnots ξ m =
      fun j ↦ ξ (j % (m : ℤ)).toNat + ((j / (m : ℤ) : ℤ) : ℝ) * (ξ m - ξ 0) :=
  BSpline.periodicKnots_def ξ m

/-- Pointwise evaluation of `periodicKnots`. -/
theorem periodicKnots_apply (ξ : ℕ → ℝ) (m : ℕ) (j : ℤ) :
    periodicKnots ξ m j =
      ξ (j % (m : ℤ)).toNat + ((j / (m : ℤ) : ℤ) : ℝ) * (ξ m - ξ 0) :=
  BSpline.periodicKnots_apply ξ m j

/-- Shifting the integer knot index by `+ m` adds the period `ξ m - ξ 0` when `1 ≤ m`. -/
theorem periodicKnots_add_nat (ξ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℤ) :
    periodicKnots ξ m (j + (m : ℤ)) = periodicKnots ξ m j + (ξ m - ξ 0) :=
  BSpline.periodicKnots_add_nat ξ hm j

/-- Shifting the integer knot index by `- m` subtracts the period `ξ m - ξ 0` when `1 ≤ m`. -/
theorem periodicKnots_sub_nat (ξ : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (j : ℤ) :
    periodicKnots ξ m (j - (m : ℤ)) = periodicKnots ξ m j - (ξ m - ξ 0) :=
  BSpline.periodicKnots_sub_nat ξ hm j

/-- On `0 ≤ i ≤ m` with `1 ≤ m`, `periodicKnots ξ m i` recovers `ξ i`. -/
theorem periodicKnots_eq_of_le (ξ : ℕ → ℝ) {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m) :
    periodicKnots ξ m (i : ℤ) = ξ i :=
  BSpline.periodicKnots_eq_of_le ξ hm hi

/-- Strict monotonicity of `periodicKnots ξ m` on `ℤ` when `1 ≤ m` and `ξ` is strictly
increasing on `{0, …, m}`. -/
theorem strictMono_periodicKnots {ξ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hξ : StrictMonoOn ξ (Set.Iic m)) :
    StrictMono (periodicKnots ξ m) :=
  BSpline.strictMono_periodicKnots hm hξ

/-- Monotonicity of `periodicKnots ξ m` on `ℤ` when `1 ≤ m` and `ξ` is strictly increasing on
`{0, …, m}`. -/
theorem monotone_periodicKnots {ξ : ℕ → ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hξ : StrictMonoOn ξ (Set.Iic m)) :
    Monotone (periodicKnots ξ m) :=
  BSpline.monotone_periodicKnots hm hξ

/-- Extended sequence of `n + 2k + 2` knots adding `k` left extra knots before `ξ₀` and `k` right
extra knots after `ξ_{n+1}` by shifting by `± (ξ_{n+1} - ξ₀)`. -/
noncomputable abbrev extendedKnots (ξ : ℕ → ℝ) (n k ℓ : ℕ) : ℝ :=
  BSpline.extendedKnots ξ n k ℓ

/-- Definitional formula for `extendedKnots`. -/
theorem extendedKnots_def (ξ : ℕ → ℝ) (n k : ℕ) :
    extendedKnots ξ n k = fun ℓ : ℕ ↦ periodicKnots ξ (n + 1) ((ℓ : ℤ) - (k : ℤ)) :=
  BSpline.extendedKnots_def ξ n k

/-- Pointwise evaluation of `extendedKnots`. -/
theorem extendedKnots_apply (ξ : ℕ → ℝ) (n k ℓ : ℕ) :
    extendedKnots ξ n k ℓ = periodicKnots ξ (n + 1) ((ℓ : ℤ) - (k : ℤ)) :=
  BSpline.extendedKnots_apply ξ n k ℓ

/-- Strict monotonicity of the `n + 2k + 2` extended knots `extendedKnots ξ n k` on `ℕ`. -/
theorem strictMono_extendedKnots {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    StrictMono (extendedKnots ξ n k) :=
  BSpline.strictMono_extendedKnots hξ k

/-- Interior extended knots `extendedKnots ξ n k (k + i)` for `i ≤ n + 1` equal `ξ i`. -/
theorem extendedKnots_interior (ξ : ℕ → ℝ) {n i : ℕ} (k : ℕ) (hi : i ≤ n + 1) :
    extendedKnots ξ n k (k + i) = ξ i :=
  BSpline.extendedKnots_interior ξ k hi

/-- Left extra knots (`j < k`) satisfy
`extendedKnots ξ n k j = ξ (n + 1 - k + j) - (ξ (n + 1) - ξ 0)`. -/
theorem extendedKnots_left_extra (ξ : ℕ → ℝ) {n k j : ℕ} (hkn : k ≤ n + 1) (hj : j < k) :
    extendedKnots ξ n k j = ξ (n + 1 - k + j) - (ξ (n + 1) - ξ 0) :=
  BSpline.extendedKnots_left_extra ξ hkn hj

/-- Right extra knots (`i ≤ k`) satisfy
`extendedKnots ξ n k (k + n + 1 + i) = ξ i + (ξ (n + 1) - ξ 0)`. -/
theorem extendedKnots_right_extra (ξ : ℕ → ℝ) {n k i : ℕ} (hkn : k ≤ n + 1) (hi : i ≤ k) :
    extendedKnots ξ n k (k + n + 1 + i) = ξ i + (ξ (n + 1) - ξ 0) :=
  BSpline.extendedKnots_right_extra ξ hkn hi

/-- First right-extension spacing identity: `ξ'_{k+1} - ξ_{n+1} = ξ₁ - ξ₀` for
`1 ≤ k ≤ n + 1`. -/
theorem extendedKnots_right_first_sub (ξ : ℕ → ℝ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    extendedKnots ξ n k (k + n + 2) - extendedKnots ξ n k (k + n + 1) = ξ 1 - ξ 0 := by
  have h1 : extendedKnots ξ n k (k + n + 2) = ξ 1 + (ξ (n + 1) - ξ 0) := by
    rw [show k + n + 2 = k + n + 1 + 1 by omega]
    exact extendedKnots_right_extra ξ hkn hk
  have h0 : extendedKnots ξ n k (k + n + 1) = ξ (n + 1) :=
    extendedKnots_interior ξ k (le_rfl : n + 1 ≤ n + 1)
  rw [h1, h0]
  ring

/-- Last left-extension spacing identity: `ξ₀ - ξ'_k = ξ_{n+1} - ξₙ` for `1 ≤ k ≤ n + 1`. -/
theorem extendedKnots_left_last_sub (ξ : ℕ → ℝ) {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n + 1) :
    extendedKnots ξ n k k - extendedKnots ξ n k (k - 1) = ξ (n + 1) - ξ n := by
  have h0 : extendedKnots ξ n k k = ξ 0 := by
    rw [← add_zero k]
    exact extendedKnots_interior ξ k (Nat.zero_le (n + 1))
  have hl := extendedKnots_left_extra ξ hkn (Nat.sub_lt hk zero_lt_one)
  have hidx : n + 1 - k + (k - 1) = n := by omega
  rw [h0, hl, hidx]
  ring

/-- Right extra-knot spacing identity:
`ξ'_{k+i+1} - ξ'_{k+i} = ξ_{i+1} - ξ_i` for `i + 1 ≤ k ≤ n + 1`. -/
theorem extendedKnots_right_sub (ξ : ℕ → ℝ) {n k i : ℕ} (hkn : k ≤ n + 1) (hi : i + 1 ≤ k) :
    extendedKnots ξ n k (k + n + 1 + (i + 1)) - extendedKnots ξ n k (k + n + 1 + i) =
      ξ (i + 1) - ξ i := by
  rw [extendedKnots_right_extra ξ hkn hi, extendedKnots_right_extra ξ hkn (by omega)]
  ring

/-- Repaired left extra-knot spacing identity:
`ξ'_{j+2} - ξ'_{j+1} = ξ_{n - k + j + 2} - ξ_{n - k + j + 1}` for `j + 1 < k ≤ n + 1`. -/
theorem extendedKnots_left_sub (ξ : ℕ → ℝ) {n k j : ℕ} (hkn : k ≤ n + 1) (hj : j + 1 < k) :
    extendedKnots ξ n k (j + 1) - extendedKnots ξ n k j =
      ξ (n + 1 - k + (j + 1)) - ξ (n + 1 - k + j) := by
  rw [extendedKnots_left_extra ξ hkn hj, extendedKnots_left_extra ξ hkn (by omega)]
  ring

/-- Exact interval-length matching between shifted tail segments and head segments of
`extendedKnots` for every `m : ℕ`. -/
theorem extendedKnots_tail_interval_eq_head (ξ : ℕ → ℝ) (n k m : ℕ) :
    extendedKnots ξ n k (n + 1 + m + 1) - extendedKnots ξ n k (n + 1 + m) =
      extendedKnots ξ n k (m + 1) - extendedKnots ξ n k m :=
  BSpline.extendedKnots_tail_interval_eq_head ξ n k m

/-- Counterexample verifying that for `n = 3, k = 2` and `ξ = (0, 1, 3, 6, 10)`, defining
`ξ'₂` from `ξ₀ - ξ'₂ = ξ₄ - ξ₃ = 4` (`ξ'₂ = -4`) and `ξ'₁` from the printed index
`ξ'₂ - ξ'₁ = ξ_{3 - 2 + 1} - ξ_{3 - 2 + 1 - 1} = ξ₂ - ξ₁ = 2` (`ξ'₁ = -6`) yields a first
extended interval `ξ'₂ - ξ'₁ = 2` that disagrees with the first tail interval `ξ₃ - ξ₂ = 3`. -/
theorem exists_counterexample_printed_left_extra_knot_spacing :
    let ξ : ℕ → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 1 else if i = 2 then 3
      else if i = 3 then 6 else 10
    let ξ'_2 : ℝ := ξ 0 - (ξ 4 - ξ 3)
    let ξ'_1_printed : ℝ := ξ'_2 - (ξ (3 - 2 + 1) - ξ (3 - 2 + 1 - 1))
    StrictMonoOn ξ (Set.Iic 4) ∧ ξ'_2 - ξ'_1_printed ≠ ξ 3 - ξ 2 := by
  intro ξ ξ'_2 ξ'_1_printed
  refine ⟨fun a ha b hb hab ↦ ?_, by norm_num [ξ, ξ'_2, ξ'_1_printed]⟩
  simp only [Set.mem_Iic] at ha hb
  rcases a with _ | _ | _ | _ | _ | a <;> rcases b with _ | _ | _ | _ | _ | b <;>
    first | omega | (dsimp [ξ]; norm_num)

/-! ### 2. Extended and Periodic B-Splines, Bounds, and Periodicity -/

/-- The `ℓ`-th regular Cox–de Boor B-spline of order `k` built over `extendedKnots ξ n k`. -/
noncomputable abbrev extendedBSpline (ξ : ℕ → ℝ) (n k ℓ : ℕ) (x : ℝ) : ℝ :=
  BSpline.extendedBSpline ξ n k ℓ x

/-- Definitional formula for `extendedBSpline`. -/
theorem extendedBSpline_def (ξ : ℕ → ℝ) (n k ℓ : ℕ) :
    extendedBSpline ξ n k ℓ = BSpline.basis (extendedKnots ξ n k) k ℓ :=
  BSpline.extendedBSpline_def ξ n k ℓ

/-- Pointwise evaluation of `extendedBSpline`. -/
theorem extendedBSpline_apply (ξ : ℕ → ℝ) (n k ℓ : ℕ) (x : ℝ) :
    extendedBSpline ξ n k ℓ x = BSpline.basis (extendedKnots ξ n k) k ℓ x :=
  BSpline.extendedBSpline_apply ξ n k ℓ x

/-- Bridge expressing `extendedBSpline ξ n k ℓ x` as `BSpline.zBasis` over
`periodicKnots ξ (n + 1)`. -/
theorem extendedBSpline_eq_zBasis (ξ : ℕ → ℝ) (n k ℓ : ℕ) (x : ℝ) :
    extendedBSpline ξ n k ℓ x =
      BSpline.zBasis (periodicKnots ξ (n + 1)) k (1 - (k : ℤ) + (ℓ : ℤ)) x :=
  BSpline.extendedBSpline_eq_zBasis ξ n k ℓ x

/-- Exact period-shift invariance of extended B-splines:
`extendedBSpline ξ n k (n + 1 + j) (x + (ξ (n + 1) - ξ 0)) = extendedBSpline ξ n k j x`. -/
theorem extendedBSpline_add_nat_add_period (ξ : ℕ → ℝ) (n k j : ℕ) (x : ℝ) :
    extendedBSpline ξ n k (n + 1 + j) (x + (ξ (n + 1) - ξ 0)) =
      extendedBSpline ξ n k j x :=
  BSpline.extendedBSpline_add_nat_add_period ξ n k j x

/-- The `n + 1` periodic B-splines of order `k` (`k ≤ n + 1`) over `ξ₀ < ⋯ < ξ_{n+1}`:
`n + 1 - k` regular interior B-splines and `k` wrap-around extra periodic B-splines. -/
noncomputable abbrev periodicBSpline (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) (x : ℝ) : ℝ :=
  BSpline.periodicBSpline ξ n k i x

/-- Definitional formula for `periodicBSpline`. -/
theorem periodicBSpline_def (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) :
    periodicBSpline ξ n k i = fun x ↦
      if i.1 < n + 1 - k then
        extendedBSpline ξ n k (k + i.1) x
      else
        let j := i.1 - (n + 1 - k)
        extendedBSpline ξ n k j x + extendedBSpline ξ n k (n + 1 + j) x :=
  BSpline.periodicBSpline_def ξ n k i

/-- Pointwise evaluation of `periodicBSpline`. -/
theorem periodicBSpline_apply (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSpline ξ n k i x =
      if i.1 < n + 1 - k then
        extendedBSpline ξ n k (k + i.1) x
      else
        let j := i.1 - (n + 1 - k)
        extendedBSpline ξ n k j x + extendedBSpline ξ n k (n + 1 + j) x :=
  BSpline.periodicBSpline_apply ξ n k i x

/-- Regular interior periodic B-splines (`i.1 < n + 1 - k`) coincide with `BSpline.basis`. -/
theorem periodicBSpline_regular_eq_basis (ξ : ℕ → ℝ) {n k : ℕ} {i : Fin (n + 1)}
    (hi : i.1 < n + 1 - k) (x : ℝ) :
    periodicBSpline ξ n k i x = BSpline.basis ξ k i.1 x :=
  BSpline.periodicBSpline_regular_eq_basis ξ hi x

/-- Global nonnegativity of `periodicBSpline` when `ξ` is strictly increasing on `{0, …, n + 1}`. -/
theorem periodicBSpline_nonneg {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    0 ≤ periodicBSpline ξ n k i x :=
  BSpline.periodicBSpline_nonneg hξ k i x

/-- On `[ξ₀, ξ_{n+1})`, every periodic B-spline of order `k ≤ n + 1` is bounded above by `1`. -/
theorem periodicBSpline_le_one_of_mem_Ico {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) {x : ℝ}
    (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    periodicBSpline ξ n k i x ≤ 1 :=
  BSpline.periodicBSpline_le_one_of_mem_Ico hkn hξ i hx

/-- Global upper bound `periodicBSpline ξ n k i x ≤ 2` on `ℝ`. -/
theorem periodicBSpline_le_two {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSpline ξ n k i x ≤ 2 :=
  BSpline.periodicBSpline_le_two hξ k i x

/-- Partition of unity on `[ξ₀, ξ_{n+1})`: for `k ≤ n + 1`, the `n + 1` periodic B-splines sum
to `1` at every point `x ∈ Set.Ico (ξ 0) (ξ (n + 1))`. -/
theorem sum_periodicBSpline_eq_one {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {x : ℝ} (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    ∑ i : Fin (n + 1), periodicBSpline ξ n k i x = 1 :=
  BSpline.sum_periodicBSpline_eq_one hkn hξ hx

/-- Support localization of a regular interior periodic B-spline (`i.1 < n + 1 - k`). -/
theorem regularPeriodicBSpline_support_subset {ξ : ℕ → ℝ} {n k : ℕ} {i : Fin (n + 1)}
    (hi : i.1 < n + 1 - k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {x : ℝ}
    (hne : periodicBSpline ξ n k i x ≠ 0) :
    x ∈ Set.Ico (ξ i.1) (ξ (i.1 + k + 1)) :=
  BSpline.regularPeriodicBSpline_support_subset hi hξ hne

/-- Support localization of the `j`-th extra periodic B-spline (`j < k`) on `[ξ₀, ξ_{n+1})`. -/
theorem extraPeriodicBSpline_support_subset {ξ : ℕ → ℝ} {n k j : ℕ} (hkn : k ≤ n + 1)
    (hj : j < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {x : ℝ}
    (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1)))
    (hne : periodicBSpline ξ n k ⟨(n + 1 - k) + j, by omega⟩ x ≠ 0) :
    x ∈ Set.Ico (ξ 0) (ξ (j + 1)) ∪ Set.Ico (ξ (n + 1 - k + j)) (ξ (n + 1)) :=
  BSpline.extraPeriodicBSpline_support_subset hkn hj hξ hx hne

/-- `T`-periodic extension of the `i`-th periodic B-spline to all of `ℝ`. -/
noncomputable abbrev periodicBSplineExtension (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1))
    (x : ℝ) : ℝ :=
  BSpline.periodicBSplineExtension ξ n k i x

/-- Definitional formula for `periodicBSplineExtension`. -/
theorem periodicBSplineExtension_def (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) :
    periodicBSplineExtension ξ n k i = fun x ↦
      let T := ξ (n + 1) - ξ 0
      periodicBSpline ξ n k i (x - (⌊(x - ξ 0) / T⌋ : ℝ) * T) :=
  BSpline.periodicBSplineExtension_def ξ n k i

/-- Pointwise evaluation of `periodicBSplineExtension`. -/
theorem periodicBSplineExtension_apply (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i x =
      let T := ξ (n + 1) - ξ 0
      periodicBSpline ξ n k i (x - (⌊(x - ξ 0) / T⌋ : ℝ) * T) :=
  BSpline.periodicBSplineExtension_apply ξ n k i x

/-- Exact `T`-periodicity of `periodicBSplineExtension` for `ξ 0 < ξ (n + 1)`. -/
theorem periodicBSplineExtension_add_period {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1))
    (k : ℕ) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i (x + (ξ (n + 1) - ξ 0)) =
      periodicBSplineExtension ξ n k i x :=
  BSpline.periodicBSplineExtension_add_period hξ k i x

/-- On `[ξ₀, ξ_{n+1})`, `periodicBSplineExtension` coincides identically with `periodicBSpline`. -/
theorem periodicBSplineExtension_eq_on_Ico {ξ : ℕ → ℝ} {n : ℕ} (hξ : ξ 0 < ξ (n + 1))
    (k : ℕ) (i : Fin (n + 1)) {x : ℝ} (hx : x ∈ Set.Ico (ξ 0) (ξ (n + 1))) :
    periodicBSplineExtension ξ n k i x = periodicBSpline ξ n k i x :=
  BSpline.periodicBSplineExtension_eq_on_Ico hξ k i hx

/-- Globally on `ℝ`, every periodic B-spline extension takes values in `Set.Icc 0 1`. -/
theorem periodicBSplineExtension_mem_Icc_zero_one {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i x ∈ Set.Icc 0 1 :=
  BSpline.periodicBSplineExtension_mem_Icc_zero_one hkn hξ i x

/-- Global partition of unity on `ℝ`: for `k ≤ n + 1`, the `n + 1` periodic B-spline
extensions sum to `1` at every `x : ℝ`. -/
theorem sum_periodicBSplineExtension_eq_one {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n + 1)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (x : ℝ) :
    ∑ i : Fin (n + 1), periodicBSplineExtension ξ n k i x = 1 := by
  have h0n : ξ 0 < ξ (n + 1) :=
    hξ (Set.mem_Iic.mpr (Nat.zero_le _)) (Set.mem_Iic.mpr le_rfl) (Nat.succ_pos n)
  have hT : 0 < ξ (n + 1) - ξ 0 := sub_pos.mpr h0n
  have hfl1 : (⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℝ) ≤ (x - ξ 0) / (ξ (n + 1) - ξ 0) :=
    Int.floor_le _
  have hfl2 : (x - ξ 0) / (ξ (n + 1) - ξ 0) <
      (⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hm1 : (⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℝ) * (ξ (n + 1) - ξ 0) ≤ x - ξ 0 :=
    (le_div_iff₀ hT).mp hfl1
  have hm2 : x - ξ 0 <
      ((⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℝ) + 1) * (ξ (n + 1) - ξ 0) :=
    (div_lt_iff₀ hT).mp hfl2
  have hx_mem : x - (⌊(x - ξ 0) / (ξ (n + 1) - ξ 0)⌋ : ℝ) * (ξ (n + 1) - ξ 0) ∈
      Set.Ico (ξ 0) (ξ (n + 1)) := ⟨by linarith, by linarith⟩
  exact (Finset.sum_congr rfl fun i _ ↦ periodicBSplineExtension_apply ξ n k i x).trans
    (sum_periodicBSpline_eq_one hkn hξ hx_mem)

/-- Pointwise `ℝ`-linear independence of the `n + 1` periodic B-splines on
`Set.Ico (ξ 0) (ξ (n + 1))` for `k ≤ n`. -/
theorem linearIndependent_periodicBSpline_on_Ico {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    LinearIndependent ℝ
      (fun i : Fin (n + 1) ↦
        fun x : Set.Ico (ξ 0) (ξ (n + 1)) ↦ periodicBSpline ξ n k i x.1) :=
  BSpline.linearIndependent_periodicBSpline_on_Ico hkn hξ

/-! ### 3. Global $C^{k-1}$ Smoothness, Endpoint Derivative Conditions, and Sharpness -/

/-- Periodized `ℤ`-indexed B-spline extension formed by summing `m`-step period shifts of
`BSpline.zBasis`. -/
noncomputable abbrev periodicSplineExtensionOfZBasis (t : ℤ → ℝ) (k : ℕ) (m i : ℤ)
    (x : ℝ) : ℝ :=
  BSpline.periodicSplineExtensionOfZBasis t k m i x

/-- Identification of `periodicBSplineExtension` with `periodicSplineExtensionOfZBasis` over the
periodic knot lattice `periodicKnots ξ (n + 1)`. -/
theorem periodicBSplineExtension_eq_periodicSplineExtensionOfZBasis {ξ : ℕ → ℝ} {n k : ℕ}
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) (x : ℝ) :
    periodicBSplineExtension ξ n k i x =
      periodicSplineExtensionOfZBasis (periodicKnots ξ (n + 1)) k ((n + 1 : ℕ) : ℤ)
        ((i.1 : ℤ) + 1) x :=
  BSpline.periodicBSplineExtension_eq_periodicSplineExtensionOfZBasis hkn hξ i x

/-- Global `C^(k - 1)` smoothness of `periodicBSplineExtension` for `1 ≤ k ≤ n + 1`. -/
theorem contDiff_periodicBSplineExtension {ξ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) :
    ContDiff ℝ (k - 1 : ℕ) (periodicBSplineExtension ξ n k i) :=
  BSpline.contDiff_periodicBSplineExtension hk hkn hξ i

/-- Global continuity of `periodicBSplineExtension` for `1 ≤ k ≤ n + 1`. -/
theorem continuous_periodicBSplineExtension {ξ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (i : Fin (n + 1)) :
    Continuous (periodicBSplineExtension ξ n k i) :=
  BSpline.continuous_periodicBSplineExtension hk hkn hξ i

/-- All iterated derivatives of `periodicBSplineExtension` match at the endpoints `ξ (n + 1)`
and `ξ 0`. -/
theorem iteratedDeriv_periodicBSplineExtension_endpoints {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (r k : ℕ) (i : Fin (n + 1)) :
    iteratedDeriv r (periodicBSplineExtension ξ n k i) (ξ (n + 1)) =
      iteratedDeriv r (periodicBSplineExtension ξ n k i) (ξ 0) :=
  BSpline.iteratedDeriv_periodicBSplineExtension_endpoints hξ r k i

/-- Global `C^(k - 1)` smoothness of any finite linear combination of periodic B-spline
extensions for `1 ≤ k ≤ n + 1`. -/
theorem contDiff_sum_periodicBSplineExtension {ξ : ℕ → ℝ} {n k : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n + 1) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (c : Fin (n + 1) → ℝ) :
    ContDiff ℝ (k - 1 : ℕ)
      (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x) :=
  BSpline.contDiff_sum_periodicBSplineExtension hk hkn hξ c

/-- Matching endpoint derivatives of all orders for finite linear combinations of periodic
B-spline extensions. -/
theorem iteratedDeriv_sum_periodicBSplineExtension_endpoints {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (r k : ℕ) (c : Fin (n + 1) → ℝ) :
    iteratedDeriv r (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x)
        (ξ (n + 1)) =
      iteratedDeriv r (fun x ↦ ∑ i : Fin (n + 1), c i * periodicBSplineExtension ξ n k i x)
        (ξ 0) :=
  BSpline.iteratedDeriv_sum_periodicBSplineExtension_endpoints hξ r k c

/-- Bridge expressing a regular interior B-spline `BSpline.basis ξ k i` (`i < n + 1 - k`) in
terms of `BSpline.zBasis` over `periodicKnots ξ (n + 1)`. -/
theorem regularBSpline_eq_zBasis (ξ : ℕ → ℝ) {n k i : ℕ} (hi : i < n + 1 - k) (x : ℝ) :
    BSpline.basis ξ k i x = BSpline.zBasis (periodicKnots ξ (n + 1)) k ((i : ℤ) + 1) x :=
  BSpline.regularBSpline_eq_zBasis ξ hi x

/-- Global `C^(k - 1)` smoothness of a regular interior B-spline `BSpline.basis ξ k i`
(`i < n + 1 - k`, `1 ≤ k`). -/
theorem contDiff_regularBSpline {ξ : ℕ → ℝ} {n k i : ℕ} (hk : 1 ≤ k) (hi : i < n + 1 - k)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    ContDiff ℝ (k - 1 : ℕ) (BSpline.basis ξ k i) :=
  BSpline.contDiff_regularBSpline hk hi hξ

/-- Every derivative of order `r < k` of a regular interior B-spline `BSpline.basis ξ k i`
(`i < n + 1 - k`) vanishes at the left domain endpoint `ξ 0`. -/
theorem iteratedDeriv_regularBSpline_left_eq_zero {ξ : ℕ → ℝ} {n k i r : ℕ}
    (hi : i < n + 1 - k) (hr : r < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    iteratedDeriv r (BSpline.basis ξ k i) (ξ 0) = 0 :=
  BSpline.iteratedDeriv_regularBSpline_left_eq_zero hi hr hξ

/-- Every derivative of order `r < k` of a regular interior B-spline `BSpline.basis ξ k i`
(`i < n + 1 - k`) vanishes at the right domain endpoint `ξ (n + 1)`. -/
theorem iteratedDeriv_regularBSpline_right_eq_zero {ξ : ℕ → ℝ} {n k i r : ℕ}
    (hi : i < n + 1 - k) (hr : r < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    iteratedDeriv r (BSpline.basis ξ k i) (ξ (n + 1)) = 0 :=
  BSpline.iteratedDeriv_regularBSpline_right_eq_zero hi hr hξ

/-- Sharpness witness for `ContDiff ℝ (k - 1 : ℕ)`: on uniform knots `ξ j = j` with `n = 2`
and `k = 1`, `periodicBSplineExtension ξ 2 1 0` is not `C^1` on `ℝ`. -/
theorem exists_not_contDiff_one_periodicBSplineExtension :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ¬ ContDiff ℝ 1 (periodicBSplineExtension ξ 2 1 0) :=
  BSpline.exists_not_contDiff_one_periodicBSplineExtension

/-! ### 4. Concrete $L^2([\xi_0, \xi_{n+1}])$ Realization, Subspace Dimension, and Witnesses -/

/-- Continuity of `extendedBSpline ξ n k ℓ` on each open knot span `(ξ s, ξ (s + 1))`. -/
theorem continuousOn_extendedBSpline_Ioo {ξ : ℕ → ℝ} {n k s : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hs : s ≤ n) (ℓ : ℕ) :
    ContinuousOn (extendedBSpline ξ n k ℓ) (Set.Ioo (ξ s) (ξ (s + 1))) :=
  BSpline.continuousOn_extendedBSpline_Ioo hξ hs ℓ

/-- Continuity of `periodicBSpline ξ n k i` on each open knot span `(ξ s, ξ (s + 1))`. -/
theorem continuousOn_periodicBSpline_Ioo {ξ : ℕ → ℝ} {n k s : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (hs : s ≤ n) (i : Fin (n + 1)) :
    ContinuousOn (periodicBSpline ξ n k i) (Set.Ioo (ξ s) (ξ (s + 1))) :=
  BSpline.continuousOn_periodicBSpline_Ioo hξ hs i

/-- Borel measurability of `extendedBSpline ξ n k ℓ`. -/
theorem measurable_extendedBSpline (ξ : ℕ → ℝ) (n k ℓ : ℕ) :
    Measurable (extendedBSpline ξ n k ℓ) :=
  BSpline.measurable_extendedBSpline ξ n k ℓ

/-- Borel measurability of `periodicBSpline ξ n k i`. -/
theorem measurable_periodicBSpline (ξ : ℕ → ℝ) (n k : ℕ) (i : Fin (n + 1)) :
    Measurable (periodicBSpline ξ n k i) :=
  BSpline.measurable_periodicBSpline ξ n k i

/-- Every periodic B-spline lies in `MeasureTheory.MemLp` of exponent `2` over
`Set.Ioc (ξ 0) (ξ (n + 1))`. -/
theorem periodicBSpline_memLp {ξ : ℕ → ℝ} {n : ℕ} (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (k : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.MemLp (periodicBSpline ξ n k i) 2
      (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
  BSpline.periodicBSpline_memLp hξ k i

/-- Concrete `L²([ξ₀, ξ_{n+1}])` realization of the `i`-th periodic B-spline. -/
noncomputable abbrev periodicBSplineLp {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) :
    MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))) :=
  BSpline.periodicBSplineLp hξ k i

/-- Definitional formula for `periodicBSplineLp`. -/
theorem periodicBSplineLp_def {ξ : ℕ → ℝ} {n : ℕ} (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (k : ℕ) (i : Fin (n + 1)) :
    periodicBSplineLp hξ k i = (periodicBSpline_memLp hξ k i).toLp (periodicBSpline ξ n k i) :=
  BSpline.periodicBSplineLp_def hξ k i

/-- Almost-everywhere representative of `periodicBSplineLp hξ k i` on
`Set.Ioc (ξ 0) (ξ (n + 1))`. -/
theorem coeFn_periodicBSplineLp {ξ : ℕ → ℝ} {n : ℕ} (hξ : StrictMonoOn ξ (Set.Iic (n + 1)))
    (k : ℕ) (i : Fin (n + 1)) :
    (periodicBSplineLp hξ k i : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))]
      periodicBSpline ξ n k i :=
  BSpline.coeFn_periodicBSplineLp hξ k i

/-- `L²` linear independence of `periodicBSplineLp hξ k` in
`Lp ℝ 2 (volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))` for `k ≤ n`. -/
theorem linearIndependent_periodicBSplineLp {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    LinearIndependent ℝ (fun i : Fin (n + 1) ↦ periodicBSplineLp hξ k i) :=
  BSpline.linearIndependent_periodicBSplineLp hkn hξ

/-- The `L²([ξ₀, ξ_{n+1}])` periodic spline subspace spanned by `periodicBSplineLp hξ k`. -/
noncomputable abbrev periodicSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    Submodule ℝ
      (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :=
  BSpline.periodicSplineLpSubspace hξ k

/-- Definitional formula for `periodicSplineLpSubspace`. -/
theorem periodicSplineLpSubspace_def {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    periodicSplineLpSubspace hξ k = Submodule.span ℝ (Set.range (periodicBSplineLp hξ k)) :=
  BSpline.periodicSplineLpSubspace_def hξ k

/-- Membership characterization for `periodicSplineLpSubspace`. -/
theorem mem_periodicSplineLpSubspace_iff {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :
    f ∈ periodicSplineLpSubspace hξ k ↔
      ∃ c : Fin (n + 1) → ℝ, ∑ i : Fin (n + 1), c i • periodicBSplineLp hξ k i = f :=
  BSpline.mem_periodicSplineLpSubspace_iff hξ k f

/-- Every `periodicBSplineLp hξ k i` belongs to `periodicSplineLpSubspace hξ k`. -/
theorem periodicBSplineLp_mem_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1)) :
    periodicBSplineLp hξ k i ∈ periodicSplineLpSubspace hξ k :=
  BSpline.periodicBSplineLp_mem_periodicSplineLpSubspace hξ k i

/-- Dimension of the `L²` periodic spline space: `finrank = n + 1` whenever `k ≤ n`. -/
theorem finrank_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    Module.finrank ℝ (periodicSplineLpSubspace hξ k) = n + 1 :=
  BSpline.finrank_periodicSplineLpSubspace hkn hξ

/-- Pointwise `ℝ`-linear independence of the `n + 1 - k` regular interior order-`k` B-splines
`BSpline.basis ξ k i.1` on `Set.Ico (ξ 0) (ξ (n + 1))` for `k ≤ n`. -/
theorem linearIndependent_regularBSpline_on_Ico {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    LinearIndependent ℝ
      (fun i : Fin (n + 1 - k) ↦
        fun x : Set.Ico (ξ 0) (ξ (n + 1)) ↦ BSpline.basis ξ k i.1 x.1) := by
  have hli := (linearIndependent_periodicBSpline_on_Ico hkn hξ).comp
    (fun i : Fin (n + 1 - k) ↦ (⟨i.1, by omega⟩ : Fin (n + 1)))
    (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))
  have heq :
      ((fun i : Fin (n + 1) ↦ fun x : Set.Ico (ξ 0) (ξ (n + 1)) ↦
          periodicBSpline ξ n k i x.1) ∘
        fun i : Fin (n + 1 - k) ↦ (⟨i.1, by omega⟩ : Fin (n + 1))) =
      fun i : Fin (n + 1 - k) ↦ fun x : Set.Ico (ξ 0) (ξ (n + 1)) ↦
        BSpline.basis ξ k i.1 x.1 :=
    funext fun i ↦ funext fun x ↦ periodicBSpline_regular_eq_basis ξ i.2 x.1
  rwa [heq] at hli

/-- Almost-everywhere coincidence on `Set.Ioc (ξ 0) (ξ (n + 1))` of the `i`-th regular interior
periodic B-spline in `L²` with `BSpline.basis ξ k i.1`. -/
theorem coeFn_regularBSplineLp {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1 - k)) :
    (periodicBSplineLp hξ k ⟨i.1, by omega⟩ : ℝ → ℝ) =ᵐ[
      MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))]
      BSpline.basis ξ k i.1 := by
  filter_upwards [coeFn_periodicBSplineLp hξ k ⟨i.1, by omega⟩] with x hx
  rw [hx, periodicBSpline_regular_eq_basis ξ i.2 x]

/-- `L²` linear independence of the `n + 1 - k` regular interior order-`k` B-splines in
`Lp ℝ 2 (volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))` for `k ≤ n`. -/
theorem linearIndependent_regularBSplineLp {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    LinearIndependent ℝ
      (fun i : Fin (n + 1 - k) ↦ periodicBSplineLp hξ k ⟨i.1, by omega⟩) :=
  (linearIndependent_periodicBSplineLp hkn hξ).comp
    (fun i : Fin (n + 1 - k) ↦ (⟨i.1, by omega⟩ : Fin (n + 1)))
    (fun _ _ h ↦ Fin.ext (Fin.mk.inj h))

/-- The `L²([ξ₀, ξ_{n+1}])` regular interior spline subspace spanned by the `n + 1 - k` regular
order-`k` B-splines. -/
noncomputable def regularSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    Submodule ℝ
      (MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :=
  Submodule.span ℝ (Set.range (fun i : Fin (n + 1 - k) ↦ periodicBSplineLp hξ k ⟨i.1, by omega⟩))

/-- Definitional formula for `regularSplineLpSubspace`. -/
theorem regularSplineLpSubspace_def {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    regularSplineLpSubspace hξ k =
      Submodule.span ℝ
        (Set.range (fun i : Fin (n + 1 - k) ↦ periodicBSplineLp hξ k ⟨i.1, by omega⟩)) := by
  unfold regularSplineLpSubspace; rfl

/-- Membership characterization for `regularSplineLpSubspace`. -/
theorem mem_regularSplineLpSubspace_iff {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ)
    (f : MeasureTheory.Lp ℝ 2 (MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1))))) :
    f ∈ regularSplineLpSubspace hξ k ↔
      ∃ c : Fin (n + 1 - k) → ℝ,
        ∑ i : Fin (n + 1 - k), c i • periodicBSplineLp hξ k ⟨i.1, by omega⟩ = f := by
  rw [regularSplineLpSubspace_def, Submodule.mem_span_range_iff_exists_fun]

/-- Every regular interior `periodicBSplineLp hξ k ⟨i.1, _⟩` belongs to
`regularSplineLpSubspace hξ k`. -/
theorem periodicBSplineLp_mem_regularSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) (i : Fin (n + 1 - k)) :
    periodicBSplineLp hξ k ⟨i.1, by omega⟩ ∈ regularSplineLpSubspace hξ k := by
  rw [regularSplineLpSubspace_def]
  exact Submodule.subset_span ⟨i, rfl⟩

/-- The regular interior spline subspace `regularSplineLpSubspace hξ k` is a submodule of
`periodicSplineLpSubspace hξ k`. -/
theorem regularSplineLpSubspace_le_periodicSplineLpSubspace {ξ : ℕ → ℝ} {n : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) (k : ℕ) :
    regularSplineLpSubspace hξ k ≤ periodicSplineLpSubspace hξ k := by
  rw [regularSplineLpSubspace_def, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact periodicBSplineLp_mem_periodicSplineLpSubspace hξ k ⟨i.1, by omega⟩

/-- Dimension of the `L²` regular interior spline space: `finrank = n + 1 - k` whenever
`k ≤ n`. -/
theorem finrank_regularSplineLpSubspace {ξ : ℕ → ℝ} {n k : ℕ} (hkn : k ≤ n)
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    Module.finrank ℝ (regularSplineLpSubspace hξ k) = n + 1 - k := by
  rw [regularSplineLpSubspace_def,
    finrank_span_eq_card (linearIndependent_regularBSplineLp hkn hξ), Fintype.card_fin]

/-- Almost-everywhere support localization in `L²` for a regular interior periodic B-spline. -/
theorem periodicBSplineLp_support_ae_subset_regular {ξ : ℕ → ℝ} {n k : ℕ}
    (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) {i : Fin (n + 1)} (hi : i.1 < n + 1 - k) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (periodicBSplineLp hξ k i : ℝ → ℝ) x ≠ 0 → x ∈ Set.Ico (ξ i.1) (ξ (i.1 + k + 1)) :=
  BSpline.periodicBSplineLp_support_ae_subset_regular hξ hi

/-- Almost-everywhere support localization in `L²` for an extra wrap-around periodic B-spline. -/
theorem periodicBSplineLp_support_ae_subset_extra {ξ : ℕ → ℝ} {n k j : ℕ} (hkn : k ≤ n + 1)
    (hj : j < k) (hξ : StrictMonoOn ξ (Set.Iic (n + 1))) :
    ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (ξ 0) (ξ (n + 1)))),
      (periodicBSplineLp hξ k ⟨n + 1 - k + j, by omega⟩ : ℝ → ℝ) x ≠ 0 →
        x ∈ Set.Ico (ξ 0) (ξ (j + 1)) ∪ Set.Ico (ξ (n + 1 - k + j)) (ξ (n + 1)) :=
  BSpline.periodicBSplineLp_support_ae_subset_extra hkn hj hξ

/-- Cubic periodic B-spline witness on uniform knots `ξ j = j` (`n = 4, k = 3`), verifying
nonnegativity, partition of unity, evaluation `2 / 3` at `x = 2`, `L²` linear independence, and
subspace dimension `5`. -/
theorem exists_periodicBSpline_cubic_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ∃ hξ : StrictMonoOn ξ (Set.Iic 5),
      (∀ (i : Fin 5) (x : ℝ), 0 ≤ periodicBSpline ξ 4 3 i x) ∧
      (∀ x ∈ Set.Ico (ξ 0) (ξ 5), ∑ i : Fin 5, periodicBSpline ξ 4 3 i x = 1) ∧
      periodicBSpline ξ 4 3 0 2 = 2 / 3 ∧
      LinearIndependent ℝ (fun i : Fin 5 ↦ periodicBSplineLp hξ 3 i) ∧
      Module.finrank ℝ (periodicSplineLpSubspace hξ 3) = 5 :=
  BSpline.exists_periodicBSpline_cubic_witness

/-- Disjoint-support `L²` orthogonality witness on uniform knots `ξ j = j` (`n = 7, k = 3`). -/
theorem exists_periodicBSplineLp_orthogonal_witness :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    ∃ hξ : StrictMonoOn ξ (Set.Iic 8),
      periodicBSplineLp hξ 3 ⟨0, by decide⟩ ≠ 0 ∧
      periodicBSplineLp hξ 3 ⟨4, by decide⟩ ≠ 0 ∧
      inner ℝ (periodicBSplineLp hξ 3 ⟨0, by decide⟩)
        (periodicBSplineLp hξ 3 ⟨4, by decide⟩) = 0 :=
  BSpline.exists_periodicBSplineLp_orthogonal_witness

/-- Sharpness witness showing that relaxing `StrictMonoOn ξ` to `MonotoneOn ξ` allows repeated
knots where linear independence fails. -/
theorem exists_not_linearIndependent_periodicBSpline_of_repeated_knot :
    let ξ : ℕ → ℝ := fun j ↦ if j ≤ 1 then 0 else 1
    MonotoneOn ξ (Set.Iic 2) ∧ ξ 0 < ξ 2 ∧
      ¬ LinearIndependent ℝ
        (fun i : Fin 2 ↦ fun x : Set.Ico (ξ 0) (ξ 2) ↦ periodicBSpline ξ 1 0 i x.1) :=
  BSpline.exists_not_linearIndependent_periodicBSpline_of_repeated_knot

/-- Sharpness witness showing that when `k > n + 1` (`n = 0, k = 2`), the partition-of-unity
sum fails (`7 / 8 ≠ 1` at `x = 1 / 2`). -/
theorem exists_not_sum_periodicBSpline_eq_one_of_order_gt :
    let ξ : ℕ → ℝ := fun j ↦ (j : ℝ)
    StrictMono ξ ∧ (1 / 2 : ℝ) ∈ Set.Ico (ξ 0) (ξ 1) ∧
      ∑ i : Fin 1, periodicBSpline ξ 0 2 i (1 / 2) ≠ 1 :=
  BSpline.exists_not_sum_periodicBSpline_eq_one_of_order_gt

end Papers.arxiv_2302_07552
