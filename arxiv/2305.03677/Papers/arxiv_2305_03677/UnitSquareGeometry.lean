module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tobin A. Driscoll, Yuji Nakatsukasa, Lloyd
   N. Trefethen, "AAA Rational Approximation on a Continuum", arXiv:2305.03677,
   https://arxiv.org/abs/2305.03677, DOI: https://doi.org/10.1137/23m1570508. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03677.Transplantation

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Unit-Square Geometry, Boundary Parametrizations, and Periodic Sample Grids

This module formalizes the geometric domains, arc-length and starshaped radial-angle boundary
parametrizations, and periodic arc-length sample grids on the unit square `[-1, 1] × [-1, 1]`
used by `aaas` in Section 5 of Driscoll, Nakatsukasa, and Trefethen (`arXiv:2305.03677`):

1. **Unit-square domains**: `unitSquareClosed`, `unitSquareInterior`, subset inclusions, openness
   of the interior, and compactness of the closed square.
2. **Arc-length parametrization**: `squareArcParamBase` and `8`-periodic `squareArcParam`, unit-
   speed edge isometries, antipodal symmetry `squareArcParam (t + 4) = -squareArcParam t`, and the
   bijection `bijOn_squareArcParam : [0, 8) ↔ unitSquareBoundary`.
3. **Starshaped radial-angle parametrization**: `squareRadialScale` and `squareRadialParam`,
   bounds `0 < squareRadialScale θ ≤ √2`, and the bijection
   `bijOn_squareRadialParam : [0, 2π) ↔ unitSquareBoundary`.
4. **Periodic arc-length grids**: `IsStrictSquareParams`, `squareArcUpper`, `squareArcGap`,
   `squareNode`, `squareSampleParam`, `squareSampleGrid`, injectivity, node/sample disjointness,
   and exact sample cardinality `p * (n + 1)`.

## Source correspondence

`p.tex`: Section 5 (lines 918–926).

## Formalization Notes

None.
-/

public section

open Filter Matrix Metric Polynomial Set
open scoped ComplexConjugate Matrix Topology

namespace Papers.arxiv_2305_03677

/-! ### 1. Unit-Square Domains -/

section UnitSquareDomains

/-- Closed unit square `{z : ℂ | max |z.re| |z.im| ≤ 1}` in `ℂ`. -/
def unitSquareClosed : Set ℂ := {z : ℂ | max |z.re| |z.im| ≤ 1}

/-- Definitional expansion of `Papers.arxiv_2305_03677.unitSquareClosed`. -/
theorem unitSquareClosed_def : unitSquareClosed = {z : ℂ | max |z.re| |z.im| ≤ 1} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_03677.unitSquareClosed`. -/
@[simp, grind =]
theorem mem_unitSquareClosed_iff (z : ℂ) :
    z ∈ unitSquareClosed ↔ max |z.re| |z.im| ≤ 1 := by rfl

/-- Open interior `{z : ℂ | max |z.re| |z.im| < 1}` of the unit square in `ℂ`. -/
def unitSquareInterior : Set ℂ := {z : ℂ | max |z.re| |z.im| < 1}

/-- Definitional expansion of `Papers.arxiv_2305_03677.unitSquareInterior`. -/
theorem unitSquareInterior_def : unitSquareInterior = {z : ℂ | max |z.re| |z.im| < 1} := by rfl

/-- Membership characterization for `Papers.arxiv_2305_03677.unitSquareInterior`. -/
@[simp, grind =]
theorem mem_unitSquareInterior_iff (z : ℂ) :
    z ∈ unitSquareInterior ↔ max |z.re| |z.im| < 1 := by rfl

/-- The unit-square boundary is contained in `unitSquareClosed`. -/
theorem unitSquareBoundary_subset_unitSquareClosed :
    unitSquareBoundary ⊆ unitSquareClosed := fun _ hz ↦
  le_of_eq (mem_unitSquareBoundary_iff _ |>.mp hz)

/-- The unit-square interior is contained in `unitSquareClosed`. -/
theorem unitSquareInterior_subset_unitSquareClosed :
    unitSquareInterior ⊆ unitSquareClosed := fun _ hz ↦
  le_of_lt (mem_unitSquareInterior_iff _ |>.mp hz)

/-- `unitSquareInterior` is an open subset of `ℂ`. -/
theorem isOpen_unitSquareInterior : IsOpen unitSquareInterior := by
  rw [unitSquareInterior_def]
  exact isOpen_lt
    ((continuous_abs.comp Complex.continuous_re).max
      (continuous_abs.comp Complex.continuous_im))
    continuous_const

/-- `unitSquareClosed` is a compact subset of `ℂ`. -/
theorem isCompact_unitSquareClosed : IsCompact unitSquareClosed := by
  have hclosed : IsClosed unitSquareClosed := by
    rw [unitSquareClosed_def]
    exact isClosed_le
      ((continuous_abs.comp Complex.continuous_re).max
        (continuous_abs.comp Complex.continuous_im))
      continuous_const
  refine (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hclosed fun z hz ↦ ?_
  rw [mem_closedBall_zero_iff]
  have hle := mem_unitSquareClosed_iff z |>.mp hz
  have hre : |z.re| ≤ 1 := le_trans (le_max_left _ _) hle
  have him : |z.im| ≤ 1 := le_trans (le_max_right _ _) hle
  calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
    _ ≤ 2 := by linarith

end UnitSquareDomains

/-! ### 2. Arc-Length Parametrization of `unitSquareBoundary` -/

section ArcLengthParam

/-- Piecewise linear counterclockwise parametrization of `unitSquareBoundary` on `[0, 8)`. -/
noncomputable def squareArcParamBase (t : ℝ) : ℂ :=
  if t < 2 then 1 + ((t - 1 : ℝ) : ℂ) * Complex.I
  else if t < 4 then ((3 - t : ℝ) : ℂ) + Complex.I
  else if t < 6 then -1 + ((5 - t : ℝ) : ℂ) * Complex.I
  else ((t - 7 : ℝ) : ℂ) - Complex.I

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareArcParamBase`. -/
theorem squareArcParamBase_def :
    squareArcParamBase = fun t : ℝ ↦
      if t < 2 then 1 + ((t - 1 : ℝ) : ℂ) * Complex.I
      else if t < 4 then ((3 - t : ℝ) : ℂ) + Complex.I
      else if t < 6 then -1 + ((5 - t : ℝ) : ℂ) * Complex.I
      else ((t - 7 : ℝ) : ℂ) - Complex.I := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareArcParamBase`. -/
@[simp, grind =]
theorem squareArcParamBase_apply (t : ℝ) :
    squareArcParamBase t =
      if t < 2 then 1 + ((t - 1 : ℝ) : ℂ) * Complex.I
      else if t < 4 then ((3 - t : ℝ) : ℂ) + Complex.I
      else if t < 6 then -1 + ((5 - t : ℝ) : ℂ) * Complex.I
      else ((t - 7 : ℝ) : ℂ) - Complex.I := by rfl

/-- Right-edge formula `squareArcParamBase t = 1 + (t - 1) * I` for `t ≤ 2`. -/
theorem squareArcParamBase_eq_right {t : ℝ} (ht : t ≤ 2) :
    squareArcParamBase t = 1 + ((t - 1 : ℝ) : ℂ) * Complex.I := by
  rw [squareArcParamBase_apply]
  rcases lt_or_eq_of_le ht with hlt | rfl
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    exact Complex.ext (by norm_num) (by norm_num)

/-- Top-edge formula `squareArcParamBase t = (3 - t) + I` for `2 ≤ t ≤ 4`. -/
theorem squareArcParamBase_eq_top {t : ℝ} (h1 : 2 ≤ t) (h2 : t ≤ 4) :
    squareArcParamBase t = ((3 - t : ℝ) : ℂ) + Complex.I := by
  rw [squareArcParamBase_apply, ite_eq_right (by linarith)]
  rcases lt_or_eq_of_le h2 with hlt | rfl
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    exact Complex.ext (by norm_num) (by norm_num)

/-- Left-edge formula `squareArcParamBase t = -1 + (5 - t) * I` for `4 ≤ t ≤ 6`. -/
theorem squareArcParamBase_eq_left {t : ℝ} (h1 : 4 ≤ t) (h2 : t ≤ 6) :
    squareArcParamBase t = -1 + ((5 - t : ℝ) : ℂ) * Complex.I := by
  rw [squareArcParamBase_apply, ite_eq_right (by linarith), ite_eq_right (by linarith)]
  rcases lt_or_eq_of_le h2 with hlt | rfl
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right (by norm_num)]
    exact Complex.ext (by norm_num) (by norm_num)

/-- Bottom-edge formula `squareArcParamBase t = (t - 7) - I` for `6 ≤ t`. -/
theorem squareArcParamBase_eq_bottom {t : ℝ} (h1 : 6 ≤ t) :
    squareArcParamBase t = ((t - 7 : ℝ) : ℂ) - Complex.I := by
  rw [squareArcParamBase_apply, ite_eq_right (by linarith), ite_eq_right (by linarith),
    ite_eq_right (by linarith)]

/-- `8`-periodic counterclockwise arc-length parametrization of `unitSquareBoundary`. -/
noncomputable def squareArcParam (t : ℝ) : ℂ :=
  squareArcParamBase (Int.fract (t / 8) * 8)

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareArcParam`. -/
theorem squareArcParam_def :
    squareArcParam = fun t : ℝ ↦ squareArcParamBase (Int.fract (t / 8) * 8) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareArcParam`. -/
@[simp, grind =]
theorem squareArcParam_apply (t : ℝ) :
    squareArcParam t = squareArcParamBase (Int.fract (t / 8) * 8) := by rfl

/-- On `[0, 8)`, `squareArcParam` reduces directly to `squareArcParamBase`. -/
theorem squareArcParam_eq_base_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 8) :
    squareArcParam t = squareArcParamBase t := by
  have hfr : Int.fract (t / 8) = t / 8 :=
    Int.fract_eq_self.mpr ⟨div_nonneg ht.1 (by norm_num), (div_lt_one (by norm_num)).mpr ht.2⟩
  rw [squareArcParam_apply, hfr]
  ring_nf

/-- Periodicity `squareArcParam (t + 8) = squareArcParam t`. -/
theorem squareArcParam_add_eight (t : ℝ) : squareArcParam (t + 8) = squareArcParam t := by
  rw [squareArcParam_apply, squareArcParam_apply, add_div, div_self (by norm_num : (8 : ℝ) ≠ 0),
    Int.fract_add_one]

/-- Periodicity `squareArcParam (t - 8) = squareArcParam t`. -/
theorem squareArcParam_sub_eight (t : ℝ) : squareArcParam (t - 8) = squareArcParam t := by
  simpa using (squareArcParam_add_eight (t - 8)).symm

private lemma squareArcParamBase_mem_of_mem_Ico {u : ℝ} (hu0 : 0 ≤ u) (hu8 : u < 8) :
    squareArcParamBase u ∈ unitSquareBoundary := by
  rw [mem_unitSquareBoundary_iff]
  by_cases h2 : u < 2
  · rw [squareArcParamBase_eq_right h2.le]
    have hre : (1 + ((u - 1 : ℝ) : ℂ) * Complex.I).re = 1 := by simp
    have him : (1 + ((u - 1 : ℝ) : ℂ) * Complex.I).im = u - 1 := by simp
    rw [hre, him, abs_one]
    exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
  · by_cases h4 : u < 4
    · rw [squareArcParamBase_eq_top (not_lt.mp h2) h4.le]
      have hre : (((3 - u : ℝ) : ℂ) + Complex.I).re = 3 - u := by simp
      have him : (((3 - u : ℝ) : ℂ) + Complex.I).im = 1 := by simp
      rw [hre, him, abs_one]
      exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)
    · by_cases h6 : u < 6
      · rw [squareArcParamBase_eq_left (not_lt.mp h4) h6.le]
        have hre : (-1 + ((5 - u : ℝ) : ℂ) * Complex.I).re = -1 := by simp
        have him : (-1 + ((5 - u : ℝ) : ℂ) * Complex.I).im = 5 - u := by simp
        rw [hre, him, abs_neg, abs_one]
        exact max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)
      · rw [squareArcParamBase_eq_bottom (not_lt.mp h6)]
        have hre : (((u - 7 : ℝ) : ℂ) - Complex.I).re = u - 7 := by simp
        have him : (((u - 7 : ℝ) : ℂ) - Complex.I).im = -1 := by simp
        rw [hre, him, abs_neg, abs_one]
        exact max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- Every value `squareArcParam t` lies on `unitSquareBoundary`. -/
theorem squareArcParam_mem_unitSquareBoundary (t : ℝ) :
    squareArcParam t ∈ unitSquareBoundary := by
  rw [squareArcParam_apply]
  exact squareArcParamBase_mem_of_mem_Ico (mul_nonneg (Int.fract_nonneg _) (by norm_num))
    (by linarith [Int.fract_lt_one (t / 8)])

private lemma squareArcParamBase_eq_self_elim {t : ℝ} (_ht0 : 0 ≤ t) (_ht8 : t < 8) :
    ((squareArcParamBase t).re = 1 ∧ (squareArcParamBase t).im < 1 ∧
        t = (squareArcParamBase t).im + 1) ∨
      ((squareArcParamBase t).im = 1 ∧ -1 < (squareArcParamBase t).re ∧
        t = 3 - (squareArcParamBase t).re) ∨
      ((squareArcParamBase t).re = -1 ∧ -1 < (squareArcParamBase t).im ∧
        t = 5 - (squareArcParamBase t).im) ∨
      ((squareArcParamBase t).im = -1 ∧ (squareArcParamBase t).re < 1 ∧
        t = (squareArcParamBase t).re + 7) := by
  by_cases h2 : t < 2
  · rw [squareArcParamBase_eq_right h2.le]
    left; refine ⟨by simp, by simp; linarith, by simp⟩
  · by_cases h4 : t < 4
    · rw [squareArcParamBase_eq_top (not_lt.mp h2) h4.le]
      right; left; refine ⟨by simp, by simp; linarith, by simp⟩
    · by_cases h6 : t < 6
      · rw [squareArcParamBase_eq_left (not_lt.mp h4) h6.le]
        right; right; left; refine ⟨by simp, by simp; linarith, by simp⟩
      · rw [squareArcParamBase_eq_bottom (not_lt.mp h6)]
        right; right; right; refine ⟨by simp, by simp; linarith, by simp⟩

/-- `squareArcParam` maps `[0, 8)` bijectively onto `unitSquareBoundary`. -/
theorem bijOn_squareArcParam :
    Set.BijOn squareArcParam (Set.Ico (0 : ℝ) 8) unitSquareBoundary := by
  refine ⟨fun t _ ↦ squareArcParam_mem_unitSquareBoundary t, ?_, ?_⟩
  · intro t₁ ht₁ t₂ ht₂ hEq
    rw [squareArcParam_eq_base_of_mem_Ico ht₁, squareArcParam_eq_base_of_mem_Ico ht₂] at hEq
    rcases squareArcParamBase_eq_self_elim ht₁.1 ht₁.2 with
        ⟨hre1, him1, ht1⟩ | ⟨him1, hre1, ht1⟩ | ⟨hre1, him1, ht1⟩ | ⟨him1, hre1, ht1⟩ <;>
      rcases squareArcParamBase_eq_self_elim ht₂.1 ht₂.2 with
        ⟨hre2, him2, ht2⟩ | ⟨him2, hre2, ht2⟩ | ⟨hre2, him2, ht2⟩ | ⟨him2, hre2, ht2⟩
    all_goals rw [hEq] at *; linarith
  · intro z hz
    have hle := (mem_unitSquareBoundary_iff z).mp hz
    have hre_bd : -1 ≤ z.re ∧ z.re ≤ 1 := abs_le.mp (le_trans (le_max_left _ _) (le_of_eq hle))
    have him_bd : -1 ≤ z.im ∧ z.im ≤ 1 := abs_le.mp (le_trans (le_max_right _ _) (le_of_eq hle))
    have hcases : z.re = 1 ∨ z.re = -1 ∨ z.im = 1 ∨ z.im = -1 := by
      rcases max_eq_iff.mp hle with ⟨h, _⟩ | ⟨h, _⟩
      · rcases abs_eq zero_le_one |>.mp h with heq | heq
        · exact Or.inl heq
        · exact Or.inr (Or.inl heq)
      · rcases abs_eq zero_le_one |>.mp h with heq | heq
        · exact Or.inr (Or.inr (Or.inl heq))
        · exact Or.inr (Or.inr (Or.inr heq))
    by_cases hr1 : z.re = 1 ∧ z.im < 1
    · refine ⟨z.im + 1, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareArcParam_eq_base_of_mem_Ico ⟨by linarith, by linarith⟩,
        squareArcParamBase_eq_right (by linarith)]
      exact Complex.ext (by simp [hr1.1]) (by simp)
    · by_cases ht1 : z.im = 1 ∧ -1 < z.re
      · refine ⟨3 - z.re, ⟨by linarith, by linarith⟩, ?_⟩
        rw [squareArcParam_eq_base_of_mem_Ico ⟨by linarith, by linarith⟩,
          squareArcParamBase_eq_top (by linarith) (by linarith)]
        exact Complex.ext (by simp) (by simp [ht1.1])
      · by_cases hl1 : z.re = -1 ∧ -1 < z.im
        · refine ⟨5 - z.im, ⟨by linarith, by linarith⟩, ?_⟩
          rw [squareArcParam_eq_base_of_mem_Ico ⟨by linarith, by linarith⟩,
            squareArcParamBase_eq_left (by linarith) (by linarith)]
          exact Complex.ext (by simp [hl1.1]) (by simp)
        · have hb1 : z.im = -1 ∧ z.re < 1 := by
            push Not at hr1 ht1 hl1
            rcases hcases with h | h | h | h
            · have him1 : z.im = 1 := le_antisymm him_bd.2 (hr1 h)
              have hre1 : z.re = -1 := le_antisymm (ht1 him1) hre_bd.1
              linarith
            · exact ⟨le_antisymm (hl1 h) him_bd.1, by linarith⟩
            · have hre1 : z.re = -1 := le_antisymm (ht1 h) hre_bd.1
              exact ⟨le_antisymm (hl1 hre1) him_bd.1, by linarith⟩
            · refine ⟨h, lt_of_le_of_ne hre_bd.2 fun hre1 ↦ ?_⟩
              have him1 : 1 ≤ z.im := hr1 hre1
              linarith
          refine ⟨z.re + 7, ⟨by linarith, by linarith⟩, ?_⟩
          rw [squareArcParam_eq_base_of_mem_Ico ⟨by linarith, by linarith⟩,
            squareArcParamBase_eq_bottom (by linarith)]
          exact Complex.ext (by simp) (by simp [hb1.1])

/-- Half-period antipodal symmetry `squareArcParam (t + 4) = -squareArcParam t`. -/
theorem squareArcParam_add_four (t : ℝ) : squareArcParam (t + 4) = -squareArcParam t := by
  let u := Int.fract (t / 8) * 8
  have hu0 : 0 ≤ u := mul_nonneg (Int.fract_nonneg _) (by norm_num)
  have hu8 : u < 8 := by linarith [Int.fract_lt_one (t / 8)]
  have hdiv : (t + 4) / 8 = (⌊t / 8⌋ : ℤ) + (u / 8 + 1 / 2) := by
    have hfl : t / 8 = (⌊t / 8⌋ : ℤ) + Int.fract (t / 8) := (Int.floor_add_fract (t / 8)).symm
    dsimp only [u]; linarith
  have hfr : Int.fract ((t + 4) / 8) = Int.fract (u / 8 + 1 / 2) := by
    rw [hdiv, Int.fract_intCast_add]
  rw [squareArcParam_apply, squareArcParam_apply, hfr]
  change squareArcParamBase (Int.fract (u / 8 + 1 / 2) * 8) = -squareArcParamBase u
  by_cases hu4 : u < 4
  · have hfr' : Int.fract (u / 8 + 1 / 2) = u / 8 + 1 / 2 :=
      Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr', show (u / 8 + 1 / 2) * 8 = u + 4 by ring]
    by_cases hu2 : u < 2
    · rw [squareArcParamBase_eq_right hu2.le,
        squareArcParamBase_eq_left (by linarith) (by linarith)]
      exact Complex.ext (by simp) (by simp; ring)
    · rw [squareArcParamBase_eq_top (not_lt.mp hu2) hu4.le,
        squareArcParamBase_eq_bottom (by linarith)]
      exact Complex.ext (by simp; ring) (by simp)
  · have hu4' : 4 ≤ u := not_lt.mp hu4
    have hrew : u / 8 + 1 / 2 = (1 : ℤ) + (u / 8 - 1 / 2) := by norm_num; ring
    have hfr' : Int.fract (u / 8 + 1 / 2) = u / 8 - 1 / 2 := by
      rw [hrew, Int.fract_intCast_add]
      exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
    rw [hfr', show (u / 8 - 1 / 2) * 8 = u - 4 by ring]
    by_cases hu6 : u < 6
    · rw [squareArcParamBase_eq_left hu4' hu6.le, squareArcParamBase_eq_right (by linarith)]
      exact Complex.ext (by simp) (by simp; ring)
    · rw [squareArcParamBase_eq_bottom (not_lt.mp hu6),
        squareArcParamBase_eq_top (by linarith) (by linarith)]
      exact Complex.ext (by simp; ring) (by simp)

/-- On `[0, 8]`, `squareArcParam` agrees with `squareArcParamBase`. -/
theorem squareArcParam_eq_base_of_mem_Icc_le_eight {t : ℝ} (ht0 : 0 ≤ t) (ht8 : t ≤ 8) :
    squareArcParam t = squareArcParamBase t := by
  rcases lt_or_eq_of_le ht8 with hlt | rfl
  · exact squareArcParam_eq_base_of_mem_Ico ⟨ht0, hlt⟩
  · have h80 : squareArcParam 8 = squareArcParam 0 := by
      simp
    rw [h80, squareArcParam_eq_base_of_mem_Ico ⟨le_rfl, by norm_num⟩,
      squareArcParamBase_eq_right (by norm_num), squareArcParamBase_eq_bottom (by norm_num)]
    exact Complex.ext (by norm_num) (by norm_num)

/-- Unit-speed distance along the right edge `[0, 2]`. -/
theorem norm_squareArcParam_sub_of_mem_Icc_zero_two {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (0 : ℝ) 2) (h2 : t₂ ∈ Set.Icc (0 : ℝ) 2) :
    ‖squareArcParam t₁ - squareArcParam t₂‖ = |t₁ - t₂| := by
  rw [squareArcParam_eq_base_of_mem_Icc_le_eight h1.1 (h1.2.trans (by norm_num)),
    squareArcParam_eq_base_of_mem_Icc_le_eight h2.1 (h2.2.trans (by norm_num)),
    squareArcParamBase_eq_right h1.2, squareArcParamBase_eq_right h2.2]
  have heq : (1 + ((t₁ - 1 : ℝ) : ℂ) * Complex.I) - (1 + ((t₂ - 1 : ℝ) : ℂ) * Complex.I) =
      ((t₁ - t₂ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Unit-speed distance along the top edge `[2, 4]`. -/
theorem norm_squareArcParam_sub_of_mem_Icc_two_four {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (2 : ℝ) 4) (h2 : t₂ ∈ Set.Icc (2 : ℝ) 4) :
    ‖squareArcParam t₁ - squareArcParam t₂‖ = |t₁ - t₂| := by
  rw [squareArcParam_eq_base_of_mem_Icc_le_eight (by linarith [h1.1]) (h1.2.trans (by norm_num)),
    squareArcParam_eq_base_of_mem_Icc_le_eight (by linarith [h2.1]) (h2.2.trans (by norm_num)),
    squareArcParamBase_eq_top h1.1 h1.2, squareArcParamBase_eq_top h2.1 h2.2]
  have heq : (((3 - t₁ : ℝ) : ℂ) + Complex.I) - (((3 - t₂ : ℝ) : ℂ) + Complex.I) =
      ((t₂ - t₁ : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- Unit-speed distance along the left edge `[4, 6]`. -/
theorem norm_squareArcParam_sub_of_mem_Icc_four_six {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Icc (4 : ℝ) 6) (h2 : t₂ ∈ Set.Icc (4 : ℝ) 6) :
    ‖squareArcParam t₁ - squareArcParam t₂‖ = |t₁ - t₂| := by
  rw [squareArcParam_eq_base_of_mem_Icc_le_eight (by linarith [h1.1]) (h1.2.trans (by norm_num)),
    squareArcParam_eq_base_of_mem_Icc_le_eight (by linarith [h2.1]) (h2.2.trans (by norm_num)),
    squareArcParamBase_eq_left h1.1 h1.2, squareArcParamBase_eq_left h2.1 h2.2]
  have heq : (-1 + ((5 - t₁ : ℝ) : ℂ) * Complex.I) - (-1 + ((5 - t₂ : ℝ) : ℂ) * Complex.I) =
      ((t₂ - t₁ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [heq, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]

/-- Unit-speed distance along the bottom edge `[6, 8)`. -/
theorem norm_squareArcParam_sub_of_mem_Ico_six_eight {t₁ t₂ : ℝ}
    (h1 : t₁ ∈ Set.Ico (6 : ℝ) 8) (h2 : t₂ ∈ Set.Ico (6 : ℝ) 8) :
    ‖squareArcParam t₁ - squareArcParam t₂‖ = |t₁ - t₂| := by
  rw [squareArcParam_eq_base_of_mem_Ico ⟨by linarith [h1.1], h1.2⟩,
    squareArcParam_eq_base_of_mem_Ico ⟨by linarith [h2.1], h2.2⟩,
    squareArcParamBase_eq_bottom h1.1, squareArcParamBase_eq_bottom h2.1]
  have heq : (((t₁ - 7 : ℝ) : ℂ) - Complex.I) - (((t₂ - 7 : ℝ) : ℂ) - Complex.I) =
      ((t₁ - t₂ : ℝ) : ℂ) := by push_cast; ring
  rw [heq, Complex.norm_real, Real.norm_eq_abs]

end ArcLengthParam

/-! ### 3. Starshaped Radial-Angle Parametrization -/

section StarshapedRadialParam

/-- Radial scaling factor `(max |cos θ| |sin θ|)⁻¹` onto `unitSquareBoundary`. -/
noncomputable def squareRadialScale (θ : ℝ) : ℝ :=
  (max |Real.cos θ| |Real.sin θ|)⁻¹

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareRadialScale`. -/
theorem squareRadialScale_def :
    squareRadialScale = fun θ : ℝ ↦ (max |Real.cos θ| |Real.sin θ|)⁻¹ := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareRadialScale`. -/
@[simp, grind =]
theorem squareRadialScale_apply (θ : ℝ) :
    squareRadialScale θ = (max |Real.cos θ| |Real.sin θ|)⁻¹ := by rfl

/-- Uniform lower bound `1 / √2 ≤ max |cos θ| |sin θ|`. -/
theorem inv_sqrt_two_le_max_abs_cos_sin (θ : ℝ) :
    1 / Real.sqrt 2 ≤ max |Real.cos θ| |Real.sin θ| := by
  set M : ℝ := max |Real.cos θ| |Real.sin θ|
  have hM0 : 0 ≤ M := le_max_of_le_left (abs_nonneg _)
  have hc : Real.cos θ ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
  have hs : Real.sin θ ^ 2 ≤ M ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
  have hpy : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hsq : (1 / Real.sqrt 2) ^ 2 ≤ M ^ 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    linarith
  nlinarith

/-- Strict positivity `0 < max |cos θ| |sin θ|`. -/
theorem max_abs_cos_sin_pos (θ : ℝ) : 0 < max |Real.cos θ| |Real.sin θ| :=
  lt_of_lt_of_le (by positivity) (inv_sqrt_two_le_max_abs_cos_sin θ)

/-- Strict positivity `0 < squareRadialScale θ`. -/
theorem squareRadialScale_pos (θ : ℝ) : 0 < squareRadialScale θ := by
  rw [squareRadialScale_apply]
  exact inv_pos.mpr (max_abs_cos_sin_pos θ)

/-- Uniform upper bound `squareRadialScale θ ≤ √2`. -/
theorem squareRadialScale_le_sqrt_two (θ : ℝ) : squareRadialScale θ ≤ Real.sqrt 2 := by
  rw [squareRadialScale_apply]
  have h1 : (1 / Real.sqrt 2 : ℝ)⁻¹ = Real.sqrt 2 := by rw [one_div, inv_inv]
  rw [← h1]
  exact inv_anti₀ (by positivity) (inv_sqrt_two_le_max_abs_cos_sin θ)

/-- Starshaped radial-angle parametrization `squareRadialScale θ * exp (θ * I)` of
`unitSquareBoundary`. -/
noncomputable def squareRadialParam (θ : ℝ) : ℂ :=
  (squareRadialScale θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareRadialParam`. -/
theorem squareRadialParam_def :
    squareRadialParam =
      fun θ : ℝ ↦ (squareRadialScale θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareRadialParam`. -/
@[simp, grind =]
theorem squareRadialParam_apply (θ : ℝ) :
    squareRadialParam θ = (squareRadialScale θ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rfl

/-- Every value `squareRadialParam θ` lies on `unitSquareBoundary`. -/
theorem squareRadialParam_mem_unitSquareBoundary (θ : ℝ) :
    squareRadialParam θ ∈ unitSquareBoundary := by
  rw [mem_unitSquareBoundary_iff, squareRadialParam_apply]
  set r : ℝ := squareRadialScale θ
  have hr : 0 < r := squareRadialScale_pos θ
  have hre : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = r * Real.cos θ := by
    simp [Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have him : ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).im = r * Real.sin θ := by
    simp [Complex.mul_im, Complex.exp_ofReal_mul_I_im]
  rw [hre, him, abs_mul, abs_mul, abs_of_pos hr, ← mul_max_of_nonneg _ _ hr.le]
  dsimp only [r]
  rw [squareRadialScale_apply]
  exact inv_mul_cancel₀ (max_abs_cos_sin_pos θ).ne'

private lemma eq_of_exp_ofReal_mul_I_eq_Ico {α β : ℝ}
    (hα : α ∈ Set.Ico 0 (2 * Real.pi)) (hβ : β ∈ Set.Ico 0 (2 * Real.pi))
    (hexp : Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I)) :
    α = β := by
  rcases Complex.exp_eq_exp_iff_exists_int.mp hexp with ⟨k, hk⟩
  have him : α = β + (k : ℝ) * (2 * Real.pi) := by
    simpa [Complex.add_im, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hk_lt : k < 1 := by exact_mod_cast (show (k : ℝ) < 1 by nlinarith [hα.2, hβ.1])
  have hk_gt : (-1 : ℤ) < k := by exact_mod_cast (show (-1 : ℝ) < k by nlinarith [hα.1, hβ.2])
  have hk0 : k = 0 := by omega
  rw [hk0] at him
  norm_num at him
  exact him

/-- `squareRadialParam` maps `[0, 2π)` bijectively onto `unitSquareBoundary`. -/
theorem bijOn_squareRadialParam :
    Set.BijOn squareRadialParam (Set.Ico (0 : ℝ) (2 * Real.pi)) unitSquareBoundary := by
  refine ⟨fun θ _ ↦ squareRadialParam_mem_unitSquareBoundary θ, ?_, ?_⟩
  · intro θ₁ hθ₁ θ₂ hθ₂ hEq
    have hnorm := congrArg norm hEq
    simp only [squareRadialParam_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (squareRadialScale_pos _), Complex.norm_exp_ofReal_mul_I, mul_one] at hnorm
    rw [squareRadialParam_apply, squareRadialParam_apply, hnorm] at hEq
    have hsc : (squareRadialScale θ₂ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (squareRadialScale_pos θ₂).ne'
    exact eq_of_exp_ofReal_mul_I_eq_Ico hθ₁ hθ₂ (mul_left_cancel₀ hsc hEq)
  · intro z hz
    have hz0 : z ≠ 0 := by
      intro h0
      have hb := (mem_unitSquareBoundary_iff z).mp hz
      rw [h0] at hb
      norm_num at hb
    let φ : ℝ := Complex.arg z
    let θ : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
    have hφ_gt : -Real.pi < φ := Complex.neg_pi_lt_arg z
    have hφ_le : φ ≤ Real.pi := Complex.arg_le_pi z
    have hθ_mem : θ ∈ Set.Ico 0 (2 * Real.pi) := by
      dsimp only [θ]
      split_ifs with h0
      · exact ⟨h0, lt_of_le_of_lt hφ_le (by linarith [Real.pi_pos])⟩
      · exact ⟨by linarith, by linarith⟩
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp ((φ : ℂ) * Complex.I) := by
      dsimp only [θ]
      split_ifs
      · rfl
      · rw [Complex.ofReal_add, add_mul, Complex.exp_add,
          show ((2 * Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_two_pi_mul_I, mul_one]
    have hpolar : (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) = z := by
      rw [hexp]
      exact Complex.norm_mul_exp_arg_mul_I z
    have hre : z.re = ‖z‖ * Real.cos θ := by
      have h := congrArg Complex.re hpolar
      simpa [Complex.mul_re, Complex.exp_ofReal_mul_I_re] using h.symm
    have him : z.im = ‖z‖ * Real.sin θ := by
      have h := congrArg Complex.im hpolar
      simpa [Complex.mul_im, Complex.exp_ofReal_mul_I_im] using h.symm
    have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    have hbd : ‖z‖ * max |Real.cos θ| |Real.sin θ| = 1 := by
      have h1 := (mem_unitSquareBoundary_iff z).mp hz
      rw [hre, him, abs_mul, abs_mul, abs_of_pos hnorm_pos,
        ← mul_max_of_nonneg _ _ hnorm_pos.le] at h1
      exact h1
    have hsc : ‖z‖ = squareRadialScale θ := by
      rw [squareRadialScale_apply]
      exact eq_inv_of_mul_eq_one_left hbd
    refine ⟨θ, hθ_mem, ?_⟩
    rw [squareRadialParam_apply, ← hsc, hpolar]

end StarshapedRadialParam

/-! ### 4. Periodic Square Parameter Subdivisions and Sample Grids -/

section SquareSubdivisionAndGrid

/-- Strict arc-length parameter subdivision of `[0, 8)`. -/
def IsStrictSquareParams {n : ℕ} (τ : Fin (n + 1) → ℝ) : Prop :=
  StrictMono τ ∧ 0 ≤ τ 0 ∧ τ (Fin.last n) < 8

/-- Definitional expansion of `Papers.arxiv_2305_03677.IsStrictSquareParams`. -/
theorem isStrictSquareParams_def {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    IsStrictSquareParams τ = (StrictMono τ ∧ 0 ≤ τ 0 ∧ τ (Fin.last n) < 8) := by rfl

/-- Characterization of `Papers.arxiv_2305_03677.IsStrictSquareParams`. -/
@[simp, grind =]
theorem isStrictSquareParams_iff {n : ℕ} {τ : Fin (n + 1) → ℝ} :
    IsStrictSquareParams τ ↔ StrictMono τ ∧ 0 ≤ τ 0 ∧ τ (Fin.last n) < 8 := by rfl

/-- Strict monotonicity projection from `IsStrictSquareParams`. -/
theorem IsStrictSquareParams.strictMono {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (h : IsStrictSquareParams τ) : StrictMono τ := h.1

/-- Lower endpoint bound `0 ≤ τ 0` from `IsStrictSquareParams`. -/
theorem IsStrictSquareParams.zero_le {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (h : IsStrictSquareParams τ) : 0 ≤ τ 0 := h.2.1

/-- Upper endpoint bound `τ (Fin.last n) < 8` from `IsStrictSquareParams`. -/
theorem IsStrictSquareParams.last_lt {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (h : IsStrictSquareParams τ) : τ (Fin.last n) < 8 := h.2.2

/-- Upper arc-length endpoint of the `i`-th periodic segment on `[0, 8)`. -/
noncomputable def squareArcUpper {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  if h : i.1 + 1 < n + 1 then τ ⟨i.1 + 1, h⟩ else τ 0 + 8

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareArcUpper`. -/
theorem squareArcUpper_def {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    squareArcUpper τ i =
      if h : i.1 + 1 < n + 1 then τ ⟨i.1 + 1, h⟩ else τ 0 + 8 := by rfl

/-- Evaluation of `squareArcUpper` at a non-final index `i.1 + 1 < n + 1`. -/
@[simp, grind =]
theorem squareArcUpper_of_lt {n : ℕ} (τ : Fin (n + 1) → ℝ) {i : Fin (n + 1)}
    (hi : i.1 + 1 < n + 1) :
    squareArcUpper τ i = τ ⟨i.1 + 1, hi⟩ := by
  rw [squareArcUpper_def, dite_eq_left_of_eq_true (eq_true hi)]

/-- Evaluation of `squareArcUpper` at the wrap-around index `Fin.last n`. -/
@[simp, grind =]
theorem squareArcUpper_last {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    squareArcUpper τ (Fin.last n) = τ 0 + 8 := by
  rw [squareArcUpper_def, dite_eq_right_of_eq_false (eq_false (by simp))]

/-- Arc-length gap `squareArcUpper τ i - τ i` of the `i`-th periodic segment. -/
noncomputable def squareArcGap {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) : ℝ :=
  squareArcUpper τ i - τ i

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareArcGap`. -/
theorem squareArcGap_def {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    squareArcGap τ = fun i ↦ squareArcUpper τ i - τ i := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareArcGap`. -/
@[simp, grind =]
theorem squareArcGap_apply {n : ℕ} (τ : Fin (n + 1) → ℝ) (i : Fin (n + 1)) :
    squareArcGap τ i = squareArcUpper τ i - τ i := by rfl

/-- Every periodic square segment has strictly positive arc-length gap. -/
theorem squareArcGap_pos {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ)
    (i : Fin (n + 1)) : 0 < squareArcGap τ i := by
  rw [squareArcGap_apply, sub_pos, squareArcUpper_def]
  split_ifs with hi
  · exact hτ.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i.1))
  · have hilast : i = Fin.last n := Fin.ext (by simp only [Fin.val_last]; omega)
    rw [hilast]
    linarith [hτ.zero_le, hτ.last_lt]

/-- If `i < j`, then `squareArcUpper τ i ≤ τ j`. -/
theorem squareArcUpper_le_of_lt {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : StrictMono τ)
    {i j : Fin (n + 1)} (hij : i < j) : squareArcUpper τ i ≤ τ j := by
  have hi : i.1 + 1 < n + 1 := Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hij) j.2
  rw [squareArcUpper_of_lt τ hi]
  exact hτ.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hij))

/-- Unit-square boundary support node `squareArcParam (τ j)`. -/
noncomputable def squareNode {n : ℕ} (τ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : ℂ :=
  squareArcParam (τ j)

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareNode`. -/
theorem squareNode_def {n : ℕ} (τ : Fin (n + 1) → ℝ) :
    squareNode τ = fun j ↦ squareArcParam (τ j) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareNode`. -/
@[simp, grind =]
theorem squareNode_apply {n : ℕ} (τ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    squareNode τ j = squareArcParam (τ j) := by rfl

/-- Every `squareNode τ j` lies on `unitSquareBoundary`. -/
theorem squareNode_mem_unitSquareBoundary {n : ℕ} (τ : Fin (n + 1) → ℝ) (j : Fin (n + 1)) :
    squareNode τ j ∈ unitSquareBoundary :=
  squareArcParam_mem_unitSquareBoundary (τ j)

/-- The `p`-point equispaced periodic arc-length sample parameters inside
`(τ i, squareArcUpper τ i)`. -/
noncomputable def squareSampleParam {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) : ℝ :=
  τ ik.1 + (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * squareArcGap τ ik.1

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareSampleParam`. -/
theorem squareSampleParam_def {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ) :
    squareSampleParam τ p = fun ik ↦
      τ ik.1 + (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * squareArcGap τ ik.1 := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareSampleParam`. -/
@[simp, grind =]
theorem squareSampleParam_apply {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    squareSampleParam τ p ik =
      τ ik.1 + (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * squareArcGap τ ik.1 := by rfl

/-- Every sample parameter `squareSampleParam τ p ik` lies inside
`(τ ik.1, squareArcUpper τ ik.1)`. -/
theorem squareSampleParam_mem_Ioo {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ)
    (p : ℕ) (ik : Fin (n + 1) × Fin p) :
    squareSampleParam τ p ik ∈ Set.Ioo (τ ik.1) (squareArcUpper τ ik.1) := by
  have hgap : 0 < squareArcGap τ ik.1 := squareArcGap_pos hτ ik.1
  have hp_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hfrac_pos : 0 < ((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1) := by positivity
  have hfrac_lt : ((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1) < 1 :=
    (div_lt_one hp_pos).mpr (by exact_mod_cast Nat.succ_lt_succ ik.2.2)
  rw [squareSampleParam_apply, Set.mem_Ioo]
  refine ⟨by nlinarith, ?_⟩
  have hlt : (((ik.2.1 : ℝ) + 1) / ((p : ℝ) + 1)) * squareArcGap τ ik.1 < squareArcGap τ ik.1 := by
    nlinarith
  linarith [squareArcGap_apply τ ik.1]

/-- Every sample parameter lies strictly inside `(τ 0, τ 0 + 8)`. -/
theorem squareSampleParam_mem_Ioo_period {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : IsStrictSquareParams τ) (p : ℕ) (ik : Fin (n + 1) × Fin p) :
    squareSampleParam τ p ik ∈ Set.Ioo (τ 0) (τ 0 + 8) := by
  have hmem := squareSampleParam_mem_Ioo hτ p ik
  have hlo : τ 0 ≤ τ ik.1 := hτ.strictMono.monotone (Fin.zero_le ik.1)
  have hhi : squareArcUpper τ ik.1 ≤ τ 0 + 8 := by
    rw [squareArcUpper_def]
    split_ifs with hi
    · linarith [hτ.strictMono.monotone (Fin.le_last ⟨ik.1.1 + 1, hi⟩), hτ.zero_le, hτ.last_lt]
    · exact le_rfl
  exact ⟨lt_of_le_of_lt hlo hmem.1, lt_of_lt_of_le hmem.2 hhi⟩

/-- `squareSampleParam τ p` is injective. -/
theorem squareSampleParam_injective {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ)
    (p : ℕ) : Function.Injective (squareSampleParam τ p) := by
  intro a b hab
  rcases lt_trichotomy a.1 b.1 with hlt | heq | hgt
  · linarith [(squareSampleParam_mem_Ioo hτ p a).2, (squareSampleParam_mem_Ioo hτ p b).1,
      squareArcUpper_le_of_lt hτ.strictMono hlt]
  · rw [squareSampleParam_apply, squareSampleParam_apply, heq] at hab
    have hgap : squareArcGap τ b.1 ≠ 0 := (squareArcGap_pos hτ b.1).ne'
    have hp_ne : ((p : ℝ) + 1) ≠ 0 := by positivity
    have hdiv : ((a.2.1 : ℝ) + 1) / ((p : ℝ) + 1) = ((b.2.1 : ℝ) + 1) / ((p : ℝ) + 1) :=
      mul_right_cancel₀ hgap (by linarith)
    have hnat : (a.2.1 : ℝ) + 1 = (b.2.1 : ℝ) + 1 := (div_left_inj₀ hp_ne).mp hdiv
    exact Prod.ext heq (Fin.ext (by exact_mod_cast add_right_cancel hnat))
  · linarith [(squareSampleParam_mem_Ioo hτ p b).2, (squareSampleParam_mem_Ioo hτ p a).1,
      squareArcUpper_le_of_lt hτ.strictMono hgt]

/-- No sample parameter coincides with any support parameter `τ j`. -/
theorem squareSampleParam_ne_support {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ)
    (p : ℕ) (ik : Fin (n + 1) × Fin p) (j : Fin (n + 1)) :
    squareSampleParam τ p ik ≠ τ j := by
  have hmem := squareSampleParam_mem_Ioo hτ p ik
  rcases le_or_gt j ik.1 with hle | hlt
  · linarith [hτ.strictMono.monotone hle, hmem.1]
  · linarith [squareArcUpper_le_of_lt hτ.strictMono hlt, hmem.2]

private lemma eq_of_squareArcParam_eq_of_mem_Ico {c α β : ℝ}
    (hα : α ∈ Set.Ico c (c + 8)) (hβ : β ∈ Set.Ico c (c + 8))
    (hEq : squareArcParam α = squareArcParam β) : α = β := by
  have hα' : Int.fract (α / 8) * 8 ∈ Set.Ico (0 : ℝ) 8 :=
    ⟨mul_nonneg (Int.fract_nonneg _) (by norm_num), by linarith [Int.fract_lt_one (α / 8)]⟩
  have hβ' : Int.fract (β / 8) * 8 ∈ Set.Ico (0 : ℝ) 8 :=
    ⟨mul_nonneg (Int.fract_nonneg _) (by norm_num), by linarith [Int.fract_lt_one (β / 8)]⟩
  rw [squareArcParam_apply, squareArcParam_apply,
    ← squareArcParam_eq_base_of_mem_Ico hα', ← squareArcParam_eq_base_of_mem_Ico hβ'] at hEq
  have hfr : Int.fract (α / 8) = Int.fract (β / 8) := by
    have := bijOn_squareArcParam.injOn hα' hβ' hEq
    linarith
  have hdiff : α - β = 8 * ((⌊α / 8⌋ - ⌊β / 8⌋ : ℤ) : ℝ) := by
    have ha : α / 8 = (⌊α / 8⌋ : ℤ) + Int.fract (α / 8) := (Int.floor_add_fract (α / 8)).symm
    have hb : β / 8 = (⌊β / 8⌋ : ℤ) + Int.fract (β / 8) := (Int.floor_add_fract (β / 8)).symm
    push_cast
    linarith
  have hlt : ((⌊α / 8⌋ - ⌊β / 8⌋ : ℤ) : ℝ) < 1 := by linarith [hα.2, hβ.1]
  have hgt : (-1 : ℝ) < ((⌊α / 8⌋ - ⌊β / 8⌋ : ℤ) : ℝ) := by linarith [hα.1, hβ.2]
  have hk0 : (⌊α / 8⌋ - ⌊β / 8⌋ : ℤ) = 0 := by
    have h1 : ⌊α / 8⌋ - ⌊β / 8⌋ < 1 := by exact_mod_cast hlt
    have h2 : (-1 : ℤ) < ⌊α / 8⌋ - ⌊β / 8⌋ := by exact_mod_cast hgt
    omega
  rw [hk0] at hdiff
  norm_num at hdiff
  linarith

/-- The `p`-point periodic unit-square sample grid `squareArcParam (squareSampleParam τ p ik)`. -/
noncomputable def squareSampleGrid {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) : ℂ :=
  squareArcParam (squareSampleParam τ p ik)

/-- Definitional expansion of `Papers.arxiv_2305_03677.squareSampleGrid`. -/
theorem squareSampleGrid_def {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ) :
    squareSampleGrid τ p = fun ik ↦ squareArcParam (squareSampleParam τ p ik) := by rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2305_03677.squareSampleGrid`. -/
@[simp, grind =]
theorem squareSampleGrid_apply {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    squareSampleGrid τ p ik = squareArcParam (squareSampleParam τ p ik) := by rfl

/-- Every periodic square sample point lies on `unitSquareBoundary`. -/
theorem squareSampleGrid_mem_unitSquareBoundary {n : ℕ} (τ : Fin (n + 1) → ℝ) (p : ℕ)
    (ik : Fin (n + 1) × Fin p) :
    squareSampleGrid τ p ik ∈ unitSquareBoundary :=
  squareArcParam_mem_unitSquareBoundary _

/-- `squareNode τ` is injective when `IsStrictSquareParams τ`. -/
theorem squareNode_injective {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ) :
    Function.Injective (squareNode τ) := by
  intro i j hij
  have hmem : ∀ k : Fin (n + 1), τ k ∈ Set.Ico (τ 0) (τ 0 + 8) := fun k ↦
    ⟨hτ.strictMono.monotone (Fin.zero_le k), by linarith [hτ.strictMono.monotone (Fin.le_last k),
      hτ.zero_le, hτ.last_lt]⟩
  exact hτ.strictMono.injective (eq_of_squareArcParam_eq_of_mem_Ico (hmem i) (hmem j) hij)

/-- Node-injectivity projection from `IsStrictSquareParams`. -/
theorem IsStrictSquareParams.node_injective {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (h : IsStrictSquareParams τ) : Function.Injective (squareNode τ) :=
  squareNode_injective h

/-- `squareSampleGrid τ p` is injective on `Fin (n + 1) × Fin p`. -/
theorem squareSampleGrid_injective {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ)
    (p : ℕ) : Function.Injective (squareSampleGrid τ p) := by
  intro a b hab
  have ha := squareSampleParam_mem_Ioo_period hτ p a
  have hb := squareSampleParam_mem_Ioo_period hτ p b
  exact squareSampleParam_injective hτ p
    (eq_of_squareArcParam_eq_of_mem_Ico ⟨ha.1.le, ha.2⟩ ⟨hb.1.le, hb.2⟩ hab)

/-- Strict disjointness: no sample node of `squareSampleGrid τ p` equals any `squareNode τ j`. -/
theorem squareSampleGrid_ne_squareNode {n : ℕ} {τ : Fin (n + 1) → ℝ}
    (hτ : IsStrictSquareParams τ) (p : ℕ) (ik : Fin (n + 1) × Fin p) (j : Fin (n + 1)) :
    squareSampleGrid τ p ik ≠ squareNode τ j := by
  intro hEq
  have ha := squareSampleParam_mem_Ioo_period hτ p ik
  have hj : τ j ∈ Set.Ico (τ 0) (τ 0 + 8) :=
    ⟨hτ.strictMono.monotone (Fin.zero_le j), by linarith [hτ.strictMono.monotone (Fin.le_last j),
      hτ.zero_le, hτ.last_lt]⟩
  exact squareSampleParam_ne_support hτ p ik j
    (eq_of_squareArcParam_eq_of_mem_Ico ⟨ha.1.le, ha.2⟩ hj hEq)

/-- Exact cardinality `p * (n + 1)` of the periodic square sample grid image. -/
theorem card_image_squareSampleGrid {n : ℕ} {τ : Fin (n + 1) → ℝ} (hτ : IsStrictSquareParams τ)
    (p : ℕ) : (Finset.univ.image (squareSampleGrid τ p)).card = p * (n + 1) := by
  rw [Finset.card_image_of_injective _ (squareSampleGrid_injective hτ p),
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

end SquareSubdivisionAndGrid

end Papers.arxiv_2305_03677
