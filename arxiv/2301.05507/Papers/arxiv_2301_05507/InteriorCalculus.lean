module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Miralles-Dolz, Ander Gray, Edoardo
   Patelli, Scott Ferson, Vladik Kreinovich, Olga Kosheleva, "Correlation-Based And-Operations
   Can Be Copulas: A Proof", arXiv:2301.05507 (v1), https://arxiv.org/abs/2301.05507v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05507.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Interior Calculus and Mixed-Derivative Nonnegativity for `rawCorrAnd`

This module formalizes Parts 2°–4° of Miralles-Dolz, Gray, Patelli, Ferson, Kreinovich, and
Kosheleva (`arXiv:2301.05507v1`): exact first- and second-order partial derivatives of the
untruncated correlation formula `rawCorrAnd ρ a b` on `(0, 1)²`, nonnegativity of the mixed
partial derivative `∂²(rawCorrAnd ρ)/∂a∂b` on the untruncated interior region for both `ρ > 0`
and `ρ < 0`, and two-increasingness of `corrAnd ρ` on any interior rectangle wholly contained
in the untruncated region.

## Main declarations

* `Papers.arxiv_2301_05507.rawCorrAndDerivA`: exact partial derivative `∂(rawCorrAnd ρ)/∂a`.
* `Papers.arxiv_2301_05507.rawCorrAndMixedDeriv`: exact mixed partial derivative
  `∂²(rawCorrAnd ρ)/(∂a ∂b)`.
* `Papers.arxiv_2301_05507.hasDerivAt_rawCorrAnd_left`,
  `Papers.arxiv_2301_05507.hasDerivAt_rawCorrAndDerivA_right`: rigorous derivative formulas
  on `(0, 1)²`.
* `Papers.arxiv_2301_05507.rawCorrAndMixedDeriv_nonneg_of_pos`,
  `Papers.arxiv_2301_05507.rawCorrAndMixedDeriv_nonneg_of_neg`,
  `Papers.arxiv_2301_05507.rawCorrAndMixedDeriv_nonneg`: mixed-derivative nonnegativity
  across the untruncated region.
* `Papers.arxiv_2301_05507.rectVolOn_rawCorrAnd_nonneg_of_interior`,
  `Papers.arxiv_2301_05507.rectVolOn_corrAnd_nonneg_of_interior`: two-increasingness on
  interior rectangles contained in the untruncated region.

## Source correspondence

* Section 2, Part 2° (`main.tex:112-125`, `arXiv:2301.05507v1`): formulas (4b) and (5) for the
  first partial derivative and mixed partial derivative, and smooth two-increasingness reduction.
* Section 2, Part 3° (`main.tex:127-153`): mixed-derivative nonnegativity for `ρ > 0`,
  inequalities (6)–(16).
* Section 2, Part 4° (`main.tex:155-225`): mixed-derivative nonnegativity for `ρ < 0`,
  inequalities (17)–(38) covering `a > 1/2, b > 1/2` and `a < 1/2, b < 1/2`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Set

namespace Papers.arxiv_2301_05507

open ProbabilityTheory

/-! ### 1. Exact Partial and Mixed Derivatives on `(0, 1)²` -/

/-- Exact first partial derivative `∂(rawCorrAnd ρ)/∂a` on `(0, 1)²`, given by
`b + ρ * ((1 - 2 * a) / (2 * √(a * (1 - a)))) * √(b * (1 - b))`. -/
def rawCorrAndDerivA (ρ a b : ℝ) : ℝ :=
  b + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) * Real.sqrt (b * (1 - b))

/-- Definitional unfolding of `rawCorrAndDerivA`. -/
theorem rawCorrAndDerivA_def (ρ a b : ℝ) :
    rawCorrAndDerivA ρ a b =
      b + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) * Real.sqrt (b * (1 - b)) := (rfl)

/-- Exact mixed partial derivative `∂²(rawCorrAnd ρ)/(∂a ∂b)` on `(0, 1)²`, given by
`1 + ρ * ((1 - 2 * a) * (1 - 2 * b) / (4 * √(a * (1 - a) * b * (1 - b))))`. -/
def rawCorrAndMixedDeriv (ρ a b : ℝ) : ℝ :=
  1 + ρ * (((1 - 2 * a) * (1 - 2 * b)) / (4 * Real.sqrt (a * (1 - a) * b * (1 - b))))

/-- Definitional unfolding of `rawCorrAndMixedDeriv`. -/
theorem rawCorrAndMixedDeriv_def (ρ a b : ℝ) :
    rawCorrAndMixedDeriv ρ a b =
      1 + ρ * (((1 - 2 * a) * (1 - 2 * b)) / (4 * Real.sqrt (a * (1 - a) * b * (1 - b)))) :=
  (rfl)

/-- Coordinate symmetry of `rawCorrAndMixedDeriv`. -/
theorem rawCorrAndMixedDeriv_comm (ρ a b : ℝ) :
    rawCorrAndMixedDeriv ρ a b = rawCorrAndMixedDeriv ρ b a := by
  simp only [rawCorrAndMixedDeriv_def]
  have h1 : (1 - 2 * a) * (1 - 2 * b) = (1 - 2 * b) * (1 - 2 * a) := mul_comm _ _
  have h2 : a * (1 - a) * b * (1 - b) = b * (1 - b) * a * (1 - a) := by ring
  rw [h1, h2]

private lemma prod_one_sub_pos {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) : 0 < x * (1 - x) :=
  mul_pos hx.1 (sub_pos.mpr hx.2)

/-- First partial derivative of `rawCorrAnd ρ · b` with respect to `a ∈ (0, 1)` for
`b ∈ (0, 1)`. -/
theorem hasDerivAt_rawCorrAnd_left (ρ : ℝ) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x ↦ rawCorrAnd ρ x b) (rawCorrAndDerivA ρ a b) a := by
  have hfn : (fun x ↦ rawCorrAnd ρ x b) =
      fun x ↦ x * b + ρ * Real.sqrt (x * (1 - x) * b * (1 - b)) := by
    ext x; exact rawCorrAnd_def ρ x b
  rw [hfn, rawCorrAndDerivA_def]
  have ha_pos : 0 < a * (1 - a) := prod_one_sub_pos ha
  have hb_pos : 0 < b * (1 - b) := prod_one_sub_pos hb
  have hinner_pos : 0 < a * (1 - a) * b * (1 - b) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact mul_pos ha_pos hb_pos
  have hpoly : HasDerivAt (fun x : ℝ ↦ x * (1 - x) * b * (1 - b))
      ((1 - 2 * a) * b * (1 - b)) a := by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * (1 - x)) (1 * (1 - a) + a * (-1)) a :=
      HasDerivAt.mul (hasDerivAt_id a) ((hasDerivAt_id a).const_sub 1)
    have h2 : HasDerivAt (fun x : ℝ ↦ x * (1 - x) * (b * (1 - b)))
        ((1 * (1 - a) + a * (-1)) * (b * (1 - b))) a :=
      HasDerivAt.mul_const h1 (b * (1 - b))
    have hfun : (fun x : ℝ ↦ x * (1 - x) * b * (1 - b)) =
        fun x : ℝ ↦ x * (1 - x) * (b * (1 - b)) := by
      ext x; ring
    rw [hfun]
    convert h2 using 1
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x * (1 - x) * b * (1 - b)))
      (((1 - 2 * a) * b * (1 - b)) / (2 * Real.sqrt (a * (1 - a) * b * (1 - b)))) a :=
    hpoly.sqrt hinner_pos.ne'
  have hlin : HasDerivAt (fun x : ℝ ↦ x * b) (1 * b) a :=
    HasDerivAt.mul_const (hasDerivAt_id a) b
  have hsum : HasDerivAt (fun x : ℝ ↦ x * b + ρ * Real.sqrt (x * (1 - x) * b * (1 - b)))
      (1 * b + ρ * (((1 - 2 * a) * b * (1 - b)) /
        (2 * Real.sqrt (a * (1 - a) * b * (1 - b))))) a :=
    HasDerivAt.add hlin (HasDerivAt.const_mul ρ hsqrt)
  convert hsum using 1
  have hsplit : Real.sqrt (a * (1 - a) * b * (1 - b)) =
      Real.sqrt (a * (1 - a)) * Real.sqrt (b * (1 - b)) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact Real.sqrt_mul ha_pos.le (b * (1 - b))
  have hsq_b : Real.sqrt (b * (1 - b)) * Real.sqrt (b * (1 - b)) = b * (1 - b) :=
    Real.mul_self_sqrt hb_pos.le
  have hsa_ne : Real.sqrt (a * (1 - a)) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsb_ne : Real.sqrt (b * (1 - b)) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  rw [hsplit]
  field_simp [hsa_ne, hsb_ne]
  linear_combination ρ * (1 - 2 * a) * hsq_b

/-- Jointly continuous slices `a ↦ rawCorrAnd ρ a b` on any closed interval `[a₁, a₂]`. -/
theorem continuousOn_rawCorrAnd_left (ρ b a₁ a₂ : ℝ) :
    ContinuousOn (fun a ↦ rawCorrAnd ρ a b) (Icc a₁ a₂) :=
  ((continuous_rawCorrAnd ρ).comp (continuous_id.prodMk continuous_const)).continuousOn

/-- Mixed partial derivative `∂/∂b (rawCorrAndDerivA ρ a b)` on `(0, 1)²`. -/
theorem hasDerivAt_rawCorrAndDerivA_right (ρ : ℝ) {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1)
    (hb : b ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun y ↦ rawCorrAndDerivA ρ a y) (rawCorrAndMixedDeriv ρ a b) b := by
  have hfn : (fun y ↦ rawCorrAndDerivA ρ a y) = fun y ↦
      y + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) * Real.sqrt (y * (1 - y)) := by
    ext y; rfl
  rw [hfn, rawCorrAndMixedDeriv_def]
  have ha_pos : 0 < a * (1 - a) := prod_one_sub_pos ha
  have hb_pos : 0 < b * (1 - b) := prod_one_sub_pos hb
  have hpoly : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 - 2 * b) b := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * (1 - y)) (1 * (1 - b) + b * (-1)) b := by
      have := HasDerivAt.mul (hasDerivAt_id b) ((hasDerivAt_id b).const_sub 1)
      simpa [Pi.mul_def] using this
    convert h1 using 1
    ring
  have hsqrt : HasDerivAt (fun y : ℝ ↦ Real.sqrt (y * (1 - y)))
      ((1 - 2 * b) / (2 * Real.sqrt (b * (1 - b)))) b :=
    hpoly.sqrt hb_pos.ne'
  have hsum : HasDerivAt
      (fun y : ℝ ↦ y + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) *
        Real.sqrt (y * (1 - y)))
      (1 + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) *
        ((1 - 2 * b) / (2 * Real.sqrt (b * (1 - b))))) b :=
    HasDerivAt.add (hasDerivAt_id b)
      (HasDerivAt.const_mul (ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a))))) hsqrt)
  convert hsum using 1
  have hsplit : Real.sqrt (a * (1 - a) * b * (1 - b)) =
      Real.sqrt (a * (1 - a)) * Real.sqrt (b * (1 - b)) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact Real.sqrt_mul ha_pos.le (b * (1 - b))
  have hsa_ne : Real.sqrt (a * (1 - a)) ≠ 0 := (Real.sqrt_pos.mpr ha_pos).ne'
  have hsb_ne : Real.sqrt (b * (1 - b)) ≠ 0 := (Real.sqrt_pos.mpr hb_pos).ne'
  rw [hsplit]
  field_simp [hsa_ne, hsb_ne]
  ring

/-- Continuity of `b ↦ rawCorrAndDerivA ρ a b` on `[b₁, b₂]`. -/
theorem continuousOn_rawCorrAndDerivA_right (ρ a b₁ b₂ : ℝ) :
    ContinuousOn (rawCorrAndDerivA ρ a) (Icc b₁ b₂) := by
  have hfn : rawCorrAndDerivA ρ a = fun b ↦
      b + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) * Real.sqrt (b * (1 - b)) := by
    ext b; rfl
  rw [hfn]
  have hcont : Continuous fun b : ℝ ↦
      b + ρ * ((1 - 2 * a) / (2 * Real.sqrt (a * (1 - a)))) * Real.sqrt (b * (1 - b)) :=
    continuous_id.add
      (continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_id.mul (continuous_const.sub continuous_id))))
  exact hcont.continuousOn

/-! ### 2. Part 3°: Mixed-Derivative Nonnegativity for `ρ > 0` -/

/-- Part 3° (`main.tex:127-153`): for `0 < ρ` and `(a, b) ∈ (0, 1)²` with `a ≤ b`, if
`rawCorrAnd ρ a b ≤ a` then `0 ≤ rawCorrAndMixedDeriv ρ a b`. -/
theorem rawCorrAndMixedDeriv_nonneg_of_pos_le {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) (hab : a ≤ b)
    (hle : rawCorrAnd ρ a b ≤ a) :
    0 ≤ rawCorrAndMixedDeriv ρ a b := by
  rw [rawCorrAndMixedDeriv_def]
  have ha_pos : 0 < a * (1 - a) := prod_one_sub_pos ha
  have hb_pos : 0 < b * (1 - b) := prod_one_sub_pos hb
  have hprod_pos : 0 < a * (1 - a) * b * (1 - b) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]; exact mul_pos ha_pos hb_pos
  set S : ℝ := Real.sqrt (a * (1 - a) * b * (1 - b))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hprod_pos
  have hS_sq : S ^ 2 = a * (1 - a) * b * (1 - b) := Real.sq_sqrt hprod_pos.le
  rcases le_or_gt 0 ((1 - 2 * a) * (1 - 2 * b)) with hsign | hsign
  · have hterm : 0 ≤ ρ * (((1 - 2 * a) * (1 - 2 * b)) / (4 * S)) :=
      mul_nonneg hρ.le (div_nonneg hsign (by positivity))
    linarith
  · have ha_half : a < 1 / 2 := by
      by_contra hnot
      have h1 : 1 - 2 * a ≤ 0 := by linarith
      have h2 : 1 - 2 * b ≤ 0 := by linarith
      linarith [mul_nonneg_of_nonpos_of_nonpos h1 h2]
    have hb_half : 1 / 2 < b := by
      by_contra hnot
      have h1 : 0 < 1 - 2 * a := by linarith
      have h2 : 0 ≤ 1 - 2 * b := by linarith
      linarith [mul_nonneg h1.le h2]
    have h7 : ρ * S ≤ a * (1 - b) := by
      rw [rawCorrAnd_def] at hle
      linarith
    have hpos_factor : 0 < (1 - 2 * a) * (2 * b - 1) :=
      mul_pos (by linarith) (by linarith)
    have h14 : (1 - 2 * a) * (2 * b - 1) ≤ 4 * (1 - a) * b := by nlinarith
    have hmul14 : a * (1 - b) * ((1 - 2 * a) * (2 * b - 1)) ≤ 4 * S ^ 2 := by
      rw [hS_sq]
      have hab1 : 0 < a * (1 - b) := mul_pos ha.1 (sub_pos.mpr hb.2)
      calc
        a * (1 - b) * ((1 - 2 * a) * (2 * b - 1))
            ≤ a * (1 - b) * (4 * (1 - a) * b) := mul_le_mul_of_nonneg_left h14 hab1.le
        _ = 4 * (a * (1 - a) * b * (1 - b)) := by ring
    have hbound : ρ * ((1 - 2 * a) * (2 * b - 1)) * S ≤ 4 * S * S := by
      calc
        ρ * ((1 - 2 * a) * (2 * b - 1)) * S
            = (ρ * S) * ((1 - 2 * a) * (2 * b - 1)) := by ring
        _ ≤ (a * (1 - b)) * ((1 - 2 * a) * (2 * b - 1)) :=
            mul_le_mul_of_nonneg_right h7 hpos_factor.le
        _ ≤ 4 * S ^ 2 := hmul14
        _ = 4 * S * S := by ring
    have hnum : ρ * ((1 - 2 * a) * (2 * b - 1)) ≤ 4 * S :=
      le_of_mul_le_mul_right hbound hS_pos
    have hid : 1 + ρ * (((1 - 2 * a) * (1 - 2 * b)) / (4 * S)) =
        (4 * S - ρ * ((1 - 2 * a) * (2 * b - 1))) / (4 * S) := by
      field_simp [hS_pos.ne']
      ring
    rw [hid]
    exact div_nonneg (sub_nonneg.mpr hnum) (by positivity)

/-- Part 3° (`main.tex:121,127-153`): for `0 < ρ` and `(a, b) ∈ (0, 1)²`, if
`rawCorrAnd ρ a b ≤ min a b` then `0 ≤ rawCorrAndMixedDeriv ρ a b`. -/
theorem rawCorrAndMixedDeriv_nonneg_of_pos {ρ a b : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hle : rawCorrAnd ρ a b ≤ min a b) :
    0 ≤ rawCorrAndMixedDeriv ρ a b := by
  rcases le_total a b with hab | hba
  · exact rawCorrAndMixedDeriv_nonneg_of_pos_le hρ ha hb hab (hle.trans (min_le_left _ _))
  · rw [rawCorrAndMixedDeriv_comm]
    rw [rawCorrAnd_comm, min_comm] at hle
    exact rawCorrAndMixedDeriv_nonneg_of_pos_le hρ hb ha hba (hle.trans (min_le_left _ _))

/-! ### 3. Part 4°: Mixed-Derivative Nonnegativity for `ρ < 0` -/

/-- Part 4.1° (`main.tex:166-193`): for `a, b ∈ (1/2, 1)`, if
`a + b - 1 ≤ rawCorrAnd ρ a b` then `0 ≤ rawCorrAndMixedDeriv ρ a b`. -/
theorem rawCorrAndMixedDeriv_nonneg_of_neg_gt_half {ρ a b : ℝ}
    (ha_lo : 1 / 2 < a) (ha_hi : a < 1) (hb_lo : 1 / 2 < b) (hb_hi : b < 1)
    (hge : a + b - 1 ≤ rawCorrAnd ρ a b) :
    0 ≤ rawCorrAndMixedDeriv ρ a b := by
  rw [rawCorrAndMixedDeriv_def]
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, ha_hi⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, hb_hi⟩
  have hprod_pos : 0 < a * (1 - a) * b * (1 - b) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact mul_pos (prod_one_sub_pos ha) (prod_one_sub_pos hb)
  set S : ℝ := Real.sqrt (a * (1 - a) * b * (1 - b))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hprod_pos
  have hS_sq : S ^ 2 = a * (1 - a) * b * (1 - b) := Real.sq_sqrt hprod_pos.le
  have h18 : (-ρ) * S ≤ (1 - a) * (1 - b) := by
    rw [rawCorrAnd_def] at hge
    linarith
  have hpos_factor : 0 < (2 * a - 1) * (2 * b - 1) :=
    mul_pos (by linarith) (by linarith)
  have h25 : (2 * a - 1) * (2 * b - 1) ≤ 4 * a * b := by nlinarith
  have hmul25 : (1 - a) * (1 - b) * ((2 * a - 1) * (2 * b - 1)) ≤ 4 * S ^ 2 := by
    rw [hS_sq]
    have hnonneg : 0 ≤ (1 - a) * (1 - b) :=
      mul_nonneg (sub_nonneg.mpr ha_hi.le) (sub_nonneg.mpr hb_hi.le)
    calc
      (1 - a) * (1 - b) * ((2 * a - 1) * (2 * b - 1))
          ≤ (1 - a) * (1 - b) * (4 * a * b) := mul_le_mul_of_nonneg_left h25 hnonneg
      _ = 4 * (a * (1 - a) * b * (1 - b)) := by ring
  have hbound : (-ρ) * ((2 * a - 1) * (2 * b - 1)) * S ≤ 4 * S * S := by
    calc
      (-ρ) * ((2 * a - 1) * (2 * b - 1)) * S
          = ((-ρ) * S) * ((2 * a - 1) * (2 * b - 1)) := by ring
      _ ≤ ((1 - a) * (1 - b)) * ((2 * a - 1) * (2 * b - 1)) :=
          mul_le_mul_of_nonneg_right h18 hpos_factor.le
      _ ≤ 4 * S ^ 2 := hmul25
      _ = 4 * S * S := by ring
  have hnum : (-ρ) * ((2 * a - 1) * (2 * b - 1)) ≤ 4 * S :=
    le_of_mul_le_mul_right hbound hS_pos
  have hid : 1 + ρ * (((1 - 2 * a) * (1 - 2 * b)) / (4 * S)) =
      (4 * S - (-ρ) * ((2 * a - 1) * (2 * b - 1))) / (4 * S) := by
    field_simp [hS_pos.ne']
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hnum) (by positivity)

/-- Part 4.2° (`main.tex:196-221`): for `a, b ∈ (0, 1/2)`, if
`0 ≤ rawCorrAnd ρ a b` then `0 ≤ rawCorrAndMixedDeriv ρ a b`. -/
theorem rawCorrAndMixedDeriv_nonneg_of_neg_lt_half {ρ a b : ℝ}
    (ha_lo : 0 < a) (ha_hi : a < 1 / 2) (hb_lo : 0 < b) (hb_hi : b < 1 / 2)
    (hge : 0 ≤ rawCorrAnd ρ a b) :
    0 ≤ rawCorrAndMixedDeriv ρ a b := by
  rw [rawCorrAndMixedDeriv_def]
  have ha : a ∈ Ioo (0 : ℝ) 1 := ⟨ha_lo, by linarith⟩
  have hb : b ∈ Ioo (0 : ℝ) 1 := ⟨hb_lo, by linarith⟩
  have hprod_pos : 0 < a * (1 - a) * b * (1 - b) := by
    rw [mul_assoc (a * (1 - a)) b (1 - b)]
    exact mul_pos (prod_one_sub_pos ha) (prod_one_sub_pos hb)
  set S : ℝ := Real.sqrt (a * (1 - a) * b * (1 - b))
  have hS_pos : 0 < S := Real.sqrt_pos.mpr hprod_pos
  have hS_sq : S ^ 2 = a * (1 - a) * b * (1 - b) := Real.sq_sqrt hprod_pos.le
  have h29 : (-ρ) * S ≤ a * b := by
    rw [rawCorrAnd_def] at hge
    linarith
  have hpos_factor : 0 < (1 - 2 * a) * (1 - 2 * b) :=
    mul_pos (by linarith) (by linarith)
  have h36 : (1 - 2 * a) * (1 - 2 * b) ≤ 4 * (1 - a) * (1 - b) := by nlinarith
  have hmul36 : a * b * ((1 - 2 * a) * (1 - 2 * b)) ≤ 4 * S ^ 2 := by
    rw [hS_sq]
    have hnonneg : 0 ≤ a * b := mul_nonneg ha_lo.le hb_lo.le
    calc
      a * b * ((1 - 2 * a) * (1 - 2 * b))
          ≤ a * b * (4 * (1 - a) * (1 - b)) := mul_le_mul_of_nonneg_left h36 hnonneg
      _ = 4 * (a * (1 - a) * b * (1 - b)) := by ring
  have hbound : (-ρ) * ((1 - 2 * a) * (1 - 2 * b)) * S ≤ 4 * S * S := by
    calc
      (-ρ) * ((1 - 2 * a) * (1 - 2 * b)) * S
          = ((-ρ) * S) * ((1 - 2 * a) * (1 - 2 * b)) := by ring
      _ ≤ (a * b) * ((1 - 2 * a) * (1 - 2 * b)) :=
          mul_le_mul_of_nonneg_right h29 hpos_factor.le
      _ ≤ 4 * S ^ 2 := hmul36
      _ = 4 * S * S := by ring
  have hnum : (-ρ) * ((1 - 2 * a) * (1 - 2 * b)) ≤ 4 * S :=
    le_of_mul_le_mul_right hbound hS_pos
  have hid : 1 + ρ * (((1 - 2 * a) * (1 - 2 * b)) / (4 * S)) =
      (4 * S - (-ρ) * ((1 - 2 * a) * (1 - 2 * b))) / (4 * S) := by
    field_simp [hS_pos.ne']
    ring
  rw [hid]
  exact div_nonneg (sub_nonneg.mpr hnum) (by positivity)

/-- Part 4° (`main.tex:155-225`): for `ρ < 0` and `(a, b) ∈ (0, 1)²`, if
`max (a + b - 1) 0 ≤ rawCorrAnd ρ a b` then `0 ≤ rawCorrAndMixedDeriv ρ a b`. -/
theorem rawCorrAndMixedDeriv_nonneg_of_neg {ρ a b : ℝ} (hρ : ρ < 0)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hge : max (a + b - 1) 0 ≤ rawCorrAnd ρ a b) :
    0 ≤ rawCorrAndMixedDeriv ρ a b := by
  rcases lt_trichotomy a (1 / 2) with ha_lt | rfl | ha_gt
  · rcases lt_trichotomy b (1 / 2) with hb_lt | rfl | hb_gt
    · exact rawCorrAndMixedDeriv_nonneg_of_neg_lt_half ha.1 ha_lt hb.1 hb_lt
        ((le_max_right _ _).trans hge)
    · rw [rawCorrAndMixedDeriv_def]; norm_num
    · rw [rawCorrAndMixedDeriv_def]
      have hprod_nonpos : (1 - 2 * a) * (1 - 2 * b) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hterm : 0 ≤ ρ * (((1 - 2 * a) * (1 - 2 * b)) /
          (4 * Real.sqrt (a * (1 - a) * b * (1 - b)))) :=
        mul_nonneg_of_nonpos_of_nonpos hρ.le
          (div_nonpos_of_nonpos_of_nonneg hprod_nonpos (by positivity))
      linarith
  · rw [rawCorrAndMixedDeriv_def]; norm_num
  · rcases lt_trichotomy b (1 / 2) with hb_lt | rfl | hb_gt
    · rw [rawCorrAndMixedDeriv_def]
      have hprod_nonpos : (1 - 2 * a) * (1 - 2 * b) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      have hterm : 0 ≤ ρ * (((1 - 2 * a) * (1 - 2 * b)) /
          (4 * Real.sqrt (a * (1 - a) * b * (1 - b)))) :=
        mul_nonneg_of_nonpos_of_nonpos hρ.le
          (div_nonpos_of_nonpos_of_nonneg hprod_nonpos (by positivity))
      linarith
    · rw [rawCorrAndMixedDeriv_def]; norm_num
    · exact rawCorrAndMixedDeriv_nonneg_of_neg_gt_half ha_gt ha.2 hb_gt hb.2
        ((le_max_left _ _).trans hge)

/-- Combined Parts 3°–4°: for any `ρ : ℝ` and `(a, b) ∈ (0, 1)²` satisfying the Fréchet bounds
`max (a + b - 1) 0 ≤ rawCorrAnd ρ a b ≤ min a b`, we have `0 ≤ rawCorrAndMixedDeriv ρ a b`. -/
theorem rawCorrAndMixedDeriv_nonneg {ρ a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (hlo : max (a + b - 1) 0 ≤ rawCorrAnd ρ a b) (hhi : rawCorrAnd ρ a b ≤ min a b) :
    0 ≤ rawCorrAndMixedDeriv ρ a b := by
  rcases lt_trichotomy ρ 0 with hneg | rfl | hpos
  · exact rawCorrAndMixedDeriv_nonneg_of_neg hneg ha hb hlo
  · rw [rawCorrAndMixedDeriv_def]; norm_num
  · exact rawCorrAndMixedDeriv_nonneg_of_pos hpos ha hb hhi

/-! ### 4. Two-Increasingness on Untruncated Interior Rectangles -/

/-- On any interior rectangle `[a₁, a₂] × [b₁, b₂] ⊆ (0, 1)²` throughout which
`max (a + b - 1) 0 ≤ rawCorrAnd ρ a b ≤ min a b`, `rectVolOn (rawCorrAnd ρ)` is
nonnegative. -/
theorem rectVolOn_rawCorrAnd_nonneg_of_interior {ρ a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ < 1)
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ < 1)
    (hmem : ∀ a ∈ Icc a₁ a₂, ∀ b ∈ Icc b₁ b₂,
      max (a + b - 1) 0 ≤ rawCorrAnd ρ a b ∧ rawCorrAnd ρ a b ≤ min a b) :
    0 ≤ rectVolOn (rawCorrAnd ρ) a₁ a₂ b₁ b₂ := by
  refine rectVolOn_nonneg_of_mixedDeriv_nonneg ha hb
    (fun b _ ↦ continuousOn_rawCorrAnd_left ρ b a₁ a₂)
    (fun b hb_cc a ha_oo ↦ hasDerivAt_rawCorrAnd_left ρ
      ⟨lt_trans ha₁ ha_oo.1, lt_trans ha_oo.2 ha₂⟩
      ⟨lt_of_lt_of_le hb₁ hb_cc.1, lt_of_le_of_lt hb_cc.2 hb₂⟩)
    (fun a _ ↦ continuousOn_rawCorrAndDerivA_right ρ a b₁ b₂)
    (fun a ha_oo b hb_oo ↦ hasDerivAt_rawCorrAndDerivA_right ρ
      ⟨lt_trans ha₁ ha_oo.1, lt_trans ha_oo.2 ha₂⟩
      ⟨lt_trans hb₁ hb_oo.1, lt_trans hb_oo.2 hb₂⟩)
    fun a ha_oo b hb_oo ↦ ?_
  have hab := hmem a ⟨ha_oo.1.le, ha_oo.2.le⟩ b ⟨hb_oo.1.le, hb_oo.2.le⟩
  exact rawCorrAndMixedDeriv_nonneg
    ⟨lt_trans ha₁ ha_oo.1, lt_trans ha_oo.2 ha₂⟩
    ⟨lt_trans hb₁ hb_oo.1, lt_trans hb_oo.2 hb₂⟩
    hab.1 hab.2

/-- Consequently, on any interior rectangle `[a₁, a₂] × [b₁, b₂] ⊆ (0, 1)²` wholly contained
in the untruncated region, `0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂`. -/
theorem rectVolOn_corrAnd_nonneg_of_interior {ρ a₁ a₂ b₁ b₂ : ℝ}
    (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂) (ha₂ : a₂ < 1)
    (hb₁ : 0 < b₁) (hb : b₁ ≤ b₂) (hb₂ : b₂ < 1)
    (hmem : ∀ a ∈ Icc a₁ a₂, ∀ b ∈ Icc b₁ b₂,
      max (a + b - 1) 0 ≤ rawCorrAnd ρ a b ∧ rawCorrAnd ρ a b ≤ min a b) :
    0 ≤ rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ := by
  have heq : ∀ a ∈ Icc a₁ a₂, ∀ b ∈ Icc b₁ b₂, corrAnd ρ a b = rawCorrAnd ρ a b := by
    intro a ha_cc b hb_cc
    rw [corrAnd_def]
    exact truncOp_of_mem (hmem a ha_cc b hb_cc).1 (hmem a ha_cc b hb_cc).2
  have hvol : rectVolOn (corrAnd ρ) a₁ a₂ b₁ b₂ = rectVolOn (rawCorrAnd ρ) a₁ a₂ b₁ b₂ := by
    rw [rectVolOn_def, rectVolOn_def,
      heq a₂ (right_mem_Icc.mpr ha) b₂ (right_mem_Icc.mpr hb),
      heq a₂ (right_mem_Icc.mpr ha) b₁ (left_mem_Icc.mpr hb),
      heq a₁ (left_mem_Icc.mpr ha) b₂ (right_mem_Icc.mpr hb),
      heq a₁ (left_mem_Icc.mpr ha) b₁ (left_mem_Icc.mpr hb)]
  rw [hvol]
  exact rectVolOn_rawCorrAnd_nonneg_of_interior ha₁ ha ha₂ hb₁ hb hb₂ hmem

end Papers.arxiv_2301_05507
