module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Milutin Obradović and Nikola Tuneski, "On a special class of Schwartz functions", arXiv:2311.06277v1
(submitted 2023-10-26), https://arxiv.org/abs/2311.06277v1. Original paper copyright (c) 2023
Milutin Obradović and Nikola Tuneski, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical definitions,
statements, and proofs translated and formalized in Lean 4 (with standard errata repairs); no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2311_06277.Estimates

/-!
# Source Statement Discrepancy Witnesses for `arXiv:2311.06277`

This module formalizes concrete counterexamples on genuine functions in `Complex.IsSchwarzMap`
($\mathcal{B}_0$) and `Complex.IsSchwarzDerivMap` ($\mathcal{B}'_0$) witnessing the four
compiled-source statement and calculation discrepancies in Milutin Obradović and Nikola Tuneski,
*On a special class of Schwartz functions* (`arXiv:2311.06277`).

## Main declarations

- `Papers.arxiv_2311_06277.not_isSchwarzDerivMap_id_mul_deriv_z_sq`,
  `not_forall_isSchwarzMap_isSchwarzDerivMap_id_mul_deriv`: refutation of the
  reversed inclusion statement `ω ∈ B₀ → z * deriv ω z ∈ B'₀` via `z ↦ z ^ 2`.
- `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv_four_fifths_theorem1_misprint`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem1_misprint`: refutation of the
  intermediate bound with `+ ‖c₂‖ * ‖c₂‖` in place of `+ ‖c₁‖ * ‖c₂‖` via
  `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv (4 / 5)`.
- `Papers.arxiv_2311_06277.half_sq_refutes_theorem3_printed_eq7`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem3_printed_eq7`,
  `Papers.arxiv_2311_06277.half_sq_refutes_theorem3_printed_proof`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem3_printed_proof`: refutations of the
  printed constants `1 / 42` and `2 + |c₁|^2` in the bound on `‖c₁ * c₃ - c₂ ^ 2‖` via
  `z ↦ z ^ 2 / 2`.
- `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv_half_refutes_sixth_coeff`,
  `Papers.arxiv_2311_06277.not_forall_unit_interval_schwarzExtremalThreeDeriv_sixth_coeff`:
  verification that `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv (1 / 2)` has `c₆ = 0` and
  `c₇ = -(3 / 56)` rather than `c₆ = -(1 / 6) * |c₁| * (1 - |c₁|²)`.

## Source correspondence

In `main.tex` (`lines 189–398`):

- Section 1 (`line 214`): `Papers.arxiv_2311_06277.not_isSchwarzDerivMap_id_mul_deriv_z_sq`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzMap_isSchwarzDerivMap_id_mul_deriv`.
- Proof of Theorem 1 (`line 252`):
  `Papers.arxiv_2311_06277.schwarzExtremalTwoDeriv_four_fifths_theorem1_misprint`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem1_misprint`.
- Theorem 3 (Eq. (7), `line 321`) and proof (`line 333`):
  `Papers.arxiv_2311_06277.half_sq_refutes_theorem3_printed_eq7`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem3_printed_eq7`,
  `Papers.arxiv_2311_06277.half_sq_refutes_theorem3_printed_proof`,
  `Papers.arxiv_2311_06277.not_forall_isSchwarzDerivMap_theorem3_printed_proof`.
- Theorem 5 (`line 390`):
  `Papers.arxiv_2311_06277.schwarzExtremalThreeDeriv_half_refutes_sixth_coeff`,
  `Papers.arxiv_2311_06277.not_forall_unit_interval_schwarzExtremalThreeDeriv_sixth_coeff`.
-/

public section

open Complex

namespace Papers.arxiv_2311_06277

/-! ### Discrepancy 1: reversed inclusion `ω ∈ B₀ → z * ω'(z) ∈ B'₀` (`main.tex:214`) -/

section ReversedInclusion

/-- The function `z ↦ z * deriv (fun w : ℂ ↦ w ^ 2) z` does not belong to
`Complex.IsSchwarzDerivMap`, even though `z ↦ z ^ 2` belongs to `Complex.IsSchwarzMap`. -/
theorem not_isSchwarzDerivMap_id_mul_deriv_z_sq :
    ¬ IsSchwarzDerivMap (fun z : ℂ ↦ z * deriv (fun w : ℂ ↦ w ^ 2) z) := by
  intro h
  have hfun : (fun z : ℂ ↦ z * deriv (fun w : ℂ ↦ w ^ 2) z) = fun z : ℂ ↦ 2 * z ^ 2 := by
    ext z
    rw [(hasDerivAt_pow 2 z).deriv]
    simp only [Nat.cast_ofNat]
    ring
  rw [hfun] at h
  have hz : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [_root_.mem_ball_zero_iff]
    norm_num
  have hle := h.norm_deriv_le_one hz
  have hd : deriv (fun z : ℂ ↦ 2 * z ^ 2) (1 / 2 : ℂ) = 2 := by
    have hhas : HasDerivAt (fun z : ℂ ↦ 2 * z ^ 2) (2 * ((2 : ℂ) * (1 / 2 : ℂ) ^ 1))
        (1 / 2 : ℂ) := (hasDerivAt_pow 2 (1 / 2 : ℂ)).const_mul 2
    rw [hhas.deriv]
    norm_num
  rw [hd] at hle
  norm_num at hle

/-- There exists `ω ∈ Complex.IsSchwarzMap` such that `z ↦ z * deriv ω z` does not belong to
`Complex.IsSchwarzDerivMap`. -/
theorem not_forall_isSchwarzMap_isSchwarzDerivMap_id_mul_deriv :
    ¬ ∀ ω : ℂ → ℂ, IsSchwarzMap ω → IsSchwarzDerivMap (fun z ↦ z * deriv ω z) :=
  fun h ↦ not_isSchwarzDerivMap_id_mul_deriv_z_sq (h _ isSchwarzMap_z_sq)

end ReversedInclusion

/-! ### Discrepancy 2: misprinted `+ |c₂||c₂|` term in proof of Theorem 1 (`main.tex:252`) -/

section Theorem1Misprint

/-- The extremal function `Complex.schwarzExtremalTwoDeriv (4 / 5)` belongs to
`Complex.IsSchwarzDerivMap` and exceeds the misprinted bound with `‖c₂‖ * ‖c₂‖` in place of
`‖c₁‖ * ‖c₂‖` for both `‖c₃ - c₁ * c₂‖` and `‖c₃‖ + ‖c₁‖ * ‖c₂‖` (`321 / 2500 < 6 / 25`). -/
theorem schwarzExtremalTwoDeriv_four_fifths_theorem1_misprint :
    IsSchwarzDerivMap (schwarzExtremalTwoDeriv (4 / 5)) ∧
      (1 / 3 : ℝ) * (1 - ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1‖ ^ 2 -
        4 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ ^ 2 /
          (1 + ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1‖)) +
        ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ *
          ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ <
        ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 3 -
          taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1 *
            taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ ∧
      (1 / 3 : ℝ) * (1 - ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1‖ ^ 2 -
        4 * ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ ^ 2 /
          (1 + ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1‖)) +
        ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ *
          ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ <
        ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 3‖ +
          ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1‖ *
            ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ := by
  have ha : |(4 / 5 : ℝ)| ≤ 1 := by norm_num
  have hω : IsSchwarzDerivMap (schwarzExtremalTwoDeriv (4 / 5)) :=
    isSchwarzDerivMap_schwarzExtremalTwoDeriv ha
  have hc1 : ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1‖ = 4 / 5 :=
    norm_taylorCoeffZero_schwarzExtremalTwoDeriv_one (by norm_num) (by norm_num)
  have hc2 : ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ = 9 / 50 := by
    rw [taylorCoeffZero_schwarzExtremalTwoDeriv_two ha]
    have hval : (1 - ((4 / 5 : ℝ) : ℂ) ^ 2) / 2 = ((9 / 50 : ℝ) : ℂ) := by norm_num
    rw [hval, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hc3 : ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 3‖ = 12 / 125 := by
    rw [taylorCoeffZero_schwarzExtremalTwoDeriv_three ha]
    have hval : -((4 / 5 : ℝ) : ℂ) * (1 - ((4 / 5 : ℝ) : ℂ) ^ 2) / 3 =
        ((- (12 / 125 : ℝ) : ℝ) : ℂ) := by norm_num
    rw [hval, Complex.norm_real, norm_neg, Real.norm_of_nonneg (by norm_num)]
  have hdiff : ‖taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 3 -
      taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 1 *
        taylorCoeffZero (schwarzExtremalTwoDeriv (4 / 5)) 2‖ = 6 / 25 := by
    rw [norm_taylorCoeffZero_three_sub_mul_schwarzExtremalTwoDeriv (by norm_num) (by norm_num)]
    norm_num
  refine ⟨hω, ?_, ?_⟩
  · rw [hc1, hc2, hdiff]
    norm_num
  · rw [hc1, hc2, hc3]
    norm_num

/-- The inequality obtained by replacing `‖c₁‖ * ‖c₂‖` with `‖c₂‖ * ‖c₂‖` in the bound on
`‖c₃ - c₁ * c₂‖` fails on `Complex.IsSchwarzDerivMap`. -/
theorem not_forall_isSchwarzDerivMap_theorem1_misprint :
    ¬ ∀ ω : ℂ → ℂ, IsSchwarzDerivMap ω →
      ‖taylorCoeffZero ω 3 - taylorCoeffZero ω 1 * taylorCoeffZero ω 2‖ ≤
        (1 / 3 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2 -
          4 * ‖taylorCoeffZero ω 2‖ ^ 2 / (1 + ‖taylorCoeffZero ω 1‖)) +
          ‖taylorCoeffZero ω 2‖ * ‖taylorCoeffZero ω 2‖ := by
  intro h
  obtain ⟨hω, hlt, -⟩ := schwarzExtremalTwoDeriv_four_fifths_theorem1_misprint
  exact not_le_of_gt hlt (h _ hω)

end Theorem1Misprint

/-! ### Discrepancy 3: printed constants in Theorem 3 (`main.tex:321,333`) -/

section Theorem3Misprints

private lemma taylorCoeffZero_half_sq_one :
    taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1 = 0 := by
  have hfun : (fun z : ℂ ↦ z ^ 2 / 2) = fun z : ℂ ↦ (1 / 2 : ℂ) * z ^ 2 := by
    ext z
    ring
  rw [hfun, taylorCoeffZero_const_mul, taylorCoeffZero_pow_id]
  norm_num

/-- For `ω z = z ^ 2 / 2` in `Complex.IsSchwarzDerivMap`, the modulus `‖c₁ * c₃ - c₂ ^ 2‖`
strictly exceeds `(1 / 42) * (1 - ‖c₁‖ ^ 2) * (3 + ‖c₁‖ ^ 2)` (`1 / 14 < 1 / 4`). -/
theorem half_sq_refutes_theorem3_printed_eq7 :
    (1 / 42 : ℝ) * (1 - ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1‖ ^ 2) *
        (3 + ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1‖ ^ 2) <
      ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1 *
          taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 3 -
        taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 2 ^ 2‖ := by
  rw [norm_taylorCoeffZero_one_mul_three_sub_sq_half_sq, taylorCoeffZero_half_sq_one, norm_zero]
  norm_num

/-- The printed bound `‖c₁ * c₃ - c₂ ^ 2‖ ≤ (1 / 42) * (1 - ‖c₁‖ ^ 2) * (3 + ‖c₁‖ ^ 2)` fails
on `Complex.IsSchwarzDerivMap`. -/
theorem not_forall_isSchwarzDerivMap_theorem3_printed_eq7 :
    ¬ ∀ ω : ℂ → ℂ, IsSchwarzDerivMap ω →
      ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - taylorCoeffZero ω 2 ^ 2‖ ≤
        (1 / 42 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) * (3 + ‖taylorCoeffZero ω 1‖ ^ 2) :=
  fun h ↦ not_le_of_gt half_sq_refutes_theorem3_printed_eq7 (h _ isSchwarzDerivMap_half_sq)

/-- For `ω z = z ^ 2 / 2` in `Complex.IsSchwarzDerivMap`, the modulus `‖c₁ * c₃ - c₂ ^ 2‖`
strictly exceeds `(1 / 12) * (1 - ‖c₁‖ ^ 2) * (2 + ‖c₁‖ ^ 2)` (`1 / 6 < 1 / 4`). -/
theorem half_sq_refutes_theorem3_printed_proof :
    (1 / 12 : ℝ) * (1 - ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1‖ ^ 2) *
        (2 + ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1‖ ^ 2) <
      ‖taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 1 *
          taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 3 -
        taylorCoeffZero (fun z : ℂ ↦ z ^ 2 / 2) 2 ^ 2‖ := by
  rw [norm_taylorCoeffZero_one_mul_three_sub_sq_half_sq, taylorCoeffZero_half_sq_one, norm_zero]
  norm_num

/-- The printed bound `‖c₁ * c₃ - c₂ ^ 2‖ ≤ (1 / 12) * (1 - ‖c₁‖ ^ 2) * (2 + ‖c₁‖ ^ 2)` fails
on `Complex.IsSchwarzDerivMap`. -/
theorem not_forall_isSchwarzDerivMap_theorem3_printed_proof :
    ¬ ∀ ω : ℂ → ℂ, IsSchwarzDerivMap ω →
      ‖taylorCoeffZero ω 1 * taylorCoeffZero ω 3 - taylorCoeffZero ω 2 ^ 2‖ ≤
        (1 / 12 : ℝ) * (1 - ‖taylorCoeffZero ω 1‖ ^ 2) * (2 + ‖taylorCoeffZero ω 1‖ ^ 2) :=
  fun h ↦ not_le_of_gt half_sq_refutes_theorem3_printed_proof (h _ isSchwarzDerivMap_half_sq)

end Theorem3Misprints

/-! ### Discrepancy 4: sixth vs. seventh degree term in `ω₃` (`main.tex:390`) -/

section Theorem5ExtremalSeries

/-- For `a = 1 / 2`, `Complex.schwarzExtremalThreeDeriv (1 / 2)` belongs to
`Complex.IsSchwarzDerivMap`, has `‖c₁‖ = 1 / 2`, has vanishing sixth Taylor coefficient `c₆ = 0`
(distinct from `-(1 / 6) * (1 / 2) * (1 - (1 / 2) ^ 2)`), and has seventh Taylor coefficient
`c₇ = -(3 / 56)`. -/
theorem schwarzExtremalThreeDeriv_half_refutes_sixth_coeff :
    IsSchwarzDerivMap (schwarzExtremalThreeDeriv (1 / 2)) ∧
      ‖taylorCoeffZero (schwarzExtremalThreeDeriv (1 / 2)) 1‖ = 1 / 2 ∧
      taylorCoeffZero (schwarzExtremalThreeDeriv (1 / 2)) 6 = 0 ∧
      taylorCoeffZero (schwarzExtremalThreeDeriv (1 / 2)) 6 ≠
        -(1 / 6 : ℂ) * (1 / 2) * (1 - (1 / 2 : ℂ) ^ 2) ∧
      taylorCoeffZero (schwarzExtremalThreeDeriv (1 / 2)) 7 = -(3 / 56 : ℂ) := by
  have ha : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hc6 : taylorCoeffZero (schwarzExtremalThreeDeriv (1 / 2)) 6 = 0 :=
    taylorCoeffZero_schwarzExtremalThreeDeriv_six ha
  refine ⟨isSchwarzDerivMap_schwarzExtremalThreeDeriv ha,
    norm_taylorCoeffZero_schwarzExtremalThreeDeriv_one (by norm_num) (by norm_num),
    hc6, ?_, ?_⟩
  · rw [hc6]
    norm_num
  · rw [taylorCoeffZero_schwarzExtremalThreeDeriv_seven ha]
    norm_num

/-- The sixth Taylor coefficient of `Complex.schwarzExtremalThreeDeriv a` does not equal
`-(1 / 6) * a * (1 - a ^ 2)` for all `a ∈ [0, 1]`. -/
theorem not_forall_unit_interval_schwarzExtremalThreeDeriv_sixth_coeff :
    ¬ ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      taylorCoeffZero (schwarzExtremalThreeDeriv a) 6 =
        -(1 / 6 : ℂ) * (a : ℂ) * (1 - (a : ℂ) ^ 2) := by
  intro h
  obtain ⟨_, _, _, hne, -⟩ := schwarzExtremalThreeDeriv_half_refutes_sixth_coeff
  have h12 := h (1 / 2) (by norm_num) (by norm_num)
  push_cast at h12
  exact hne h12

end Theorem5ExtremalSeries

end Papers.arxiv_2311_06277
