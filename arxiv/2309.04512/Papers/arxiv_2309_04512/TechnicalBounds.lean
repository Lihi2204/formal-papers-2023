module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paolo Vannucci, "Elastic bounds for
   anisotropic layers", arXiv:2309.04512 (v1), https://arxiv.org/abs/2309.04512, DOI:
   https://doi.org/10.1098/rspa.2023.0662. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_04512.PolarBounds

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cartesian and Technical-Constant Elastic Bounds for Anisotropic Layers

Formalizes Section 3 of Paolo Vannucci, *Elastic bounds for anisotropic layers*
(`arXiv:2309.04512v1`, Eqs. (19)–(35)):

- Polar invariant `c₁ = 8 r₁² r₀ cos 4(φ₀ - φ₁)` and its exact Cartesian formula in terms of
  entries of `[S]` (Eqs. (22)–(24) with corrected sign `S₁₆² - S₂₆²`), plus the exact
  determinant identity `det [S] = 16 [t₁ (t₀² - r₀²) - 2 r₁² (t₀ - r₀ cos 4(φ₀ - φ₁))]`
  (Eqs. (26)–(27)).
- Exact equivalence between positive definiteness of a symmetric planar Kelvin compliance matrix
  `[S]`, the frame-independent Cartesian bounds (Eq. (28)), and the
  Sylvester leading principal minor bounds (Eq. (29)).
- Technical-constant Kelvin compliance matrix `kelvinComplianceOfTechnical` in terms of
  `(E₁, E₂, G₁₂, ν₁₂, η₁₂,₁, η₁₂,₂)` (Eq. (30)), mutual-influence reciprocity of first and
  second type (Eq. (31)), invariant technical bounds (Eq. (32)),
  Sylvester technical bounds + `E₂ > 0, G₁₂ > 0` (Eqs. (33)–(34)), and the 6-inequality
  practical laboratory bounds (Eq. (35)).
- Exact counterexamples and sharp repairs for the typos in Eq. (24) (`S₁₆² + S₂₆²` vs
  `S₁₆² - S₂₆²`) and Eq. (25) (`2 r₁² - c₁ / 4` vs `2 r₁² t₀ - c₁ / 4`).

## Main declarations

- `polarC1`, `polarC1_eq_polar`, `polarElasticMatrix_det_eq`, `kelvinMatrix_det_eq`.
- `posDef_kelvin_iff_cartesian_bounds`, `posDef_kelvin_iff_sylvester_bounds`.
- `kelvinComplianceOfTechnical`, `kelvinComplianceOfTechnical_isSymm`,
  `mutual_influence_reciprocity`.
- `posDef_technical_iff_invariant_bounds`, `posDef_technical_iff_sylvester_bounds`,
  `posDef_technical_iff_practical_bounds`.
- `eq24_paper_formula`, `eq24_counterexample`, `eq25_corrected_iff`,
  `eq25_counterexample_posDef_violates_paper`, `eq25_counterexample_paper_not_posDef`.

## Source correspondence

- `article.tex`, Section 3 (Eqs. (19)–(35)).

## Formalization Notes

- Eq. (24) prints `S₁₆² + S₂₆²` instead of `S₁₆² - S₂₆²`; disproved in `eq24_counterexample`.
- Eq. (25) prints `t₁(t₀² - r₀²) > 2 r₁² - c₁ / 4` omitting `t₀` on `2 r₁²`; true form is
  `t₁(t₀² - r₀²) > 2 r₁² t₀ - c₁ / 4` (`eq25_corrected_iff`), with both directions disproved in
  `eq25_counterexample_posDef_violates_paper` and `eq25_counterexample_paper_not_posDef`.
-/

public section

namespace Papers.arxiv_2309_04512

open Matrix Elasticity

/-! ### Polar Invariant `c₁` and Cartesian Compliance Bounds -/

section PolarInvariantAndCartesianBounds

/-- Exact Cartesian expression for the polar invariant `c₁ = 8 r₁² r₀ cos 4(φ₀ - φ₁)` of a
symmetric `3 × 3` Kelvin matrix `S`:
`((S₁₁ - S₂₂)² - 2(S₁₆ + S₂₆)²)(S₁₁ - 2S₁₂ - 2S₆₆ + S₂₂)/64 + (S₁₁ - S₂₂)(S₁₆² - S₂₆²)/8`
(correcting the `+` sign typo on `S₂₆²` in Eq. (24) of `article.tex`). -/
noncomputable def polarC1 (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((S 0 0 - S 1 1) ^ 2 - 2 * (S 0 2 + S 1 2) ^ 2) *
      (S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) / 64 +
    (S 0 0 - S 1 1) * (S 0 2 ^ 2 - S 1 2 ^ 2) / 8

theorem polarC1_def (S : Matrix (Fin 3) (Fin 3) ℝ) :
    polarC1 S =
      ((S 0 0 - S 1 1) ^ 2 - 2 * (S 0 2 + S 1 2) ^ 2) *
          (S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) / 64 +
        (S 0 0 - S 1 1) * (S 0 2 ^ 2 - S 1 2 ^ 2) / 8 := by rfl

/-- Exact polar identity `polarC1 (polarElasticMatrix t0 t1 r0 r1 φ0 φ1 θ) =
8 r₁² r₀ cos 4(φ₀ - φ₁)` (Eqs. (22)–(24) corrected). -/
theorem polarC1_eq_polar (t0 t1 r0 r1 φ0 φ1 θ : ℝ) :
    polarC1 (polarElasticMatrix t0 t1 r0 r1 φ0 φ1 θ) =
      8 * r1 ^ 2 * r0 * Real.cos (4 * (φ0 - φ1)) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hang : 4 * (φ0 - θ) - 2 * (2 * (φ1 - θ)) = 4 * (φ0 - φ1) := by ring
  have hcos_sub :
      Real.cos (4 * (φ0 - φ1)) =
        Real.cos (4 * (φ0 - θ)) * Real.cos (2 * (2 * (φ1 - θ))) +
          Real.sin (4 * (φ0 - θ)) * Real.sin (2 * (2 * (φ1 - θ))) := by
    rw [← hang, Real.cos_sub]
  have hcos2 : Real.cos (2 * (2 * (φ1 - θ))) =
      Real.cos (2 * (φ1 - θ)) ^ 2 - Real.sin (2 * (φ1 - θ)) ^ 2 := by
    have h1 := Real.cos_two_mul (2 * (φ1 - θ))
    have h2 := Real.cos_sq_add_sin_sq (2 * (φ1 - θ))
    linarith
  have hsin2 : Real.sin (2 * (2 * (φ1 - θ))) =
      2 * Real.sin (2 * (φ1 - θ)) * Real.cos (2 * (φ1 - θ)) := Real.sin_two_mul (2 * (φ1 - θ))
  simp only [polarC1_def, polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
    polarElasticMatrix_apply_02, polarElasticMatrix_apply_11, polarElasticMatrix_apply_12,
    polarElasticMatrix_apply_22]
  rw [hcos_sub, hcos2, hsin2]
  set c4 := Real.cos (4 * (φ0 - θ))
  set s4 := Real.sin (4 * (φ0 - θ))
  set c2 := Real.cos (2 * (φ1 - θ))
  set s2 := Real.sin (2 * (φ1 - θ))
  calc
    ((t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2 - (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2)) ^ 2 -
        2 * (Real.sqrt 2 * (r0 * s4 + 2 * r1 * s2) +
          Real.sqrt 2 * (-r0 * s4 + 2 * r1 * s2)) ^ 2) *
      (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2 - 2 * (-t0 + 2 * t1 - r0 * c4) -
        2 * (2 * (t0 - r0 * c4)) + (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2)) / 64 +
    (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2 - (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2)) *
      ((Real.sqrt 2 * (r0 * s4 + 2 * r1 * s2)) ^ 2 -
        (Real.sqrt 2 * (-r0 * s4 + 2 * r1 * s2)) ^ 2) / 8
      = ((8 * r1 * c2) ^ 2 - 2 * (Real.sqrt 2 ^ 2 * (4 * r1 * s2) ^ 2)) * (8 * r0 * c4) / 64 +
          (8 * r1 * c2) * (Real.sqrt 2 ^ 2 * ((r0 * s4 + 2 * r1 * s2) ^ 2 -
            (-r0 * s4 + 2 * r1 * s2) ^ 2)) / 8 := by ring
    _ = ((8 * r1 * c2) ^ 2 - 2 * (2 * (4 * r1 * s2) ^ 2)) * (8 * r0 * c4) / 64 +
          (8 * r1 * c2) * (2 * ((r0 * s4 + 2 * r1 * s2) ^ 2 -
            (-r0 * s4 + 2 * r1 * s2) ^ 2)) / 8 := by rw [hsq]
    _ = 8 * r1 ^ 2 * r0 * (c4 * (c2 ^ 2 - s2 ^ 2) + s4 * (2 * s2 * c2)) := by ring

/-- Exact determinant expansion of a symmetric `3 × 3` Kelvin matrix (Eq. (27)). -/
theorem kelvinMatrix_det_eq {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    S.det = 2 * S 0 1 * S 0 2 * S 1 2 + S 0 0 * S 1 1 * S 2 2 -
      S 1 1 * S 0 2 ^ 2 - S 0 0 * S 1 2 ^ 2 - S 2 2 * S 0 1 ^ 2 := by
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  have h20 : S 2 0 = S 0 2 := hS.apply 0 2
  have h21 : S 2 1 = S 1 2 := hS.apply 1 2
  rw [Matrix.det_fin_three, h10, h20, h21]
  ring

/-- Exact polar determinant identity `det [S] = 16 [t₁(t₀² - r₀²) - 2 r₁²(t₀ - r₀ cos 4(φ₀ - φ₁))]`
connecting the polar bound (Eq. (18)) to `det [S]` (Eqs. (25)–(27)). -/
theorem polarElasticMatrix_det_eq (t0 t1 r0 r1 φ0 φ1 θ : ℝ) :
    (polarElasticMatrix t0 t1 r0 r1 φ0 φ1 θ).det =
      16 * (t1 * (t0 ^ 2 - r0 ^ 2) - 2 * r1 ^ 2 * (t0 - r0 * Real.cos (4 * (φ0 - φ1)))) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq' : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hang : 4 * (φ0 - θ) - 2 * (2 * (φ1 - θ)) = 4 * (φ0 - φ1) := by ring
  have hcos_sub :
      Real.cos (4 * (φ0 - φ1)) =
        Real.cos (4 * (φ0 - θ)) * Real.cos (2 * (2 * (φ1 - θ))) +
          Real.sin (4 * (φ0 - θ)) * Real.sin (2 * (2 * (φ1 - θ))) := by
    rw [← hang, Real.cos_sub]
  have hcos2 : Real.cos (2 * (2 * (φ1 - θ))) =
      Real.cos (2 * (φ1 - θ)) ^ 2 - Real.sin (2 * (φ1 - θ)) ^ 2 := by
    have h1 := Real.cos_two_mul (2 * (φ1 - θ))
    have h2 := Real.cos_sq_add_sin_sq (2 * (φ1 - θ))
    linarith
  have hsin2 : Real.sin (2 * (2 * (φ1 - θ))) =
      2 * Real.sin (2 * (φ1 - θ)) * Real.cos (2 * (φ1 - θ)) := Real.sin_two_mul (2 * (φ1 - θ))
  rw [kelvinMatrix_det_eq (polarElasticMatrix_isSymm _ _ _ _ _ _ _)]
  simp only [polarElasticMatrix_apply_00, polarElasticMatrix_apply_01, polarElasticMatrix_apply_02,
    polarElasticMatrix_apply_11, polarElasticMatrix_apply_12, polarElasticMatrix_apply_22]
  rw [hcos_sub, hcos2, hsin2]
  set c4 := Real.cos (4 * (φ0 - θ))
  set s4 := Real.sin (4 * (φ0 - θ))
  set c2 := Real.cos (2 * (φ1 - θ))
  set s2 := Real.sin (2 * (φ1 - θ))
  have htrig4 : c4 ^ 2 + s4 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  have htrig2 : c2 ^ 2 + s2 ^ 2 = 1 := Real.cos_sq_add_sin_sq _
  calc
    2 * (-t0 + 2 * t1 - r0 * c4) * (Real.sqrt 2 * (r0 * s4 + 2 * r1 * s2)) *
        (Real.sqrt 2 * (-r0 * s4 + 2 * r1 * s2)) +
      (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2) *
        (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2) * (2 * (t0 - r0 * c4)) -
      (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2) *
        (Real.sqrt 2 * (r0 * s4 + 2 * r1 * s2)) ^ 2 -
      (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2) *
        (Real.sqrt 2 * (-r0 * s4 + 2 * r1 * s2)) ^ 2 -
      2 * (t0 - r0 * c4) * (-t0 + 2 * t1 - r0 * c4) ^ 2
      = 2 * (-t0 + 2 * t1 - r0 * c4) * (Real.sqrt 2 * Real.sqrt 2) *
          (r0 * s4 + 2 * r1 * s2) * (-r0 * s4 + 2 * r1 * s2) +
        (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2) *
          (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2) * (2 * (t0 - r0 * c4)) -
        (t0 + 2 * t1 + r0 * c4 - 4 * r1 * c2) *
          (Real.sqrt 2 ^ 2 * (r0 * s4 + 2 * r1 * s2) ^ 2) -
        (t0 + 2 * t1 + r0 * c4 + 4 * r1 * c2) *
          (Real.sqrt 2 ^ 2 * (-r0 * s4 + 2 * r1 * s2) ^ 2) -
        2 * (t0 - r0 * c4) * (-t0 + 2 * t1 - r0 * c4) ^ 2 := by ring
    _ = 16 * (t1 * (t0 ^ 2 - r0 ^ 2 * (c4 ^ 2 + s4 ^ 2)) -
          2 * r1 ^ 2 * (t0 * (c2 ^ 2 + s2 ^ 2) -
            r0 * (c4 * (c2 ^ 2 - s2 ^ 2) + s4 * (2 * s2 * c2)))) := by
          rw [hsq, hsq']; ring
    _ = 16 * (t1 * (t0 ^ 2 - r0 ^ 2) - 2 * r1 ^ 2 *
          (t0 - r0 * (c4 * (c2 ^ 2 - s2 ^ 2) + s4 * (2 * s2 * c2)))) := by
          rw [htrig4, htrig2]; ring

/-- Corrected polar-determinant equivalence (Eq. (25) corrected): when `r₁²` appears with `t₀`,
`t₁(t₀² - r₀²) - 2 r₁²[t₀ - r₀ cos 4(φ₀ - φ₁)] > 0 ↔ t₁(t₀² - r₀²) > 2 r₁² t₀ - c₁ / 4`. -/
theorem eq25_corrected_iff (t0 t1 r0 r1 φ0 φ1 : ℝ) :
    0 < t1 * (t0 ^ 2 - r0 ^ 2) - 2 * r1 ^ 2 * (t0 - r0 * Real.cos (4 * (φ0 - φ1))) ↔
      t1 * (t0 ^ 2 - r0 ^ 2) >
        2 * r1 ^ 2 * t0 - polarC1 (polarElasticMatrix t0 t1 r0 r1 φ0 φ1 0) / 4 := by
  rw [polarC1_eq_polar]
  constructor <;> intro h <;> linarith

/-- Equivalence between positive definiteness of a symmetric `3 × 3` Kelvin compliance matrix `S`
and the frame-invariant Cartesian bounds of Eq. (28):
1. `S₁₁ - 2 S₁₂ + 2 S₆₆ + S₂₂ > 0`,
2. `S₆₆(S₁₁ - 2 S₁₂ + S₂₂) > (S₁₆ - S₂₆)²`,
3. `det S > 0`. -/
theorem posDef_kelvin_iff_cartesian_bounds {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    S.PosDef ↔
      0 < S 0 0 - 2 * S 0 1 + 2 * S 2 2 + S 1 1 ∧
        (S 0 2 - S 1 2) ^ 2 < S 2 2 * (S 0 0 - 2 * S 0 1 + S 1 1) ∧
        0 < 2 * S 0 1 * S 0 2 * S 1 2 + S 0 0 * S 1 1 * S 2 2 -
          S 1 1 * S 0 2 ^ 2 - S 0 0 * S 1 2 ^ 2 - S 2 2 * S 0 1 ^ 2 := by
  rcases exists_polarElasticMatrix hS with ⟨φ0, φ1, hpol⟩
  let t0 := polarT0 S
  let t1 := polarT1 S
  let r0 := polarR0 S
  let r1 := polarR1 S
  have hr0 : 0 ≤ r0 := polarR0_nonneg S
  have hS_eq : polarElasticMatrix t0 t1 r0 r1 φ0 φ1 0 = S := hpol
  have hb1 : S 0 0 - 2 * S 0 1 + 2 * S 2 2 + S 1 1 = 8 * t0 := by
    simp only [t0, polarT0_def]; ring
  have hb2 : S 2 2 * (S 0 0 - 2 * S 0 1 + S 1 1) - (S 0 2 - S 1 2) ^ 2 =
      8 * (t0 ^ 2 - r0 ^ 2) := by
    have hr0_sq : (8 * r0) ^ 2 =
        (S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) ^ 2 + 8 * (S 0 2 - S 1 2) ^ 2 := by
      simp only [r0, polarR0_def]
      have harg : 0 ≤ (S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) ^ 2 + 8 * (S 0 2 - S 1 2) ^ 2 := by
        positivity
      calc
        (8 * (Real.sqrt ((S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) ^ 2 +
            8 * (S 0 2 - S 1 2) ^ 2) / 8)) ^ 2
          = Real.sqrt ((S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) ^ 2 +
              8 * (S 0 2 - S 1 2) ^ 2) ^ 2 := by ring
        _ = (S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) ^ 2 + 8 * (S 0 2 - S 1 2) ^ 2 :=
            Real.sq_sqrt harg
    have h8t0 : 8 * t0 = S 0 0 - 2 * S 0 1 + 2 * S 2 2 + S 1 1 := by
      simp only [t0, polarT0_def]; ring
    have h64 :
        (8 * t0) ^ 2 - (8 * r0) ^ 2 =
          8 * (S 2 2 * (S 0 0 - 2 * S 0 1 + S 1 1) - (S 0 2 - S 1 2) ^ 2) := by
      rw [h8t0, hr0_sq]; ring
    linarith [show (8 * t0) ^ 2 - (8 * r0) ^ 2 = 64 * (t0 ^ 2 - r0 ^ 2) by ring]
  have hb3 : 2 * S 0 1 * S 0 2 * S 1 2 + S 0 0 * S 1 1 * S 2 2 -
      S 1 1 * S 0 2 ^ 2 - S 0 0 * S 1 2 ^ 2 - S 2 2 * S 0 1 ^ 2 =
      16 * (t1 * (t0 ^ 2 - r0 ^ 2) - 2 * r1 ^ 2 * (t0 - r0 * Real.cos (4 * (φ0 - φ1)))) := by
    rw [← kelvinMatrix_det_eq hS, ← hS_eq, polarElasticMatrix_det_eq]
  rw [← hS_eq, posDef_polarElasticMatrix_iff hr0, hS_eq, hb1, ← sub_pos (b := (S 0 2 - S 1 2) ^ 2),
    hb2, hb3]
  constructor
  · rintro ⟨htr, hdet⟩
    have ht0 : 0 < t0 := by linarith
    have hsum : 0 < t0 + r0 := by linarith
    refine ⟨by linarith, by nlinarith, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    have ht0 : 0 < t0 := by linarith
    have hsq : 0 < t0 ^ 2 - r0 ^ 2 := by linarith
    have hfac : (t0 - r0) * (t0 + r0) = t0 ^ 2 - r0 ^ 2 := by ring
    have hsum : 0 < t0 + r0 := by linarith
    have htr : 0 < t0 - r0 := by
      have : 0 < (t0 - r0) * (t0 + r0) := by linarith
      exact (pos_iff_pos_of_mul_pos this).mpr hsum
    exact ⟨htr, by linarith⟩

/-- Equivalence between positive definiteness of a symmetric `3 × 3` Kelvin compliance matrix `S`
and the Sylvester leading principal minor bounds of Eq. (29):
`S₁₁ > 0`, `S₁₁ S₂₂ - S₁₂² > 0`, and `det S > 0`. -/
theorem posDef_kelvin_iff_sylvester_bounds {S : Matrix (Fin 3) (Fin 3) ℝ} (hS : S.IsSymm) :
    S.PosDef ↔
      0 < S 0 0 ∧
        0 < S 0 0 * S 1 1 - S 0 1 ^ 2 ∧
        0 < 2 * S 0 1 * S 0 2 * S 1 2 + S 0 0 * S 1 1 * S 2 2 -
          S 1 1 * S 0 2 ^ 2 - S 0 0 * S 1 2 ^ 2 - S 2 2 * S 0 1 ^ 2 := by
  rw [posDef_iff_isSylvesterPosDef3, isSylvesterPosDef3_iff, kelvinMatrix_det_eq hS]
  have h10 : S 1 0 = S 0 1 := hS.apply 0 1
  simp only [hS, h10, sq, true_and]

end PolarInvariantAndCartesianBounds

/-! ### Technical Constants, Reciprocity, and Laboratory Compliance Bounds -/

section TechnicalConstantsBounds

/-- Two-dimensional symmetric Kelvin compliance matrix `[S]` constructed from the engineering
technical constants `(E₁, E₂, G₁₂, ν₁₂, η₁₂,₁, η₁₂,₂)` (Eq. (30)). -/
noncomputable def kelvinComplianceOfTechnical (E1 E2 G12 nu12 eta12_1 eta12_2 : ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![1 / E1, -nu12 / E1, eta12_1 / (Real.sqrt 2 * E1)],
      ![-nu12 / E1, 1 / E2, eta12_2 / (Real.sqrt 2 * E2)],
      ![eta12_1 / (Real.sqrt 2 * E1), eta12_2 / (Real.sqrt 2 * E2), 1 / (2 * G12)]]

theorem kelvinComplianceOfTechnical_def (E1 E2 G12 nu12 eta12_1 eta12_2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta12_1 eta12_2 =
      Matrix.of
        ![![1 / E1, -nu12 / E1, eta12_1 / (Real.sqrt 2 * E1)],
          ![-nu12 / E1, 1 / E2, eta12_2 / (Real.sqrt 2 * E2)],
          ![eta12_1 / (Real.sqrt 2 * E1), eta12_2 / (Real.sqrt 2 * E2), 1 / (2 * G12)]] := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_00 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 0 = 1 / E1 := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_01 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 1 = -nu12 / E1 := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_02 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 2 =
      eta1 / (Real.sqrt 2 * E1) := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_10 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 0 = -nu12 / E1 := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_11 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 1 = 1 / E2 := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_12 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 2 =
      eta2 / (Real.sqrt 2 * E2) := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_20 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 0 =
      eta1 / (Real.sqrt 2 * E1) := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_21 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 1 =
      eta2 / (Real.sqrt 2 * E2) := by rfl

@[simp, grind =] theorem kelvinComplianceOfTechnical_apply_22 (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 2 = 1 / (2 * G12) := by rfl

theorem kelvinComplianceOfTechnical_isSymm (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Maxwell–Betti reciprocity between mutual-influence coefficients of the second type `η_{12,k}`
and of the first type `η_{k,12}` (Eq. (31)): `η_{12,k} / E_k = η_{k,12} / G_{12}` holds iff the
off-diagonal compliance entry from pure shear (`S_{k6} / √2`) equals that from uniaxial tension. -/
theorem mutual_influence_reciprocity {E_k G_12 eta12_k eta_k12 : ℝ} :
    eta12_k / E_k = eta_k12 / G_12 ↔
      eta12_k / (Real.sqrt 2 * E_k) = eta_k12 / (Real.sqrt 2 * G_12) := by
  have hsq2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  constructor <;> intro h
  · rw [show eta12_k / (Real.sqrt 2 * E_k) = (eta12_k / E_k) / Real.sqrt 2 by ring,
      show eta_k12 / (Real.sqrt 2 * G_12) = (eta_k12 / G_12) / Real.sqrt 2 by ring, h]
  · have hmul := congrArg (· * Real.sqrt 2) h
    have hid1 : eta12_k / (Real.sqrt 2 * E_k) * Real.sqrt 2 = eta12_k / E_k := by
      field_simp [hsq2]
    have hid2 : eta_k12 / (Real.sqrt 2 * G_12) * Real.sqrt 2 = eta_k12 / G_12 := by
      field_simp [hsq2]
    linarith

private lemma technical_invariant_identities {E1 E2 G12 nu12 eta1 eta2 : ℝ}
    (hE1 : E1 ≠ 0) (hE2 : E2 ≠ 0) (hG12 : G12 ≠ 0) :
    let S := kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2
    (S 0 0 - 2 * S 0 1 + 2 * S 2 2 + S 1 1 =
      (1 + 2 * nu12) / E1 + 1 / E2 + 1 / G12) ∧
    (S 2 2 * (S 0 0 - 2 * S 0 1 + S 1 1) - (S 0 2 - S 1 2) ^ 2 =
      (E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) - G12 * (E2 * eta1 - E1 * eta2) ^ 2) /
        (2 * E1 ^ 2 * E2 ^ 2 * G12)) ∧
    (2 * S 0 1 * S 0 2 * S 1 2 + S 0 0 * S 1 1 * S 2 2 -
        S 1 1 * S 0 2 ^ 2 - S 0 0 * S 1 2 ^ 2 - S 2 2 * S 0 1 ^ 2 =
      (E1 * (E2 - G12 * eta2 ^ 2) -
        E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
        (2 * E1 ^ 2 * E2 ^ 2 * G12)) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · simp only [kelvinComplianceOfTechnical_apply_00, kelvinComplianceOfTechnical_apply_01,
      kelvinComplianceOfTechnical_apply_22, kelvinComplianceOfTechnical_apply_11]
    field_simp [hE1, hE2, hG12]; ring
  · simp only [kelvinComplianceOfTechnical_apply_22, kelvinComplianceOfTechnical_apply_00,
      kelvinComplianceOfTechnical_apply_01, kelvinComplianceOfTechnical_apply_11,
      kelvinComplianceOfTechnical_apply_02, kelvinComplianceOfTechnical_apply_12]
    field_simp [hE1, hE2, hG12, hsq_ne]
    rw [hsq]; ring
  · simp only [kelvinComplianceOfTechnical_apply_01, kelvinComplianceOfTechnical_apply_02,
      kelvinComplianceOfTechnical_apply_12, kelvinComplianceOfTechnical_apply_00,
      kelvinComplianceOfTechnical_apply_11, kelvinComplianceOfTechnical_apply_22]
    field_simp [hE1, hE2, hG12, hsq_ne]
    rw [hsq]; ring

/-- Under `E₁, E₂, G₁₂ > 0`, positive definiteness of `kelvinComplianceOfTechnical` is equivalent
to the three invariant technical bounds of Eq. (32). -/
theorem posDef_technical_iff_invariant_bounds {E1 E2 G12 nu12 eta1 eta2 : ℝ}
    (hE1 : 0 < E1) (hE2 : 0 < E2) (hG12 : 0 < G12) :
    (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2).PosDef ↔
      0 < (1 + 2 * nu12) / E1 + 1 / E2 + 1 / G12 ∧
      0 < (E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) - G12 * (E2 * eta1 - E1 * eta2) ^ 2) /
        (E1 ^ 2 * E2 ^ 2 * G12) ∧
      0 < (E1 * (E2 - G12 * eta2 ^ 2) -
        E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
        (E1 ^ 2 * E2 ^ 2 * G12) := by
  have hid := technical_invariant_identities (nu12 := nu12) (eta1 := eta1) (eta2 := eta2)
    hE1.ne' hE2.ne' hG12.ne'
  dsimp only at hid
  rw [posDef_kelvin_iff_cartesian_bounds (kelvinComplianceOfTechnical_isSymm _ _ _ _ _ _)]
  have hlt :
      (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 2 -
          kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 2) ^ 2 <
        kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 2 2 *
          (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 0 -
            2 * kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 0 1 +
            kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2 1 1) ↔
        0 < (E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) - G12 * (E2 * eta1 - E1 * eta2) ^ 2) /
          (E1 ^ 2 * E2 ^ 2 * G12) := by
    rw [← sub_pos, hid.2.1, show
      (E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) - G12 * (E2 * eta1 - E1 * eta2) ^ 2) /
          (2 * E1 ^ 2 * E2 ^ 2 * G12) =
        ((E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) - G12 * (E2 * eta1 - E1 * eta2) ^ 2) /
          (E1 ^ 2 * E2 ^ 2 * G12)) / 2 by ring]
    constructor <;> intro h <;> linarith
  have hdet_half :
      (E1 * (E2 - G12 * eta2 ^ 2) -
          E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
          (2 * E1 ^ 2 * E2 ^ 2 * G12) =
        ((E1 * (E2 - G12 * eta2 ^ 2) -
          E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
          (E1 ^ 2 * E2 ^ 2 * G12)) / 2 := by ring
  rw [hid.1, hid.2.2, hdet_half]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, hlt.mp h2, by linarith⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, hlt.mpr h2, by linarith⟩

/-- Positive definiteness of `kelvinComplianceOfTechnical` is equivalent to the Sylvester technical
bounds of Eqs. (33)–(34), together with `E₂ > 0` and `G₁₂ > 0` (which follow
from positive definiteness of the compliance matrix). -/
theorem posDef_technical_iff_sylvester_bounds (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2).PosDef ↔
      0 < E1 ∧ 0 < E2 ∧ 0 < G12 ∧
      |nu12| < Real.sqrt (E1 / E2) ∧
      0 < (E1 * (E2 - G12 * eta2 ^ 2) -
        E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
        (E1 ^ 2 * E2 ^ 2 * G12) := by
  have hsymm := kelvinComplianceOfTechnical_isSymm E1 E2 G12 nu12 eta1 eta2
  constructor
  · intro hpos
    have he1 : 0 < E1 := one_div_pos.mp (hpos.diag_pos (i := 0))
    have he2 : 0 < E2 := one_div_pos.mp (hpos.diag_pos (i := 1))
    have hg12 : 0 < G12 := by
      have : 0 < 2 * G12 := one_div_pos.mp (hpos.diag_pos (i := 2))
      linarith
    rcases (posDef_kelvin_iff_sylvester_bounds hsymm).mp hpos with ⟨_, h12, hdet⟩
    have hminor : 1 / E1 * (1 / E2) - (-nu12 / E1) ^ 2 =
        (E1 - E2 * nu12 ^ 2) / (E1 ^ 2 * E2) := by
      field_simp [he1.ne', he2.ne']
    simp only [kelvinComplianceOfTechnical_apply_00, kelvinComplianceOfTechnical_apply_11,
      kelvinComplianceOfTechnical_apply_01] at h12
    rw [hminor] at h12
    have hnum12 : 0 < E1 - E2 * nu12 ^ 2 :=
      (div_pos_iff_of_pos_right (by positivity : 0 < E1 ^ 2 * E2)).mp h12
    have hnu_sq : nu12 ^ 2 < E1 / E2 := by
      rw [lt_div_iff₀ he2]; linarith
    have habs : |nu12| < Real.sqrt (E1 / E2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hnu_sq
    have hid := (technical_invariant_identities (nu12 := nu12) (eta1 := eta1) (eta2 := eta2)
      he1.ne' he2.ne' hg12.ne').2.2
    have hhalf :
        (E1 * (E2 - G12 * eta2 ^ 2) -
          E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
          (2 * E1 ^ 2 * E2 ^ 2 * G12) =
        ((E1 * (E2 - G12 * eta2 ^ 2) -
          E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
          (E1 ^ 2 * E2 ^ 2 * G12)) / 2 := by ring
    exact ⟨he1, he2, hg12, habs, by linarith⟩
  · rintro ⟨he1, he2, hg12, habs, hdet⟩
    have hnu_sq : nu12 ^ 2 < E1 / E2 := by
      have hsq : |nu12| ^ 2 < Real.sqrt (E1 / E2) ^ 2 :=
        sq_lt_sq' (by linarith [abs_nonneg nu12, Real.sqrt_nonneg (E1 / E2)]) habs
      rw [sq_abs, Real.sq_sqrt (div_pos he1 he2).le] at hsq
      exact hsq
    have hnum12 : 0 < E1 - E2 * nu12 ^ 2 := by
      rw [lt_div_iff₀ he2] at hnu_sq; linarith
    have hid := (technical_invariant_identities (nu12 := nu12) (eta1 := eta1) (eta2 := eta2)
      he1.ne' he2.ne' hg12.ne').2.2
    have hhalf :
        (E1 * (E2 - G12 * eta2 ^ 2) -
          E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
          (2 * E1 ^ 2 * E2 ^ 2 * G12) =
        ((E1 * (E2 - G12 * eta2 ^ 2) -
          E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12))) /
          (E1 ^ 2 * E2 ^ 2 * G12)) / 2 := by ring
    rw [posDef_kelvin_iff_sylvester_bounds hsymm]
    refine ⟨?_, ?_, ?_⟩
    · simp only [kelvinComplianceOfTechnical_apply_00]; positivity
    · simp only [kelvinComplianceOfTechnical_apply_00, kelvinComplianceOfTechnical_apply_11,
        kelvinComplianceOfTechnical_apply_01]
      have hminor : 1 / E1 * (1 / E2) - (-nu12 / E1) ^ 2 =
          (E1 - E2 * nu12 ^ 2) / (E1 ^ 2 * E2) := by
        field_simp [he1.ne', he2.ne']
      rw [hminor]; positivity
    · rw [hid, hhalf]; linarith

/-- Equivalence between positive definiteness of `kelvinComplianceOfTechnical` and the six
practical polynomial bounds of Eq. (35):
1. `E₁ > 0`,
2. `E₂ > 0`,
3. `G₁₂ > 0`,
4. `E₁ E₂ + G₁₂ [E₁ + E₂(1 + 2 ν₁₂)] > 0`,
5. `E₁ E₂ [E₁ + E₂(1 + 2 ν₁₂)] - G₁₂ (E₂ η₁₂,₁ - E₁ η₁₂,₂)² > 0`,
6. `E₁ (E₂ - G₁₂ η₁₂,₂²) - E₂ [E₂ ν₁₂² + G₁₂ η₁₂,₁ (η₁₂,₁ + 2 η₁₂,₂ ν₁₂)] > 0`. -/
theorem posDef_technical_iff_practical_bounds (E1 E2 G12 nu12 eta1 eta2 : ℝ) :
    (kelvinComplianceOfTechnical E1 E2 G12 nu12 eta1 eta2).PosDef ↔
      0 < E1 ∧ 0 < E2 ∧ 0 < G12 ∧
      0 < E1 * E2 + G12 * (E1 + E2 * (1 + 2 * nu12)) ∧
      0 < E1 * E2 * (E1 + E2 * (1 + 2 * nu12)) - G12 * (E2 * eta1 - E1 * eta2) ^ 2 ∧
      0 < E1 * (E2 - G12 * eta2 ^ 2) -
        E2 * (E2 * nu12 ^ 2 + G12 * eta1 * (eta1 + 2 * eta2 * nu12)) := by
  constructor
  · intro hpos
    have he1 : 0 < E1 := one_div_pos.mp (hpos.diag_pos (i := 0))
    have he2 : 0 < E2 := one_div_pos.mp (hpos.diag_pos (i := 1))
    have hg12 : 0 < G12 := by
      have : 0 < 2 * G12 := one_div_pos.mp (hpos.diag_pos (i := 2))
      linarith
    rcases (posDef_technical_iff_invariant_bounds he1 he2 hg12).mp hpos with ⟨h1, h2, h3⟩
    have h4 : (1 + 2 * nu12) / E1 + 1 / E2 + 1 / G12 =
        (E1 * E2 + G12 * (E1 + E2 * (1 + 2 * nu12))) / (E1 * E2 * G12) := by
      field_simp [he1.ne', he2.ne', hg12.ne']; ring
    rw [h4] at h1
    have hden1 : 0 < E1 * E2 * G12 := by positivity
    have hden2 : 0 < E1 ^ 2 * E2 ^ 2 * G12 := by positivity
    exact ⟨he1, he2, hg12, (div_pos_iff_of_pos_right hden1).mp h1,
      (div_pos_iff_of_pos_right hden2).mp h2, (div_pos_iff_of_pos_right hden2).mp h3⟩
  · rintro ⟨he1, he2, hg12, h4, h5, h6⟩
    rw [posDef_technical_iff_invariant_bounds he1 he2 hg12]
    have h4' : (1 + 2 * nu12) / E1 + 1 / E2 + 1 / G12 =
        (E1 * E2 + G12 * (E1 + E2 * (1 + 2 * nu12))) / (E1 * E2 * G12) := by
      field_simp [he1.ne', he2.ne', hg12.ne']; ring
    refine ⟨?_, ?_, ?_⟩
    · rw [h4']; positivity
    · positivity
    · positivity

end TechnicalConstantsBounds

/-! ### Counterexamples for Section 3 Source Discrepancies (Eqs. (24) and (25)) -/

section Section3ErrataCounterexamples

/-- Literal formula printed in Eq. (24) of `article.tex` (with `+ S₂₆²` instead of `- S₂₆²`). -/
noncomputable def eq24_paper_formula (S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ((S 0 0 - S 1 1) ^ 2 - 2 * (S 0 2 + S 1 2) ^ 2) *
      (S 0 0 - 2 * S 0 1 - 2 * S 2 2 + S 1 1) / 64 +
    (S 0 0 - S 1 1) * (S 0 2 ^ 2 + S 1 2 ^ 2) / 8

/-- Counterexample showing Eq. (24) of `article.tex` fails to equal `8 r₁² r₀ cos 4(φ₀ - φ₁)` on a
positive-definite compliance matrix (`t₀ = 3, t₁ = 2, r₀ = 1, r₁ = 1, φ₀ = π/16, φ₁ = π/8`). -/
theorem eq24_counterexample :
    let S := polarElasticMatrix 3 2 1 1 (Real.pi / 16) (Real.pi / 8) 0
    S.PosDef ∧ polarC1 S = 8 * 1 ^ 2 * 1 * Real.cos (4 * (Real.pi / 16 - Real.pi / 8)) ∧
      eq24_paper_formula S ≠ 8 * 1 ^ 2 * 1 * Real.cos (4 * (Real.pi / 16 - Real.pi / 8)) := by
  dsimp only
  have hc4 : Real.cos (4 * (Real.pi / 16 - 0)) = Real.sqrt 2 / 2 := by
    have : 4 * (Real.pi / 16 - 0) = Real.pi / 4 := by ring
    rw [this, Real.cos_pi_div_four]
  have hs4 : Real.sin (4 * (Real.pi / 16 - 0)) = Real.sqrt 2 / 2 := by
    have : 4 * (Real.pi / 16 - 0) = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four]
  have hc2 : Real.cos (2 * (Real.pi / 8 - 0)) = Real.sqrt 2 / 2 := by
    have : 2 * (Real.pi / 8 - 0) = Real.pi / 4 := by ring
    rw [this, Real.cos_pi_div_four]
  have hs2 : Real.sin (2 * (Real.pi / 8 - 0)) = Real.sqrt 2 / 2 := by
    have : 2 * (Real.pi / 8 - 0) = Real.pi / 4 := by ring
    rw [this, Real.sin_pi_div_four]
  have hcos_diff : Real.cos (4 * (Real.pi / 16 - Real.pi / 8)) = Real.sqrt 2 / 2 := by
    have : 4 * (Real.pi / 16 - Real.pi / 8) = -(Real.pi / 4) := by ring
    rw [this, Real.cos_neg, Real.cos_pi_div_four]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hpos : (polarElasticMatrix 3 2 1 1 (Real.pi / 16) (Real.pi / 8) 0).PosDef := by
    rw [posDef_polarElasticMatrix_iff (by norm_num)]
    rw [hcos_diff]
    have hsqrt_lt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    refine ⟨by norm_num, ?_⟩
    nlinarith
  have hc1 := polarC1_eq_polar 3 2 1 1 (Real.pi / 16) (Real.pi / 8) 0
  have hne : eq24_paper_formula (polarElasticMatrix 3 2 1 1 (Real.pi / 16) (Real.pi / 8) 0) ≠
      8 * 1 ^ 2 * 1 * Real.cos (4 * (Real.pi / 16 - Real.pi / 8)) := by
    intro heq
    simp only [eq24_paper_formula, polarElasticMatrix_apply_00, polarElasticMatrix_apply_01,
      polarElasticMatrix_apply_02, polarElasticMatrix_apply_11, polarElasticMatrix_apply_12,
      polarElasticMatrix_apply_22] at heq
    rw [hc4, hs4, hc2, hs2, hcos_diff] at heq
    have hdiff :
        (((3 + 2 * 2 + 1 * (Real.sqrt 2 / 2) + 4 * 1 * (Real.sqrt 2 / 2) -
            (3 + 2 * 2 + 1 * (Real.sqrt 2 / 2) - 4 * 1 * (Real.sqrt 2 / 2))) ^ 2 -
            2 * (Real.sqrt 2 * (1 * (Real.sqrt 2 / 2) + 2 * 1 * (Real.sqrt 2 / 2)) +
              Real.sqrt 2 * (-(1 * (Real.sqrt 2 / 2)) + 2 * 1 * (Real.sqrt 2 / 2))) ^ 2) *
          (3 + 2 * 2 + 1 * (Real.sqrt 2 / 2) + 4 * 1 * (Real.sqrt 2 / 2) -
            2 * (-3 + 2 * 2 - 1 * (Real.sqrt 2 / 2)) -
            2 * (2 * (3 - 1 * (Real.sqrt 2 / 2))) +
            (3 + 2 * 2 + 1 * (Real.sqrt 2 / 2) - 4 * 1 * (Real.sqrt 2 / 2))) / 64 +
          (3 + 2 * 2 + 1 * (Real.sqrt 2 / 2) + 4 * 1 * (Real.sqrt 2 / 2) -
            (3 + 2 * 2 + 1 * (Real.sqrt 2 / 2) - 4 * 1 * (Real.sqrt 2 / 2))) *
            ((Real.sqrt 2 * (1 * (Real.sqrt 2 / 2) + 2 * 1 * (Real.sqrt 2 / 2))) ^ 2 +
              (Real.sqrt 2 * (-(1 * (Real.sqrt 2 / 2)) + 2 * 1 * (Real.sqrt 2 / 2))) ^ 2) / 8) -
          8 * 1 ^ 2 * 1 * (Real.sqrt 2 / 2) = Real.sqrt 2 := by
      calc
        _ = (16 * Real.sqrt 2 ^ 2 - 2 * ((Real.sqrt 2 * Real.sqrt 2) * 2) ^ 2) *
              (4 * Real.sqrt 2) / 64 +
              (4 * Real.sqrt 2) * ((Real.sqrt 2 * Real.sqrt 2 * (3 / 2)) ^ 2 +
                (Real.sqrt 2 * Real.sqrt 2 / 2) ^ 2) / 8 - 4 * Real.sqrt 2 := by ring
        _ = Real.sqrt 2 := by rw [hsq, hsq2]; ring
    have hsqrt0 : Real.sqrt 2 = 0 := by linarith
    have hpos2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    linarith
  exact ⟨hpos, hc1, hne⟩

/-- Counterexample showing the forward direction of Eq. (25) of `article.tex` fails:
`t₀ = 1/10, t₁ = 10, r₀ = 0, r₁ = 1/2` gives a positive-definite Kelvin matrix (`c₁ = 0`), yet
`t₁(t₀² - r₀²) = 1/10 ≤ 1/2 = 2 r₁² - c₁ / 4`. -/
theorem eq25_counterexample_posDef_violates_paper :
    let t0 : ℝ := 1 / 10
    let t1 : ℝ := 10
    let r0 : ℝ := 0
    let r1 : ℝ := 1 / 2
    let S := polarElasticMatrix t0 t1 r0 r1 0 0 0
    S.PosDef ∧ ¬ (t1 * (t0 ^ 2 - r0 ^ 2) > 2 * r1 ^ 2 - polarC1 S / 4) := by
  dsimp only
  have hc1 := polarC1_eq_polar (1 / 10) 10 0 (1 / 2) 0 0 0
  have hpos : (polarElasticMatrix (1 / 10) 10 0 (1 / 2) 0 0 0).PosDef := by
    rw [posDef_polarElasticMatrix_iff (by norm_num)]
    norm_num
  refine ⟨hpos, ?_⟩
  rw [hc1]
  norm_num

/-- Counterexample showing the converse direction of Eq. (25) of `article.tex` fails:
`t₀ = 10, t₁ = 1/10, r₀ = 0, r₁ = 1` satisfies `t₁(t₀² - r₀²) = 10 > 2 = 2 r₁² - c₁ / 4`, yet
the polar Kelvin matrix is NOT positive definite (`10 - 20 = -10 ≤ 0`). -/
theorem eq25_counterexample_paper_not_posDef :
    let t0 : ℝ := 10
    let t1 : ℝ := 1 / 10
    let r0 : ℝ := 0
    let r1 : ℝ := 1
    let S := polarElasticMatrix t0 t1 r0 r1 0 0 0
    t1 * (t0 ^ 2 - r0 ^ 2) > 2 * r1 ^ 2 - polarC1 S / 4 ∧ ¬ S.PosDef := by
  dsimp only
  have hc1 := polarC1_eq_polar 10 (1 / 10) 0 1 0 0 0
  refine ⟨?_, ?_⟩
  · rw [hc1]; norm_num
  · rw [posDef_polarElasticMatrix_iff (by norm_num)]
    norm_num

end Section3ErrataCounterexamples

end Papers.arxiv_2309_04512

