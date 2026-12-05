module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode1
public import Papers.arxiv_2307_16546.FirstAssemblyMode.Mode2Solution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Generic Classification, Printed Expression Counterexample, and Witness

This module formalizes Mode 2 necessity (`firstClosure_mode2_necessity_generic`), the complete
generic classification (`firstClosure_generic_iff`), the missing-exponent counterexample
(`mode2RotPaperPoly_erratum_counterexample`), and the Figure 1 (left) witness
(`firstMode_fig1_left_witness`) from Section 4.1 of Johannes Siegele and Martin Pfurner, *An
Overconstrained Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.firstClosure_mode2_necessity_generic`
* `Papers.arxiv_2307_16546.firstClosure_generic_iff`
* `Papers.arxiv_2307_16546.mode2RotPaperPoly_erratum_counterexample`
* `Papers.arxiv_2307_16546.firstMode_fig1_left_witness`

## Formalization notes

* `4rc.tex:398`: prints `-(b t - 2 c t - b)(b^2 + c^2 + 4 q₁^2 + 4 q₂^2)`
  missing the exponent `2` on the first `t`; `mode2RotPoly` restores `b t^2 - 2 c t - b`
  (`mode2_cJoint_eq_darboux_mul_rot`), and `mode2RotPaperPoly_erratum_counterexample` refutes the
  literal expression.
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FirstModeHelpers

private lemma sq_sum_eq_zero_of_mul_eq_zero {s u v l : ℝ}
    (hs : s ≠ 0) (huv : 0 < u ^ 2 + v ^ 2) (h1 : s * u * l = 0) (h2 : s * v * l = 0) :
    l = 0 := by
  have hsq : s ^ 2 * (u ^ 2 + v ^ 2) * l ^ 2 = 0 := by
    calc s ^ 2 * (u ^ 2 + v ^ 2) * l ^ 2 = (s * u * l) ^ 2 + (s * v * l) ^ 2 := by ring
      _ = 0 := by rw [h1, h2]; ring
  have hpos : 0 < s ^ 2 * (u ^ 2 + v ^ 2) := mul_pos (sq_pos_of_ne_zero hs) huv
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left hpos.ne')

private lemma mode2_elim_QU {b c q₁ q₂ v₁ v₃ v₄ : ℝ}
    (hF_sub : mode2V3Num b c q₁ q₂ v₁ - v₃ * mode2V3Den b c q₁ q₂ v₁ = 0)
    (hU : 0 =
      ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) * v₄ -
        ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) * v₃) :
    4 * (q₁ ^ 2 + q₂ ^ 2) *
      ((b * v₁ - c) *
          (-(b * v₁ ^ 2 - 2 * c * v₁ - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) +
        (c * v₁ + b) *
          ((c * v₁ ^ 2 + 2 * b * v₁ - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))) *
      (2 * (c * v₁ + b) * (b * v₁ - c) * v₄ +
        (b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c)) = 0 := by
  rw [mode2V3Num_def, mode2V3Den_def] at hF_sub
  have hD3_def := mode2V3Den_def b c q₁ q₂ v₁
  linear_combination (norm := ring)
    -(b ^ 2 + c ^ 2) * mode2V3Den b c q₁ q₂ v₁ * hU +
    (b ^ 2 + c ^ 2) * ((-((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
      8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * v₄ +
      (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
      4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1)) * hF_sub +
    (b ^ 2 + c ^ 2) * (((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
      8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) * v₄ -
      ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
      8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) - 4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1) * v₃) * (-hD3_def)

private lemma mode2_elim_QV {b c q₁ q₂ v₁ v₃ v₄ : ℝ}
    (hF_sub : mode2V3Num b c q₁ q₂ v₁ - v₃ * mode2V3Den b c q₁ q₂ v₁ = 0)
    (hV : 0 =
      ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * v₄ +
        ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
          8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) -
        4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1)) :
    4 * (q₁ ^ 2 + q₂ ^ 2) *
      ((c * v₁ + b) *
          (-(b * v₁ ^ 2 - 2 * c * v₁ - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) -
        (b * v₁ - c) *
          ((c * v₁ ^ 2 + 2 * b * v₁ - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))) *
      (2 * (c * v₁ + b) * (b * v₁ - c) * v₄ +
        (b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c)) = 0 := by
  rw [mode2V3Num_def, mode2V3Den_def] at hF_sub
  have hD3_def := mode2V3Den_def b c q₁ q₂ v₁
  linear_combination (norm := ring)
    -(b ^ 2 + c ^ 2) * mode2V3Den b c q₁ q₂ v₁ * hV +
    (b ^ 2 + c ^ 2) * (-(2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) * v₄ -
      ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
      8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * hF_sub +
    (b ^ 2 + c ^ 2) * (((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
      8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * v₄ +
      ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
      8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) - 4 * (q₁ ^ 2 + q₂ ^ 2) * (v₁ ^ 2 + 1)) * (-hD3_def)

private lemma mode2_L4_solve {b c v₁ v₄ : ℝ} (hbc : b ≠ 0 ∨ c ≠ 0)
    (hL4 : 2 * (c * v₁ + b) * (b * v₁ - c) * v₄ +
      (b * v₁ + c * v₁ + b - c) * (b * v₁ - c * v₁ - b - c) = 0) :
    c * v₁ + b ≠ 0 ∧ b * v₁ - c ≠ 0 ∧ v₄ = mode2V4 b c v₁ := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hpos : 0 < (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) := by positivity
  have hcv : c * v₁ + b ≠ 0 := by
    intro h0
    have hcontra : (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) = 0 := by
      linear_combination (norm := ring) hL4 + 2 * (c * v₁ + b - (b * v₁ - c) * v₄) * h0
    linarith
  have hbv : b * v₁ - c ≠ 0 := by
    intro h0
    have hcontra : (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) = 0 := by
      linear_combination (norm := ring) -hL4 + 2 * (b * v₁ - c + (c * v₁ + b) * v₄) * h0
    linarith
  refine ⟨hcv, hbv, ?_⟩
  rw [mode2V4_def, eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hcv) hbv)]
  linarith [hL4]

/-- Necessity of the Mode 2 rational joint parameterizations in the generic case
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`: any solution to `FirstClosureCondition` with `v₁ ≠ v₃` forces
`v₁ = v₂`, `mode2V3Den b c q₁ q₂ v₁ ≠ 0`, `c * v₁ + b ≠ 0`, `b * v₁ - c ≠ 0`,
`v₃ = mode2V3 b c q₁ q₂ v₁`, `v₄ = mode2V4 b c v₁`, `v₃ ≠ v₄`,
`τ = -(v₃ * v₄ + 1) / (v₃ - v₄)`, and `s = -(b * v₁ - c) / (v₁^2 + 1)`. -/
theorem firstClosure_mode2_necessity_generic {b c q₁ q₂ z₁ z₂ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) (hne13 : v₁ ≠ v₃)
    (hC : FirstClosureCondition
      (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
        (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ = v₂ ∧ mode2V3Den b c q₁ q₂ v₁ ≠ 0 ∧ c * v₁ + b ≠ 0 ∧ b * v₁ - c ≠ 0 ∧
      v₃ = mode2V3 b c q₁ q₂ v₁ ∧ v₄ = mode2V4 b c v₁ ∧ v₃ ≠ v₄ ∧
      τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧ s = -(b * v₁ - c) / (v₁ ^ 2 + 1) := by
  obtain ⟨hv12, hv34, htau, hs, hres⟩ := firstClosure_elimination_generic hbc hq hgen hC
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  have hF : firstModeF b c q₁ q₂ v₁ v₃ = 0 :=
    (mul_eq_zero.mp hres).resolve_left (sub_ne_zero.mpr hne13)
  have hF_sub : mode2V3Num b c q₁ q₂ v₁ - v₃ * mode2V3Den b c q₁ q₂ v₁ = 0 := by
    rwa [← firstModeF_eq_sub_mul]
  have hA_pos := mode2Rot_normSq_pos hbc hgen v₁
  have hND_pos : 0 < mode2V3Num b c q₁ q₂ v₁ ^ 2 + mode2V3Den b c q₁ q₂ v₁ ^ 2 := by
    have hND : mode2V3Num b c q₁ q₂ v₁ ^ 2 + mode2V3Den b c q₁ q₂ v₁ ^ 2 =
        (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) *
          ((-(b * v₁ ^ 2 - 2 * c * v₁ - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) ^ 2 +
            ((c * v₁ ^ 2 + 2 * b * v₁ - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2)) ^ 2) := by
      simp only [mode2V3Num_def, mode2V3Den_def]; ring
    rw [hND]; exact mul_pos (by positivity) hA_pos
  have hden : mode2V3Den b c q₁ q₂ v₁ ≠ 0 := by
    intro h0; rw [h0] at hF_sub hND_pos
    have hN0 : mode2V3Num b c q₁ q₂ v₁ = 0 := by linarith
    rw [hN0] at hND_pos; norm_num at hND_pos
  have hv3 : v₃ = mode2V3 b c q₁ q₂ v₁ := (firstModeF_eq_zero_iff_eq_mode2V3 hden).mp hF
  have hCT : FirstClosureCondition
      (evalPoly (TPoly b c q₁ q₂) v₁ * evalPoly (P3Poly b c q₁ q₂) v₃ *
        evalPoly (P4Poly q₁ q₂) v₄ * cJointElem τ s) := by
    have hC' := hC
    rwa [← hv12, chainEval_def, couplerEval_def, eval_P1Generic_mul_P2Generic hq hgen v₁] at hC'
  obtain ⟨hU, hV⟩ := coupDual_UV_eq_zero_of_T hq hCT
  have hQ_pos :
      0 < ((b * v₁ - c) *
              (-(b * v₁ ^ 2 - 2 * c * v₁ - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) +
            (c * v₁ + b) *
              ((c * v₁ ^ 2 + 2 * b * v₁ - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))) ^ 2 +
          ((c * v₁ + b) *
              (-(b * v₁ ^ 2 - 2 * c * v₁ - b) * (b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2)) -
            (b * v₁ - c) *
              ((c * v₁ ^ 2 + 2 * b * v₁ - c) * (b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2))) ^ 2 := by
    have hQ : ∀ a₀ a₃ : ℝ,
        ((b * v₁ - c) * a₀ + (c * v₁ + b) * a₃) ^ 2 +
          ((c * v₁ + b) * a₀ - (b * v₁ - c) * a₃) ^ 2 =
          (b ^ 2 + c ^ 2) * (v₁ ^ 2 + 1) * (a₀ ^ 2 + a₃ ^ 2) := fun _ _ => by ring
    rw [hQ]; exact mul_pos (by positivity) hA_pos
  have hL4 := sq_sum_eq_zero_of_mul_eq_zero h4q hQ_pos
    (mode2_elim_QU hF_sub hU) (mode2_elim_QV hF_sub hV)
  obtain ⟨hcv, hbv, hv4⟩ := mode2_L4_solve hbc hL4
  exact ⟨hv12, hden, hcv, hbv, hv3, hv4, hv34, htau, hs⟩

/-- Complete classification of `FirstClosureCondition` in the generic case
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0` into Mode 1 (initial vertical Darboux motion) and Mode 2
(rational degree-six motion). -/
theorem firstClosure_generic_iff {b c q₁ q₂ z₁ z₂ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0) :
    FirstClosureCondition
      (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
        (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s) ↔
      (v₁ = v₂ ∧ v₃ = v₁ ∧ v₁ ≠ 0 ∧ v₄ = (v₁ ^ 2 - 1) / (2 * v₁) ∧
        τ = -(v₁ * v₄ + 1) / (v₁ - v₄) ∧ s = -(b * v₁ - c) / (v₁ ^ 2 + 1)) ∨
      (v₁ = v₂ ∧ mode2V3Den b c q₁ q₂ v₁ ≠ 0 ∧ c * v₁ + b ≠ 0 ∧ b * v₁ - c ≠ 0 ∧
        v₃ = mode2V3 b c q₁ q₂ v₁ ∧ v₄ = mode2V4 b c v₁ ∧ v₃ ≠ v₄ ∧
        τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧ s = -(b * v₁ - c) / (v₁ ^ 2 + 1)) := by
  constructor
  · intro hC
    by_cases h13 : v₃ = v₁
    · subst h13
      obtain ⟨hv12, -, htau, hs, -⟩ := firstClosure_elimination_generic hbc hq hgen hC
      obtain ⟨hv1, hv4⟩ := firstClosure_mode1_v4_generic hbc hq hgen hC
      exact Or.inl ⟨hv12, rfl, hv1, hv4, htau, hs⟩
    · exact Or.inr (firstClosure_mode2_necessity_generic hbc hq hgen (Ne.symm h13) hC)
  · rintro (⟨rfl, rfl, hv1, rfl, rfl, rfl⟩ | ⟨rfl, hden, hcv, hbv, hv3, hv4, hv34, rfl, rfl⟩)
    · exact (firstMode_darboux_generic hq hgen hv1).2.1
    · subst hv3 hv4
      exact (firstMode_secondSolution_generic hbc hq hgen hden hcv hbv hv34).2.1

/-- Counterexample witnessing that the literal printed expression `mode2RotPaperPoly` (with
`b t` in place of `b t^2`) fails both the `cJointElem` scalar-multiple identity and the
`couplerEval` conjugate identity at `(b, c, q₁, q₂, z₁, z₂, v₁) = (1, 2, 1, 0, 0, 0, 3)`. -/
theorem mode2RotPaperPoly_erratum_counterexample :
    let v₃ := mode2V3 1 2 1 0 3; let v₄ := mode2V4 1 2 3
    let τ := -(v₃ * v₄ + 1) / (v₃ - v₄); let s := -((1 : ℝ) * 3 - 2) / (3 ^ 2 + 1)
    (¬ ∃ r : ℝ,
        evalPoly (mode2DarbouxPoly 1 2) 3 * evalPoly (mode2RotPaperPoly 1 2 1 0) 3 =
          r • cJointElem τ s) ∧
      (¬ ∃ r : ℝ,
        star (evalPoly (mode2DarbouxPoly 1 2) 3 * evalPoly (mode2RotPaperPoly 1 2 1 0) 3) =
          r • couplerEval (P1GenericPoly 1 2 1 0 0 0)
            (P2GenericPoly 1 2 1 0 0 0 (z3Generic 1 2 1 0 0 0))
            (P3Poly 1 2 1 0) (P4Poly 1 0) 3 3 v₃ v₄) := by
  dsimp only; constructor
  · rintro ⟨r, hr⟩
    rw [evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPaperPoly, cJointElem_eq_dqMk,
      dqMk_mul, dqMk_smul, dqMk_eq_iff, mode2V3_def, mode2V4_def, mode2V3Num_def,
      mode2V3Den_def] at hr
    rcases hr with ⟨h0, -, -, h3, -, -, -, -⟩; norm_num at h0 h3; linarith
  · rintro ⟨r, hr⟩
    rw [couplerEval_def, eval_P1Generic_mul_P2Generic (Or.inl one_ne_zero) (by norm_num) 3,
      evalPoly_mode2DarbouxPoly, evalPoly_mode2RotPaperPoly, evalPoly_TPoly, evalPoly_P3Poly,
      evalPoly_P4Poly, dqMk_mul, dqMk_mul, dqMk_mul, dqMk_star, dqMk_smul, dqMk_eq_iff,
      mode2V3_def, mode2V4_def, mode2V3Num_def, mode2V3Den_def] at hr
    rcases hr with ⟨h0, -, -, h3, -, -, -, -⟩; norm_num at h0 h3; linarith

/-- Concrete non-vacuity witness for the generic mechanism `(b, c, q₁, q₂, z₁, z₂) =
(1, 2, 1, 0, 0, 0)` at `v₁ = 3`, confirming simultaneous realization of both operation modes. -/
theorem firstMode_fig1_left_witness :
    (1 : ℝ) ^ 2 + 2 ^ 2 - 4 * 1 ^ 2 - 4 * 0 ^ 2 ≠ 0 ∧ mode2V3Den 1 2 1 0 3 ≠ 0 ∧
      mode2V3 1 2 1 0 3 ≠ mode2V4 1 2 3 ∧
      FirstClosureCondition (chainEval (P1GenericPoly 1 2 1 0 0 0)
        (P2GenericPoly 1 2 1 0 0 0 (z3Generic 1 2 1 0 0 0))
        (P3Poly 1 2 1 0) (P4Poly 1 0) 3 3 3 ((3 ^ 2 - 1) / (2 * 3))
        (-(3 * ((3 ^ 2 - 1) / (2 * 3)) + 1) / (3 - (3 ^ 2 - 1) / (2 * 3)))
        (-(1 * 3 - 2) / (3 ^ 2 + 1))) ∧
      FirstClosureCondition (chainEval (P1GenericPoly 1 2 1 0 0 0)
        (P2GenericPoly 1 2 1 0 0 0 (z3Generic 1 2 1 0 0 0))
        (P3Poly 1 2 1 0) (P4Poly 1 0) 3 3 (mode2V3 1 2 1 0 3) (mode2V4 1 2 3)
        (-(mode2V3 1 2 1 0 3 * mode2V4 1 2 3 + 1) / (mode2V3 1 2 1 0 3 - mode2V4 1 2 3))
        (-(1 * 3 - 2) / (3 ^ 2 + 1))) := by
  have hgen : (1 : ℝ) ^ 2 + 2 ^ 2 - 4 * 1 ^ 2 - 4 * 0 ^ 2 ≠ 0 := by norm_num
  have hden : mode2V3Den 1 2 1 0 3 ≠ 0 := by rw [mode2V3Den_def]; norm_num
  have hne : mode2V3 1 2 1 0 3 ≠ mode2V4 1 2 3 := by
    rw [mode2V3_def, mode2V4_def, mode2V3Num_def, mode2V3Den_def]; norm_num
  exact ⟨hgen, hden, hne,
    (firstMode_darboux_generic (Or.inl one_ne_zero) hgen (by norm_num)).2.1,
    (firstMode_secondSolution_generic (Or.inl one_ne_zero) (Or.inl one_ne_zero) hgen hden
      (by norm_num) (by norm_num) hne).2.1⟩

end Papers.arxiv_2307_16546
