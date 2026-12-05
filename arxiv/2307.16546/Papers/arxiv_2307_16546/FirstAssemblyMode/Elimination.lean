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

public import Papers.arxiv_2307_16546.FirstAssemblyMode.ResultantF
public import Papers.arxiv_2307_16546.FirstAssemblyMode.TProd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# First Assembly Mode: Closure Elimination (Generic and Special)

This module formalizes the unified generic and special elimination theorems for
`FirstClosureCondition` from Section 4.1 of Johannes Siegele and Martin Pfurner, *An Overconstrained
Vertical Darboux Mechanism* (`arXiv:2307.16546v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_16546.firstClosure_elimination_generic`
* `Papers.arxiv_2307_16546.firstClosure_elimination_special`
-/

public section

namespace Papers.arxiv_2307_16546

open Polynomial TrivSqZeroExt DualNumber Quaternion FirstModeHelpers

/-! ### 4. Unified elimination theorems for the first assembly mode -/

private lemma firstClosure_elim_of_T {b c q₁ q₂ v₁ v₂ v₃ v₄ τ s : ℝ} (u₁ u₂ u₃ : ℝ)
    {P₁ P₂ : Polynomial ℍ[ℝ[ε]]}
    (hq : q₁ ≠ 0 ∨ q₂ ≠ 0) (hu_pos : 0 < u₁ ^ 2 + u₂ ^ 2)
    (hp1 : (Quaternion.dualNumberEquiv (evalPoly P₁ v₁)).fst = ⟨v₁, -u₁, -u₂, -u₃⟩)
    (hp2 : (Quaternion.dualNumberEquiv (evalPoly P₂ v₂)).fst = ⟨v₂, u₁, u₂, u₃⟩)
    (hprod : evalPoly P₁ v₁ * evalPoly P₂ v₁ = evalPoly (TPoly b c q₁ q₂) v₁)
    (hC : FirstClosureCondition
      (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ = v₂ ∧ v₃ ≠ v₄ ∧ τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧
      s = -(b * v₁ - c) / (v₁ ^ 2 + 1) ∧
      (v₁ - v₃) * firstModeF b c q₁ q₂ v₁ v₃ = 0 := by
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  have h4q : 4 * (q₁ ^ 2 + q₂ ^ 2) ≠ 0 := by positivity
  have hv12 : v₁ = v₂ := by
    have hfst : (Quaternion.dualNumberEquiv
        (chainEval P₁ P₂ (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)).fst =
        ⟨v₁, -u₁, -u₂, -u₃⟩ * ⟨v₂, u₁, u₂, u₃⟩ *
          ⟨v₃, 0, 0, 1⟩ * ⟨v₄, 0, 0, -1⟩ * ⟨τ, 0, 0, -1⟩ := by
      rw [chainEval_def, couplerEval_def]
      simp only [map_mul, TrivSqZeroExt.fst_mul, hp1, hp2, evalPoly_P3Poly, evalPoly_P4Poly,
        cJointElem_eq_dqMk, fst_dualNumberEquiv_dqMk]
    rw [firstClosureCondition_iff] at hC
    rcases hC with ⟨hi, hj, -, -, -, -, -⟩
    rw [hfst] at hi hj
    have hsq : (v₁ - v₂) ^ 2 * ((u₁ ^ 2 + u₂ ^ 2) * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1)) =
        0 := by
      calc (v₁ - v₂) ^ 2 * ((u₁ ^ 2 + u₂ ^ 2) * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1))
          = (⟨v₁, -u₁, -u₂, -u₃⟩ * ⟨v₂, u₁, u₂, u₃⟩ *
              ⟨v₃, 0, 0, 1⟩ * ⟨v₄, 0, 0, -1⟩ * ⟨τ, 0, 0, -1⟩ : ℍ[ℝ]).imI ^ 2 +
            (⟨v₁, -u₁, -u₂, -u₃⟩ * ⟨v₂, u₁, u₂, u₃⟩ *
              ⟨v₃, 0, 0, 1⟩ * ⟨v₄, 0, 0, -1⟩ * ⟨τ, 0, 0, -1⟩ : ℍ[ℝ]).imJ ^ 2 := by
            simp only [QuaternionAlgebra.imI_mul, QuaternionAlgebra.imJ_mul,
              QuaternionAlgebra.re_mul, QuaternionAlgebra.imK_mul]
            ring
        _ = 0 := by rw [hi, hj]; ring
    have hpos_fac : 0 < (u₁ ^ 2 + u₂ ^ 2) * (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1) := by
      positivity
    exact sub_eq_zero.mp
      (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_right (ne_of_gt hpos_fac)))
  subst hv12
  rw [chainEval_def, couplerEval_def, hprod, eval_TPoly_mul_P3_mul_P4, cJointElem_eq_dqMk,
    dqMk_mul, firstClosureCondition_iff, fst_dualNumberEquiv_dqMk, snd_dualNumberEquiv_dqMk] at hC
  rcases hC with ⟨-, -, hk, -, hdi, hdj, hdk⟩
  dsimp only at hk hdi hdj hdk
  have htau_lin : τ * (v₃ - v₄) + (v₃ * v₄ + 1) = 0 := by
    have : (0 : ℝ) < v₁ ^ 2 + 1 := by positivity
    nlinarith
  have hv34 : v₃ ≠ v₄ := by
    intro heq; rw [heq] at htau_lin
    have : (0 : ℝ) < v₄ ^ 2 + 1 := by positivity
    nlinarith
  have htau : τ = -(v₃ * v₄ + 1) / (v₃ - v₄) := by
    rw [eq_div_iff (sub_ne_zero.mpr hv34)]; linarith
  have hs : s = -(b * v₁ - c) / (v₁ ^ 2 + 1) := by
    have hcomb : ((v₃ * v₄ + 1) * τ - (v₃ - v₄)) ^ 2 + (τ * (v₃ - v₄) + (v₃ * v₄ + 1)) ^ 2 =
        (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1) := by ring
    have hpos_rot : 0 < (v₃ ^ 2 + 1) * (v₄ ^ 2 + 1) * (τ ^ 2 + 1) := by positivity
    have hre_ne : (v₃ * v₄ + 1) * τ - (v₃ - v₄) ≠ 0 := by
      intro h0; rw [h0, htau_lin] at hcomb; linarith
    have hdk_fac : ((v₃ * v₄ + 1) * τ - (v₃ - v₄)) * (s * (v₁ ^ 2 + 1) + b * v₁ - c) = 0 := by
      linear_combination -hdk
    have hv1_ne : v₁ ^ 2 + 1 ≠ 0 := by positivity
    rw [eq_div_iff hv1_ne]; linarith [(mul_eq_zero.mp hdk_fac).resolve_left hre_ne]
  obtain ⟨hdi0, hdj0⟩ := dual_ij_eq_zero_of_rot
    (show coupDualI b c q₁ q₂ v₁ v₃ v₄ * τ - coupDualJ b c q₁ q₂ v₁ v₃ v₄ = 0 by
      linear_combination hdi)
    (show coupDualJ b c q₁ q₂ v₁ v₃ v₄ * τ + coupDualI b c q₁ q₂ v₁ v₃ v₄ = 0 by
      linear_combination hdj)
  have hres : (v₁ - v₃) * firstModeF b c q₁ q₂ v₁ v₃ = 0 := by
    have hU := coupDual_rot_U (b := b) (c := c) (v₁ := v₁) (v₃ := v₃) (v₄ := v₄) h4q
    have hV := coupDual_rot_V (b := b) (c := c) (v₁ := v₁) (v₃ := v₃) (v₄ := v₄) h4q
    rw [hdi0, hdj0] at hU hV
    rw [firstModeF_def]
    linear_combination (norm := ring)
      ((v₁ - v₃) * (2 * b * c * v₁ + (b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2))) -
        8 * (q₁ ^ 2 + q₂ ^ 2) * v₁) * hU -
      ((v₁ - v₃) * ((b ^ 2 - c ^ 2 + 4 * (q₁ ^ 2 + q₂ ^ 2)) * v₁ - 2 * b * c) +
        8 * (q₁ ^ 2 + q₂ ^ 2) * v₁ * v₃) * hV
  exact ⟨rfl, hv34, htau, hs, hres⟩

/-- Elimination theorem for the first assembly mode in the generic case
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 ≠ 0`: any configuration satisfying `FirstClosureCondition`
forces `v₁ = v₂`, `v₃ ≠ v₄`, `τ = -(v₃ v₄ + 1) / (v₃ - v₄)`, `s = -(b v₁ - c) / (v₁^2 + 1)`,
and `(v₁ - v₃) * firstModeF b c q₁ q₂ v₁ v₃ = 0`. -/
theorem firstClosure_elimination_generic {b c q₁ q₂ z₁ z₂ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0) (hq : q₁ ≠ 0 ∨ q₂ ≠ 0)
    (hgen : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 ≠ 0)
    (hC : FirstClosureCondition
      (chainEval (P1GenericPoly b c q₁ q₂ z₁ z₂)
        (P2GenericPoly b c q₁ q₂ z₁ z₂ (z3Generic b c q₁ q₂ z₁ z₂))
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ = v₂ ∧ v₃ ≠ v₄ ∧ τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧
      s = -(b * v₁ - c) / (v₁ ^ 2 + 1) ∧
      (v₁ - v₃) * firstModeF b c q₁ q₂ v₁ v₃ = 0 := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  set den := b ^ 2 + c ^ 2 + 4 * q₁ ^ 2 + 4 * q₂ ^ 2
  have hden_pos : 0 < den := by positivity
  set u₁ := 4 * (b * q₁ - c * q₂) / den
  set u₂ := 4 * (b * q₂ + c * q₁) / den
  set u₃ := -(b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2) / den
  have hu_pos : 0 < u₁ ^ 2 + u₂ ^ 2 := by
    have hnum : u₁ ^ 2 + u₂ ^ 2 = 16 * (b ^ 2 + c ^ 2) * (q₁ ^ 2 + q₂ ^ 2) / den ^ 2 := by
      simp only [u₁, u₂]; field_simp [ne_of_gt hden_pos]; ring
    rw [hnum]; positivity
  refine firstClosure_elim_of_T u₁ u₂ u₃ hq hu_pos ?_ ?_
    (eval_P1Generic_mul_P2Generic hq hgen v₁) hC
  · rw [evalPoly_P1GenericPoly, fst_dualNumberEquiv_dqMk]
    exact QuaternionAlgebra.ext rfl rfl rfl (by dsimp only [u₃, den]; ring)
  · rw [evalPoly_P2GenericPoly, fst_dualNumberEquiv_dqMk]

/-- Elimination theorem for the first assembly mode in the special case
`b^2 + c^2 - 4 q₁^2 - 4 q₂^2 = 0`: any configuration satisfying `FirstClosureCondition`
forces `v₁ = v₂`, `v₃ ≠ v₄`, `τ = -(v₃ v₄ + 1) / (v₃ - v₄)`, `s = -(b v₁ - c) / (v₁^2 + 1)`,
and `(v₁ - v₃) * firstModeF b c q₁ q₂ v₁ v₃ = 0`. -/
theorem firstClosure_elimination_special {b c q₁ q₂ z z₃ v₁ v₂ v₃ v₄ τ s : ℝ}
    (hbc : b ≠ 0 ∨ c ≠ 0)
    (hspec : b ^ 2 + c ^ 2 - 4 * q₁ ^ 2 - 4 * q₂ ^ 2 = 0)
    (hC : FirstClosureCondition
      (chainEval (P1SpecialPoly b c q₁ q₂ z z₃)
        (P2SpecialPoly b c q₁ q₂
          (z1Special b c q₁ q₂ z) (z2Special b c q₁ q₂ z) z₃)
        (P3Poly b c q₁ q₂) (P4Poly q₁ q₂) v₁ v₂ v₃ v₄ τ s)) :
    v₁ = v₂ ∧ v₃ ≠ v₄ ∧ τ = -(v₃ * v₄ + 1) / (v₃ - v₄) ∧
      s = -(b * v₁ - c) / (v₁ ^ 2 + 1) ∧
      (v₁ - v₃) * firstModeF b c q₁ q₂ v₁ v₃ = 0 := by
  have hbc_pos : 0 < b ^ 2 + c ^ 2 := sq_add_sq_pos_of_or_ne_zero hbc
  have hq : q₁ ≠ 0 ∨ q₂ ≠ 0 := by
    by_contra h; push Not at h; rcases h with ⟨rfl, rfl⟩; linarith
  have hq_pos : 0 < q₁ ^ 2 + q₂ ^ 2 := sq_add_sq_pos_of_or_ne_zero hq
  set den := b ^ 2 + c ^ 2
  set u₁ := 2 * (b * q₁ - c * q₂) / den
  set u₂ := 2 * (b * q₂ + c * q₁) / den
  have hu_pos : 0 < u₁ ^ 2 + u₂ ^ 2 := by
    have hnum : u₁ ^ 2 + u₂ ^ 2 = 4 * (b ^ 2 + c ^ 2) * (q₁ ^ 2 + q₂ ^ 2) / den ^ 2 := by
      simp only [u₁, u₂]; field_simp [ne_of_gt hbc_pos]; ring
    rw [hnum]; positivity
  refine firstClosure_elim_of_T u₁ u₂ 0 hq hu_pos ?_ ?_
    (eval_P1Special_mul_P2Special hbc hspec v₁) hC
  · rw [evalPoly_P1SpecialPoly, fst_dualNumberEquiv_dqMk]; simp [u₁, u₂, den]
  · rw [evalPoly_P2SpecialPoly, fst_dualNumberEquiv_dqMk]

end Papers.arxiv_2307_16546
