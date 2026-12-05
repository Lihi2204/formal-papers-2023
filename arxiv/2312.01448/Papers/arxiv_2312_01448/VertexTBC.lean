module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. R. Yusupov, M. Ehrhardt, Kh. Sh.
   Matyokubov, D. U. Matrasulov, "Driven transparent quantum graphs", arXiv:2312.01448 (v1),
   https://arxiv.org/abs/2312.01448v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01448.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derivation of the Vertex Sum Rule from Transparent Boundary Conditions

Formalization of Section 3.2 of `arXiv:2312.01448v1` ("Derivation of the sum rule using the
transparent boundary conditions").

## Main declarations

* `Papers.arxiv_2312_01448.HasSecondOrderTBCOutward`,
  `Papers.arxiv_2312_01448.HasFourthOrderTBCOutward`: second-order (`tbcG1`) and
  fourth-order (`tbcG2`) stationary TBC boundary predicates at `x = 0` with outward orientation
  sign `sgn : ℝ` (`-1` on incoming/computational bonds, `+1` on outgoing/external bonds).
* `Papers.arxiv_2312_01448.vertexTBC_currentConservation_eq`,
  `Papers.arxiv_2312_01448.vertexTBC_continuity_eq`,
  `Papers.arxiv_2312_01448.vertexTBC_identity`,
  `Papers.arxiv_2312_01448.fourthOrderTBC_of_sumRule`,
  `Papers.arxiv_2312_01448.sumRule_iff_fourthOrderTBC`,
  `Papers.arxiv_2312_01448.hasFourthOrderTBCOutward_iff_sumRule`: fourth-order vertex TBC
  derivation (`cc`, `cc1`, `cc2`, `smrule`) and equivalence with `SumRule α i`.
* `Papers.arxiv_2312_01448.secondOrderTBC_identity`,
  `Papers.arxiv_2312_01448.secondOrderTBC_of_sumRule`,
  `Papers.arxiv_2312_01448.sumRule_iff_secondOrderTBC`,
  `Papers.arxiv_2312_01448.hasSecondOrderTBCOutward_iff_sumRule`: second-order TBC variant
  needing only potential continuity `V_j(0) = V_i(0)` without derivative matching.
* `Papers.arxiv_2312_01448.multiLead_fourthOrderTBC_identity`,
  `Papers.arxiv_2312_01448.multiLead_fourthOrderTBC_iff_sumRule`: multi-lead generalization
  (`cc3`) and equivalence with `MultiLeadSumRule M α`.
* `Papers.arxiv_2312_01448.deriv_potential_eq_zero_of_all_pairs`,
  `Papers.arxiv_2312_01448.potential_deriv_eq_zero_of_all_bonds_fourthOrder`: symmetry
  precision lemma forcing `V_j'(0) = 0` when `3 ≤ N` and every bond pair satisfies
  `V_j'(0) = -V_i'(0)`.

## Source correspondence

* `main.tex` (`arXiv:2312.01448v1`), Section 3.2:
  `tbcG1`, `tbcG2`, `cc`, `cc1`, `cc2`, `smrule`, `cc3`, and the multi-lead sum rule.
-/

public section

namespace Papers.arxiv_2312_01448

open Finset

/-! ### 1. Stationary TBC Predicates at the Central Vertex -/

/-- Second-order stationary TBC `tbcG1` at `x = 0` with outward normal sign `sgn` (`-1` for
incoming/computational bond `-d/dx`, `+1` for outgoing/external bond `+d/dx`). -/
def HasSecondOrderTBCOutward (E : ℝ) (V : ℝ → ℝ) (φ : ℝ → ℂ) (sgn : ℝ) : Prop :=
  (sgn : ℂ) * deriv φ 0 = secondOrderTBCCoeff E (V 0) * φ 0

/-- Definitional unfolding of `HasSecondOrderTBCOutward`. -/
theorem hasSecondOrderTBCOutward_def (E : ℝ) (V : ℝ → ℝ) (φ : ℝ → ℂ) (sgn : ℝ) :
    HasSecondOrderTBCOutward E V φ sgn =
      ((sgn : ℂ) * deriv φ 0 = secondOrderTBCCoeff E (V 0) * φ 0) :=
  HasSecondOrderTBCOutward.eq_1 E V φ sgn

@[simp] theorem hasSecondOrderTBCOutward_iff {E : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℂ} {sgn : ℝ} :
    HasSecondOrderTBCOutward E V φ sgn ↔
      (sgn : ℂ) * deriv φ 0 = secondOrderTBCCoeff E (V 0) * φ 0 := by
  rw [hasSecondOrderTBCOutward_def]

/-- Outgoing-to-incoming specialization of `HasSecondOrderTBCOutward` at `sgn = -1`. -/
theorem hasSecondOrderTBCOutward_neg_one_iff {E : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℂ} :
    HasSecondOrderTBCOutward E V φ (-1) ↔
      -deriv φ 0 = secondOrderTBCCoeff E (V 0) * φ 0 := by
  simp [hasSecondOrderTBCOutward_iff]

/-- Outgoing specialization of `HasSecondOrderTBCOutward` at `sgn = 1`. -/
theorem hasSecondOrderTBCOutward_one_iff {E : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℂ} :
    HasSecondOrderTBCOutward E V φ 1 ↔
      deriv φ 0 = secondOrderTBCCoeff E (V 0) * φ 0 := by
  simp [hasSecondOrderTBCOutward_iff]

/-- Fourth-order stationary TBC `tbcG2` at `x = 0` with outward normal sign `sgn` (`-1` for
incoming/computational bond `-d/dx`, `+1` for outgoing/external bond `+d/dx`). -/
def HasFourthOrderTBCOutward (E : ℝ) (V : ℝ → ℝ) (φ : ℝ → ℂ) (sgn : ℝ) : Prop :=
  (sgn : ℂ) * deriv φ 0 = fourthOrderTBCCoeff E (V 0) (sgn * deriv V 0) * φ 0

/-- Definitional unfolding of `HasFourthOrderTBCOutward`. -/
theorem hasFourthOrderTBCOutward_def (E : ℝ) (V : ℝ → ℝ) (φ : ℝ → ℂ) (sgn : ℝ) :
    HasFourthOrderTBCOutward E V φ sgn =
      ((sgn : ℂ) * deriv φ 0 = fourthOrderTBCCoeff E (V 0) (sgn * deriv V 0) * φ 0) :=
  HasFourthOrderTBCOutward.eq_1 E V φ sgn

@[simp] theorem hasFourthOrderTBCOutward_iff {E : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℂ} {sgn : ℝ} :
    HasFourthOrderTBCOutward E V φ sgn ↔
      (sgn : ℂ) * deriv φ 0 = fourthOrderTBCCoeff E (V 0) (sgn * deriv V 0) * φ 0 := by
  rw [hasFourthOrderTBCOutward_def]

/-- Outgoing-to-incoming specialization of `HasFourthOrderTBCOutward` at `sgn = -1`. -/
theorem hasFourthOrderTBCOutward_neg_one_iff {E : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℂ} :
    HasFourthOrderTBCOutward E V φ (-1) ↔
      -deriv φ 0 = fourthOrderTBCCoeff E (V 0) (-deriv V 0) * φ 0 := by
  simp [hasFourthOrderTBCOutward_iff]

/-- Outgoing specialization of `HasFourthOrderTBCOutward` at `sgn = 1`. -/
theorem hasFourthOrderTBCOutward_one_iff {E : ℝ} {V : ℝ → ℝ} {φ : ℝ → ℂ} :
    HasFourthOrderTBCOutward E V φ 1 ↔
      deriv φ 0 = fourthOrderTBCCoeff E (V 0) (deriv V 0) * φ 0 := by
  simp [hasFourthOrderTBCOutward_iff]

/-! ### 2. Fourth-Order and Second-Order Vertex TBC Sum-Rule Derivations -/

private lemma vertexTBC_general_identity {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {φ : Fin N → ℝ → ℂ} {i : Fin N} {c : Fin N → ℂ} {c₀ : ℂ}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i, deriv (φ j) 0 = c j * φ j 0)
    (hc : ∀ j ∈ Finset.univ.erase i, c j = c₀) :
    -deriv (φ i) 0 = c₀ * φ i 0 * ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2 := by
  have hαi : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i)
  rw [satisfiesContinuity_iff] at hbc1
  rw [satisfiesCurrentConservation_iff,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hbc2
  have hsum : (∑ j ∈ Finset.univ.erase i, (α j : ℂ)⁻¹ * deriv (φ j) 0) =
      (α i : ℂ)⁻¹ * (c₀ * φ i 0 * ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
    have hφ : φ j 0 = ((α i : ℂ) / (α j : ℂ)) * φ i 0 := by
      have h1 := hbc1 j i; field_simp; simpa [mul_comm] using h1
    rw [htbc j hj, hc j hj, hφ]; push_cast; field_simp
  rw [hsum] at hbc2
  have hmul := congrArg ((α i : ℂ) * ·) hbc2
  simp only [mul_add, ← mul_assoc, mul_inv_cancel₀ hαi, one_mul, mul_zero] at hmul
  exact neg_eq_iff_add_eq_zero.mpr hmul

/-- Step `cc`: substituting the fourth-order external-bond TBCs `tbcG2` into current
conservation `bc2`. -/
theorem vertexTBC_currentConservation_eq {N : ℕ} {α : Fin N → ℝ} {V : Fin N → ℝ → ℝ}
    {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N} (hcc : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i,
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0) :
    (α i : ℂ)⁻¹ * deriv (φ i) 0 + ∑ j ∈ Finset.univ.erase i,
        (α j : ℂ)⁻¹ * (fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0) = 0 := by
  rw [satisfiesCurrentConservation_iff,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hcc
  calc (α i : ℂ)⁻¹ * deriv (φ i) 0 + ∑ j ∈ Finset.univ.erase i,
        (α j : ℂ)⁻¹ * (fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0)
      = (α i : ℂ)⁻¹ * deriv (φ i) 0 +
          ∑ j ∈ Finset.univ.erase i, (α j : ℂ)⁻¹ * deriv (φ j) 0 := by
        congr 1; refine Finset.sum_congr rfl fun j hj ↦ by rw [htbc j hj]
    _ = 0 := hcc

/-- Step `cc1`: eliminating `φ_j(0)` in terms of `φ_i(0)` via generalized continuity `bc1`. -/
theorem vertexTBC_continuity_eq {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i,
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0) :
    (α i : ℂ)⁻¹ * deriv (φ i) 0 + ∑ j ∈ Finset.univ.erase i,
        ((α i : ℂ) / (α j : ℂ) ^ 2) *
          (fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ i 0) = 0 := by
  have hcc := vertexTBC_currentConservation_eq hbc2 htbc
  rw [satisfiesContinuity_iff] at hbc1
  calc (α i : ℂ)⁻¹ * deriv (φ i) 0 + ∑ j ∈ Finset.univ.erase i,
        ((α i : ℂ) / (α j : ℂ) ^ 2) *
          (fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ i 0)
      = (α i : ℂ)⁻¹ * deriv (φ i) 0 + ∑ j ∈ Finset.univ.erase i,
          (α j : ℂ)⁻¹ * (fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0) := by
        congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
        have hφ : φ j 0 = ((α i : ℂ) / (α j : ℂ)) * φ i 0 := by
          have h1 := hbc1 j i; field_simp; simpa [mul_comm] using h1
        rw [hφ]; field_simp
    _ = 0 := hcc

/-- Step `cc2`: under `V_j(0) = V_i(0)` and `V_j'(0) = -V_i'(0)` on external bonds `j ≠ i`,
the fourth-order vertex boundary relation expresses `-φ_i'(0)` as the fourth-order TBC term
multiplied by `∑_{j ≠ i} (α_i / α_j)^2`. -/
theorem vertexTBC_identity {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i,
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0)
    (hdV : ∀ j ∈ Finset.univ.erase i, deriv (V j) 0 = -deriv (V i) 0) :
    -deriv (φ i) 0 = fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 *
      ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2 :=
  vertexTBC_general_identity hα hbc1 hbc2 htbc fun j hj ↦ by rw [hV j hj, hdV j hj]

/-- When `SumRule α i` holds, bond `i` inherits the fourth-order TBC `tbcG2` (`smrule`). -/
theorem fourthOrderTBC_of_sumRule {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i,
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0)
    (hdV : ∀ j ∈ Finset.univ.erase i, deriv (V j) 0 = -deriv (V i) 0)
    (hsum : SumRule α i) :
    -deriv (φ i) 0 = fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 := by
  have hid := vertexTBC_identity hα hbc1 hbc2 htbc hV hdV
  have h1 : (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) = 1 := by
    have hr := (sumRule_iff_sum_div_sq_eq_one (hα i)).mp hsum
    have hcast : (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) =
        ((∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hr, Complex.ofReal_one]
  rw [hid, h1, mul_one]

/-- When `fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 ≠ 0`, bond `i` satisfies
the fourth-order TBC if and only if `SumRule α i` holds. -/
theorem sumRule_iff_fourthOrderTBC {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i,
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0)
    (hdV : ∀ j ∈ Finset.univ.erase i, deriv (V j) 0 = -deriv (V i) 0)
    (hcoeff : fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 ≠ 0) :
    (-deriv (φ i) 0 = fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0) ↔
      SumRule α i := by
  refine ⟨fun htbc_i ↦ ?_, fourthOrderTBC_of_sumRule hα hbc1 hbc2 htbc hV hdV⟩
  have hid := vertexTBC_identity hα hbc1 hbc2 htbc hV hdV
  rw [htbc_i] at hid
  have h1 : (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) = 1 :=
    (mul_left_cancel₀ hcoeff ((mul_one _).trans hid)).symm
  have hcast : ((∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast at h1 ⊢; exact h1
  exact (sumRule_iff_sum_div_sq_eq_one (hα i)).mpr
    (Complex.ofReal_injective (by simpa using hcast))

/-- Outward-predicate form of `sumRule_iff_fourthOrderTBC` using `HasFourthOrderTBCOutward`. -/
theorem hasFourthOrderTBCOutward_iff_sumRule {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i, HasFourthOrderTBCOutward E (V j) (φ j) 1)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0)
    (hdV : ∀ j ∈ Finset.univ.erase i, deriv (V j) 0 = -deriv (V i) 0)
    (hcoeff : fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 ≠ 0) :
    HasFourthOrderTBCOutward E (V i) (φ i) (-1) ↔ SumRule α i := by
  simp only [hasFourthOrderTBCOutward_neg_one_iff]
  exact sumRule_iff_fourthOrderTBC hα hbc1 hbc2
    (fun j hj ↦ (hasFourthOrderTBCOutward_one_iff.mp (htbc j hj))) hV hdV hcoeff

/-- Second-order TBC identity (`tbcG1`): requires only `V_j(0) = V_i(0)` on external bonds,
without matching `deriv (V j) 0`. -/
theorem secondOrderTBC_identity {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i, deriv (φ j) 0 = secondOrderTBCCoeff E (V j 0) * φ j 0)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0) :
    -deriv (φ i) 0 = secondOrderTBCCoeff E (V i 0) * φ i 0 *
      ∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2 :=
  vertexTBC_general_identity hα hbc1 hbc2 htbc fun j hj ↦ by rw [hV j hj]

/-- Second-order TBC variant: assuming only `V_j(0) = V_i(0)` (no derivative matching) and
`SumRule α i`, bond `i` satisfies the second-order TBC `tbcG1`. -/
theorem secondOrderTBC_of_sumRule {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i, deriv (φ j) 0 = secondOrderTBCCoeff E (V j 0) * φ j 0)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0) (hsum : SumRule α i) :
    -deriv (φ i) 0 = secondOrderTBCCoeff E (V i 0) * φ i 0 := by
  have hid := secondOrderTBC_identity hα hbc1 hbc2 htbc hV
  have h1 : (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) = 1 := by
    have hr := (sumRule_iff_sum_div_sq_eq_one (hα i)).mp hsum
    have hcast : (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) =
        ((∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, hr, Complex.ofReal_one]
  rw [hid, h1, mul_one]

/-- When `secondOrderTBCCoeff E (V i 0) * φ i 0 ≠ 0` and `V_j(0) = V_i(0)`, bond `i` satisfies
the second-order TBC if and only if `SumRule α i` holds. -/
theorem sumRule_iff_secondOrderTBC {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i, deriv (φ j) 0 = secondOrderTBCCoeff E (V j 0) * φ j 0)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0)
    (hcoeff : secondOrderTBCCoeff E (V i 0) * φ i 0 ≠ 0) :
    (-deriv (φ i) 0 = secondOrderTBCCoeff E (V i 0) * φ i 0) ↔ SumRule α i := by
  refine ⟨fun htbc_i ↦ ?_, secondOrderTBC_of_sumRule hα hbc1 hbc2 htbc hV⟩
  have hid := secondOrderTBC_identity hα hbc1 hbc2 htbc hV
  rw [htbc_i] at hid
  have h1 : (∑ j ∈ Finset.univ.erase i, ((α i / α j : ℝ) : ℂ) ^ 2) = 1 :=
    (mul_left_cancel₀ hcoeff ((mul_one _).trans hid)).symm
  have hcast : ((∑ j ∈ Finset.univ.erase i, (α i / α j) ^ 2 : ℝ) : ℂ) = 1 := by
    push_cast at h1 ⊢; exact h1
  exact (sumRule_iff_sum_div_sq_eq_one (hα i)).mpr
    (Complex.ofReal_injective (by simpa using hcast))

/-- Outward-predicate form of `sumRule_iff_secondOrderTBC` using `HasSecondOrderTBCOutward`. -/
theorem hasSecondOrderTBCOutward_iff_sumRule {N : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N}
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc : ∀ j ∈ Finset.univ.erase i, HasSecondOrderTBCOutward E (V j) (φ j) 1)
    (hV : ∀ j ∈ Finset.univ.erase i, V j 0 = V i 0)
    (hcoeff : secondOrderTBCCoeff E (V i 0) * φ i 0 ≠ 0) :
    HasSecondOrderTBCOutward E (V i) (φ i) (-1) ↔ SumRule α i := by
  simp only [hasSecondOrderTBCOutward_neg_one_iff]
  exact sumRule_iff_secondOrderTBC hα hbc1 hbc2
    (fun j hj ↦ (hasSecondOrderTBCOutward_one_iff.mp (htbc j hj))) hV hcoeff

/-! ### 3. Multi-Lead Generalization (`cc3`, Eq. 443) -/

/-- Multi-lead fourth-order TBC identity `cc3`: for `M` incoming leads (`j < M`) and
`N - M` outgoing leads (`M ≤ j`), an incoming bond `i` (`(i : ℕ) < M`) satisfies `-φ_i'(0) =
fourthOrderTBCCoeff E (V_i(0)) (-V_i'(0)) φ_i(0) * (-∑_{j≠i, j<M} (α_i/α_j)^2 + ∑_{M≤j}
(α_i/α_j)^2)`. -/
theorem multiLead_fourthOrderTBC_identity {N M : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N} (hiM : (i : ℕ) < M)
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc_in : ∀ j ∈ Finset.univ.erase i, (j : ℕ) < M →
      -deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (-deriv (V j) 0) * φ j 0)
    (htbc_out : ∀ j : Fin N, M ≤ (j : ℕ) →
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0)
    (hV : ∀ j : Fin N, V j 0 = V i 0)
    (hdV_in : ∀ j : Fin N, (j : ℕ) < M → deriv (V j) 0 = deriv (V i) 0)
    (hdV_out : ∀ j : Fin N, M ≤ (j : ℕ) → deriv (V j) 0 = -deriv (V i) 0) :
    -deriv (φ i) 0 =
      fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 *
        (-(∑ j ∈ Finset.univ.erase i,
            if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) +
          ∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) := by
  let C : ℂ := fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0
  have hαi : (α i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα i)
  rw [satisfiesContinuity_iff] at hbc1
  rw [satisfiesCurrentConservation_iff,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)] at hbc2
  have hterm : ∀ j ∈ Finset.univ.erase i,
      (α j : ℂ)⁻¹ * deriv (φ j) 0 =
        (α i : ℂ)⁻¹ * C *
          ((if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) -
            if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) := by
    intro j hj
    have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
    have hφ : φ j 0 = ((α i : ℂ) / (α j : ℂ)) * φ i 0 := by
      have h1 := hbc1 j i; field_simp; simpa [mul_comm] using h1
    by_cases hjM : (j : ℕ) < M
    · have hnot : ¬ M ≤ (j : ℕ) := not_le.mpr hjM
      have hd : deriv (φ j) 0 = -fourthOrderTBCCoeff E (V j 0) (-deriv (V j) 0) * φ j 0 := by
        have h := htbc_in j hj hjM; linear_combination -h
      rw [hd, hV j, hdV_in j hjM, hφ]
      simp only [hjM, hnot, ↓reduceIte, zero_sub]
      dsimp only [C]; push_cast; field_simp
    · have hle : M ≤ (j : ℕ) := not_lt.mp hjM
      rw [htbc_out j hle, hV j, hdV_out j hle, hφ]
      simp only [hjM, hle, ↓reduceIte, sub_zero]
      dsimp only [C]; push_cast; field_simp
  have hsum_erase :
      (∑ j ∈ Finset.univ.erase i, (α j : ℂ)⁻¹ * deriv (φ j) 0) =
        (α i : ℂ)⁻¹ * C *
          (-(∑ j ∈ Finset.univ.erase i,
              if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) +
            ∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) := by
    have h1 : (∑ j ∈ Finset.univ.erase i, (α j : ℂ)⁻¹ * deriv (φ j) 0) =
        (α i : ℂ)⁻¹ * C * ∑ j ∈ Finset.univ.erase i,
          ((if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) -
            if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl hterm
    have hout : (∑ j ∈ Finset.univ.erase i,
          if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) =
        ∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      simp [not_le.mpr hiM]
    rw [h1, Finset.sum_sub_distrib, hout, sub_eq_neg_add]
  rw [hsum_erase] at hbc2
  have hmul := congrArg ((α i : ℂ) * ·) hbc2
  rw [mul_add, mul_zero, ← mul_assoc, mul_inv_cancel₀ hαi, one_mul,
    ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hαi, one_mul] at hmul
  exact neg_eq_iff_add_eq_zero.mpr hmul

/-- When `fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 ≠ 0`, incoming bond `i`
satisfies the fourth-order TBC if and only if `MultiLeadSumRule M α` holds. -/
theorem multiLead_fourthOrderTBC_iff_sumRule {N M : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {V : Fin N → ℝ → ℝ} {φ : Fin N → ℝ → ℂ} {E : ℝ} {i : Fin N} (hiM : (i : ℕ) < M)
    (hbc1 : SatisfiesContinuity α φ) (hbc2 : SatisfiesCurrentConservation α φ)
    (htbc_in : ∀ j ∈ Finset.univ.erase i, (j : ℕ) < M →
      -deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (-deriv (V j) 0) * φ j 0)
    (htbc_out : ∀ j : Fin N, M ≤ (j : ℕ) →
      deriv (φ j) 0 = fourthOrderTBCCoeff E (V j 0) (deriv (V j) 0) * φ j 0)
    (hV : ∀ j : Fin N, V j 0 = V i 0)
    (hdV_in : ∀ j : Fin N, (j : ℕ) < M → deriv (V j) 0 = deriv (V i) 0)
    (hdV_out : ∀ j : Fin N, M ≤ (j : ℕ) → deriv (V j) 0 = -deriv (V i) 0)
    (hcoeff : fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0 ≠ 0) :
    (-deriv (φ i) 0 = fourthOrderTBCCoeff E (V i 0) (-deriv (V i) 0) * φ i 0) ↔
      MultiLeadSumRule M α := by
  have hid := multiLead_fourthOrderTBC_identity hα hiM hbc1 hbc2 htbc_in htbc_out
    hV hdV_in hdV_out
  have hαi : α i ≠ 0 := hα i
  have hαi2 : α i ^ 2 ≠ 0 := pow_ne_zero 2 hαi
  have hsplit_in :
      (1 : ℂ) + (∑ j ∈ Finset.univ.erase i,
          if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) =
        ∑ j : Fin N, if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
    simp [hiM, hαi]
  have hml_iff :
      ((∑ j : Fin N, if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) =
        ∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) ↔
        MultiLeadSumRule M α := by
    rw [multiLeadSumRule_iff]
    have hcastL : (∑ j : Fin N, if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) =
        ((α i ^ 2 * ∑ j : Fin N, if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
      split_ifs
      · push_cast; field_simp
      · simp
    have hcastR : (∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) =
        ((α i ^ 2 * ∑ j : Fin N, if M ≤ (j : ℕ) then (α j ^ 2)⁻¹ else 0 : ℝ) : ℂ) := by
      rw [Finset.mul_sum]; push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hαj : (α j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hα j)
      split_ifs
      · push_cast; field_simp
      · simp
    rw [hcastL, hcastR, Complex.ofReal_inj, mul_right_inj' hαi2]
  rw [← hml_iff]
  constructor
  · intro htbc_i
    rw [htbc_i] at hid
    have heq1 := (mul_left_cancel₀ hcoeff ((mul_one _).trans hid)).symm
    have heq2 : (1 : ℂ) + (∑ j ∈ Finset.univ.erase i,
          if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) =
        ∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0 := by
      linear_combination -heq1
    rwa [hsplit_in] at heq2
  · intro hml
    rw [← hsplit_in] at hml
    have heq1 : (-(∑ j ∈ Finset.univ.erase i,
          if (j : ℕ) < M then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) +
        ∑ j : Fin N, if M ≤ (j : ℕ) then ((α i / α j : ℝ) : ℂ) ^ 2 else 0) = 1 := by
      linear_combination -hml
    rw [hid, heq1, mul_one]

/-- When `MultiLeadSumRule M α` holds with nonzero weights `α` and at least one incoming lead
`(i : ℕ) < M`, there must exist at least one outgoing lead (`M < N`). -/
theorem multiLead_lt_of_sumRule {N M : ℕ} {α : Fin N → ℝ} (hα : ∀ j, α j ≠ 0)
    {i : Fin N} (hiM : (i : ℕ) < M) (hml : MultiLeadSumRule M α) : M < N := by
  by_contra hge
  have hMN : N ≤ M := not_lt.mp hge
  rw [multiLeadSumRule_iff] at hml
  have hrhs : (∑ j : Fin N, if M ≤ (j : ℕ) then (α j ^ 2)⁻¹ else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦
      ite_eq_right_iff.mpr fun h ↦ absurd (lt_of_lt_of_le j.isLt hMN) (not_lt.mpr h)
  have hlhs_pos : 0 < ∑ j : Fin N, if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0 := by
    have hle : (α i ^ 2)⁻¹ ≤ ∑ j : Fin N, if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0 := by
      have hmem := Finset.single_le_sum
        (f := fun j : Fin N ↦ if (j : ℕ) < M then (α j ^ 2)⁻¹ else 0)
        (fun j _ ↦ by split_ifs <;> positivity) (Finset.mem_univ i)
      simpa [hiM] using hmem
    exact lt_of_lt_of_le (inv_pos.mpr (sq_pos_of_ne_zero (hα i))) hle
  linarith

/-! ### 4. Symmetry Precision Lemma -/

/-- When `3 ≤ N` and every distinct pair `(i, j)` satisfies the opposite-derivative matching
`dV j = -dV i`, all derivatives `dV j` vanish. -/
theorem deriv_potential_eq_zero_of_all_pairs {N : ℕ} (hN : 3 ≤ N) (dV : Fin N → ℝ)
    (hdV : ∀ i j : Fin N, j ≠ i → dV j = -dV i) : ∀ j : Fin N, dV j = 0 := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  let i₂ : Fin N := ⟨2, by omega⟩
  have h01 : i₁ ≠ i₀ := by simp [Fin.ext_iff, i₀, i₁]
  have h02 : i₂ ≠ i₀ := by simp [Fin.ext_iff, i₀, i₂]
  have h12 : i₂ ≠ i₁ := by simp [Fin.ext_iff, i₁, i₂]
  have e1 := hdV i₀ i₁ h01
  have e2 := hdV i₀ i₂ h02
  have e3 := hdV i₁ i₂ h12
  have hi0 : dV i₀ = 0 := by linarith
  intro j
  by_cases hj : j = i₀
  · rw [hj, hi0]
  · rw [hdV i₀ j hj, hi0, neg_zero]

/-- On any star graph with `3 ≤ N` bonds, imposing `deriv (V j) 0 = -deriv (V i) 0` for all
distinct pairs `(i, j)` forces `deriv (V j) 0 = 0` for every bond. -/
theorem potential_deriv_eq_zero_of_all_bonds_fourthOrder {N : ℕ} (hN : 3 ≤ N)
    (V : Fin N → ℝ → ℝ)
    (hdV : ∀ i j : Fin N, j ≠ i → deriv (V j) 0 = -deriv (V i) 0) :
    ∀ j : Fin N, deriv (V j) 0 = 0 :=
  deriv_potential_eq_zero_of_all_pairs hN (fun j ↦ deriv (V j) 0) hdV

end Papers.arxiv_2312_01448
