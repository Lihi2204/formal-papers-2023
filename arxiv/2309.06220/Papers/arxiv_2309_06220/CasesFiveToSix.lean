module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_06220.CaseFour

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 Completeness: Cases 5–6 and Rank-`≤ 2` Reduction

Proofs of `3 ≤ rankQuad (redQuad 𝒪 H)` for minimal Cases 5–8 (`c = 4, 5, 6, 7`), reduction of
minimisable forms with `rankQuad ≤ 2` to `MainAlgIter 2`, and `MainAlgIter` for minimal Cases 5
(`c = 4`, `w = (0, 0, 1, 2)`, `col = 3`) and 6 (`c = 5`, `w = (0, 1, 1, 3)`, `col = 3`) of
Fisher–Liu (`arXiv:2309.06220v1`, Section 5, `\label{sec:proof}`), proved under standard Lean axioms
in `namespace Papers.«arxiv-2309.06220»`.

## Source correspondence

`main.tex` (`arXiv:2309.06220v1`), Section 5 (`\label{sec:proof}`,
Cases 5–6, lines 856–880).

## Formalization notes

In `arXiv:2309.06220v1`, Section 5, Case 6 (lines 872–875), the intermediate sentence claiming that
a `(1, 2, 1)` block-diagonal change of coordinates makes `H_{15} ≡ 0 (mod π^2)` fails at `p = 3`
(see `Papers.«arxiv-2309.06220».case6CounterH_blockDiag121_not_dvd_pi_sq` and
`## Formalization Notes` in `Papers/arxiv-2309.06220/README.md`). Here `case6_mainAlgIter` proves
Case 6 directly without eliminating `H_{15} mod π^2`, showing `span {e_{12}, e_{13}} ∈
step5Subspaces`, `0 ≤ valQuad` and `rankQuad ≤ 2` under Operation 1, completing via
`mainAlgIter_two_of_isMinimisable_of_rank_le_two`.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Residue-Rank Lower Bounds for Minimal Cases 5–8 -/

section RankLowerBounds

private theorem quad_apply_expand {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k))
    (z : Fin 6 → k) :
    Q z =
      coeffUpper Q 0 0 * z 0 * z 0 + coeffUpper Q 0 1 * z 0 * z 1 +
      coeffUpper Q 0 2 * z 0 * z 2 + coeffUpper Q 0 3 * z 0 * z 3 +
      coeffUpper Q 0 4 * z 0 * z 4 + coeffUpper Q 0 5 * z 0 * z 5 +
      coeffUpper Q 1 1 * z 1 * z 1 + coeffUpper Q 1 2 * z 1 * z 2 +
      coeffUpper Q 1 3 * z 1 * z 3 + coeffUpper Q 1 4 * z 1 * z 4 +
      coeffUpper Q 1 5 * z 1 * z 5 + coeffUpper Q 2 2 * z 2 * z 2 +
      coeffUpper Q 2 3 * z 2 * z 3 + coeffUpper Q 2 4 * z 2 * z 4 +
      coeffUpper Q 2 5 * z 2 * z 5 + coeffUpper Q 3 3 * z 3 * z 3 +
      coeffUpper Q 3 4 * z 3 * z 4 + coeffUpper Q 3 5 * z 3 * z 5 +
      coeffUpper Q 4 4 * z 4 * z 4 + coeffUpper Q 4 5 * z 4 * z 5 +
      coeffUpper Q 5 5 * z 5 * z 5 := by
  rw [quad_apply_eq_sum_coeffUpper, Fin.sum_univ_six]
  have s0 : Finset.Ici (0 : Fin 6) = {0, 1, 2, 3, 4, 5} := by decide
  have s1 : Finset.Ici (1 : Fin 6) = {1, 2, 3, 4, 5} := by decide
  have s2 : Finset.Ici (2 : Fin 6) = {2, 3, 4, 5} := by decide
  have s3 : Finset.Ici (3 : Fin 6) = {3, 4, 5} := by decide
  have s4 : Finset.Ici (4 : Fin 6) = {4, 5} := by decide
  have s5 : Finset.Ici (5 : Fin 6) = {5} := by decide
  rw [s0, s1, s2, s3, s4, s5]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self,
    not_false_eq_true, Finset.sum_insert, Finset.sum_singleton]
  ring

private theorem finrank_comap_spanFin6 {k : Type*} [Field k] (Q : QuadraticForm k (Fin 6 → k))
    {V : Type*} [AddCommGroup V] [Module k V] (φ : kerQuad Q →ₗ[k] V)
    (s : Finset (Fin 6)) (hle : spanFin6 s ≤ kerQuad Q)
    (hker_sub : LinearMap.ker φ = (spanFin6 (k := k) s).comap (kerQuad Q).subtype) :
    Module.finrank k (LinearMap.ker φ) = s.card := by
  have hmap : (LinearMap.ker φ).map (kerQuad Q).subtype = spanFin6 (k := k) s := by
    rw [hker_sub, Submodule.map_comap_eq_self ((Submodule.range_subtype (kerQuad Q)).symm ▸ hle)]
  have hrng : (LinearMap.ker φ).map (kerQuad Q).subtype =
      LinearMap.range ((kerQuad Q).subtype.comp (LinearMap.ker φ).subtype) := by
    ext v; simp
  have hinj : Function.Injective ((kerQuad Q).subtype.comp (LinearMap.ker φ).subtype) :=
    (kerQuad Q).injective_subtype.comp (LinearMap.ker φ).injective_subtype
  rw [← LinearMap.finrank_range_of_inj hinj, ← hrng, hmap, finrank_spanFin6]

private theorem case5_exists_blockDiag211_vanish_15 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 4 H) :
    ∃ B : GL (Fin 4) 𝒪,
      CaseTableHyp 𝒪 (K := K) 4 (quadGLOAct H B) ∧
      coeffUpper (redQuad 𝒪 (quadGLOAct H B)) 1 5 = 0 := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  let c15 := coeffUpper Q 1 5
  let c25 := coeffUpper Q 2 5
  by_cases hc : c15 = 0 ∧ c25 = 0
  · exact ⟨1, by simpa using hH, by rw [quadGLOAct_one]; exact hc.1⟩
  · have hne : c25 ≠ 0 ∨ -c15 ≠ 0 := by
      by_contra! h0
      exact hc ⟨neg_eq_zero.mp h0.2, h0.1⟩
    obtain ⟨M, hMdet, hM0, hM1⟩ := exists_det_ne_zero_col0 hne
    obtain ⟨A, hA⟩ := liftGL2 M hMdet
    let B := blockDiag211GL A 1 1
    have hB : CaseTableHyp 𝒪 (K := K) 4 (quadGLOAct H B) :=
      caseTableHyp_blockDiag211GL 𝒪 hπ H A 1 1 rfl hH
    have hB_bar : Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) B =
        blockDiag211GL (Matrix.GeneralLinearGroup.mk'' M (isUnit_iff_ne_zero.mpr hMdet)) 1 1 := by
      simp [B, hA]
    have hc15_eq : coeffUpper (redQuad 𝒪 (quadGLOAct H B)) 1 5 = 0 := by
      let A_bar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) B
      have hw1 : wedge2 A_bar.1 *ᵥ Pi.single 1 (1 : k) =
          M 0 0 • Pi.single 1 1 + M 1 0 • Pi.single 2 1 := by
        change wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) B).1 *ᵥ
          Pi.single 1 1 = _
        rw [hB_bar]
        ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
        fin_cases p <;> simp [wedge2_apply]
      have hw5 : wedge2 A_bar.1 *ᵥ Pi.single 5 (1 : k) = Pi.single 5 1 := by
        change wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) B).1 *ᵥ
          Pi.single 5 1 = _
        rw [hB_bar]
        ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
        fin_cases p <;> simp [wedge2_apply]
      rw [redQuad_quadGLOAct, quadGLOAct_def, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply,
        smul_eq_mul, mul_eq_zero]
      right
      rw [coeffUpper_of_ne _ (by decide), QuadraticMap.polar, QuadraticMap.comp_apply,
        QuadraticMap.comp_apply, QuadraticMap.comp_apply, Matrix.mulVecLin_apply,
        Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.mulVec_add, hw1, hw5]
      change QuadraticMap.polar Q (M 0 0 • Pi.single 1 1 + M 1 0 • Pi.single 2 1)
          (Pi.single 5 1) = 0
      rw [QuadraticMap.polar_add_left, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_left, smul_eq_mul, smul_eq_mul,
        ← coeffUpper_of_ne Q (by decide : (1 : Fin 6) ≠ 5),
        ← coeffUpper_of_ne Q (by decide : (2 : Fin 6) ≠ 5)]
      change M 0 0 * c15 + M 1 0 * c25 = 0
      rw [hM0, hM1]; ring
    exact ⟨B, hB, hc15_eq⟩

private theorem caseTable4_lt_caseTable1 {i j : Fin 6}
    (hij : caseTable 4 i j < caseTable 1 i j) :
    (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 1) ∨ (i = 5 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem caseTable4_lt_caseTable2 {i j : Fin 6}
    (hij : caseTable 4 i j < caseTable 2 i j) :
    (i = 3 ∧ j = 3) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem case5_zero_coeffs_of_c15 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 4 H)
    (hc15 : coeffUpper (redQuad 𝒪 H) 1 5 = 0) :
    spanFin6 {0, 1} ≤ kerQuad (redQuad 𝒪 H) := by
  refine spanFin6_le_kerQuad_of_coeffUpper (redQuad 𝒪 H) {0, 1} fun i hi j ↦ ?_
  rcases Finset.mem_insert.mp hi with rfl | hi'
  · exact coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by fin_cases j <;> decide)
  · rw [Finset.mem_singleton] at hi'; subst hi'
    by_cases hj5 : j = 5
    · exact hj5 ▸ hc15
    · exact coeffUpper_redQuad_eq_zero_of_caseTableHyp hH
        (by fin_cases j <;> first | exact absurd rfl hj5 | decide)

private theorem case5_redQuad_formula {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 4 H)
    (hc15 : coeffUpper (redQuad 𝒪 H) 1 5 = 0)
    (z : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    redQuad 𝒪 H z =
      coeffUpper (redQuad 𝒪 H) 2 5 * z 2 * z 5 +
      coeffUpper (redQuad 𝒪 H) 3 3 * z 3 ^ 2 +
      coeffUpper (redQuad 𝒪 H) 3 4 * z 3 * z 4 +
      coeffUpper (redQuad 𝒪 H) 3 5 * z 3 * z 5 +
      coeffUpper (redQuad 𝒪 H) 4 4 * z 4 ^ 2 +
      coeffUpper (redQuad 𝒪 H) 4 5 * z 4 * z 5 +
      coeffUpper (redQuad 𝒪 H) 5 5 * z 5 ^ 2 := by
  have h0 (j : Fin 6) : coeffUpper (redQuad 𝒪 H) 0 j = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by fin_cases j <;> decide)
  have h1 (j : Fin 6) : coeffUpper (redQuad 𝒪 H) 1 j = 0 := by
    by_cases hj5 : j = 5
    · exact hj5 ▸ hc15
    · exact coeffUpper_redQuad_eq_zero_of_caseTableHyp hH
        (by fin_cases j <;> first | exact absurd rfl hj5 | decide)
  have h22 : coeffUpper (redQuad 𝒪 H) 2 2 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  have h23 : coeffUpper (redQuad 𝒪 H) 2 3 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  have h24 : coeffUpper (redQuad 𝒪 H) 2 4 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  rw [quad_apply_expand]
  simp only [h0, h1, h22, h23, h24, zero_mul, zero_add, add_zero]
  ring

private theorem case5_polar_formula {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 4 H)
    (hc15 : coeffUpper (redQuad 𝒪 H) 1 5 = 0)
    (z w : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    QuadraticMap.polar (redQuad 𝒪 H) z w =
      coeffUpper (redQuad 𝒪 H) 2 5 * (z 2 * w 5 + z 5 * w 2) +
      2 * coeffUpper (redQuad 𝒪 H) 3 3 * z 3 * w 3 +
      coeffUpper (redQuad 𝒪 H) 3 4 * (z 3 * w 4 + z 4 * w 3) +
      coeffUpper (redQuad 𝒪 H) 3 5 * (z 3 * w 5 + z 5 * w 3) +
      2 * coeffUpper (redQuad 𝒪 H) 4 4 * z 4 * w 4 +
      coeffUpper (redQuad 𝒪 H) 4 5 * (z 4 * w 5 + z 5 * w 4) +
      2 * coeffUpper (redQuad 𝒪 H) 5 5 * z 5 * w 5 := by
  simp only [QuadraticMap.polar, case5_redQuad_formula hH hc15, Pi.add_apply]; ring

private theorem case5_invariants_of_c15 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 4 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 4 H)
    (hc15 : coeffUpper (redQuad 𝒪 H) 1 5 = 0) :
    coeffUpper (redQuad 𝒪 H) 2 5 ≠ 0 ∧
      (coeffUpper (redQuad 𝒪 H) 3 3 ≠ 0 ∨
        coeffUpper (redQuad 𝒪 H) 3 4 ≠ 0 ∨
        coeffUpper (redQuad 𝒪 H) 4 4 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro hc25
    have hc1 : CaseTableHyp 𝒪 (K := K) 1 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable4_lt_caseTable1 hij with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 1 1 5 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 1 5).mpr hc15
      · simpa [show caseTable 1 2 5 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr hc25
      · rw [coeffUpper_symm]
        simpa [show caseTable 1 5 1 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 1 5).mpr hc15
      · rw [coeffUpper_symm]
        simpa [show caseTable 1 5 2 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr hc25
    rw [notEarlierCase_def] at hnot
    exact (hnot 1 (by decide) 1).1 (by simpa using hc1)
  · by_contra! h0
    have hc2 : CaseTableHyp 𝒪 (K := K) 2 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable4_lt_caseTable2 hij with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 2 3 3 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 3).mpr h0.1
      · simpa [show caseTable 2 3 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 4).mpr h0.2.1
      · rw [coeffUpper_symm]
        simpa [show caseTable 2 4 3 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 4).mpr h0.2.1
      · simpa [show caseTable 2 4 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 4 4).mpr h0.2.2
    rw [notEarlierCase_def] at hnot
    exact (hnot 2 (by decide) 1).1 (by simpa using hc2)

/-- **Rank lower bound for minimal Case 5**: `3 ≤ rankQuad (redQuad 𝒪 H)`. -/
theorem case5_rank_ge_three {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 4 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 4 H) :
    3 ≤ rankQuad (redQuad 𝒪 H) := by
  obtain ⟨B, hB, hc15⟩ := case5_exists_blockDiag211_vanish_15 π hπ hH
  have hnotB : NotEarlierCase 𝒪 (K := K) 4 (quadGLOAct H B) :=
    (notEarlierCase_quadGLOAct 𝒪 4 H B).mpr hnot
  rw [← rankQuad_redQuad_quadGLOAct 𝒪 H B]
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 (quadGLOAct H B)
  obtain ⟨hc25, h34⟩ := case5_invariants_of_c15 hB hnotB hc15
  have hz5_of_mem {z : Fin 6 → k} (hz : z ∈ kerQuad Q) : z 5 = 0 := by
    have hp := ((mem_kerQuad_iff Q z).mp hz).2
    have h2 := congrFun (congrArg DFunLike.coe hp) (Pi.single 2 1)
    rw [QuadraticMap.polarBilin_apply_apply, case5_polar_formula hB hc15] at h2
    simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
      add_zero, zero_add, LinearMap.zero_apply] at h2
    exact (mul_eq_zero.mp h2).resolve_left hc25
  let φ : kerQuad Q →ₗ[k] (Fin 2 → k) :=
    { toFun := fun z ↦ ![z.1 3, z.1 4]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hker_sub : LinearMap.ker φ = (spanFin6 (k := k) {0, 1}).comap (kerQuad Q).subtype := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, mem_spanFin6_iff]
    constructor
    · intro hφ i hi
      have hz3 : z 3 = 0 := congrFun hφ 0
      have hz4 : z 4 = 0 := congrFun hφ 1
      have hz5 : z 5 = 0 := hz5_of_mem hz
      have hz2 : z 2 = 0 := by
        have hp := ((mem_kerQuad_iff Q z).mp hz).2
        have h5 := congrFun (congrArg DFunLike.coe hp) (Pi.single 5 1)
        rw [QuadraticMap.polarBilin_apply_apply, case5_polar_formula hB hc15] at h5
        simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
          add_zero, LinearMap.zero_apply, hz3, hz4, hz5] at h5
        exact (mul_eq_zero.mp h5).resolve_left hc25
      fin_cases i <;> simp at hi <;> assumption
    · intro hs
      have h3 := hs 3 (by decide)
      have h4 := hs 4 (by decide)
      ext i; fin_cases i
      · simpa [φ] using h3
      · simpa [φ] using h4
  have hker_dim : Module.finrank k (LinearMap.ker φ) = 2 :=
    (finrank_comap_spanFin6 Q φ {0, 1} (case5_zero_coeffs_of_c15 hB hc15) hker_sub).trans
      (by decide)
  have hrng_lt : LinearMap.range φ < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    have hu_mem : (![(1 : k), 0] : Fin 2 → k) ∈ LinearMap.range φ := htop ▸ trivial
    have hv_mem : (![(0 : k), 1] : Fin 2 → k) ∈ LinearMap.range φ := htop ▸ trivial
    obtain ⟨⟨u, hu⟩, hu_eq⟩ := hu_mem
    obtain ⟨⟨v, hv⟩, hv_eq⟩ := hv_mem
    have hu3 : u 3 = 1 := by simpa [φ] using congrFun hu_eq 0
    have hu4 : u 4 = 0 := by simpa [φ] using congrFun hu_eq 1
    have hu5 : u 5 = 0 := hz5_of_mem hu
    have hv3 : v 3 = 0 := by simpa [φ] using congrFun hv_eq 0
    have hv4 : v 4 = 1 := by simpa [φ] using congrFun hv_eq 1
    have hv5 : v 5 = 0 := hz5_of_mem hv
    have huv5 : (u + v) 5 = 0 := hz5_of_mem (Submodule.add_mem _ hu hv)
    have hQu : Q u = 0 := ((mem_kerQuad_iff Q u).mp hu).1
    have hQv : Q v = 0 := ((mem_kerQuad_iff Q v).mp hv).1
    have hQuv : Q (u + v) = 0 := ((mem_kerQuad_iff Q (u + v)).mp (Submodule.add_mem _ hu hv)).1
    rw [case5_redQuad_formula hB hc15, hu3, hu4, hu5] at hQu
    rw [case5_redQuad_formula hB hc15, hv3, hv4, hv5] at hQv
    rw [case5_redQuad_formula hB hc15] at hQuv
    simp only [Pi.add_apply] at hQuv huv5
    rw [hu3, hu4, hv3, hv4, huv5] at hQuv
    have hc33 : coeffUpper Q 3 3 = 0 := by simpa using hQu
    have hc44 : coeffUpper Q 4 4 = 0 := by simpa using hQv
    have hc34 : coeffUpper Q 3 4 = 0 := by
      dsimp only [Q] at hc33 hc44 ⊢
      linear_combination hQuv - hc33 - hc44
    rcases h34 with h | h | h
    · exact h hc33
    · exact h hc34
    · exact h hc44
  have hrng_dim : Module.finrank k (LinearMap.range φ) ≤ 1 := by
    have hlt := Submodule.finrank_lt_finrank_of_lt hrng_lt
    rw [finrank_top, Module.finrank_fin_fun] at hlt
    omega
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  have hdim_le : Module.finrank k (kerQuad Q) ≤ 3 := by omega
  have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q
  dsimp only [k, Q] at hsum6 hdim_le ⊢
  omega

private theorem caseTable5_lt_caseTable3 {i j : Fin 6}
    (hij : caseTable 5 i j < caseTable 3 i j) :
    i = 3 ∧ j = 3 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem caseTable5_lt_caseTable1 {i j : Fin 6}
    (hij : caseTable 5 i j < caseTable 1 i j) :
    (i = 2 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 4 ∧ j = 2) ∨ (i = 5 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem case6_spanFin6_01_le_kerQuad {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 5 H) :
    spanFin6 {0, 1} ≤ kerQuad (redQuad 𝒪 H) := by
  refine spanFin6_le_kerQuad_of_coeffUpper (redQuad 𝒪 H) {0, 1} fun i hi j ↦ ?_
  refine coeffUpper_redQuad_eq_zero_of_caseTableHyp hH ?_
  fin_cases i <;> fin_cases j <;> simp only [Finset.mem_insert, Finset.mem_singleton] at hi <;>
    first | exact absurd hi (by decide) | decide

private theorem case6_redQuad_formula {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (z : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    redQuad 𝒪 H z =
      coeffUpper (redQuad 𝒪 H) 2 4 * z 2 * z 4 +
      coeffUpper (redQuad 𝒪 H) 2 5 * z 2 * z 5 +
      coeffUpper (redQuad 𝒪 H) 3 3 * z 3 ^ 2 +
      coeffUpper (redQuad 𝒪 H) 3 4 * z 3 * z 4 +
      coeffUpper (redQuad 𝒪 H) 3 5 * z 3 * z 5 +
      coeffUpper (redQuad 𝒪 H) 4 4 * z 4 ^ 2 +
      coeffUpper (redQuad 𝒪 H) 4 5 * z 4 * z 5 +
      coeffUpper (redQuad 𝒪 H) 5 5 * z 5 ^ 2 := by
  have hlt2 (i j : Fin 6) (hi : i < 2) : coeffUpper (redQuad 𝒪 H) i j = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH
      (by fin_cases i <;> fin_cases j <;> simp only [Fin.isValue] at hi <;>
        first | exact absurd hi (by decide) | decide)
  have h22 : coeffUpper (redQuad 𝒪 H) 2 2 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  have h23 : coeffUpper (redQuad 𝒪 H) 2 3 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  rw [quad_apply_expand]
  simp only [hlt2 0 _ (by decide), hlt2 1 _ (by decide), h22, h23, zero_mul, zero_add, add_zero]
  ring

private theorem case6_polar_formula {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (z w : Fin 6 → IsLocalRing.ResidueField 𝒪) :
    QuadraticMap.polar (redQuad 𝒪 H) z w =
      coeffUpper (redQuad 𝒪 H) 2 4 * (z 2 * w 4 + z 4 * w 2) +
      coeffUpper (redQuad 𝒪 H) 2 5 * (z 2 * w 5 + z 5 * w 2) +
      2 * coeffUpper (redQuad 𝒪 H) 3 3 * z 3 * w 3 +
      coeffUpper (redQuad 𝒪 H) 3 4 * (z 3 * w 4 + z 4 * w 3) +
      coeffUpper (redQuad 𝒪 H) 3 5 * (z 3 * w 5 + z 5 * w 3) +
      2 * coeffUpper (redQuad 𝒪 H) 4 4 * z 4 * w 4 +
      coeffUpper (redQuad 𝒪 H) 4 5 * (z 4 * w 5 + z 5 * w 4) +
      2 * coeffUpper (redQuad 𝒪 H) 5 5 * z 5 * w 5 := by
  simp only [QuadraticMap.polar, case6_redQuad_formula hH, Pi.add_apply]; ring

private theorem case6_invariants {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 5 H) :
    coeffUpper (redQuad 𝒪 H) 3 3 ≠ 0 ∧
      (coeffUpper (redQuad 𝒪 H) 2 4 ≠ 0 ∨ coeffUpper (redQuad 𝒪 H) 2 5 ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro hc33
    have hc3 : CaseTableHyp 𝒪 (K := K) 3 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      obtain ⟨rfl, rfl⟩ := caseTable5_lt_caseTable3 hij
      simpa [show caseTable 3 3 3 = 1 by decide] using
        (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 3).mpr hc33
    rw [notEarlierCase_def] at hnot
    exact (hnot 3 (by decide) 1).1 (by simpa using hc3)
  · by_contra! h0
    have hc1 : CaseTableHyp 𝒪 (K := K) 1 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable5_lt_caseTable1 hij with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 1 2 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr h0.1
      · simpa [show caseTable 1 2 5 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr h0.2
      · rw [coeffUpper_symm]
        simpa [show caseTable 1 4 2 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr h0.1
      · rw [coeffUpper_symm]
        simpa [show caseTable 1 5 2 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 5).mpr h0.2
    rw [notEarlierCase_def] at hnot
    exact (hnot 1 (by decide) 1).1 (by simpa using hc1)

private theorem case6_mem_span01_of_z45_zero {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 5 H)
    {z : Fin 6 → IsLocalRing.ResidueField 𝒪} (hz : z ∈ kerQuad (redQuad 𝒪 H))
    (hz4 : z 4 = 0) (hz5 : z 5 = 0) :
    z ∈ spanFin6 {0, 1} := by
  let Q := redQuad 𝒪 H
  obtain ⟨hc33, h24_25⟩ := case6_invariants hH hnot
  have hp := ((mem_kerQuad_iff Q z).mp hz).2
  have hz3 : z 3 = 0 := by
    have hQ0 := ((mem_kerQuad_iff Q z).mp hz).1
    rw [case6_redQuad_formula hH, hz4, hz5] at hQ0
    simp only [mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] at hQ0
    exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ0).resolve_left hc33)
  have hz2 : z 2 = 0 := by
    by_cases hc24 : coeffUpper Q 2 4 ≠ 0
    · have e4 := congrFun (congrArg DFunLike.coe hp) (Pi.single 4 1)
      rw [QuadraticMap.polarBilin_apply_apply, case6_polar_formula hH, hz3, hz4, hz5] at e4
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, LinearMap.zero_apply] at e4
      exact (mul_eq_zero.mp e4).resolve_left hc24
    · have hc25 : coeffUpper Q 2 5 ≠ 0 := h24_25.resolve_left hc24
      have e5 := congrFun (congrArg DFunLike.coe hp) (Pi.single 5 1)
      rw [QuadraticMap.polarBilin_apply_apply, case6_polar_formula hH, hz3, hz4, hz5] at e5
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, LinearMap.zero_apply] at e5
      exact (mul_eq_zero.mp e5).resolve_left hc25
  rw [mem_spanFin6_iff]
  intro i hi; fin_cases i <;> simp at hi <;> assumption

/-- **Rank lower bound for minimal Case 6**: `3 ≤ rankQuad (redQuad 𝒪 H)`. -/
theorem case6_rank_ge_three {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 5 H) :
    3 ≤ rankQuad (redQuad 𝒪 H) := by
  classical
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  obtain ⟨_, h24_25⟩ := case6_invariants hH hnot
  let c24 := coeffUpper Q 2 4
  let c25 := coeffUpper Q 2 5
  let φ : kerQuad Q →ₗ[k] (Fin 1 → k) :=
    { toFun := fun z ↦ ![if c25 ≠ 0 then z.1 4 else z.1 5]
      map_add' := fun x y ↦ by ext i; fin_cases i; split_ifs <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i; split_ifs <;> simp }
  have hz_zero_45_imp {z : Fin 6 → k} (hz : z ∈ kerQuad Q)
      (hzφ : (if c25 ≠ 0 then z 4 else z 5) = 0) :
      z 4 = 0 ∧ z 5 = 0 := by
    have hp := ((mem_kerQuad_iff Q z).mp hz).2
    have h2 : c24 * z 4 + c25 * z 5 = 0 := by
      have e2 := congrFun (congrArg DFunLike.coe hp) (Pi.single 2 1)
      rw [QuadraticMap.polarBilin_apply_apply, case6_polar_formula hH] at e2
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, LinearMap.zero_apply] at e2
      exact e2
    by_cases hc25 : c25 ≠ 0
    · split_ifs at hzφ
      rw [hzφ, mul_zero, zero_add] at h2
      exact ⟨hzφ, (mul_eq_zero.mp h2).resolve_left hc25⟩
    · have hc24 : c24 ≠ 0 := by
        dsimp only [c24, c25, Q] at hc25 ⊢
        exact h24_25.resolve_right hc25
      split_ifs at hzφ
      rw [hzφ, mul_zero, add_zero] at h2
      exact ⟨(mul_eq_zero.mp h2).resolve_left hc24, hzφ⟩
  have hker_sub : LinearMap.ker φ = (spanFin6 (k := k) {0, 1}).comap (kerQuad Q).subtype := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
    constructor
    · intro hφ
      obtain ⟨hz4, hz5⟩ := hz_zero_45_imp hz (congrFun hφ 0)
      exact case6_mem_span01_of_z45_zero hH hnot hz hz4 hz5
    · intro hs
      rw [mem_spanFin6_iff] at hs
      have h4 := hs 4 (by decide)
      have h5 := hs 5 (by decide)
      ext i; fin_cases i
      change (if c25 ≠ 0 then z 4 else z 5) = 0
      split_ifs <;> [exact h4; exact h5]
  have hker_dim : Module.finrank k (LinearMap.ker φ) = 2 :=
    (finrank_comap_spanFin6 Q φ {0, 1} (case6_spanFin6_01_le_kerQuad hH) hker_sub).trans
      (by decide)
  have hrng_dim : Module.finrank k (LinearMap.range φ) ≤ 1 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun k)
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  have hdim_le : Module.finrank k (kerQuad Q) ≤ 3 := by omega
  have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q
  dsimp only [k, Q] at hsum6 hdim_le ⊢
  omega

private theorem caseTable6_lt_caseTable3 {i j : Fin 6}
    (hij : caseTable 6 i j < caseTable 3 i j) :
    (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem caseTable6_lt_caseTable2 {i j : Fin 6}
    (hij : caseTable 6 i j < caseTable 2 i j) :
    (i = 2 ∧ j = 4) ∨ (i = 3 ∧ j = 4) ∨ (i = 4 ∧ j = 2) ∨
      (i = 4 ∧ j = 3) ∨ (i = 4 ∧ j = 4) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

/-- Auxiliary residue invariants and formulas for minimal Case 7 (`c = 6`): `c15 ≠ 0`,
`c24 ≠ 0 ∨ c34 ≠ 0 ∨ c44 ≠ 0`, `span {0} ≤ kerQuad Q`, and `z ∈ kerQuad Q → z 4 = 0 ∧ z 5 = 0`. -/
theorem case7_invariants {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 6 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 6 H) :
    coeffUpper (redQuad 𝒪 H) 1 5 ≠ 0 ∧
      (coeffUpper (redQuad 𝒪 H) 2 4 ≠ 0 ∨
        coeffUpper (redQuad 𝒪 H) 3 4 ≠ 0 ∨
        coeffUpper (redQuad 𝒪 H) 4 4 ≠ 0) ∧
      spanFin6 {0} ≤ kerQuad (redQuad 𝒪 H) ∧
      (∀ z ∈ kerQuad (redQuad 𝒪 H), z 4 = 0 ∧ z 5 = 0) := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  have hc15 : coeffUpper Q 1 5 ≠ 0 := by
    intro h15
    have hc3 : CaseTableHyp 𝒪 (K := K) 3 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable6_lt_caseTable3 hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 3 1 5 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 1 5).mpr h15
      · rw [coeffUpper_symm]
        simpa [show caseTable 3 5 1 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 1 5).mpr h15
    rw [notEarlierCase_def] at hnot
    exact (hnot 3 (by decide) 1).1 (by simpa using hc3)
  have h234 : coeffUpper Q 2 4 ≠ 0 ∨ coeffUpper Q 3 4 ≠ 0 ∨ coeffUpper Q 4 4 ≠ 0 := by
    by_contra! h0
    have hc2 : CaseTableHyp 𝒪 (K := K) 2 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable6_lt_caseTable2 hij with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 2 2 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr h0.1
      · simpa [show caseTable 2 3 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 4).mpr h0.2.1
      · rw [coeffUpper_symm]
        simpa [show caseTable 2 4 2 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr h0.1
      · rw [coeffUpper_symm]
        simpa [show caseTable 2 4 3 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 4).mpr h0.2.1
      · simpa [show caseTable 2 4 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 4 4).mpr h0.2.2
    rw [notEarlierCase_def] at hnot
    exact (hnot 2 (by decide) 1).1 (by simpa using hc2)
  have hle0 : spanFin6 {0} ≤ kerQuad Q := by
    refine spanFin6_le_kerQuad_of_coeffUpper Q {0} fun i hi j ↦ ?_
    rw [Finset.mem_singleton] at hi; subst hi
    exact coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by fin_cases j <;> decide)
  have h0j (j : Fin 6) : coeffUpper Q 0 j = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by fin_cases j <;> decide)
  have h0123 (i j : Fin 6) (hi : i < 4) (hj : j < 4) : coeffUpper Q i j = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH
      (by fin_cases i <;> fin_cases j <;>
        first | exact absurd hi (by decide) | exact absurd hj (by decide) | decide)
  have h14 : coeffUpper Q 1 4 = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
  have hQ_eq (z : Fin 6 → k) : Q z =
      coeffUpper Q 1 5 * z 1 * z 5 + coeffUpper Q 2 4 * z 2 * z 4 +
      coeffUpper Q 2 5 * z 2 * z 5 + coeffUpper Q 3 4 * z 3 * z 4 +
      coeffUpper Q 3 5 * z 3 * z 5 + coeffUpper Q 4 4 * z 4 ^ 2 +
      coeffUpper Q 4 5 * z 4 * z 5 + coeffUpper Q 5 5 * z 5 ^ 2 := by
    rw [quad_apply_expand]
    simp only [h0j, h0123 1 1 (by decide) (by decide), h0123 1 2 (by decide) (by decide),
      h0123 1 3 (by decide) (by decide), h14,
      h0123 2 2 (by decide) (by decide), h0123 2 3 (by decide) (by decide),
      h0123 3 3 (by decide) (by decide), zero_mul, zero_add]
    ring
  have hpol_eq (z w : Fin 6 → k) : QuadraticMap.polar Q z w =
      coeffUpper Q 1 5 * (z 1 * w 5 + z 5 * w 1) +
      coeffUpper Q 2 4 * (z 2 * w 4 + z 4 * w 2) +
      coeffUpper Q 2 5 * (z 2 * w 5 + z 5 * w 2) +
      coeffUpper Q 3 4 * (z 3 * w 4 + z 4 * w 3) +
      coeffUpper Q 3 5 * (z 3 * w 5 + z 5 * w 3) +
      2 * coeffUpper Q 4 4 * z 4 * w 4 +
      coeffUpper Q 4 5 * (z 4 * w 5 + z 5 * w 4) +
      2 * coeffUpper Q 5 5 * z 5 * w 5 := by
    simp only [QuadraticMap.polar, hQ_eq, Pi.add_apply]; ring
  refine ⟨hc15, h234, hle0, fun z hz ↦ ?_⟩
  have hp := ((mem_kerQuad_iff Q z).mp hz).2
  have e1 := congrFun (congrArg DFunLike.coe hp) (Pi.single 1 1)
  rw [QuadraticMap.polarBilin_apply_apply, hpol_eq] at e1
  simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
    add_zero, zero_add, LinearMap.zero_apply] at e1
  have hz5 : z 5 = 0 := (mul_eq_zero.mp e1).resolve_left hc15
  have hz4 : z 4 = 0 := by
    by_cases hc24 : coeffUpper Q 2 4 ≠ 0
    · have e2 := congrFun (congrArg DFunLike.coe hp) (Pi.single 2 1)
      rw [QuadraticMap.polarBilin_apply_apply, hpol_eq, hz5] at e2
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, zero_add, LinearMap.zero_apply] at e2
      exact (mul_eq_zero.mp e2).resolve_left hc24
    · by_cases hc34 : coeffUpper Q 3 4 ≠ 0
      · have e3 := congrFun (congrArg DFunLike.coe hp) (Pi.single 3 1)
        rw [QuadraticMap.polarBilin_apply_apply, hpol_eq, hz5] at e3
        simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
          add_zero, zero_add, LinearMap.zero_apply] at e3
        exact (mul_eq_zero.mp e3).resolve_left hc34
      · have hc24' : coeffUpper Q 2 4 = 0 := not_not.mp hc24
        have hc34' : coeffUpper Q 3 4 = 0 := not_not.mp hc34
        have hc44 : coeffUpper Q 4 4 ≠ 0 := by
          rcases h234 with h | h | h
          · exact absurd h hc24
          · exact absurd h hc34
          · exact h
        have hQ0 := ((mem_kerQuad_iff Q z).mp hz).1
        rw [hQ_eq, hz5, hc24', hc34'] at hQ0
        simp only [mul_zero, zero_mul, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow] at hQ0
        exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ0).resolve_left hc44)
  exact ⟨hz4, hz5⟩

/-- **Rank lower bound for minimal Case 7**: `3 ≤ rankQuad (redQuad 𝒪 H)`. -/
theorem case7_rank_ge_three {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 6 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 6 H) :
    3 ≤ rankQuad (redQuad 𝒪 H) := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  obtain ⟨hc15, _, hle0, h45⟩ := case7_invariants hH hnot
  let φ : kerQuad Q →ₗ[k] (Fin 2 → k) :=
    { toFun := fun z ↦ ![z.1 2, z.1 3]
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun c x ↦ by ext i; fin_cases i <;> simp }
  have hker_sub : LinearMap.ker φ = (spanFin6 (k := k) {0}).comap (kerQuad Q).subtype := by
    ext ⟨z, hz⟩
    rw [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype, mem_spanFin6_iff]
    constructor
    · intro hφ i hi
      have hz2 : z 2 = 0 := congrFun hφ 0
      have hz3 : z 3 = 0 := congrFun hφ 1
      obtain ⟨hz4, hz5⟩ := h45 z hz
      have hz1 : z 1 = 0 := by
        have hp := ((mem_kerQuad_iff Q z).mp hz).2
        have h5 := congrFun (congrArg DFunLike.coe hp) (Pi.single 5 1)
        rw [QuadraticMap.polarBilin_apply_apply, polar_single_eq_sum_coeffUpper, Fin.sum_univ_six]
          at h5
        have h05 : coeffUpper Q 0 5 = 0 :=
          coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
        simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, h05, hz2, hz3, hz4, hz5,
          mul_zero, zero_mul, add_zero, zero_add, LinearMap.zero_apply] at h5
        exact (mul_eq_zero.mp h5).resolve_left hc15
      fin_cases i <;> simp at hi <;> assumption
    · intro hs
      have h2 := hs 2 (by decide)
      have h3 := hs 3 (by decide)
      ext i; fin_cases i
      · simpa [φ] using h2
      · simpa [φ] using h3
  have hker_dim : Module.finrank k (LinearMap.ker φ) = 1 :=
    (finrank_comap_spanFin6 Q φ {0} hle0 hker_sub).trans (by decide)
  have hrng_dim : Module.finrank k (LinearMap.range φ) ≤ 2 :=
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun k)
  have hsum := LinearMap.finrank_range_add_finrank_ker φ
  have hdim_le : Module.finrank k (kerQuad Q) ≤ 3 := by omega
  have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q
  dsimp only [k, Q] at hsum6 hdim_le ⊢
  omega

private theorem caseTable7_lt_caseTable4 {i j : Fin 6}
    (hij : caseTable 7 i j < caseTable 4 i j) :
    (i = 2 ∧ j = 4) ∨ (i = 4 ∧ j = 2) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem caseTable7_lt_caseTable5 {i j : Fin 6}
    (hij : caseTable 7 i j < caseTable 5 i j) :
    (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

private theorem caseTable7_lt_caseTable6 {i j : Fin 6}
    (hij : caseTable 7 i j < caseTable 6 i j) :
    i = 3 ∧ j = 3 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | decide

/-- **Rank and kernel for minimal Case 8** (`c = 7`, `w = (0, 1, 2, 4)`):
`kerQuad (redQuad 𝒪 H) = spanFin6 {0}` and `rankQuad (redQuad 𝒪 H) = 5`. -/
theorem case8_ker_and_rank_eq_five {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 7 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 7 H) :
    kerQuad (redQuad 𝒪 H) = spanFin6 {0} ∧ rankQuad (redQuad 𝒪 H) = 5 := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  have hc24 : coeffUpper Q 2 4 ≠ 0 := by
    intro h24
    have hc4 : CaseTableHyp 𝒪 (K := K) 4 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable7_lt_caseTable4 hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 4 2 4 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr h24
      · rw [coeffUpper_symm]
        simpa [show caseTable 4 4 2 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 2 4).mpr h24
    rw [notEarlierCase_def] at hnot
    exact (hnot 4 (by decide) 1).1 (by simpa using hc4)
  have hc15 : coeffUpper Q 1 5 ≠ 0 := by
    intro h15
    have hc5 : CaseTableHyp 𝒪 (K := K) 5 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      rcases caseTable7_lt_caseTable5 hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simpa [show caseTable 5 1 5 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 1 5).mpr h15
      · rw [coeffUpper_symm]
        simpa [show caseTable 5 5 1 = 1 by decide] using
          (one_le_valK_coeffUpper_iff_redQuad (K := K) H 1 5).mpr h15
    rw [notEarlierCase_def] at hnot
    exact (hnot 5 (by decide) 1).1 (by simpa using hc5)
  have hc33 : coeffUpper Q 3 3 ≠ 0 := by
    intro h33
    have hc6 : CaseTableHyp 𝒪 (K := K) 6 H := by
      refine caseTableHyp_of_le_diff hH fun i j hij ↦ ?_
      obtain ⟨rfl, rfl⟩ := caseTable7_lt_caseTable6 hij
      simpa [show caseTable 6 3 3 = 1 by decide] using
        (one_le_valK_coeffUpper_iff_redQuad (K := K) H 3 3).mpr h33
    rw [notEarlierCase_def] at hnot
    exact (hnot 6 (by decide) 1).1 (by simpa using hc6)
  have hle0 : spanFin6 {0} ≤ kerQuad Q := by
    refine spanFin6_le_kerQuad_of_coeffUpper Q {0} fun i hi j ↦ ?_
    rw [Finset.mem_singleton] at hi; subst hi
    exact coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by fin_cases j <;> decide)
  have hlt (i j : Fin 6) (h : 1 ≤ caseTable 7 i j) : coeffUpper Q i j = 0 :=
    coeffUpper_redQuad_eq_zero_of_caseTableHyp hH h
  have hQ_eq (z : Fin 6 → k) : Q z =
      coeffUpper Q 1 5 * z 1 * z 5 + coeffUpper Q 2 4 * z 2 * z 4 +
      coeffUpper Q 2 5 * z 2 * z 5 + coeffUpper Q 3 3 * z 3 ^ 2 +
      coeffUpper Q 3 4 * z 3 * z 4 + coeffUpper Q 3 5 * z 3 * z 5 +
      coeffUpper Q 4 4 * z 4 ^ 2 + coeffUpper Q 4 5 * z 4 * z 5 +
      coeffUpper Q 5 5 * z 5 ^ 2 := by
    rw [quad_apply_expand]
    simp only [hlt 0 0 (by decide), hlt 0 1 (by decide), hlt 0 2 (by decide), hlt 0 3 (by decide),
      hlt 0 4 (by decide), hlt 0 5 (by decide), hlt 1 1 (by decide), hlt 1 2 (by decide),
      hlt 1 3 (by decide), hlt 1 4 (by decide), hlt 2 2 (by decide), hlt 2 3 (by decide),
      zero_mul, zero_add, add_zero]
    ring
  have hpol_eq (z w : Fin 6 → k) : QuadraticMap.polar Q z w =
      coeffUpper Q 1 5 * (z 1 * w 5 + z 5 * w 1) +
      coeffUpper Q 2 4 * (z 2 * w 4 + z 4 * w 2) +
      coeffUpper Q 2 5 * (z 2 * w 5 + z 5 * w 2) +
      2 * coeffUpper Q 3 3 * z 3 * w 3 +
      coeffUpper Q 3 4 * (z 3 * w 4 + z 4 * w 3) +
      coeffUpper Q 3 5 * (z 3 * w 5 + z 5 * w 3) +
      2 * coeffUpper Q 4 4 * z 4 * w 4 +
      coeffUpper Q 4 5 * (z 4 * w 5 + z 5 * w 4) +
      2 * coeffUpper Q 5 5 * z 5 * w 5 := by
    simp only [QuadraticMap.polar, hQ_eq, Pi.add_apply]; ring
  have hker_eq : kerQuad Q = spanFin6 {0} := by
    refine le_antisymm (fun z hz ↦ ?_) hle0
    have hp := ((mem_kerQuad_iff Q z).mp hz).2
    have h1 : coeffUpper Q 1 5 * z 5 = 0 := by
      have e1 := congrFun (congrArg DFunLike.coe hp) (Pi.single 1 1)
      rw [QuadraticMap.polarBilin_apply_apply, hpol_eq] at e1
      simpa using e1
    have hz5 : z 5 = 0 := (mul_eq_zero.mp h1).resolve_left hc15
    have h2 : coeffUpper Q 2 4 * z 4 = 0 := by
      have e2 := congrFun (congrArg DFunLike.coe hp) (Pi.single 2 1)
      rw [QuadraticMap.polarBilin_apply_apply, hpol_eq, hz5] at e2
      simpa using e2
    have hz4 : z 4 = 0 := (mul_eq_zero.mp h2).resolve_left hc24
    have hz3 : z 3 = 0 := by
      have hQ0 := ((mem_kerQuad_iff Q z).mp hz).1
      rw [hQ_eq, hz4, hz5] at hQ0
      simp only [mul_zero, add_zero, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hQ0
      exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hQ0).resolve_left hc33)
    have h4 : coeffUpper Q 2 4 * z 2 = 0 := by
      have e4 := congrFun (congrArg DFunLike.coe hp) (Pi.single 4 1)
      rw [QuadraticMap.polarBilin_apply_apply, hpol_eq, hz3, hz4, hz5] at e4
      simpa using e4
    have hz2 : z 2 = 0 := (mul_eq_zero.mp h4).resolve_left hc24
    have h5 : coeffUpper Q 1 5 * z 1 = 0 := by
      have e5 := congrFun (congrArg DFunLike.coe hp) (Pi.single 5 1)
      rw [QuadraticMap.polarBilin_apply_apply, hpol_eq, hz2, hz3, hz4, hz5] at e5
      simpa using e5
    have hz1 : z 1 = 0 := (mul_eq_zero.mp h5).resolve_left hc15
    rw [mem_spanFin6_iff]
    intro i hi; fin_cases i <;> simp at hi <;> assumption
  refine ⟨hker_eq, ?_⟩
  rw [rankQuad_def, hker_eq, finrank_spanFin6]
  decide

end RankLowerBounds

/-! ### 2. Minimisable Rank-`≤ 2` Reduction and Cases 5–6 -/

section RankLeTwoAndCasesFiveSix

private theorem casesOneToThree_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {col' : ℕ} (hcol : col' < 2) {c' : Fin 8}
    (hc : (caseColumn c' : ℕ) = col') (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hH : CaseTableHyp 𝒪 (K := K) c' H₀) (hnot : NotEarlierCase 𝒪 (K := K) c' H₀) :
    MainAlgIter 𝒪 (K := K) π hπ col' H₀ := by
  fin_cases c'
  · rw [← hc]
    exact mainAlgIter_mono 𝒪 π hπ (by decide) H₀ (case1_mainAlgIter 𝒪 π hπ H₀ hH)
  · rw [← hc]
    exact case2_mainAlgIter 𝒪 π hπ H₀ hH hnot
  · rw [← hc]
    exact case3_mainAlgIter 𝒪 π hπ H₀ hH hnot
  · change (2 : ℕ) = col' at hc; omega
  · change (3 : ℕ) = col' at hc; omega
  · change (3 : ℕ) = col' at hc; omega
  · change (4 : ℕ) = col' at hc; omega
  · change (4 : ℕ) = col' at hc; omega

/-- Unconditional `MainAlgIter` acceptance for any minimal Case 1–4 form. -/
theorem casesOneToFour_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c : Fin 8} (hc : c < 4) (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (hH : CaseTableHyp 𝒪 (K := K) c H) (hnot : NotEarlierCase 𝒪 (K := K) c H) :
    MainAlgIter 𝒪 (K := K) π hπ (caseColumn c : ℕ) H := by
  fin_cases c
  · exact case1_mainAlgIter 𝒪 π hπ H hH
  · exact case2_mainAlgIter 𝒪 π hπ H hH hnot
  · exact case3_mainAlgIter 𝒪 π hπ H hH hnot
  · exact case4_mainAlgIter 𝒪 π hπ (fun col' hcol c' hc' H₀ hH₀ hnot₀ ↦
      casesOneToThree_mainAlgIter π hπ hcol hc' H₀ hH₀ hnot₀) H hH hnot
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)
  · exact absurd hc (by decide)

private theorem exists_minimal_caseTableHyp_pres_rank {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c₀ : Fin 8} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) c₀ H) :
    ∃ (c : Fin 8) (H₁ : QuadraticForm 𝒪 (Fin 6 → 𝒪)),
      c ≤ c₀ ∧ CaseTableHyp 𝒪 (K := K) c H₁ ∧ NotEarlierCase 𝒪 (K := K) c H₁ ∧
        rankQuad (redQuad 𝒪 H₁) = rankQuad (redQuad 𝒪 H) ∧
        (∀ n, MainAlgIter 𝒪 (K := K) π hπ n H ↔ MainAlgIter 𝒪 (K := K) π hπ n H₁) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ (hm : m < 8) (U : GL (Fin 4) 𝒪),
    CaseTableHyp 𝒪 (K := K) ⟨m, hm⟩ (quadGLOAct H U) ∨
      CaseTableHyp 𝒪 (K := K) ⟨m, hm⟩ (dualQuad (quadGLOAct H U))
  have hex : ∃ m, P m := ⟨c₀.1, c₀.2, 1, Or.inl (by simpa using hH)⟩
  let m := Nat.find hex
  have hm_le : m ≤ c₀.1 := Nat.find_min' hex ⟨c₀.2, 1, Or.inl (by simpa using hH)⟩
  obtain ⟨hm, U, hcase⟩ := Nat.find_spec hex
  let c : Fin 8 := ⟨m, hm⟩
  have hnot (H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪))
      (heq : ∀ U' : GL (Fin 4) 𝒪, ∃ V : GL (Fin 4) 𝒪,
        (quadGLOAct H₀ U' = quadGLOAct H V ∧
          dualQuad (quadGLOAct H₀ U') = dualQuad (quadGLOAct H V)) ∨
        (quadGLOAct H₀ U' = dualQuad (quadGLOAct H V) ∧
          dualQuad (quadGLOAct H₀ U') = quadGLOAct H V)) :
      NotEarlierCase 𝒪 (K := K) c H₀ := by
    rw [notEarlierCase_def]
    intro c' hc' U'
    have hno := Nat.find_min hex (hc' : c'.1 < m)
    obtain ⟨V, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := heq U'
    · exact ⟨fun hc ↦ hno ⟨c'.2, V, Or.inl (h1 ▸ hc)⟩,
        fun hc ↦ hno ⟨c'.2, V, Or.inr (h2 ▸ hc)⟩⟩
    · exact ⟨fun hc ↦ hno ⟨c'.2, V, Or.inr (h1 ▸ hc)⟩,
        fun hc ↦ hno ⟨c'.2, V, Or.inl (h2 ▸ hc)⟩⟩
  rcases hcase with h1 | h1
  · refine ⟨c, quadGLOAct H U, hm_le, h1, hnot (quadGLOAct H U) fun U' ↦
        ⟨U * U', Or.inl ⟨quadGLOAct_mul H U U', congrArg dualQuad (quadGLOAct_mul H U U')⟩⟩,
      rankQuad_redQuad_quadGLOAct 𝒪 H U,
      fun n ↦ (mainAlgIter_quadGLOAct_iff 𝒪 π hπ n H U).symm⟩
  · refine ⟨c, dualQuad (quadGLOAct H U), hm_le, h1, hnot (dualQuad (quadGLOAct H U)) fun U' ↦
        ⟨U * glInvTranspose U', Or.inr ⟨by
          rw [dualQuad_quadGLOAct H U, quadGLOAct_mul, dualQuad_quadGLOAct,
            glInvTranspose_mul, glInvTranspose_glInvTranspose],
          by rw [dualQuad_quadGLOAct, dualQuad_dualQuad, quadGLOAct_mul]⟩⟩,
      by rw [rankQuad_redQuad_dualQuad, rankQuad_redQuad_quadGLOAct],
      fun n ↦ ?_⟩
    rw [mainAlgIter_dualQuad_iff, mainAlgIter_quadGLOAct_iff]

/-- Invariance of `IsMinimisable` under `liftIntegralAct`. -/
theorem isMinimisable_liftIntegralAct_iff (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (P : Matrix.ProjGenLinGroup (Fin 4) K)
    (hP : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H) P)) :
    IsMinimisable 𝒪 (K := K) (liftIntegralAct 𝒪 H P hP) ↔ IsMinimisable 𝒪 (K := K) H := by
  simp only [isMinimisable_iff, mapQuad_algebraMap_liftIntegralAct, quadPGLAct_mul]
  constructor
  · rintro ⟨Q, hQ⟩; exact ⟨P * Q, hQ⟩
  · rintro ⟨Q, hQ⟩; exact ⟨P⁻¹ * Q, by simpa using hQ⟩

/-- **Rank-`≤ 2` reduction**: any minimisable integral form `L` with `rankQuad (redQuad 𝒪 L) ≤ 2`
is accepted by `MainAlgIter 𝒪 π hπ 2 L`. -/
theorem mainAlgIter_two_of_isMinimisable_of_rank_le_two (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π)
    {L : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hmin : IsMinimisable 𝒪 (K := K) L)
    (hr : rankQuad (redQuad 𝒪 L) ≤ 2) :
    MainAlgIter 𝒪 (K := K) π hπ 2 L := by
  obtain ⟨P, hP⟩ := (isMinimisable_iff_exists_gl 𝒪 L).mp hmin
  obtain ⟨c₀, U₀, hc₀ | hc₀⟩ := exists_caseTable_of_shrinks 𝒪 K hπ L ⟨P, hP⟩
  · let H₀ := quadGLOAct L U₀
    have hH₀ : CaseTableHyp 𝒪 (K := K) c₀ H₀ := by
      dsimp only [H₀]; rw [caseTableHyp_def, quadGLOAct_def]; exact hc₀
    obtain ⟨c, H₁, _, htab, hnot, hrk1, hequiv⟩ :=
      exists_minimal_caseTableHyp_pres_rank π hπ hH₀
    have hr1 : rankQuad (redQuad 𝒪 H₁) ≤ 2 := by
      rwa [hrk1, rankQuad_redQuad_quadGLOAct]
    have hc4 : c < 4 := by
      by_contra hge
      have hge4 : 4 ≤ c.1 := Nat.le_of_not_lt fun h ↦ hge (Fin.lt_def.mpr h)
      have hc4567 : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by
        fin_cases c <;> simp at hge4 ⊢
      rcases hc4567 with rfl | rfl | rfl | rfl
      · have := case5_rank_ge_three π hπ htab hnot; omega
      · have := case6_rank_ge_three htab hnot; omega
      · have := case7_rank_ge_three htab hnot; omega
      · have := (case8_ker_and_rank_eq_five htab hnot).2; omega
    have hm := casesOneToFour_mainAlgIter π hπ hc4 H₁ htab hnot
    have hle2 : (caseColumn c : ℕ) ≤ 2 := by fin_cases c <;> simp at hc4 ⊢
    have hm2 := mainAlgIter_mono 𝒪 π hπ hle2 H₁ hm
    exact (mainAlgIter_quadGLOAct_iff 𝒪 π hπ 2 L U₀).mp ((hequiv 2).mpr hm2)
  · let H₀ := dualQuad (quadGLOAct L U₀)
    have hH₀ : CaseTableHyp 𝒪 (K := K) c₀ H₀ := by
      dsimp only [H₀]; rw [caseTableHyp_def, quadGLOAct_def]; exact hc₀
    obtain ⟨c, H₁, _, htab, hnot, hrk1, hequiv⟩ :=
      exists_minimal_caseTableHyp_pres_rank π hπ hH₀
    have hr1 : rankQuad (redQuad 𝒪 H₁) ≤ 2 := by
      rwa [hrk1, rankQuad_redQuad_dualQuad, rankQuad_redQuad_quadGLOAct]
    have hc4 : c < 4 := by
      by_contra hge
      have hge4 : 4 ≤ c.1 := Nat.le_of_not_lt fun h ↦ hge (Fin.lt_def.mpr h)
      have hc4567 : c = 4 ∨ c = 5 ∨ c = 6 ∨ c = 7 := by
        fin_cases c <;> simp at hge4 ⊢
      rcases hc4567 with rfl | rfl | rfl | rfl
      · have := case5_rank_ge_three π hπ htab hnot; omega
      · have := case6_rank_ge_three htab hnot; omega
      · have := case7_rank_ge_three htab hnot; omega
      · have := (case8_ker_and_rank_eq_five htab hnot).2; omega
    have hm := casesOneToFour_mainAlgIter π hπ hc4 H₁ htab hnot
    have hle2 : (caseColumn c : ℕ) ≤ 2 := by fin_cases c <;> simp at hc4 ⊢
    have hm2 := mainAlgIter_mono 𝒪 π hπ hle2 H₁ hm
    have hmH₀ := (hequiv 2).mpr hm2
    rw [mainAlgIter_dualQuad_iff, mainAlgIter_quadGLOAct_iff] at hmH₀
    exact hmH₀

/-- **Section 5, Case 5**: any minimal Case 5 form (`c = 4`, `w = (0, 0, 1, 2)`) is accepted in
`fuel = 3` iterations. -/
theorem case5_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 4 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 4 H) :
    MainAlgIter 𝒪 (K := K) π hπ 3 H := by
  obtain ⟨B, hB, hc15⟩ := case5_exists_blockDiag211_vanish_15 π hπ hH
  have hnotB : NotEarlierCase 𝒪 (K := K) 4 (quadGLOAct H B) :=
    (notEarlierCase_quadGLOAct 𝒪 4 H B).mpr hnot
  rw [← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 3 H B]
  let H' := quadGLOAct H B
  change MainAlgIter 𝒪 (K := K) π hπ 3 H'
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H'
  have hle01 : spanFin6 {0, 1} ≤ kerQuad Q := case5_zero_coeffs_of_c15 hB hc15
  have hr_le : rankQuad Q ≤ 4 := by
    have := rankQuad_le_of_spanFin6_le_kerQuad Q {0, 1} hle01
    have hcard : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    omega
  have hr_ge : 3 ≤ rankQuad Q := case5_rank_ge_three π hπ hB hnotB
  have hminH' : IsMinimisable 𝒪 (K := K) H' := by
    rw [isMinimisable_def]
    refine ⟨Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero (caseWeights8 4)), ?_⟩
    exact (caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ 4 H').mp hB
  have h1 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero))) := by
    rw [op1Mat_def]
    exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hB fun i j ↦ by
      rw [op1Weight_def]; fin_cases i <;> fin_cases j <;> decide
  rw [mainAlgIter_succ]
  refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ hr_ge, ?_⟩
  have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H' :=
    not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero hr_ge
  simp only [hn4, ↓reduceIte]
  by_cases hiso3 : rankQuad Q = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)
  · have hker3 : Module.finrank k (kerQuad Q) = 3 := by
      have := finrank_kerQuad_add_rankQuad_eq_six Q
      have hr3 := hiso3.1
      dsimp only [k, Q] at this hr3 ⊢
      omega
    have hle_span01 : Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} ≤ kerQuad Q := by
      rwa [show Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} = spanFin6 {0, 1} by
        rw [spanFin6_def]; congr 1; ext; simp]
    have hc25 : coeffUpper Q 2 5 ≠ 0 := (case5_invariants_of_c15 hB hnotB hc15).1
    have he2_nmem : Pi.single 2 (1 : k) ∉ kerQuad Q := by
      intro hmem
      have hp := ((mem_kerQuad_iff Q _).mp hmem).2
      have h5 := congrFun (congrArg DFunLike.coe hp) (Pi.single 5 1)
      rw [QuadraticMap.polarBilin_apply_apply, case5_polar_formula hB hc15] at h5
      simp only [Pi.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero,
        add_zero, LinearMap.zero_apply] at h5
      exact hc25 h5
    have hker_eq : kerQuad Q = betaPlane k := by
      rcases (two_three_dim_isotropic_containing_e01 (kerQuad Q)).mp
          ⟨hker3, hiso3.2, hle_span01⟩ with hα | hβ
      · exact False.elim (he2_nmem (hα ▸ by simp))
      · exact hβ
    have hc33 : coeffUpper Q 3 3 = 0 := by
      have h3mem : Pi.single 3 (1 : k) ∈ kerQuad Q := hker_eq ▸ by simp
      have hQ3 := ((mem_kerQuad_iff Q _).mp h3mem).1
      rwa [coeffUpper_diag]
    have h3 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
        (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero))) := by
      rw [op3Mat_def, valQuad_diagPi_nonneg_iff 𝒪 hπ]
      intro i j
      by_cases hij3 : i = 3 ∧ j = 3
      · rcases hij3 with ⟨rfl, rfl⟩
        have hwe : ((weightExp op3Weight 3 3 - 1 : ℤ) : WithTop ℤ) = 1 := by
          rw [weightExp_def, op3Weight_def]; decide
        rw [hwe]
        exact (one_le_valK_coeffUpper_iff_redQuad (K := K) H' 3 3).mpr hc33
      · have hle : weightExp op3Weight i j - 1 ≤ caseTable 4 i j := by
          rw [op3Weight_def]
          fin_cases i <;> fin_cases j <;>
            first | exact absurd ⟨rfl, rfl⟩ hij3 | decide
        exact le_trans (WithTop.coe_le_coe.mpr hle)
          ((caseTableHyp_def 𝒪 (K := K) 4 _).mp hB i j)
    have hsub5 : step5Subspaces k Q = {betaPlane k} := by
      rw [step5Subspaces_of_isTotallyIsotropic hiso3.2, hker_eq]
    have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H' := by
      rw [step5HasNonneg_def]
      refine ⟨Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero), ?_, h3⟩
      rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
      exact ⟨Or.inr (Or.inl hiso3.1), betaPlane k, Set.mem_singleton _,
        (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op3, 1, op3Mat 𝒪 π hπ.ne_zero, rfl,
          isToTryTrans_one_betaPlane 𝒪 π hπ.ne_zero⟩⟩
    simp only [h5, ↓reduceIte]
    intro P hP hmin
    obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
    rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
    rw [mem_toTrySet_iff] at hPW
    obtain ⟨br, U, Pgl, rfl, htr⟩ := hPW
    have hbr : br = .op3 := by
      have htr' := htr
      rw [isToTryTrans_def] at htr'
      rcases htr'.2 with ⟨hd, _⟩ | ⟨hd, _⟩ | ⟨_, hbr'⟩
      · have := finrank_betaPlane k; dsimp only [k] at hd this; omega
      · have := finrank_betaPlane k; dsimp only [k] at hd this; omega
      · rcases hbr' with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exfalso
          exact not_isToTryTrans_op1_and_op3_of_dim_three 𝒪 (finrank_betaPlane _) htr
            (isToTryTrans_one_betaPlane 𝒪 π hπ.ne_zero)
        · rfl
    subst hbr
    rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 2 H'
      (isToTryTrans_one_betaPlane 𝒪 π hπ.ne_zero) htr h3 hP]
    have h3d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight))) := by
      rwa [← op3Mat_def]
    have heq : liftIntegralAct 𝒪 H' (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero)) h3 =
        liftIntegralAct 𝒪 H' (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight)) h3d :=
      by rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, op3Mat_def]
    rw [heq]
    obtain ⟨σ, k0, hσ⟩ := case5_op3_shift
    rw [← op3Weight_def] at hσ
    have htab := caseTableHyp_permGL_liftIntegralAct_of_weightEquiv 𝒪 hπ H' op3Weight hB h3d
      σ k0 hσ
    obtain ⟨c'', H₁, hc'', htab'', hnot'', heq''⟩ := exists_minimal_caseTableHyp 𝒪 π hπ htab
    have hc4 : c'' < 4 := lt_of_le_of_lt hc'' (by decide)
    have hcol_le : (caseColumn c'' : ℕ) ≤ 2 := by
      fin_cases c'' <;> simp at hc4 ⊢
    rw [← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 2 _ (permGL 𝒪 σ), heq'' 2]
    exact mainAlgIter_mono 𝒪 π hπ hcol_le H₁ (casesOneToFour_mainAlgIter π hπ hc4 H₁ htab'' hnot'')
  · let W₀ := Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1}
    have hW₀_eq : W₀ = spanFin6 {0, 1} := by
      dsimp only [W₀]; rw [spanFin6_def]; congr 1; ext; simp
    have hW₀_iso : QuadraticMap.IsTotallyIsotropic (kleinG k) W₀ := by
      rw [hW₀_eq, QuadraticMap.isTotallyIsotropic_iff]
      intro z hz
      have hz' := (mem_spanFin6_iff {0, 1} z).mp hz
      simp [kleinG_apply, hz' 2 (by decide), hz' 4 (by decide), hz' 5 (by decide)]
    have hW₀_mem : W₀ ∈ step5Subspaces k Q := by
      rcases (by omega : rankQuad Q = 3 ∨ rankQuad Q = 4) with hr3 | hr4
      · have hniso : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q) :=
          fun hi ↦ hiso3 ⟨hr3, hi⟩
        rw [step5Subspaces_of_not_isTotallyIsotropic hniso, mem_codimOneIsotropicSet_iff]
        have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q
        have hdim2 : Module.finrank k W₀ = 2 := by
          rw [hW₀_eq, finrank_spanFin6]; decide
        dsimp only [k] at hsum6 hdim2 ⊢
        exact ⟨hW₀_eq ▸ hle01, by omega, hW₀_iso⟩
      · have hker_dim2 : Module.finrank k (kerQuad Q) = 2 := by
          have := finrank_kerQuad_add_rankQuad_eq_six Q
          dsimp only [k] at this ⊢
          omega
        have hker_eq : kerQuad Q = W₀ := by
          refine (Submodule.eq_of_le_of_finrank_eq (hW₀_eq ▸ hle01) ?_).symm
          rw [hW₀_eq, finrank_spanFin6]
          have hcard : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
          rw [hcard]
          exact hker_dim2.symm
        rw [step5Subspaces_of_isTotallyIsotropic (hker_eq ▸ hW₀_iso), hker_eq]
        exact Set.mem_singleton _
    have hmem_op1 : Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero) ∈
        step5Candidates 𝒪 (K := K) π hπ.ne_zero H' := by
      rw [step5Candidates_def, Set.mem_ofPred_eq]
      have hrk : rankQuad Q = 2 ∨ rankQuad Q = 3 ∨ rankQuad Q = 4 ∨ rankQuad Q = 5 := by omega
      exact ⟨hrk, W₀, hW₀_mem, (mem_toTrySet_iff _ _ _ _ _).mpr
        ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl, isToTryTrans_one_span_e01_op1 𝒪 π hπ.ne_zero⟩⟩
    have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H' := by
      rw [step5HasNonneg_def]
      exact ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), hmem_op1, h1⟩
    simp only [h5, ↓reduceIte]
    have h1d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1Weight))) := by
      rwa [← op1Mat_def]
    have hlft_eq : liftIntegralAct 𝒪 H' (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1 =
        liftIntegralAct 𝒪 H'
          (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1Weight)) h1d := by
      rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, op1Mat_def]
    have htab2 : CaseTableHyp 𝒪 (K := K) 2
        (liftIntegralAct 𝒪 H' (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1) := by
      rw [hlft_eq]
      refine caseTableHyp_liftIntegralAct_of_weightDominates 𝒪 hπ H' op1Weight hB h1d ?_
      rw [op1Weight_def, case5_op1_shift]
    obtain ⟨_, _, hr_op1⟩ := case3_factor_and_rank_le_two htab2
    intro P hP hmin
    rw [step5MinRankP_def] at hmin
    have hr_P : rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H' P hP)) ≤ 2 :=
      (hmin.2 _ hmem_op1 h1).trans hr_op1
    have hmin_P : IsMinimisable 𝒪 (K := K) (liftIntegralAct 𝒪 H' P hP) :=
      (isMinimisable_liftIntegralAct_iff 𝒪 H' P hP).mpr hminH'
    exact mainAlgIter_two_of_isMinimisable_of_rank_le_two 𝒪 π hπ hmin_P hr_P

private theorem case6_rank_le_two_after_op1 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (h1 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)))) :
    rankQuad (redQuad 𝒪
      (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1)) ≤ 2 := by
  let L := liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1
  let k := IsLocalRing.ResidueField 𝒪
  let QL := redQuad 𝒪 L
  have hL_eq : mapQuad (algebraMap 𝒪 K) L = op1Quad 𝒪 π (mapQuad (algebraMap 𝒪 K) H) := by
    rw [mapQuad_algebraMap_liftIntegralAct, op1Quad_eq_act, quadPGLAct_mk]
  have hpi_ne : algebraMap 𝒪 K π ≠ 0 :=
    (map_ne_zero_iff (algebraMap 𝒪 K) (IsFractionRing.injective 𝒪 K)).mpr hπ.ne_zero
  have hpi_val : valK 𝒪 (algebraMap 𝒪 K π) = 1 := valK_algebraMap_pi 𝒪 hπ
  have hcoeff_op1 (a b : Fin 6) (hab : a ≤ b) :
      coeffUpper (op1Quad 𝒪 π (mapQuad (algebraMap 𝒪 K) H)) a b =
        (if a < 3 then if b < 3 then (algebraMap 𝒪 K π)⁻¹ else 1
          else algebraMap 𝒪 K π) * algebraMap 𝒪 K (coeffUpper H a b) := by
    let D : Matrix (Fin 6) (Fin 6) K := Matrix.diagonal
      ![1, 1, 1, algebraMap 𝒪 K π, algebraMap 𝒪 K π, algebraMap 𝒪 K π]
    have hDv (p : Fin 6) : D *ᵥ Pi.single p (1 : K) =
        (if p < 3 then (1 : K) else algebraMap 𝒪 K π) • Pi.single p 1 := by
      ext m; fin_cases p <;> fin_cases m <;> simp [D, Matrix.mulVec_diagonal]
    rw [op1Quad_def, coeffUpper_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hab' : a = b
    · subst hab'
      rw [coeffUpper_diag, QuadraticMap.comp_apply, Matrix.mulVecLin_apply, hDv a,
        QuadraticMap.map_smul, smul_eq_mul, ← coeffUpper_diag (mapQuad (algebraMap 𝒪 K) H) a,
        coeffUpper_mapQuad]
      by_cases ha3 : a < 3
      · simp [ha3]
      · simp only [ha3, ↓reduceIte, ← mul_assoc]
        rw [inv_mul_cancel₀ hpi_ne, one_mul]
    · rw [coeffUpper_of_ne _ hab']
      have hpol_comp :
          QuadraticMap.polar ((mapQuad (algebraMap 𝒪 K) H).comp D.mulVecLin)
            (Pi.single a 1) (Pi.single b 1) =
            QuadraticMap.polar (mapQuad (algebraMap 𝒪 K) H)
              (D *ᵥ Pi.single a 1) (D *ᵥ Pi.single b 1) := by
        simp [QuadraticMap.polar, QuadraticMap.comp_apply, Matrix.mulVec_add]
      change (algebraMap 𝒪 K π)⁻¹ *
          QuadraticMap.polar ((mapQuad (algebraMap 𝒪 K) H).comp D.mulVecLin)
            (Pi.single a 1) (Pi.single b 1) = _
      rw [hpol_comp, hDv a, hDv b, QuadraticMap.polar_smul_left,
        QuadraticMap.polar_smul_right, smul_eq_mul, smul_eq_mul,
        ← coeffUpper_of_ne (mapQuad (algebraMap 𝒪 K) H) hab', coeffUpper_mapQuad]
      by_cases ha3 : a < 3
      · by_cases hb3 : b < 3
        · simp [ha3, hb3]
        · simp only [ha3, ↓reduceIte, hb3, one_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
      · have hb3 : ¬ b < 3 := fun hb ↦ ha3 (lt_of_le_of_lt hab hb)
        simp only [ha3, ↓reduceIte, hb3]
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hpi_ne, one_mul]
  have hcoeff_val (i j : Fin 6) (hij : i ≤ j)
      (hi : i < 2 ∨ (i = 2 ∧ j < 4) ∨ (3 ≤ i ∧ 3 ≤ j)) :
      coeffUpper QL i j = 0 := by
    rw [← one_le_valK_coeffUpper_iff_redQuad (K := K), ← coeffUpper_mapQuad (algebraMap 𝒪 K) L,
      hL_eq, hcoeff_op1 i j hij, valK_mul]
    have hH0 := valK_algebraMap_nonneg 𝒪 (K := K) (coeffUpper H i j)
    have hpi_inv : valK 𝒪 ((algebraMap 𝒪 K π)⁻¹) = (-1 : WithTop ℤ) := by
      rw [valK_inv, hpi_val]
    have hbd_add (m : ℤ) (hm : (m : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)))
        (s : ℤ) (hs : 1 ≤ s + m) (hs_val : valK 𝒪 (if i < 3 then if j < 3 then
          (algebraMap 𝒪 K π)⁻¹ else 1 else algebraMap 𝒪 K π) = (s : WithTop ℤ)) :
        (1 : WithTop ℤ) ≤ valK 𝒪 (if i < 3 then if j < 3 then (algebraMap 𝒪 K π)⁻¹ else 1
            else algebraMap 𝒪 K π) + valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
      rw [hs_val]
      cases hv : valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j))
      · simp
      · rw [hv, WithTop.coe_le_coe] at hm
        rw [← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_le_coe]
        omega
    rcases hi with hi2 | ⟨rfl, hj4⟩ | ⟨hi3, hj3⟩
    · by_cases hj3 : j < 3
      · have hi3 : i < 3 := by omega
        have hc3 : (3 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
          have hct : (3 : ℤ) ≤ caseTable 5 i j := by
            fin_cases i <;> fin_cases j <;>
              first | exact absurd hi2 (by decide) | exact absurd hj3 (by decide) | decide
          exact le_trans (WithTop.coe_le_coe.mpr hct)
            ((caseTableHyp_def 𝒪 (K := K) 5 H).mp hH i j)
        exact hbd_add 3 hc3 (-1) (by omega) (by simp [hi3, hj3, hpi_inv])
      · by_cases hi3 : i < 3
        · have hc1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i j)) := by
            have hct : (1 : ℤ) ≤ caseTable 5 i j := by
              fin_cases i <;> fin_cases j <;>
                first | exact absurd hi2 (by decide) | exact absurd hj3 (by decide) | decide
            exact le_trans (WithTop.coe_le_coe.mpr hct)
              ((caseTableHyp_def 𝒪 (K := K) 5 H).mp hH i j)
          exact hbd_add 1 hc1 0 (by omega) (by simp [hi3, hj3])
        · omega
    · by_cases hj3 : j < 3
      · have hc2 : (2 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 j)) := by
          have hct : (2 : ℤ) ≤ caseTable 5 2 j := by
            fin_cases j <;>
              first | exact absurd hij (by decide) | exact absurd hj3 (by decide) | decide
          exact le_trans (WithTop.coe_le_coe.mpr hct)
            ((caseTableHyp_def 𝒪 (K := K) 5 H).mp hH 2 j)
        exact hbd_add 2 hc2 (-1) (by omega) (by simp [hj3, hpi_inv])
      · have hc1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H 2 j)) := by
          have hct : (1 : ℤ) ≤ caseTable 5 2 j := by
            fin_cases j <;>
              first | exact absurd hj4 (by decide) | exact absurd hj3 (by decide) | decide
          exact le_trans (WithTop.coe_le_coe.mpr hct)
            ((caseTableHyp_def 𝒪 (K := K) 5 H).mp hH 2 j)
        exact hbd_add 1 hc1 0 (by omega) (by simp [hj3])
    · have hi3' : ¬ i < 3 := by omega
      exact hbd_add 0 hH0 1 (by omega) (by simp [hi3', hpi_val])
  let ℓ : (Fin 6 → k) →ₗ[k] k := LinearMap.proj 2
  let m : (Fin 6 → k) →ₗ[k] k :=
    { toFun := fun z ↦ coeffUpper QL 2 4 * z 4 + coeffUpper QL 2 5 * z 5
      map_add' := fun x y ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun c x ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hfac (z : Fin 6 → k) : QL z = ℓ z * m z := by
    rw [quad_apply_expand]
    simp only [hcoeff_val 0 0 (by decide) (Or.inl (by decide)),
      hcoeff_val 0 1 (by decide) (Or.inl (by decide)),
      hcoeff_val 0 2 (by decide) (Or.inl (by decide)),
      hcoeff_val 0 3 (by decide) (Or.inl (by decide)),
      hcoeff_val 0 4 (by decide) (Or.inl (by decide)),
      hcoeff_val 0 5 (by decide) (Or.inl (by decide)),
      hcoeff_val 1 1 (by decide) (Or.inl (by decide)),
      hcoeff_val 1 2 (by decide) (Or.inl (by decide)),
      hcoeff_val 1 3 (by decide) (Or.inl (by decide)),
      hcoeff_val 1 4 (by decide) (Or.inl (by decide)),
      hcoeff_val 1 5 (by decide) (Or.inl (by decide)),
      hcoeff_val 2 2 (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)),
      hcoeff_val 2 3 (by decide) (Or.inr (Or.inl ⟨rfl, by decide⟩)),
      hcoeff_val 3 3 (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩)),
      hcoeff_val 3 4 (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩)),
      hcoeff_val 3 5 (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩)),
      hcoeff_val 4 4 (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩)),
      hcoeff_val 4 5 (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩)),
      hcoeff_val 5 5 (by decide) (Or.inr (Or.inr ⟨by decide, by decide⟩)),
      zero_mul, zero_add, add_zero, ℓ, m, LinearMap.proj_apply, LinearMap.coe_mk,
      AddHom.coe_mk]
    ring
  by_cases hm0 : m = 0
  · have hr0 : rankQuad QL = 0 :=
      (rankQuad_eq_zero_iff_eq_zero _).mpr (QuadraticMap.ext fun z ↦ by
        rw [hfac z, hm0, LinearMap.zero_apply, mul_zero]; rfl)
    exact hr0 ▸ Nat.zero_le 2
  · have hker_le : LinearMap.ker ℓ ⊓ LinearMap.ker m ≤ kerQuad QL := by
      intro z hz
      rcases Submodule.mem_inf.mp hz with ⟨hzℓ, hzm⟩
      rw [LinearMap.mem_ker] at hzℓ hzm
      rw [mem_kerQuad_iff]
      refine ⟨by rw [hfac z, hzℓ, zero_mul], LinearMap.ext fun y ↦ ?_⟩
      simp only [LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
        hfac, map_add, hzℓ, hzm, zero_add, mul_zero, sub_zero]
      ring
    have hinf_dim : 4 ≤ Module.finrank k
        ((LinearMap.ker ℓ ⊓ LinearMap.ker m : Submodule k (Fin 6 → k))) := by
      have hrℓ : LinearMap.range ℓ = ⊤ := eq_top_iff.mpr fun c _ ↦
        ⟨c • (Pi.single 2 (1 : k) : Fin 6 → k), by simp [ℓ]⟩
      have hdimℓ : Module.finrank k (LinearMap.ker ℓ) = 5 := by
        have := LinearMap.finrank_range_add_finrank_ker ℓ
        rw [hrℓ, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this; omega
      obtain ⟨u, hu⟩ : ∃ u, m u ≠ 0 := by by_contra! h; exact hm0 (LinearMap.ext h)
      have hrm : LinearMap.range m = ⊤ := eq_top_iff.mpr fun c _ ↦
        ⟨(c * (m u)⁻¹) • u, by simp [mul_assoc, inv_mul_cancel₀ hu]⟩
      have hdimm : Module.finrank k (LinearMap.ker m) = 5 := by
        have := LinearMap.finrank_range_add_finrank_ker m
        rw [hrm, finrank_top, Module.finrank_self, Module.finrank_fin_fun] at this; omega
      have hsup_le : Module.finrank k
          ((LinearMap.ker ℓ ⊔ LinearMap.ker m : Submodule k (Fin 6 → k))) ≤ 6 :=
        (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun k)
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker ℓ) (LinearMap.ker m)
      omega
    have hker_dim := (Submodule.finrank_mono hker_le).trans' hinf_dim
    have hsum6 := finrank_kerQuad_add_rankQuad_eq_six QL
    change rankQuad QL ≤ 2
    dsimp only [k] at hker_dim hsum6
    omega

/-- **Section 5, Case 6**: any minimal Case 6 form (`c = 5`, `w = (0, 1, 1, 3)`) is accepted in
`fuel = 3` iterations, proved directly without the refuted `(1, 2, 1)` `H_{15} mod π^2` step. -/
theorem case6_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 5 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 5 H) :
    MainAlgIter 𝒪 (K := K) π hπ 3 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  have hle01 : spanFin6 {0, 1} ≤ kerQuad Q := case6_spanFin6_01_le_kerQuad hH
  have hr_le : rankQuad Q ≤ 4 := by
    have := rankQuad_le_of_spanFin6_le_kerQuad Q {0, 1} hle01
    have hcard : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
    omega
  have hr_ge : 3 ≤ rankQuad Q := case6_rank_ge_three hH hnot
  have hminH : IsMinimisable 𝒪 (K := K) H := by
    rw [isMinimisable_def]
    refine ⟨Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero (caseWeights8 5)), ?_⟩
    exact (caseTableHyp_iff_valQuad_diagPi_pos 𝒪 hπ 5 H).mp hH
  let W₀ := Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 1 1}
  have hW₀_eq : W₀ = spanFin6 {0, 1} := by
    dsimp only [W₀]; rw [spanFin6_def]; congr 1; ext; simp
  have hW₀_iso : QuadraticMap.IsTotallyIsotropic (kleinG k) W₀ := by
    rw [hW₀_eq, QuadraticMap.isTotallyIsotropic_iff]
    intro z hz
    have hz' := (mem_spanFin6_iff {0, 1} z).mp hz
    simp [kleinG_apply, hz' 2 (by decide), hz' 4 (by decide), hz' 5 (by decide)]
  have hniso3 : ¬ (rankQuad Q = 3 ∧ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q)) := by
    rintro ⟨hr3, hiso⟩
    have hker3 : Module.finrank k (kerQuad Q) = 3 := by
      have := finrank_kerQuad_add_rankQuad_eq_six Q
      dsimp only [k] at this ⊢
      omega
    have hle_span01 : Submodule.span k {Pi.single 0 (1 : k), Pi.single 1 1} ≤ kerQuad Q := by
      dsimp only [W₀] at hW₀_eq
      exact hW₀_eq ▸ hle01
    rcases (two_three_dim_isotropic_containing_e01 (kerQuad Q)).mp
        ⟨hker3, hiso, hle_span01⟩ with hα | hβ
    · have he2_mem : Pi.single 2 (1 : k) ∈ kerQuad Q := hα ▸ by simp
      have he2_01 := case6_mem_span01_of_z45_zero hH hnot he2_mem (by simp) (by simp)
      have h0 := (mem_spanFin6_iff {0, 1} _).mp he2_01 2 (by decide)
      simp at h0
    · have he3_mem : Pi.single 3 (1 : k) ∈ kerQuad Q := hβ ▸ by simp
      have he3_01 := case6_mem_span01_of_z45_zero hH hnot he3_mem (by simp) (by simp)
      have h0 := (mem_spanFin6_iff {0, 1} _).mp he3_01 3 (by decide)
      simp at h0
  have hW₀_mem : W₀ ∈ step5Subspaces k Q := by
    rcases (by omega : rankQuad Q = 3 ∨ rankQuad Q = 4) with hr3 | hr4
    · have hniso : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q) :=
        fun hi ↦ hniso3 ⟨hr3, hi⟩
      rw [step5Subspaces_of_not_isTotallyIsotropic hniso, mem_codimOneIsotropicSet_iff]
      have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q
      have hdim2 : Module.finrank k W₀ = 2 := by
        rw [hW₀_eq, finrank_spanFin6]; decide
      dsimp only [k] at hsum6 hdim2 ⊢
      exact ⟨hW₀_eq ▸ hle01, by omega, hW₀_iso⟩
    · have hker_dim2 : Module.finrank k (kerQuad Q) = 2 := by
        have := finrank_kerQuad_add_rankQuad_eq_six Q
        dsimp only [k] at this ⊢
        omega
      have hker_eq : kerQuad Q = W₀ := by
        refine (Submodule.eq_of_le_of_finrank_eq (hW₀_eq ▸ hle01) ?_).symm
        rw [hW₀_eq, finrank_spanFin6]
        have hcard : ({0, 1} : Finset (Fin 6)).card = 2 := by decide
        rw [hcard]
        exact hker_dim2.symm
      rw [step5Subspaces_of_isTotallyIsotropic (hker_eq ▸ hW₀_iso), hker_eq]
      exact Set.mem_singleton _
  have h1 : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero))) := by
    rw [op1Mat_def]
    exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH fun i j ↦ by
      rw [op1Weight_def]; fin_cases i <;> fin_cases j <;> decide
  have hmem_op1 : Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero) ∈
      step5Candidates 𝒪 (K := K) π hπ.ne_zero H := by
    rw [step5Candidates_def, Set.mem_ofPred_eq]
    have hrk : rankQuad Q = 2 ∨ rankQuad Q = 3 ∨ rankQuad Q = 4 ∨ rankQuad Q = 5 := by omega
    exact ⟨hrk, W₀, hW₀_mem, (mem_toTrySet_iff _ _ _ _ _).mpr
      ⟨.op1, 1, op1Mat 𝒪 π hπ.ne_zero, rfl, isToTryTrans_one_span_e01_op1 𝒪 π hπ.ne_zero⟩⟩
  rw [mainAlgIter_succ]
  refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ hr_ge, ?_⟩
  have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H :=
    not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero hr_ge
  have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
    rw [step5HasNonneg_def]
    exact ⟨Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero), hmem_op1, h1⟩
  simp only [hn4, ↓reduceIte, h5]
  have hr_op1 : rankQuad (redQuad 𝒪
      (liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero)) h1)) ≤ 2 :=
    case6_rank_le_two_after_op1 π hπ hH h1
  intro P hP hmin
  rw [step5MinRankP_def] at hmin
  have hr_P : rankQuad (redQuad 𝒪 (liftIntegralAct 𝒪 H P hP)) ≤ 2 :=
    (hmin.2 _ hmem_op1 h1).trans hr_op1
  have hmin_P : IsMinimisable 𝒪 (K := K) (liftIntegralAct 𝒪 H P hP) :=
    (isMinimisable_liftIntegralAct_iff 𝒪 H P hP).mpr hminH
  exact mainAlgIter_two_of_isMinimisable_of_rank_le_two 𝒪 π hπ hmin_P hr_P

end RankLeTwoAndCasesFiveSix

end Papers.arxiv_2309_06220
