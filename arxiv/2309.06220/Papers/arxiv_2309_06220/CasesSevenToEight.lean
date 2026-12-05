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

public import Papers.arxiv_2309_06220.CasesFiveToSix

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Section 5 Completeness: Cases 7–8

Proofs of `MainAlgIter` for minimal Cases 7 (`c = 6`, `w = (0, 1, 2, 3)`, `col = 4`) and 8
(`c = 7`, `w = (0, 1, 2, 4)`, `col = 4`) of Fisher–Liu (`arXiv:2309.06220v1`, Section 5,
`\label{sec:proof}`), together with the combined dispatcher `casesOneToSix_mainAlgIter`, proved
under standard Lean axioms in `namespace Papers.«arxiv-2309.06220»`.

## Source correspondence

`main.tex` (`arXiv:2309.06220v1`), Section 5 (`\label{sec:proof}`,
Cases 7–8, lines 881–929). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Cases 1–6 Dispatcher and Case 7/8 Transition Helpers -/

section HelpersAndDispatch

/-- Combined completeness theorem for minimal Cases 1–6 (`c < 6`): `MainAlgIter` accepts in
`(caseColumn c : ℕ)` iterations. -/
theorem casesOneToSix_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c : Fin 8} (hc : c < 6)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) c H)
    (hnot : NotEarlierCase 𝒪 (K := K) c H) :
    MainAlgIter 𝒪 (K := K) π hπ (caseColumn c : ℕ) H := by
  by_cases hc4 : c < 4
  · exact casesOneToFour_mainAlgIter π hπ hc4 H hH hnot
  · have h45 : c = 4 ∨ c = 5 := by fin_cases c <;> simp at hc hc4 ⊢
    rcases h45 with rfl | rfl
    · exact case5_mainAlgIter 𝒪 π hπ H hH hnot
    · exact case6_mainAlgIter 𝒪 π hπ H hH hnot

private theorem col_lt_four_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c' : Fin 8} (hcol : (caseColumn c' : ℕ) < 4)
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) c' H₀) :
    MainAlgIter 𝒪 (K := K) π hπ 3 H₀ := by
  refine mainAlgIter_of_caseTableHyp_col_lt 𝒪 π hπ (fun col' hcol' c'' hc'' H₁ htab hnot ↦ ?_)
    hcol hH
  have hc6 : c'' < 6 := by fin_cases c'' <;> simp [caseColumn] at hc'' hcol' ⊢ <;> omega
  simpa [hc''] using casesOneToSix_mainAlgIter π hπ hc6 H₁ htab hnot

private theorem col_lt_four_dual_quadGLOAct_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c' : Fin 8} (hcol : (caseColumn c' : ℕ) < 4)
    {H₀ : QuadraticForm 𝒪 (Fin 6 → 𝒪)} {U : GL (Fin 4) 𝒪}
    (hH : CaseTableHyp 𝒪 (K := K) c' (dualQuad (quadGLOAct H₀ U))) :
    MainAlgIter 𝒪 (K := K) π hπ 3 H₀ :=
  (mainAlgIter_quadGLOAct_iff 𝒪 π hπ 3 H₀ U).mp
    ((mainAlgIter_dualQuad_iff 𝒪 π hπ 3 _).mp (col_lt_four_mainAlgIter π hπ hcol hH))

private theorem single_zero_mem_spanFin6 {k : Type*} [Field k] :
    Pi.single (0 : Fin 6) (1 : k) ∈ spanFin6 {0} := by
  rw [mem_spanFin6_iff]
  intro i hi
  exact Pi.single_eq_of_ne (by rintro rfl; exact hi (Finset.mem_singleton_self 0)) 1

private theorem span_pair_eq_spanFin6 {k : Type*} [Field k] (i j : Fin 6) :
    Submodule.span k {(Pi.single i (1 : k) : Fin 6 → k), Pi.single j 1} = spanFin6 {i, j} := by
  rw [spanFin6_def]; congr 1; ext; simp

private theorem kerQuad_redQuad_quadGLOAct {𝒪 : Type*} [CommRing 𝒪] [IsLocalRing 𝒪]
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (U : GL (Fin 4) 𝒪) :
    kerQuad (redQuad 𝒪 (quadGLOAct H U)) =
      (kerQuad (redQuad 𝒪 H)).comap
        (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).1).mulVecLin := by
  rw [redQuad_quadGLOAct, quadGLOAct_def]
  have hne : ((Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U).det⁻¹ :
      (IsLocalRing.ResidueField 𝒪)ˣ).1 ≠ 0 := Units.ne_zero _
  ext z
  simp only [mem_kerQuad_iff, smul_apply, smul_eq_mul, mul_eq_zero, hne, false_or,
    LinearMap.ext_iff, LinearMap.zero_apply, QuadraticMap.polarBilin_apply_apply,
    QuadraticMap.polar, ← mul_sub, ← kerQuad_comp_wedge2]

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

private def elemUpperGL {R : Type*} [CommRing R] (r c : Fin 4) (hrc : r < c) (t : R) :
    GL (Fin 4) R where
  val := 1 + t • Matrix.single r c (1 : R)
  inv := 1 + (-t) • Matrix.single r c (1 : R)
  val_inv := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.sum_univ_four]
    fin_cases r <;> fin_cases c <;> first | exact absurd hrc (by decide) |
      (fin_cases i <;> fin_cases j <;> simp)
  inv_val := by
    ext i j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.one_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul, Fin.sum_univ_four]
    fin_cases r <;> fin_cases c <;> first | exact absurd hrc (by decide) |
      (fin_cases i <;> fin_cases j <;> simp)

private theorem elemUpperGL_apply {R : Type*} [CommRing R] (r c : Fin 4) (hrc : r < c) (t : R)
    (i j : Fin 4) :
    (elemUpperGL r c hrc t).1 i j = (1 + t • Matrix.single r c (1 : R)) i j := by rfl

private theorem elemUpperGL_upperTri {R : Type*} [CommRing R] (r c : Fin 4) (hrc : r < c) (t : R) :
    ∀ i j : Fin 4, j < i → (elemUpperGL r c hrc t).1 i j = 0 := by
  intro i j hij
  rw [elemUpperGL_apply]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  have h1 : i ≠ j := ne_of_gt hij
  have h2 : ¬ (r = i ∧ c = j) := fun ⟨h1', h2'⟩ ↦ not_lt_of_gt (h1' ▸ h2' ▸ hrc) hij
  simp [h1, h2]

private theorem map_elemUpperGL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (r c : Fin 4) (hrc : r < c) (t : R) :
    Matrix.GeneralLinearGroup.map φ (elemUpperGL r c hrc t) = elemUpperGL r c hrc (φ t) := by
  apply Units.ext; ext i j
  change φ ((elemUpperGL r c hrc t).1 i j) = (elemUpperGL r c hrc (φ t)).1 i j
  rw [elemUpperGL_apply, elemUpperGL_apply]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.single_apply,
    smul_eq_mul]
  split_ifs <;> simp

private theorem caseTableHyp_elemUpperGL {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {π : 𝒪} (hπ : Irreducible π) {c₀ : Fin 8} (H : QuadraticForm 𝒪 (Fin 6 → 𝒪))
    (r c : Fin 4) (hrc : r < c) (t : 𝒪) (hH : CaseTableHyp 𝒪 (K := K) c₀ H) :
    CaseTableHyp 𝒪 (K := K) c₀ (quadGLOAct H (elemUpperGL r c hrc t)) :=
  caseTableHyp_quadGLOAct_of_upperTri 𝒪 hπ H _ (elemUpperGL_upperTri r c hrc t) hH

private theorem permGL_mul_diagPi (𝒪 : Type*) [CommRing 𝒪] {K : Type*} [Field K]
    [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : π ≠ 0) (σ : Equiv.Perm (Fin 4))
    (w w' : Fin 4 → ℤ) (hw : ∀ j, w j = w' (σ j)) :
    permGL K σ * diagPi 𝒪 (K := K) π hπ w = diagPi 𝒪 (K := K) π hπ w' * permGL K σ := by
  apply Units.ext; ext i j
  simp only [Matrix.GeneralLinearGroup.coe_mul, Matrix.mul_apply, coe_permGL_apply, coe_diagPi,
    Matrix.diagonal_apply, mul_ite, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single j (fun x _ hx ↦ by simp [hx]) (by simp),
    Finset.sum_eq_single (σ j) (fun x _ hx ↦ by simp [hx]) (by simp)]
  by_cases hij : i = σ j
  · subst hij; simp [hw j]
  · simp [hij]

private theorem wedge2_elemUpper01 {R : Type*} [CommRing R] (t : R) :
    wedge2 (elemUpperGL 0 1 (by decide) t).1 *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧
    wedge2 (elemUpperGL 0 1 (by decide) t).1 *ᵥ Pi.single 1 1 = Pi.single 1 1 ∧
    wedge2 (elemUpperGL 0 1 (by decide) t).1 *ᵥ Pi.single 2 1 =
      t • Pi.single 1 1 + Pi.single 2 1 ∧
    wedge2 (elemUpperGL 0 1 (by decide) t).1 *ᵥ Pi.single 3 1 = Pi.single 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      fin_cases p <;> simp [wedge2_apply, elemUpperGL_apply]

private theorem wedge2_elemUpper23 {R : Type*} [CommRing R] (t : R) :
    wedge2 (elemUpperGL 2 3 (by decide) t).1 *ᵥ Pi.single 0 1 = Pi.single 0 1 ∧
    wedge2 (elemUpperGL 2 3 (by decide) t).1 *ᵥ Pi.single 1 1 = Pi.single 1 1 ∧
    wedge2 (elemUpperGL 2 3 (by decide) t).1 *ᵥ Pi.single 2 1 = Pi.single 2 1 ∧
    wedge2 (elemUpperGL 2 3 (by decide) t).1 *ᵥ Pi.single 3 1 =
      t • Pi.single 1 1 + Pi.single 3 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    · ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
      fin_cases p <;> simp [wedge2_apply, elemUpperGL_apply]

private theorem wedge2_permSwap23_mulVec {R : Type*} [CommRing R] (z : Fin 6 → R) :
    wedge2 (permGL R (Equiv.swap 2 3)).1 *ᵥ z = ![z 0, z 3, z 4, z 1, z 2, -z 5] := by
  ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases p <;> simp [wedge2_apply, Equiv.swap_apply_def]

private theorem wedge2_permSwap01_mulVec {R : Type*} [CommRing R] (z : Fin 6 → R) :
    wedge2 (permGL R (Equiv.swap 0 1)).1 *ᵥ z = ![-z 0, z 2, z 1, z 4, z 3, z 5] := by
  ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases p <;> simp [wedge2_apply, Equiv.swap_apply_def]

private theorem comap_permSwap23_span_e03 {k : Type*} [Field k] :
    (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 3 1}).comap
        (wedge2 (permGL k (Equiv.swap 2 3)).1).mulVecLin =
      Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
  ext z
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, span_pair_eq_spanFin6, mem_spanFin6_iff,
    wedge2_permSwap23_mulVec]
  constructor
  · intro hz i hi
    have h1 : z 3 = 0 := by simpa using hz 1 (by decide)
    have h2 : z 4 = 0 := by simpa using hz 2 (by decide)
    have h4 : z 2 = 0 := by simpa using hz 4 (by decide)
    have h5 : -z 5 = 0 := by simpa using hz 5 (by decide)
    fin_cases i <;> simp_all
  · intro hz i hi
    have h2 := hz 2 (by decide); have h3 := hz 3 (by decide)
    have h4 := hz 4 (by decide); have h5 := hz 5 (by decide)
    fin_cases i <;> simp_all

private theorem comap_permSwap01_span_e02 {k : Type*} [Field k] :
    (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1}).comap
        (wedge2 (permGL k (Equiv.swap 0 1)).1).mulVecLin =
      Submodule.span k {Pi.single 0 1, Pi.single 1 1} := by
  ext z
  simp only [Submodule.mem_comap, Matrix.mulVecLin_apply, span_pair_eq_spanFin6, mem_spanFin6_iff,
    wedge2_permSwap01_mulVec]
  constructor
  · intro hz i hi
    have h1 : z 2 = 0 := by simpa using hz 1 (by decide)
    have h3 : z 4 = 0 := by simpa using hz 3 (by decide)
    have h4 : z 3 = 0 := by simpa using hz 4 (by decide)
    have h5 : z 5 = 0 := by simpa using hz 5 (by decide)
    fin_cases i <;> simp_all
  · intro hz i hi
    have h2 := hz 2 (by decide); have h3 := hz 3 (by decide)
    have h4 := hz 4 (by decide); have h5 := hz 5 (by decide)
    fin_cases i <;> simp_all

private theorem isToTryTrans_swap23_span_e03 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (br : ToTryBranch) (hbr : br = .op1 ∨ br = .op3) :
    IsToTryTrans 𝒪 (K := K) π hπ
      (Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 3 1}) br
      (permGL 𝒪 (Equiv.swap 2 3))
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) (permGL 𝒪 (Equiv.swap 2 3)) *
        toTryOpMat 𝒪 π hπ br) := by
  rw [isToTryTrans_def]
  refine ⟨rfl, Or.inr (Or.inl ⟨?_, hbr, ?_⟩)⟩
  · rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
  · simpa [map_permGL] using comap_permSwap23_span_e03 (k := IsLocalRing.ResidueField 𝒪)

private theorem isToTryTrans_swap01_span_e02 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : π ≠ 0) (br : ToTryBranch) (hbr : br = .op1 ∨ br = .op3) :
    IsToTryTrans 𝒪 (K := K) π hπ
      (Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 2 1}) br
      (permGL 𝒪 (Equiv.swap 0 1))
      (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) (permGL 𝒪 (Equiv.swap 0 1)) *
        toTryOpMat 𝒪 π hπ br) := by
  rw [isToTryTrans_def]
  refine ⟨rfl, Or.inr (Or.inl ⟨?_, hbr, ?_⟩)⟩
  · rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
  · simpa [map_permGL] using comap_permSwap01_span_e02 (k := IsLocalRing.ResidueField 𝒪)

private theorem not_valQuad_diagPi_nonneg_of_coeffUpper_ne_zero {𝒪 : Type*} [CommRing 𝒪]
    [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K]
    [IsFractionRing 𝒪 K] {π : 𝒪} (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    {w₀ : Fin 4 → ℤ} (i₀ j₀ : Fin 6) (hwt : 1 ≤ weightExp w₀ i₀ j₀ - 1)
    (hc : coeffUpper (redQuad 𝒪 H) i₀ j₀ ≠ 0) :
    ¬ 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w₀))) := by
  intro hnn
  rw [valQuad_diagPi_nonneg_iff 𝒪 hπ] at hnn
  have h1 : (1 : WithTop ℤ) ≤ valK 𝒪 (algebraMap 𝒪 K (coeffUpper H i₀ j₀)) :=
    le_trans (by exact_mod_cast hwt) (hnn i₀ j₀)
  exact hc ((one_le_valK_coeffUpper_iff_redQuad (K := K) H i₀ j₀).mp h1)

private theorem step5_singleton_span_e0_op2_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {c c' : Fin 8} {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) c H)
    (hr : rankQuad (redQuad 𝒪 H) = 4 ∨ rankQuad (redQuad 𝒪 H) = 5)
    (hsub5 : step5Subspaces (IsLocalRing.ResidueField 𝒪) (redQuad 𝒪 H) =
      {Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1}})
    (hwb : ∀ i j : Fin 6, weightExp op2Weight i j - 1 ≤ caseTable c i j)
    (hc' : (caseColumn c' : ℕ) < 4)
    (hshift : caseWeights8 c - ![0, 0, 1, 1] = caseWeights8 c') :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
  let k := IsLocalRing.ResidueField 𝒪
  have hr_ge : 3 ≤ rankQuad (redQuad 𝒪 H) := by rcases hr with h | h <;> omega
  have hrk : rankQuad (redQuad 𝒪 H) = 2 ∨ rankQuad (redQuad 𝒪 H) = 3 ∨
      rankQuad (redQuad 𝒪 H) = 4 ∨ rankQuad (redQuad 𝒪 H) = 5 := by
    rcases hr with h | h <;> simp [h]
  have h2_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero))) := by
    rw [op2Mat_def]
    exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH hwb
  have hmem_op2 : Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero) ∈
      step5Candidates 𝒪 (K := K) π hπ.ne_zero H := by
    rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
    exact ⟨hrk, _, Set.mem_singleton _,
      (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op2, 1, op2Mat 𝒪 π hπ.ne_zero, rfl,
        isToTryTrans_one_span_e0 𝒪 π hπ.ne_zero⟩⟩
  rw [mainAlgIter_succ]
  refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ hr_ge, ?_⟩
  have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H :=
    not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero hr_ge
  have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
    rw [step5HasNonneg_def]; exact ⟨Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero), hmem_op2,
      h2_val⟩
  simp only [hn4, ↓reduceIte, h5]
  intro P hP hmin
  obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
  rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
  rw [mem_toTrySet_iff] at hPW
  obtain ⟨br, U0, Pgl, rfl, htr⟩ := hPW
  have hbr : br = .op2 := by
    rw [isToTryTrans_def] at htr
    rcases htr.2 with ⟨_, rfl, _⟩ | ⟨hd, _⟩ | ⟨hd, _⟩
    · rfl
    · have h1 := finrank_span_singleton (K := k)
        (by simp : (Pi.single 0 (1 : k) : Fin 6 → k) ≠ 0)
      dsimp only [k] at hd h1; omega
    · have h1 := finrank_span_singleton (K := k)
        (by simp : (Pi.single 0 (1 : k) : Fin 6 → k) ≠ 0)
      dsimp only [k] at hd h1; omega
  subst hbr
  rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 3 H
      (isToTryTrans_one_span_e0 𝒪 π hπ.ne_zero) htr h2_val hP]
  have h2d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op2Weight))) := by
    rwa [← op2Mat_def]
  have heq : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (op2Mat 𝒪 π hπ.ne_zero)) h2_val =
      liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op2Weight)) h2d :=
    by rw [liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, op2Mat_def]
  rw [heq]
  have htab := caseTableHyp_liftIntegralAct_of_weightDominates 𝒪 hπ H op2Weight hH h2d
    (by rw [op2Weight_def, hshift])
  exact col_lt_four_mainAlgIter π hπ hc' htab

end HelpersAndDispatch

/-! ### 2. Section 5, Case 7 (`c = 6`, `w = (0, 1, 2, 3)`, `col = 4`) -/

section Case7

private theorem case7_rank_le_four {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 6 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 6 H) :
    rankQuad (redQuad 𝒪 H) ≤ 4 := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  obtain ⟨hc15, _, hle0, _⟩ := case7_invariants hH hnot
  let c15 := coeffUpper Q 1 5
  let c24 := coeffUpper Q 2 4
  let c25 := coeffUpper Q 2 5
  let c34 := coeffUpper Q 3 4
  let c35 := coeffUpper Q 3 5
  have hmem_of (a b c : k) (h5 : c15 * a + c25 * b + c35 * c = 0)
      (h4 : c24 * b + c34 * c = 0) :
      ![(0 : k), a, b, c, 0, 0] ∈ kerQuad Q := by
    let v : Fin 6 → k := ![(0 : k), a, b, c, 0, 0]
    have h0j (j : Fin 6) : coeffUpper Q 0 j = 0 :=
      coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by fin_cases j <;> decide)
    have h14 : coeffUpper Q 1 4 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have h11 : coeffUpper Q 1 1 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have h12 : coeffUpper Q 1 2 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have h13 : coeffUpper Q 1 3 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have h22 : coeffUpper Q 2 2 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have h23 : coeffUpper Q 2 3 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have h33 : coeffUpper Q 3 3 = 0 := coeffUpper_redQuad_eq_zero_of_caseTableHyp hH (by decide)
    have hc24_sum : coeffUpper Q 2 4 * b + coeffUpper Q 3 4 * c = 0 := h4
    have hc15_sum : coeffUpper Q 1 5 * a + coeffUpper Q 2 5 * b + coeffUpper Q 3 5 * c = 0 := h5
    have hQ0 : Q v = 0 := by
      rw [quad_apply_expand]
      simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        h0j, h11, h12, h13, h14, h22, h23, h33, mul_zero, zero_mul, add_zero]
    rw [mem_kerQuad_iff]
    refine ⟨hQ0, LinearMap.ext fun y ↦ ?_⟩
    have hy : y = ∑ j : Fin 6, y j • Pi.single j (1 : k) := by
      ext m; simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    rw [hy, map_sum, LinearMap.zero_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [map_smul, smul_eq_mul, QuadraticMap.polarBilin_apply_apply,
      polar_single_eq_sum_coeffUpper, Fin.sum_univ_six]
    fin_cases j
    · refine mul_eq_zero.mpr (Or.inr ?_)
      suffices h : coeffUpper Q 1 0 * a + coeffUpper Q 2 0 * b + coeffUpper Q 3 0 * c = 0 by
        simpa [-coeffUpper_diag] using h
      rw [coeffUpper_symm Q 0 1, coeffUpper_symm Q 0 2, coeffUpper_symm Q 0 3,
        h0j 1, h0j 2, h0j 3]
      ring
    · refine mul_eq_zero.mpr (Or.inr ?_)
      suffices h : 2 * coeffUpper Q 1 1 * a + coeffUpper Q 2 1 * b + coeffUpper Q 3 1 * c = 0 by
        simpa [-coeffUpper_diag] using h
      rw [coeffUpper_symm Q 1 2, coeffUpper_symm Q 1 3, h11, h12, h13]
      ring
    · refine mul_eq_zero.mpr (Or.inr ?_)
      suffices h : coeffUpper Q 1 2 * a + 2 * coeffUpper Q 2 2 * b + coeffUpper Q 3 2 * c = 0 by
        simpa [-coeffUpper_diag] using h
      rw [coeffUpper_symm Q 2 3, h12, h22, h23]
      ring
    · refine mul_eq_zero.mpr (Or.inr ?_)
      suffices h : coeffUpper Q 1 3 * a + coeffUpper Q 2 3 * b + 2 * coeffUpper Q 3 3 * c = 0 by
        simpa [-coeffUpper_diag] using h
      rw [h13, h23, h33]
      ring
    · refine mul_eq_zero.mpr (Or.inr ?_)
      suffices h : coeffUpper Q 1 4 * a + coeffUpper Q 2 4 * b + coeffUpper Q 3 4 * c = 0 by
        simpa [-coeffUpper_diag] using h
      rw [h14, zero_mul, zero_add]
      exact hc24_sum
    · refine mul_eq_zero.mpr (Or.inr ?_)
      suffices h : coeffUpper Q 1 5 * a + coeffUpper Q 2 5 * b + coeffUpper Q 3 5 * c = 0 by
        simpa [-coeffUpper_diag] using h
      exact hc15_sum
  have exists_vec : ∃ v : Fin 6 → k, v ∈ kerQuad Q ∧ v 0 = 0 ∧ v ≠ 0 := by
    by_cases h24_34 : c24 = 0 ∧ c34 = 0
    · refine ⟨![0, -c25, c15, 0, 0, 0], hmem_of (-c25) c15 0 (by ring) (by simp [h24_34.1]),
        rfl, fun h0 ↦ ?_⟩
      have h2 : c15 = 0 := by simpa using congrFun h0 2
      exact hc15 h2
    · have hne : c24 ≠ 0 ∨ c34 ≠ 0 := by tauto
      refine ⟨![0, c25 * c34 - c35 * c24, -c15 * c34, c15 * c24, 0, 0],
        hmem_of _ _ _ (by ring) (by ring), rfl, fun h0 ↦ ?_⟩
      have h2 : c15 * c34 = 0 := by
        have h := congrFun h0 2
        simpa using h
      have h3 : c15 * c24 = 0 := by
        have h := congrFun h0 3
        simpa using h
      rcases hne with h24 | h34
      · exact h24 ((mul_eq_zero.mp h3).resolve_left hc15)
      · exact h34 ((mul_eq_zero.mp h2).resolve_left hc15)
  obtain ⟨v₁, hv₁_mem, hv₁_0, hv₁_ne⟩ := exists_vec
  have hle_span : Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), v₁} ≤ kerQuad Q := by
    rw [Submodule.span_le]
    rintro _ (rfl | rfl)
    · exact hle0 single_zero_mem_spanFin6
    · exact hv₁_mem
  have hli : LinearIndependent k ![Pi.single 0 (1 : k), v₁] :=
    Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
      have hs : g 0 • Pi.single 0 (1 : k) + g 1 • v₁ = 0 := by
        simpa [Fin.sum_univ_two] using hg
      fin_cases i
      · simpa [hv₁_0] using congrFun hs 0
      · have hs0 : g 0 = 0 := by simpa [hv₁_0] using congrFun hs 0
        rw [hs0, zero_smul, zero_add] at hs
        exact (smul_eq_zero.mp hs).resolve_right hv₁_ne
  have hfin2 : 2 ≤ Module.finrank k (kerQuad Q) := by
    have hsp : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), v₁}) = 2 := by
      have hr : ({(Pi.single 0 (1 : k) : Fin 6 → k), v₁} : Set (Fin 6 → k)) =
          Set.range ![Pi.single 0 (1 : k), v₁] := by
        ext x; constructor
        · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      rw [hr, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]
    exact hsp ▸ Submodule.finrank_mono hle_span
  have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q
  dsimp only [k, Q] at hsum6 hfin2 ⊢
  omega

private theorem case7_r4_b_zero {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 6 H) (hnot : NotEarlierCase 𝒪 (K := K) 6 H)
    (hr4 : rankQuad (redQuad 𝒪 H) = 4) {a c : IsLocalRing.ResidueField 𝒪}
    (hv1 : a • Pi.single 1 1 + c • Pi.single 3 1 ∈ kerQuad (redQuad 𝒪 H))
    (hc : c ≠ 0) :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
  let k := IsLocalRing.ResidueField 𝒪
  obtain ⟨t, ht⟩ := IsLocalRing.residue_surjective (a * c⁻¹)
  let U := elemUpperGL 2 3 (by decide) t
  have hHU : CaseTableHyp 𝒪 (K := K) 6 (quadGLOAct H U) :=
    caseTableHyp_elemUpperGL hπ H 2 3 (by decide) t hH
  rw [← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 4 H U]
  let H' := quadGLOAct H U
  change MainAlgIter 𝒪 (K := K) π hπ 4 H'
  let Q' := redQuad 𝒪 H'
  let Ubar := Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U
  have hUbar : Ubar = elemUpperGL 2 3 (by decide) (a * c⁻¹) := by
    simp [Ubar, U, map_elemUpperGL, ht]
  have hkerQ' : kerQuad Q' = Submodule.span k {Pi.single 0 1, Pi.single 3 1} := by
    have hsmul : kerQuad Q' = (kerQuad (redQuad 𝒪 H)).comap (wedge2 Ubar.1).mulVecLin :=
      kerQuad_redQuad_quadGLOAct H U
    have hsub : Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 3 1} ≤
        kerQuad Q' := by
      rw [hsmul, Submodule.span_le]
      rintro _ (rfl | rfl)
      · rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hUbar,
          (wedge2_elemUpper23 _).1]
        exact (case7_invariants hH hnot).2.2.1 single_zero_mem_spanFin6
      · rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hUbar,
          (wedge2_elemUpper23 _).2.2.2]
        have heq : (a * c⁻¹) • (Pi.single 1 (1 : k) : Fin 6 → k) + Pi.single 3 1 =
            c⁻¹ • (a • (Pi.single 1 (1 : k) : Fin 6 → k) + c • Pi.single 3 1) := by
          rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul, mul_comm c⁻¹ a]
        rw [heq]
        exact Submodule.smul_mem _ _ hv1
    have hdim_ker : Module.finrank k (kerQuad Q') = 2 := by
      have hrk' : rankQuad Q' = 4 := by dsimp [Q', H']; rwa [rankQuad_redQuad_quadGLOAct]
      have hsum6 := finrank_kerQuad_add_rankQuad_eq_six Q'
      dsimp only [k]
      omega
    have hdim_sp :
        Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 3 1}) =
          2 := by
      rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
    exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_ker, hdim_sp])).symm
  have hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q') := by
    rw [hkerQ', span_pair_eq_spanFin6, QuadraticMap.isTotallyIsotropic_iff]
    intro z hz
    have hz' := (mem_spanFin6_iff {0, 3} z).mp hz
    simp [kleinG_apply, hz' 1 (by decide), hz' 2 (by decide), hz' 4 (by decide), hz' 5 (by decide)]
  have hsub5 : step5Subspaces k Q' = {Submodule.span k {Pi.single 0 1, Pi.single 3 1}} := by
    rw [step5Subspaces_of_isTotallyIsotropic hiso, hkerQ']
  have h3_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
      (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero))) := by
    rw [op3Mat_def]
    exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hHU fun i j ↦ by
      rw [op3Weight_def]; fin_cases i <;> fin_cases j <;> decide
  let U23 := permGL 𝒪 (Equiv.swap 2 3)
  let P3 : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23 *
    op3Mat 𝒪 π hπ.ne_zero
  have htr3 : IsToTryTrans 𝒪 (K := K) π hπ.ne_zero
      (Submodule.span k {Pi.single 0 1, Pi.single 3 1}) .op3 U23 P3 := by
    dsimp only [U23, P3, k]
    rw [← toTryOpMat_op3 𝒪 (K := K) π hπ.ne_zero]
    exact isToTryTrans_swap23_span_e03 π hπ.ne_zero .op3 (Or.inr rfl)
  have hP3_eq : Matrix.ProjGenLinGroup.mk P3 = Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero) *
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23) := by
    dsimp [P3, U23]
    rw [map_permGL, op3Mat_def, permGL_mul_diagPi 𝒪 π hπ.ne_zero (Equiv.swap 2 3) op3Weight
      op3Weight (fun j ↦ by fin_cases j <;> simp [op3Weight_def, Equiv.swap_apply_def]),
      map_mul Matrix.ProjGenLinGroup.mk]
  have hP3_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
      (Matrix.ProjGenLinGroup.mk P3)) := by
    rwa [hP3_eq, valQuad_quadPGLAct_mul_glO]
  have hmem_P3 : Matrix.ProjGenLinGroup.mk P3 ∈ step5Candidates 𝒪 (K := K) π hπ.ne_zero H' := by
    rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
    exact ⟨Or.inr (Or.inr (Or.inl (by dsimp [Q', H']; rwa [rankQuad_redQuad_quadGLOAct]))), _,
      Set.mem_singleton _, (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op3, U23, P3, rfl, htr3⟩⟩
  have hrk' : 3 ≤ rankQuad (redQuad 𝒪 H') := by
    dsimp only [H']; rw [rankQuad_redQuad_quadGLOAct]; omega
  rw [mainAlgIter_succ]
  refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ hrk', ?_⟩
  have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H' :=
    not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero hrk'
  have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H' := by
    rw [step5HasNonneg_def]; exact ⟨Matrix.ProjGenLinGroup.mk P3, hmem_P3, hP3_val⟩
  simp only [hn4, ↓reduceIte, h5]
  intro P hP hmin
  obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
  rw [hsub5, Set.mem_singleton_iff] at hW; subst hW
  rw [mem_toTrySet_iff] at hPW
  obtain ⟨br, U0, Pgl, rfl, htr⟩ := hPW
  have hbr : br = .op1 ∨ br = .op3 := by
    rw [isToTryTrans_def] at htr
    rcases htr.2 with ⟨hd, _⟩ | ⟨_, hbr', _⟩ | ⟨hd, _⟩
    · have : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k),
          Pi.single 3 1}) = 2 := by rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
      dsimp only [k] at hd this; omega
    · exact hbr'
    · have : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k),
          Pi.single 3 1}) = 2 := by rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
      dsimp only [k] at hd this; omega
  rcases hbr with rfl | rfl
  · let P1 : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23 *
      op1Mat 𝒪 π hπ.ne_zero
    have htr1 : IsToTryTrans 𝒪 (K := K) π hπ.ne_zero
        (Submodule.span k {Pi.single 0 1, Pi.single 3 1}) .op1 U23 P1 := by
      dsimp only [U23, P1, k]
      rw [← toTryOpMat_op1 𝒪 (K := K) π hπ.ne_zero]
      exact isToTryTrans_swap23_span_e03 π hπ.ne_zero .op1 (Or.inl rfl)
    have hP1_eq : Matrix.ProjGenLinGroup.mk P1 =
        Matrix.ProjGenLinGroup.mk (op1101Mat 𝒪 π hπ.ne_zero) *
          Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23) := by
      dsimp [P1, U23]
      rw [map_permGL, op1Mat_def, op1101Mat_def,
        permGL_mul_diagPi 𝒪 π hπ.ne_zero (Equiv.swap 2 3) op1Weight op1101Weight
          (fun j ↦ by fin_cases j <;> simp [op1Weight_def, op1101Weight_def, Equiv.swap_apply_def]),
        map_mul Matrix.ProjGenLinGroup.mk]
    have hP1_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
        (Matrix.ProjGenLinGroup.mk P1)) := by
      rwa [valQuad_eq_of_isToTryTrans 𝒪 hπ H' htr1 htr] at hP
    have h1101_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1101Weight))) := by
      rw [← op1101Mat_def, ← valQuad_quadPGLAct_mul_glO 𝒪 _ (Matrix.ProjGenLinGroup.mk _) U23,
        ← hP1_eq]
      exact hP1_val
    have hlft_eq : liftIntegralAct 𝒪 H' (Matrix.ProjGenLinGroup.mk P1) hP1_val =
        quadGLOAct (liftIntegralAct 𝒪 H'
          (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1101Weight)) h1101_val) U23 := by
      rw [← liftIntegralAct_mul_glO 𝒪 H' _ U23 h1101_val
          (by rwa [← op1101Mat_def 𝒪 (K := K) π hπ.ne_zero, ← hP1_eq]),
        liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, hP1_eq,
        op1101Mat_def 𝒪 (K := K) π hπ.ne_zero]
    rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 3 H' htr1 htr hP1_val hP, hlft_eq,
      mainAlgIter_quadGLOAct_iff]
    have htab5 := caseTableHyp_liftIntegralAct_of_weightDominates 𝒪 hπ H' op1101Weight hHU
      h1101_val (by rw [op1101Weight_def, case7_diag11p1_shift])
    exact col_lt_four_mainAlgIter π hπ (by decide) htab5
  · rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 3 H' htr3 htr hP3_val hP]
    have h3d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H')
        (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight))) := by
      rwa [← op3Mat_def]
    have hlft_eq : liftIntegralAct 𝒪 H' (Matrix.ProjGenLinGroup.mk P3) hP3_val =
        quadGLOAct (liftIntegralAct 𝒪 H'
          (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight)) h3d) U23 := by
      rw [← liftIntegralAct_mul_glO 𝒪 H' _ U23 h3d
          (by rwa [← op3Mat_def 𝒪 (K := K) π hπ.ne_zero, ← hP3_eq]),
        liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, hP3_eq,
        op3Mat_def 𝒪 (K := K) π hπ.ne_zero]
    rw [hlft_eq, mainAlgIter_quadGLOAct_iff]
    have htab4 := caseTableHyp_liftIntegralAct_of_weightDominates 𝒪 hπ H' op3Weight hHU h3d
      (by rw [op3Weight_def, case7_op3_shift])
    exact col_lt_four_mainAlgIter π hπ (by decide) htab4

private theorem case7_r4 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 6 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 6 H) (hr4 : rankQuad (redQuad 𝒪 H) = 4) :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  obtain ⟨hc15, _, hle0, h45⟩ := case7_invariants hH hnot
  have hker2 : Module.finrank k (kerQuad Q) = 2 := by
    have := finrank_kerQuad_add_rankQuad_eq_six Q
    dsimp only [k, Q] at this ⊢
    omega
  have hlt : spanFin6 (k := k) {0} < kerQuad Q := by
    refine lt_of_le_of_ne hle0 fun heq ↦ ?_
    have hd : Module.finrank k (spanFin6 (k := k) {0}) = 1 := by rw [finrank_spanFin6]; decide
    rw [heq, hker2] at hd; omega
  obtain ⟨v, hv_ker, hv_nmem⟩ := IsConcreteLE.exists_of_lt hlt
  let v₁ : Fin 6 → k := v - v 0 • Pi.single 0 1
  have hv₁_ker : v₁ ∈ kerQuad Q :=
    Submodule.sub_mem _ hv_ker (Submodule.smul_mem _ _ (hle0 single_zero_mem_spanFin6))
  have hv₁_0 : v₁ 0 = 0 := by simp [v₁]
  have hv₁_45 : v₁ 4 = 0 ∧ v₁ 5 = 0 := h45 v₁ hv₁_ker
  have hv₁_ne : v₁ ≠ 0 := by
    intro hv0; apply hv_nmem; rw [mem_spanFin6_iff]
    intro i hi; have hvi := congrFun hv0 i
    have hi0 : i ≠ 0 := by rintro rfl; exact hi (Finset.mem_singleton_self 0)
    have h0 : (Pi.single 0 (1 : k) : Fin 6 → k) i = 0 := by simp [hi0]
    simp only [v₁, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h0, mul_zero, sub_zero] at hvi
    exact hvi
  let a := v₁ 1; let b := v₁ 2; let c := v₁ 3
  have hv₁_eq : v₁ = a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1 := by
    ext i; fin_cases i <;> simp [a, b, c, hv₁_0, hv₁_45.1, hv₁_45.2]
  have hv₁_ker' : a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1 ∈ kerQuad Q :=
    hv₁_eq ▸ hv₁_ker
  have hker_eq : kerQuad Q =
      Submodule.span k
        {Pi.single 0 1, a • Pi.single 1 1 + b • Pi.single 2 1 + c • Pi.single 3 1} := by
    have hsub : Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), v₁} ≤ kerQuad Q := by
      rw [Submodule.span_le]; rintro _ (rfl | rfl)
      · exact hle0 single_zero_mem_spanFin6
      · exact hv₁_ker
    have hli : LinearIndependent k ![Pi.single 0 (1 : k), v₁] :=
      Fintype.linearIndependent_iff.mpr fun g hg i ↦ by
        have hs : g 0 • Pi.single 0 (1 : k) + g 1 • v₁ = 0 := by simpa [Fin.sum_univ_two] using hg
        fin_cases i
        · simpa [hv₁_0] using congrFun hs 0
        · have hs0 : g 0 = 0 := by simpa [hv₁_0] using congrFun hs 0
          rw [hs0, zero_smul, zero_add] at hs
          exact (smul_eq_zero.mp hs).resolve_right hv₁_ne
    have hsp : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), v₁}) = 2 := by
      have hr : ({(Pi.single 0 (1 : k) : Fin 6 → k), v₁} : Set (Fin 6 → k)) =
          Set.range ![Pi.single 0 (1 : k), v₁] := by
        ext x; constructor
        · rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]
        · rintro ⟨j, rfl⟩; fin_cases j <;> simp
      rw [hr, Module.finrank_eq_card_basis (Module.Basis.span hli), Fintype.card_fin]
    dsimp only [k] at hsp
    rw [← hv₁_eq]; exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hsp, hker2])).symm
  by_cases hbc : b ≠ 0 ∧ c ≠ 0
  · have hniso : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q) := by
      rw [hker_eq, isTotallyIsotropic_span_e0_add_e1_e2_e3_iff]; tauto
    have hsub5 : step5Subspaces k Q = {Submodule.span k {Pi.single 0 1}} := by
      rw [step5Subspaces_of_not_isTotallyIsotropic hniso, hker_eq]
      exact codimOneIsotropicSet_span_e0_add_e1_e2_e3 a hbc.1 hbc.2
    exact step5_singleton_span_e0_op2_mainAlgIter π hπ hH (Or.inl hr4) hsub5
      (fun i j ↦ by rw [op2Weight_def]; fin_cases i <;> fin_cases j <;> decide)
      (by decide) case7_op2_shift
  · by_cases hb0 : b = 0
    · have hc0 : c ≠ 0 := by
        intro hc'
        have ha0 : a ≠ 0 := fun ha' ↦ hv₁_ne (by rw [hv₁_eq, ha', hb0, hc']; simp)
        have he1 : Pi.single 1 (1 : k) ∈ kerQuad Q := by
          have := Submodule.smul_mem _ a⁻¹ hv₁_ker'
          simpa [hb0, hc', smul_smul, inv_mul_cancel₀ ha0] using this
        have hp := ((mem_kerQuad_iff Q _).mp he1).2
        have h5 := congrFun (congrArg DFunLike.coe hp) (Pi.single 5 1)
        rw [QuadraticMap.polarBilin_apply_apply, ← coeffUpper_of_ne Q (by decide : (1 : Fin 6) ≠ 5)]
          at h5
        exact hc15 h5
      exact case7_r4_b_zero π hπ hH hnot hr4 (by simpa [hb0] using hv₁_ker') hc0
    · have hc0 : c = 0 := by tauto
      have hself : ∃ k0 : ℤ,
          ∀ i : Fin 4, -(caseWeights8 6 (Fin.revPerm i)) + k0 = caseWeights8 6 i :=
        ⟨3, fun i ↦ by fin_cases i <;> decide⟩
      have hHdual : CaseTableHyp 𝒪 (K := K) 6 (revDualGLO H) :=
        (caseTableHyp_revDualGLO_iff 𝒪 hπ hself H).mpr hH
      have hnot_dual : NotEarlierCase 𝒪 (K := K) 6 (revDualGLO H) :=
        (notEarlierCase_revDualGLO_iff 𝒪 6 H).mpr hnot
      have hr4_dual : rankQuad (redQuad 𝒪 (revDualGLO H)) = 4 := by
        rwa [revDualGLO_def, rankQuad_redQuad_dualQuad, rankQuad_redQuad_quadGLOAct]
      have hrev_ker : a • Pi.single 1 (1 : k) + (-b) • Pi.single 3 1 ∈
          kerQuad (redQuad 𝒪 (revDualGLO H)) := by
        let revVec : (Fin 6 → k) ≃ₗ[k] (Fin 6 → k) :=
          { toFun := fun z ↦ ![-z 0, z 1, -z 3, -z 2, z 4, -z 5]
            invFun := fun z ↦ ![-z 0, z 1, -z 3, -z 2, z 4, -z 5]
            left_inv := fun z ↦ by ext i; fin_cases i <;> simp
            right_inv := fun z ↦ by ext i; fin_cases i <;> simp
            map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
            map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp }
        have hQ_eq (z : Fin 6 → k) : redQuad 𝒪 (revDualGLO H) z = Q (revVec z) :=
          (coeffUpper_redQuad_revDualGLO 𝒪 H).1 z
        let w : Fin 6 → k := a • Pi.single 1 (1 : k) + (-b) • Pi.single 3 1
        have hw_rev : revVec w = v₁ := by
          rw [hv₁_eq]
          ext i; fin_cases i <;> simp [revVec, w, hc0]
        rw [mem_kerQuad_iff]
        refine ⟨by rw [hQ_eq, hw_rev]; exact ((mem_kerQuad_iff Q v₁).mp hv₁_ker).1,
          LinearMap.ext fun y ↦ ?_⟩
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, hQ_eq, hQ_eq, hQ_eq, map_add,
          hw_rev]
        have hpol := ((mem_kerQuad_iff Q v₁).mp hv₁_ker).2
        have hp := congrFun (congrArg DFunLike.coe hpol) (revVec y)
        rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, LinearMap.zero_apply] at hp
        simpa [add_comm] using hp
      rw [← mainAlgIter_revDualGLO_iff 𝒪 π hπ 4 H]
      exact case7_r4_b_zero π hπ hHdual hnot_dual hr4_dual (by simpa using hrev_ker)
        (neg_ne_zero.mpr hb0)

private theorem case7_r3_span023_mainAlgIter {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪]
    [IsDiscreteValuationRing 𝒪] {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K]
    (π : 𝒪) (hπ : Irreducible π) {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)}
    (hH : CaseTableHyp 𝒪 (K := K) 6 H) (hnot : NotEarlierCase 𝒪 (K := K) 6 H)
    (hker : kerQuad (redQuad 𝒪 H) =
      Submodule.span (IsLocalRing.ResidueField 𝒪) {Pi.single 0 1, Pi.single 2 1, Pi.single 3 1}) :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  obtain ⟨_, hc234, _, _⟩ := case7_invariants hH hnot
  have hc44 : coeffUpper Q 4 4 ≠ 0 := by
    have hpol_zero {i j : Fin 6} (hi : Pi.single i (1 : k) ∈ kerQuad Q) (hij : i ≠ j) :
        coeffUpper Q i j = 0 := by
      have hp := ((mem_kerQuad_iff Q _).mp hi).2
      have hv := congrFun (congrArg DFunLike.coe hp) (Pi.single j 1)
      rw [QuadraticMap.polarBilin_apply_apply, ← coeffUpper_of_ne Q hij] at hv
      exact hv
    have he2 : Pi.single 2 (1 : k) ∈ kerQuad Q := hker ▸ Submodule.subset_span (by simp)
    have he3 : Pi.single 3 (1 : k) ∈ kerQuad Q := hker ▸ Submodule.subset_span (by simp)
    have hc24 : coeffUpper Q 2 4 = 0 := hpol_zero he2 (by decide)
    have hc34 : coeffUpper Q 3 4 = 0 := hpol_zero he3 (by decide)
    rcases hc234 with h | h | h
    · exact False.elim (h (by dsimp only [Q] at hc24; exact hc24))
    · exact False.elim (h (by dsimp only [Q] at hc34; exact hc34))
    · exact h
  have hr3 : rankQuad Q = 3 := by
    have hdim : Module.finrank k (kerQuad Q) = 3 := by
      rw [hker, show Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1,
          Pi.single 3 1} = spanFin6 {0, 2, 3} by rw [spanFin6_def]; congr 1; ext; simp,
        finrank_spanFin6]
      decide
    have := finrank_kerQuad_add_rankQuad_eq_six Q
    dsimp only [k] at hdim
    omega
  have hr3_ge : 3 ≤ rankQuad (redQuad 𝒪 H) := by dsimp only [Q] at hr3; omega
  have hniso : ¬ QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q) := by
    intro hiso
    have hmem : (Pi.single 2 (1 : k) + Pi.single 3 1) ∈ kerQuad Q :=
      kerQuad Q |>.add_mem (hker ▸ Submodule.subset_span (by simp))
        (hker ▸ Submodule.subset_span (by simp))
    have hg := hiso.apply_eq_zero hmem
    simp [kleinG_apply] at hg
  have hsub5 : step5Subspaces k Q =
      {Submodule.span k {Pi.single 0 1, Pi.single 2 1},
        Submodule.span k {Pi.single 0 1, Pi.single 3 1}} := by
    rw [step5Subspaces_of_not_isTotallyIsotropic hniso, hker]
    exact codimOneIsotropicSet_span_e0_e2_e3
  have h1_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero))) := by
    rw [op1Mat_def]
    exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH fun i j ↦ by
      rw [op1Weight_def]; fin_cases i <;> fin_cases j <;> decide
  let U01 := permGL 𝒪 (Equiv.swap 0 1)
  let P1 : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U01 *
    op1Mat 𝒪 π hπ.ne_zero
  have htr1 : IsToTryTrans 𝒪 (K := K) π hπ.ne_zero
      (Submodule.span k {Pi.single 0 1, Pi.single 2 1}) .op1 U01 P1 := by
    dsimp only [U01, P1, k]
    rw [← toTryOpMat_op1 𝒪 (K := K) π hπ.ne_zero]
    exact isToTryTrans_swap01_span_e02 π hπ.ne_zero .op1 (Or.inl rfl)
  have hP1_eq : Matrix.ProjGenLinGroup.mk P1 = Matrix.ProjGenLinGroup.mk (op1Mat 𝒪 π hπ.ne_zero) *
      Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U01) := by
    dsimp [P1, U01]
    rw [map_permGL, op1Mat_def, permGL_mul_diagPi 𝒪 π hπ.ne_zero (Equiv.swap 0 1) op1Weight
      op1Weight (fun j ↦ by fin_cases j <;> simp [op1Weight_def, Equiv.swap_apply_def]),
      map_mul Matrix.ProjGenLinGroup.mk]
  have hP1_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
      (Matrix.ProjGenLinGroup.mk P1)) := by
    rwa [hP1_eq, valQuad_quadPGLAct_mul_glO]
  have hmem_P1 : Matrix.ProjGenLinGroup.mk P1 ∈ step5Candidates 𝒪 (K := K) π hπ.ne_zero H := by
    rw [step5Candidates_def, Set.mem_ofPred_eq, hsub5]
    exact ⟨Or.inr (Or.inl hr3), _, Set.mem_insert _ _,
      (mem_toTrySet_iff _ _ _ _ _).mpr ⟨.op1, U01, P1, rfl, htr1⟩⟩
  rw [mainAlgIter_succ]
  refine Or.inr ⟨not_immediateAccepts_of_rank_ge_three π hπ hr3_ge, ?_⟩
  have hn4 : ¬ Step4HasNonneg 𝒪 (K := K) π hπ.ne_zero H :=
    not_step4HasNonneg_of_rank_ge_three π hπ.ne_zero hr3_ge
  have h5 : Step5HasNonneg 𝒪 (K := K) π hπ.ne_zero H := by
    rw [step5HasNonneg_def]; exact ⟨Matrix.ProjGenLinGroup.mk P1, hmem_P1, hP1_val⟩
  simp only [hn4, ↓reduceIte, h5]
  intro P hP hmin
  obtain ⟨W, hW, hPW⟩ := exists_mem_toTrySet_of_step5MinRankP hmin
  rw [hsub5, Set.mem_insert_iff, Set.mem_singleton_iff] at hW
  rw [mem_toTrySet_iff] at hPW
  obtain ⟨br, U0, Pgl, rfl, htr⟩ := hPW
  rcases hW with rfl | rfl
  · have hbr : br = .op1 ∨ br = .op3 := by
      rw [isToTryTrans_def] at htr
      rcases htr.2 with ⟨hd, _⟩ | ⟨_, hbr', _⟩ | ⟨hd, _⟩
      · have h2 : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k),
            Pi.single 2 1}) = 2 := by rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
        dsimp only [k] at hd h2; omega
      · exact hbr'
      · have h2 : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k),
            Pi.single 2 1}) = 2 := by rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
        dsimp only [k] at hd h2; omega
    rcases hbr with rfl | rfl
    · rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 3 H htr1 htr hP1_val hP]
      have h1d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
          (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1Weight))) := by
        rwa [← op1Mat_def]
      have hlft_eq : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P1) hP1_val =
          quadGLOAct (liftIntegralAct 𝒪 H
            (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op1Weight)) h1d) U01 := by
        rw [← liftIntegralAct_mul_glO 𝒪 H _ U01 h1d
            (by rwa [← op1Mat_def 𝒪 (K := K) π hπ.ne_zero, ← hP1_eq]),
          liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, hP1_eq,
          op1Mat_def 𝒪 (K := K) π hπ.ne_zero]
      rw [hlft_eq, mainAlgIter_quadGLOAct_iff]
      obtain ⟨σ, k0, hσ⟩ := case7_op1_shift
      rw [← op1Weight_def] at hσ
      have htab := caseTableHyp_dual_permGL_liftIntegralAct_of_weightEquiv 𝒪 hπ H op1Weight hH
        h1d σ k0 hσ
      exact col_lt_four_dual_quadGLOAct_mainAlgIter π hπ (by decide) htab
    · exfalso
      let P13 : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U01 *
        op3Mat 𝒪 π hπ.ne_zero
      let w1011 : Fin 4 → ℤ := ![1, 0, 1, 1]
      have hP13_eq : Matrix.ProjGenLinGroup.mk P13 =
          Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero w1011) *
            Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U01) := by
        dsimp [P13, U01]
        rw [map_permGL, op3Mat_def, permGL_mul_diagPi 𝒪 π hπ.ne_zero (Equiv.swap 0 1) op3Weight
          w1011 (fun j ↦ by fin_cases j <;> simp [op3Weight_def, w1011, Equiv.swap_apply_def]),
          map_mul Matrix.ProjGenLinGroup.mk]
      have htr3 : IsToTryTrans 𝒪 (K := K) π hπ.ne_zero
          (Submodule.span k {Pi.single 0 1, Pi.single 2 1}) .op3 U01 P13 := by
        dsimp only [U01, P13, k]
        rw [← toTryOpMat_op3 𝒪 (K := K) π hπ.ne_zero]
        exact isToTryTrans_swap01_span_e02 π hπ.ne_zero .op3 (Or.inr rfl)
      rw [valQuad_eq_of_isToTryTrans 𝒪 hπ H htr3 htr, hP13_eq, valQuad_quadPGLAct_mul_glO] at hP
      exact not_valQuad_diagPi_nonneg_of_coeffUpper_ne_zero hπ 4 4
        (by rw [weightExp_def]; decide) hc44 hP
  · have hbr : br = .op1 ∨ br = .op3 := by
      rw [isToTryTrans_def] at htr
      rcases htr.2 with ⟨hd, _⟩ | ⟨_, hbr', _⟩ | ⟨hd, _⟩
      · have h2 : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k),
            Pi.single 3 1}) = 2 := by rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
        dsimp only [k] at hd h2; omega
      · exact hbr'
      · have h2 : Module.finrank k (Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k),
            Pi.single 3 1}) = 2 := by rw [span_pair_eq_spanFin6, finrank_spanFin6]; decide
        dsimp only [k] at hd h2; omega
    let U23 := permGL 𝒪 (Equiv.swap 2 3)
    rcases hbr with rfl | rfl
    · exfalso
      let P21 : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23 *
        op1Mat 𝒪 π hπ.ne_zero
      have hP21_eq : Matrix.ProjGenLinGroup.mk P21 =
          Matrix.ProjGenLinGroup.mk (op1101Mat 𝒪 π hπ.ne_zero) *
            Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23) := by
        dsimp [P21, U23]
        rw [map_permGL, op1Mat_def, op1101Mat_def, permGL_mul_diagPi 𝒪 π hπ.ne_zero (Equiv.swap 2 3)
          op1Weight op1101Weight
          (fun j ↦ by fin_cases j <;> simp [op1Weight_def, op1101Weight_def, Equiv.swap_apply_def]),
          map_mul Matrix.ProjGenLinGroup.mk]
      have htr21 : IsToTryTrans 𝒪 (K := K) π hπ.ne_zero
          (Submodule.span k {Pi.single 0 1, Pi.single 3 1}) .op1 U23 P21 := by
        dsimp only [U23, P21, k]
        rw [← toTryOpMat_op1 𝒪 (K := K) π hπ.ne_zero]
        exact isToTryTrans_swap23_span_e03 π hπ.ne_zero .op1 (Or.inl rfl)
      rw [valQuad_eq_of_isToTryTrans 𝒪 hπ H htr21 htr, hP21_eq, op1101Mat_def,
        valQuad_quadPGLAct_mul_glO] at hP
      exact not_valQuad_diagPi_nonneg_of_coeffUpper_ne_zero hπ 4 4
        (by rw [weightExp_def, op1101Weight_def]; decide) hc44 hP
    · let P23 : GL (Fin 4) K := Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23 *
        op3Mat 𝒪 π hπ.ne_zero
      have hP23_eq : Matrix.ProjGenLinGroup.mk P23 =
          Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero) *
            Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap 𝒪 K) U23) := by
        dsimp [P23, U23]
        rw [map_permGL, op3Mat_def, permGL_mul_diagPi 𝒪 π hπ.ne_zero (Equiv.swap 2 3) op3Weight
          op3Weight (fun j ↦ by fin_cases j <;> simp [op3Weight_def, Equiv.swap_apply_def]),
          map_mul Matrix.ProjGenLinGroup.mk]
      have h3_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
          (Matrix.ProjGenLinGroup.mk (op3Mat 𝒪 π hπ.ne_zero))) := by
        rw [op3Mat_def]
        exact valQuad_diagPi_nonneg_of_caseTableHyp hπ hH fun i j ↦ by
          rw [op3Weight_def]; fin_cases i <;> fin_cases j <;> decide
      have hP23_val : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
          (Matrix.ProjGenLinGroup.mk P23)) := by
        rwa [hP23_eq, valQuad_quadPGLAct_mul_glO]
      have htr23 : IsToTryTrans 𝒪 (K := K) π hπ.ne_zero
          (Submodule.span k {Pi.single 0 1, Pi.single 3 1}) .op3 U23 P23 := by
        dsimp only [U23, P23, k]
        rw [← toTryOpMat_op3 𝒪 (K := K) π hπ.ne_zero]
        exact isToTryTrans_swap23_span_e03 π hπ.ne_zero .op3 (Or.inr rfl)
      rw [mainAlgIter_liftIntegralAct_of_isToTryTrans 𝒪 hπ 3 H htr23 htr hP23_val hP]
      have h3d : 0 ≤ valQuad 𝒪 (quadPGLAct (mapQuad (algebraMap 𝒪 K) H)
          (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight))) := by
        rwa [← op3Mat_def]
      have hlft_eq : liftIntegralAct 𝒪 H (Matrix.ProjGenLinGroup.mk P23) hP23_val =
          quadGLOAct (liftIntegralAct 𝒪 H
            (Matrix.ProjGenLinGroup.mk (diagPi 𝒪 π hπ.ne_zero op3Weight)) h3d) U23 := by
        rw [← liftIntegralAct_mul_glO 𝒪 H _ U23 h3d
            (by rwa [← op3Mat_def 𝒪 (K := K) π hπ.ne_zero, ← hP23_eq]),
          liftIntegralAct_eq_iff, mapQuad_algebraMap_liftIntegralAct, hP23_eq,
          op3Mat_def 𝒪 (K := K) π hπ.ne_zero]
      rw [hlft_eq, mainAlgIter_quadGLOAct_iff]
      have htab4 := caseTableHyp_liftIntegralAct_of_weightDominates 𝒪 hπ H op3Weight hH h3d
        (by rw [op3Weight_def, case7_op3_shift])
      exact col_lt_four_mainAlgIter π hπ (by decide) htab4

private theorem case7_r3 {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    {H : QuadraticForm 𝒪 (Fin 6 → 𝒪)} (hH : CaseTableHyp 𝒪 (K := K) 6 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 6 H) (hr3 : rankQuad (redQuad 𝒪 H) = 3) :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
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
      have h2 := hs 2 (by decide); have h3 := hs 3 (by decide)
      ext i; fin_cases i
      · simpa [φ] using h2
      · simpa [φ] using h3
  have hker_dim : Module.finrank k (LinearMap.ker φ) = 1 := by
    have hmap : (LinearMap.ker φ).map (kerQuad Q).subtype = spanFin6 (k := k) {0} := by
      rw [hker_sub, Submodule.map_comap_eq_self ((Submodule.range_subtype (kerQuad Q)).symm ▸ hle0)]
    have hrng : (LinearMap.ker φ).map (kerQuad Q).subtype =
        LinearMap.range ((kerQuad Q).subtype.comp (LinearMap.ker φ).subtype) := by ext v; simp
    have hinj : Function.Injective ((kerQuad Q).subtype.comp (LinearMap.ker φ).subtype) :=
      (kerQuad Q).injective_subtype.comp (LinearMap.ker φ).injective_subtype
    rw [← LinearMap.finrank_range_of_inj hinj, ← hrng, hmap, finrank_spanFin6]; decide
  have hrng_top : LinearMap.range φ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hsum := LinearMap.finrank_range_add_finrank_ker φ
    have hker3 : Module.finrank k (kerQuad Q) = 3 := by
      have := finrank_kerQuad_add_rankQuad_eq_six Q
      dsimp only [k, Q] at this ⊢
      omega
    dsimp only [k] at *
    rw [hker3, hker_dim] at hsum
    rw [Module.finrank_fin_fun]; omega
  obtain ⟨⟨u2, hu2⟩, hu2_eq⟩ := (hrng_top ▸ Submodule.mem_top : (![(1 : k), 0] : Fin 2 → k) ∈
    LinearMap.range φ)
  obtain ⟨⟨u3, hu3⟩, hu3_eq⟩ := (hrng_top ▸ Submodule.mem_top : (![(0 : k), 1] : Fin 2 → k) ∈
    LinearMap.range φ)
  have hu2_45 := h45 u2 hu2
  have hu3_45 := h45 u3 hu3
  let a := u2 1; let b := u3 1
  have hw2_mem : a • Pi.single 1 1 + Pi.single 2 1 ∈ kerQuad Q := by
    have heq : a • Pi.single 1 1 + Pi.single 2 1 = u2 - u2 0 • Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [a, hu2_45.1, hu2_45.2,
        show u2 2 = 1 from congrFun hu2_eq 0, show u2 3 = 0 from congrFun hu2_eq 1]
    rw [heq]
    exact (kerQuad Q).sub_mem hu2 ((kerQuad Q).smul_mem _ (hle0 single_zero_mem_spanFin6))
  have hw3_mem : b • Pi.single 1 1 + Pi.single 3 1 ∈ kerQuad Q := by
    have heq : b • Pi.single 1 1 + Pi.single 3 1 = u3 - u3 0 • Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [b, hu3_45.1, hu3_45.2,
        show u3 2 = 0 from congrFun hu3_eq 0, show u3 3 = 1 from congrFun hu3_eq 1]
    rw [heq]
    exact (kerQuad Q).sub_mem hu3 ((kerQuad Q).smul_mem _ (hle0 single_zero_mem_spanFin6))
  obtain ⟨ta, hta⟩ := IsLocalRing.residue_surjective a
  obtain ⟨tb, htb⟩ := IsLocalRing.residue_surjective b
  let U1 := elemUpperGL 0 1 (by decide) ta
  let U2 := elemUpperGL 2 3 (by decide) tb
  let U := U1 * U2
  have hHU1 : CaseTableHyp 𝒪 (K := K) 6 (quadGLOAct H U1) :=
    caseTableHyp_elemUpperGL hπ H 0 1 (by decide) ta hH
  have hHU : CaseTableHyp 𝒪 (K := K) 6 (quadGLOAct H U) := by
    dsimp [U]; rw [← quadGLOAct_mul]
    exact caseTableHyp_elemUpperGL hπ (quadGLOAct H U1) 2 3 (by decide) tb hHU1
  have hnotU : NotEarlierCase 𝒪 (K := K) 6 (quadGLOAct H U) :=
    (notEarlierCase_quadGLOAct 𝒪 6 H U).mpr hnot
  have hUbar1 : Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U1 =
      elemUpperGL 0 1 (by decide) a := by simp [U1, map_elemUpperGL, hta]
  have hUbar2 : Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U2 =
      elemUpperGL 2 3 (by decide) b := by simp [U2, map_elemUpperGL, htb]
  have hker_step1 : ∀ i : Fin 6, i = 0 ∨ i = 2 →
      Pi.single i (1 : k) ∈ kerQuad (redQuad 𝒪 (quadGLOAct H U1)) := by
    have hsm : kerQuad (redQuad 𝒪 (quadGLOAct H U1)) =
        (kerQuad Q).comap
          (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U1).1).mulVecLin :=
      kerQuad_redQuad_quadGLOAct H U1
    rintro i (rfl | rfl) <;>
      rw [hsm, Submodule.mem_comap, Matrix.mulVecLin_apply, hUbar1]
    · rw [(wedge2_elemUpper01 a).1]
      exact hle0 single_zero_mem_spanFin6
    · rw [(wedge2_elemUpper01 a).2.2.1]
      exact hw2_mem
  have hw3_step1 : b • Pi.single 1 1 + Pi.single 3 1 ∈ kerQuad (redQuad 𝒪 (quadGLOAct H U1)) := by
    have hsm : kerQuad (redQuad 𝒪 (quadGLOAct H U1)) =
        (kerQuad Q).comap
          (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U1).1).mulVecLin :=
      kerQuad_redQuad_quadGLOAct H U1
    rw [hsm, Submodule.mem_comap, Matrix.mulVecLin_apply, hUbar1, Matrix.mulVec_add,
      Matrix.mulVec_smul, (wedge2_elemUpper01 a).2.1, (wedge2_elemUpper01 a).2.2.2]
    exact hw3_mem
  have hkerU : kerQuad (redQuad 𝒪 (quadGLOAct H U)) =
      Submodule.span k {Pi.single 0 1, Pi.single 2 1, Pi.single 3 1} := by
    have hsm2 : kerQuad (redQuad 𝒪 (quadGLOAct H U)) =
        (kerQuad (redQuad 𝒪 (quadGLOAct H U1))).comap
          (wedge2 (Matrix.GeneralLinearGroup.map (IsLocalRing.residue 𝒪) U2).1).mulVecLin := by
      dsimp [U]; rw [← quadGLOAct_mul]
      exact kerQuad_redQuad_quadGLOAct (quadGLOAct H U1) U2
    have hsub : Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1,
        Pi.single 3 1} ≤ kerQuad (redQuad 𝒪 (quadGLOAct H U)) := by
      rw [hsm2, Submodule.span_le]
      rintro _ (rfl | rfl | rfl) <;>
        rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, hUbar2]
      · rw [(wedge2_elemUpper23 b).1]; exact hker_step1 0 (Or.inl rfl)
      · rw [(wedge2_elemUpper23 b).2.2.1]; exact hker_step1 2 (Or.inr rfl)
      · rw [(wedge2_elemUpper23 b).2.2.2]; exact hw3_step1
    have hdim_ker : Module.finrank k (kerQuad (redQuad 𝒪 (quadGLOAct H U))) = 3 := by
      have hrkU : rankQuad (redQuad 𝒪 (quadGLOAct H U)) = 3 := by
        rwa [rankQuad_redQuad_quadGLOAct]
      have hsum6 := finrank_kerQuad_add_rankQuad_eq_six (redQuad 𝒪 (quadGLOAct H U))
      dsimp only [k]
      omega
    have hdim_sp : Module.finrank k
        (Submodule.span k
          {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1, Pi.single 3 1}) = 3 := by
      rw [show Submodule.span k {(Pi.single 0 (1 : k) : Fin 6 → k), Pi.single 2 1,
          Pi.single 3 1} = spanFin6 {0, 2, 3} by rw [spanFin6_def]; congr 1; ext; simp,
        finrank_spanFin6]
      decide
    exact (Submodule.eq_of_le_of_finrank_eq hsub (by rw [hdim_ker, hdim_sp])).symm
  rw [← mainAlgIter_quadGLOAct_iff 𝒪 π hπ 4 H U]
  exact case7_r3_span023_mainAlgIter π hπ hHU hnotU hkerU

/-- **Section 5, Case 7**: any minimal Case 7 form (`c = 6`, `w = (0, 1, 2, 3)`) is accepted in
`fuel = 4` iterations. -/
theorem case7_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 6 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 6 H) :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
  have hr_ge : 3 ≤ rankQuad (redQuad 𝒪 H) := case7_rank_ge_three hH hnot
  have hr_le : rankQuad (redQuad 𝒪 H) ≤ 4 := case7_rank_le_four hH hnot
  rcases (by omega : rankQuad (redQuad 𝒪 H) = 3 ∨ rankQuad (redQuad 𝒪 H) = 4) with hr3 | hr4
  · exact case7_r3 π hπ hH hnot hr3
  · exact case7_r4 π hπ hH hnot hr4

end Case7

/-! ### 3. Section 5, Case 8 (`c = 7`, `w = (0, 1, 2, 4)`, `col = 4`) -/

section Case8

/-- **Section 5, Case 8**: any minimal Case 8 form (`c = 7`, `w = (0, 1, 2, 4)`) is accepted in
`fuel = 4` iterations. -/
theorem case8_mainAlgIter (𝒪 : Type*) [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
    {K : Type*} [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (π : 𝒪) (hπ : Irreducible π)
    (H : QuadraticForm 𝒪 (Fin 6 → 𝒪)) (hH : CaseTableHyp 𝒪 (K := K) 7 H)
    (hnot : NotEarlierCase 𝒪 (K := K) 7 H) :
    MainAlgIter 𝒪 (K := K) π hπ 4 H := by
  let k := IsLocalRing.ResidueField 𝒪
  let Q := redQuad 𝒪 H
  obtain ⟨hker_eq, hr5⟩ := case8_ker_and_rank_eq_five hH hnot
  have hker_sp : kerQuad Q = Submodule.span k {Pi.single 0 1} := by
    rw [hker_eq, spanFin6_def]; congr 1; ext; simp
  have hiso : QuadraticMap.IsTotallyIsotropic (kleinG k) (kerQuad Q) := by
    rw [hker_sp, QuadraticMap.isTotallyIsotropic_span_singleton_iff]
    simp [kleinG_apply]
  have hsub5 : step5Subspaces k Q = {Submodule.span k {Pi.single 0 1}} := by
    rw [step5Subspaces_of_isTotallyIsotropic hiso, hker_sp]
  exact step5_singleton_span_e0_op2_mainAlgIter π hπ hH (Or.inr hr5) hsub5
    (fun i j ↦ by rw [op2Weight_def]; fin_cases i <;> fin_cases j <;> decide)
    (by decide) case8_op2_shift

end Case8

end Papers.arxiv_2309_06220
