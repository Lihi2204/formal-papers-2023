module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrii Dmytryshyn, "Versal deformations: A
   tool of linear algebra", arXiv:2312.14910 (v1), https://arxiv.org/abs/2312.14910v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.JordanNormalForm.SegreBundle
public import Papers.arxiv_2312_14910.Deformation

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
public import PaperLib.LinearAlgebra.JordanNormalForm.CentralizerExt

/-!
# Versal Deformations of the Jordan Canonical Form and Instability Examples

Jordan canonical form reduction over `ℂ`, discontinuity of Jordan structure and eigenvalues under
small perturbations, Arnold's sparse miniversal deformation `J + D(E)` and lower-Toeplitz
miniversal deformation `J + \widetilde{D}(E)`, and explicit symbolic reductions of `J_2(0) + E`
and `J_3(0) + E`.

## Main declarations

* `Papers.arxiv_2312_14910.exists_units_conj_jordanForm_complex`,
  `exists_jordanForm_mem_similarityOrbit`
* `example1Matrix`, `example1UnitsNeZero`, `conj_example1Matrix_of_ne_zero`,
  `jordanFormTwoOne`, `example1UnitsZero`, `conj_example1Matrix_zero`,
  `tendsto_example1Matrix_nhdsWithin`, `example1Matrix_notMem_similarityOrbit_zero`,
  `example1_discontinuous_jcf`
* `example2Matrix`, `tendsto_example2Matrix_nhdsWithin`,
  `charpoly_example2Matrix`, `separable_charpoly_example2Matrix`,
  `card_distinctEigenvalues_example2Matrix`, `exists_diagonal_conj_example2Matrix`,
  `example2Matrix_notMem_jordanBundle_upperJordanBlock`
* `adCommutator_eq_rightCommutator`, `orbitTangentSpace_eq_range_rightCommutator`,
  `commutantSubmodule_eq_ker_rightCommutator`, `arnoldDeformation`,
  `isMiniversal_arnoldDeformation`, `exists_analytic_arnoldReduction`,
  `arnoldToeplitzDeformation`, `isMiniversal_arnoldToeplitzDeformation`,
  `finrank_arnoldToeplitzSubmodule_eq_finrank_commutantSubmodule`,
  `exists_analytic_arnoldToeplitzReduction`
* `example25JordanForm`, `finrank_arnoldSubmodule_example25JordanForm`,
  `finrank_arnoldToeplitzSubmodule_example25JordanForm`,
  `isMiniversal_arnoldDeformation_example25JordanForm`,
  `isMiniversal_arnoldToeplitzDeformation_example25JordanForm`
* `example26Transform`, `example26DeformationMatrix`,
  `analyticAt_example26Transform`, `inv_example26Transform`,
  `conj_example26Transform`, `example26_reduction`
* `example27Step1Transform`, `example27Step1Matrix`,
  `example27Step2Transform`, `example27Transform`,
  `example27DeformationMatrix`, `analyticAt_example27Transform`,
  `conj_example27Transform`, `example27_reduction`

## Source correspondence

In `MinDef_Andrii.tex` (`arXiv:2312.14910v1`):

* Section 1, Equation (1.1) (`\eqref{jcf}`, lines 162–180):
  `exists_units_conj_jordanForm_complex`, `exists_jordanForm_mem_similarityOrbit`.
* Section 1, Example 1.1 (`\label{ex1}`, lines 181–244): `example1Matrix`,
  `example1UnitsNeZero`, `conj_example1Matrix_of_ne_zero`, `jordanFormTwoOne`,
  `example1UnitsZero`, `conj_example1Matrix_zero`,
  `tendsto_example1Matrix_nhdsWithin`, `example1Matrix_notMem_similarityOrbit_zero`,
  `example1_discontinuous_jcf`.
* Section 1, Example 1.2 (`\label{ex2}`, lines 246–269; generalizing the introductory `$J_3(0)$`
  prose to arbitrary diagonal entry `\lambda \in \mathbb{C}` as written in lines 250–266):
  `example2Matrix`, `tendsto_example2Matrix_nhdsWithin`, `charpoly_example2Matrix`,
  `separable_charpoly_example2Matrix`, `card_distinctEigenvalues_example2Matrix`,
  `exists_diagonal_conj_example2Matrix`,
  `example2Matrix_notMem_jordanBundle_upperJordanBlock`.
* Section 2, Equation (2.1) (`\eqref{defJ}`, lines 353–390) and Theorem 2.4
  (`\label{mdarn}`, lines 392–406): `arnoldDeformation`,
  `isMiniversal_arnoldDeformation`, `exists_analytic_arnoldReduction`.
* Section 2, Toeplitz miniversal deformations `\widetilde{D}(E)` (lines 700–799):
  `arnoldToeplitzDeformation`, `isMiniversal_arnoldToeplitzDeformation`,
  `finrank_arnoldToeplitzSubmodule_eq_finrank_commutantSubmodule`,
  `exists_analytic_arnoldToeplitzReduction`.
* Section 2, Example 2.5 (`\label{mindefex}`, lines 408–552 and 700–799):
  `example25JordanForm`, `finrank_arnoldSubmodule_example25JordanForm`,
  `finrank_arnoldToeplitzSubmodule_example25JordanForm`,
  `isMiniversal_arnoldDeformation_example25JordanForm`,
  `isMiniversal_arnoldToeplitzDeformation_example25JordanForm`.
* Section 2, Example 2.6 (`\label{22md}`, lines 556–627): `example26Transform`,
  `example26DeformationMatrix`, `analyticAt_example26Transform`,
  `inv_example26Transform`, `conj_example26Transform`, `example26_reduction`.
* Section 2, Example 2.7 (`\label{33md}`, Figures `\label{codej3}` and `\label{rescodej3}`,
  lines 633–686): `example27Step1Transform`, `example27Step1Matrix`,
  `example27Step2Transform`, `example27Transform`,
  `example27DeformationMatrix`, `analyticAt_example27Transform`,
  `conj_example27Transform`, `example27_reduction`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Matrix Polynomial Set Topology
open scoped Matrix.Norms.Frobenius

namespace Papers.arxiv_2312_14910

/-! ### Analytic and Matrix Inverse Helpers -/

private def projEntryCLM {m n : ℕ} (i : Fin m) (j : Fin n) : Matrix (Fin m) (Fin n) ℂ →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma analyticAt_entry {m n : ℕ} (i : Fin m) (j : Fin n) (x₀ : Matrix (Fin m) (Fin n) ℂ) :
    AnalyticAt ℂ (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M i j) x₀ :=
  (projEntryCLM i j).analyticAt x₀

private lemma matrix_eq_sum_smul_single {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    M = ∑ i : Fin m, ∑ j : Fin n, M i j • Matrix.single i j (1 : ℂ) := by
  ext a b; simp [Matrix.single, Matrix.sum_apply, ite_and]

private lemma analyticAt_matrix_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {m n : ℕ} {f : E → Matrix (Fin m) (Fin n) ℂ} {x₀ : E} :
    AnalyticAt ℂ f x₀ ↔ ∀ (i : Fin m) (j : Fin n), AnalyticAt ℂ (fun x ↦ f x i j) x₀ := by
  refine ⟨fun hf i j ↦ ((projEntryCLM i j).analyticAt (f x₀)).comp hf, fun h ↦ ?_⟩
  rw [show f = fun x ↦ ∑ i : Fin m, ∑ j : Fin n, f x i j • Matrix.single i j (1 : ℂ) from
    funext fun x ↦ matrix_eq_sum_smul_single (f x)]
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ ↦
    Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ (h i j).smul analyticAt_const

private lemma analyticAt_matrix_mul' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f g : E → Matrix (Fin n) (Fin n) ℂ} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) (hg : AnalyticAt ℂ g x₀) :
    AnalyticAt ℂ (fun x ↦ f x * g x) x₀ :=
  analyticAt_matrix_iff.mpr fun i j ↦ by
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum Finset.univ fun l _ ↦
      (analyticAt_matrix_iff.mp hf i l).mul (analyticAt_matrix_iff.mp hg l j)

private lemma analyticAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {ι : Type*} (s : Finset ι) {g : ι → E → ℂ} {x₀ : E}
    (hg : ∀ i ∈ s, AnalyticAt ℂ (g i) x₀) :
    AnalyticAt ℂ (fun x ↦ ∏ i ∈ s, g i x) x₀ := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.prod_empty] using analyticAt_const
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_matrix_det {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → Matrix (Fin n) (Fin n) ℂ} {x₀ : E} (hf : AnalyticAt ℂ f x₀) :
    AnalyticAt ℂ (fun x ↦ (f x).det) x₀ := by
  rw [show (fun x ↦ (f x).det) = fun x ↦
      ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, f x (σ i) i by
    ext x; simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]]
  exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.mul
    (analyticAt_finset_prod Finset.univ fun i _ ↦ analyticAt_matrix_iff.mp hf (σ i) i)

private lemma analyticAt_matrix_inv' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {n : ℕ} {f : E → Matrix (Fin n) (Fin n) ℂ} {x₀ : E}
    (hf : AnalyticAt ℂ f x₀) (hu : IsUnit (f x₀)) :
    AnalyticAt ℂ (fun x ↦ (f x)⁻¹) x₀ := by
  have hdet_ne : (f x₀).det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hadj : AnalyticAt ℂ (fun x ↦ (f x).adjugate) x₀ :=
    analyticAt_matrix_iff.mpr fun i j ↦ by
      simp only [Matrix.adjugate_apply]
      refine analyticAt_matrix_det (analyticAt_matrix_iff.mpr fun a b ↦ ?_)
      by_cases ha : a = j
      · subst ha; simp only [Matrix.updateRow_self]; exact analyticAt_const
      · simp only [Matrix.updateRow_ne ha]; exact analyticAt_matrix_iff.mp hf a b
  rw [show (fun x ↦ (f x)⁻¹) = fun x ↦ ((f x).det)⁻¹ • (f x).adjugate by
    ext x; rw [Matrix.inv_def, Ring.inverse_eq_inv']]
  exact ((analyticAt_matrix_det hf).inv hdet_ne).smul hadj

private lemma isUnit_and_inv_of_mul_eq_one {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℂ}
    (h1 : M * N = 1) (h2 : N * M = 1) : IsUnit M ∧ M⁻¹ = N := by
  have hu : IsUnit M := ⟨⟨M, N, h1, h2⟩, rfl⟩
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  exact ⟨hu, by rw [← one_mul M⁻¹, ← h2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, mul_one]⟩

/-! ### 1. Complex Jordan Canonical Form and Discontinuity Examples -/

section ComplexJCF

/-- Every complex `n × n` matrix `A` is conjugate under `GL (Fin n) ℂ` to a canonical Jordan
matrix `J.toMatrix` for some `J : JordanForm ℂ n`. -/
theorem exists_units_conj_jordanForm_complex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ (J : JordanForm ℂ n) (S : GL (Fin n) ℂ),
      (S⁻¹ : GL (Fin n) ℂ) * A * (S : Matrix (Fin n) (Fin n) ℂ) = J.toMatrix :=
  exists_units_conj_jordanForm A

/-- Every complex `n × n` matrix `A` contains a canonical Jordan matrix `J.toMatrix` in its
`GL (Fin n) ℂ` similarity orbit. -/
theorem exists_jordanForm_mem_similarityOrbit {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    ∃ J : JordanForm ℂ n, J.toMatrix ∈ similarityOrbit A := by
  obtain ⟨J, S, hS⟩ := exists_units_conj_jordanForm_complex A
  exact ⟨J, mem_similarityOrbit_iff.mpr ⟨S, hS⟩⟩

end ComplexJCF

section Example1

/-- Two-parameter superdiagonal perturbation `[lam, ε, 0; 0, lam, δ; 0, 0, lam]` of `lam • 1`. -/
def example1Matrix (lam ε δ : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![lam, ε, 0], ![0, lam, δ], ![0, 0, lam]]

/-- Definitional expansion of `example1Matrix`. -/
theorem example1Matrix_def (lam ε δ : ℂ) :
    example1Matrix lam ε δ = Matrix.of ![![lam, ε, 0], ![0, lam, δ], ![0, 0, lam]] := by rfl

@[simp, grind =] theorem example1Matrix_apply (lam ε δ : ℂ) (i j : Fin 3) :
    example1Matrix lam ε δ i j =
      (![![lam, ε, 0], ![0, lam, δ], ![0, 0, lam]] : Fin 3 → Fin 3 → ℂ) i j := by rfl

/-- Decomposition of `example1Matrix lam ε δ` as `lam • 1` plus `[0, ε, 0; 0, 0, δ; 0, 0, 0]`. -/
theorem example1Matrix_eq_smul_add (lam ε δ : ℂ) :
    example1Matrix lam ε δ = lam • 1 + Matrix.of ![![0, ε, 0], ![0, 0, δ], ![0, 0, 0]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Explicit diagonal similarity matrix `diag(1, ε⁻¹, ε⁻¹ * δ⁻¹)` in `GL (Fin 3) ℂ`. -/
def example1UnitsNeZero {ε δ : ℂ} (hε : ε ≠ 0) (hδ : δ ≠ 0) : GL (Fin 3) ℂ :=
  Units.mkOfMulEqOne (Matrix.diagonal ![1, ε⁻¹, ε⁻¹ * δ⁻¹]) (Matrix.diagonal ![1, ε, ε * δ])
    (by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;>
      simp <;> field_simp)

@[simp, grind =] theorem coe_example1UnitsNeZero {ε δ : ℂ} (hε : ε ≠ 0) (hδ : δ ≠ 0) :
    (example1UnitsNeZero hε hδ : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, ε⁻¹, ε⁻¹ * δ⁻¹] := by rfl

/-- Inverse coercion of `example1UnitsNeZero`. -/
theorem coe_inv_example1UnitsNeZero {ε δ : ℂ} (hε : ε ≠ 0) (hδ : δ ≠ 0) :
    (((example1UnitsNeZero hε hδ)⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, ε, ε * δ] := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [coe_example1UnitsNeZero, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> field_simp

/-- Whenever `ε ≠ 0` and `δ ≠ 0`, conjugating `example1Matrix lam ε δ` by
`example1UnitsNeZero hε hδ` yields `upperJordanBlock 3 lam`. -/
theorem conj_example1Matrix_of_ne_zero (lam : ℂ) {ε δ : ℂ} (hε : ε ≠ 0) (hδ : δ ≠ 0) :
    ((example1UnitsNeZero hε hδ)⁻¹ : GL (Fin 3) ℂ) * example1Matrix lam ε δ *
      (example1UnitsNeZero hε hδ : Matrix (Fin 3) (Fin 3) ℂ) = upperJordanBlock 3 lam := by
  rw [coe_inv_example1UnitsNeZero, coe_example1UnitsNeZero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp

/-- Two-block canonical `JordanForm ℂ 3` representing `J_2(lam) ⊕ J_1(lam)` with sizes `![2, 1]`.
-/
@[expose]
def jordanFormTwoOne (lam : ℂ) : JordanForm ℂ 3 where
  r := 1
  eigenval := fun _ ↦ lam
  injective_eigenval := Function.injective_of_subsingleton _
  numBlocks := fun _ ↦ 2
  numBlocks_pos := fun _ ↦ by decide
  blockSize := fun _ ↦ ![2, 1]
  blockSize_pos i j := by fin_cases i; fin_cases j <;> decide
  antitone_blockSize i a b hab := by fin_cases i; fin_cases a <;> fin_cases b <;> simp at hab ⊢
  sum_blockSize := by decide

@[simp, grind =] theorem toMatrix_jordanFormTwoOne_apply (lam : ℂ) (i j : Fin 3) :
    (jordanFormTwoOne lam).toMatrix i j =
      (![![lam, 1, 0], ![0, lam, 0], ![0, 0, lam]] : Fin 3 → Fin 3 → ℂ) i j := by
  let p0 : (jordanFormTwoOne lam).BlockIdx := ⟨(0 : Fin 1), (0 : Fin 2), (0 : Fin 2)⟩
  let p1 : (jordanFormTwoOne lam).BlockIdx := ⟨(0 : Fin 1), (0 : Fin 2), (1 : Fin 2)⟩
  let p2 : (jordanFormTwoOne lam).BlockIdx := ⟨(0 : Fin 1), (1 : Fin 2), (0 : Fin 1)⟩
  have h0 : (jordanFormTwoOne lam).idxEquiv p0 = 0 := Fin.ext (by
    rw [JordanForm.idxEquiv_def, Equiv.trans_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    simp [p0, jordanFormTwoOne])
  have h1 : (jordanFormTwoOne lam).idxEquiv p1 = 1 := Fin.ext (by
    rw [JordanForm.idxEquiv_def, Equiv.trans_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    simp [p1, jordanFormTwoOne])
  have h2 : (jordanFormTwoOne lam).idxEquiv p2 = 2 := Fin.ext (by
    rw [JordanForm.idxEquiv_def, Equiv.trans_apply, Equiv.trans_apply, Equiv.sigmaCongrRight_apply,
      finCongr_apply, Fin.val_cast, finSigmaFinEquiv_apply, finSigmaFinEquiv_apply]
    simp [p2, jordanFormTwoOne])
  have hblk := (jordanFormTwoOne lam).toMatrix_idxEquiv_apply
  have hsame := (jordanFormTwoOne lam).toBlockMatrix_apply_same
  have hoff {a b : (jordanFormTwoOne lam).BlockIdx} (h : (a.2.1 : ℕ) ≠ (b.2.1 : ℕ)) :
      (jordanFormTwoOne lam).toBlockMatrix a b = 0 :=
    (jordanFormTwoOne lam).toBlockMatrix_apply_of_ne fun hab ↦ h hab.2
  fin_cases i <;> fin_cases j
  · change (jordanFormTwoOne lam).toMatrix 0 0 = lam
    rw [← h0, hblk]
    simpa [p0, jordanFormTwoOne] using hsame (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (0 : Fin 2)
  · change (jordanFormTwoOne lam).toMatrix 0 1 = 1
    rw [← h0, ← h1, hblk]
    simpa [p0, p1, jordanFormTwoOne] using hsame (0 : Fin 1) (0 : Fin 2) (0 : Fin 2) (1 : Fin 2)
  · change (jordanFormTwoOne lam).toMatrix 0 2 = 0
    rw [← h0, ← h2, hblk]; exact hoff (by simp [p0, p2])
  · change (jordanFormTwoOne lam).toMatrix 1 0 = 0
    rw [← h1, ← h0, hblk]
    simpa [p0, p1, jordanFormTwoOne] using hsame (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (0 : Fin 2)
  · change (jordanFormTwoOne lam).toMatrix 1 1 = lam
    rw [← h1, hblk]
    simpa [p1, jordanFormTwoOne] using hsame (0 : Fin 1) (0 : Fin 2) (1 : Fin 2) (1 : Fin 2)
  · change (jordanFormTwoOne lam).toMatrix 1 2 = 0
    rw [← h1, ← h2, hblk]; exact hoff (by simp [p1, p2])
  · change (jordanFormTwoOne lam).toMatrix 2 0 = 0
    rw [← h2, ← h0, hblk]; exact hoff (by simp [p2, p0])
  · change (jordanFormTwoOne lam).toMatrix 2 1 = 0
    rw [← h2, ← h1, hblk]; exact hoff (by simp [p2, p1])
  · change (jordanFormTwoOne lam).toMatrix 2 2 = lam
    rw [← h2, hblk]
    simpa [p2, jordanFormTwoOne] using hsame (0 : Fin 1) (1 : Fin 2) (0 : Fin 1) (0 : Fin 1)

/-- Explicit diagonal similarity matrix `diag(1, ε⁻¹, 1)` in `GL (Fin 3) ℂ` for `δ = 0`. -/
def example1UnitsZero {ε : ℂ} (hε : ε ≠ 0) : GL (Fin 3) ℂ :=
  Units.mkOfMulEqOne (Matrix.diagonal ![1, ε⁻¹, 1]) (Matrix.diagonal ![1, ε, 1])
    (by rw [Matrix.diagonal_mul_diagonal]; ext i j; fin_cases i <;> fin_cases j <;> simp [hε])

@[simp, grind =] theorem coe_example1UnitsZero {ε : ℂ} (hε : ε ≠ 0) :
    (example1UnitsZero hε : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.diagonal ![1, ε⁻¹, 1] := by rfl

/-- Inverse coercion of `example1UnitsZero`. -/
theorem coe_inv_example1UnitsZero {ε : ℂ} (hε : ε ≠ 0) :
    (((example1UnitsZero hε)⁻¹ : GL (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ) =
      Matrix.diagonal ![1, ε, 1] := by
  apply Units.inv_eq_of_mul_eq_one_right
  rw [coe_example1UnitsZero, Matrix.diagonal_mul_diagonal]
  ext i j; fin_cases i <;> fin_cases j <;> simp [hε]

/-- Whenever `ε ≠ 0`, conjugating `example1Matrix lam ε 0` by `example1UnitsZero hε` yields
`(jordanFormTwoOne lam).toMatrix`, i.e., `J_2(lam) ⊕ J_1(lam)`. -/
theorem conj_example1Matrix_zero (lam : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    ((example1UnitsZero hε)⁻¹ : GL (Fin 3) ℂ) * example1Matrix lam ε 0 *
      (example1UnitsZero hε : Matrix (Fin 3) (Fin 3) ℂ) = (jordanFormTwoOne lam).toMatrix := by
  rw [coe_inv_example1UnitsZero, coe_example1UnitsZero]
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
    field_simp

/-- `δ ↦ example1Matrix lam ε δ` converges to `example1Matrix lam ε 0` along `𝓝[≠] 0`. -/
theorem tendsto_example1Matrix_nhdsWithin (lam ε : ℂ) :
    Tendsto (fun δ : ℂ ↦ example1Matrix lam ε δ) (𝓝[≠] 0) (𝓝 (example1Matrix lam ε 0)) := by
  have hcont : Continuous (fun δ : ℂ ↦ example1Matrix lam ε δ) := by
    refine continuous_matrix fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp only [example1Matrix_apply]
    all_goals first | exact continuous_const | exact continuous_id
  exact (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- For `ε ≠ 0` and `δ ≠ 0`, `example1Matrix lam ε δ ∉ similarityOrbit (example1Matrix lam ε 0)`
because the shifted ranks are `2` versus `1`. -/
theorem example1Matrix_notMem_similarityOrbit_zero (lam : ℂ) {ε δ : ℂ} (hε : ε ≠ 0) (hδ : δ ≠ 0) :
    example1Matrix lam ε δ ∉ similarityOrbit (example1Matrix lam ε 0) := by
  intro hmem
  obtain ⟨C, hC⟩ := mem_similarityOrbit_iff.mp hmem
  have hrank_eq : ((example1Matrix lam ε δ - lam • 1) ^ 1).rank =
      ((example1Matrix lam ε 0 - lam • 1) ^ 1).rank := by
    rw [← hC, rank_conj_sub_smul_pow]
  have hrank_ne : ((example1Matrix lam ε δ - lam • 1) ^ 1).rank = 2 := by
    rw [← rank_conj_sub_smul_pow (example1UnitsNeZero hε hδ),
      conj_example1Matrix_of_ne_zero lam hε hδ, rank_upperJordanBlock_sub_smul_self_pow]
  have hrank_zero : ((example1Matrix lam ε 0 - lam • 1) ^ 1).rank = 1 := by
    classical
    rw [← rank_conj_sub_smul_pow (example1UnitsZero hε), conj_example1Matrix_zero lam hε,
      JordanForm.rank_toMatrix_sub_smul_pow]
    simp only [jordanFormTwoOne, ↓reduceIte]
    exact (by decide : (∑ _ : Fin 1, ∑ j : Fin 2, (![2, 1] j - 1)) = 1)
  omega

/-- Discontinuity of JCF as `δ → 0` for `ε ≠ 0`: `example1Matrix lam ε δ` converges to
`example1Matrix lam ε 0` along `𝓝[≠] 0`, yet jumps from the similarity orbit of
`upperJordanBlock 3 lam` for all `δ ≠ 0` to that of `(jordanFormTwoOne lam).toMatrix` at `δ = 0`.
-/
theorem example1_discontinuous_jcf (lam : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    Tendsto (fun δ : ℂ ↦ example1Matrix lam ε δ) (𝓝[≠] 0) (𝓝 (example1Matrix lam ε 0)) ∧
      (jordanFormTwoOne lam).toMatrix ∈ similarityOrbit (example1Matrix lam ε 0) ∧
      ∀ {δ : ℂ}, δ ≠ 0 →
        upperJordanBlock 3 lam ∈ similarityOrbit (example1Matrix lam ε δ) ∧
          example1Matrix lam ε δ ∉ similarityOrbit (example1Matrix lam ε 0) :=
  ⟨tendsto_example1Matrix_nhdsWithin lam ε,
    mem_similarityOrbit_iff.mpr ⟨example1UnitsZero hε, conj_example1Matrix_zero lam hε⟩,
    fun hδ ↦ ⟨mem_similarityOrbit_iff.mpr
      ⟨example1UnitsNeZero hε hδ, conj_example1Matrix_of_ne_zero lam hε hδ⟩,
      example1Matrix_notMem_similarityOrbit_zero lam hε hδ⟩⟩

end Example1

section Example2

/-- Bottom-left `(2, 0)`-perturbation `[lam, 1, 0; 0, lam, 1; ε, 0, lam]` of `J_3(lam)`. -/
def example2Matrix (lam ε : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  upperJordanBlock 3 lam + Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then ε else 0

/-- Definitional expansion of `example2Matrix`. -/
theorem example2Matrix_def (lam ε : ℂ) :
    example2Matrix lam ε =
      upperJordanBlock 3 lam + Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then ε else 0 := by rfl

@[simp, grind =] theorem example2Matrix_apply (lam ε : ℂ) (i j : Fin 3) :
    example2Matrix lam ε i j =
      upperJordanBlock 3 lam i j + if i = 2 ∧ j = 0 then ε else 0 := by rfl

@[simp] theorem example2Matrix_zero (lam : ℂ) :
    example2Matrix lam 0 = upperJordanBlock 3 lam := by ext i j; simp

/-- `ε ↦ example2Matrix lam ε` converges to `upperJordanBlock 3 lam` along `𝓝[≠] 0`. -/
theorem tendsto_example2Matrix_nhdsWithin (lam : ℂ) :
    Tendsto (fun ε : ℂ ↦ example2Matrix lam ε) (𝓝[≠] 0) (𝓝 (upperJordanBlock 3 lam)) := by
  have hcont : Continuous (fun ε : ℂ ↦ example2Matrix lam ε) := by
    refine continuous_matrix fun i j ↦ ?_
    simp only [example2Matrix_apply]
    by_cases h : i = 2 ∧ j = 0 <;> [simp only [h, and_self, ↓reduceIte]; simp only [h, ↓reduceIte]]
    · exact continuous_const.add continuous_id
    · exact continuous_const.add continuous_const
  simpa only [example2Matrix_zero] using
    (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

/-- The characteristic polynomial of `example2Matrix lam ε` is `(X - C lam) ^ 3 - C ε`. -/
@[simp] theorem charpoly_example2Matrix (lam ε : ℂ) :
    (example2Matrix lam ε).charpoly = (X - C lam) ^ 3 - C ε := by
  rw [Matrix.charpoly, Matrix.det_fin_three]; simp [Matrix.charmatrix, example2Matrix_apply]; ring

/-- For every `ε ≠ 0`, `(example2Matrix lam ε).charpoly` is separable over `ℂ`. -/
theorem separable_charpoly_example2Matrix (lam : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    Separable (example2Matrix lam ε).charpoly := by
  rw [charpoly_example2Matrix]
  set u : ℂ[X] := X - C lam
  have hderiv : derivative (u ^ 3 - C ε) = C 3 * u ^ 2 := by
    have hu : derivative u = 1 := by simp [u]
    rw [derivative_sub, derivative_C, sub_zero, derivative_pow, hu, mul_one]; simp [Nat.cast_ofNat]
  change IsCoprime (u ^ 3 - C ε) (derivative (u ^ 3 - C ε))
  rw [hderiv]; refine ⟨-C ε⁻¹, C (3 * ε)⁻¹ * u, ?_⟩
  have h1 : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε
  have h2 : (3 * ε)⁻¹ * 3 = ε⁻¹ := by field_simp
  calc
    -C ε⁻¹ * (u ^ 3 - C ε) + C (3 * ε)⁻¹ * u * (C 3 * u ^ 2)
        = C (ε⁻¹ * ε) + (C ((3 * ε)⁻¹ * 3) - C ε⁻¹) * u ^ 3 := by simp only [C_mul]; ring
    _ = 1 := by rw [h1, h2, sub_self, zero_mul, C_1, add_zero]

/-- For every `ε ≠ 0`, `example2Matrix lam ε` has `3` distinct complex eigenvalues. -/
theorem card_distinctEigenvalues_example2Matrix (lam : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    (example2Matrix lam ε).distinctEigenvalues.card = 3 := by
  classical
  rw [distinctEigenvalues_eq_toFinset,
    Multiset.toFinset_card_of_nodup (nodup_roots (separable_charpoly_example2Matrix lam hε)),
    ← (IsAlgClosed.splits (example2Matrix lam ε).charpoly).natDegree_eq_card_roots,
    (example2Matrix lam ε).charpoly_natDegree_eq_dim, Fintype.card_fin]

private lemma jordanForm_toMatrix_eq_diagonal_of_r_eq {K : Type*} [Semiring K] {n : ℕ}
    (J : JordanForm K n) (hr : J.r = n) :
    ∃ (μ : Fin n → K), Function.Injective μ ∧ J.toMatrix = Matrix.diagonal μ := by
  have hblock_ge (i : Fin J.r) : 1 ≤ ∑ j : Fin (J.numBlocks i), J.blockSize i j := by
    let j0 : Fin (J.numBlocks i) := ⟨0, J.numBlocks_pos i⟩
    exact le_trans (J.blockSize_pos i j0)
      (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (J.blockSize i j)) (Finset.mem_univ j0))
  have hsum_one (i : Fin J.r) : ∑ j : Fin (J.numBlocks i), J.blockSize i j = 1 := by
    have htot : ∑ i' : Fin J.r, ∑ j : Fin (J.numBlocks i'), J.blockSize i' j =
        ∑ _ : Fin J.r, 1 := by
      rw [J.sum_blockSize, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hr]
    exact ((Finset.sum_eq_sum_iff_of_le fun i' _ ↦ hblock_ge i').mp htot.symm i
      (Finset.mem_univ i)).symm
  have hnb_one (i : Fin J.r) : J.numBlocks i = 1 := by
    have hle : ∑ _ : Fin (J.numBlocks i), 1 ≤ ∑ j : Fin (J.numBlocks i), J.blockSize i j :=
      Finset.sum_le_sum fun j _ ↦ J.blockSize_pos i j
    rw [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one, hsum_one i] at hle
    have hpos := J.numBlocks_pos i; omega
  have hbs_one (i : Fin J.r) (j : Fin (J.numBlocks i)) : J.blockSize i j = 1 := by
    have hpos := J.blockSize_pos i j
    have hle : J.blockSize i j ≤ ∑ j' : Fin (J.numBlocks i), J.blockSize i j' :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
    rw [hsum_one i] at hle; omega
  have hp_eq {p q : J.BlockIdx} (hi : p.1 = q.1) : p = q := by
    rcases p with ⟨i₁, j₁, a₁⟩; rcases q with ⟨i₂, j₂, a₂⟩; dsimp only at hi; subst hi
    have hj1 : (j₁ : ℕ) < 1 := hnb_one i₁ ▸ j₁.isLt
    have hj2 : (j₂ : ℕ) < 1 := hnb_one i₁ ▸ j₂.isLt
    have hj : j₁ = j₂ := Fin.ext (by omega); subst hj
    have ha1 : (a₁ : ℕ) < 1 := hbs_one i₁ j₁ ▸ a₁.isLt
    have ha2 : (a₂ : ℕ) < 1 := hbs_one i₁ j₁ ▸ a₂.isLt
    exact congrArg (Sigma.mk i₁) (congrArg (Sigma.mk j₁) (Fin.ext (by omega)))
  let fstIdx : Fin n → Fin J.r := fun x ↦ (J.idxEquiv.symm x).1
  have hfst_inj : Function.Injective fstIdx := fun x y hxy ↦ J.idxEquiv.symm.injective (hp_eq hxy)
  refine ⟨fun x ↦ J.eigenval (fstIdx x), J.injective_eigenval.comp hfst_inj, ext fun x y ↦ ?_⟩
  by_cases hxy : x = y
  · subst hxy; obtain ⟨⟨i, j, a⟩, hx⟩ := J.idxEquiv.surjective x
    rw [← hx, J.toMatrix_idxEquiv_diag, Matrix.diagonal_apply_eq]; simp [fstIdx]
  · rw [Matrix.diagonal_apply_ne _ hxy]
    obtain ⟨p, rfl⟩ := J.idxEquiv.surjective x; obtain ⟨q, rfl⟩ := J.idxEquiv.surjective y
    rw [J.toMatrix_idxEquiv_apply]
    exact J.toBlockMatrix_apply_of_ne fun ⟨hi, _⟩ ↦ hxy (congrArg J.idxEquiv (hp_eq hi))

/-- For every `ε ≠ 0`, `example2Matrix lam ε` is diagonalizable with `3` pairwise distinct
eigenvalues: `(S⁻¹ : GL (Fin 3) ℂ) * example2Matrix lam ε * S = Matrix.diagonal μ`. -/
theorem exists_diagonal_conj_example2Matrix (lam : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    ∃ (μ : Fin 3 → ℂ), Function.Injective μ ∧
      ∃ S : GL (Fin 3) ℂ,
        (S⁻¹ : GL (Fin 3) ℂ) * example2Matrix lam ε * (S : Matrix (Fin 3) (Fin 3) ℂ) =
          Matrix.diagonal μ := by
  obtain ⟨J, S, hS⟩ := exists_units_conj_jordanForm_complex (example2Matrix lam ε)
  have hr : J.r = 3 := by
    rw [← card_distinctEigenvalues_toMatrix J, ← hS, distinctEigenvalues_conj,
      card_distinctEigenvalues_example2Matrix lam hε]
  obtain ⟨μ, hμ, hJ⟩ := jordanForm_toMatrix_eq_diagonal_of_r_eq J hr
  exact ⟨μ, hμ, S, hS.trans hJ⟩

/-- For every `ε ≠ 0`, `example2Matrix lam ε` leaves the Jordan bundle of `upperJordanBlock 3 lam`
(changing both Jordan block sizes and distinct eigenvalue count from `1` to `3`). -/
theorem example2Matrix_notMem_jordanBundle_upperJordanBlock (lam : ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    example2Matrix lam ε ∉ jordanBundle (upperJordanBlock 3 lam) := by
  intro hmem
  have hcard := card_distinctEigenvalues_of_mem_jordanBundle hmem
  have hsingle : (upperJordanBlock 3 lam).distinctEigenvalues = {lam} := by
    ext μ
    rw [mem_distinctEigenvalues_iff_isRoot, charpoly_upperJordanBlock', IsRoot.def, eval_pow,
      eval_sub, eval_X, eval_C, pow_eq_zero_iff (by decide), sub_eq_zero, Finset.mem_singleton]
  rw [card_distinctEigenvalues_example2Matrix lam hε, hsingle, Finset.card_singleton] at hcard
  exact absurd hcard (by decide)

end Example2

/-! ### 2. Arnold and Toeplitz Miniversal Deformations of JCF -/

section CommutatorBridge

/-- `adCommutator A` and `rightCommutator A` coincide on `Matrix (Fin n) (Fin n) ℂ`. -/
theorem adCommutator_eq_rightCommutator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    adCommutator A = rightCommutator A :=
  LinearMap.ext fun X ↦ by rw [adCommutator_apply, rightCommutator_def]

/-- `orbitTangentSpace A` equals `LinearMap.range (rightCommutator A)`. -/
theorem orbitTangentSpace_eq_range_rightCommutator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    orbitTangentSpace A = LinearMap.range (rightCommutator A) := by
  rw [orbitTangentSpace_def, adCommutator_eq_rightCommutator]

/-- `commutantSubmodule A` equals `LinearMap.ker (rightCommutator A)`. -/
theorem commutantSubmodule_eq_ker_rightCommutator {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    commutantSubmodule A = LinearMap.ker (rightCommutator A) := by
  rw [commutantSubmodule_def, adCommutator_eq_rightCommutator]

private lemma isMiniversal_linear_submodule {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (e : (Fin k → ℂ) ≃ₗ[ℂ] W)
    (hW : IsCompl (orbitTangentSpace A) W) :
    (Deformation.linear A (W.subtype.comp e.toLinearMap)).IsMiniversal := by
  rw [isMiniversal_linear_iff]
  have hrange : LinearMap.range (W.subtype.comp e.toLinearMap) = W := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top, Submodule.range_subtype]
  refine ⟨?_, fun _ _ h ↦ e.injective (Subtype.ext h)⟩
  rw [hrange]; exact hW

private lemma exists_analytic_submodule_reduction {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (W : Submodule ℂ (Matrix (Fin n) (Fin n) ℂ)) (e : (Fin k → ℂ) ≃ₗ[ℂ] W)
    (hV : (Deformation.linear A (W.subtype.comp e.toLinearMap)).IsVersal) :
    ∃ (S D : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ) (hD : ∀ E, D E ∈ W),
      AnalyticAt ℂ S 0 ∧ S 0 = 1 ∧ AnalyticAt ℂ D 0 ∧ D 0 = 0 ∧
      (∀ i : Fin k, AnalyticAt ℂ (fun E ↦ e.symm ⟨D E, hD E⟩ i) 0 ∧ e.symm ⟨D 0, hD 0⟩ i = 0) ∧
      ∀ᶠ E in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ),
        IsUnit (S E) ∧ (S E)⁻¹ * (A + E) * S E = A + D E := by
  obtain ⟨S, ψ, hS_an, hψ_an, hS0, hψ0, hev⟩ := hV.exists_analytic_similarity_reduction
  let L : (Fin k → ℂ) →L[ℂ] Matrix (Fin n) (Fin n) ℂ :=
    (W.subtype.comp e.toLinearMap).toContinuousLinearMap
  let D : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ := fun E ↦ L (ψ E)
  have hD_mem (E : Matrix (Fin n) (Fin n) ℂ) : D E ∈ W := (e (ψ E)).2
  have hsymm (E : Matrix (Fin n) (Fin n) ℂ) : e.symm ⟨D E, hD_mem E⟩ = ψ E :=
    e.symm_apply_apply (ψ E)
  refine ⟨S, D, hD_mem, hS_an, hS0, (L.analyticAt (ψ 0)).comp hψ_an, by simp [D, hψ0],
    fun i ↦ ?_, ?_⟩
  · simp_rw [hsymm]
    exact ⟨((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k ↦ ℂ) i).analyticAt
      (ψ 0)).comp hψ_an, by simp [hψ0]⟩
  · filter_upwards [hev] with E ⟨_, hunit, hred⟩
    rw [Deformation.linear_apply] at hred; exact ⟨hunit, hred⟩

end CommutatorBridge

section ArnoldAndToeplitzMiniversal

variable {n : ℕ}

/-- `J.arnoldSubmodule` complements `orbitTangentSpace J.toMatrix` in `Matrix (Fin n) (Fin n) ℂ`.
-/
theorem isCompl_orbitTangentSpace_arnoldSubmodule (J : JordanForm ℂ n) :
    IsCompl (orbitTangentSpace J.toMatrix) J.arnoldSubmodule :=
  orbitTangentSpace_eq_range_rightCommutator J.toMatrix ▸
    J.isCompl_range_rightCommutator_arnoldSubmodule

/-- Arnold's affine-linear block-sparse deformation `δ ↦ J.toMatrix + J.arnoldParamEquiv δ`. -/
def arnoldDeformation (J : JordanForm ℂ n) :
    Deformation J.toMatrix (Module.finrank ℂ J.arnoldSubmodule) :=
  Deformation.linear J.toMatrix (J.arnoldSubmodule.subtype.comp J.arnoldParamEquiv.toLinearMap)

/-- Definitional expansion of `arnoldDeformation`. -/
theorem arnoldDeformation_def (J : JordanForm ℂ n) :
    arnoldDeformation J = Deformation.linear J.toMatrix
      (J.arnoldSubmodule.subtype.comp J.arnoldParamEquiv.toLinearMap) := by rfl

@[simp, grind =] theorem arnoldDeformation_domain (J : JordanForm ℂ n) :
    (arnoldDeformation J).domain = Set.univ := by
  rw [arnoldDeformation_def, Deformation.linear_domain]

@[simp, grind =] theorem arnoldDeformation_apply (J : JordanForm ℂ n)
    (δ : Fin (Module.finrank ℂ J.arnoldSubmodule) → ℂ) :
    arnoldDeformation J δ = J.toMatrix + (J.arnoldParamEquiv δ : Matrix (Fin n) (Fin n) ℂ) := by
  rw [arnoldDeformation_def, Deformation.linear_apply]; rfl

/-- **Arnold's miniversal deformation theorem.** `arnoldDeformation J` is miniversal. -/
theorem isMiniversal_arnoldDeformation (J : JordanForm ℂ n) :
    (arnoldDeformation J).IsMiniversal :=
  isMiniversal_linear_submodule J.toMatrix J.arnoldSubmodule J.arnoldParamEquiv
    (isCompl_orbitTangentSpace_arnoldSubmodule J)

/-- **Holomorphic similarity reduction to Arnold's sparse normal form.** Near `E = 0`,
`J.toMatrix + E` reduces via analytic invertible `S E` (`S 0 = 1`) to `J.toMatrix + D E` with
`D E ∈ J.arnoldSubmodule`, `D 0 = 0`, and analytic star coordinates vanishing at `0`. -/
theorem exists_analytic_arnoldReduction (J : JordanForm ℂ n) :
    ∃ (S D : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (hD : ∀ E, D E ∈ J.arnoldSubmodule),
      AnalyticAt ℂ S 0 ∧ S 0 = 1 ∧ AnalyticAt ℂ D 0 ∧ D 0 = 0 ∧
      (∀ i : Fin (Module.finrank ℂ J.arnoldSubmodule),
        AnalyticAt ℂ (fun E ↦ J.arnoldParamEquiv.symm ⟨D E, hD E⟩ i) 0 ∧
          J.arnoldParamEquiv.symm ⟨D 0, hD 0⟩ i = 0) ∧
      ∀ᶠ E in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ),
        IsUnit (S E) ∧ (S E)⁻¹ * (J.toMatrix + E) * S E = J.toMatrix + D E :=
  exists_analytic_submodule_reduction J.toMatrix J.arnoldSubmodule J.arnoldParamEquiv
    (arnoldDeformation_def J ▸ (isMiniversal_arnoldDeformation J).isVersal)

/-- `J.arnoldToeplitzSubmodule` complements `orbitTangentSpace J.toMatrix`. -/
theorem isCompl_orbitTangentSpace_arnoldToeplitzSubmodule (J : JordanForm ℂ n) :
    IsCompl (orbitTangentSpace J.toMatrix) J.arnoldToeplitzSubmodule :=
  orbitTangentSpace_eq_range_rightCommutator J.toMatrix ▸
    J.isCompl_range_rightCommutator_arnoldToeplitzSubmodule

/-- Lower-Toeplitz affine-linear deformation `δ ↦ J.toMatrix + J.arnoldToeplitzParamEquiv δ`. -/
def arnoldToeplitzDeformation (J : JordanForm ℂ n) :
    Deformation J.toMatrix (Module.finrank ℂ J.arnoldToeplitzSubmodule) :=
  Deformation.linear J.toMatrix
    (J.arnoldToeplitzSubmodule.subtype.comp J.arnoldToeplitzParamEquiv.toLinearMap)

/-- Definitional expansion of `arnoldToeplitzDeformation`. -/
theorem arnoldToeplitzDeformation_def (J : JordanForm ℂ n) :
    arnoldToeplitzDeformation J = Deformation.linear J.toMatrix
      (J.arnoldToeplitzSubmodule.subtype.comp J.arnoldToeplitzParamEquiv.toLinearMap) := by rfl

@[simp, grind =] theorem arnoldToeplitzDeformation_domain (J : JordanForm ℂ n) :
    (arnoldToeplitzDeformation J).domain = Set.univ := by
  rw [arnoldToeplitzDeformation_def, Deformation.linear_domain]

@[simp, grind =] theorem arnoldToeplitzDeformation_apply (J : JordanForm ℂ n)
    (δ : Fin (Module.finrank ℂ J.arnoldToeplitzSubmodule) → ℂ) :
    arnoldToeplitzDeformation J δ =
      J.toMatrix + (J.arnoldToeplitzParamEquiv δ : Matrix (Fin n) (Fin n) ℂ) := by
  rw [arnoldToeplitzDeformation_def, Deformation.linear_apply]; rfl

/-- Both `J.arnoldToeplitzSubmodule` and `J.arnoldSubmodule` have dimension equal to
`Module.finrank ℂ (commutantSubmodule J.toMatrix)`. -/
theorem finrank_arnoldToeplitzSubmodule_eq_finrank_commutantSubmodule (J : JordanForm ℂ n) :
    Module.finrank ℂ J.arnoldToeplitzSubmodule = Module.finrank ℂ J.arnoldSubmodule ∧
      Module.finrank ℂ J.arnoldSubmodule = Module.finrank ℂ (commutantSubmodule J.toMatrix) := by
  refine ⟨J.finrank_arnoldToeplitzSubmodule, ?_⟩
  rw [commutantSubmodule_eq_ker_rightCommutator]
  exact J.finrank_arnoldSubmodule_eq_finrank_ker_rightCommutator

/-- **Toeplitz miniversal deformation theorem.** Over `ℂ`, `arnoldToeplitzDeformation J` is
miniversal. -/
theorem isMiniversal_arnoldToeplitzDeformation (J : JordanForm ℂ n) :
    (arnoldToeplitzDeformation J).IsMiniversal :=
  isMiniversal_linear_submodule J.toMatrix J.arnoldToeplitzSubmodule J.arnoldToeplitzParamEquiv
    (isCompl_orbitTangentSpace_arnoldToeplitzSubmodule J)

/-- **Holomorphic similarity reduction to the lower-Toeplitz normal form.** Near `E = 0`,
`J.toMatrix + E` reduces via analytic invertible `S E` (`S 0 = 1`) to `J.toMatrix + D E` with
`D E ∈ J.arnoldToeplitzSubmodule`, `D 0 = 0`, and analytic diagonal coordinates vanishing at `0`.
-/
theorem exists_analytic_arnoldToeplitzReduction (J : JordanForm ℂ n) :
    ∃ (S D : Matrix (Fin n) (Fin n) ℂ → Matrix (Fin n) (Fin n) ℂ)
      (hD : ∀ E, D E ∈ J.arnoldToeplitzSubmodule),
      AnalyticAt ℂ S 0 ∧ S 0 = 1 ∧ AnalyticAt ℂ D 0 ∧ D 0 = 0 ∧
      (∀ i : Fin (Module.finrank ℂ J.arnoldToeplitzSubmodule),
        AnalyticAt ℂ (fun E ↦ J.arnoldToeplitzParamEquiv.symm ⟨D E, hD E⟩ i) 0 ∧
          J.arnoldToeplitzParamEquiv.symm ⟨D 0, hD 0⟩ i = 0) ∧
      ∀ᶠ E in 𝓝 (0 : Matrix (Fin n) (Fin n) ℂ),
        IsUnit (S E) ∧ (S E)⁻¹ * (J.toMatrix + E) * S E = J.toMatrix + D E :=
  exists_analytic_submodule_reduction J.toMatrix J.arnoldToeplitzSubmodule
    J.arnoldToeplitzParamEquiv
    (arnoldToeplitzDeformation_def J ▸ (isMiniversal_arnoldToeplitzDeformation J).isVersal)

end ArnoldAndToeplitzMiniversal

/-! ### 3. Illustrative Examples: 8×8 Multi-Block JCF and Explicit 2×2 / 3×3 Reductions -/

section Example25

/-- Canonical `8 × 8` Jordan form `J_3(lam) ⊕ J_2(lam) ⊕ J_1(lam) ⊕ J_2(mu)` for `lam ≠ mu`. -/
@[expose]
def example25JordanForm (lam mu : ℂ) (hne : lam ≠ mu) : JordanForm ℂ 8 where
  r := 2
  eigenval := ![lam, mu]
  injective_eigenval i j hij := by
    fin_cases i <;> fin_cases j
    · rfl
    · exact False.elim (hne (by simpa using hij))
    · exact False.elim (hne.symm (by simpa using hij))
    · rfl
  numBlocks := ![3, 1]
  numBlocks_pos i := by fin_cases i <;> decide
  blockSize := Fin.cases (motive := fun i : Fin 2 ↦ Fin (![3, 1] i) → ℕ)
    ![3, 2, 1] (Fin.cases ![2] fun i ↦ Fin.elim0 i)
  blockSize_pos i j := by fin_cases i <;> fin_cases j <;> decide
  antitone_blockSize i a b hab := by
    fin_cases i <;> fin_cases a <;> fin_cases b
    all_goals first | exact le_rfl | decide | exact absurd hab (by decide)
  sum_blockSize := by decide

/-- The Arnold sparse deformation space of `example25JordanForm lam mu hne` has `16` parameters. -/
theorem finrank_arnoldSubmodule_example25JordanForm {lam mu : ℂ} (hne : lam ≠ mu) :
    Module.finrank ℂ (example25JordanForm lam mu hne).arnoldSubmodule = 16 := by
  rw [JordanForm.finrank_arnoldSubmodule]
  change (∑ i : Fin 2, ∑ p : Fin (![3, 1] i), ∑ q : Fin (![3, 1] i),
    min (Fin.cases (motive := fun i : Fin 2 ↦ Fin (![3, 1] i) → ℕ)
      ![3, 2, 1] (Fin.cases ![2] fun i ↦ Fin.elim0 i) i p)
      (Fin.cases (motive := fun i : Fin 2 ↦ Fin (![3, 1] i) → ℕ)
      ![3, 2, 1] (Fin.cases ![2] fun i ↦ Fin.elim0 i) i q)) = 16
  decide

/-- The lower-Toeplitz deformation space of `example25JordanForm lam mu hne` has `16` parameters.
-/
theorem finrank_arnoldToeplitzSubmodule_example25JordanForm {lam mu : ℂ} (hne : lam ≠ mu) :
    Module.finrank ℂ (example25JordanForm lam mu hne).arnoldToeplitzSubmodule = 16 := by
  rw [JordanForm.finrank_arnoldToeplitzSubmodule, finrank_arnoldSubmodule_example25JordanForm]

/-- `arnoldDeformation` on `example25JordanForm lam mu hne` is miniversal. -/
theorem isMiniversal_arnoldDeformation_example25JordanForm {lam mu : ℂ} (hne : lam ≠ mu) :
    (arnoldDeformation (example25JordanForm lam mu hne)).IsMiniversal :=
  isMiniversal_arnoldDeformation (example25JordanForm lam mu hne)

/-- `arnoldToeplitzDeformation` on `example25JordanForm lam mu hne` is miniversal. -/
theorem isMiniversal_arnoldToeplitzDeformation_example25JordanForm {lam mu : ℂ} (hne : lam ≠ mu) :
    (arnoldToeplitzDeformation (example25JordanForm lam mu hne)).IsMiniversal :=
  isMiniversal_arnoldToeplitzDeformation (example25JordanForm lam mu hne)

end Example25

section Example26

/-- Explicit holomorphic transformation `[1, 0; -E 0 0 / (1 + E 0 1), 1 / (1 + E 0 1)]` reducing
`upperJordanBlock 2 0 + E` to bottom-row Arnold normal form. -/
def example26Transform (E : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![-E 0 0 / (1 + E 0 1), 1 / (1 + E 0 1)]]

/-- Definitional expansion of `example26Transform`. -/
theorem example26Transform_def (E : Matrix (Fin 2) (Fin 2) ℂ) :
    example26Transform E = Matrix.of ![![1, 0], ![-E 0 0 / (1 + E 0 1), 1 / (1 + E 0 1)]] := by
  rfl

@[simp, grind =] theorem example26Transform_apply (E : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    example26Transform E i j =
      (![![1, 0], ![-E 0 0 / (1 + E 0 1), 1 / (1 + E 0 1)]] : Fin 2 → Fin 2 → ℂ) i j := by rfl

@[simp] theorem example26Transform_zero : example26Transform 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- `example26Transform` is complex-analytic at `0 : Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem analyticAt_example26Transform : AnalyticAt ℂ example26Transform 0 := by
  rw [analyticAt_matrix_iff]
  have hden : AnalyticAt ℂ (fun E : Matrix (Fin 2) (Fin 2) ℂ ↦ 1 + E 0 1) 0 :=
    analyticAt_const.add (analyticAt_entry 0 1 0)
  have hden0 : (1 : ℂ) + (0 : Matrix (Fin 2) (Fin 2) ℂ) 0 1 ≠ 0 := by simp
  intro i j; fin_cases i <;> fin_cases j <;> simp only [example26Transform_apply]
  · exact analyticAt_const
  · exact analyticAt_const
  · exact (analyticAt_entry 0 0 0).neg.div hden hden0
  · exact analyticAt_const.div hden hden0

/-- Bottom-row `2 × 2` Arnold deformation matrix `[0, 0; E 1 0 * (1 + E 0 1) - E 0 0 * E 1 1,
E 0 0 + E 1 1]` for `upperJordanBlock 2 0 + E`. -/
def example26DeformationMatrix (E : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![0, 0], ![E 1 0 * (1 + E 0 1) - E 0 0 * E 1 1, E 0 0 + E 1 1]]

/-- Definitional expansion of `example26DeformationMatrix`. -/
theorem example26DeformationMatrix_def (E : Matrix (Fin 2) (Fin 2) ℂ) :
    example26DeformationMatrix E =
      Matrix.of ![![0, 0], ![E 1 0 * (1 + E 0 1) - E 0 0 * E 1 1, E 0 0 + E 1 1]] := by rfl

@[simp, grind =] theorem example26DeformationMatrix_apply (E : Matrix (Fin 2) (Fin 2) ℂ)
    (i j : Fin 2) :
    example26DeformationMatrix E i j =
      (![![0, 0], ![E 1 0 * (1 + E 0 1) - E 0 0 * E 1 1, E 0 0 + E 1 1]] :
        Fin 2 → Fin 2 → ℂ) i j := by rfl

/-- `example26DeformationMatrix E` belongs to `zeroDownSubmodule ℂ 2 2`. -/
theorem example26DeformationMatrix_mem_zeroDownSubmodule (E : Matrix (Fin 2) (Fin 2) ℂ) :
    example26DeformationMatrix E ∈ zeroDownSubmodule ℂ 2 2 := by
  rw [mem_zeroDownSubmodule_iff]; intro a b ha; fin_cases a <;> fin_cases b <;> simp at ha ⊢

/-- Bottom-row entries of `example26DeformationMatrix E` equal `-(upperJordanBlock 2 0 + E).det`
and `(upperJordanBlock 2 0 + E).trace`. -/
theorem example26DeformationMatrix_entries_eq_det_trace (E : Matrix (Fin 2) (Fin 2) ℂ) :
    example26DeformationMatrix E 1 0 = E 1 0 * (1 + E 0 1) - E 0 0 * E 1 1 ∧
      E 1 0 * (1 + E 0 1) - E 0 0 * E 1 1 = -(upperJordanBlock 2 0 + E).det ∧
      example26DeformationMatrix E 1 1 = E 0 0 + E 1 1 ∧
      E 0 0 + E 1 1 = (upperJordanBlock 2 0 + E).trace := by
  refine ⟨rfl, ?_, rfl, ?_⟩
  · rw [Matrix.det_fin_two]; simp [TauCeti.superdiagonalShift_apply]; ring
  · simp [Matrix.trace, Fin.sum_univ_two, TauCeti.superdiagonalShift_apply]

/-- `1 + E 0 1 ≠ 0` holds on a neighborhood of `0` in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem eventually_one_add_apply_ne_zero :
    ∀ᶠ E : Matrix (Fin 2) (Fin 2) ℂ in 𝓝 0, 1 + E 0 1 ≠ 0 :=
  (continuous_const.add (projEntryCLM 0 1).continuous).continuousAt.eventually_ne (by simp)

/-- Whenever `1 + E 0 1 ≠ 0`, `example26Transform E` is invertible with explicit inverse
`Matrix.of ![![1, 0], ![E 0 0, 1 + E 0 1]]`. -/
theorem isUnit_and_inv_example26Transform {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : 1 + E 0 1 ≠ 0) :
    IsUnit (example26Transform E) ∧
      (example26Transform E)⁻¹ = Matrix.of ![![1, 0], ![E 0 0, 1 + E 0 1]] := by
  refine isUnit_and_inv_of_mul_eq_one ?_ ?_
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hE]; field_simp; ring
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [hE]; field_simp; ring

/-- Whenever `1 + E 0 1 ≠ 0`, `example26Transform E` is a unit in `Matrix (Fin 2) (Fin 2) ℂ`. -/
theorem isUnit_example26Transform {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : 1 + E 0 1 ≠ 0) :
    IsUnit (example26Transform E) := (isUnit_and_inv_example26Transform hE).1

/-- Explicit inverse `(example26Transform E)⁻¹ = Matrix.of ![![1, 0], ![E 0 0, 1 + E 0 1]]`. -/
theorem inv_example26Transform {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : 1 + E 0 1 ≠ 0) :
    (example26Transform E)⁻¹ = Matrix.of ![![1, 0], ![E 0 0, 1 + E 0 1]] :=
  (isUnit_and_inv_example26Transform hE).2

/-- Explicit similarity reduction of `upperJordanBlock 2 0 + E` via `example26Transform E` whenever
`1 + E 0 1 ≠ 0`. -/
theorem conj_example26Transform {E : Matrix (Fin 2) (Fin 2) ℂ} (hE : 1 + E 0 1 ≠ 0) :
    (example26Transform E)⁻¹ * (upperJordanBlock 2 0 + E) * example26Transform E =
      upperJordanBlock 2 0 + example26DeformationMatrix E := by
  rw [inv_example26Transform hE]
  ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [TauCeti.superdiagonalShift_apply] <;> field_simp <;>
    ring

/-- Complete `2 × 2` miniversal reduction: `example26Transform` is analytic at `0` with
`example26Transform 0 = 1`, `1 + E 0 1 ≠ 0` holds near `0`, and whenever `1 + E 0 1 ≠ 0`,
conjugation yields `upperJordanBlock 2 0 + example26DeformationMatrix E` with bottom row
`[-(upperJordanBlock 2 0 + E).det, (upperJordanBlock 2 0 + E).trace]`. -/
theorem example26_reduction :
    AnalyticAt ℂ example26Transform 0 ∧ example26Transform 0 = 1 ∧
      (∀ᶠ E : Matrix (Fin 2) (Fin 2) ℂ in 𝓝 0, 1 + E 0 1 ≠ 0) ∧
      ∀ E : Matrix (Fin 2) (Fin 2) ℂ, 1 + E 0 1 ≠ 0 →
        IsUnit (example26Transform E) ∧
          (example26Transform E)⁻¹ = Matrix.of ![![1, 0], ![E 0 0, 1 + E 0 1]] ∧
          example26DeformationMatrix E ∈ zeroDownSubmodule ℂ 2 2 ∧
          (example26Transform E)⁻¹ * (upperJordanBlock 2 0 + E) * example26Transform E =
            upperJordanBlock 2 0 + example26DeformationMatrix E ∧
          example26DeformationMatrix E 1 0 = -(upperJordanBlock 2 0 + E).det ∧
          example26DeformationMatrix E 1 1 = (upperJordanBlock 2 0 + E).trace := by
  refine ⟨analyticAt_example26Transform, example26Transform_zero,
    eventually_one_add_apply_ne_zero, fun E hE ↦ ?_⟩
  obtain ⟨h10, hdet, h11, htr⟩ := example26DeformationMatrix_entries_eq_det_trace E
  exact ⟨isUnit_example26Transform hE, inv_example26Transform hE,
    example26DeformationMatrix_mem_zeroDownSubmodule E, conj_example26Transform hE,
    h10.trans hdet, h11.trans htr⟩

end Example26

section Example27

/-- First-step transformation `S1` normalizing row `0` of `AE = upperJordanBlock 3 0 + E` to
`![0, 1, 0]`. -/
def example27Step1Transform (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let AE := upperJordanBlock 3 (0 : ℂ) + E
  Matrix.of ![![1, 0, 0], ![-AE 0 0 / AE 0 1, 1 / AE 0 1, -AE 0 2 / AE 0 1], ![0, 0, 1]]

/-- Definitional expansion of `example27Step1Transform`. -/
theorem example27Step1Transform_def (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27Step1Transform E =
      let AE := upperJordanBlock 3 (0 : ℂ) + E
      Matrix.of ![![1, 0, 0], ![-AE 0 0 / AE 0 1, 1 / AE 0 1, -AE 0 2 / AE 0 1], ![0, 0, 1]] := by
  rfl

/-- Intermediate matrix `A1 = S1⁻¹ * (upperJordanBlock 3 0 + E) * S1`. -/
def example27Step1Matrix (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (example27Step1Transform E)⁻¹ * (upperJordanBlock 3 (0 : ℂ) + E) * example27Step1Transform E

/-- Definitional expansion of `example27Step1Matrix`. -/
theorem example27Step1Matrix_def (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27Step1Matrix E =
      (example27Step1Transform E)⁻¹ * (upperJordanBlock 3 (0 : ℂ) + E) *
        example27Step1Transform E := by rfl

/-- Second-step transformation `S2` normalizing row `1` of `A1 = example27Step1Matrix E` to
`![0, 0, 1]` while preserving row `0`. -/
def example27Step2Transform (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let A1 := example27Step1Matrix E
  Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-A1 1 0 / A1 1 2, -A1 1 1 / A1 1 2, 1 / A1 1 2]]

/-- Definitional expansion of `example27Step2Transform`. -/
theorem example27Step2Transform_def (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27Step2Transform E =
      let A1 := example27Step1Matrix E
      Matrix.of ![![1, 0, 0], ![0, 1, 0], ![-A1 1 0 / A1 1 2, -A1 1 1 / A1 1 2, 1 / A1 1 2]] := by
  rfl

/-- Composite transformation `S = S1 * S2` reducing `upperJordanBlock 3 0 + E` to companion form.
-/
def example27Transform (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  example27Step1Transform E * example27Step2Transform E

/-- Definitional expansion of `example27Transform`. -/
theorem example27Transform_def (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27Transform E = example27Step1Transform E * example27Step2Transform E := by rfl

@[simp] theorem example27Step1Transform_zero : example27Step1Transform 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [example27Step1Transform_def, TauCeti.superdiagonalShift_apply]

@[simp] theorem example27Step1Matrix_zero :
    example27Step1Matrix 0 = upperJordanBlock 3 (0 : ℂ) := by
  rw [example27Step1Matrix_def, example27Step1Transform_zero, inv_one, one_mul, mul_one, add_zero]

@[simp] theorem example27Step2Transform_zero : example27Step2Transform 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [example27Step2Transform_def]

@[simp] theorem example27Transform_zero : example27Transform 0 = 1 := by
  rw [example27Transform_def, example27Step1Transform_zero, example27Step2Transform_zero, mul_one]

private lemma analyticAt_example27Step1Transform : AnalyticAt ℂ example27Step1Transform 0 := by
  rw [analyticAt_matrix_iff]
  let AE : Matrix (Fin 3) (Fin 3) ℂ → Matrix (Fin 3) (Fin 3) ℂ :=
    fun E ↦ upperJordanBlock 3 (0 : ℂ) + E
  have hAE_an : AnalyticAt ℂ AE 0 := analyticAt_const.add analyticAt_id
  have h01 : AnalyticAt ℂ (fun E ↦ AE E 0 1) 0 := analyticAt_matrix_iff.mp hAE_an 0 1
  have h01_ne : AE 0 0 1 ≠ 0 := by simp [AE, TauCeti.superdiagonalShift_apply]
  intro i j; fin_cases i <;> fin_cases j <;>
    simp only [example27Step1Transform_def, Matrix.of_apply]
  all_goals first
    | exact analyticAt_const | exact analyticAt_const.div h01 h01_ne
    | exact (analyticAt_matrix_iff.mp hAE_an 0 0).neg.div h01 h01_ne
    | exact (analyticAt_matrix_iff.mp hAE_an 0 2).neg.div h01 h01_ne

private lemma analyticAt_example27Step1Matrix : AnalyticAt ℂ example27Step1Matrix 0 :=
  analyticAt_matrix_mul'
    (analyticAt_matrix_mul'
      (analyticAt_matrix_inv' analyticAt_example27Step1Transform (by simp))
      (analyticAt_const.add analyticAt_id))
    analyticAt_example27Step1Transform

private lemma analyticAt_example27Step2Transform : AnalyticAt ℂ example27Step2Transform 0 := by
  rw [analyticAt_matrix_iff]
  have hA1 := analyticAt_example27Step1Matrix
  have h12 : AnalyticAt ℂ (fun E ↦ example27Step1Matrix E 1 2) 0 :=
    analyticAt_matrix_iff.mp hA1 1 2
  have h12_ne : example27Step1Matrix 0 1 2 ≠ 0 := by simp
  intro i j; fin_cases i <;> fin_cases j <;>
    simp only [example27Step2Transform_def, Matrix.of_apply]
  all_goals first
    | exact analyticAt_const | exact analyticAt_const.div h12 h12_ne
    | exact (analyticAt_matrix_iff.mp hA1 1 0).neg.div h12 h12_ne
    | exact (analyticAt_matrix_iff.mp hA1 1 1).neg.div h12 h12_ne

/-- `example27Transform` is complex-analytic at `0 : Matrix (Fin 3) (Fin 3) ℂ`. -/
theorem analyticAt_example27Transform : AnalyticAt ℂ example27Transform 0 :=
  analyticAt_matrix_mul' analyticAt_example27Step1Transform analyticAt_example27Step2Transform

/-- Both pivot denominators `(upperJordanBlock 3 0 + E) 0 1` and `example27Step1Matrix E 1 2`
are nonzero for all `E` in a neighborhood of `0`. -/
theorem eventually_example27_pivots_ne_zero :
    ∀ᶠ E : Matrix (Fin 3) (Fin 3) ℂ in 𝓝 0,
      (upperJordanBlock 3 (0 : ℂ) + E) 0 1 ≠ 0 ∧ example27Step1Matrix E 1 2 ≠ 0 :=
  ((analyticAt_matrix_iff.mp (analyticAt_const.add analyticAt_id) 0 1).continuousAt.eventually_ne
    (by simp [TauCeti.superdiagonalShift_apply])).and
    ((analyticAt_matrix_iff.mp analyticAt_example27Step1Matrix 1 2).continuousAt.eventually_ne
      (by simp))

/-- Explicit `3 × 3` bottom-row Arnold deformation matrix `D(E)` of `upperJordanBlock 3 0 + E`,
whose third row gives the exact symbolic polynomial expressions in `E` and negated coefficients of
the characteristic polynomial of `upperJordanBlock 3 0 + E`. -/
def example27DeformationMatrix (E : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 0, 0], ![0, 0, 0],
    ![E 2 0 - E 0 0 * E 2 1 + E 0 1 * E 2 0 - E 1 0 * E 2 2 + E 1 2 * E 2 0 +
        E 0 0 * E 1 1 * E 2 2 - E 0 0 * E 1 2 * E 2 1 - E 0 1 * E 1 0 * E 2 2 +
        E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1 - E 0 2 * E 1 1 * E 2 0,
      E 1 0 + E 2 1 - E 0 0 * E 1 1 + E 0 1 * E 1 0 - E 0 0 * E 2 2 + E 0 2 * E 2 0 -
        E 1 1 * E 2 2 + E 1 2 * E 2 1,
      E 0 0 + E 1 1 + E 2 2]]

/-- Definitional expansion of `example27DeformationMatrix`. -/
theorem example27DeformationMatrix_def (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27DeformationMatrix E =
      Matrix.of ![![0, 0, 0], ![0, 0, 0],
        ![E 2 0 - E 0 0 * E 2 1 + E 0 1 * E 2 0 - E 1 0 * E 2 2 + E 1 2 * E 2 0 +
            E 0 0 * E 1 1 * E 2 2 - E 0 0 * E 1 2 * E 2 1 - E 0 1 * E 1 0 * E 2 2 +
            E 0 1 * E 1 2 * E 2 0 + E 0 2 * E 1 0 * E 2 1 - E 0 2 * E 1 1 * E 2 0,
          E 1 0 + E 2 1 - E 0 0 * E 1 1 + E 0 1 * E 1 0 - E 0 0 * E 2 2 + E 0 2 * E 2 0 -
            E 1 1 * E 2 2 + E 1 2 * E 2 1,
          E 0 0 + E 1 1 + E 2 2]] := by rfl

/-- `example27DeformationMatrix E` belongs to `zeroDownSubmodule ℂ 3 3`. -/
theorem example27DeformationMatrix_mem_zeroDownSubmodule (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27DeformationMatrix E ∈ zeroDownSubmodule ℂ 3 3 := by
  rw [mem_zeroDownSubmodule_iff]
  intro a b ha; fin_cases a <;> fin_cases b <;> simp [example27DeformationMatrix_def] at ha ⊢

private lemma neg_coeff_monic_cubic (c0 c1 c2 : ℂ) :
    -(X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0).coeff 0 = c0 ∧
      -(X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0).coeff 1 = c1 ∧
      -(X ^ 3 - C c2 * X ^ 2 - C c1 * X - C c0).coeff 2 = c2 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp

/-- Bottom-row entries of `example27DeformationMatrix E` equal the negated characteristic polynomial
coefficients of `AE = upperJordanBlock 3 0 + E`, with `(2, 0)` equal to `AE.det` and `(2, 2)` equal
to `AE.trace`. -/
theorem example27DeformationMatrix_eq_neg_charpoly_coeff (E : Matrix (Fin 3) (Fin 3) ℂ) :
    example27DeformationMatrix E 2 0 = -(upperJordanBlock 3 (0 : ℂ) + E).charpoly.coeff 0 ∧
      -(upperJordanBlock 3 (0 : ℂ) + E).charpoly.coeff 0 = (upperJordanBlock 3 (0 : ℂ) + E).det ∧
      example27DeformationMatrix E 2 1 = -(upperJordanBlock 3 (0 : ℂ) + E).charpoly.coeff 1 ∧
      example27DeformationMatrix E 2 2 = -(upperJordanBlock 3 (0 : ℂ) + E).charpoly.coeff 2 ∧
      -(upperJordanBlock 3 (0 : ℂ) + E).charpoly.coeff 2 =
        (upperJordanBlock 3 (0 : ℂ) + E).trace := by
  set AE := upperJordanBlock 3 (0 : ℂ) + E
  have hcp : AE.charpoly =
      X ^ 3 - C (example27DeformationMatrix E 2 2) * X ^ 2 -
        C (example27DeformationMatrix E 2 1) * X - C (example27DeformationMatrix E 2 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_three]
    simp only [Matrix.charmatrix, AE, Matrix.sub_apply, example27DeformationMatrix_def,
      Matrix.of_apply, Matrix.cons_val_two, Fin.isValue]
    simp [Fin.ext_iff, map_add, map_sub, map_mul, TauCeti.superdiagonalShift_apply]; ring
  obtain ⟨hc0, hc1, hc2⟩ := neg_coeff_monic_cubic
    (example27DeformationMatrix E 2 0) (example27DeformationMatrix E 2 1)
    (example27DeformationMatrix E 2 2)
  rw [← hcp] at hc0 hc1 hc2
  refine ⟨hc0.symm, hc0.trans ?_, hc1.symm, hc2.symm, hc2.trans ?_⟩
  · rw [Matrix.det_fin_three]
    simp [AE, example27DeformationMatrix_def, TauCeti.superdiagonalShift_apply]; ring
  · simp [AE, example27DeformationMatrix_def, Matrix.trace, Fin.sum_univ_three,
      TauCeti.superdiagonalShift_apply]

private lemma step1_unit_and_inv {E : Matrix (Fin 3) (Fin 3) ℂ}
    (h01 : (upperJordanBlock 3 (0 : ℂ) + E) 0 1 ≠ 0) :
    IsUnit (example27Step1Transform E) ∧
      (example27Step1Transform E)⁻¹ = Matrix.of ![![1, 0, 0],
        ![(upperJordanBlock 3 (0 : ℂ) + E) 0 0, (upperJordanBlock 3 (0 : ℂ) + E) 0 1,
          (upperJordanBlock 3 (0 : ℂ) + E) 0 2], ![0, 0, 1]] := by
  rw [example27Step1Transform_def]; set AE := upperJordanBlock 3 (0 : ℂ) + E; dsimp only
  refine isUnit_and_inv_of_mul_eq_one ?_ ?_
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

private lemma step2_unit_and_inv {E : Matrix (Fin 3) (Fin 3) ℂ}
    (h12 : example27Step1Matrix E 1 2 ≠ 0) :
    IsUnit (example27Step2Transform E) ∧
      (example27Step2Transform E)⁻¹ = Matrix.of ![![1, 0, 0], ![0, 1, 0],
        ![example27Step1Matrix E 1 0, example27Step1Matrix E 1 1,
          example27Step1Matrix E 1 2]] := by
  rw [example27Step2Transform_def]; set A1 := example27Step1Matrix E; dsimp only
  refine isUnit_and_inv_of_mul_eq_one ?_ ?_
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring
  · ext i j; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp <;> field_simp <;> ring

/-- Whenever both pivot denominators are nonzero, `example27Transform E` is invertible. -/
theorem isUnit_example27Transform {E : Matrix (Fin 3) (Fin 3) ℂ}
    (h01 : (upperJordanBlock 3 (0 : ℂ) + E) 0 1 ≠ 0) (h12 : example27Step1Matrix E 1 2 ≠ 0) :
    IsUnit (example27Transform E) := by
  rw [example27Transform_def]
  exact (step1_unit_and_inv h01).1.mul (step2_unit_and_inv h12).1

private lemma charpoly_of_companion_top_two_rows (M : Matrix (Fin 3) (Fin 3) ℂ)
    (h00 : M 0 0 = 0) (h01 : M 0 1 = 1) (h02 : M 0 2 = 0)
    (h10 : M 1 0 = 0) (h11 : M 1 1 = 0) (h12 : M 1 2 = 1) :
    M.charpoly = X ^ 3 - C (M 2 2) * X ^ 2 - C (M 2 1) * X - C (M 2 0) := by
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp [Matrix.charmatrix, h00, h01, h02, h10, h11, h12]; ring

/-- Whenever `(upperJordanBlock 3 0 + E) 0 1 ≠ 0` and `example27Step1Matrix E 1 2 ≠ 0`, conjugating
`upperJordanBlock 3 0 + E` by `example27Transform E` agrees with the two-step reduction and equals
`upperJordanBlock 3 0 + example27DeformationMatrix E`. -/
theorem conj_example27Transform {E : Matrix (Fin 3) (Fin 3) ℂ}
    (h01 : (upperJordanBlock 3 (0 : ℂ) + E) 0 1 ≠ 0) (h12 : example27Step1Matrix E 1 2 ≠ 0) :
    (example27Transform E)⁻¹ * (upperJordanBlock 3 (0 : ℂ) + E) * example27Transform E =
      (example27Step2Transform E)⁻¹ * example27Step1Matrix E * example27Step2Transform E ∧
    (example27Transform E)⁻¹ * (upperJordanBlock 3 (0 : ℂ) + E) * example27Transform E =
      upperJordanBlock 3 (0 : ℂ) + example27DeformationMatrix E := by
  obtain ⟨_, hinv1⟩ := step1_unit_and_inv h01
  obtain ⟨_, hinv2⟩ := step2_unit_and_inv h12
  set AE := upperJordanBlock 3 (0 : ℂ) + E; set S1 := example27Step1Transform E
  set A1 := example27Step1Matrix E; set S2 := example27Step2Transform E
  set S := example27Transform E; set AD := S⁻¹ * AE * S
  have hstep : AD = S2⁻¹ * A1 * S2 := by
    change (S1 * S2)⁻¹ * AE * (S1 * S2) = S2⁻¹ * (S1⁻¹ * AE * S1) * S2
    rw [Matrix.mul_inv_rev]; simp only [Matrix.mul_assoc]
  refine ⟨hstep, ?_⟩
  have hS1_eq : S1 = Matrix.of ![![1, 0, 0],
      ![-AE 0 0 / AE 0 1, 1 / AE 0 1, -AE 0 2 / AE 0 1], ![0, 0, 1]] := by
    rw [show S1 = example27Step1Transform E from rfl, example27Step1Transform_def]
  have hS2_eq : S2 = Matrix.of ![![1, 0, 0], ![0, 1, 0],
      ![-A1 1 0 / A1 1 2, -A1 1 1 / A1 1 2, 1 / A1 1 2]] := by
    rw [show S2 = example27Step2Transform E from rfl, example27Step2Transform_def]
  have hA1_row0 (j : Fin 3) : A1 0 j = (![0, 1, 0] : Fin 3 → ℂ) j := by
    change (S1⁻¹ * AE * S1) 0 j = _; rw [hinv1, hS1_eq]
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp <;> field_simp <;> ring
  have hAD_row0 (j : Fin 3) : AD 0 j = (![0, 1, 0] : Fin 3 → ℂ) j := by
    rw [hstep, hinv2, hS2_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    have h00 : A1 0 0 = 0 := hA1_row0 0; have h01' : A1 0 1 = 1 := hA1_row0 1
    have h02 : A1 0 2 = 0 := hA1_row0 2; fin_cases j <;> simp [h00, h01', h02]
  have hAD_row1 (j : Fin 3) : AD 1 j = (![0, 0, 1] : Fin 3 → ℂ) j := by
    rw [hstep, hinv2, hS2_eq]; simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;> simp <;> field_simp <;> ring
  have hAD_cp : AD.charpoly = AE.charpoly := by
    have hdetS : IsUnit S.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_example27Transform h01 h12)
    calc
      (S⁻¹ * AE * S).charpoly = (S * (S⁻¹ * AE)).charpoly := Matrix.charpoly_mul_comm _ _
      _ = ((S * S⁻¹) * AE).charpoly := by rw [Matrix.mul_assoc]
      _ = AE.charpoly := by rw [Matrix.mul_nonsing_inv _ hdetS, one_mul]
  have hAD_comp := charpoly_of_companion_top_two_rows AD
    (hAD_row0 0) (hAD_row0 1) (hAD_row0 2) (hAD_row1 0) (hAD_row1 1) (hAD_row1 2)
  obtain ⟨hc0, hc1, hc2⟩ := neg_coeff_monic_cubic (AD 2 0) (AD 2 1) (AD 2 2)
  rw [← hAD_comp, hAD_cp] at hc0 hc1 hc2
  obtain ⟨hD20, _, hD21, hD22, _⟩ := example27DeformationMatrix_eq_neg_charpoly_coeff E
  ext i j; fin_cases i
  · have h := hAD_row0 j
    fin_cases j <;> simpa [example27DeformationMatrix_def, TauCeti.superdiagonalShift_apply] using h
  · have h := hAD_row1 j
    fin_cases j <;> simpa [example27DeformationMatrix_def, TauCeti.superdiagonalShift_apply] using h
  · fin_cases j
    · simpa [TauCeti.superdiagonalShift_apply] using hc0.symm.trans hD20.symm
    · simpa [TauCeti.superdiagonalShift_apply] using hc1.symm.trans hD21.symm
    · simpa [TauCeti.superdiagonalShift_apply] using hc2.symm.trans hD22.symm

/-- Complete `3 × 3` two-step symbolic reduction: `example27Transform` is analytic at `0` with
`example27Transform 0 = 1`, both pivot denominators are nonzero near `0`, and whenever both pivots
are nonzero, `AD := (example27Transform E)⁻¹ * AE * example27Transform E` equals
`upperJordanBlock 3 0 + example27DeformationMatrix E` (`example27DeformationMatrix E ∈
zeroDownSubmodule ℂ 3 3`) with bottom row equal to the negated characteristic polynomial
coefficients of `AE := upperJordanBlock 3 0 + E` (`AD 2 0 = AE.det`, `AD 2 2 = AE.trace`). -/
theorem example27_reduction :
    AnalyticAt ℂ example27Transform 0 ∧ example27Transform 0 = 1 ∧
      (∀ᶠ E : Matrix (Fin 3) (Fin 3) ℂ in 𝓝 0,
        (upperJordanBlock 3 (0 : ℂ) + E) 0 1 ≠ 0 ∧ example27Step1Matrix E 1 2 ≠ 0) ∧
      ∀ E : Matrix (Fin 3) (Fin 3) ℂ,
        (upperJordanBlock 3 (0 : ℂ) + E) 0 1 ≠ 0 → example27Step1Matrix E 1 2 ≠ 0 →
        let AE := upperJordanBlock 3 (0 : ℂ) + E
        let AD := (example27Transform E)⁻¹ * AE * example27Transform E
        IsUnit (example27Transform E) ∧
          example27DeformationMatrix E ∈ zeroDownSubmodule ℂ 3 3 ∧
          AD = upperJordanBlock 3 (0 : ℂ) + example27DeformationMatrix E ∧
          AD 2 0 = -AE.charpoly.coeff 0 ∧ -AE.charpoly.coeff 0 = AE.det ∧
          AD 2 1 = -AE.charpoly.coeff 1 ∧
          AD 2 2 = -AE.charpoly.coeff 2 ∧ -AE.charpoly.coeff 2 = AE.trace := by
  refine ⟨analyticAt_example27Transform, example27Transform_zero,
    eventually_example27_pivots_ne_zero, fun E h01 h12 ↦ ?_⟩
  obtain ⟨_, hconj⟩ := conj_example27Transform h01 h12
  obtain ⟨h20, hdet, h21, h22, htr⟩ := example27DeformationMatrix_eq_neg_charpoly_coeff E
  refine ⟨isUnit_example27Transform h01 h12,
    example27DeformationMatrix_mem_zeroDownSubmodule E, hconj, ?_, hdet, ?_, ?_, htr⟩
  · rw [hconj]; simpa [TauCeti.superdiagonalShift_apply] using h20
  · rw [hconj]; simpa [TauCeti.superdiagonalShift_apply] using h21
  · rw [hconj]; simpa [TauCeti.superdiagonalShift_apply] using h22

end Example27

end Papers.arxiv_2312_14910
