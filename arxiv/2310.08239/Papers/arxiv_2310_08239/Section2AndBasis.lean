/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cleonice F. Bracciali, Glalco S. Costa,
   Teresa E. Pérez, "Centrosymmetric and reverse matrices in bivariate orthogonal polynomials",
   arXiv:2310.08239, https://arxiv.org/abs/2310.08239, DOI:
   https://doi.org/10.1016/j.laa.2024.03.037. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.ReverseMatrix
public import PaperLib.LinearAlgebra.Matrix.CentrosymmetricSpectral
public import Papers.arxiv_2310_08239.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Reverse and Centrosymmetric Matrices, Canonical Basis Expansions, and Three-Term Relations

This module formalizes the paper-level results on reverse and centrosymmetric matrices together
with canonical monomial expansions, reflexive change-of-basis criteria, orthogonal polynomial
system (OPS) spanning and uniqueness properties, monic and orthonormal three-term relations, and
central symmetry characterizations for bivariate orthogonal polynomials under standard Lean axioms.

## Main declarations

* `example_reverse_two_by_three`, `lemma_permut_reverse`, `prop_det_reverse`,
  `prop_reverse_transpose`, `prop_reverse_mul_transpose`, `prop_reverse_submatrix`,
  `prop_reverse_adjugate`, `prop_properties_reverse`: mutual reverse examples, swap factorization,
  determinant equality, and algebraic operations on reverse matrices.
* `example_centrosymmetric_ABC`, `prop_centrosymmetric_ops`, `cor_centrosymmetric_right_factor`:
  centrosymmetric examples, closure properties, and left cancellation.
* `prop_scpd_weaver_eigenbasis`, `prop_scpd_weaver_diag`, `prop_scpd_simple_eigenspace`,
  `erratum_prop_scpd_counterexample_fin_two`, `erratum_prop_scpd_counterexample_fin_three`:
  Weaver's parity-adapted eigenbasis, simple-eigenspace parity, and repeated-eigenvalue errata.
* `prop_blockDiag_centrosymmetric_iff`, `prop_blockDiagMul_centrosymmetric_iff`,
  `prop_reverse_add_centrosymmetric`, `prop_reverse_sub_skewCentrosymmetric`,
  `prop_reverse_sub_centrosymmetric_iff_eq`, `erratum_prop_junType2_sub_counterexample`:
  block-diagonal centrosymmetry criteria and sum/difference parity of mutual reverse matrices.
* `finrank_restrictTotalDegree_fin_two`, `coeffMatrixOfPolyVec`, `polyVec_eq_sum_canonicalBasisVec`,
  `isMonicBivPoly_vec_iff_coeffMatrix`, `isReflexivePolyVec_mulVec_iff`,
  `prop_change_of_basis_reflexive`: canonical basis expansions and reflexive change of basis.
* `IsOPS.linearIndependent_le`, `IsOPS.span_eq_restrictTotalDegree`,
  `IsOPS.ortho_of_totalDegree_lt`, `IsOPS.isUnit_det_leadingMatrix`,
  `IsOPS.linearIndependent_curr_prev`, `IsOPS.eq_leading_mulVec_mops`, `IsMOPS.unique`,
  `IsMOPS.eq_of_monic_ortho_lt`: OPS spanning, lower-degree orthogonality, and MOPS uniqueness.
* `IsMOPS.exists_M3TR`, `IsMOPS.unique_M3TR`, `IsMOPS.m3tr_eq_explicit`, `IsMOPS.orthonormalSystem`,
  `IsMOPS.isOrthonormalPS_orthonormalSystem`, `IsMOPS.orthonormalSystem_satisfiesO3TR`,
  `IsOrthonormalPS.unique_O3TR`, `IsMOPS.coeff_eq_zero_of_odd_add_degree`,
  `isCentrallySymmetricFunctional_iff_M3TR_C_eq_zero`: monic/orthonormal three-term relations and
  central symmetry equivalence.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2310.08239`), Sections 1–3:
* Section 1 (lines 93–140): `finrank_restrictTotalDegree_fin_two`,
  `isCentrallySymmetricFunctional_iff_M3TR_C_eq_zero`.
* Section 2 (lines 170–411): `example_reverse_two_by_three` through
  `erratum_prop_junType2_sub_counterexample`.
* Section 3 (lines 415–578): `coeffMatrixOfPolyVec` through `IsOrthonormalPS.unique_O3TR`.

## Formalization Notes

* Proposition `\label{Prop_SCPD}` (`main.tex` lines 366–368): repeated eigenvalues admit
  mixed-parity eigenvectors (`erratum_prop_scpd_counterexample_fin_two`,
  `erratum_prop_scpd_counterexample_fin_three`); parity holds on simple eigenspaces
  (`prop_scpd_simple_eigenspace`) and for an orthonormal eigenbasis (`prop_scpd_weaver_eigenbasis`).
* Proposition `\label{prop_junType2}` item 2 (`main.tex` line 388): for `T₁ ⇋ T₂`, `T₁ - T₂` is
  skew-centrosymmetric (`prop_reverse_sub_skewCentrosymmetric`) and centrosymmetric iff `T₁ = T₂`
  (`prop_reverse_sub_centrosymmetric_iff_eq`, `erratum_prop_junType2_sub_counterexample`).
-/

public section

namespace Papers.arxiv_2310_08239

open scoped BigOperators Matrix MatrixOrder

/-! ### Part A: Reverse and centrosymmetric matrices -/

/-- Concrete `2 × 3` real matrices that are mutual reverses of each other. -/
theorem example_reverse_two_by_three :
    (Matrix.of ![![(1 : ℝ), 2, 3], ![4, 5, 6]] : Matrix (Fin 2) (Fin 3) ℝ).IsReverse
      (Matrix.of ![![(6 : ℝ), 5, 4], ![3, 2, 1]]) := by
  rw [Matrix.isReverse_iff_apply]; intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Any `n × n` matrix is reversed by `2 * (n / 2)` elementary swaps of distinct rows/columns. -/
theorem lemma_permut_reverse {n : ℕ} {R : Type*} (X : Matrix (Fin n) (Fin n) R) :
    (Matrix.reverseSwapList n).length = 2 * (n / 2) ∧
      (∀ s ∈ Matrix.reverseSwapList n, s.IsDistinct) ∧
      (Matrix.reverseSwapList n).foldl (fun M s ↦ s.apply M) X = X.rectReverse :=
  ⟨Matrix.length_reverseSwapList n, Matrix.reverseSwapList_isDistinct n,
    Matrix.rectReverse_eq_foldl_rowColSwaps X⟩

/-- Mutual reverse square matrices over a commutative ring have equal determinants. -/
theorem prop_det_reverse {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin n) (Fin n) R} (h : X.IsReverse Y) : X.det = Y.det := h.det_eq

/-- Transposition preserves the mutual reverse relation. -/
theorem prop_reverse_transpose {m n : ℕ} {R : Type*}
    {X Y : Matrix (Fin m) (Fin n) R} (h : X.IsReverse Y) : Xᵀ.IsReverse Yᵀ := h.transpose

/-- For mutual reverse matrices `X, Y`, `X * Yᵀ` and `Y * Xᵀ` are mutual reverses. -/
theorem prop_reverse_mul_transpose {m n : ℕ} {R : Type*} [AddCommMonoid R] [Mul R]
    {X Y : Matrix (Fin m) (Fin n) R} (h : X.IsReverse Y) :
    (X * Yᵀ).IsReverse (Y * Xᵀ) := h.mul_transpose

/-- Deleting row `i`, col `j` from `X` reverses deleting row `i.rev`, col `j.rev` from `Y`. -/
theorem prop_reverse_submatrix {m n : ℕ} {R : Type*}
    {X Y : Matrix (Fin (m + 1)) (Fin (n + 1)) R} (h : X.IsReverse Y)
    (i : Fin (m + 1)) (j : Fin (n + 1)) :
    (X.submatrix i.succAbove j.succAbove).IsReverse
      (Y.submatrix i.rev.succAbove j.rev.succAbove) := h.submatrix_succAbove i j

/-- Adjugates of mutual reverse square matrices are mutual reverses. -/
theorem prop_reverse_adjugate {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin n) (Fin n) R} (h : X.IsReverse Y) :
    X.adjugate.IsReverse Y.adjugate := h.adjugate

/-- Combined transpose, Gram-type product, cofactor submatrix, and adjugate reverse properties. -/
theorem prop_properties_reverse {n : ℕ} {R : Type*} [CommRing R]
    {X Y : Matrix (Fin (n + 1)) (Fin (n + 1)) R} (h : X.IsReverse Y) :
    Xᵀ.IsReverse Yᵀ ∧ (X * Yᵀ).IsReverse (Y * Xᵀ) ∧
      (∀ i j : Fin (n + 1), (X.submatrix i.succAbove j.succAbove).IsReverse
        (Y.submatrix i.rev.succAbove j.rev.succAbove)) ∧ X.adjugate.IsReverse Y.adjugate :=
  ⟨prop_reverse_transpose h, prop_reverse_mul_transpose h,
    prop_reverse_submatrix h, prop_reverse_adjugate h⟩

/-- Concrete `3 × 5`, `4 × 4`, and `3 × 3` real centrosymmetric matrices. -/
theorem example_centrosymmetric_ABC :
    let A : Matrix (Fin 3) (Fin 5) ℝ :=
      Matrix.of ![![1, 2, 3, 4, 5], ![6, 7, 8, 7, 6], ![5, 4, 3, 2, 1]]
    let B : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of ![![1, 2, 3, 4], ![5, 6, 7, 8], ![8, 7, 6, 5], ![4, 3, 2, 1]]
    let C : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 2, 3], ![4, 5, 4], ![3, 2, 1]]
    A.IsRectCentrosymmetric ∧ B.IsCentrosymmetric ∧ C.IsCentrosymmetric := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.isRectCentrosymmetric_iff_apply]; intro i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [Matrix.isCentrosymmetric_def]; intro i j; fin_cases i <;> fin_cases j <;> rfl
  · rw [Matrix.isCentrosymmetric_def]; intro i j; fin_cases i <;> fin_cases j <;> rfl

/-- Closure of centrosymmetric matrices under sum, product, transpose, adjugate, and inverse. -/
theorem prop_centrosymmetric_ops (m n p : ℕ) (R : Type*) [CommRing R] :
    (∀ {X Y : Matrix (Fin m) (Fin n) R},
      X.IsRectCentrosymmetric → Y.IsRectCentrosymmetric → (X + Y).IsRectCentrosymmetric) ∧
    (∀ {X : Matrix (Fin m) (Fin n) R} {Y : Matrix (Fin n) (Fin p) R},
      X.IsRectCentrosymmetric → Y.IsRectCentrosymmetric → (X * Y).IsRectCentrosymmetric) ∧
    (∀ {X : Matrix (Fin m) (Fin n) R}, X.IsRectCentrosymmetric → Xᵀ.IsRectCentrosymmetric) ∧
    (∀ {X : Matrix (Fin n) (Fin n) R}, X.IsCentrosymmetric → X.adjugate.IsCentrosymmetric) ∧
    (∀ {X : Matrix (Fin n) (Fin n) R}, X.IsCentrosymmetric → IsUnit X.det →
      X * X⁻¹ = 1 ∧ X⁻¹ * X = 1 ∧ X⁻¹.IsCentrosymmetric) :=
  ⟨fun hX hY ↦ hX.add hY, fun hX hY ↦ hX.mul hY, fun hX ↦ hX.transpose, fun hX ↦ hX.adjugate,
    fun hX hdet ↦ ⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet, hX.inv⟩⟩

/-- Left cancellation: if `X * Y` and invertible `X` are centrosymmetric, so is `Y`. -/
theorem cor_centrosymmetric_right_factor {m n : ℕ} {R : Type*} [CommRing R]
    {X : Matrix (Fin m) (Fin m) R} {Y : Matrix (Fin m) (Fin n) R}
    (hXY : (X * Y).IsRectCentrosymmetric) (hX : X.IsCentrosymmetric) (hdet : IsUnit X.det) :
    Y.IsRectCentrosymmetric := hX.of_mul_left_of_isUnit_det hXY hdet rfl

/-- Weaver's theorem: a real symmetric centrosymmetric matrix has a parity-adapted eigenbasis. -/
theorem prop_scpd_weaver_eigenbasis {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) (hCentro : A.IsCentrosymmetric) :
    ∃ (b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (lam : Fin n → ℝ),
      (∀ k : Fin n, A *ᵥ (b k).ofLp = lam k • (b k).ofLp) ∧
        ∀ k : Fin n, Matrix.IsRevSymmVec (b k).ofLp ∨ Matrix.IsRevSkewSymmVec (b k).ofLp :=
  hCentro.exists_orthonormalBasis_eigenvector_parity hSymm

/-- Orthogonal diagonalization of a real symmetric centrosymmetric matrix with parity columns. -/
theorem prop_scpd_weaver_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : A.IsSymm) (hCentro : A.IsCentrosymmetric) :
    ∃ (Q : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ),
      Qᵀ * Q = 1 ∧ Q * Qᵀ = 1 ∧ A = Q * Matrix.diagonal lam * Qᵀ ∧
        ∀ k : Fin n,
          Matrix.IsRevSymmVec (fun i ↦ Q i k) ∨ Matrix.IsRevSkewSymmVec (fun i ↦ Q i k) :=
  hCentro.exists_orthogonal_diagonal_parity hSymm

/-- Every eigenvector in a simple eigenspace of a centrosymmetric matrix has definite parity. -/
theorem prop_scpd_simple_eigenspace {n : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} (hCentro : A.IsCentrosymmetric) {μ : K}
    (hdim : Module.finrank K (Module.End.eigenspace (Matrix.toLin' A) μ) = 1)
    {v : Fin n → K} (hv : A *ᵥ v = μ • v) :
    Matrix.IsRevSymmVec v ∨ Matrix.IsRevSkewSymmVec v :=
  hCentro.mem_revSymm_or_revSkewSymm_of_finrank_eigenspace_eq_one hdim hv

/-- `2 × 2` symmetric centrosymmetric positive definite matrix with a mixed-parity eigenvector. -/
theorem erratum_prop_scpd_counterexample_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (v : Fin 2 → ℝ) (μ : ℝ),
      A.IsSymm ∧ A.IsCentrosymmetric ∧ A.PosDef ∧ v ≠ 0 ∧ A *ᵥ v = μ • v ∧
        ¬ Matrix.IsRevSymmVec v ∧ ¬ Matrix.IsRevSkewSymmVec v :=
  Matrix.exists_posDef_centrosymmetric_eigenvector_not_parity_fin_two

/-- Non-scalar `3 × 3` symmetric centrosymmetric PD matrix with a mixed-parity eigenvector. -/
theorem erratum_prop_scpd_counterexample_fin_three :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ) (μ : ℝ),
      A.IsSymm ∧ A.IsCentrosymmetric ∧ A.PosDef ∧ (∀ c : ℝ, A ≠ c • 1) ∧
        v ≠ 0 ∧ A *ᵥ v = μ • v ∧ ¬ Matrix.IsRevSymmVec v ∧ ¬ Matrix.IsRevSkewSymmVec v :=
  Matrix.exists_nonscalar_posDef_centrosymmetric_eigenvector_not_parity_fin_three

/-- `twoBlockDiag T₁ T₂` is centrosymmetric if and only if `T₁` and `T₂` are mutual reverses. -/
theorem prop_blockDiag_centrosymmetric_iff {m n : ℕ} {R : Type*} [Zero R]
    (T₁ T₂ : Matrix (Fin m) (Fin n) R) :
    (Matrix.twoBlockDiag T₁ T₂).IsRectCentrosymmetric ↔ T₁.IsReverse T₂ :=
  Matrix.isRectCentrosymmetric_twoBlockDiag_iff T₁ T₂

/-- Multiplicative-index variant: `twoBlockDiagMul T₁ T₂` is centrosymmetric iff `T₁ ⇋ T₂`. -/
theorem prop_blockDiagMul_centrosymmetric_iff {m n : ℕ} {R : Type*} [Zero R]
    (T₁ T₂ : Matrix (Fin m) (Fin n) R) :
    (Matrix.twoBlockDiagMul T₁ T₂).IsRectCentrosymmetric ↔ T₁.IsReverse T₂ :=
  Matrix.isRectCentrosymmetric_twoBlockDiagMul_iff T₁ T₂

/-- The sum of two mutual reverse matrices is centrosymmetric. -/
theorem prop_reverse_add_centrosymmetric {m n : ℕ} {R : Type*} [AddCommMagma R]
    {T₁ T₂ : Matrix (Fin m) (Fin n) R} (h : T₁.IsReverse T₂) :
    (T₁ + T₂).IsRectCentrosymmetric := h.isRectCentrosymmetric_add

/-- The difference of two mutual reverse matrices is skew-centrosymmetric. -/
theorem prop_reverse_sub_skewCentrosymmetric {m n : ℕ} {R : Type*} [AddGroup R]
    {T₁ T₂ : Matrix (Fin m) (Fin n) R} (h : T₁.IsReverse T₂) :
    (T₁ - T₂).IsSkewCentrosymmetric := h.isSkewCentrosymmetric_sub

/-- For real mutual reverse matrices `T₁, T₂`, `T₁ - T₂` is centrosymmetric iff `T₁ = T₂`. -/
theorem prop_reverse_sub_centrosymmetric_iff_eq {m n : ℕ}
    {T₁ T₂ : Matrix (Fin m) (Fin n) ℝ} (h : T₁.IsReverse T₂) :
    (T₁ - T₂).IsRectCentrosymmetric ↔ T₁ = T₂ := h.isRectCentrosymmetric_sub_iff_eq

/-- Concrete `2 × 3` real mutual reverse matrices whose difference is not centrosymmetric. -/
theorem erratum_prop_junType2_sub_counterexample :
    ∃ T₁ T₂ : Matrix (Fin 2) (Fin 3) ℝ, T₁.IsReverse T₂ ∧ ¬ (T₁ - T₂).IsRectCentrosymmetric := by
  refine ⟨Matrix.of ![![(1 : ℝ), 2, 3], ![4, 5, 6]],
    Matrix.of ![![(6 : ℝ), 5, 4], ![3, 2, 1]], example_reverse_two_by_three, ?_⟩
  rw [prop_reverse_sub_centrosymmetric_iff_eq example_reverse_two_by_three]; intro heq
  have h00 := congrFun (congrFun heq 0) 0; norm_num at h00

/-! ### Part B: Canonical basis expansions and reflexive change of basis -/

/-- `MvPolynomial.restrictTotalDegree (Fin 2) ℝ n` has dimension `(n + 1) * (n + 2) / 2`. -/
theorem finrank_restrictTotalDegree_fin_two (n : ℕ) :
    Module.finrank ℝ (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) = (n + 1) * (n + 2) / 2 := by
  rw [TauCeti.finrank_restrictTotalDegree (Fin 2) ℝ n, Fintype.card_fin 2,
    Nat.choose_two_right (n + 2), show n + 2 - 1 = n + 1 by omega, Nat.mul_comm]

/-- Homogeneous degree-`d` coefficient matrix of `P : Fin (m + 1) → MvPolynomial (Fin 2) ℝ`. -/
noncomputable def coeffMatrixOfPolyVec {m : ℕ}
    (P : Fin (m + 1) → MvPolynomial (Fin 2) ℝ) (d : ℕ) : Matrix (Fin (m + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ (P i).coeff (bivExp (d - j.val) j.val)

/-- Definitional expansion of `coeffMatrixOfPolyVec`. -/
theorem coeffMatrixOfPolyVec_def {m : ℕ} (P : Fin (m + 1) → MvPolynomial (Fin 2) ℝ) (d : ℕ) :
    coeffMatrixOfPolyVec P d = Matrix.of fun i j ↦ (P i).coeff (bivExp (d - j.val) j.val) := by rfl

/-- Entrywise evaluation of `coeffMatrixOfPolyVec`. -/
@[simp] theorem coeffMatrixOfPolyVec_apply {m : ℕ} (P : Fin (m + 1) → MvPolynomial (Fin 2) ℝ)
    (d : ℕ) (i : Fin (m + 1)) (j : Fin (d + 1)) :
    coeffMatrixOfPolyVec P d i j = (P i).coeff (bivExp (d - j.val) j.val) := by rfl

private theorem eq_bivExp_of_degree_eq {n : ℕ} {s : Fin 2 →₀ ℕ} (hs : s.degree = n) :
    ∃ j : Fin (n + 1), s = bivExp (n - j.val) j.val := by
  have hds := degree_eq_add_fin_two s
  refine ⟨⟨s 1, by omega⟩, ?_⟩
  have h0 : s 0 = n - s 1 := by omega
  conv_lhs => rw [← bivExp_eta s, h0]

/-- Canonical expansion `P = ∑_{d=0}^n G_d 𝕏_d` for polynomial vectors of total degree `≤ n`. -/
theorem polyVec_eq_sum_canonicalBasisVec {m n : ℕ}
    {P : Fin (m + 1) → MvPolynomial (Fin 2) ℝ} (hdeg : ∀ i, (P i).totalDegree ≤ n) :
    P = ∑ d : Fin (n + 1),
      (coeffMatrixOfPolyVec P d.val).map MvPolynomial.C *ᵥ canonicalBasisVec d.val := by
  funext i; ext s; rw [Finset.sum_apply, MvPolynomial.coeff_sum]
  have hinner : ∀ d : Fin (n + 1),
      (((coeffMatrixOfPolyVec P d.val).map MvPolynomial.C *ᵥ canonicalBasisVec d.val) i).coeff s =
        ∑ j : Fin (d.val + 1), (P i).coeff (bivExp (d.val - j.val) j.val) *
          (if bivExp (d.val - j.val) j.val = s then 1 else 0) := fun d ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeffMatrixOfPolyVec_apply,
      canonicalBasisVec_apply, MvPolynomial.coeff_sum, MvPolynomial.coeff_C_mul, coeff_monomialBiv]
  simp only [hinner, mul_boole]
  by_cases hs : s.degree ≤ n
  · obtain ⟨j₀, hs_eq⟩ := eq_bivExp_of_degree_eq (rfl : s.degree = s.degree)
    let d₀ : Fin (n + 1) := ⟨s.degree, Nat.lt_succ_of_le hs⟩
    rw [Finset.sum_eq_single d₀]
    · rw [Finset.sum_eq_single j₀]
      · have hds : bivExp (d₀.val - j₀.val) j₀.val = s := hs_eq.symm
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hds h, hds]
      · intro j _ hj
        have hne : bivExp (d₀.val - j.val) j.val ≠ s := fun heq ↦
          hj (Fin.ext (bivExp_injective (heq.trans hs_eq)).2)
        simp [hne]
      · exact fun h ↦ absurd (Finset.mem_univ j₀) h
    · intro d _ hd; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : bivExp (d.val - j.val) j.val ≠ s := fun heq ↦ by
        have hdeg_eq := congrArg Finsupp.degree heq; rw [degree_bivExp] at hdeg_eq
        exact hd (Fin.ext (by dsimp [d₀]; omega))
      simp [hne]
    · exact fun h ↦ absurd (Finset.mem_univ d₀) h
  · push Not at hs
    rw [MvPolynomial.coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt (hdeg i) hs)]; symm
    refine Finset.sum_eq_zero fun d _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : bivExp (d.val - j.val) j.val ≠ s := fun heq ↦ by
      have hdeg_eq := congrArg Finsupp.degree heq; rw [degree_bivExp] at hdeg_eq; omega
    simp [hne]

/-- `P` of total degree `≤ n` has monic entries iff `coeffMatrixOfPolyVec P n = 1`. -/
theorem isMonicBivPoly_vec_iff_coeffMatrix {n : ℕ}
    (P : Fin (n + 1) → MvPolynomial (Fin 2) ℝ) (hdeg : ∀ i, (P i).totalDegree ≤ n) :
    (∀ k, IsMonicBivPoly n k (P k)) ↔ coeffMatrixOfPolyVec P n = 1 := by
  constructor
  · intro hmon; ext i j; rw [coeffMatrixOfPolyVec_apply, Matrix.one_apply]
    have hbdeg : (bivExp (n - j.val) j.val).degree = n := by rw [degree_bivExp]; omega
    rw [((isMonicBivPoly_def n i (P i)).mp (hmon i)).2 _ hbdeg, canonicalBasisVec_apply,
      coeff_monomialBiv]
    by_cases hij : i = j
    · subst hij; simp
    · have hne : bivExp (n - i.val) i.val ≠ bivExp (n - j.val) j.val :=
        fun heq ↦ hij (Fin.ext (bivExp_injective heq).2)
      simp [hij, hne]
  · intro hmat k; rw [isMonicBivPoly_def]; refine ⟨hdeg k, fun s hs ↦ ?_⟩
    obtain ⟨j, rfl⟩ := eq_bivExp_of_degree_eq hs
    have hkj := congrFun (congrFun hmat k) j
    rw [coeffMatrixOfPolyVec_apply, Matrix.one_apply] at hkj
    rw [hkj, canonicalBasisVec_apply, coeff_monomialBiv]
    by_cases hkj_eq : k = j
    · subst hkj_eq; simp
    · have hne : bivExp (n - k.val) k.val ≠ bivExp (n - j.val) j.val :=
        fun heq ↦ hkj_eq (Fin.ext (bivExp_injective heq).2)
      simp [hkj_eq, hne]

/-- Rectangular change-of-basis criterion: for linearly independent reflexive `P`, `T *ᵥ P` is
reflexive if and only if `T` is centrosymmetric. -/
theorem isReflexivePolyVec_mulVec_iff {m n : ℕ} {P : Fin (m + 1) → MvPolynomial (Fin 2) ℝ}
    (hPref : IsReflexivePolyVec P) (hPli : LinearIndependent ℝ P)
    (T : Matrix (Fin (n + 1)) (Fin (m + 1)) ℝ) :
    IsReflexivePolyVec (T.map MvPolynomial.C *ᵥ P) ↔ T.IsRectCentrosymmetric := by
  have hswapP := (isReflexivePolyVec_iff_swapVars P).mp hPref
  have hswap_entry : ∀ k : Fin (n + 1), swapVars ((T.map MvPolynomial.C *ᵥ P) k.rev) =
      ∑ l : Fin (m + 1), MvPolynomial.C (T k.rev l.rev) * P l := fun k ↦ by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, swapVars_C, hswapP]
    rw [← Equiv.sum_comp Fin.revPerm fun l ↦ MvPolynomial.C (T k.rev l) * P l.rev]
    exact Finset.sum_congr rfl fun l _ ↦ by simp
  rw [isReflexivePolyVec_iff, Matrix.isRectCentrosymmetric_iff_apply]; constructor
  · intro href k l
    have hk := href k; rw [hswap_entry k] at hk
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply] at hk
    have hsub : ∑ j : Fin (m + 1), (T k j - T k.rev j.rev) • P j = 0 := by
      have hdiff := sub_eq_zero.mpr hk; rw [← Finset.sum_sub_distrib] at hdiff
      convert hdiff using 1
      exact Finset.sum_congr rfl fun j _ ↦ by rw [MvPolynomial.smul_eq_C_mul, map_sub, sub_mul]
    linarith [Fintype.linearIndependent_iff.mp hPli (fun j ↦ T k j - T k.rev j.rev) hsub l]
  · intro hT k; rw [hswap_entry k]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [hT k l]

/-- Change of basis between polynomial systems: if `P` is a polynomial system with `P n` reflexive
and `Ptilde n = T_n P_n`, then `Ptilde n` is reflexive iff `T_n` is centrosymmetric. -/
theorem prop_change_of_basis_reflexive
    {P Ptilde : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ}
    {T : ∀ d : ℕ, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} {n : ℕ}
    (hP : IsPolynomialSystem P) (hPref : IsReflexivePolyVec (P n))
    (hrel : Ptilde n = (T n).map MvPolynomial.C *ᵥ P n) :
    IsReflexivePolyVec (Ptilde n) ↔ (T n).IsCentrosymmetric := by
  rw [hrel]
  exact (isReflexivePolyVec_mulVec_iff hPref (((isPolynomialSystem_def P).mp hP).2 n) _).trans
    (Matrix.isRectCentrosymmetric_iff_isCentrosymmetric (T n))

/-! ### Part B.4: OPS spanning, lower-degree orthogonality, and MOPS uniqueness -/

private theorem map_C_mul {r s t : ℕ} (A : Matrix (Fin r) (Fin s) ℝ)
    (B : Matrix (Fin s) (Fin t) ℝ) :
    (A * B).map (MvPolynomial.C (σ := Fin 2)) =
      A.map (MvPolynomial.C (σ := Fin 2)) * B.map (MvPolynomial.C (σ := Fin 2)) :=
  funext fun i ↦ funext fun j ↦ RingHom.map_matrix_mul A B i j MvPolynomial.C

/-- Linearity of `u` on a left matrix-vector combination `(A.map C *ᵥ V) i * q`. -/
theorem gramMatrix_mulVec_left {r s : ℕ} (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (A : Matrix (Fin r) (Fin s) ℝ) (V : Fin s → MvPolynomial (Fin 2) ℝ)
    (q : MvPolynomial (Fin 2) ℝ) (i : Fin r) :
    u ((A.map MvPolynomial.C *ᵥ V) i * q) = ∑ k : Fin s, A i k * u (V k * q) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.sum_mul, map_sum,
    MvPolynomial.C_mul', smul_mul_assoc, map_smul, smul_eq_mul]

/-- Linearity of `u` on a right matrix-vector combination `p * (B.map C *ᵥ W) j`. -/
theorem gramMatrix_mulVec_right {s t : ℕ} (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (p : MvPolynomial (Fin 2) ℝ) (B : Matrix (Fin t) (Fin s) ℝ)
    (W : Fin s → MvPolynomial (Fin 2) ℝ) (j : Fin t) :
    u (p * (B.map MvPolynomial.C *ᵥ W) j) = ∑ l : Fin s, B j l * u (p * W l) := by
  rw [mul_comm, gramMatrix_mulVec_left]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [mul_comm p]

/-- Bilinear transformation of Gram pairings: `⟨u, (A P_m) (B P_n)^T⟩ = A H_{m,n} B^T`. -/
theorem gramMatrix_mulVec_both {r s m n : ℕ} (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ)
    (A : Matrix (Fin r) (Fin (m + 1)) ℝ) (B : Matrix (Fin s) (Fin (n + 1)) ℝ) :
    Matrix.of (fun i j ↦
      u ((A.map MvPolynomial.C *ᵥ P m) i * (B.map MvPolynomial.C *ᵥ P n) j)) =
      A * gramMatrix u P m n * Bᵀ := by
  ext i j; rw [Matrix.of_apply, gramMatrix_mulVec_left]
  simp only [gramMatrix_mulVec_right, Matrix.mul_apply, Matrix.transpose_apply, gramMatrix_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private theorem apply_sum_smul_mul_self (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ) (d : ℕ) (v : Fin (d + 1) → ℝ) :
    u ((∑ i, v i • P d i) * (∑ j, v j • P d j)) = v ⬝ᵥ (gramMatrix u P d d *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, gramMatrix_apply, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_comm (P d j)]; ring

private theorem card_sigma_fin_succ (n : ℕ) :
    Fintype.card ((d : Fin (n + 1)) × Fin (d.val + 1)) = (n + 1) * (n + 2) / 2 := by
  have h2 : ∀ k : ℕ,
      2 * Fintype.card ((d : Fin (k + 1)) × Fin (d.val + 1)) = (k + 1) * (k + 2) := by
    intro k; induction k with
    | zero => decide
    | succ k ih =>
      have hsum : Fintype.card ((d : Fin (k + 2)) × Fin (d.val + 1)) =
          Fintype.card ((d : Fin (k + 1)) × Fin (d.val + 1)) + (k + 2) := by
        simp only [Fintype.card_sigma, Fintype.card_fin, Fin.sum_univ_castSucc, Fin.val_castSucc,
          Fin.val_last]
      linarith
  rw [← h2 n, Nat.mul_div_right _ (by decide : 0 < 2)]

private theorem ops_coeffs_eq_zero_of_ortho {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) {n : ℕ}
    {c : (d : Fin (n + 1)) × Fin (d.val + 1) → ℝ}
    (hortho_c : ∀ (d : Fin (n + 1)) (k : Fin (d.val + 1)),
      u (P d.val k * ∑ idx : (d : Fin (n + 1)) × Fin (d.val + 1), c idx • P idx.1.val idx.2) = 0) :
    c = 0 := by
  rcases (isOPS_def u P).mp hP with ⟨_, hpos, hortho⟩
  ext ⟨d, k₀⟩; let v : Fin (d.val + 1) → ℝ := fun k ↦ c ⟨d, k⟩
  have hquad : v ⬝ᵥ (gramMatrix u P d.val d.val *ᵥ v) = 0 := by
    let qd := ∑ k : Fin (d.val + 1), v k • P d.val k
    have hqd0 : u (qd * ∑ idx : (d : Fin (n + 1)) × Fin (d.val + 1),
        c idx • P idx.1.val idx.2) = 0 := by
      simp only [qd, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul]
      exact Finset.sum_eq_zero fun k _ ↦ by rw [hortho_c d k, smul_zero]
    rw [Fintype.sum_sigma, Finset.mul_sum, map_sum] at hqd0
    have hterm : ∀ d' : Fin (n + 1), u (qd * ∑ k', c ⟨d', k'⟩ • P d'.val k') =
        if d' = d then v ⬝ᵥ (gramMatrix u P d.val d.val *ᵥ v) else 0 := fun d' ↦ by
      by_cases hd' : d' = d
      · subst hd'; simp only [↓reduceIte, qd]; exact apply_sum_smul_mul_self u P d'.val v
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd']
        simp only [qd, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, map_smul, smul_eq_mul]
        refine Finset.sum_eq_zero fun k' _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
        have hgm : gramMatrix u P d.val d'.val k k' = 0 := by
          rw [hortho d.val d'.val (Fin.val_ne_of_ne (Ne.symm hd'))]; rfl
        rw [← gramMatrix_apply, hgm, mul_zero, mul_zero]
    simpa only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using hqd0
  have hv0 : v = 0 := by
    by_contra hne; exact ne_of_gt ((hpos d.val).dotProduct_mulVec_pos hne) hquad
  exact congrFun hv0 k₀

/-- For an OPS `P`, all polynomials `P d k` of degree `d ≤ n` are jointly linearly independent. -/
theorem IsOPS.linearIndependent_le {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) (n : ℕ) :
    LinearIndependent ℝ (fun idx : (d : Fin (n + 1)) × Fin (d.val + 1) ↦ P idx.1.val idx.2) := by
  rw [Fintype.linearIndependent_iff]; intro g hg idx
  exact congrFun (ops_coeffs_eq_zero_of_ortho hP fun d k ↦ by rw [hg, mul_zero, map_zero]) idx

/-- For an OPS `P`, `{P d k | d ≤ n}` spans `MvPolynomial.restrictTotalDegree (Fin 2) ℝ n`. -/
theorem IsOPS.span_eq_restrictTotalDegree {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) (n : ℕ) :
    Submodule.span ℝ
      (Set.range (fun idx : (d : Fin (n + 1)) × Fin (d.val + 1) ↦ P idx.1.val idx.2)) =
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
  classical
  have hdeg := ((isPolynomialSystem_def P).mp ((isOPS_def u P).mp hP).1).1
  let f : (d : Fin (n + 1)) × Fin (d.val + 1) → MvPolynomial (Fin 2) ℝ :=
    fun idx ↦ P idx.1.val idx.2
  have hle : Submodule.span ℝ (Set.range f) ≤ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
    rw [Submodule.span_le]; rintro _ ⟨idx, rfl⟩
    change P idx.1.val idx.2 ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ n
    rw [MvPolynomial.mem_restrictTotalDegree, hdeg idx.1.val idx.2]; omega
  let fSub : (d : Fin (n + 1)) × Fin (d.val + 1) → MvPolynomial.restrictTotalDegree (Fin 2) ℝ n :=
    fun idx ↦ ⟨f idx, hle (Submodule.subset_span ⟨idx, rfl⟩)⟩
  have hliSub : LinearIndependent ℝ fSub :=
    LinearIndependent.of_comp (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n).subtype
      (hP.linearIndependent_le n)
  have htop : Submodule.span ℝ (Set.range fSub) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hliSub, card_sigma_fin_succ, finrank_restrictTotalDegree_fin_two]
  refine le_antisymm hle fun p hp ↦ ?_
  have hmem : (⟨p, hp⟩ : MvPolynomial.restrictTotalDegree (Fin 2) ℝ n) ∈
      Submodule.span ℝ (Set.range fSub) := by rw [htop]; trivial
  have himg := Submodule.mem_map_of_mem hmem (f :=
    (MvPolynomial.restrictTotalDegree (Fin 2) ℝ n).subtype)
  rwa [Submodule.map_span, ← Set.range_comp] at himg

/-- Every degree-`n` polynomial in an OPS is orthogonal to all polynomials of total degree `< n`. -/
theorem IsOPS.ortho_of_totalDegree_lt {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P)
    {n : ℕ} {p : MvPolynomial (Fin 2) ℝ} (hp : p.totalDegree < n) (k : Fin (n + 1)) :
    u (P n k * p) = 0 := by
  cases n with
  | zero => omega
  | succ m =>
    have hmem : p ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
      rw [MvPolynomial.mem_restrictTotalDegree]; omega
    rw [← hP.span_eq_restrictTotalDegree m] at hmem
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ h₁ h₂ ↦ by rw [mul_add, map_add, h₁, h₂, add_zero])
      (fun _ _ _ hq ↦ by rw [mul_smul_comm, map_smul, hq, smul_zero]) hmem
    rintro _ ⟨⟨d, j⟩, rfl⟩
    have hortho : gramMatrix u P (m + 1) d.val k j = 0 := by
      rw [((isOPS_def u P).mp hP).2.2 (m + 1) d.val (by omega)]; rfl
    rwa [gramMatrix_apply] at hortho

/-- For an OPS `P`, the leading coefficient matrix `coeffMatrixOfPolyVec (P n) n` is invertible. -/
theorem IsOPS.isUnit_det_leadingMatrix {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) (n : ℕ) :
    IsUnit (coeffMatrixOfPolyVec (P n) n).det := by
  rcases (isOPS_def u P).mp hP with ⟨hPS, hpos, _⟩
  rcases (isPolynomialSystem_def P).mp hPS with ⟨hdeg, hli⟩
  rw [isUnit_iff_ne_zero, ← Matrix.det_transpose]; intro hdet0
  obtain ⟨v, hv0, hv⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet0
  let q : MvPolynomial (Fin 2) ℝ := ∑ i : Fin (n + 1), v i • P n i
  have hq_ne : q ≠ 0 := fun hq0 ↦ hv0 (funext (Fintype.linearIndependent_iff.mp (hli n) v hq0))
  have hq_le : q.totalDegree ≤ n := by
    rw [← MvPolynomial.mem_restrictTotalDegree]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
      (by rw [MvPolynomial.mem_restrictTotalDegree, hdeg n i])
  have hq_lead : ∀ s : Fin 2 →₀ ℕ, s.degree = n → q.coeff s = 0 := fun s hs ↦ by
    obtain ⟨j, rfl⟩ := eq_bivExp_of_degree_eq hs
    have hj := congrFun hv j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, coeffMatrixOfPolyVec_apply] at hj
    simp only [q, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    simpa [mul_comm] using hj
  have hq_lt : q.totalDegree < n := by
    by_contra hge
    have heq : q.totalDegree = n := by omega
    rw [MvPolynomial.totalDegree] at heq
    obtain ⟨s, hs_mem, hs_deg⟩ :=
      Finset.exists_mem_eq_sup q.support (MvPolynomial.support_nonempty.mpr hq_ne)
        fun s ↦ s.sum fun _ e ↦ e
    rw [heq, Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at hs_deg
    exact MvPolynomial.mem_support_iff.mp hs_mem (hq_lead s (by rw [degree_eq_add_fin_two, hs_deg]))
  have huq : ∀ i : Fin (n + 1), u (P n i * q) = 0 := fun i ↦ hP.ortho_of_totalDegree_lt hq_lt i
  have h0 : u (q * q) = 0 := by
    simp only [q, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, huq, smul_zero,
      Finset.sum_const_zero]
  exact ne_of_gt ((hpos n).dotProduct_mulVec_pos hv0)
    ((apply_sum_smul_mul_self u P n v).symm.trans h0)

/-- For an OPS `P`, the combined entries of `P n` and `prevVec P n` are linearly independent. -/
theorem IsOPS.linearIndependent_curr_prev {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) (n : ℕ) :
    LinearIndependent ℝ (Sum.elim (P n) (prevVec P n)) := by
  cases n with
  | zero =>
    rw [Fintype.linearIndependent_iff]; intro g hg x
    cases x with
    | inl k =>
      have hli := ((isPolynomialSystem_def P).mp ((isOPS_def u P).mp hP).1).2 0
      exact Fintype.linearIndependent_iff.mp hli (fun i ↦ g (Sum.inl i))
        (by simpa [Fintype.sum_sum_type] using hg) k
    | inr j => exact Fin.elim0 j
  | succ m =>
    let emb : Fin (m + 2) ⊕ Fin (m + 1) → (d : Fin (m + 2)) × Fin (d.val + 1)
      | Sum.inl k => ⟨⟨m + 1, Nat.lt_succ_self (m + 1)⟩, k⟩
      | Sum.inr j => ⟨⟨m, Nat.lt_succ_of_lt (Nat.lt_succ_self m)⟩, j⟩
    have hemb : Function.Injective emb := by
      rintro (k₁ | j₁) (k₂ | j₂) h
      · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj h).2)
      · exact absurd (Fin.mk.inj (Sigma.mk.inj h).1) (Nat.succ_ne_self m)
      · exact absurd (Fin.mk.inj (Sigma.mk.inj h).1) (Nat.ne_of_lt (Nat.lt_succ_self m))
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj h).2)
    have hcomp : (fun idx : (d : Fin (m + 2)) × Fin (d.val + 1) ↦ P idx.1.val idx.2) ∘ emb =
        Sum.elim (P (m + 1)) (prevVec P (m + 1)) := by funext x; cases x <;> simp [emb]
    rw [← hcomp]; exact (hP.linearIndependent_le (m + 1)).comp emb hemb

private theorem eq_zero_of_mem_restrictTotalDegree_of_ortho {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) {m : ℕ}
    {r : MvPolynomial (Fin 2) ℝ} (hr : r ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m)
    (hortho : ∀ (d : Fin (m + 1)) (j : Fin (d.val + 1)), u (P d.val j * r) = 0) : r = 0 := by
  rw [← hP.span_eq_restrictTotalDegree m, Submodule.mem_span_range_iff_exists_fun] at hr
  obtain ⟨c, rfl⟩ := hr; simp [ops_coeffs_eq_zero_of_ortho hP hortho]

/-- Uniqueness criterion: if `Q` is a MOPS and `V` has monic degree-`n` entries orthogonal to all
polynomials of total degree `< n`, then `V = Q n`. -/
theorem IsMOPS.eq_of_monic_ortho_lt {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {n : ℕ} {V : Fin (n + 1) → MvPolynomial (Fin 2) ℝ} (hmon : ∀ k, IsMonicBivPoly n k (V k))
    (hortho : ∀ k (p : MvPolynomial (Fin 2) ℝ), p.totalDegree < n → u (V k * p) = 0) :
    V = Q n := by
  rcases (isMOPS_def u Q).mp hQ with ⟨hQops, hQmon⟩
  have hQmon' := (isMonicPS_def Q).mp hQmon
  funext k; cases n with
  | zero =>
    rw [(isMonicBivPoly_zero_iff k (V k)).mp (hmon k),
      (isMonicBivPoly_zero_iff k (Q 0 k)).mp (hQmon' 0 k)]
  | succ m =>
    have hVsub := (isMonicBivPoly_iff_sub_mem (Nat.succ_pos m) k (V k)).mp (hmon k)
    have hQsub := (isMonicBivPoly_iff_sub_mem (Nat.succ_pos m) k (Q (m + 1) k)).mp
      (hQmon' (m + 1) k)
    have hdiff_mem : V k - Q (m + 1) k ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ m := by
      rw [show V k - Q (m + 1) k = (V k - canonicalBasisVec (m + 1) k) -
        (Q (m + 1) k - canonicalBasisVec (m + 1) k) by abel]
      exact Submodule.sub_mem _ hVsub hQsub
    refine sub_eq_zero.mp (eq_zero_of_mem_restrictTotalDegree_of_ortho hQops hdiff_mem fun d j ↦ ?_)
    have hdegQ : (Q d.val j).totalDegree < m + 1 := by
      rw [(hQmon' d.val j).totalDegree_eq]; exact d.isLt
    rw [mul_sub, map_sub, mul_comm (Q d.val j), hortho k (Q d.val j) hdegQ,
      mul_comm (Q d.val j), hQops.ortho_of_totalDegree_lt hdegQ k, sub_self]

/-- Uniqueness of the monic orthogonal polynomial system associated with `u`. -/
theorem IsMOPS.unique {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q Q' : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ}
    (hQ : IsMOPS u Q) (hQ' : IsMOPS u Q') : Q = Q' := by
  rcases (isMOPS_def u Q').mp hQ' with ⟨hQ'ops, hQ'mon⟩
  exact funext fun n ↦ (hQ.eq_of_monic_ortho_lt ((isMonicPS_def Q').mp hQ'mon n)
    fun k _ hp ↦ hQ'ops.ortho_of_totalDegree_lt hp k).symm

/-- Every OPS `P` relates to the MOPS `Q` by its leading coefficient matrix: `P n = G_n Q_n`. -/
theorem IsOPS.eq_leading_mulVec_mops {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ}
    (hP : IsOPS u P) (hQ : IsMOPS u Q) (n : ℕ) :
    P n = (coeffMatrixOfPolyVec (P n) n).map MvPolynomial.C *ᵥ Q n := by
  have hPdeg := ((isPolynomialSystem_def P).mp ((isOPS_def u P).mp hP).1).1
  let G := coeffMatrixOfPolyVec (P n) n
  have hGinv : IsUnit G.det := hP.isUnit_det_leadingMatrix n
  let V : Fin (n + 1) → MvPolynomial (Fin 2) ℝ := G⁻¹.map MvPolynomial.C *ᵥ P n
  have hPV : P n = G.map MvPolynomial.C *ᵥ V := by
    dsimp only [V]; rw [Matrix.mulVec_mulVec, ← map_C_mul, Matrix.mul_nonsing_inv G hGinv]
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
  have hV_eq_Q : V = Q n := by
    refine hQ.eq_of_monic_ortho_lt (fun k ↦ ?_) (fun k p hp ↦ ?_)
    · rw [isMonicBivPoly_def]; refine ⟨?_, fun s hs ↦ ?_⟩
      · rw [← MvPolynomial.mem_restrictTotalDegree]; dsimp only [V]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul']
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (by rw [MvPolynomial.mem_restrictTotalDegree, hPdeg n j])
      · obtain ⟨j, rfl⟩ := eq_bivExp_of_degree_eq hs; dsimp only [V]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.coeff_sum,
          MvPolynomial.coeff_C_mul]
        have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul G hGinv) k) j
        rw [Matrix.mul_apply, Matrix.one_apply] at hmul
        change ∑ x : Fin (n + 1), G⁻¹ k x * (P n x).coeff (bivExp (n - j.val) j.val) =
          if k = j then 1 else 0 at hmul
        rw [hmul, canonicalBasisVec_apply, coeff_monomialBiv]
        by_cases hkj : k = j
        · subst hkj; simp
        · have hne : bivExp (n - k.val) k.val ≠ bivExp (n - j.val) j.val :=
            fun heq ↦ hkj (Fin.ext (bivExp_injective heq).2)
          simp [hkj, hne]
    · dsimp only [V]; rw [gramMatrix_mulVec_left]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [hP.ortho_of_totalDegree_lt hp j, mul_zero]
  rwa [← hV_eq_Q]

/-! ### Part B.5: Monic and orthonormal three-term relations and central symmetry -/

/-- Every diagonal Gram matrix `gramMatrix u P n n` of an OPS `P` is positive definite. -/
theorem IsOPS.posDef_gramMatrix {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) (n : ℕ) :
    (gramMatrix u P n n).PosDef := ((isOPS_def u P).mp hP).2.1 n

/-- Underlying OPS of a MOPS. -/
theorem IsMOPS.isOPS {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) : IsOPS u Q :=
  ((isMOPS_def u Q).mp hQ).1

/-- Underlying monic polynomial system of a MOPS. -/
theorem IsMOPS.isMonicPS {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) : IsMonicPS Q :=
  ((isMOPS_def u Q).mp hQ).2

/-- Every diagonal Gram matrix `gramMatrix u Q n n` of a MOPS `Q` is positive definite. -/
theorem IsMOPS.posDef_gramMatrix {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) (n : ℕ) :
    (gramMatrix u Q n n).PosDef := hQ.isOPS.posDef_gramMatrix n

private noncomputable def mopsC (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ) (z : MvPolynomial (Fin 2) ℝ) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of (fun i j ↦ u (z * Q n i * Q n j)) * (gramMatrix u Q n n)⁻¹

private noncomputable def mopsD (u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ)
    (Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ)
    (L : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ) : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ
  | 0 => 0
  | n + 1 => gramMatrix u Q (n + 1) (n + 1) * (L n)ᵀ * (gramMatrix u Q n n)⁻¹

private theorem var_mul_mops_sub_shift_mem {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {z : MvPolynomial (Fin 2) ℝ} (hz : z.totalDegree ≤ 1)
    {L : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    (hL : ∀ n : ℕ, (fun k ↦ z * canonicalBasisVec n k) =
      (L n).map MvPolynomial.C *ᵥ canonicalBasisVec (n + 1)) (n : ℕ) (k : Fin (n + 1)) :
    z * Q n k - ((L n).map MvPolynomial.C *ᵥ Q (n + 1)) k ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  have hshift_sub : ((L n).map MvPolynomial.C *ᵥ Q (n + 1)) k -
      ((L n).map MvPolynomial.C *ᵥ canonicalBasisVec (n + 1)) k ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, ← Finset.sum_sub_distrib,
      MvPolynomial.C_mul', ← smul_sub]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      ((isMonicBivPoly_iff_sub_mem (Nat.succ_pos n) j (Q (n + 1) j)).mp (hQmon (n + 1) j))
  have hz_sub : z * Q n k - z * canonicalBasisVec n k ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
    cases n with
    | zero =>
      rw [(isMonicBivPoly_zero_iff k (Q 0 k)).mp (hQmon 0 k), canonicalBasisVec_zero k, sub_self]
      exact Submodule.zero_mem _
    | succ m =>
      have hsub_curr : (Q (m + 1) k - canonicalBasisVec (m + 1) k).totalDegree ≤ m := by
        have h := (isMonicBivPoly_iff_sub_mem (by omega) k (Q (m + 1) k)).mp (hQmon (m + 1) k)
        rwa [MvPolynomial.mem_restrictTotalDegree] at h
      rw [← mul_sub, MvPolynomial.mem_restrictTotalDegree]
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  rw [show z * Q n k - ((L n).map MvPolynomial.C *ᵥ Q (n + 1)) k =
    (z * Q n k - z * canonicalBasisVec n k) - (((L n).map MvPolynomial.C *ᵥ Q (n + 1)) k -
      ((L n).map MvPolynomial.C *ᵥ canonicalBasisVec (n + 1)) k) by
    rw [← congrFun (hL n) k]; abel]
  exact Submodule.sub_mem _ hz_sub hshift_sub

private theorem satisfies_single_M3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {z : MvPolynomial (Fin 2) ℝ} (hz : z.totalDegree ≤ 1)
    {L : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    (hL : ∀ n : ℕ, (fun k ↦ z * canonicalBasisVec n k) =
      (L n).map MvPolynomial.C *ᵥ canonicalBasisVec (n + 1)) (n : ℕ) :
    (fun k ↦ z * Q n k) = (L n).map MvPolynomial.C *ᵥ Q (n + 1) +
      (mopsC u Q z n).map MvPolynomial.C *ᵥ Q n +
      (mopsD u Q L n).map MvPolynomial.C *ᵥ prevVec Q n := by
  have hQdeg := ((isPolynomialSystem_def Q).mp ((isOPS_def u Q).mp hQ.isOPS).1).1
  have horthoQ := ((isOPS_def u Q).mp hQ.isOPS).2.2
  funext k; apply sub_eq_zero.mp
  have hmem : z * Q n k - (((L n).map MvPolynomial.C *ᵥ Q (n + 1) +
      (mopsC u Q z n).map MvPolynomial.C *ᵥ Q n +
      (mopsD u Q L n).map MvPolynomial.C *ᵥ prevVec Q n) k) ∈
      MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
    have hR := var_mul_mops_sub_shift_mem hQ hz hL n k
    have hC : ((mopsC u Q z n).map MvPolynomial.C *ᵥ Q n) k ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul']
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
        (by rw [MvPolynomial.mem_restrictTotalDegree, hQdeg n j])
    have hD : ((mopsD u Q L n).map MvPolynomial.C *ᵥ prevVec Q n) k ∈
        MvPolynomial.restrictTotalDegree (Fin 2) ℝ n := by
      cases n with
      | zero => simp [Matrix.mulVec, dotProduct]
      | succ m =>
        simp only [prevVec_succ, Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul']
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
          (by rw [MvPolynomial.mem_restrictTotalDegree, hQdeg m j]; omega)
    rw [show z * Q n k - (((L n).map MvPolynomial.C *ᵥ Q (n + 1) +
        (mopsC u Q z n).map MvPolynomial.C *ᵥ Q n +
        (mopsD u Q L n).map MvPolynomial.C *ᵥ prevVec Q n) k) =
      (z * Q n k - ((L n).map MvPolynomial.C *ᵥ Q (n + 1)) k) -
        ((mopsC u Q z n).map MvPolynomial.C *ᵥ Q n) k -
        ((mopsD u Q L n).map MvPolynomial.C *ᵥ prevVec Q n) k by simp only [Pi.add_apply]; abel]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hR hC) hD
  refine eq_zero_of_mem_restrictTotalDegree_of_ortho hQ.isOPS hmem fun d j ↦ ?_
  simp only [Pi.add_apply, mul_sub, mul_add, map_sub, map_add]
  have hshift0 : u (Q d.val j * ((L n).map MvPolynomial.C *ᵥ Q (n + 1)) k) = 0 := by
    rw [gramMatrix_mulVec_right]; refine Finset.sum_eq_zero fun l _ ↦ ?_
    have hlt : (Q d.val j).totalDegree < n + 1 := by rw [hQdeg d.val j]; omega
    rw [mul_comm (Q d.val j), hQ.isOPS.ortho_of_totalDegree_lt hlt l, mul_zero]
  rw [hshift0, zero_add]
  by_cases hdn : d.val = n
  · rcases d with ⟨dv, hdv⟩; dsimp only at hdn ⊢; subst hdn
    have hC_val : u (Q dv j * ((mopsC u Q z dv).map MvPolynomial.C *ᵥ Q dv) k) =
        u (Q dv j * (z * Q dv k)) := by
      rw [gramMatrix_mulVec_right, mul_comm (Q dv j)]
      have hHinv := (Matrix.isUnit_iff_isUnit_det _).mp (hQ.posDef_gramMatrix dv).isUnit
      have hmul : (mopsC u Q z dv * gramMatrix u Q dv dv) k j = u (z * Q dv k * Q dv j) := by
        dsimp only [mopsC]
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHinv, Matrix.mul_one, Matrix.of_apply]
      rw [← hmul, Matrix.mul_apply]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [gramMatrix_apply, mul_comm (Q dv j)]
    have hD_val : u (Q dv j * ((mopsD u Q L dv).map MvPolynomial.C *ᵥ prevVec Q dv) k) = 0 := by
      cases dv with
      | zero => simp [Matrix.mulVec, dotProduct]
      | succ m =>
        rw [prevVec_succ, gramMatrix_mulVec_right]; refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hlt : (Q m l).totalDegree < m + 1 := by rw [hQdeg m l]; omega
        rw [hQ.isOPS.ortho_of_totalDegree_lt hlt j, mul_zero]
    rw [hC_val, hD_val, add_zero, sub_self]
  · have hC_zero : u (Q d.val j * ((mopsC u Q z n).map MvPolynomial.C *ᵥ Q n) k) = 0 := by
      rw [gramMatrix_mulVec_right]; refine Finset.sum_eq_zero fun l _ ↦ ?_
      have hgm : gramMatrix u Q d.val n j l = 0 := by rw [horthoQ d.val n hdn]; rfl
      rw [← gramMatrix_apply, hgm, mul_zero]
    rw [hC_zero, zero_add]
    cases n with
    | zero => exfalso; omega
    | succ m =>
      by_cases hdm : d.val = m
      · rcases d with ⟨dv, hdv⟩; dsimp only at hdm ⊢; subst hdm
        rw [prevVec_succ, gramMatrix_mulVec_right]
        have hHm := (Matrix.isUnit_iff_isUnit_det _).mp (hQ.posDef_gramMatrix dv).isUnit
        have hRHS : ∑ l : Fin (dv + 1), mopsD u Q L (dv + 1) k l * u (Q dv j * Q dv l) =
            (gramMatrix u Q (dv + 1) (dv + 1) * (L dv)ᵀ) k j := by
          have hD_mul : (mopsD u Q L (dv + 1) * gramMatrix u Q dv dv) k j =
              (gramMatrix u Q (dv + 1) (dv + 1) * (L dv)ᵀ) k j := by
            dsimp only [mopsD]
            rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hHm, Matrix.mul_one]
          rw [← hD_mul, Matrix.mul_apply]
          exact Finset.sum_congr rfl fun l _ ↦ by rw [gramMatrix_apply, mul_comm (Q dv j)]
        rw [hRHS]
        have hRdv := var_mul_mops_sub_shift_mem hQ hz hL dv j
        rw [MvPolynomial.mem_restrictTotalDegree] at hRdv
        have hortho_R : u (Q (dv + 1) k *
            (z * Q dv j - ((L dv).map MvPolynomial.C *ᵥ Q (dv + 1)) j)) = 0 :=
          hQ.isOPS.ortho_of_totalDegree_lt (Nat.lt_succ_of_le hRdv) k
        rw [mul_sub, map_sub, sub_eq_zero] at hortho_R
        rw [show u (Q dv j * (z * Q (dv + 1) k)) = u (Q (dv + 1) k * (z * Q dv j)) by
          congr 1; ring, hortho_R, gramMatrix_mulVec_right, Matrix.mul_apply]
        have hsub0 : ∑ l : Fin (dv + 2), L dv j l * u (Q (dv + 1) k * Q (dv + 1) l) =
            ∑ l : Fin (dv + 2), gramMatrix u Q (dv + 1) (dv + 1) k l * (L dv)ᵀ l j :=
          Finset.sum_congr rfl fun l _ ↦ by rw [gramMatrix_apply, Matrix.transpose_apply, mul_comm]
        rw [hsub0, sub_self]
      · rw [prevVec_succ, gramMatrix_mulVec_right]
        have hD_zero : ∑ l : Fin (m + 1), mopsD u Q L (m + 1) k l * u (Q d.val j * Q m l) = 0 := by
          refine Finset.sum_eq_zero fun l _ ↦ ?_
          have hgm : gramMatrix u Q d.val m j l = 0 := by rw [horthoQ d.val m hdm]; rfl
          rw [← gramMatrix_apply, hgm, mul_zero]
        have hz_zero : u (Q d.val j * (z * Q (m + 1) k)) = 0 := by
          rw [show Q d.val j * (z * Q (m + 1) k) = Q (m + 1) k * (z * Q d.val j) by ring]
          exact hQ.isOPS.ortho_of_totalDegree_lt
            ((MvPolynomial.totalDegree_mul z (Q d.val j)).trans_lt
              (by rw [hQdeg d.val j]; omega)) k
        rw [hz_zero, hD_zero, sub_zero]

private theorem satisfiesM3TR_mopsCD {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    SatisfiesM3TR Q (mopsC u Q varX) (mopsC u Q varY)
      (mopsD u Q L1Matrix) (mopsD u Q L2Matrix) := by
  rw [satisfiesM3TR_def, satisfiesGeneral3TR_def]
  have hzX : varX.totalDegree ≤ 1 := by
    rw [← show monomialBiv 1 0 = varX by simp [monomialBiv_def], totalDegree_monomialBiv]
  have hzY : varY.totalDegree ≤ 1 := by
    rw [← show monomialBiv 0 1 = varY by simp [monomialBiv_def], totalDegree_monomialBiv]
  exact fun n ↦ ⟨satisfies_single_M3TR hQ hzX varX_mul_canonicalBasisVec n,
    satisfies_single_M3TR hQ hzY varY_mul_canonicalBasisVec n⟩

/-- Existence of monic three-term relation coefficient matrices for any MOPS `Q`. -/
theorem IsMOPS.exists_M3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    ∃ C₁ C₂ D₁ D₂, SatisfiesM3TR Q C₁ C₂ D₁ D₂ :=
  ⟨mopsC u Q varX, mopsC u Q varY, mopsD u Q L1Matrix, mopsD u Q L2Matrix, satisfiesM3TR_mopsCD hQ⟩

private theorem eq_of_add_mulVec_curr_prev {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOPS u P) {n : ℕ}
    {C C' : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {D D' : Matrix (Fin (n + 1)) (Fin n) ℝ}
    (heq : C.map MvPolynomial.C *ᵥ P n + D.map MvPolynomial.C *ᵥ prevVec P n =
      C'.map MvPolynomial.C *ᵥ P n + D'.map MvPolynomial.C *ᵥ prevVec P n) :
    C = C' ∧ D = D' := by
  have hli := Fintype.linearIndependent_iff.mp (hP.linearIndependent_curr_prev n)
  have hrow : ∀ i : Fin (n + 1),
      (∀ j : Fin (n + 1), C i j = C' i j) ∧ (∀ l : Fin n, D i l = D' i l) := fun i ↦ by
    let g : Fin (n + 1) ⊕ Fin n → ℝ := Sum.elim (fun j ↦ C i j - C' i j) (fun l ↦ D i l - D' i l)
    have hg0 : ∑ x : Fin (n + 1) ⊕ Fin n, g x • Sum.elim (P n) (prevVec P n) x = 0 := by
      have hi := sub_eq_zero.mpr (congrFun heq i)
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.map_apply] at hi
      rw [Fintype.sum_sum_type]
      simp only [g, Sum.elim_inl, Sum.elim_inr, sub_smul, Finset.sum_sub_distrib,
        MvPolynomial.smul_eq_C_mul]
      convert hi using 1; abel
    exact ⟨fun j ↦ sub_eq_zero.mp (hli g hg0 (Sum.inl j)),
      fun l ↦ sub_eq_zero.mp (hli g hg0 (Sum.inr l))⟩
  exact ⟨Matrix.ext fun i j ↦ (hrow i).1 j, Matrix.ext fun i l ↦ (hrow i).2 l⟩

/-- Uniqueness of monic three-term relation coefficient matrices for a MOPS `Q`. -/
theorem IsMOPS.unique_M3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {C₁ C₂ C₁' C₂' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ D₁' D₂' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (h : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (h' : SatisfiesM3TR Q C₁' C₂' D₁' D₂') :
    C₁ = C₁' ∧ C₂ = C₂' ∧ D₁ = D₁' ∧ D₂ = D₂' := by
  rw [satisfiesM3TR_def, satisfiesGeneral3TR_def] at h h'
  have h1 : ∀ n, C₁ n = C₁' n ∧ D₁ n = D₁' n := fun n ↦ by
    have heq := (h n).1.symm.trans (h' n).1; simp only [add_assoc] at heq
    exact eq_of_add_mulVec_curr_prev hQ.isOPS (add_left_cancel heq)
  have h2 : ∀ n, C₂ n = C₂' n ∧ D₂ n = D₂' n := fun n ↦ by
    have heq := (h n).2.symm.trans (h' n).2; simp only [add_assoc] at heq
    exact eq_of_add_mulVec_curr_prev hQ.isOPS (add_left_cancel heq)
  exact ⟨funext fun n ↦ (h1 n).1, funext fun n ↦ (h2 n).1,
    funext fun n ↦ (h1 n).2, funext fun n ↦ (h2 n).2⟩

/-- Explicit Gram-matrix formulas for any M3TR coefficient matrices `C₁, C₂, D₁, D₂` of a MOPS. -/
theorem IsMOPS.m3tr_eq_explicit {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ}
    (h : SatisfiesM3TR Q C₁ C₂ D₁ D₂) (n : ℕ) :
    C₁ n = Matrix.of (fun i j ↦ u (varX * Q n i * Q n j)) * (gramMatrix u Q n n)⁻¹ ∧
      C₂ n = Matrix.of (fun i j ↦ u (varY * Q n i * Q n j)) * (gramMatrix u Q n n)⁻¹ ∧
      D₁ (n + 1) = gramMatrix u Q (n + 1) (n + 1) * (L1Matrix n)ᵀ * (gramMatrix u Q n n)⁻¹ ∧
      D₂ (n + 1) = gramMatrix u Q (n + 1) (n + 1) * (L2Matrix n)ᵀ * (gramMatrix u Q n n)⁻¹ := by
  rcases hQ.unique_M3TR h (satisfiesM3TR_mopsCD hQ) with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Canonical orthonormal polynomial system `P_n = H_n^{-1/2} Q_n` built from a MOPS `Q`. -/
noncomputable def IsMOPS.orthonormalSystem {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    ∀ n : ℕ, Fin (n + 1) → MvPolynomial (Fin 2) ℝ :=
  fun n ↦ (hQ.posDef_gramMatrix n).invSqrt.map MvPolynomial.C *ᵥ Q n

/-- Definitional expansion of `IsMOPS.orthonormalSystem`. -/
theorem IsMOPS.orthonormalSystem_def {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    hQ.orthonormalSystem =
      fun n ↦ (hQ.posDef_gramMatrix n).invSqrt.map MvPolynomial.C *ᵥ Q n := by rfl

/-- Entrywise evaluation of `IsMOPS.orthonormalSystem`. -/
@[simp] theorem IsMOPS.orthonormalSystem_apply {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) (n : ℕ) :
    hQ.orthonormalSystem n =
      (hQ.posDef_gramMatrix n).invSqrt.map MvPolynomial.C *ᵥ Q n := by rfl

/-- `hQ.orthonormalSystem` is an orthonormal polynomial system associated with `u`. -/
theorem IsMOPS.isOrthonormalPS_orthonormalSystem {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q) :
    IsOrthonormalPS u hQ.orthonormalSystem := by
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  have hgram_diag : ∀ n : ℕ, gramMatrix u hQ.orthonormalSystem n n = 1 := fun n ↦ by
    rw [gramMatrix_def]; simp only [hQ.orthonormalSystem_apply]
    rw [gramMatrix_mulVec_both, (hQ.posDef_gramMatrix n).isSymm_invSqrt.eq,
      (hQ.posDef_gramMatrix n).invSqrt_mul_self_mul_invSqrt]
  have hgram_off : ∀ m n : ℕ, m ≠ n → gramMatrix u hQ.orthonormalSystem m n = 0 := fun m n hmn ↦ by
    rw [gramMatrix_def]; simp only [hQ.orthonormalSystem_apply]
    rw [gramMatrix_mulVec_both, ((isOPS_def u Q).mp hQ.isOPS).2.2 m n hmn, Matrix.mul_zero,
      Matrix.zero_mul]
  rw [isOrthonormalPS_def]; refine ⟨?_, hgram_diag⟩
  rw [isOPS_def]; refine ⟨?_, fun n ↦ by rw [hgram_diag n]; exact Matrix.PosDef.one, hgram_off⟩
  rw [isPolynomialSystem_def]; refine ⟨fun n k ↦ le_antisymm ?_ ?_, fun n ↦ ?_⟩
  · rw [← MvPolynomial.mem_restrictTotalDegree, hQ.orthonormalSystem_apply]
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.C_mul']
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (by rw [MvPolynomial.mem_restrictTotalDegree, (hQmon n j).totalDegree_eq])
  · let s := bivExp (n - k.val) k.val
    have hs_deg : s.degree = n := by rw [degree_bivExp]; omega
    have hcoeff : (hQ.orthonormalSystem n k).coeff s =
        (hQ.posDef_gramMatrix n).invSqrt k k := by
      rw [hQ.orthonormalSystem_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, MvPolynomial.coeff_sum,
        MvPolynomial.coeff_C_mul]
      have hterm : ∀ j : Fin (n + 1), (Q n j).coeff s = if j = k then 1 else 0 := fun j ↦ by
        rw [((isMonicBivPoly_def n j (Q n j)).mp (hQmon n j)).2 s hs_deg, canonicalBasisVec_apply,
          coeff_monomialBiv]
        by_cases hjk : j = k
        · subst hjk; simp [s]
        · have hne : bivExp (n - j.val) j.val ≠ s :=
            fun heq ↦ hjk (Fin.ext (bivExp_injective heq).2)
          simp [hjk, hne]
      simp [hterm]
    have hmem : s ∈ (hQ.orthonormalSystem n k).support := by
      rw [MvPolynomial.mem_support_iff, hcoeff]
      exact ne_of_gt (hQ.posDef_gramMatrix n).posDef_invSqrt.diag_pos
    have hle := MvPolynomial.le_totalDegree hmem
    rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl, Fin.sum_univ_two] at hle
    simp only [s, bivExp_apply_zero, bivExp_apply_one] at hle; omega
  · rw [Fintype.linearIndependent_iff]; intro v hv i
    have hquad : ∑ j : Fin (n + 1), v j * v j = 0 := by
      have h0 : u ((∑ j, v j • hQ.orthonormalSystem n j) *
          (∑ j, v j • hQ.orthonormalSystem n j)) = 0 := by rw [hv, zero_mul, map_zero]
      have hexp := apply_sum_smul_mul_self u hQ.orthonormalSystem n v
      rw [hgram_diag n, Matrix.one_mulVec, dotProduct] at hexp; linarith
    have hsum0 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (v j)).mp hquad
    exact mul_self_eq_zero.mp (hsum0 i (Finset.mem_univ i))

/-- Orthonormal three-term relations derived from the MOPS three-term relations via `H_n^{±1/2}`. -/
theorem IsMOPS.orthonormalSystem_satisfiesO3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ} (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) :
    let H := fun n ↦ gramMatrix u Q n n
    let hH := fun n ↦ hQ.posDef_gramMatrix n
    let A₁ := fun n ↦ CFC.sqrt (H n) * (D₁ (n + 1))ᵀ * (hH (n + 1)).invSqrt
    let A₂ := fun n ↦ CFC.sqrt (H n) * (D₂ (n + 1))ᵀ * (hH (n + 1)).invSqrt
    let B₁ := fun n ↦ (hH n).invSqrt * C₁ n * CFC.sqrt (H n)
    let B₂ := fun n ↦ (hH n).invSqrt * C₂ n * CFC.sqrt (H n)
    SatisfiesO3TR hQ.orthonormalSystem A₁ A₂ B₁ B₂ := by
  intro H hH A₁ A₂ B₁ B₂
  have hS_symm : ∀ d, (CFC.sqrt (H d))ᵀ = CFC.sqrt (H d) :=
    fun d ↦ (hH d).cfc_sqrt_posDef.isHermitian.isSymm.eq
  have hS_sq : ∀ d, CFC.sqrt (H d) * CFC.sqrt (H d) = H d := fun d ↦ by
    have h := (hH d).posSemidef.sqrt_mul_transpose_sqrt; rwa [hS_symm d] at h
  have hH_symm : ∀ d, (H d)ᵀ = H d := fun d ↦ (gramMatrix_isSymm u Q d).eq
  have hHinv_symm : ∀ d, ((H d)⁻¹)ᵀ = (H d)⁻¹ := fun d ↦ by
    rw [← (hH d).invSqrt_mul_invSqrt, Matrix.transpose_mul, (hH d).isSymm_invSqrt.eq]
  have hQ_eq : ∀ d, Q d = (CFC.sqrt (H d)).map MvPolynomial.C *ᵥ hQ.orthonormalSystem d := by
    intro d
    rw [hQ.orthonormalSystem_apply, Matrix.mulVec_mulVec, ← map_C_mul, (hH d).sqrt_mul_invSqrt]
    funext i; simp [Matrix.mulVec, dotProduct, Matrix.one_apply, apply_ite]
  have hA_eq : ∀ (n : ℕ) (L : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
      (Dnext : Matrix (Fin (n + 2)) (Fin (n + 1)) ℝ), Dnext = H (n + 1) * Lᵀ * (H n)⁻¹ →
      CFC.sqrt (H n) * Dnextᵀ * (hH (n + 1)).invSqrt =
        (hH n).invSqrt * L * CFC.sqrt (H (n + 1)) := fun n L Dnext hD ↦ by
    have hDt : Dnextᵀ = (hH n).invSqrt * (hH n).invSqrt * L *
        (CFC.sqrt (H (n + 1)) * CFC.sqrt (H (n + 1))) := by
      rw [hD, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hH_symm,
        hHinv_symm, hS_sq (n + 1), (hH n).invSqrt_mul_invSqrt, Matrix.mul_assoc]
    calc CFC.sqrt (H n) * Dnextᵀ * (hH (n + 1)).invSqrt
        = (CFC.sqrt (H n) * (hH n).invSqrt) * (hH n).invSqrt * L *
            CFC.sqrt (H (n + 1)) * (CFC.sqrt (H (n + 1)) * (hH (n + 1)).invSqrt) := by
          rw [hDt]; simp only [Matrix.mul_assoc]
      _ = (hH n).invSqrt * L * CFC.sqrt (H (n + 1)) := by
          rw [(hH n).sqrt_mul_invSqrt, (hH (n + 1)).sqrt_mul_invSqrt, Matrix.one_mul,
            Matrix.mul_one]
  have hstep : ∀ (n : ℕ) (z : MvPolynomial (Fin 2) ℝ)
      (L A : ∀ d, Matrix (Fin (d + 1)) (Fin (d + 2)) ℝ)
      (C B : ∀ d, Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)
      (D : ∀ d, Matrix (Fin (d + 1)) (Fin d) ℝ),
      (∀ d, A d = CFC.sqrt (H d) * (D (d + 1))ᵀ * (hH (d + 1)).invSqrt) →
      (∀ d, B d = (hH d).invSqrt * C d * CFC.sqrt (H d)) →
      D (n + 1) = H (n + 1) * (L n)ᵀ * (H n)⁻¹ →
      ((fun k ↦ z * Q n k) = (L n).map MvPolynomial.C *ᵥ Q (n + 1) +
        (C n).map MvPolynomial.C *ᵥ Q n + (D n).map MvPolynomial.C *ᵥ prevVec Q n) →
      (fun k ↦ z * hQ.orthonormalSystem n k) =
        (A n).map MvPolynomial.C *ᵥ hQ.orthonormalSystem (n + 1) +
          (B n).map MvPolynomial.C *ᵥ hQ.orthonormalSystem n +
          (prevTranspose A n).map MvPolynomial.C *ᵥ prevVec hQ.orthonormalSystem n := by
    intro n z L A C B D hAdef hBdef hDn hm3n
    have hmul_z : (fun k ↦ z * hQ.orthonormalSystem n k) =
        (hH n).invSqrt.map MvPolynomial.C *ᵥ (fun k ↦ z * Q n k) := by
      funext i; rw [hQ.orthonormalSystem_apply]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hmul_z, hm3n, Matrix.mulVec_add, Matrix.mulVec_add]
    have ht1 : (hH n).invSqrt.map MvPolynomial.C *ᵥ ((L n).map MvPolynomial.C *ᵥ Q (n + 1)) =
        (A n).map MvPolynomial.C *ᵥ hQ.orthonormalSystem (n + 1) := by
      rw [hQ_eq (n + 1), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_C_mul, ← map_C_mul,
        hAdef n, hA_eq n (L n) (D (n + 1)) hDn]
    have ht2 : (hH n).invSqrt.map MvPolynomial.C *ᵥ ((C n).map MvPolynomial.C *ᵥ Q n) =
        (B n).map MvPolynomial.C *ᵥ hQ.orthonormalSystem n := by
      rw [hQ_eq n, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← map_C_mul, ← map_C_mul, hBdef n]
    have ht3 : (hH n).invSqrt.map MvPolynomial.C *ᵥ ((D n).map MvPolynomial.C *ᵥ prevVec Q n) =
        (prevTranspose A n).map MvPolynomial.C *ᵥ prevVec hQ.orthonormalSystem n := by
      cases n with
      | zero => funext i; simp [Matrix.mulVec, dotProduct]
      | succ m =>
        rw [prevVec_succ, prevVec_succ, prevTranspose_succ, hQ_eq m, Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec, ← map_C_mul, ← map_C_mul, hAdef m, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, (hH (m + 1)).isSymm_invSqrt.eq,
          hS_symm m]
        simp only [Matrix.mul_assoc]
    rw [ht1, ht2, ht3]
  rw [satisfiesO3TR_def, satisfiesGeneral3TR_def]; intro n
  have hexp := hQ.m3tr_eq_explicit hm3 n
  have hm3' := ((satisfiesGeneral3TR_def Q L1Matrix L2Matrix C₁ C₂ D₁ D₂).mp
    ((satisfiesM3TR_def Q C₁ C₂ D₁ D₂).mp hm3)) n
  exact ⟨hstep n varX L1Matrix A₁ C₁ B₁ D₁ (fun _ ↦ rfl) (fun _ ↦ rfl) hexp.2.2.1 hm3'.1,
    hstep n varY L2Matrix A₂ C₂ B₂ D₂ (fun _ ↦ rfl) (fun _ ↦ rfl) hexp.2.2.2 hm3'.2⟩

/-- Uniqueness of orthonormal three-term relation coefficient matrices for an orthonormal PS. -/
theorem IsOrthonormalPS.unique_O3TR {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {P : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hP : IsOrthonormalPS u P)
    {A₁ A₂ A₁' A₂' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ}
    {B₁ B₂ B₁' B₂' : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (h : SatisfiesO3TR P A₁ A₂ B₁ B₂) (h' : SatisfiesO3TR P A₁' A₂' B₁' B₂') :
    A₁ = A₁' ∧ A₂ = A₂' ∧ B₁ = B₁' ∧ B₂ = B₂' := by
  rcases (isOrthonormalPS_def u P).mp hP with ⟨hPops, hPdiag⟩
  have hPoff := ((isOPS_def u P).mp hPops).2.2
  have hpair : ∀ (n : ℕ) (z : MvPolynomial (Fin 2) ℝ) (A : Matrix (Fin (n + 1)) (Fin (n + 2)) ℝ)
      (B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (Υ : Matrix (Fin (n + 1)) (Fin n) ℝ),
      ((fun k ↦ z * P n k) = A.map MvPolynomial.C *ᵥ P (n + 1) +
        B.map MvPolynomial.C *ᵥ P n + Υ.map MvPolynomial.C *ᵥ prevVec P n) →
      (∀ i j, A i j = u (z * P n i * P (n + 1) j)) ∧
        (∀ i j, B i j = u (z * P n i * P n j)) := fun n z A B Υ heq ↦ by
    have hprev_ortho : ∀ {d : ℕ} (hd : ∀ m, n = m + 1 → m ≠ d) (i : Fin (n + 1)) (j : Fin (d + 1)),
        ∑ k : Fin n, Υ i k * u (prevVec P n k * P d j) = 0 := fun {d} hd i j ↦ by
      cases n with
      | zero => simp
      | succ m =>
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hgm : gramMatrix u P m d k j = 0 := by rw [hPoff m d (hd m rfl)]; rfl
        rw [prevVec_succ, ← gramMatrix_apply, hgm, mul_zero]
    have hdiag_sum : ∀ {d : ℕ} (M : Matrix (Fin (n + 1)) (Fin (d + 1)) ℝ) (i) (j),
        ∑ k, M i k * u (P d k * P d j) = M i j := fun {d} M i j ↦ by
      have hm := congrFun (congrFun (Matrix.mul_one M) i) j
      rw [← hPdiag d, Matrix.mul_apply] at hm; simpa only [gramMatrix_apply] using hm
    have hoff_sum : ∀ {d₁ d₂ : ℕ} (hne : d₁ ≠ d₂) (M : Matrix (Fin (n + 1)) (Fin (d₁ + 1)) ℝ)
        (i) (j : Fin (d₂ + 1)), ∑ k, M i k * u (P d₁ k * P d₂ j) = 0 := fun {d₁ d₂} hne M i j ↦ by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hgm : gramMatrix u P d₁ d₂ k j = 0 := by rw [hPoff d₁ d₂ hne]; rfl
      rw [← gramMatrix_apply, hgm, mul_zero]
    refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
    · have hi := congrArg (fun q ↦ u (q * P (n + 1) j)) (congrFun heq i)
      simp only [Pi.add_apply, add_mul, map_add, gramMatrix_mulVec_left] at hi
      linarith [hdiag_sum A i j, hoff_sum (by omega : n ≠ n + 1) B i j,
        hprev_ortho (fun m hm ↦ by omega) i j]
    · have hi := congrArg (fun q ↦ u (q * P n j)) (congrFun heq i)
      simp only [Pi.add_apply, add_mul, map_add, gramMatrix_mulVec_left] at hi
      linarith [hoff_sum (by omega : n + 1 ≠ n) A i j, hdiag_sum B i j,
        hprev_ortho (fun m hm ↦ by omega) i j]
  rw [satisfiesO3TR_def, satisfiesGeneral3TR_def] at h h'
  exact ⟨funext fun n ↦ Matrix.ext fun i j ↦
      ((hpair n varX _ _ _ (h n).1).1 i j).trans ((hpair n varX _ _ _ (h' n).1).1 i j).symm,
    funext fun n ↦ Matrix.ext fun i j ↦
      ((hpair n varY _ _ _ (h n).2).1 i j).trans ((hpair n varY _ _ _ (h' n).2).1 i j).symm,
    funext fun n ↦ Matrix.ext fun i j ↦
      ((hpair n varX _ _ _ (h n).1).2 i j).trans ((hpair n varX _ _ _ (h' n).1).2 i j).symm,
    funext fun n ↦ Matrix.ext fun i j ↦
      ((hpair n varY _ _ _ (h n).2).2 i j).trans ((hpair n varY _ _ _ (h' n).2).2 i j).symm⟩

private noncomputable def negVars : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  MvPolynomial.aeval (R := ℝ) ![-varX, -varY]

private theorem negVars_varX : negVars varX = -varX := by
  rw [negVars, varX_def, MvPolynomial.aeval_X]; rfl

private theorem negVars_varY : negVars varY = -varY := by
  rw [negVars, varY_def, MvPolynomial.aeval_X]; rfl

private theorem negVars_monomialBiv (a b : ℕ) :
    negVars (monomialBiv a b) = ((-1 : ℝ) ^ (a + b)) • monomialBiv a b := by
  have hx : (-varX : MvPolynomial (Fin 2) ℝ) = (-1 : ℝ) • varX := by simp
  have hy : (-varY : MvPolynomial (Fin 2) ℝ) = (-1 : ℝ) • varY := by simp
  rw [monomialBiv_def, map_mul, map_pow, map_pow, negVars_varX, negVars_varY, hx, hy,
    smul_pow, smul_pow, smul_mul_smul_comm, ← pow_add]

private theorem coeff_negVars (p : MvPolynomial (Fin 2) ℝ) (s : Fin 2 →₀ ℕ) :
    (negVars p).coeff s = (-1 : ℝ) ^ s.degree * p.coeff s := by
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv p]
  rw [map_sum, MvPolynomial.coeff_sum]
  have hterm : ∀ t : Fin 2 →₀ ℕ,
      (negVars (MvPolynomial.C (p.coeff t) * monomialBiv (t 0) (t 1))).coeff s =
        if t = s then (-1 : ℝ) ^ s.degree * p.coeff s else 0 := fun t ↦ by
    rw [MvPolynomial.C_mul', map_smul, negVars_monomialBiv, smul_smul, MvPolynomial.coeff_smul,
      coeff_monomialBiv, bivExp_eta, smul_eq_mul]
    by_cases hts : t = s
    · subst hts; rw [← degree_eq_add_fin_two]; simp [mul_comm]
    · simp [hts]
  simp only [hterm, Finset.sum_ite_eq']
  by_cases hs : s ∈ p.support
  · simp [hs]
  · rw [MvPolynomial.notMem_support_iff.mp hs]; simp [hs]

private theorem negVars_negVars (p : MvPolynomial (Fin 2) ℝ) : negVars (negVars p) = p := by
  ext s; rw [coeff_negVars, coeff_negVars, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num

private theorem totalDegree_negVars_le (p : MvPolynomial (Fin 2) ℝ) :
    (negVars p).totalDegree ≤ p.totalDegree := by
  rw [MvPolynomial.totalDegree, Finset.sup_le_iff]; intro s hs
  rw [MvPolynomial.mem_support_iff, coeff_negVars] at hs
  exact MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hs))

private theorem apply_negVars_of_centrallySymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    (hcs : IsCentrallySymmetricFunctional u) (p : MvPolynomial (Fin 2) ℝ) :
    u (negVars p) = u p := by
  have hcs' := (isCentrallySymmetricFunctional_def u).mp hcs
  conv_lhs => rw [mvPolynomial_eq_sum_monomialBiv p]
  conv_rhs => rw [mvPolynomial_eq_sum_monomialBiv p]
  rw [map_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun s _ ↦ ?_
  simp only [MvPolynomial.C_mul', map_smul, negVars_monomialBiv]
  rcases Nat.even_or_odd (s 0 + s 1) with hev | hodd
  · rw [hev.neg_one_pow, one_smul]
  · rw [hcs' (s 0) (s 1) hodd, smul_zero, smul_zero]

private theorem negVars_mops_of_centrallySymmetric {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (hcs : IsCentrallySymmetricFunctional u) (n : ℕ) (k : Fin (n + 1)) :
    negVars (Q n k) = (-1 : ℝ) ^ n • Q n k := by
  have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
  let V : Fin (n + 1) → MvPolynomial (Fin 2) ℝ := fun j ↦ (-1 : ℝ) ^ n • negVars (Q n j)
  have hVQ : V = Q n := by
    refine hQ.eq_of_monic_ortho_lt (fun j ↦ ?_) (fun j p hp ↦ ?_)
    · rw [isMonicBivPoly_def]
      refine ⟨(MvPolynomial.totalDegree_smul_le _ _).trans
        ((totalDegree_negVars_le _).trans ((isMonicBivPoly_def n j (Q n j)).mp (hQmon n j)).1),
        fun s hs ↦ ?_⟩
      dsimp only [V]
      have hpow : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      rw [MvPolynomial.coeff_smul, coeff_negVars, hs, smul_eq_mul, ← mul_assoc, hpow, one_mul]
      exact ((isMonicBivPoly_def n j (Q n j)).mp (hQmon n j)).2 s hs
    · dsimp only [V]
      rw [smul_mul_assoc, map_smul, ← negVars_negVars p, ← map_mul negVars,
        apply_negVars_of_centrallySymmetric hcs]
      rw [hQ.isOPS.ortho_of_totalDegree_lt (lt_of_le_of_lt (totalDegree_negVars_le p) hp) j,
        smul_zero]
  have hk' := congrArg (fun q ↦ (-1 : ℝ) ^ n • q) (congrFun hVQ k)
  dsimp only [V] at hk'; rw [smul_smul, ← pow_add, ← two_mul, pow_mul] at hk'
  norm_num at hk'; exact hk'

/-- Parity of a centrally symmetric MOPS: `(Q n k).coeff s = 0` whenever `Odd (n + s.degree)`. -/
theorem IsMOPS.coeff_eq_zero_of_odd_add_degree {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    (hcs : IsCentrallySymmetricFunctional u) {n : ℕ} (k : Fin (n + 1)) {s : Fin 2 →₀ ℕ}
    (hodd : Odd (n + s.degree)) : (Q n k).coeff s = 0 := by
  have h := congrArg (fun q ↦ q.coeff s) (negVars_mops_of_centrallySymmetric hQ hcs n k)
  rw [coeff_negVars, MvPolynomial.coeff_smul, smul_eq_mul] at h
  have hmul := congrArg (fun r : ℝ ↦ (-1 : ℝ) ^ n * r) h
  rw [← mul_assoc, ← pow_add, hodd.neg_one_pow, ← mul_assoc, ← pow_add, ← two_mul, pow_mul] at hmul
  norm_num at hmul; linarith

/-- Central symmetry characterization: for a MOPS `Q` satisfying the monic three-term relations
with `C₁, C₂, D₁, D₂`, `u` is centrally symmetric iff `C₁ n = 0 ∧ C₂ n = 0` for all `n`. -/
theorem isCentrallySymmetricFunctional_iff_M3TR_C_eq_zero
    {u : MvPolynomial (Fin 2) ℝ →ₗ[ℝ] ℝ}
    {Q : ∀ d : ℕ, Fin (d + 1) → MvPolynomial (Fin 2) ℝ} (hQ : IsMOPS u Q)
    {C₁ C₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    {D₁ D₂ : ∀ n : ℕ, Matrix (Fin (n + 1)) (Fin n) ℝ} (hm3 : SatisfiesM3TR Q C₁ C₂ D₁ D₂) :
    IsCentrallySymmetricFunctional u ↔ ∀ n : ℕ, C₁ n = 0 ∧ C₂ n = 0 := by
  constructor
  · intro hcs n
    have hexp := hQ.m3tr_eq_explicit hm3 n
    have hvanish : ∀ (z : MvPolynomial (Fin 2) ℝ), negVars z = -z →
        ∀ i j : Fin (n + 1), u (z * Q n i * Q n j) = 0 := fun z hz i j ↦ by
      have hsym := apply_negVars_of_centrallySymmetric hcs (z * Q n i * Q n j)
      rw [map_mul negVars, map_mul negVars, hz, negVars_mops_of_centrallySymmetric hQ hcs n i,
        negVars_mops_of_centrallySymmetric hQ hcs n j] at hsym
      have halg : (-z) * ((-1 : ℝ) ^ n • Q n i) * ((-1 : ℝ) ^ n • Q n j) =
          -(z * Q n i * Q n j) := by
        rw [mul_smul_comm, mul_smul_comm, smul_mul_assoc, smul_smul, ← pow_add, ← two_mul,
          pow_mul]; norm_num
      rw [halg, map_neg] at hsym; linarith
    have hC1 : Matrix.of (fun i j ↦ u (varX * Q n i * Q n j)) = 0 :=
      Matrix.ext fun i j ↦ hvanish varX negVars_varX i j
    have hC2 : Matrix.of (fun i j ↦ u (varY * Q n i * Q n j)) = 0 :=
      Matrix.ext fun i j ↦ hvanish varY negVars_varY i j
    simp [hexp.1, hexp.2.1, hC1, hC2]
  · intro hC
    have hm3' := (satisfiesGeneral3TR_def Q L1Matrix L2Matrix C₁ C₂ D₁ D₂).mp
      ((satisfiesM3TR_def Q C₁ C₂ D₁ D₂).mp hm3)
    have hQmon := (isMonicPS_def Q).mp hQ.isMonicPS
    have hparity : ∀ n : ℕ, ∀ k : Fin (n + 1), negVars (Q n k) = (-1 : ℝ) ^ n • Q n k := by
      intro n; induction n using Nat.strong_induction_on with
      | ind n ih =>
        cases n with
        | zero =>
          intro k
          rw [(isMonicBivPoly_zero_iff k (Q 0 k)).mp (hQmon 0 k), pow_zero, one_smul, map_one]
        | succ m =>
          intro k
          have hprev : ∀ r : Fin m,
              negVars (prevVec Q m r) = (-1 : ℝ) ^ (m + 1) • prevVec Q m r := by
            cases m with
            | zero => exact fun r ↦ Fin.elim0 r
            | succ l =>
              intro r; rw [prevVec_succ, ih l (by omega) r]
              rw [show (-1 : ℝ) ^ (l + 2) = (-1 : ℝ) ^ l by rw [pow_add]; norm_num]
          have hstep_neg : ∀ (z q : MvPolynomial (Fin 2) ℝ) (r : Fin (m + 1))
              (D : Matrix (Fin (m + 1)) (Fin m) ℝ), negVars z = -z →
              z * Q m r = q + (D.map MvPolynomial.C *ᵥ prevVec Q m) r →
              negVars q = (-1 : ℝ) ^ (m + 1) • q := fun z q r D hz hrel ↦ by
            rw [eq_sub_of_add_eq hrel.symm, map_sub, map_mul, hz, ih m (Nat.lt_succ_self m) r]
            have ht1 : (-z) * ((-1 : ℝ) ^ m • Q m r) = (-1 : ℝ) ^ (m + 1) • (z * Q m r) := by
              rw [mul_smul_comm, neg_mul, smul_neg, ← neg_smul, pow_succ]; congr 1; ring
            have ht2 : negVars ((D.map MvPolynomial.C *ᵥ prevVec Q m) r) =
                (-1 : ℝ) ^ (m + 1) • ((D.map MvPolynomial.C *ᵥ prevVec Q m) r) := by
              simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, Finset.smul_sum]
              exact Finset.sum_congr rfl fun s _ ↦ by
                rw [MvPolynomial.C_mul', map_smul, hprev s, smul_comm]
            rw [ht1, ht2, ← smul_sub]
          refine Fin.cases ?_ (fun j ↦ ?_) k
          · have hx := congrFun (hm3' m).1 0; rw [(hC m).1] at hx
            simp only [Pi.add_apply, L1Matrix_map_mulVec, Fin.castSucc_zero,
              Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.zero_mulVec, add_zero] at hx
            exact hstep_neg varX (Q (m + 1) 0) 0 (D₁ m) negVars_varX hx
          · have hy := congrFun (hm3' m).2 j; rw [(hC m).2] at hy
            simp only [Pi.add_apply, L2Matrix_map_mulVec,
              Matrix.map_zero _ (map_zero MvPolynomial.C), Matrix.zero_mulVec, add_zero] at hy
            exact hstep_neg varY (Q (m + 1) j.succ) j (D₂ m) negVars_varY hy
    have hu_Q : ∀ (d : ℕ) (k : Fin (d + 1)), u (negVars (Q d k)) = u (Q d k) := fun d k ↦ by
      rw [hparity d k, map_smul]
      cases d with
      | zero => simp
      | succ m =>
        have h1 : Q 0 0 = 1 := (isMonicBivPoly_zero_iff 0 (Q 0 0)).mp (hQmon 0 0)
        have hu0 : u (Q (m + 1) k) = 0 := by
          rw [← mul_one (Q (m + 1) k), ← h1]
          have hgm : gramMatrix u Q (m + 1) 0 k 0 = 0 := by
            rw [((isOPS_def u Q).mp hQ.isOPS).2.2 (m + 1) 0 (by omega)]; rfl
          rwa [gramMatrix_apply] at hgm
        rw [hu0, smul_zero]
    rw [isCentrallySymmetricFunctional_def]; intro a b hodd
    have hmem : monomialBiv a b ∈ MvPolynomial.restrictTotalDegree (Fin 2) ℝ (a + b) := by
      rw [MvPolynomial.mem_restrictTotalDegree, totalDegree_monomialBiv]
    rw [← hQ.isOPS.span_eq_restrictTotalDegree (a + b)] at hmem
    have heq_u : u (negVars (monomialBiv a b)) = u (monomialBiv a b) :=
      Submodule.span_induction (by rintro _ ⟨⟨d, k⟩, rfl⟩; exact hu_Q d.val k) (by simp)
        (fun _ _ _ _ hp hq ↦ by rw [map_add, map_add, map_add, hp, hq])
        (fun _ _ _ hp ↦ by rw [map_smul, map_smul, map_smul, hp]) hmem
    rw [negVars_monomialBiv, hodd.neg_one_pow, neg_one_smul, map_neg] at heq_u; linarith

end Papers.arxiv_2310_08239
