module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu-Ao Chen, Chengkai Zhu, Keming He,
   Mingrui Jing, Xin Wang, "Virtual Quantum Markov Chains", arXiv:2312.02031,
   https://arxiv.org/abs/2312.02031, DOI: https://doi.org/10.1109/tit.2025.3568128. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.Tensor
public import PaperLib.InformationTheory.QuantumChannel.HermitianPreserving
public import PaperLib.Analysis.OperatorSpace.Choi
public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.LinearAlgebra.TraceNorm.DaySo
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Core Definitions for Virtual Quantum Markov Chains

Tripartite subsystem contractions, partial transposition, block-matrix operators
`Q_B^{(ij)}`, `Q_{BC}^{(ij)}`, `Θ_{B|A}`, `Θ_{BC|A}`, Virtual Quantum Markov Chains (VQMCs),
Quantum Markov Chains (QMCs) and HJPW direct-sum tensor decompositions, optimal sampling overhead
`ν(ρ_{ABC})`, and `ε`-approximate VQMC trace-norm distance on `CStarMatrix`.
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder Kronecker Matrix MatrixOrder

namespace Papers.arxiv_2312_02031

/-! ### 1. Tripartite Reindexing, Contractions, Tensor Extensions, and Partial Transpose -/

section Contractions

/-- Associativity equivalence `(A × B) × C ≃ A × (B × C)` for tripartite systems. -/
def prodAssocEquiv (A B C : Type*) : (A × B) × C ≃ A × (B × C) :=
  Equiv.prodAssoc A B C

theorem prodAssocEquiv_def (A B C : Type*) :
    prodAssocEquiv A B C = Equiv.prodAssoc A B C := by rfl

@[simp] theorem prodAssocEquiv_apply (A B C : Type*) (x : (A × B) × C) :
    prodAssocEquiv A B C x = (x.1.1, (x.1.2, x.2)) := by rfl

@[simp] theorem prodAssocEquiv_symm_apply (A B C : Type*) (y : A × (B × C)) :
    (prodAssocEquiv A B C).symm y = ((y.1, y.2.1), y.2.2) := by rfl

/-- Complex-linear reindexing equivalence between `(A × B) × C` and `A × (B × C)` matrices. -/
def reindexAssoc {R : Type*} [AddCommMonoid R] [Module ℂ R] (A B C : Type*) :
    CStarMatrix ((A × B) × C) ((A × B) × C) R ≃ₗ[ℂ]
      CStarMatrix (A × (B × C)) (A × (B × C)) R :=
  CStarMatrix.reindexₗ ℂ R (prodAssocEquiv A B C) (prodAssocEquiv A B C)

theorem reindexAssoc_def {R : Type*} [AddCommMonoid R] [Module ℂ R] (A B C : Type*) :
    reindexAssoc (R := R) A B C =
      CStarMatrix.reindexₗ ℂ R (prodAssocEquiv A B C) (prodAssocEquiv A B C) := by rfl

@[simp] theorem reindexAssoc_apply {R : Type*} [AddCommMonoid R] [Module ℂ R]
    (A B C : Type*) (X : CStarMatrix ((A × B) × C) ((A × B) × C) R) (p q : A × (B × C)) :
    reindexAssoc A B C X p q = X ((p.1, p.2.1), p.2.2) ((q.1, q.2.1), q.2.2) := by rfl

@[simp] theorem reindexAssoc_symm_apply {R : Type*} [AddCommMonoid R] [Module ℂ R]
    (A B C : Type*) (X : CStarMatrix (A × (B × C)) (A × (B × C)) R) (p q : (A × B) × C) :
    (reindexAssoc A B C).symm X p q = X (p.1.1, (p.1.2, p.2)) (q.1.1, (q.1.2, q.2)) := by rfl

@[simp] theorem trace_reindexAssoc_symm {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    CStarMatrix.trace ((reindexAssoc A B C).symm X) = CStarMatrix.trace X := by
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, reindexAssoc_symm_apply, Fintype.sum_prod_type]

@[simp] theorem reindexAssoc_symm_nonneg_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    0 ≤ (reindexAssoc A B C).symm X ↔ 0 ≤ X := by
  rw [CStarMatrix.nonneg_iff_posSemidef, CStarMatrix.nonneg_iff_posSemidef]
  exact Matrix.posSemidef_submatrix_equiv (prodAssocEquiv A B C)

/-- Partial trace over subsystem `C` taking `A × (B × C)` to `A × B`. -/
def partialTraceC (A B C : Type*) [Fintype C] :
    CStarMatrix (A × (B × C)) (A × (B × C)) ℂ →ₗ[ℂ] CStarMatrix (A × B) (A × B) ℂ :=
  (CStarMatrix.partialTraceRightLinearMap (A × B) C).comp (reindexAssoc A B C).symm.toLinearMap

theorem partialTraceC_def (A B C : Type*) [Fintype C] :
    partialTraceC A B C =
      (CStarMatrix.partialTraceRightLinearMap (A × B) C).comp
        (reindexAssoc A B C).symm.toLinearMap := by rfl

@[simp] theorem partialTraceC_apply (A B C : Type*) [Fintype C]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (p q : A × B) :
    partialTraceC A B C X p q = ∑ c : C, X (p.1, (p.2, c)) (q.1, (q.2, c)) := by
  simp [partialTraceC_def]

@[simp] theorem trace_partialTraceC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    CStarMatrix.trace (partialTraceC A B C X) = CStarMatrix.trace X := by
  rw [partialTraceC_def, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    ← CStarMatrix.toLinearMap_partialTraceRightCP (A × B) C]
  exact (CStarMatrix.trace_partialTraceRightCP (A × B) C _).trans (trace_reindexAssoc_symm X)

theorem partialTraceC_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hX : 0 ≤ X) :
    0 ≤ partialTraceC A B C X := by
  rw [CStarMatrix.nonneg_iff_posSemidef]
  exact (CStarMatrix.nonneg_iff_posSemidef.mp
    ((reindexAssoc_symm_nonneg_iff X).mpr hX)).partialTraceRight

theorem partialTraceC_isDensityMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    CStarMatrix.IsDensityMatrix (partialTraceC A B C ρ) :=
  (CStarMatrix.isDensityMatrix_iff _).mpr
    ⟨partialTraceC_nonneg hρ.nonneg, (trace_partialTraceC ρ).trans hρ.trace_eq_one⟩

@[simp] theorem partialTraceC_conjTranspose {A B C : Type*} [Fintype C]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    (partialTraceC A B C X).conjTranspose = partialTraceC A B C X.conjTranspose := by
  ext p q; simp [CStarMatrix.conjTranspose_apply, star_sum]

/-- Partial trace over subsystem `A` taking `A × (B × C)` to `B × C`. -/
def partialTraceA (A B C : Type*) [Fintype A] :
    CStarMatrix (A × (B × C)) (A × (B × C)) ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ :=
  CStarMatrix.partialTraceLeftLinearMap A (B × C)

theorem partialTraceA_def (A B C : Type*) [Fintype A] :
    partialTraceA A B C = CStarMatrix.partialTraceLeftLinearMap A (B × C) := by rfl

@[simp] theorem partialTraceA_apply (A B C : Type*) [Fintype A]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (p q : B × C) :
    partialTraceA A B C X p q = ∑ a : A, X (a, p) (a, q) := by simp [partialTraceA_def]

@[simp] theorem trace_partialTraceA {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    CStarMatrix.trace (partialTraceA A B C X) = CStarMatrix.trace X :=
  CStarMatrix.trace_partialTraceLeftCP A (B × C) X

/-- Partial trace over subsystem `B` taking `A × B` to `A`. -/
def partialTraceB (A B : Type*) [Fintype B] :
    CStarMatrix (A × B) (A × B) ℂ →ₗ[ℂ] CStarMatrix A A ℂ :=
  CStarMatrix.partialTraceRightLinearMap A B

theorem partialTraceB_def (A B : Type*) [Fintype B] :
    partialTraceB A B = CStarMatrix.partialTraceRightLinearMap A B := by rfl

@[simp] theorem partialTraceB_apply (A B : Type*) [Fintype B]
    (X : CStarMatrix (A × B) (A × B) ℂ) (a a' : A) :
    partialTraceB A B X a a' = ∑ b : B, X (a, b) (a', b) := by simp [partialTraceB_def]

/-- Partial trace over subsystem `B` taking `B × C` to `C`. -/
def partialTraceBOfBC (B C : Type*) [Fintype B] :
    CStarMatrix (B × C) (B × C) ℂ →ₗ[ℂ] CStarMatrix C C ℂ :=
  CStarMatrix.partialTraceLeftLinearMap B C

theorem partialTraceBOfBC_def (B C : Type*) [Fintype B] :
    partialTraceBOfBC B C = CStarMatrix.partialTraceLeftLinearMap B C := by rfl

@[simp] theorem partialTraceBOfBC_apply (B C : Type*) [Fintype B]
    (X : CStarMatrix (B × C) (B × C) ℂ) (c c' : C) :
    partialTraceBOfBC B C X c c' = ∑ b : B, X (b, c) (b, c') := by simp [partialTraceBOfBC_def]

/-- Partial trace over subsystem `A` taking `A × B` to `B`. -/
def partialTraceAOfAB (A B : Type*) [Fintype A] :
    CStarMatrix (A × B) (A × B) ℂ →ₗ[ℂ] CStarMatrix B B ℂ :=
  CStarMatrix.partialTraceLeftLinearMap A B

theorem partialTraceAOfAB_def (A B : Type*) [Fintype A] :
    partialTraceAOfAB A B = CStarMatrix.partialTraceLeftLinearMap A B := by rfl

@[simp] theorem partialTraceAOfAB_apply (A B : Type*) [Fintype A]
    (X : CStarMatrix (A × B) (A × B) ℂ) (b b' : B) :
    partialTraceAOfAB A B X b b' = ∑ a : A, X (a, b) (a, b') := by simp [partialTraceAOfAB_def]

/-- Blockwise extension `id_A ⊗ Φ` of any `ℂ`-linear map `Φ : M_M(ℂ) →ₗ M_N(ℂ)`. -/
def idTensorLinearMap (A : Type*) {M N : Type*}
    (Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) :
    CStarMatrix (A × M) (A × M) ℂ →ₗ[ℂ] CStarMatrix (A × N) (A × N) ℂ where
  toFun X := CStarMatrix.ofMatrix (Matrix.of fun p q ↦
    Φ (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (p.1, ·) (q.1, ·))) p.2 q.2)
  map_add' X Y := by
    ext p q
    change Φ (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (p.1, ·) (q.1, ·)) +
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm Y).submatrix (p.1, ·) (q.1, ·)))
        p.2 q.2 = _
    rw [map_add]; rfl
  map_smul' c X := by
    ext p q
    change Φ (c • CStarMatrix.ofMatrix
      ((CStarMatrix.ofMatrix.symm X).submatrix (p.1, ·) (q.1, ·))) p.2 q.2 = _
    rw [map_smul]; rfl

theorem idTensorLinearMap_def (A : Type*) {M N : Type*}
    (Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) (X : CStarMatrix (A × M) (A × M) ℂ) :
    idTensorLinearMap A Φ X = CStarMatrix.ofMatrix (Matrix.of fun p q ↦
      Φ (CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm X).submatrix (p.1, ·) (q.1, ·))) p.2 q.2) := by rfl

@[simp] theorem idTensorLinearMap_apply (A : Type*) {M N : Type*}
    (Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ)
    (X : CStarMatrix (A × M) (A × M) ℂ) (p q : A × N) :
    idTensorLinearMap A Φ X p q =
      Φ (CStarMatrix.ofMatrix
        ((CStarMatrix.ofMatrix.symm X).submatrix (p.1, ·) (q.1, ·))) p.2 q.2 := by rfl

@[simp] theorem idTensorLinearMap_zero (A M N : Type*) :
    idTensorLinearMap A (0 : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) = 0 := by ext X p q; simp
@[simp] theorem idTensorLinearMap_id (A M : Type*) :
    idTensorLinearMap A (LinearMap.id : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix M M ℂ) =
      LinearMap.id := by ext X p q; simp
@[simp] theorem idTensorLinearMap_add (A : Type*) {M N : Type*}
    (Φ Ψ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) :
    idTensorLinearMap A (Φ + Ψ) = idTensorLinearMap A Φ + idTensorLinearMap A Ψ := by
  ext X p q; simp
@[simp] theorem idTensorLinearMap_sub (A : Type*) {M N : Type*}
    (Φ Ψ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) :
    idTensorLinearMap A (Φ - Ψ) = idTensorLinearMap A Φ - idTensorLinearMap A Ψ := by
  ext X p q; simp
@[simp] theorem idTensorLinearMap_smul (A : Type*) {M N : Type*} (c : ℂ)
    (Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) :
    idTensorLinearMap A (c • Φ) = c • idTensorLinearMap A Φ := by ext X p q; simp
@[simp] theorem idTensorLinearMap_sum {ι : Type*} (s : Finset ι) (A : Type*) {M N : Type*}
    (Φ : ι → CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) :
    idTensorLinearMap A (∑ i ∈ s, Φ i) = ∑ i ∈ s, idTensorLinearMap A (Φ i) := by
  ext X p q
  simp only [idTensorLinearMap_apply, LinearMap.sum_apply, CStarMatrix.sum_apply]

theorem idTensorLinearMap_comp (A : Type*) {M N P : Type*}
    (Ψ : CStarMatrix N N ℂ →ₗ[ℂ] CStarMatrix P P ℂ)
    (Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ) :
    idTensorLinearMap A (Ψ.comp Φ) = (idTensorLinearMap A Ψ).comp (idTensorLinearMap A Φ) := by
  ext X p q; simp only [LinearMap.comp_apply, idTensorLinearMap_apply]; rfl

theorem idTensorLinearMap_kronecker_cp {A M N : Type*} [Fintype A] [Fintype M] [Fintype N]
    (Φ : CStarMatrix M M ℂ →CP CStarMatrix N N ℂ) :
    idTensorLinearMap A Φ.toLinearMap =
      ((QuantumInformation.QuantumChannel.id A).toCP.kronecker Φ).toLinearMap := by
  classical
  ext X ⟨a₁, n₁⟩ ⟨a₂, n₂⟩
  rw [idTensorLinearMap_apply]
  change Φ (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (a₁, ·) (a₂, ·))) n₁ n₂ =
    CompletelyPositiveMap.kroneckerLinearMap
      (CompletelyPositiveMap.id (CStarMatrix A A ℂ)) Φ X (a₁, n₁) (a₂, n₂)
  rw [CompletelyPositiveMap.kroneckerLinearMap_apply]
  have hB :
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (a₁, ·) (a₂, ·)) =
        ∑ i₂ : M, ∑ j₂ : M, X (a₁, i₂) (a₂, j₂) • CStarMatrix.stdBasis i₂ j₂ := by
    simpa using CStarMatrix.matrix_eq_sum_stdBasis
      (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (a₁, ·) (a₂, ·)))
  rw [hB, map_sum]; simp only [map_sum, map_smul, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    smul_eq_mul, CompletelyPositiveMap.id_apply, CStarMatrix.stdBasis_apply]
  rw [Finset.sum_eq_single a₁ _ (fun h ↦ (h (Finset.mem_univ a₁)).elim)]
  · rw [Finset.sum_eq_single a₂ _ (fun h ↦ (h (Finset.mem_univ a₂)).elim)]
    · simp
    · intro j₁ _ hj₁; simp [hj₁]
  · intro i₁ _ hi₁; exact Finset.sum_eq_zero fun j₁ _ ↦ by simp [hi₁]

@[simp] theorem idTensorLinearMap_kronecker_channel {A M N : Type*}
    [Fintype A] [Fintype M] [Fintype N] (Φ : QuantumInformation.QuantumChannel M N) :
    idTensorLinearMap A Φ.toCP.toLinearMap =
      ((QuantumInformation.QuantumChannel.id A).kronecker Φ).toCP.toLinearMap := by
  rw [idTensorLinearMap_kronecker_cp]; simp

theorem isTracePreserving_idTensorLinearMap {A M N : Type*} [Fintype A] [Fintype M] [Fintype N]
    {Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ}
    (hΦ : QuantumInformation.IsTracePreserving Φ) :
    QuantumInformation.IsTracePreserving (idTensorLinearMap A Φ) := by
  intro X
  simp only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have h := hΦ (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (a, ·) (a, ·)))
  simpa only [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply,
    CStarMatrix.ofMatrix_symm_apply, Matrix.submatrix_apply, CStarMatrix.ofMatrix_apply,
    idTensorLinearMap_apply] using h

theorem isHermitianPreserving_idTensorLinearMap (A : Type*) {M N : Type*}
    {Φ : CStarMatrix M M ℂ →ₗ[ℂ] CStarMatrix N N ℂ}
    (hΦ : QuantumInformation.IsHermitianPreserving Φ) :
    QuantumInformation.IsHermitianPreserving (idTensorLinearMap A Φ) := by
  rw [QuantumInformation.isHermitianPreserving_iff_map_star] at hΦ ⊢
  intro X; ext ⟨a, n⟩ ⟨a', n'⟩
  rw [idTensorLinearMap_apply, CStarMatrix.star_apply]
  have hsub : CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (star X)).submatrix (a, ·) (a', ·)) =
      star (CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm X).submatrix (a', ·) (a, ·))) := by
    ext i j; simp [CStarMatrix.star_apply]
  rw [hsub, hΦ, CStarMatrix.star_apply, idTensorLinearMap_apply]

/-- Partial transpose on subsystem `B` of `A × B`: `X^{T_B} (a, b) (a', b') = X (a, b') (a', b)`. -/
def partialTransposeRight {A B : Type*} (X : CStarMatrix (A × B) (A × B) ℂ) :
    CStarMatrix (A × B) (A × B) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun p q ↦ X (p.1, q.2) (q.1, p.2))

theorem partialTransposeRight_def {A B : Type*} (X : CStarMatrix (A × B) (A × B) ℂ) :
    partialTransposeRight X =
      CStarMatrix.ofMatrix (Matrix.of fun p q ↦ X (p.1, q.2) (q.1, p.2)) := by rfl

@[simp] theorem partialTransposeRight_apply {A B : Type*} (X : CStarMatrix (A × B) (A × B) ℂ)
    (p q : A × B) : partialTransposeRight X p q = X (p.1, q.2) (q.1, p.2) := by rfl

@[simp] theorem partialTransposeRight_zero {A B : Type*} :
    partialTransposeRight (0 : CStarMatrix (A × B) (A × B) ℂ) = 0 := by ext; simp
@[simp] theorem partialTransposeRight_add {A B : Type*}
    (X Y : CStarMatrix (A × B) (A × B) ℂ) :
    partialTransposeRight (X + Y) = partialTransposeRight X + partialTransposeRight Y := by
  ext; simp
@[simp] theorem partialTransposeRight_sub {A B : Type*}
    (X Y : CStarMatrix (A × B) (A × B) ℂ) :
    partialTransposeRight (X - Y) = partialTransposeRight X - partialTransposeRight Y := by
  ext; simp
@[simp] theorem partialTransposeRight_smul {A B : Type*} (c : ℂ)
    (X : CStarMatrix (A × B) (A × B) ℂ) :
    partialTransposeRight (c • X) = c • partialTransposeRight X := by ext; simp
@[simp] theorem partialTransposeRight_partialTransposeRight {A B : Type*}
    (X : CStarMatrix (A × B) (A × B) ℂ) :
    partialTransposeRight (partialTransposeRight X) = X := by ext; simp
@[simp] theorem partialTransposeRight_conjTranspose {A B : Type*}
    (X : CStarMatrix (A × B) (A × B) ℂ) :
    (partialTransposeRight X).conjTranspose = partialTransposeRight X.conjTranspose := by
  ext; simp [CStarMatrix.conjTranspose_apply]

theorem isSelfAdjoint_partialTransposeRight {A B : Type*} {X : CStarMatrix (A × B) (A × B) ℂ}
    (hX : IsSelfAdjoint X) : IsSelfAdjoint (partialTransposeRight X) := by
  rw [IsSelfAdjoint, CStarMatrix.star_eq_conjTranspose, partialTransposeRight_conjTranspose,
    ← CStarMatrix.star_eq_conjTranspose, hX.star_eq]

@[simp] theorem partialTransposeRight_kronecker {A B : Type*}
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTransposeRight (CStarMatrix.ofMatrix (X ⊗ₖ Y)) = CStarMatrix.ofMatrix (X ⊗ₖ Yᵀ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩; simp

@[simp] theorem trace_partialTransposeRight {A B : Type*} [Fintype A] [Fintype B]
    (X : CStarMatrix (A × B) (A × B) ℂ) :
    CStarMatrix.trace (partialTransposeRight X) = CStarMatrix.trace X := by
  simp [CStarMatrix.trace_def, Matrix.trace, Matrix.diag_apply]

end Contractions

/-! ### 2. Conditional Block Matrices `Q_B^{(ij)}`, `Q_{BC}^{(ij)}` and `Θ_{B|A}`, `Θ_{BC|A}` -/

section ConditionalBlocks

/-- Conditional block `Q_{BC}^{(ij)} = ⟨i|_A ρ_{ABC} |j⟩_A` on `B × C`. -/
def condBlockBC {A B C : Type*} (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    CStarMatrix (B × C) (B × C) ℂ :=
  CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm ρ).submatrix (i, ·) (j, ·))

theorem condBlockBC_def {A B C : Type*} (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    (i j : A) :
    condBlockBC ρ i j =
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm ρ).submatrix (i, ·) (j, ·)) := by rfl

@[simp] theorem condBlockBC_apply {A B C : Type*}
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) (p q : B × C) :
    condBlockBC ρ i j p q = ρ (i, p) (j, q) := by rfl

@[simp] theorem condBlockBC_zero {A B C : Type*} (i j : A) :
    condBlockBC (0 : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) i j = 0 := by ext; simp
@[simp] theorem condBlockBC_add {A B C : Type*}
    (X Y : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockBC (X + Y) i j = condBlockBC X i j + condBlockBC Y i j := by ext; simp
@[simp] theorem condBlockBC_smul {A B C : Type*} (c : ℂ)
    (X : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockBC (c • X) i j = c • condBlockBC X i j := by ext; simp

theorem condBlockBC_adjoint {A B C : Type*}
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsSelfAdjoint ρ) (i j : A) :
    star (condBlockBC ρ i j) = condBlockBC ρ j i := by
  ext p q
  calc (star (condBlockBC ρ i j)) p q = star (ρ (i, q) (j, p)) := rfl
    _ = (star ρ) (j, p) (i, q) := rfl
    _ = condBlockBC ρ j i p q := by rw [hρ.star_eq]; rfl

/-- Conditional block `Q_B^{(ij)} = Tr_C Q_{BC}^{(ij)} = ⟨i|_A ρ_{AB} |j⟩_A` on `B`. -/
def condBlockB {A B C : Type*} [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) : CStarMatrix B B ℂ :=
  CStarMatrix.partialTraceRightLinearMap B C (condBlockBC ρ i j)

theorem condBlockB_def {A B C : Type*} [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockB ρ i j = CStarMatrix.partialTraceRightLinearMap B C (condBlockBC ρ i j) := by rfl

@[simp] theorem condBlockB_apply {A B C : Type*} [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) (b b' : B) :
    condBlockB ρ i j b b' = ∑ c : C, ρ (i, (b, c)) (j, (b', c)) := by
  simp [condBlockB_def]

theorem condBlockB_eq_block_partialTraceC {A B C : Type*} [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) (b b' : B) :
    condBlockB ρ i j b b' = partialTraceC A B C ρ (i, b) (j, b') := by simp

theorem condBlockB_adjoint {A B C : Type*} [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsSelfAdjoint ρ) (i j : A) :
    star (condBlockB ρ i j) = condBlockB ρ j i := by
  ext b b'
  calc (star (condBlockB ρ i j)) b b' = ∑ c : C, star (ρ (i, (b', c)) (j, (b, c))) := by
        simp [CStarMatrix.star_apply, star_sum]
    _ = ∑ c : C, (star ρ) (j, (b, c)) (i, (b', c)) := rfl
    _ = condBlockB ρ j i b b' := by rw [hρ.star_eq]; simp

/-- Linear block map `Θ_{B|A} : (A × A → ℂ) →ₗ M_B(ℂ)` sending `c ↦ ∑ ij, c ij • Q_B^{(ij)}`. -/
def thetaB {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : (A × A → ℂ) →ₗ[ℂ] CStarMatrix B B ℂ where
  toFun c := ∑ ij : A × A, c ij • condBlockB ρ ij.1 ij.2
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul, Finset.smul_sum]

theorem thetaB_def {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    ⇑(thetaB ρ) = fun c ↦ ∑ ij : A × A, c ij • condBlockB ρ ij.1 ij.2 := by rfl

@[simp] theorem thetaB_apply {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c : A × A → ℂ) :
    thetaB ρ c = ∑ ij : A × A, c ij • condBlockB ρ ij.1 ij.2 := by rfl

/-- Linear block map `Θ_{BC|A} : (A × A → ℂ) →ₗ M_{BC}(ℂ)` sending
`c ↦ ∑ ij, c ij • Q_{BC}^{(ij)}`. -/
def thetaBC {A B C : Type*} [Fintype A]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    (A × A → ℂ) →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ where
  toFun c := ∑ ij : A × A, c ij • condBlockBC ρ ij.1 ij.2
  map_add' _ _ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' _ _ := by simp [smul_smul, Finset.smul_sum]

theorem thetaBC_def {A B C : Type*} [Fintype A]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    ⇑(thetaBC ρ) = fun c ↦ ∑ ij : A × A, c ij • condBlockBC ρ ij.1 ij.2 := by rfl

@[simp] theorem thetaBC_apply {A B C : Type*} [Fintype A]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (c : A × A → ℂ) :
    thetaBC ρ c = ∑ ij : A × A, c ij • condBlockBC ρ ij.1 ij.2 := by rfl

theorem partialTraceRightLinearMap_comp_thetaBC {A B C : Type*} [Fintype A] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    (CStarMatrix.partialTraceRightLinearMap B C).comp (thetaBC ρ) = thetaB ρ := by
  ext c b b'
  simp only [LinearMap.comp_apply, thetaB_apply, thetaBC_apply,
    CStarMatrix.partialTraceRightLinearMap_apply, CStarMatrix.sum_apply, CStarMatrix.smul_apply,
    smul_eq_mul, condBlockBC_apply, condBlockB_apply, Finset.mul_sum]
  exact Finset.sum_comm

@[simp] theorem condBlockBC_idTensorLinearMap_partialTraceC {A B C : Type*} [Fintype C]
    (M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ)
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) :
    condBlockBC (idTensorLinearMap A M (partialTraceC A B C ρ)) i j = M (condBlockB ρ i j) := by
  ext p q
  have hsub :
      CStarMatrix.ofMatrix ((CStarMatrix.ofMatrix.symm (partialTraceC A B C ρ)).submatrix
        (i, ·) (j, ·)) = condBlockB ρ i j := by
    ext b b'; simp
  rw [condBlockBC_apply, idTensorLinearMap_apply, hsub]

theorem idTensorLinearMap_apply_eq_sum_condBlockB {A B C : Type*} [Fintype C]
    (M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ)
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (i j : A) (p q : B × C) :
    idTensorLinearMap A M (partialTraceC A B C ρ) (i, p) (j, q) = M (condBlockB ρ i j) p q := by
  rw [← condBlockBC_idTensorLinearMap_partialTraceC M ρ i j, condBlockBC_apply]

theorem idTensorLinearMap_partialTraceC_eq_iff {A B C : Type*} [Fintype C]
    (M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ)
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    idTensorLinearMap A M (partialTraceC A B C ρ) = ρ ↔
      ∀ i j : A, M (condBlockB ρ i j) = condBlockBC ρ i j := by
  constructor
  · intro h i j; rw [← condBlockBC_idTensorLinearMap_partialTraceC M ρ i j, h]
  · intro h; ext ⟨i, p⟩ ⟨j, q⟩
    rw [idTensorLinearMap_apply_eq_sum_condBlockB, h i j, condBlockBC_apply]

end ConditionalBlocks

/-! ### 3. Virtual Quantum Markov Chains, Quantum Markov Chains, and HJPW Decompositions -/

section VQMCAndQMC

private def quantumChannelConvexComb {ι n k : Type*} [Fintype n] [Fintype k]
    (s : Finset ι) (_ : s.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (N : ι → QuantumInformation.QuantumChannel n k) :
    QuantumInformation.QuantumChannel n k :=
  ⟨CompletelyPositiveMap.sumCP s.attach fun i ↦
      CompletelyPositiveMap.smulNonneg (w i.1) (hw i.1 i.2) (N i.1).toCP,
   fun X ↦ by
     have hval : (CompletelyPositiveMap.sumCP s.attach fun i ↦
         CompletelyPositiveMap.smulNonneg (w i.1) (hw i.1 i.2) (N i.1).toCP).toLinearMap X =
         ∑ i ∈ s.attach, (w i.1 : ℂ) • (N i.1) X := by
       change (CompletelyPositiveMap.sumCP s.attach _) X = _; simp
     rw [hval, CStarMatrix.trace_sum]
     simp only [CStarMatrix.trace_smul, smul_eq_mul, QuantumInformation.QuantumChannel.trace_map]
     rw [← Finset.sum_mul, Finset.sum_attach s (fun i ↦ (w i : ℂ)), ← Complex.ofReal_sum,
       hsum, Complex.ofReal_one, one_mul]⟩

private lemma quantumChannelConvexComb_toLinearMap {ι n k : Type*} [Fintype n] [Fintype k]
    (s : Finset ι) (hs : s.Nonempty) (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i)
    (hsum : ∑ i ∈ s, w i = 1) (N : ι → QuantumInformation.QuantumChannel n k) :
    (quantumChannelConvexComb s hs w hw hsum N).toCP.toLinearMap =
      ∑ i ∈ s, (w i : ℂ) • (N i).toCP.toLinearMap := by
  ext X p q
  have hL : (quantumChannelConvexComb s hs w hw hsum N).toCP.toLinearMap X =
      ∑ i ∈ s.attach, (w i.1 : ℂ) • (N i.1) X := by
    change CompletelyPositiveMap.sumCP s.attach _ X = _; simp
  rw [hL, LinearMap.sum_apply, CStarMatrix.sum_apply, CStarMatrix.sum_apply]
  simp only [CStarMatrix.smul_apply, LinearMap.smul_apply]
  exact Finset.sum_attach s (fun i ↦ (w i : ℂ) • (N i) X p q)

/-- A tripartite state `ρ_{ABC}` is a *virtual quantum Markov chain* (VQMC) in order
`A ↔ B ↔ C` if `ρ_{ABC} = (id_A ⊗ ∑ i, η_i N_i)(Tr_C ρ_{ABC})` for real `η_i` and CPTP `N_i`. -/
def IsVQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧
    ∃ (k : ℕ) (η : Fin k → ℝ) (N : Fin k → QuantumInformation.QuantumChannel B (B × C)),
      idTensorLinearMap A (∑ i : Fin k, (η i : ℂ) • (N i).toCP.toLinearMap)
        (partialTraceC A B C ρ) = ρ

theorem isVQMC_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsVQMC ρ = (CStarMatrix.IsDensityMatrix ρ ∧
      ∃ (k : ℕ) (η : Fin k → ℝ) (N : Fin k → QuantumInformation.QuantumChannel B (B × C)),
        idTensorLinearMap A (∑ i : Fin k, (η i : ℂ) • (N i).toCP.toLinearMap)
          (partialTraceC A B C ρ) = ρ) := by rfl

@[simp] theorem isVQMC_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsVQMC ρ ↔ (0 ≤ ρ ∧ CStarMatrix.trace ρ = 1) ∧
      ∃ (k : ℕ) (η : Fin k → ℝ) (N : Fin k → QuantumInformation.QuantumChannel B (B × C)),
        (∑ i : Fin k, (η i : ℂ) •
          ((QuantumInformation.QuantumChannel.id A).kronecker (N i)).toCP.toLinearMap)
          (partialTraceC A B C ρ) = ρ := by
  simp only [isVQMC_def, CStarMatrix.isDensityMatrix_iff, idTensorLinearMap_sum,
    idTensorLinearMap_smul, idTensorLinearMap_kronecker_channel]

theorem IsVQMC.isDensityMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    CStarMatrix.IsDensityMatrix ρ := hρ.1

theorem isVQMC_of_fintype_sum {ι A B C : Type*} [Fintype ι] [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    (η : ι → ℝ) (N : ι → QuantumInformation.QuantumChannel B (B × C))
    (hrec : idTensorLinearMap A (∑ i : ι, (η i : ℂ) • (N i).toCP.toLinearMap)
      (partialTraceC A B C ρ) = ρ) : IsVQMC ρ := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨hρ, Fintype.card ι, η ∘ e.symm, N ∘ e.symm, ?_⟩
  rw [← hrec]; congr 2
  exact Equiv.sum_comp e.symm fun i ↦ (η i : ℂ) • (N i).toCP.toLinearMap

theorem isVQMC_of_two_channels {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {c₁ c₂ : ℝ} (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C))
    (hrec : idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
      (partialTraceC A B C ρ) = ρ) : IsVQMC ρ := by
  refine ⟨hρ, 2, ![c₁, -c₂], ![N₁, N₂], ?_⟩
  have hsum : (∑ i : Fin 2, (![c₁, -c₂] i : ℂ) • (![N₁, N₂] i).toCP.toLinearMap) =
      (c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap := by
    rw [Fin.sum_univ_two]; simp [sub_eq_add_neg, neg_smul]
  rw [hsum, hrec]

theorem isVQMC_iff_exists_quantumChannel_sub {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsVQMC ρ ↔ CStarMatrix.IsDensityMatrix ρ ∧
      ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C)),
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ c₁ - c₂ = 1 ∧
          idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
            (partialTraceC A B C ρ) = ρ := by
  constructor
  · rintro ⟨hρ, k, η, N, hrec⟩
    have htr_sum : (∑ i : Fin k, η i) = 1 := by
      have htr := congrArg CStarMatrix.trace hrec
      rw [hρ.trace_eq_one, idTensorLinearMap_sum] at htr
      simp only [LinearMap.sum_apply, CStarMatrix.trace_sum, idTensorLinearMap_smul,
        LinearMap.smul_apply, CStarMatrix.trace_smul, smul_eq_mul] at htr
      have hterm (i : Fin k) : CStarMatrix.trace
          (idTensorLinearMap A (N i).toCP.toLinearMap (partialTraceC A B C ρ)) = 1 := by
        rw [isTracePreserving_idTensorLinearMap (N i).isTracePreserving _,
          trace_partialTraceC ρ, hρ.trace_eq_one]
      simp_rw [hterm, mul_one, ← Complex.ofReal_sum] at htr
      exact Complex.ofReal_inj.mp htr
    have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 ↦ by subst hk0; simp at htr_sum
    let sPos : Finset (Fin k) := Finset.univ.filter (fun i ↦ 0 ≤ η i)
    let sNeg : Finset (Fin k) := Finset.univ.filter (fun i ↦ η i < 0)
    let P : ℝ := ∑ i ∈ sPos, η i
    let Q : ℝ := ∑ i ∈ sNeg, (-η i)
    have hP0 : 0 ≤ P := Finset.sum_nonneg fun i hi ↦ (Finset.mem_filter.mp hi).2
    have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun i hi ↦ neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le
    have hsNeg : sNeg = Finset.univ.filter (fun i : Fin k ↦ ¬ 0 ≤ η i) := by
      ext i; simp [sNeg, not_le]
    have hPQ : P - Q = 1 := by
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ 0 ≤ η i) η
      change P + (∑ i ∈ Finset.univ.filter (fun i : Fin k ↦ ¬ 0 ≤ η i), η i) = ∑ i, η i at hs
      rw [← hsNeg, htr_sum] at hs
      have hQeq : Q = -∑ i ∈ sNeg, η i := by simp [Q, Finset.sum_neg_distrib]
      linarith
    have hP_pos : 0 < P := by linarith
    have hsP : sPos.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [P, h] at hP_pos
    let N₁ := quantumChannelConvexComb sPos hsP (fun i ↦ η i / P)
      (fun i hi ↦ div_nonneg (Finset.mem_filter.mp hi).2 hP_pos.le)
      (by rw [← Finset.sum_div]; exact div_self hP_pos.ne') N
    have hN₁ : (P : ℂ) • N₁.toCP.toLinearMap =
        ∑ i ∈ sPos, (η i : ℂ) • (N i).toCP.toLinearMap := by
      rw [quantumChannelConvexComb_toLinearMap, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hP_pos.ne']
    by_cases hQz : Q = 0
    · have hsN_empty : sNeg = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi ↦ by
        have hle : -η i ≤ Q := Finset.single_le_sum
          (fun j hj ↦ neg_nonneg.mpr (Finset.mem_filter.mp hj).2.le) hi
        have hlt : 0 < -η i := neg_pos.mpr (Finset.mem_filter.mp hi).2
        linarith
      refine ⟨hρ, P, 0, N₁, N ⟨0, hk⟩, hP0, le_rfl, by linarith, ?_⟩
      rw [Complex.ofReal_zero, zero_smul, sub_zero, hN₁]
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ 0 ≤ η i)
        (fun i ↦ (η i : ℂ) • (N i).toCP.toLinearMap)
      rw [← hsNeg, hsN_empty, Finset.sum_empty, add_zero] at hs
      rw [hs, hrec]
    · have hQ_pos : 0 < Q := lt_of_le_of_ne hQ0 (Ne.symm hQz)
      have hsN : sNeg.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ by simp [Q, h] at hQ_pos
      let N₂ := quantumChannelConvexComb sNeg hsN (fun i ↦ (-η i) / Q)
        (fun i hi ↦ div_nonneg (neg_nonneg.mpr (Finset.mem_filter.mp hi).2.le) hQ_pos.le)
        (by rw [← Finset.sum_div]; exact div_self hQ_pos.ne') N
      have hN₂ : (Q : ℂ) • N₂.toCP.toLinearMap =
          ∑ i ∈ sNeg, (-(η i : ℂ)) • (N i).toCP.toLinearMap := by
        rw [quantumChannelConvexComb_toLinearMap, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [smul_smul, ← Complex.ofReal_mul, mul_div_cancel₀ _ hQ_pos.ne', Complex.ofReal_neg]
      refine ⟨hρ, P, Q, N₁, N₂, hP0, hQ0, hPQ, ?_⟩
      rw [hN₁, hN₂]
      have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin k ↦ 0 ≤ η i)
        (fun i ↦ (η i : ℂ) • (N i).toCP.toLinearMap)
      rw [← hsNeg] at hs
      have hsub : (∑ i ∈ sPos, (η i : ℂ) • (N i).toCP.toLinearMap) -
          (∑ i ∈ sNeg, (-(η i : ℂ)) • (N i).toCP.toLinearMap) =
          ∑ i : Fin k, (η i : ℂ) • (N i).toCP.toLinearMap := by
        rw [← hs, sub_eq_add_neg, ← Finset.sum_neg_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [neg_smul, neg_neg]
      rw [hsub, hrec]
  · rintro ⟨hρ, c₁, c₂, N₁, N₂, _, _, _, hrec⟩
    exact isVQMC_of_two_channels hρ N₁ N₂ hrec

/-- A tripartite state `ρ_{ABC}` is a *quantum Markov chain* (QMC) in order `A ↔ B ↔ C` if
there exists a CPTP recovery channel `R : B → BC` such that `(id_A ⊗ R)(Tr_C ρ_{ABC}) = ρ_{ABC}`. -/
def IsQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  CStarMatrix.IsDensityMatrix ρ ∧
    ∃ R : QuantumInformation.QuantumChannel B (B × C),
      ((QuantumInformation.QuantumChannel.id A).kronecker R) (partialTraceC A B C ρ) = ρ

theorem isQMC_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsQMC ρ = (CStarMatrix.IsDensityMatrix ρ ∧
      ∃ R : QuantumInformation.QuantumChannel B (B × C),
        ((QuantumInformation.QuantumChannel.id A).kronecker R)
          (partialTraceC A B C ρ) = ρ) := by rfl

@[simp] theorem isQMC_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    IsQMC ρ ↔ (0 ≤ ρ ∧ CStarMatrix.trace ρ = 1) ∧
      ∃ R : QuantumInformation.QuantumChannel B (B × C),
        ((QuantumInformation.QuantumChannel.id A).kronecker R) (partialTraceC A B C ρ) = ρ := by
  simp [isQMC_def, CStarMatrix.isDensityMatrix_iff]

theorem IsQMC.isDensityMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsQMC ρ) :
    CStarMatrix.IsDensityMatrix ρ := hρ.1

theorem IsQMC.isVQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsQMC ρ) : IsVQMC ρ := by
  obtain ⟨hden, R, hR⟩ := hρ
  refine ⟨hden, 1, fun _ ↦ 1, fun _ ↦ R, ?_⟩
  rw [Fintype.sum_unique, Complex.ofReal_one, one_smul, idTensorLinearMap_kronecker_channel]
  exact hR

/-- Equivalence splitting `A × ((Fin l × Fin r) × C)` into `(A × Fin l) × (Fin r × C)`. -/
def hjpwSplitEquiv (A : Type*) (l r : ℕ) (C : Type*) :
    A × ((Fin l × Fin r) × C) ≃ (A × Fin l) × (Fin r × C) where
  toFun p := ((p.1, p.2.1.1), (p.2.1.2, p.2.2))
  invFun q := (q.1.1, ((q.1.2, q.2.1), q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem hjpwSplitEquiv_apply (A : Type*) (l r : ℕ) (C : Type*)
    (p : A × ((Fin l × Fin r) × C)) :
    hjpwSplitEquiv A l r C p = ((p.1, p.2.1.1), (p.2.1.2, p.2.2)) := by rfl

@[simp] theorem hjpwSplitEquiv_symm_apply (A : Type*) (l r : ℕ) (C : Type*)
    (q : (A × Fin l) × (Fin r × C)) :
    (hjpwSplitEquiv A l r C).symm q = (q.1.1, ((q.1.2, q.2.1), q.2.2)) := by rfl

/-- Embeds a product state `ρAL ⊗ ρRC` on `(A × Fin l) × (Fin r × C)` into `A × (B × C)`. -/
def hjpwTerm {A B C : Type*} {l r : ℕ} (V : Matrix B (Fin l × Fin r) ℂ)
    (ρAL : CStarMatrix (A × Fin l) (A × Fin l) ℂ)
    (ρRC : CStarMatrix (Fin r × C) (Fin r × C) ℂ) :
    CStarMatrix (A × (B × C)) (A × (B × C)) ℂ :=
  CStarMatrix.ofMatrix (Matrix.of fun (a, b, c) (a', b', c') ↦
    ∑ x : Fin l, ∑ y : Fin r, ∑ x' : Fin l, ∑ y' : Fin r,
      V b (x, y) * star (V b' (x', y')) * ρAL (a, x) (a', x') * ρRC (y, c) (y', c'))

theorem hjpwTerm_def {A B C : Type*} {l r : ℕ} (V : Matrix B (Fin l × Fin r) ℂ)
    (ρAL : CStarMatrix (A × Fin l) (A × Fin l) ℂ)
    (ρRC : CStarMatrix (Fin r × C) (Fin r × C) ℂ) :
    hjpwTerm V ρAL ρRC = CStarMatrix.ofMatrix (Matrix.of fun (a, b, c) (a', b', c') ↦
      ∑ x : Fin l, ∑ y : Fin r, ∑ x' : Fin l, ∑ y' : Fin r,
        V b (x, y) * star (V b' (x', y')) * ρAL (a, x) (a', x') * ρRC (y, c) (y', c')) := by rfl

@[simp] theorem hjpwTerm_apply {A B C : Type*} {l r : ℕ} (V : Matrix B (Fin l × Fin r) ℂ)
    (ρAL : CStarMatrix (A × Fin l) (A × Fin l) ℂ)
    (ρRC : CStarMatrix (Fin r × C) (Fin r × C) ℂ)
    (a a' : A) (b b' : B) (c c' : C) :
    hjpwTerm V ρAL ρRC (a, (b, c)) (a', (b', c')) =
      ∑ x : Fin l, ∑ y : Fin r, ∑ x' : Fin l, ∑ y' : Fin r,
        V b (x, y) * star (V b' (x', y')) * ρAL (a, x) (a', x') * ρRC (y, c) (y', c') := by rfl

theorem hjpwTerm_eq_conj {A B C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] {l r : ℕ} (V : Matrix B (Fin l × Fin r) ℂ)
    (ρAL : CStarMatrix (A × Fin l) (A × Fin l) ℂ)
    (ρRC : CStarMatrix (Fin r × C) (Fin r × C) ℂ) :
    hjpwTerm V ρAL ρRC = CStarMatrix.ofMatrix
      (((1 : Matrix A A ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix C C ℂ))) *
        ((CStarMatrix.ofMatrix.symm ρAL ⊗ₖ CStarMatrix.ofMatrix.symm ρRC).submatrix
          (hjpwSplitEquiv A l r C) (hjpwSplitEquiv A l r C)) *
        ((1 : Matrix A A ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix C C ℂ)))ᴴ) := by
  ext ⟨a, b, c⟩ ⟨a', b', c'⟩
  have hL (u : A) (v : Fin l × Fin r) (w : C) :
      (((1 : Matrix A A ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix C C ℂ))) *
          ((CStarMatrix.ofMatrix.symm ρAL ⊗ₖ CStarMatrix.ofMatrix.symm ρRC).submatrix
            (hjpwSplitEquiv A l r C) (hjpwSplitEquiv A l r C)))
        (a, b, c) (u, v, w) =
      ∑ x : Fin l, ∑ y : Fin r, V b (x, y) * ρAL (a, x) (u, v.1) * ρRC (y, c) (v.2, w) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply,
      Matrix.submatrix_apply, hjpwSplitEquiv_apply, CStarMatrix.ofMatrix_symm_apply]
    rw [Finset.sum_eq_single a _ (fun h ↦ (h (Finset.mem_univ a)).elim)]
    · refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single c _ (fun h ↦ (h (Finset.mem_univ c)).elim)]
      · simp [mul_assoc]
      · intro s _ hs; simp [Ne.symm hs]
    · intro u' _ hu'
      exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hu']
  rw [hjpwTerm_apply, CStarMatrix.ofMatrix_apply, Matrix.mul_apply]
  simp_rw [Fintype.sum_prod_type, hL, Matrix.conjTranspose_apply, Matrix.kronecker_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single a' _ (fun h ↦ (h (Finset.mem_univ a')).elim)]
  · have hterm (x : Fin l) (y : Fin r) : ∑ w : C,
        (∑ x₀ : Fin l, ∑ y₀ : Fin r,
          V b (x₀, y₀) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, w)) *
          star ((if a' = a' then (1 : ℂ) else 0) * (V b' (x, y) * if c' = w then 1 else 0)) =
        ∑ x₀ : Fin l, ∑ y₀ : Fin r,
          V b (x₀, y₀) * star (V b' (x, y)) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, c') := by
      rw [Finset.sum_eq_single c' _ (fun h ↦ (h (Finset.mem_univ c')).elim)]
      · simp only [↓reduceIte, mul_one, one_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun y₀ _ ↦ by ring
      · intro w _ hw; simp [Ne.symm hw]
    calc ∑ x₀ : Fin l, ∑ y₀ : Fin r, ∑ x : Fin l, ∑ y : Fin r,
          V b (x₀, y₀) * star (V b' (x, y)) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, c')
        = ∑ x : Fin l, ∑ y : Fin r, ∑ x₀ : Fin l, ∑ y₀ : Fin r,
            V b (x₀, y₀) * star (V b' (x, y)) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, c') := by
          trans (∑ x₀ : Fin l, ∑ x : Fin l, ∑ y₀ : Fin r, ∑ y : Fin r,
            V b (x₀, y₀) * star (V b' (x, y)) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, c'))
          · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            trans (∑ x₀ : Fin l, ∑ y : Fin r, ∑ y₀ : Fin r,
              V b (x₀, y₀) * star (V b' (x, y)) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, c'))
            · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ x : Fin l, ∑ y : Fin r, ∑ w : C,
            (∑ x₀ : Fin l, ∑ y₀ : Fin r,
              V b (x₀, y₀) * ρAL (a, x₀) (a', x) * ρRC (y₀, c) (y, w)) *
              star ((if a' = a' then (1 : ℂ) else 0) *
                (V b' (x, y) * if c' = w then 1 else 0)) := by
          refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ (hterm x y).symm
  · intro u _ hu
    exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hu]

theorem hjpwTerm_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {l r : ℕ}
    (V : Matrix B (Fin l × Fin r) ℂ) {ρAL : CStarMatrix (A × Fin l) (A × Fin l) ℂ}
    {ρRC : CStarMatrix (Fin r × C) (Fin r × C) ℂ} (hAL : 0 ≤ ρAL) (hRC : 0 ≤ ρRC) :
    0 ≤ hjpwTerm V ρAL ρRC := by
  classical
  rw [hjpwTerm_eq_conj, CStarMatrix.nonneg_iff_posSemidef, Equiv.symm_apply_apply]
  have hAL' : (CStarMatrix.ofMatrix.symm ρAL).PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hAL
  have hRC' : (CStarMatrix.ofMatrix.symm ρRC).PosSemidef := CStarMatrix.nonneg_iff_posSemidef.mp hRC
  exact ((hAL'.kronecker hRC').submatrix (hjpwSplitEquiv A l r C)).mul_mul_conjTranspose_same
    ((1 : Matrix A A ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix C C ℂ)))

theorem trace_hjpwTerm {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] {l r : ℕ}
    {V : Matrix B (Fin l × Fin r) ℂ} (hV : Vᴴ * V = 1)
    (ρAL : CStarMatrix (A × Fin l) (A × Fin l) ℂ)
    (ρRC : CStarMatrix (Fin r × C) (Fin r × C) ℂ) :
    CStarMatrix.trace (hjpwTerm V ρAL ρRC) = CStarMatrix.trace ρAL * CStarMatrix.trace ρRC := by
  classical
  rw [hjpwTerm_eq_conj, CStarMatrix.trace_ofMatrix]
  let W : Matrix (A × (B × C)) (A × ((Fin l × Fin r) × C)) ℂ :=
    (1 : Matrix A A ℂ) ⊗ₖ (V ⊗ₖ (1 : Matrix C C ℂ))
  have hW : Wᴴ * W = 1 := by
    simp only [W, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hV, Matrix.one_kronecker_one]
  rw [Matrix.trace_mul_cycle, hW, Matrix.one_mul]
  have hsub : ((CStarMatrix.ofMatrix.symm ρAL ⊗ₖ CStarMatrix.ofMatrix.symm ρRC).submatrix
      (hjpwSplitEquiv A l r C) (hjpwSplitEquiv A l r C)).trace =
      (CStarMatrix.ofMatrix.symm ρAL ⊗ₖ CStarMatrix.ofMatrix.symm ρRC).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply]
    exact Equiv.sum_comp (hjpwSplitEquiv A l r C) fun p ↦
      (CStarMatrix.ofMatrix.symm ρAL ⊗ₖ CStarMatrix.ofMatrix.symm ρRC) p p
  rw [hsub, Matrix.trace_kronecker]; rfl

/-- Hayden–Jozsa–Petz–Winter (HJPW) direct-sum tensor-product decomposition of a tripartite state:
`H_B = ⊕_t H_{b^L_t} ⊗ H_{b^R_t}` and `ρ_{ABC} = ⊕_t q_t ρ_{Ab^L_t} ⊗ ρ_{b^R_t C}`. -/
def HasHJPWDecomp {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Prop :=
  let := Classical.decEq B
  ∃ (k : ℕ) (bL bR : Fin k → ℕ)
    (V : ∀ t : Fin k, Matrix B (Fin (bL t) × Fin (bR t)) ℂ) (q : Fin k → ℝ)
    (ρAL : ∀ t : Fin k, CStarMatrix (A × Fin (bL t)) (A × Fin (bL t)) ℂ)
    (ρRC : ∀ t : Fin k, CStarMatrix (Fin (bR t) × C) (Fin (bR t) × C) ℂ),
    (∀ t, (V t)ᴴ * V t = 1) ∧ (∀ t s, t ≠ s → (V t)ᴴ * V s = 0) ∧
    (∑ t, V t * (V t)ᴴ = 1) ∧ (∀ t, 0 ≤ q t) ∧ (∑ t, q t = 1) ∧
    (∀ t, CStarMatrix.IsDensityMatrix (ρAL t)) ∧ (∀ t, CStarMatrix.IsDensityMatrix (ρRC t)) ∧
    ρ = ∑ t : Fin k, (q t : ℂ) • hjpwTerm (V t) (ρAL t) (ρRC t)

theorem hasHJPWDecomp_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    HasHJPWDecomp ρ = (let := Classical.decEq B
      ∃ (k : ℕ) (bL bR : Fin k → ℕ)
        (V : ∀ t : Fin k, Matrix B (Fin (bL t) × Fin (bR t)) ℂ) (q : Fin k → ℝ)
        (ρAL : ∀ t : Fin k, CStarMatrix (A × Fin (bL t)) (A × Fin (bL t)) ℂ)
        (ρRC : ∀ t : Fin k, CStarMatrix (Fin (bR t) × C) (Fin (bR t) × C) ℂ),
        (∀ t, (V t)ᴴ * V t = 1) ∧ (∀ t s, t ≠ s → (V t)ᴴ * V s = 0) ∧
        (∑ t, V t * (V t)ᴴ = 1) ∧ (∀ t, 0 ≤ q t) ∧ (∑ t, q t = 1) ∧
        (∀ t, CStarMatrix.IsDensityMatrix (ρAL t)) ∧
        (∀ t, CStarMatrix.IsDensityMatrix (ρRC t)) ∧
        ρ = ∑ t : Fin k, (q t : ℂ) • hjpwTerm (V t) (ρAL t) (ρRC t)) := by rfl

theorem hasHJPWDecomp_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C] [DecidableEq B]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    HasHJPWDecomp ρ ↔
      ∃ (k : ℕ) (bL bR : Fin k → ℕ)
        (V : ∀ t : Fin k, Matrix B (Fin (bL t) × Fin (bR t)) ℂ) (q : Fin k → ℝ)
        (ρAL : ∀ t : Fin k, CStarMatrix (A × Fin (bL t)) (A × Fin (bL t)) ℂ)
        (ρRC : ∀ t : Fin k, CStarMatrix (Fin (bR t) × C) (Fin (bR t) × C) ℂ),
        (∀ t, (V t)ᴴ * V t = 1) ∧ (∀ t s, t ≠ s → (V t)ᴴ * V s = 0) ∧
        (∑ t, V t * (V t)ᴴ = 1) ∧ (∀ t, 0 ≤ q t) ∧ (∑ t, q t = 1) ∧
        (∀ t, CStarMatrix.IsDensityMatrix (ρAL t)) ∧
        (∀ t, CStarMatrix.IsDensityMatrix (ρRC t)) ∧
        ρ = ∑ t : Fin k, (q t : ℂ) • hjpwTerm (V t) (ρAL t) (ρRC t) := by
  rw [hasHJPWDecomp_def, Subsingleton.elim (Classical.decEq B) ‹DecidableEq B›]

theorem HasHJPWDecomp.isDensityMatrix {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : HasHJPWDecomp ρ) :
    CStarMatrix.IsDensityMatrix ρ := by
  classical
  obtain ⟨k, bL, bR, V, q, ρAL, ρRC, hV, _, _, hq0, hq1, hAL, hRC, rfl⟩ :=
    (hasHJPWDecomp_iff ρ).mp hρ
  refine (CStarMatrix.isDensityMatrix_iff _).mpr ⟨?_, ?_⟩
  · rw [CStarMatrix.nonneg_iff_posSemidef]
    have hsum : CStarMatrix.ofMatrix.symm
        (∑ t : Fin k, (q t : ℂ) • hjpwTerm (V t) (ρAL t) (ρRC t)) =
        ∑ t : Fin k, q t • CStarMatrix.ofMatrix.symm (hjpwTerm (V t) (ρAL t) (ρRC t)) := by
      ext i j
      rw [CStarMatrix.ofMatrix_symm_apply, CStarMatrix.sum_apply, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [CStarMatrix.smul_apply, Matrix.smul_apply, CStarMatrix.ofMatrix_symm_apply,
        Complex.real_smul, smul_eq_mul]
    rw [hsum]
    refine Matrix.posSemidef_sum Finset.univ fun t _ ↦ ?_
    exact (CStarMatrix.nonneg_iff_posSemidef.mp
      (hjpwTerm_nonneg (V t) (hAL t).nonneg (hRC t).nonneg)).smul (hq0 t)
  · simp only [CStarMatrix.trace_sum, CStarMatrix.trace_smul, smul_eq_mul]
    have htr (t : Fin k) : CStarMatrix.trace (hjpwTerm (V t) (ρAL t) (ρRC t)) = 1 := by
      rw [trace_hjpwTerm (hV t), (hAL t).trace_eq_one, (hRC t).trace_eq_one, mul_one]
    simp_rw [htr, mul_one, ← Complex.ofReal_sum, hq1, Complex.ofReal_one]

end VQMCAndQMC

/-! ### 4. Optimal Sampling Overhead and Approximate VQMC Distance -/

section Measures

/-- Set of QPD sampling-overhead costs `c₁ + c₂` for `(c₁ N₁ - c₂ N₂)(ρ_{AB}) = ρ_{ABC}`. -/
def qpdOverheadSet {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Set ℝ :=
  { r : ℝ | ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C)),
      0 ≤ c₁ ∧ 0 ≤ c₂ ∧ r = c₁ + c₂ ∧
      idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
        (partialTraceC A B C ρ) = ρ }

theorem qpdOverheadSet_def {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    qpdOverheadSet ρ =
      { r : ℝ | ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C)),
          0 ≤ c₁ ∧ 0 ≤ c₂ ∧ r = c₁ + c₂ ∧
          idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
            (partialTraceC A B C ρ) = ρ } := by rfl

@[simp] theorem mem_qpdOverheadSet_iff {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (r : ℝ) :
    r ∈ qpdOverheadSet ρ ↔
      ∃ (c₁ c₂ : ℝ) (N₁ N₂ : QuantumInformation.QuantumChannel B (B × C)),
        0 ≤ c₁ ∧ 0 ≤ c₂ ∧ r = c₁ + c₂ ∧
        idTensorLinearMap A ((c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap)
          (partialTraceC A B C ρ) = ρ := by rfl

/-- Exponential sampling overhead `2^{ν(ρ)} = inf { c₁ + c₂ }`. -/
def expSamplingOverhead {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  sInf (qpdOverheadSet ρ)

theorem expSamplingOverhead_def {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    expSamplingOverhead ρ = sInf (qpdOverheadSet ρ) := by rfl

/-- Optimal sampling overhead `ν(ρ) = log₂ inf { c₁ + c₂ }` (Definition 2). -/
def samplingOverhead {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  Real.logb 2 (expSamplingOverhead ρ)

theorem samplingOverhead_def {A B C : Type*} [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    samplingOverhead ρ = Real.logb 2 (expSamplingOverhead ρ) := by rfl

theorem one_le_of_mem_qpdOverheadSet {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ)
    {r : ℝ} (hr : r ∈ qpdOverheadSet ρ) : 1 ≤ r := by
  obtain ⟨c₁, c₂, N₁, N₂, _, hc₂, rfl, hrec⟩ := hr
  have h1 := isTracePreserving_idTensorLinearMap N₁.isTracePreserving (partialTraceC A B C ρ)
  have h2 := isTracePreserving_idTensorLinearMap N₂.isTracePreserving (partialTraceC A B C ρ)
  rw [trace_partialTraceC, hρ.trace_eq_one] at h1 h2
  have htr := congrArg CStarMatrix.trace hrec
  rw [hρ.trace_eq_one, idTensorLinearMap_sub, idTensorLinearMap_smul, idTensorLinearMap_smul,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.smul_apply, CStarMatrix.trace_sub,
    CStarMatrix.trace_smul, CStarMatrix.trace_smul, smul_eq_mul, smul_eq_mul, h1, h2, mul_one,
    mul_one, ← Complex.ofReal_sub] at htr
  have hsub : c₁ - c₂ = 1 := Complex.ofReal_inj.mp htr
  linarith

theorem bddBelow_qpdOverheadSet {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    BddBelow (qpdOverheadSet ρ) :=
  ⟨1, fun _ hr ↦ one_le_of_mem_qpdOverheadSet hρ hr⟩

theorem qpdOverheadSet_nonempty_of_isVQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    (qpdOverheadSet ρ).Nonempty := by
  obtain ⟨_, c₁, c₂, N₁, N₂, hc₁, hc₂, _, hrec⟩ := (isVQMC_iff_exists_quantumChannel_sub ρ).mp hρ
  exact ⟨c₁ + c₂, c₁, c₂, N₁, N₂, hc₁, hc₂, rfl, hrec⟩

theorem one_le_expSamplingOverhead {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    1 ≤ expSamplingOverhead ρ :=
  le_csInf (qpdOverheadSet_nonempty_of_isVQMC hρ)
    fun _ hr ↦ one_le_of_mem_qpdOverheadSet hρ.isDensityMatrix hr

theorem samplingOverhead_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    0 ≤ samplingOverhead ρ :=
  Real.logb_nonneg (by norm_num) (one_le_expSamplingOverhead hρ)

theorem two_rpow_samplingOverhead {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    (2 : ℝ) ^ samplingOverhead ρ = expSamplingOverhead ρ :=
  Real.rpow_logb (by norm_num) (by norm_num)
    (lt_of_lt_of_le one_pos (one_le_expSamplingOverhead hρ))

/-- Set of trace-norm distances `‖(id_A ⊗ M)(Tr_C ρ_{ABC}) - ρ_{ABC}‖₁` over HPTP `M`. -/
def approxVQMCDistSet {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : Set ℝ :=
  { d : ℝ | ∃ M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
      QuantumInformation.IsHPTP M ∧
      d = (CStarMatrix.ofMatrix.symm
        (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm }

theorem approxVQMCDistSet_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    approxVQMCDistSet ρ =
      { d : ℝ | ∃ M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
          QuantumInformation.IsHPTP M ∧
          d = (CStarMatrix.ofMatrix.symm
            (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm } := by rfl

@[simp] theorem mem_approxVQMCDistSet_iff {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) (d : ℝ) :
    d ∈ approxVQMCDistSet ρ ↔
      ∃ M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ,
        QuantumInformation.IsHPTP M ∧
        d = (CStarMatrix.ofMatrix.symm
          (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm := by rfl

/-- Approximate VQMC distance `min_{M ∈ HPTP(B, BC)} ‖(id_A ⊗ M)(ρ_{AB}) - ρ_{ABC}‖₁` (Def 3). -/
def approxVQMCDist {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : ℝ :=
  sInf (approxVQMCDistSet ρ)

theorem approxVQMCDist_def {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) :
    approxVQMCDist ρ = sInf (approxVQMCDistSet ρ) := by rfl

theorem bddBelow_approxVQMCDistSet {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : BddBelow (approxVQMCDistSet ρ) :=
  ⟨0, fun _ ⟨_, _, hd⟩ ↦ hd ▸ Matrix.traceNorm_nonneg _⟩

theorem approxVQMCDistSet_nonempty {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : CStarMatrix.IsDensityMatrix ρ) :
    (approxVQMCDistSet ρ).Nonempty := by
  classical
  obtain ⟨_, b₀, c₀⟩ := hρ.nonempty
  let N := QuantumInformation.QuantumChannel.replace (n := B) (k := B × C)
    (CStarMatrix.stdBasis (b₀, c₀) (b₀, c₀)) (CStarMatrix.isDensityMatrix_pure_stdBasis (b₀, c₀))
  exact ⟨_, N.toCP.toLinearMap, N.isHPTP, rfl⟩

theorem approxVQMCDist_nonneg {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ) : 0 ≤ approxVQMCDist ρ :=
  Real.sInf_nonneg fun _ ⟨_, _, hd⟩ ↦ hd ▸ Matrix.traceNorm_nonneg _

theorem approxVQMCDist_le_traceNorm {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ)
    {M : CStarMatrix B B ℂ →ₗ[ℂ] CStarMatrix (B × C) (B × C) ℂ}
    (hM : QuantumInformation.IsHPTP M) :
    approxVQMCDist ρ ≤
      (CStarMatrix.ofMatrix.symm (idTensorLinearMap A M (partialTraceC A B C ρ) - ρ)).traceNorm :=
  csInf_le (bddBelow_approxVQMCDistSet ρ) ⟨M, hM, rfl⟩

theorem approxVQMCDist_eq_zero_of_isVQMC {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    {ρ : CStarMatrix (A × (B × C)) (A × (B × C)) ℂ} (hρ : IsVQMC ρ) :
    approxVQMCDist ρ = 0 := by
  obtain ⟨_, c₁, c₂, N₁, N₂, _, _, hc, hrec⟩ := (isVQMC_iff_exists_quantumChannel_sub ρ).mp hρ
  let M := (c₁ : ℂ) • N₁.toCP.toLinearMap - (c₂ : ℂ) • N₂.toCP.toLinearMap
  have hM : QuantumInformation.IsHPTP M := N₁.isHPTP.sub_smul N₂.isHPTP hc
  have hle : approxVQMCDist ρ ≤ 0 := by
    calc approxVQMCDist ρ ≤ _ := approxVQMCDist_le_traceNorm ρ hM
      _ = 0 := by
        rw [hrec, sub_self]
        change (0 : Matrix (A × (B × C)) (A × (B × C)) ℂ).traceNorm = 0
        exact Matrix.traceNorm_zero
  exact le_antisymm hle (approxVQMCDist_nonneg ρ)

end Measures

end Papers.arxiv_2312_02031

