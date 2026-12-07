module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Becker, Katharina Rauthmann, Lutz
   Pauli, Philipp Knechtges, "An Eigenvalue-Free Implementation of the Log-Conformation
   Formulation", arXiv:2308.09394 (v2), https://arxiv.org/abs/2308.09394, DOI:
   https://doi.org/10.1016/j.jnnfm.2023.105133. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import PaperLib.RepresentationTheory.GaloisDeformation.MazurTangent
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Papers.arxiv_2308_09394.ScalarFunctions
public import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adjoint Operator Functional Calculus and Spectral Projections

This module formalizes the commutator adjoint operator $\mathrm{ad}\,\mathbf{\Psi}$, the
direct-sum decomposition into symmetric and skew-symmetric matrices, the scaled Frobenius inner
product, the functional calculus identities for $f(\mathrm{ad}\,\mathbf{\Psi})$,
$g(\frac{1}{4}\mathrm{ad}^2\mathbf{\Psi})$, and $h(\frac{1}{4}\mathrm{ad}^2\mathbf{\Psi})$, the
rank-one spectral projection expansion with Stone--Weierstrass polynomial approximation, and the
convergent Bernoulli series expansion of $f(\mathrm{ad}\,\mathbf{\Psi})$ from
`main.tex` (arXiv:2308.09394v2), using standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2308_09394.adOp`, `Papers.arxiv_2308_09394.adMat2`,
  `Papers.arxiv_2308_09394.reshapeMat2`: commutator adjoint operator $\mathrm{ad}\, A$,
  agreement with `LieAlgebra.ad`, and explicit $4\times 4$ matrix representation for $2\times 2$
  matrices (`main.tex:233-250`).
* `Papers.arxiv_2308_09394.isCompl_symmSubmodule_skewSymmSubmodule`,
  `Papers.arxiv_2308_09394.scaledFrobInner`: complementary symmetric and skew-symmetric
  submodules (`Matrix.symmSubmodule`, `Matrix.skewSymmSubmodule` from `MazurTangent`), scaled
  Frobenius inner product $\langle A, B\rangle_{sF} = \frac{1}{2}\mathrm{tr}(A^T B)$, parity
  preservation, and self-adjointness of $\mathrm{ad}\,\Psi$ and $\mathrm{ad}^2\Psi$
  (`main.tex:416-435, 467-478`).
* `Papers.arxiv_2308_09394.frobEquiv`, `Papers.arxiv_2308_09394.adOpE`,
  `Papers.arxiv_2308_09394.cfcAdOp`, `Papers.arxiv_2308_09394.fOpAd`,
  `Papers.arxiv_2308_09394.gOpAd2`, `Papers.arxiv_2308_09394.hOpAd2`: Euclidean transport,
  functional calculus operators, $f(\mathrm{ad}\,\Psi) = g(\frac{1}{4}\mathrm{ad}^2\Psi)$,
  the eigenvalue-free decomposition
  $f(\mathrm{ad}\,\Psi) B = B + \frac{1}{4}\mathrm{ad}\,\Psi\,
  (h(\frac{1}{4}\mathrm{ad}^2\Psi)(\mathrm{ad}\,\Psi\, B))$, and symmetry preservation
  (`main.tex:255-261, 416-454`).
* `Papers.arxiv_2308_09394.projOp`, `Papers.arxiv_2308_09394.cfcAdOp_eq_sum_projOp`,
  `Papers.arxiv_2308_09394.cfcAdOp_eq_limit_polynomial`,
  `Papers.arxiv_2308_09394.hasSum_fOpAd`: rank-one spectral projections, polynomial and
  continuous functional calculus expansions, Stone--Weierstrass approximation, and the convergent
  Bernoulli series expansion when $|\lambda_i - \lambda_j| < 2\pi$ (`main.tex:272-303`).

## Source correspondence

* `main.tex` (Section 2, lines 233–250): `adOp`,
  `adOp_eq_lieAlgebra_ad`, `adMat2`, `reshapeMat2`, `reshapeMat2_adOp`.
* `main.tex` (Section 2, lines 255–303): `projOp`, `adOp_eq_sum_projOp`, `aeval_adOp_eq_sum_projOp`,
  `cfcAdOp_eq_sum_projOp`, `fOpAd_eq_sum_projOp`, `cfcAdOp_eq_limit_polynomial`,
  `hasSum_fOpAd`.
* `main.tex` (Section 3, lines 416–478): `Matrix.symmSubmodule`,
  `Matrix.skewSymmSubmodule`, `isCompl_symmSubmodule_skewSymmSubmodule`, `scaledFrobInner`,
  `frobInner_adOp_left`, `adOp_sq_scaledFrobInner_selfAdjoint`, `fOpAd_eq_gOpAd2`,
  `fOpAd_eq_add_quarter_ad_hOpAd2_ad`, `fOpAd_isSymm_of_isSymm`.
-/

public section

namespace Papers.arxiv_2308_09394

open Filter Matrix Unitary
open scoped InnerProductSpace Matrix.Norms.Frobenius Polynomial Topology

/-! ### 1. Commutator and Adjoint Operator -/

section AdjointOperator

/-- Commutator adjoint operator $\mathrm{ad}\, A(B) = [A, B] = A B - B A$ as a real linear
endomorphism of $n\times n$ matrices (`main.tex:234-237`). -/
noncomputable def adOp {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ where
  toFun B := A * B - B * A
  map_add' B C := by
    simp only [Matrix.mul_add, Matrix.add_mul]
    abel
  map_smul' c B := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_sub, RingHom.id_apply]

/-- Unapplied definitional unfolding of `adOp`. -/
theorem adOp_def {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (adOp A : Matrix n n ℝ → Matrix n n ℝ) = fun B ↦ A * B - B * A := by
  rfl

/-- Pointwise formula `adOp A B = A * B - B * A`. -/
@[simp]
theorem adOp_apply {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    adOp A B = A * B - B * A := by
  rfl

/-- Agreement between `adOp A` and Mathlib's `LieAlgebra.ad ℝ (Matrix n n ℝ) A`. -/
theorem adOp_eq_lieAlgebra_ad {n : Type*} [Fintype n] [DecidableEq n] (A : Matrix n n ℝ) :
    let _ : LieRing (Matrix n n ℝ) := LieRing.ofAssociativeRing
    adOp A = LieAlgebra.ad ℝ (Matrix n n ℝ) A := by
  let _ : LieRing (Matrix n n ℝ) := LieRing.ofAssociativeRing
  ext B i j
  simp [adOp_apply]
  rfl

/-- Expanded formula for the iterated commutator `(adOp A ^ 2) B`. -/
theorem adOp_sq_apply {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℝ) :
    (adOp A ^ 2) B = A ^ 2 * B - (2 : ℝ) • (A * B * A) + B * A ^ 2 := by
  rw [sq, mul_apply_eq_comp, adOp_apply, adOp_apply]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, sq]
  rw [show (2 : ℝ) • (A * (B * A)) = A * (B * A) + A * (B * A) by
    ext i j
    simp [two_mul]]
  abel

/-- Explicit $4\times 4$ matrix representation of $\mathrm{ad}\, A$ for $2\times 2$ real
matrices (`main.tex:245-248`). -/
noncomputable def adMat2 (A : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, -A 1 0, A 0 1, 0;
     -A 0 1, A 0 0 - A 1 1, 0, A 0 1;
     A 1 0, 0, A 1 1 - A 0 0, -A 1 0;
     0, A 1 0, -A 0 1, 0]

/-- Unapplied definitional unfolding of `adMat2`. -/
theorem adMat2_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    adMat2 A =
      !![0, -A 1 0, A 0 1, 0;
         -A 0 1, A 0 0 - A 1 1, 0, A 0 1;
         A 1 0, 0, A 1 1 - A 0 0, -A 1 0;
         0, A 1 0, -A 0 1, 0] := by
  rfl

/-- Row-wise reshaping of a $2\times 2$ matrix into a 4-vector (`main.tex:244, 249`). -/
def reshapeMat2 (B : Matrix (Fin 2) (Fin 2) ℝ) : Fin 4 → ℝ :=
  ![B 0 0, B 0 1, B 1 0, B 1 1]

/-- Unapplied definitional unfolding of `reshapeMat2`. -/
theorem reshapeMat2_def :
    reshapeMat2 = fun B : Matrix (Fin 2) (Fin 2) ℝ ↦ ![B 0 0, B 0 1, B 1 0, B 1 1] := by
  rfl

/-- Pointwise formula for `reshapeMat2`. -/
theorem reshapeMat2_apply (B : Matrix (Fin 2) (Fin 2) ℝ) :
    reshapeMat2 B = ![B 0 0, B 0 1, B 1 0, B 1 1] := by
  rfl

/-- `reshapeMat2` is injective on $2\times 2$ matrices. -/
theorem reshapeMat2_injective : Function.Injective reshapeMat2 := by
  intro B C h
  ext i j
  fin_cases i <;> fin_cases j
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2
  · exact congrFun h 3

/-- Matrix-vector representation identity `reshapeMat2 (adOp A B) = adMat2 A *ᵥ reshapeMat2 B`
for $2\times 2$ matrices (`main.tex:244-249`). -/
theorem reshapeMat2_adOp (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    reshapeMat2 (adOp A B) = adMat2 A *ᵥ reshapeMat2 B := by
  ext i
  rcases i with ⟨k, hk⟩
  obtain rfl | rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  · change reshapeMat2 (adOp A B) 0 = (adMat2 A *ᵥ reshapeMat2 B) 0
    simp [reshapeMat2_apply, adMat2_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]; ring
  · change reshapeMat2 (adOp A B) 1 = (adMat2 A *ᵥ reshapeMat2 B) 1
    simp [reshapeMat2_apply, adMat2_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]; ring
  · change reshapeMat2 (adOp A B) 2 = (adMat2 A *ᵥ reshapeMat2 B) 2
    simp [reshapeMat2_apply, adMat2_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]; ring
  · change reshapeMat2 (adOp A B) 3 = (adMat2 A *ᵥ reshapeMat2 B) 3
    simp [reshapeMat2_apply, adMat2_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fin.sum_univ_four, Fin.sum_univ_two]; ring

end AdjointOperator

/-! ### 2. Symmetric/Skew-Symmetric Subspaces and Scaled Frobenius Inner Product -/

section SubspacesAndInnerProduct

/-- Direct-sum complementarity of symmetric and skew-symmetric real matrices
(`main.tex:416-435`), instantiated from `Matrix.isCompl_skewSymmSubmodule_symmSubmodule`. -/
theorem isCompl_symmSubmodule_skewSymmSubmodule (n : Type*) :
    IsCompl (Matrix.symmSubmodule n ℝ) (Matrix.skewSymmSubmodule n ℝ) :=
  (Matrix.isCompl_skewSymmSubmodule_symmSubmodule (n := n) (by norm_num : IsUnit (2 : ℝ))).symm

/-- Scaled Frobenius inner product $\langle A, B \rangle_{sF} = \frac{1}{2}\mathrm{tr}(A^T B)$
(`main.tex:469`). -/
noncomputable def scaledFrobInner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Aᵀ * B).trace

/-- Unapplied definitional unfolding of `scaledFrobInner`. -/
theorem scaledFrobInner_def {n : Type*} [Fintype n] :
    (scaledFrobInner : Matrix n n ℝ → Matrix n n ℝ → ℝ) =
      fun A B ↦ (1 / 2 : ℝ) * (Aᵀ * B).trace := by
  rfl

/-- Pointwise formula for `scaledFrobInner`. -/
@[simp]
theorem scaledFrobInner_apply {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    scaledFrobInner A B = (1 / 2 : ℝ) * (Aᵀ * B).trace := by
  rfl

/-- Symmetry of `scaledFrobInner`. -/
theorem scaledFrobInner_symm {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    scaledFrobInner A B = scaledFrobInner B A := by
  simp only [scaledFrobInner_apply]
  congr 1
  rw [← Matrix.trace_transpose (Aᵀ * B), Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Relation `scaledFrobInner A B = (1 / 2 : ℝ) * ⟪A, B⟫_ℝ` with the Frobenius inner product
from `TauCeti.Analysis.Matrix.Frobenius`. -/
theorem scaledFrobInner_eq_half_frobInner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    scaledFrobInner A B = (1 / 2 : ℝ) * ⟪A, B⟫_ℝ := by
  rw [scaledFrobInner_apply, Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Symmetric and skew-symmetric matrices are orthogonal under the Frobenius inner product. -/
theorem frobInner_eq_zero_of_isSymm_of_isSkewSymm {n : Type*} [Fintype n] {A B : Matrix n n ℝ}
    (hA : A.IsSymm) (hB : B.IsSkewSymm) : ⟪A, B⟫_ℝ = 0 := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, hA.eq]
  have htr : (A * B).trace = -(A * B).trace := by
    calc
      (A * B).trace = ((A * B)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (Bᵀ * Aᵀ).trace := by rw [Matrix.transpose_mul]
      _ = ((-B) * A).trace := by rw [hB.transpose_eq, hA.eq]
      _ = -(B * A).trace := by rw [Matrix.neg_mul, Matrix.trace_neg]
      _ = -(A * B).trace := by rw [Matrix.trace_mul_comm]
  linarith

/-- For symmetric $\Psi$, $\mathrm{ad}\Psi$ maps symmetric matrices to skew-symmetric
matrices (`main.tex:435`). -/
theorem adOp_mem_skewSymm_of_isSymm {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (hB : B.IsSymm) : (adOp Ψ B).IsSkewSymm := by
  rw [Matrix.isSkewSymm_def, adOp_apply, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_mul, hΨ.eq, hB.eq, neg_sub]

/-- For symmetric $\Psi$, $\mathrm{ad}\Psi$ maps skew-symmetric matrices to symmetric
matrices. -/
theorem adOp_mem_isSymm_of_isSkewSymm {n : Type*} [Fintype n]
    {Ψ B : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (hB : B.IsSkewSymm) : (adOp Ψ B).IsSymm := by
  rw [Matrix.IsSymm, adOp_apply, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul,
    hΨ.eq, hB.transpose_eq, Matrix.neg_mul, Matrix.mul_neg]
  abel

/-- For symmetric $\Psi$, $\mathrm{ad}^2\Psi$ preserves symmetric matrices
(`main.tex:416-417`). -/
theorem adOp_sq_mem_isSymm {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (hB : B.IsSymm) : ((adOp Ψ ^ 2) B).IsSymm := by
  rw [sq, mul_apply_eq_comp]
  exact adOp_mem_isSymm_of_isSkewSymm hΨ (adOp_mem_skewSymm_of_isSymm hΨ hB)

/-- For symmetric $\Psi$, $\mathrm{ad}^2\Psi$ preserves skew-symmetric matrices
(`main.tex:416-417`). -/
theorem adOp_sq_mem_isSkewSymm {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (hB : B.IsSkewSymm) : ((adOp Ψ ^ 2) B).IsSkewSymm := by
  rw [sq, mul_apply_eq_comp]
  exact adOp_mem_skewSymm_of_isSymm hΨ (adOp_mem_isSymm_of_isSkewSymm hΨ hB)

/-- For symmetric $\Psi$, $\mathrm{ad}\Psi$ is self-adjoint with respect to the Frobenius
inner product. -/
theorem frobInner_adOp_left {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (A B : Matrix n n ℝ) : ⟪adOp Ψ A, B⟫_ℝ = ⟪A, adOp Ψ B⟫_ℝ := by
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [adOp_apply, Matrix.transpose_sub, Matrix.transpose_mul, hΨ.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc]
  congr 1
  calc
    (Ψ * (Aᵀ * B)).trace = (Aᵀ * B * Ψ).trace := Matrix.trace_mul_comm Ψ (Aᵀ * B)
    _ = (Aᵀ * (B * Ψ)).trace := by rw [Matrix.mul_assoc]

/-- Self-adjointness of $\mathrm{ad}\Psi$ with respect to `scaledFrobInner`. -/
theorem adOp_scaledFrobInner_selfAdjoint {n : Type*} [Fintype n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (A B : Matrix n n ℝ) :
    scaledFrobInner A (adOp Ψ B) = scaledFrobInner (adOp Ψ A) B := by
  rw [scaledFrobInner_eq_half_frobInner, scaledFrobInner_eq_half_frobInner,
    frobInner_adOp_left hΨ A B]

/-- Self-adjointness of $\mathrm{ad}^2\Psi$ with respect to `scaledFrobInner`
(`main.tex:472-477`). -/
theorem adOp_sq_scaledFrobInner_selfAdjoint {n : Type*} [Fintype n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (A B : Matrix n n ℝ) :
    scaledFrobInner A ((adOp Ψ ^ 2) B) = scaledFrobInner ((adOp Ψ ^ 2) A) B := by
  rw [sq, mul_apply_eq_comp, mul_apply_eq_comp, adOp_scaledFrobInner_selfAdjoint hΨ,
    adOp_scaledFrobInner_selfAdjoint hΨ]

/-- Canonical linear equivalence identifying `Matrix n n ℝ` with `EuclideanSpace ℝ (n × n)`
for the Frobenius inner product. -/
noncomputable def frobEquiv (n : Type*) :
    Matrix n n ℝ ≃ₗ[ℝ] EuclideanSpace ℝ (n × n) where
  toFun A := WithLp.toLp 2 (fun p : n × n ↦ A p.1 p.2)
  map_add' A B := by
    ext ⟨i, j⟩
    rfl
  map_smul' c A := by
    ext ⟨i, j⟩
    rfl
  invFun v := Matrix.of fun i j ↦ v (i, j)
  left_inv A := by
    ext i j
    rfl
  right_inv v := by
    ext ⟨i, j⟩
    rfl

@[simp]
theorem frobEquiv_apply {n : Type*} (A : Matrix n n ℝ) (p : n × n) :
    frobEquiv n A p = A p.1 p.2 := by
  rfl

@[simp]
theorem frobEquiv_symm_apply {n : Type*} (v : EuclideanSpace ℝ (n × n)) (i j : n) :
    (frobEquiv n).symm v i j = v (i, j) := by
  rfl

/-- `frobEquiv` is an isometry from the Frobenius inner product on `Matrix n n ℝ` to
`EuclideanSpace ℝ (n × n)`. -/
theorem inner_frobEquiv_eq_frobInner {n : Type*} [Fintype n] (A B : Matrix n n ℝ) :
    @inner ℝ (EuclideanSpace ℝ (n × n)) _ (frobEquiv n A) (frobEquiv n B) = ⟪A, B⟫_ℝ := by
  rw [PiLp.inner_apply, Fintype.sum_prod_type, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.inner_apply', conj_trivial, frobEquiv_apply, frobEquiv_apply, mul_comm]

/-- `frobEquiv` preserves the Frobenius norm. -/
theorem norm_frobEquiv_eq {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    ‖frobEquiv n A‖ = ‖A‖ := by
  have h1 : ‖frobEquiv n A‖ ^ 2 = @inner ℝ (EuclideanSpace ℝ (n × n)) _
      (frobEquiv n A) (frobEquiv n A) := by
    rw [@real_inner_self_eq_norm_sq (EuclideanSpace ℝ (n × n))]
  have h2 : ‖A‖ ^ 2 = ⟪A, A⟫_ℝ := by
    rw [real_inner_self_eq_norm_sq]
  have hsq : ‖frobEquiv n A‖ ^ 2 = ‖A‖ ^ 2 := by
    rw [h1, h2, inner_frobEquiv_eq_frobInner]
  nlinarith [norm_nonneg (frobEquiv n A), norm_nonneg A]

/-- Transport of `adOp Ψ` to `EuclideanSpace ℝ (n × n)`. -/
noncomputable def adOpE {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ) :
    EuclideanSpace ℝ (n × n) →ₗ[ℝ] EuclideanSpace ℝ (n × n) :=
  (frobEquiv n).toLinearMap ∘ₗ adOp Ψ ∘ₗ (frobEquiv n).symm.toLinearMap

@[simp]
theorem adOpE_apply_frobEquiv {n : Type*} [Fintype n] (Ψ B : Matrix n n ℝ) :
    adOpE Ψ (frobEquiv n B) = frobEquiv n (adOp Ψ B) := by
  simp [adOpE]

/-- For symmetric $\Psi$, `adOpE Ψ` is symmetric on `EuclideanSpace ℝ (n × n)`. -/
theorem adOpE_isSymmetric {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) : (adOpE Ψ).IsSymmetric := by
  intro u v
  let A := (frobEquiv n).symm u
  let B := (frobEquiv n).symm v
  have hu : u = frobEquiv n A := ((frobEquiv n).apply_symm_apply u).symm
  have hv : v = frobEquiv n B := ((frobEquiv n).apply_symm_apply v).symm
  rw [hu, hv, adOpE_apply_frobEquiv, adOpE_apply_frobEquiv,
    inner_frobEquiv_eq_frobInner, inner_frobEquiv_eq_frobInner, frobInner_adOp_left hΨ]

/-- Symmetry of `(1 / 4 : ℝ) • (adOpE Ψ ^ 2)` on `EuclideanSpace ℝ (n × n)`. -/
theorem adOpE_quarter_sq_isSymmetric {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) : ((1 / 4 : ℝ) • (adOpE Ψ ^ 2)).IsSymmetric := by
  intro u v
  simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
  congr 1
  rw [sq, mul_apply_eq_comp, mul_apply_eq_comp, adOpE_isSymmetric hΨ, adOpE_isSymmetric hΨ]

end SubspacesAndInnerProduct

/-! ### 3. Functional Calculus `f(ad Ψ)`, `g(1/4 ad² Ψ)`, and `h(1/4 ad² Ψ)` -/

section FunctionalCalculus

private theorem cfc_congr_op {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {T₁ T₂ : E →ₗ[ℝ] E} (hT₁ : T₁.IsSymmetric)
    (hT₂ : T₂.IsSymmetric) (h : T₁ = T₂) (f : ℝ → ℝ) :
    hT₁.cfc f = hT₂.cfc f := by
  subst h
  rfl

/-- Functional calculus `phi (ad Ψ)` on `Matrix n n ℝ`, defined via `LinearMap.IsSymmetric.cfc`
on `EuclideanSpace ℝ (n × n)` (`main.tex:255-303`). -/
noncomputable def cfcAdOp {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (phi : ℝ → ℝ) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  (frobEquiv n).symm.toLinearMap ∘ₗ (adOpE_isSymmetric hΨ).cfc phi ∘ₗ (frobEquiv n).toLinearMap

theorem cfcAdOp_def {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (phi : ℝ → ℝ) :
    cfcAdOp hΨ phi =
      (frobEquiv n).symm.toLinearMap ∘ₗ (adOpE_isSymmetric hΨ).cfc phi ∘ₗ
        (frobEquiv n).toLinearMap := by
  rfl

@[simp]
theorem cfcAdOp_apply {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (phi : ℝ → ℝ) (B : Matrix n n ℝ) :
    cfcAdOp hΨ phi B = (frobEquiv n).symm ((adOpE_isSymmetric hΨ).cfc phi (frobEquiv n B)) := by
  rfl

/-- Eigenvector action for `cfcAdOp`: if `adOp Ψ B = μ • B`, then `cfcAdOp hΨ phi B = phi μ • B`. -/
theorem cfcAdOp_apply_of_adOp_eq_smul {n : Type*} [Fintype n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (phi : ℝ → ℝ) {B : Matrix n n ℝ} {μ : ℝ}
    (hB : adOp Ψ B = μ • B) :
    cfcAdOp hΨ phi B = phi μ • B := by
  have hE : adOpE Ψ (frobEquiv n B) = μ • frobEquiv n B := by
    rw [adOpE_apply_frobEquiv, hB, map_smul]
  rw [cfcAdOp_apply, (adOpE_isSymmetric hΨ).cfc_apply_of_apply_eq_smul phi hE, map_smul,
    (frobEquiv n).symm_apply_apply, RCLike.ofReal_real_eq_id, id_eq]

theorem cfcAdOp_id {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) : cfcAdOp hΨ _root_.id = adOp Ψ := by
  ext B i j
  rw [cfcAdOp_apply, (adOpE_isSymmetric hΨ).cfc_id, adOpE_apply_frobEquiv,
    (frobEquiv n).symm_apply_apply]

theorem cfcAdOp_one {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) : cfcAdOp hΨ 1 = 1 := by
  ext B i j
  simp [cfcAdOp_apply]

theorem cfcAdOp_const {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (c : ℝ) : cfcAdOp hΨ (fun _ ↦ c) = c • 1 := by
  ext B i j
  simp [cfcAdOp_apply]

theorem cfcAdOp_add {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (phi₁ phi₂ : ℝ → ℝ) :
    cfcAdOp hΨ (phi₁ + phi₂) = cfcAdOp hΨ phi₁ + cfcAdOp hΨ phi₂ := by
  ext B i j
  simp [cfcAdOp_apply, (adOpE_isSymmetric hΨ).cfc_add]

theorem cfcAdOp_mul {n : Type*} [Fintype n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (phi₁ phi₂ : ℝ → ℝ) :
    cfcAdOp hΨ (phi₁ * phi₂) = cfcAdOp hΨ phi₁ * cfcAdOp hΨ phi₂ := by
  ext B i j
  simp [cfcAdOp_apply, (adOpE_isSymmetric hΨ).cfc_mul, mul_apply_eq_comp]

private theorem cfc_adOpE_sq_div_four {n : Type*} [Fintype n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) :
    (adOpE_isSymmetric hΨ).cfc (fun x : ℝ ↦ x ^ 2 / 4) = (1 / 4 : ℝ) • (adOpE Ψ ^ 2) := by
  refine ((adOpE_isSymmetric hΨ).eq_cfc_iff (fun x : ℝ ↦ x ^ 2 / 4)).mpr ?_ |>.symm
  intro μ x hx
  rw [LinearMap.smul_apply, sq, mul_apply_eq_comp, hx, map_smul, hx, smul_smul, smul_smul]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  congr 1
  ring

/-- Operator $f(\mathrm{ad}\Psi)$ defined via the symmetric functional calculus of
`adOp Ψ` (`main.tex:255-261`). -/
noncomputable def fOpAd {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  cfcAdOp hΨ scalarF

/-- Unapplied definitional unfolding of `fOpAd`. -/
theorem fOpAd_def {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) :
    fOpAd Ψ hΨ = cfcAdOp hΨ scalarF := by
  rfl

/-- Pointwise formula for `fOpAd`. -/
@[simp]
theorem fOpAd_apply {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    fOpAd Ψ hΨ B = cfcAdOp hΨ scalarF B := by
  rfl

/-- Operator $g(\frac{1}{4}\mathrm{ad}^2\Psi)$ defined via the symmetric functional
calculus (`main.tex:426`). -/
noncomputable def gOpAd2 {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  (frobEquiv n).symm.toLinearMap ∘ₗ (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarG ∘ₗ
    (frobEquiv n).toLinearMap

/-- Unapplied definitional unfolding of `gOpAd2`. -/
theorem gOpAd2_def {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) :
    gOpAd2 Ψ hΨ =
      (frobEquiv n).symm.toLinearMap ∘ₗ (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarG ∘ₗ
        (frobEquiv n).toLinearMap := by
  rfl

/-- Pointwise formula for `gOpAd2`. -/
@[simp]
theorem gOpAd2_apply {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    gOpAd2 Ψ hΨ B =
      (frobEquiv n).symm ((adOpE_quarter_sq_isSymmetric hΨ).cfc scalarG (frobEquiv n B)) := by
  rfl

/-- Operator $h(\frac{1}{4}\mathrm{ad}^2\Psi)$ defined via the symmetric functional
calculus (`main.tex:439-451`). -/
noncomputable def hOpAd2 {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
  (frobEquiv n).symm.toLinearMap ∘ₗ (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH ∘ₗ
    (frobEquiv n).toLinearMap

/-- Unapplied definitional unfolding of `hOpAd2`. -/
theorem hOpAd2_def {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) :
    hOpAd2 Ψ hΨ =
      (frobEquiv n).symm.toLinearMap ∘ₗ (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH ∘ₗ
        (frobEquiv n).toLinearMap := by
  rfl

/-- Pointwise formula for `hOpAd2`. -/
@[simp]
theorem hOpAd2_apply {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    hOpAd2 Ψ hΨ B =
      (frobEquiv n).symm ((adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH (frobEquiv n B)) := by
  rfl

/-- Identity $f(\mathrm{ad}\Psi) = g(\frac{1}{4}\mathrm{ad}^2\Psi)$
(`main.tex:426`). -/
theorem fOpAd_eq_gOpAd2 {n : Type*} [Fintype n] (Ψ : Matrix n n ℝ)
    (hΨ : Ψ.IsSymm) :
    fOpAd Ψ hΨ = gOpAd2 Ψ hΨ := by
  have hfun : scalarF = scalarG ∘ (fun x : ℝ ↦ x ^ 2 / 4) := by
    funext x
    exact (scalarG_sq_div_four x).symm
  have hcfc : (adOpE_isSymmetric hΨ).cfc scalarF =
      (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarG := by
    rw [hfun, (adOpE_isSymmetric hΨ).cfc_comp]
    exact cfc_congr_op _ _ (cfc_adOpE_sq_div_four hΨ) scalarG
  rw [fOpAd_def, cfcAdOp_def, gOpAd2_def, hcfc]

/-- Eigenvalue-free desingularized decomposition (`eqn:fadpsi_without_eigenvaluedecomposition`,
`main.tex:450-452`):
$f(\mathrm{ad}\Psi)\, B = B + \frac{1}{4} \mathrm{ad}\Psi\,
  \left(h(\frac{1}{4}\mathrm{ad}^2\Psi)\,(\mathrm{ad}\Psi\, B)\right)$. -/
theorem fOpAd_eq_add_quarter_ad_hOpAd2_ad {n : Type*} [Fintype n]
    (Ψ : Matrix n n ℝ) (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    fOpAd Ψ hΨ B = B + (1 / 4 : ℝ) • adOp Ψ (hOpAd2 Ψ hΨ (adOp Ψ B)) := by
  have hfun : scalarF = (1 : ℝ → ℝ) +
      (fun _ ↦ (1 / 4 : ℝ)) * (_root_.id * ((scalarH ∘ (fun x : ℝ ↦ x ^ 2 / 4)) * _root_.id)) := by
    funext x
    simp [scalarF_eq_one_add_mul_scalarH]
    ring
  have hcfc_h : (adOpE_isSymmetric hΨ).cfc (scalarH ∘ (fun x : ℝ ↦ x ^ 2 / 4)) =
      (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH := by
    rw [(adOpE_isSymmetric hΨ).cfc_comp]
    exact cfc_congr_op _ _ (cfc_adOpE_sq_div_four hΨ) scalarH
  have hcfc : (adOpE_isSymmetric hΨ).cfc scalarF =
      1 + (1 / 4 : ℝ) • (adOpE Ψ * ((adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH * adOpE Ψ)) := by
    rw [hfun, (adOpE_isSymmetric hΨ).cfc_add, (adOpE_isSymmetric hΨ).cfc_one,
      (adOpE_isSymmetric hΨ).cfc_mul, (adOpE_isSymmetric hΨ).cfc_const,
      (adOpE_isSymmetric hΨ).cfc_mul, (adOpE_isSymmetric hΨ).cfc_id,
      (adOpE_isSymmetric hΨ).cfc_mul, (adOpE_isSymmetric hΨ).cfc_id, hcfc_h]
    simp only [RCLike.ofReal_real_eq_id, id_eq, smul_mul_assoc, one_mul]
  rw [fOpAd_apply, cfcAdOp_apply, hcfc]
  simp only [LinearMap.add_apply, one_apply_eq_self, LinearMap.smul_apply, mul_apply_eq_comp,
    adOpE_apply_frobEquiv, hOpAd2_apply, map_add, map_smul, (frobEquiv n).symm_apply_apply]
  have hback : ∀ u : EuclideanSpace ℝ (n × n),
      (frobEquiv n).symm (adOpE Ψ u) = adOp Ψ ((frobEquiv n).symm u) := by
    intro u
    simp [adOpE]
  rw [hback]

end FunctionalCalculus

/-! ### 4. Spectral Projections, Stone--Weierstrass, and Bernoulli Series -/

section SpectralProjections

open scoped Nat

/-- Rank-one orthogonal spectral projection $\mathbf{P}_i = \mathbf{e}_i \mathbf{e}_i^T$
associated with Mathlib's ordered orthonormal eigenbasis of a real symmetric matrix $\Psi$
(`main.tex:286`). -/
noncomputable def projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i : n) : Matrix n n ℝ :=
  Matrix.of fun r c ↦
    (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvectorBasis i r *
      (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvectorBasis i c

theorem projOp_def {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i : n) :
    projOp hΨ i =
      Matrix.of fun r c ↦
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvectorBasis i r *
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvectorBasis i c := by
  rfl

@[simp]
theorem projOp_apply {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i r c : n) :
    projOp hΨ i r c =
      (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvectorBasis i r *
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvectorBasis i c := by
  rfl

theorem projOp_isSymm {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i : n) : (projOp hΨ i).IsSymm := by
  ext r c
  simp [mul_comm]

/-- Orthogonality and idempotence $\mathbf{P}_i \mathbf{P}_j = \delta_{ij} \mathbf{P}_i$
(`main.tex:358`). -/
theorem projOp_mul_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i j : n) :
    projOp hΨ i * projOp hΨ j = if i = j then projOp hΨ i else 0 := by
  let hΨ' := Matrix.isHermitian_iff_isSymm.mpr hΨ
  have hortho : ∑ k : n, hΨ'.eigenvectorBasis i k * hΨ'.eigenvectorBasis j k =
      if i = j then (1 : ℝ) else 0 := by
    have h1 := orthonormal_iff_ite.mp hΨ'.eigenvectorBasis.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h1
    simpa [RCLike.star_def, conj_trivial, mul_comm] using h1
  ext r c
  rw [Matrix.mul_apply]
  have hsum : ∑ k : n, projOp hΨ i r k * projOp hΨ j k c =
      (hΨ'.eigenvectorBasis i r * hΨ'.eigenvectorBasis j c) *
        ∑ k : n, hΨ'.eigenvectorBasis i k * hΨ'.eigenvectorBasis j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [projOp_apply]
    ring
  rw [hsum, hortho]
  split_ifs with hij
  · subst hij
    simp [projOp_apply]
  · simp

/-- Completeness $\sum_i \mathbf{P}_i = \mathbf{1}$ (`main.tex:286`). -/
theorem sum_projOp_eq_one {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) :
    ∑ i : n, projOp hΨ i = 1 := by
  let hΨ' := Matrix.isHermitian_iff_isSymm.mpr hΨ
  have hunit : (hΨ'.eigenvectorUnitary : Matrix n n ℝ) *
      star (hΨ'.eigenvectorUnitary : Matrix n n ℝ) = 1 :=
    Unitary.coe_mul_star_self hΨ'.eigenvectorUnitary
  ext r c
  have hrc := congrArg (fun M : Matrix n n ℝ ↦ M r c) hunit
  rw [Matrix.mul_apply] at hrc
  simpa [Matrix.sum_apply, projOp_apply, Matrix.star_apply, RCLike.star_def, conj_trivial,
    Matrix.IsHermitian.eigenvectorUnitary_apply] using hrc

/-- Spectral projection decomposition $\Psi = \sum_i \lambda_i \mathbf{P}_i$ (`main.tex:286`). -/
theorem sum_smul_projOp_eq_self {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) :
    ∑ i : n, (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i • projOp hΨ i = Ψ := by
  let hΨ' := Matrix.isHermitian_iff_isSymm.mpr hΨ
  have hspec := hΨ'.spectral_theorem
  ext r c
  have hrc := congrArg (fun M : Matrix n n ℝ ↦ M r c) hspec
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_assoc, Matrix.mul_apply] at hrc
  simp only [Matrix.diagonal_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
    RCLike.star_def, conj_trivial, Matrix.IsHermitian.eigenvectorUnitary_apply,
    Function.comp_apply, RCLike.ofReal_real_eq_id, id_eq] at hrc
  simp only [Matrix.sum_apply, Matrix.smul_apply, projOp_apply, smul_eq_mul]
  rw [hrc]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Left eigenvector projection identity $\Psi \mathbf{P}_i = \lambda_i \mathbf{P}_i$. -/
theorem self_mul_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i : n) :
    Ψ * projOp hΨ i = (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i • projOp hΨ i := by
  conv_lhs =>
    lhs
    rw [← sum_smul_projOp_eq_self hΨ]
  rw [Finset.sum_mul]
  simp_rw [Matrix.smul_mul, projOp_mul_projOp, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Right eigenvector projection identity $\mathbf{P}_i \Psi = \lambda_i \mathbf{P}_i$. -/
theorem projOp_mul_self {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (i : n) :
    projOp hΨ i * Ψ = (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i • projOp hΨ i := by
  conv_lhs =>
    rhs
    rw [← sum_smul_projOp_eq_self hΨ]
  rw [Finset.mul_sum]
  simp_rw [Matrix.mul_smul, projOp_mul_projOp, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Every sandwich $\mathbf{P}_i B \mathbf{P}_j$ is an eigenvector of $\mathrm{ad}\Psi$
with eigenvalue $\lambda_i - \lambda_j$. -/
theorem adOp_projOp_mul_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) (i j : n) :
    adOp Ψ (projOp hΨ i * B * projOp hΨ j) =
      ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
        (projOp hΨ i * B * projOp hΨ j) := by
  rw [adOp_apply, ← Matrix.mul_assoc Ψ (projOp hΨ i * B) (projOp hΨ j),
    ← Matrix.mul_assoc Ψ (projOp hΨ i) B, self_mul_projOp hΨ i,
    Matrix.mul_assoc (projOp hΨ i * B) (projOp hΨ j) Ψ, projOp_mul_self hΨ j,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, sub_smul]

/-- Completeness expansion $B = \sum_{i, j} \mathbf{P}_i B \mathbf{P}_j$. -/
theorem sum_projOp_mul_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    ∑ i : n, ∑ j : n, projOp hΨ i * B * projOp hΨ j = B := by
  simp_rw [← Finset.mul_sum, sum_projOp_eq_one hΨ, Matrix.mul_one, ← Finset.sum_mul,
    sum_projOp_eq_one hΨ, Matrix.one_mul]

/-- Spectral projection decomposition of $\mathrm{ad}\Psi\, B$ (`main.tex:290-292`). -/
theorem adOp_eq_sum_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    adOp Ψ B =
      ∑ i : n, ∑ j : n,
        ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
          (projOp hΨ i * B * projOp hΨ j) := by
  conv_lhs => rw [← sum_projOp_mul_projOp hΨ B]
  simp_rw [map_sum, adOp_projOp_mul_projOp]

/-- Iterated power expansion $(\mathrm{ad}\Psi)^k B = \sum_{i,j} (\lambda_i - \lambda_j)^k
\mathbf{P}_i B \mathbf{P}_j$. -/
theorem adOp_pow_eq_sum_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (k : ℕ) (B : Matrix n n ℝ) :
    (adOp Ψ ^ k) B =
      ∑ i : n, ∑ j : n,
        ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ k •
          (projOp hΨ i * B * projOp hΨ j) := by
  induction k with
  | zero =>
    simp [sum_projOp_mul_projOp]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, adOp_projOp_mul_projOp, smul_smul, pow_succ', mul_comm]

/-- Polynomial functional calculus expansion $p(\mathrm{ad}\Psi)\, B = \sum_{i,j}
p(\lambda_i - \lambda_j) \mathbf{P}_i B \mathbf{P}_j$ (`main.tex:296-297`). -/
theorem aeval_adOp_eq_sum_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (p : ℝ[X]) (B : Matrix n n ℝ) :
    Polynomial.aeval (adOp Ψ) p B =
      ∑ i : n, ∑ j : n,
        p.eval ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
          (projOp hΨ i * B * projOp hΨ j) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, Polynomial.eval_add, hp, hq, add_smul,
      Finset.sum_add_distrib]
  | monomial k a =>
    rw [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
      LinearMap.smul_apply, adOp_pow_eq_sum_projOp hΨ k B, Finset.smul_sum]
    simp [Finset.smul_sum, smul_smul, Polynomial.eval_monomial]

/-- Spectral projection expansion for `cfcAdOp` (`main.tex:300-303`). -/
theorem cfcAdOp_eq_sum_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (phi : ℝ → ℝ) (B : Matrix n n ℝ) :
    cfcAdOp hΨ phi B =
      ∑ i : n, ∑ j : n,
        phi ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
          (projOp hΨ i * B * projOp hΨ j) := by
  conv_lhs => rw [← sum_projOp_mul_projOp hΨ B]
  simp_rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact cfcAdOp_apply_of_adOp_eq_smul hΨ phi (adOp_projOp_mul_projOp hΨ B i j)

/-- Spectral projection expansion for $f(\mathrm{ad}\Psi)\, B$
(`eqn:firsteigenvallogconf`, `main.tex:300-302`). -/
theorem fOpAd_eq_sum_projOp {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (B : Matrix n n ℝ) :
    fOpAd Ψ hΨ B =
      ∑ i : n, ∑ j : n,
        scalarF ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
          (projOp hΨ i * B * projOp hΨ j) :=
  cfcAdOp_eq_sum_projOp hΨ scalarF B

/-- For symmetric $\Psi$ and even $\varphi$, $\varphi(\mathrm{ad}\Psi)$ preserves
symmetry. -/
theorem cfcAdOp_isSymm_of_even {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) {phi : ℝ → ℝ} (hphi : Function.Even phi) (hB : B.IsSymm) :
    (cfcAdOp hΨ phi B).IsSymm := by
  classical
  rw [Matrix.IsSymm, cfcAdOp_eq_sum_projOp]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
    (projOp_isSymm hΨ _).eq, hB.eq, Matrix.mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hfeq : phi ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j -
      (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i) =
      phi ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) := by
    rw [← neg_sub, hphi]
  rw [hfeq]

/-- Symmetry preservation: $f(\mathrm{ad}\Psi)\, B$ is symmetric whenever $\Psi$ and $B$
are symmetric (`main.tex:416`). -/
theorem fOpAd_isSymm_of_isSymm {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (hB : B.IsSymm) : (fOpAd Ψ hΨ B).IsSymm :=
  cfcAdOp_isSymm_of_even hΨ even_scalarF hB

/-- Symmetry preservation for $g(\frac{1}{4}\mathrm{ad}^2\Psi)$. -/
theorem gOpAd2_isSymm_of_isSymm {n : Type*} [Fintype n] {Ψ B : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm) (hB : B.IsSymm) : (gOpAd2 Ψ hΨ B).IsSymm := by
  rw [← fOpAd_eq_gOpAd2]
  exact fOpAd_isSymm_of_isSymm hΨ hB

/-- Skew-symmetry preservation for $h(\frac{1}{4}\mathrm{ad}^2\Psi)$. -/
theorem hOpAd2_isSkewSymm_of_isSkewSymm {n : Type*} [Fintype n]
    {Ψ B : Matrix n n ℝ} (hΨ : Ψ.IsSymm) (hB : B.IsSkewSymm) :
    (hOpAd2 Ψ hΨ B).IsSkewSymm := by
  classical
  have hcfc : (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH =
      (adOpE_isSymmetric hΨ).cfc (scalarH ∘ (fun x : ℝ ↦ x ^ 2 / 4)) := by
    rw [(adOpE_isSymmetric hΨ).cfc_comp]
    exact (cfc_congr_op _ _ (cfc_adOpE_sq_div_four hΨ) scalarH).symm
  have hEq : hOpAd2 Ψ hΨ B =
      cfcAdOp hΨ (scalarH ∘ (fun x : ℝ ↦ x ^ 2 / 4)) B := by
    rw [hOpAd2_apply, cfcAdOp_apply, hcfc]
  rw [hEq, Matrix.isSkewSymm_def, cfcAdOp_eq_sum_projOp]
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_mul,
    (projOp_isSymm hΨ _).eq, hB.transpose_eq, Matrix.neg_mul, Matrix.mul_neg,
    smul_neg, Finset.sum_neg_distrib, Matrix.mul_assoc]
  rw [neg_inj, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsq : ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j -
      (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i) ^ 2 / 4 =
      ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ 2 / 4 := by ring
  simp only [Function.comp_apply, hsq]

private theorem hasEigenvalue_adOpE_imp {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) {μ : ℝ}
    (hμ : Module.End.HasEigenvalue (adOpE Ψ) μ) :
    ∃ i j : n,
      μ = (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j := by
  obtain ⟨v, hv_mem, hv0⟩ := hμ.exists_hasEigenvector
  have hv_eq : adOpE Ψ v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
  let B : Matrix n n ℝ := (frobEquiv n).symm v
  have hB0 : B ≠ 0 := fun hB ↦ hv0 (by
    have := congrArg (frobEquiv n) hB
    simpa [B] using this)
  have hAdB : adOp Ψ B = μ • B := by
    have := congrArg (frobEquiv n).symm hv_eq
    simpa [adOpE, B] using this
  by_contra! hne
  have hzero : ∀ i j : n, projOp hΨ i * B * projOp hΨ j = 0 := by
    intro i j
    have h1 : projOp hΨ i * adOp Ψ B * projOp hΨ j =
        μ • (projOp hΨ i * B * projOp hΨ j) := by
      rw [hAdB, Matrix.mul_smul, Matrix.smul_mul]
    have h2 : projOp hΨ i * adOp Ψ B * projOp hΨ j =
        ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
          (projOp hΨ i * B * projOp hΨ j) := by
      rw [adOp_apply, Matrix.mul_sub, Matrix.sub_mul,
        ← Matrix.mul_assoc (projOp hΨ i) Ψ B, projOp_mul_self hΨ i,
        ← Matrix.mul_assoc (projOp hΨ i) B Ψ,
        Matrix.mul_assoc (projOp hΨ i * B) Ψ (projOp hΨ j), self_mul_projOp hΨ j]
      simp only [Matrix.smul_mul, Matrix.mul_smul, sub_smul]
    have hsub : (μ - ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j)) •
        (projOp hΨ i * B * projOp hΨ j) = 0 := by
      rw [sub_smul, ← h1, ← h2, sub_self]
    exact (smul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hne i j))
  have hB_eq : B = 0 := by
    rw [← sum_projOp_mul_projOp hΨ B]
    simp [hzero]
  exact hB0 hB_eq

/-- Stone--Weierstrass uniform polynomial approximation of `cfcAdOp hΨ phi` (`main.tex:299`). -/
theorem cfcAdOp_eq_limit_polynomial {n : Type*} [Fintype n] [DecidableEq n]
    {Ψ : Matrix n n ℝ} (hΨ : Ψ.IsSymm) {M : ℝ}
    (hM : ∀ i j : n,
      |(Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j| ≤ M)
    {phi : ℝ → ℝ} (hphi : ContinuousOn phi (Set.Icc (-M) M)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], ∀ B : Matrix n n ℝ,
      ‖cfcAdOp hΨ phi B - Polynomial.aeval (adOp Ψ) p B‖ ≤ ε * ‖B‖ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M phi hphi ε hε
  refine ⟨p, fun B ↦ ?_⟩
  have hpaeval : Polynomial.aeval (adOp Ψ) p B = cfcAdOp hΨ (fun x ↦ p.eval x) B := by
    rw [aeval_adOp_eq_sum_projOp, cfcAdOp_eq_sum_projOp]
  have hdiff : cfcAdOp hΨ phi B - Polynomial.aeval (adOp Ψ) p B =
      (frobEquiv n).symm
        ((adOpE_isSymmetric hΨ).cfc (fun x ↦ phi x - p.eval x) (frobEquiv n B)) := by
    have hsub : (adOpE_isSymmetric hΨ).cfc (fun x ↦ phi x - p.eval x) =
        (adOpE_isSymmetric hΨ).cfc phi - (adOpE_isSymmetric hΨ).cfc (fun x ↦ p.eval x) := by
      refine ((adOpE_isSymmetric hΨ).eq_cfc_iff _).mpr (fun μ x hx ↦ ?_) |>.symm
      rw [LinearMap.sub_apply, (adOpE_isSymmetric hΨ).cfc_apply_of_apply_eq_smul _ hx,
        (adOpE_isSymmetric hΨ).cfc_apply_of_apply_eq_smul _ hx]
      simp only [RCLike.ofReal_real_eq_id, id_eq, ← sub_smul]
    rw [hpaeval, cfcAdOp_apply, cfcAdOp_apply, hsub, LinearMap.sub_apply, map_sub]
  rw [hdiff, ← norm_frobEquiv_eq, (frobEquiv n).apply_symm_apply]
  refine (adOpE_isSymmetric hΨ).norm_cfc_apply_le (fun x ↦ phi x - p.eval x) ?_ (frobEquiv n B)
    |>.trans_eq (by rw [norm_frobEquiv_eq])
  intro μ hμ
  obtain ⟨i, j, rfl⟩ := hasEigenvalue_adOpE_imp hΨ hμ
  have hmem : (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
      (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j ∈ Set.Icc (-M) M :=
    abs_le.mp (hM i j)
  rw [abs_sub_comm]
  exact (hp _ hmem).le

/-- Convergent Bernoulli Taylor series for $f(\mathrm{ad}\Psi)\, B$ when all eigenvalue
differences satisfy $|\lambda_i - \lambda_j| < 2\pi$ (`eqn:taylorfad`, `main.tex:272-279`). -/
theorem hasSum_fOpAd {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm)
    (hspec : ∀ i j : n,
      |(Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j| < 2 * Real.pi)
    (B : Matrix n n ℝ) :
    HasSum
      (fun k : ℕ ↦ ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ)) • (adOp Ψ ^ (2 * k)) B)
      (fOpAd Ψ hΨ B) := by
  have hterm : ∀ i j : n,
      HasSum
        (fun k : ℕ ↦
          ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) *
            ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
              (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ (2 * k)) •
            (projOp hΨ i * B * projOp hΨ j))
        (scalarF ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) •
          (projOp hΨ i * B * projOp hΨ j)) := fun i j ↦
    (hasSum_scalarF (hspec i j)).smul_const (projOp hΨ i * B * projOp hΨ j)
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦ hterm i j
  rw [← fOpAd_eq_sum_projOp hΨ B] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  rw [adOp_pow_eq_sum_projOp hΨ (2 * k) B, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul]

/-- Convergent Bernoulli Taylor series for $g(\frac{1}{4}\mathrm{ad}^2\Psi)\, B$
(`main.tex:431`). -/
theorem hasSum_gOpAd2 {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm)
    (hspec : ∀ i j : n,
      |(Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j| < 2 * Real.pi)
    (B : Matrix n n ℝ) :
    HasSum
      (fun k : ℕ ↦
        ((_root_.bernoulli (2 * k) : ℝ) / ((2 * k)! : ℝ) * 4 ^ k) •
          (((1 / 4 : ℝ) • (adOp Ψ ^ 2)) ^ k) B)
      (gOpAd2 Ψ hΨ B) := by
  rw [← fOpAd_eq_gOpAd2]
  refine (hasSum_fOpAd hΨ hspec B).congr_fun fun k ↦ ?_
  have hpow : (((1 / 4 : ℝ) • (adOp Ψ ^ 2)) ^ k) B =
      ((1 / 4 : ℝ) ^ k) • (adOp Ψ ^ (2 * k)) B := by
    have hsmul : ((1 / 4 : ℝ) • (adOp Ψ ^ 2)) ^ k = ((1 / 4 : ℝ) ^ k) • ((adOp Ψ ^ 2) ^ k) :=
      smul_pow (1 / 4 : ℝ) (adOp Ψ ^ 2) k
    rw [hsmul, ← pow_mul, LinearMap.smul_apply]
  rw [hpow, smul_smul]
  congr 1
  rw [mul_assoc, ← mul_pow, mul_one_div_cancel (by norm_num : (4 : ℝ) ≠ 0), one_pow, mul_one]

/-- Convergent Bernoulli Taylor series for $h(\frac{1}{4}\mathrm{ad}^2\Psi)\, B$
(`eqn:taylorh`, `main.tex:444`). -/
theorem hasSum_hOpAd2 {n : Type*} [Fintype n] [DecidableEq n] {Ψ : Matrix n n ℝ}
    (hΨ : Ψ.IsSymm)
    (hspec : ∀ i j : n,
      |(Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j| < 2 * Real.pi)
    (B : Matrix n n ℝ) :
    HasSum
      (fun k : ℕ ↦
        ((_root_.bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1))! : ℝ) * 4 ^ (k + 1)) •
          (((1 / 4 : ℝ) • (adOp Ψ ^ 2)) ^ k) B)
      (hOpAd2 Ψ hΨ B) := by
  have hcfc : (adOpE_quarter_sq_isSymmetric hΨ).cfc scalarH =
      (adOpE_isSymmetric hΨ).cfc (scalarH ∘ (fun x : ℝ ↦ x ^ 2 / 4)) := by
    rw [(adOpE_isSymmetric hΨ).cfc_comp]
    exact (cfc_congr_op _ _ (cfc_adOpE_sq_div_four hΨ) scalarH).symm
  have hEq : hOpAd2 Ψ hΨ B =
      cfcAdOp hΨ (scalarH ∘ (fun x : ℝ ↦ x ^ 2 / 4)) B := by
    rw [hOpAd2_apply, cfcAdOp_apply, hcfc]
  rw [hEq, cfcAdOp_eq_sum_projOp]
  have hterm : ∀ i j : n,
      HasSum
        (fun k : ℕ ↦
          ((_root_.bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1))! : ℝ) * 4 ^ (k + 1) *
            (((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
              (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ 2 / 4) ^ k) •
            (projOp hΨ i * B * projOp hΨ j))
        (scalarH (((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ 2 / 4) •
          (projOp hΨ i * B * projOp hΨ j)) := by
    intro i j
    have hz : |((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
        (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ 2 / 4| < Real.pi ^ 2 := by
      have hi := hspec i j
      rw [abs_div, abs_sq, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
      have hsq : ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j) ^ 2 < (2 * Real.pi) ^ 2 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg ((Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues i -
          (Matrix.isHermitian_iff_isSymm.mpr hΨ).eigenvalues j)]
      linarith
    exact (hasSum_scalarH hz).smul_const (projOp hΨ i * B * projOp hΨ j)
  have hsum := hasSum_sum (s := Finset.univ) fun i _ ↦
    hasSum_sum (s := Finset.univ) fun j _ ↦ hterm i j
  refine hsum.congr_fun fun k ↦ ?_
  have hpow : (((1 / 4 : ℝ) • (adOp Ψ ^ 2)) ^ k) B =
      ((1 / 4 : ℝ) ^ k) • (adOp Ψ ^ (2 * k)) B := by
    have hsmul : ((1 / 4 : ℝ) • (adOp Ψ ^ 2)) ^ k = ((1 / 4 : ℝ) ^ k) • ((adOp Ψ ^ 2) ^ k) :=
      smul_pow (1 / 4 : ℝ) (adOp Ψ ^ 2) k
    rw [hsmul, ← pow_mul, LinearMap.smul_apply]
  rw [hpow, adOp_pow_eq_sum_projOp hΨ (2 * k) B, Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.smul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_smul, smul_smul, div_pow, div_pow, pow_mul, one_pow]
  congr 1
  ring

end SpectralProjections

end Papers.arxiv_2308_09394
