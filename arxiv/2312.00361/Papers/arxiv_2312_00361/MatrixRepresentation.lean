module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anjali, Fahed Zulfeqarr, Akhil Prakash, and
   Prabhat Kumar, "Matrix representations of linear transformations on bicomplex space",
   arXiv:2312.00361 (v1), https://arxiv.org/abs/2312.00361v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2312_00361.IdempotentProductMaps

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Matrix Representations of Linear Transformations on Bicomplex Space

This module formalizes the idempotent method for representing bicomplex linear maps in
$L_1^{nm} \times_e L_1^{nm}$ by $m \times n$ bicomplex matrices with respect to ordered bases of
$\mathbb{C}^n$ and $\mathbb{C}^m$, together with the resulting $\mathbb{C}$-linear and
$\mathbb{C}$-algebra isomorphisms, kernel and range splittings, rank and nullity formulas,
invertibility and non-singularity criteria for linear maps and bicomplex matrices, and worked
examples from `arXiv:2312.00361v1`.

## Main declarations

- `Bicomplex.idemLinMapToMatrix`, `Bicomplex.idemToMatrix`, `Bicomplex.idemEndoToMatrix`,
  `Bicomplex.idemLinMapEndoToMatrix`: the idempotent matrix representation
  $[T]^{\mathcal{B}_1}_{\mathcal{B}_2} = e_1 [T_1]^{\mathcal{B}_1}_{\mathcal{B}_2} +
  e_2 [T_2]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of $T = e_1 T_1 + e_2 T_2 \in L_1^{nm} \times_e
  L_1^{nm}$ and its single-basis operator specialization $[T]_{\mathcal{B}}$.
- `Bicomplex.bicomplexCoord`, `Bicomplex.bicomplexCoordEquiv`,
  `Bicomplex.bicomplexCoord_idemLinMap`, `Bicomplex.bicomplexCoord_idemToMatrix`: bicomplex
  coordinate vectors with respect to an ordered basis of $\mathbb{C}^n$ and the matrix-vector
  evaluation identity $[T(\xi)]_{\mathcal{B}_2} = [T]^{\mathcal{B}_1}_{\mathcal{B}_2}
  [\xi]_{\mathcal{B}_1}$ for linear systems in $\mathbb{C}_2^n$.
- `Bicomplex.exampleMap₁`, `Bicomplex.exampleMap₂`, `Bicomplex.exampleBasis₁`,
  `Bicomplex.exampleBasis₂`, `Bicomplex.toMatrix_exampleMap₁`, `Bicomplex.toMatrix_exampleMap₂`,
  `Bicomplex.idemLinMapToMatrix_example`: the explicit $3 \times 2$ worked example of the
  idempotent matrix representation.
- `Bicomplex.idemToMatrix_add`, `Bicomplex.idemToMatrix_smul`,
  `Bicomplex.idemToMatrixLinearEquiv`, `Bicomplex.nonempty_idemLinSubspace_linearEquiv_matrix`:
  $\mathbb{C}$-linearity of $[T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ and the $\mathbb{C}$-linear
  isomorphism $(L_1^{nm} \times_e L_1^{nm}) \simeq_{\mathbb{C}} \mathbb{C}_2^{m \times n}$.
- `Bicomplex.ker_idemLinMap_eq_idemProdSubmodule`,
  `Bicomplex.range_idemLinMap_eq_idemProdSubmodule`, `Bicomplex.rangeIdemLinMapBasis`,
  `Bicomplex.finrank_range_idemLinMap`, `Bicomplex.finrank_ker_idemLinMap`: kernel and range
  idempotent product splittings $\ker(e_1 T_1 + e_2 T_2) = \ker T_1 \times_e \ker T_2$ and
  $\mathrm{Im}(e_1 T_1 + e_2 T_2) = \mathrm{Im}\, T_1 \times_e \mathrm{Im}\, T_2$, explicit range
  basis lift, and additive rank and nullity formulas.
- `Bicomplex.IsInvertibleLinearMap`, `Bicomplex.IsNonsingularLinearMap`, `Bicomplex.linearMapInv`,
  `Bicomplex.isInvertibleLinearMap_idemLinMap_iff`, `Bicomplex.linearMapInv_idemLinMap`,
  `Bicomplex.isNonsingularLinearMap_idemLinMap_iff`: invertibility and non-singularity of linear
  maps, componentwise characterizations for $e_1 T_1 + e_2 T_2$, and the inverse formula
  $(e_1 T_1 + e_2 T_2)^{-1} = e_1 T_1^{-1} + e_2 T_2^{-1}$.
- `Bicomplex.idemLinMapToMatrix_comp`, `Bicomplex.idemToMatrix_comp`,
  `Bicomplex.idemEndoToMatrix_comp`, `Bicomplex.idemEndoSubalgebra`,
  `Bicomplex.idemEndoToMatrixAlgEquiv`: multiplicativity
  $[S \circ T]^{\mathcal{B}_1}_{\mathcal{B}_3} =
  [S]^{\mathcal{B}_2}_{\mathcal{B}_3} [T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ and the bundled
  $\mathbb{C}$-algebra isomorphism $(L_1^{nn} \times_e L_1^{nn}) \simeq_{\mathbb{C}}
  \mathbb{C}_2^{n \times n}$.
- `Bicomplex.IsInvertibleMatrix`, `Bicomplex.IsNonsingularBicomplexMatrix`,
  `Bicomplex.det_bicomplex_eq_idem`, `Bicomplex.isInvertibleMatrix_bicomplex_iff`,
  `Bicomplex.isNonsingularBicomplexMatrix_iff`,
  `Bicomplex.isInvertibleLinearMap_iff_isInvertibleMatrix_idemEndoToMatrix`,
  `Bicomplex.isInvertibleLinearMap_iff_exists_matrix_mul_eq_one`: invertibility and non-singularity
  of bicomplex matrices and the equivalence between invertibility of $T$ and invertibility of its
  matrix representation.
- `Bicomplex.benchmarkMap₁`, `Bicomplex.benchmarkMap₂`, `Bicomplex.benchmarkInvMatrix`,
  `Bicomplex.benchmark_joint_satisfiability`, `Bicomplex.singularBenchmarkMatrix`: non-degenerate
  $n = 2$ positive and negative sanity benchmarks.

## Source correspondence

Corresponds to Section 4 ("Relationship between bicomplex linear map and matrix", lines 421–685) of
`main.tex` (`arXiv:2312.00361v1`):

- Idempotent method matrix representation, single-basis operator notation, and linear systems
  bridge (`main.tex` lines 429–442, `\label{methodl}`, `\label{matrixrepre}`):
  `Bicomplex.idemLinMapToMatrix`, `Bicomplex.idemToMatrix`, `Bicomplex.idemEndoToMatrix`,
  `Bicomplex.idemLinMapEndoToMatrix`, `Bicomplex.idemToMatrix_idemLinMap`,
  `Bicomplex.matMinus_idemToMatrix`, `Bicomplex.matPlus_idemToMatrix`,
  `Bicomplex.matMinus_idemLinMapToMatrix`, `Bicomplex.matPlus_idemLinMapToMatrix`,
  `Bicomplex.idemEndoToMatrix_eq`, `Bicomplex.idemEndoToMatrix_id`,
  `Bicomplex.idemLinMapEndoToMatrix_id`, `Bicomplex.bicomplexCoord`,
  `Bicomplex.bicomplexCoordEquiv`, `Bicomplex.bicomplexCoord_idemLinMap`,
  `Bicomplex.bicomplexCoord_idemToMatrix`, `Bicomplex.idemToMatrix_mulVec_bicomplexCoord_eq_iff`.
- Explicit $3 \times 2$ matrix representation example (`main.tex` lines 445–465):
  `Bicomplex.exampleMap₁`, `Bicomplex.exampleMap₂`, `Bicomplex.exampleBasis₁`,
  `Bicomplex.exampleBasis₂`, `Bicomplex.toMatrix_exampleMap₁`, `Bicomplex.toMatrix_exampleMap₂`,
  `Bicomplex.idemLinMapToMatrix_example`, `Bicomplex.idemToMatrix_example`.
- Linearity of matrix representation and isomorphism $(L_1^{nm} \times_e L_1^{nm}) \cong
  \mathbb{C}_2^{m \times n}$ (`main.tex` lines 468–505): `Bicomplex.idemLinMapToMatrix_add`,
  `Bicomplex.idemLinMapToMatrix_smul`, `Bicomplex.idemToMatrix_add`,
  `Bicomplex.idemToMatrix_smul`, `Bicomplex.idemToMatrixLinearEquiv`,
  `Bicomplex.nonempty_idemLinSubspace_linearEquiv_matrix`.
- Kernel, range, rank, and nullity of $e_1 T_1 + e_2 T_2$ (`main.tex` lines 509–582,
  `\label{Kernel}`, `\label{rang}`): `Bicomplex.ker_idemLinMap_eq_idemProdSubmodule`,
  `Bicomplex.coe_ker_idemLinMap`, `Bicomplex.range_idemLinMap_eq_idemProdSubmodule`,
  `Bicomplex.coe_range_idemLinMap`, `Bicomplex.ker_idemLinSubspace_eq_idemProdSubmodule`,
  `Bicomplex.coe_ker_idemLinSubspace`, `Bicomplex.range_idemLinSubspace_eq_idemProdSubmodule`,
  `Bicomplex.coe_range_idemLinSubspace`, `Bicomplex.idemProdSubmoduleBasis`,
  `Bicomplex.rangeIdemLinMapBasis`, `Bicomplex.finrank_range_idemLinMap`,
  `Bicomplex.finrank_range_idemLinSubspace`, `Bicomplex.finrank_range_add_finrank_ker_idemLinMap`,
  `Bicomplex.finrank_ker_idemLinMap`, `Bicomplex.finrank_ker_idemLinSubspace`.
- Invertible and non-singular linear maps and their idempotent splittings (`main.tex` lines
  585–622, `\label{theorem3.6}`): `Bicomplex.IsInvertibleLinearMap`,
  `Bicomplex.IsNonsingularLinearMap`, `Bicomplex.isInvertibleLinearMap_iff_bijective`,
  `Bicomplex.isNonsingularLinearMap_iff_injective`,
  `Bicomplex.existsUnique_linearMap_inv_of_isInvertibleLinearMap`, `Bicomplex.linearMapInv`,
  `Bicomplex.linearMapInv_spec`, `Bicomplex.linearMapInv_eq`,
  `Bicomplex.finrank_eq_of_isInvertibleLinearMap`,
  `Bicomplex.isInvertibleLinearMap_idemLinMap_iff`, `Bicomplex.bijective_idemLinMap_iff`,
  `Bicomplex.linearMapInv_idemLinMap`, `Bicomplex.idemLinearEquiv`,
  `Bicomplex.isNonsingularLinearMap_idemLinMap_iff`, `Bicomplex.injective_idemLinMap_iff`,
  `Bicomplex.ker_idemLinMap_eq_bot_iff`.
- Matrix representation of a composition and square operator algebra (`main.tex` lines 624–649,
  `\label{theorem3.8}`, `\label{specialcase2}`): `Bicomplex.idemLinMapToMatrix_comp`,
  `Bicomplex.idemToMatrix_comp`, `Bicomplex.idemLinMapEndoToMatrix_comp`,
  `Bicomplex.idemEndoToMatrix_comp`, `Bicomplex.idemEndoSubalgebra`,
  `Bicomplex.idemEndoToMatrixAlgEquiv`.
- Invertible and non-singular bicomplex matrices and matrix-invertibility criterion for linear
  operators (`main.tex` lines 651–685, `\label{remark3}`; note that line 668 writes
  $L_1^{nm} \times_e L_1^{nm}$ alongside a single basis $\mathcal{B}$ of $\mathbb{C}_1^n$ and the
  single-basis operator matrix $[T]_{\mathcal{B}}$ of `\label{matrixrepre}`, so both the
  single-basis square operator theorem on $L_1^{nn} \times_e L_1^{nn}$ and the rectangular
  two-basis generalization on $L_1^{nm} \times_e L_1^{nm}$ are formalized):
  `Bicomplex.IsInvertibleMatrix`, `Bicomplex.isInvertibleMatrix_iff_isUnit`,
  `Bicomplex.IsNonsingularBicomplexMatrix`, `Bicomplex.det_bicomplex_eq_idem`,
  `Bicomplex.det_e₁_smul_add_e₂_smul`, `Bicomplex.isUnit_bicomplex_matrix_iff`,
  `Bicomplex.isUnit_e₁_smul_embedMat_add_e₂_smul_embedMat_iff`,
  `Bicomplex.isInvertibleMatrix_bicomplex_iff`,
  `Bicomplex.e₁_smul_embedMat_add_e₂_smul_embedMat_inv`,
  `Bicomplex.bicomplex_matrix_inv_eq_idem`, `Bicomplex.isNonsingularBicomplexMatrix_iff`,
  `Bicomplex.isNonsingularBicomplexMatrix_e₁_smul_add_e₂_smul_iff`,
  `Bicomplex.isNonsingularBicomplexMatrix_iff_isInvertibleMatrix`,
  `Bicomplex.isInvertibleLinearMap_iff_isInvertibleMatrix_idemEndoToMatrix`,
  `Bicomplex.isInvertibleLinearMap_idemLinMap_iff_isUnit_idemLinMapEndoToMatrix`,
  `Bicomplex.idemEndoToMatrix_linearMapInv`,
  `Bicomplex.isNonsingularLinearMap_iff_isNonsingularBicomplexMatrix_idemEndoToMatrix`,
  `Bicomplex.isInvertibleLinearMap_iff_exists_matrix_mul_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00361

namespace Bicomplex

open scoped Matrix

/-! ### 1. Idempotent method matrix representation and coordinate-vector bridge -/

section IdemToMatrixDefs

variable {m n : ℕ} (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ))
  (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))

/-- The idempotent-method matrix representation
$[e_1 T_1 + e_2 T_2]^{\mathcal{B}_1}_{\mathcal{B}_2} =
e_1 [T_1]^{\mathcal{B}_1}_{\mathcal{B}_2} + e_2 [T_2]^{\mathcal{B}_1}_{\mathcal{B}_2} \in
\mathbb{C}_2^{m \times n}$ of a pair of $\mathbb{C}$-linear maps $T_1, T_2 \in L_1^{nm}$ with
respect to ordered bases $\mathcal{B}_1$ of $\mathbb{C}^n$ and $\mathcal{B}_2$ of
$\mathbb{C}^m$. -/
noncomputable def idemLinMapToMatrix (T₁ T₂ : ComplexVecHom m n) :
    Matrix (Fin m) (Fin n) Bicomplex :=
  e₁ • embedMat (LinearMap.toMatrix b₁ b₂ T₁) + e₂ • embedMat (LinearMap.toMatrix b₁ b₂ T₂)

lemma idemLinMapToMatrix_def (T₁ T₂ : ComplexVecHom m n) :
    idemLinMapToMatrix b₁ b₂ T₁ T₂ =
      e₁ • embedMat (LinearMap.toMatrix b₁ b₂ T₁) +
        e₂ • embedMat (LinearMap.toMatrix b₁ b₂ T₂) := rfl

@[simp] theorem matMinus_idemLinMapToMatrix (T₁ T₂ : ComplexVecHom m n) :
    matMinus (idemLinMapToMatrix b₁ b₂ T₁ T₂) = LinearMap.toMatrix b₁ b₂ T₁ := by
  rw [idemLinMapToMatrix_def, map_add, matMinus_smul_bicomplex, matMinus_smul_bicomplex,
    idemMinus_e₁, one_smul, matMinus_embedMat, idemMinus_e₂, zero_smul, add_zero]

@[simp] theorem matPlus_idemLinMapToMatrix (T₁ T₂ : ComplexVecHom m n) :
    matPlus (idemLinMapToMatrix b₁ b₂ T₁ T₂) = LinearMap.toMatrix b₁ b₂ T₂ := by
  rw [idemLinMapToMatrix_def, map_add, matPlus_smul_bicomplex, matPlus_smul_bicomplex,
    idemPlus_e₁, zero_smul, zero_add, idemPlus_e₂, one_smul, matPlus_embedMat]

@[simp] theorem idemLinMapToMatrix_zero : idemLinMapToMatrix b₁ b₂ 0 0 = 0 := by
  rw [idemLinMapToMatrix_def, map_zero, map_zero, smul_zero, smul_zero, add_zero]

@[simp] theorem idemLinMapToMatrix_eq_iff {T₁ T₂ S₁ S₂ : ComplexVecHom m n} :
    idemLinMapToMatrix b₁ b₂ T₁ T₂ = idemLinMapToMatrix b₁ b₂ S₁ S₂ ↔ T₁ = S₁ ∧ T₂ = S₂ := by
  rw [idemLinMapToMatrix_def, idemLinMapToMatrix_def,
    e₁_smul_embedMat_add_e₂_smul_embedMat_eq_iff,
    (LinearMap.toMatrix b₁ b₂).injective.eq_iff, (LinearMap.toMatrix b₁ b₂).injective.eq_iff]

@[simp] theorem idemLinMapToMatrix_eq_zero_iff {T₁ T₂ : ComplexVecHom m n} :
    idemLinMapToMatrix b₁ b₂ T₁ T₂ = 0 ↔ T₁ = 0 ∧ T₂ = 0 := by
  rw [← idemLinMapToMatrix_zero b₁ b₂, idemLinMapToMatrix_eq_iff]

/-- The idempotent-method matrix representation $[T]^{\mathcal{B}_1}_{\mathcal{B}_2} \in
\mathbb{C}_2^{m \times n}$ of an element $T \in L_1^{nm} \times_e L_1^{nm}$ with respect to ordered
bases $\mathcal{B}_1$ of $\mathbb{C}^n$ and $\mathcal{B}_2$ of $\mathbb{C}^m$, extracted directly
via the choice-free component projections `Bicomplex.idemFst` and `Bicomplex.idemSnd`. -/
noncomputable def idemToMatrix (T : ↥(idemLinSubspace m n)) : Matrix (Fin m) (Fin n) Bicomplex :=
  idemLinMapToMatrix b₁ b₂ (idemFst T.1) (idemSnd T.1)

lemma idemToMatrix_def (T : ↥(idemLinSubspace m n)) :
    idemToMatrix b₁ b₂ T = idemLinMapToMatrix b₁ b₂ (idemFst T.1) (idemSnd T.1) := rfl

@[simp] theorem idemToMatrix_idemLinMap (T₁ T₂ : ComplexVecHom m n) :
    idemToMatrix b₁ b₂ ⟨idemLinMap T₁ T₂, idemLinMap_mem_idemLinSubspace T₁ T₂⟩ =
      e₁ • embedMat (LinearMap.toMatrix b₁ b₂ T₁) +
        e₂ • embedMat (LinearMap.toMatrix b₁ b₂ T₂) := by
  rw [idemToMatrix_def, idemFst_idemLinMap, idemSnd_idemLinMap, idemLinMapToMatrix_def]

/-- Agreement between `Bicomplex.idemToMatrix` on `idemLinMap T₁ T₂` and
`Bicomplex.idemLinMapToMatrix`. -/
theorem idemToMatrix_idemLinMap_eq_idemLinMapToMatrix (T₁ T₂ : ComplexVecHom m n) :
    idemToMatrix b₁ b₂ ⟨idemLinMap T₁ T₂, idemLinMap_mem_idemLinSubspace T₁ T₂⟩ =
      idemLinMapToMatrix b₁ b₂ T₁ T₂ := by
  rw [idemToMatrix_idemLinMap, idemLinMapToMatrix_def]

@[simp] theorem matMinus_idemToMatrix (T : ↥(idemLinSubspace m n)) :
    matMinus (idemToMatrix b₁ b₂ T) = LinearMap.toMatrix b₁ b₂ (idemFst T.1) := by
  rw [idemToMatrix_def, matMinus_idemLinMapToMatrix]

@[simp] theorem matPlus_idemToMatrix (T : ↥(idemLinSubspace m n)) :
    matPlus (idemToMatrix b₁ b₂ T) = LinearMap.toMatrix b₁ b₂ (idemSnd T.1) := by
  rw [idemToMatrix_def, matPlus_idemLinMapToMatrix]

@[simp] theorem idemToMatrix_zero : idemToMatrix b₁ b₂ 0 = 0 := by
  rw [idemToMatrix_def, Submodule.coe_zero, map_zero, map_zero, idemLinMapToMatrix_zero]

@[simp] theorem idemToMatrix_eq_iff {T S : ↥(idemLinSubspace m n)} :
    idemToMatrix b₁ b₂ T = idemToMatrix b₁ b₂ S ↔ T = S := by
  rw [idemToMatrix_def, idemToMatrix_def, idemLinMapToMatrix_eq_iff]
  refine ⟨fun ⟨h₁, h₂⟩ ↦ Subtype.ext ?_, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩
  rw [← idemLinMap_idemFst_idemSnd_coe T, ← idemLinMap_idemFst_idemSnd_coe S, h₁, h₂]

end IdemToMatrixDefs

section IdemEndoToMatrixDefs

variable {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))

/-- Single-basis square matrix representation $[T]_{\mathcal{B}} = [T]^{\mathcal{B}}_{\mathcal{B}}
\in \mathbb{C}_2^{n \times n}$ of an operator $T \in L_1^{nn} \times_e L_1^{nn}$ with respect to an
ordered basis $\mathcal{B}$ of $\mathbb{C}^n$. -/
noncomputable def idemEndoToMatrix (T : ↥(idemLinSubspace n n)) :
    Matrix (Fin n) (Fin n) Bicomplex :=
  idemToMatrix b b T

/-- Componentwise single-basis square matrix representation
$[e_1 T_1 + e_2 T_2]_{\mathcal{B}} = e_1 [T_1]_{\mathcal{B}} + e_2 [T_2]_{\mathcal{B}} \in
\mathbb{C}_2^{n \times n}$ for $T_1, T_2 \in L_1^{nn}$. -/
noncomputable def idemLinMapEndoToMatrix (T₁ T₂ : ComplexVecHom n n) :
    Matrix (Fin n) (Fin n) Bicomplex :=
  idemLinMapToMatrix b b T₁ T₂

lemma idemEndoToMatrix_def (T : ↥(idemLinSubspace n n)) :
    idemEndoToMatrix b T = idemToMatrix b b T := rfl

lemma idemLinMapEndoToMatrix_def (T₁ T₂ : ComplexVecHom n n) :
    idemLinMapEndoToMatrix b T₁ T₂ = idemLinMapToMatrix b b T₁ T₂ := rfl

/-- Explicit decomposition $[T]_{\mathcal{B}} = e_1 [T_1]_{\mathcal{B}} + e_2 [T_2]_{\mathcal{B}}$
for an operator $T \in L_1^{nn} \times_e L_1^{nn}$ with components $T_1 = \mathrm{idemFst}\, T$ and
$T_2 = \mathrm{idemSnd}\, T$. -/
theorem idemEndoToMatrix_eq (T : ↥(idemLinSubspace n n)) :
    idemEndoToMatrix b T =
      e₁ • embedMat (LinearMap.toMatrix b b (idemFst T.1)) +
        e₂ • embedMat (LinearMap.toMatrix b b (idemSnd T.1)) := rfl

@[simp] theorem idemEndoToMatrix_idemLinMap (T₁ T₂ : ComplexVecHom n n) :
    idemEndoToMatrix b ⟨idemLinMap T₁ T₂, idemLinMap_mem_idemLinSubspace T₁ T₂⟩ =
      idemLinMapEndoToMatrix b T₁ T₂ := by
  rw [idemEndoToMatrix_def, idemToMatrix_idemLinMap_eq_idemLinMapToMatrix,
    idemLinMapEndoToMatrix_def]

@[simp] theorem matMinus_idemEndoToMatrix (T : ↥(idemLinSubspace n n)) :
    matMinus (idemEndoToMatrix b T) = LinearMap.toMatrix b b (idemFst T.1) := by
  rw [idemEndoToMatrix_def, matMinus_idemToMatrix]

@[simp] theorem matPlus_idemEndoToMatrix (T : ↥(idemLinSubspace n n)) :
    matPlus (idemEndoToMatrix b T) = LinearMap.toMatrix b b (idemSnd T.1) := by
  rw [idemEndoToMatrix_def, matPlus_idemToMatrix]

@[simp] theorem matMinus_idemLinMapEndoToMatrix (T₁ T₂ : ComplexVecHom n n) :
    matMinus (idemLinMapEndoToMatrix b T₁ T₂) = LinearMap.toMatrix b b T₁ := by
  rw [idemLinMapEndoToMatrix_def, matMinus_idemLinMapToMatrix]

@[simp] theorem matPlus_idemLinMapEndoToMatrix (T₁ T₂ : ComplexVecHom n n) :
    matPlus (idemLinMapEndoToMatrix b T₁ T₂) = LinearMap.toMatrix b b T₂ := by
  rw [idemLinMapEndoToMatrix_def, matPlus_idemLinMapToMatrix]

@[simp] theorem idemLinMapEndoToMatrix_id :
    idemLinMapEndoToMatrix b LinearMap.id LinearMap.id = 1 := by
  rw [idemLinMapEndoToMatrix_def, idemLinMapToMatrix_def, LinearMap.toMatrix_id, embedMat_one,
    ← add_smul, e₁_add_e₂, one_smul]

@[simp] theorem idemToMatrix_id :
    idemToMatrix b b ⟨LinearMap.id, id_mem_idemLinSubspace n⟩ = 1 := by
  rw [idemToMatrix_def, idemFst_id, idemSnd_id, ← idemLinMapEndoToMatrix_def,
    idemLinMapEndoToMatrix_id]

@[simp] theorem idemEndoToMatrix_id :
    idemEndoToMatrix b ⟨LinearMap.id, id_mem_idemLinSubspace n⟩ = 1 := by
  rw [idemEndoToMatrix_def, idemToMatrix_id]

end IdemEndoToMatrixDefs

private lemma vecMinus_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) (ξ : Fin n → Bicomplex) :
    vecMinus (A *ᵥ ξ) = matMinus A *ᵥ vecMinus ξ :=
  funext fun i ↦ by
    simp only [vecMinus_apply, Matrix.mulVec, dotProduct, ← idemMinusAlgHom_apply, map_sum,
      map_mul, matMinus_apply]

private lemma vecPlus_mulVec {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) Bicomplex) (ξ : Fin n → Bicomplex) :
    vecPlus (A *ᵥ ξ) = matPlus A *ᵥ vecPlus ξ :=
  funext fun i ↦ by
    simp only [vecPlus_apply, Matrix.mulVec, dotProduct, ← idemPlusAlgHom_apply, map_sum,
      map_mul, matPlus_apply]

/-- The bicomplex coordinate vector $[\xi]_{\mathcal{B}} = e_1 [\xi^-]_{\mathcal{B}} +
e_2 [\xi^+]_{\mathcal{B}} \in \mathbb{C}_2^n$ of $\xi \in \mathbb{C}_2^n$ with respect to an
ordered basis $\mathcal{B}$ of $\mathbb{C}^n$. -/
noncomputable def bicomplexCoord {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (ξ : Fin n → Bicomplex) : Fin n → Bicomplex :=
  e₁ • embedVec (b.repr (vecMinus ξ)) + e₂ • embedVec (b.repr (vecPlus ξ))

lemma bicomplexCoord_def {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (ξ : Fin n → Bicomplex) :
    bicomplexCoord b ξ =
      e₁ • embedVec (b.repr (vecMinus ξ)) + e₂ • embedVec (b.repr (vecPlus ξ)) := rfl

@[simp] theorem vecMinus_bicomplexCoord {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (ξ : Fin n → Bicomplex) :
    vecMinus (bicomplexCoord b ξ) = ⇑(b.repr (vecMinus ξ)) := by
  rw [bicomplexCoord_def]; simp

@[simp] theorem vecPlus_bicomplexCoord {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (ξ : Fin n → Bicomplex) :
    vecPlus (bicomplexCoord b ξ) = ⇑(b.repr (vecPlus ξ)) := by
  rw [bicomplexCoord_def]; simp

/-- Bundled $\mathbb{C}$-linear coordinate isomorphism $\mathbb{C}_2^n \simeq_{\mathbb{C}}
\mathbb{C}_2^n$ induced by an ordered basis $\mathcal{B}$ of $\mathbb{C}^n$. -/
noncomputable def bicomplexCoordEquiv {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    (Fin n → Bicomplex) ≃ₗ[ℂ] (Fin n → Bicomplex) where
  toFun := bicomplexCoord b
  invFun c :=
    e₁ • embedVec (b.equivFun.symm (vecMinus c)) + e₂ • embedVec (b.equivFun.symm (vecPlus c))
  left_inv ξ := by
    apply vecAlgEquivProd.injective
    apply Prod.ext <;> simp [← Module.Basis.equivFun_apply]
  right_inv c := by
    apply vecAlgEquivProd.injective
    apply Prod.ext
    · rw [vecAlgEquivProd_apply, vecAlgEquivProd_apply, vecMinus_bicomplexCoord, map_add,
        vecMinus_smul_bicomplex, vecMinus_smul_bicomplex, idemMinus_e₁, one_smul,
        vecMinus_embedVec, idemMinus_e₂, zero_smul, add_zero, ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]
    · rw [vecAlgEquivProd_apply, vecAlgEquivProd_apply, vecPlus_bicomplexCoord, map_add,
        vecPlus_smul_bicomplex, vecPlus_smul_bicomplex, idemPlus_e₁, zero_smul, zero_add,
        idemPlus_e₂, one_smul, vecPlus_embedVec, ← Module.Basis.equivFun_apply,
        LinearEquiv.apply_symm_apply]
  map_add' ξ η := by apply vecAlgEquivProd.injective; ext i <;> simp
  map_smul' α ξ := by apply vecAlgEquivProd.injective; ext i <;> simp

lemma bicomplexCoordEquiv_def {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (ξ : Fin n → Bicomplex) : bicomplexCoordEquiv b ξ = bicomplexCoord b ξ := rfl

@[simp] lemma bicomplexCoordEquiv_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (ξ : Fin n → Bicomplex) : bicomplexCoordEquiv b ξ = bicomplexCoord b ξ := rfl

@[simp] lemma bicomplexCoordEquiv_symm_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (c : Fin n → Bicomplex) :
    (bicomplexCoordEquiv b).symm c =
      e₁ • embedVec (b.equivFun.symm (vecMinus c)) +
        e₂ • embedVec (b.equivFun.symm (vecPlus c)) := rfl

/-- Coordinate-vector evaluation identity $[(e_1 T_1 + e_2 T_2)(\xi)]_{\mathcal{B}_2} =
[e_1 T_1 + e_2 T_2]^{\mathcal{B}_1}_{\mathcal{B}_2} [\xi]_{\mathcal{B}_1}$. -/
theorem bicomplexCoord_idemLinMap {m n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T₁ T₂ : ComplexVecHom m n) (ξ : Fin n → Bicomplex) :
    bicomplexCoord b₂ (idemLinMap T₁ T₂ ξ) =
      idemLinMapToMatrix b₁ b₂ T₁ T₂ *ᵥ bicomplexCoord b₁ ξ := by
  apply vecAlgEquivProd.injective
  apply Prod.ext
  · rw [vecAlgEquivProd_apply, vecAlgEquivProd_apply, vecMinus_bicomplexCoord,
      vecMinus_idemLinMap_apply, vecMinus_mulVec, matMinus_idemLinMapToMatrix,
      vecMinus_bicomplexCoord, LinearMap.toMatrix_mulVec_repr]
  · rw [vecAlgEquivProd_apply, vecAlgEquivProd_apply, vecPlus_bicomplexCoord,
      vecPlus_idemLinMap_apply, vecPlus_mulVec, matPlus_idemLinMapToMatrix,
      vecPlus_bicomplexCoord, LinearMap.toMatrix_mulVec_repr]

/-- Subspace-element coordinate-vector evaluation identity
$[T(\xi)]_{\mathcal{B}_2} = [T]^{\mathcal{B}_1}_{\mathcal{B}_2} [\xi]_{\mathcal{B}_1}$ for
$T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem bicomplexCoord_idemToMatrix {m n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T : ↥(idemLinSubspace m n)) (ξ : Fin n → Bicomplex) :
    bicomplexCoord b₂ (T.1 ξ) = idemToMatrix b₁ b₂ T *ᵥ bicomplexCoord b₁ ξ := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd_coe T]
  exact bicomplexCoord_idemLinMap b₁ b₂ (idemFst T.1) (idemSnd T.1) ξ

/-- Equivalence between a bicomplex linear equation $T(\xi) = \eta$ in $\mathbb{C}_2^m$ and the
matrix system $[T]^{\mathcal{B}_1}_{\mathcal{B}_2} [\xi]_{\mathcal{B}_1} =
[\eta]_{\mathcal{B}_2}$. -/
theorem idemToMatrix_mulVec_bicomplexCoord_eq_iff {m n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T : ↥(idemLinSubspace m n)) (ξ : Fin n → Bicomplex) (η : Fin m → Bicomplex) :
    idemToMatrix b₁ b₂ T *ᵥ bicomplexCoord b₁ ξ = bicomplexCoord b₂ η ↔ T.1 ξ = η := by
  rw [← bicomplexCoord_idemToMatrix, ← bicomplexCoordEquiv_apply, ← bicomplexCoordEquiv_apply,
    (bicomplexCoordEquiv b₂).injective.eq_iff]

/-! ### 2. Worked $3 \times 2$ matrix representation example -/

/-- The first $\mathbb{C}$-linear map $T_1 \colon \mathbb{C}^2 \to \mathbb{C}^3$ of the worked
example, sending $(a, b)$ to $(a, a + b, b)$. -/
def exampleMap₁ : ComplexVecHom 3 2 where
  toFun v := ![v 0, v 0 + v 1, v 1]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [add_add_add_comm]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_add]

/-- The second $\mathbb{C}$-linear map $T_2 \colon \mathbb{C}^2 \to \mathbb{C}^3$ of the worked
example, sending $(a, b)$ to $(a - b, b, a)$. -/
def exampleMap₂ : ComplexVecHom 3 2 where
  toFun v := ![v 0 - v 1, v 1, v 0]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [add_sub_add_comm]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_sub]

lemma exampleMap₁_def (v : Fin 2 → ℂ) :
    (exampleMap₁ : ComplexVecHom 3 2) v = ![v 0, v 0 + v 1, v 1] := rfl

lemma exampleMap₂_def (v : Fin 2 → ℂ) :
    (exampleMap₂ : ComplexVecHom 3 2) v = ![v 0 - v 1, v 1, v 0] := rfl

@[simp] lemma exampleMap₁_apply (v : Fin 2 → ℂ) : exampleMap₁ v = ![v 0, v 0 + v 1, v 1] := rfl
@[simp] lemma exampleMap₂_apply (v : Fin 2 → ℂ) : exampleMap₂ v = ![v 0 - v 1, v 1, v 0] := rfl

/-- The ordered basis $\mathcal{B}_1 = \{(1, 1), (1, 0)\}$ of $\mathbb{C}^2$. -/
noncomputable def exampleBasis₁ : Module.Basis (Fin 2) ℂ (Fin 2 → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun v ↦ ![v 1, v 0 - v 1]
      invFun := fun c ↦ ![c 0 + c 1, c 0]
      left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> simp
      right_inv := fun c ↦ funext fun i ↦ by fin_cases i <;> simp
      map_add' := fun u v ↦ funext fun i ↦ by fin_cases i <;> simp [add_sub_add_comm]
      map_smul' := fun α v ↦ funext fun i ↦ by fin_cases i <;> simp [mul_sub] }

@[simp] lemma exampleBasis₁_repr_apply (v : Fin 2 → ℂ) :
    ⇑(exampleBasis₁.repr v) = ![v 1, v 0 - v 1] := rfl

@[simp] theorem exampleBasis₁_zero : exampleBasis₁ 0 = ![1, 1] := by
  apply exampleBasis₁.equivFun.injective
  ext i
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_apply, exampleBasis₁_repr_apply]
  fin_cases i <;> simp

@[simp] theorem exampleBasis₁_one : exampleBasis₁ 1 = ![1, 0] := by
  apply exampleBasis₁.equivFun.injective
  ext i
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_apply, exampleBasis₁_repr_apply]
  fin_cases i <;> simp

/-- The ordered basis $\mathcal{B}_2 = \{(1, 0, 1), (1, 1, 0), (0, 0, 1)\}$ of $\mathbb{C}^3$. -/
noncomputable def exampleBasis₂ : Module.Basis (Fin 3) ℂ (Fin 3 → ℂ) :=
  Module.Basis.ofEquivFun
    { toFun := fun w ↦ ![w 0 - w 1, w 1, w 2 - w 0 + w 1]
      invFun := fun c ↦ ![c 0 + c 1, c 1, c 0 + c 2]
      left_inv := fun w ↦ funext fun i ↦ by fin_cases i <;> simp
      right_inv := fun c ↦ funext fun i ↦ by fin_cases i <;> simp
      map_add' := fun u w ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring
      map_smul' := fun α w ↦ funext fun i ↦ by fin_cases i <;> simp <;> ring }

@[simp] lemma exampleBasis₂_repr_apply (w : Fin 3 → ℂ) :
    ⇑(exampleBasis₂.repr w) = ![w 0 - w 1, w 1, w 2 - w 0 + w 1] := rfl

@[simp] theorem exampleBasis₂_zero : exampleBasis₂ 0 = ![1, 0, 1] := by
  apply exampleBasis₂.equivFun.injective
  ext i
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_apply, exampleBasis₂_repr_apply]
  fin_cases i <;> simp

@[simp] theorem exampleBasis₂_one : exampleBasis₂ 1 = ![1, 1, 0] := by
  apply exampleBasis₂.equivFun.injective
  ext i
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_apply, exampleBasis₂_repr_apply]
  fin_cases i <;> simp

@[simp] theorem exampleBasis₂_two : exampleBasis₂ 2 = ![0, 0, 1] := by
  apply exampleBasis₂.equivFun.injective
  ext i
  rw [Module.Basis.equivFun_self, Module.Basis.equivFun_apply, exampleBasis₂_repr_apply]
  fin_cases i <;> simp

private lemma idemMinus_two : (2 : Bicomplex).idemMinus = 2 := by
  rw [← map_ofNat (algebraMap ℂ Bicomplex) 2, idemMinus_algebraMap]

private lemma idemPlus_two : (2 : Bicomplex).idemPlus = 2 := by
  rw [← map_ofNat (algebraMap ℂ Bicomplex) 2, idemPlus_algebraMap]

/-- Matrix representation $[T_1]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of $T_1(a, b) = (a, a + b, b)$
with respect to $\mathcal{B}_1$ and $\mathcal{B}_2$. -/
theorem toMatrix_exampleMap₁ :
    LinearMap.toMatrix exampleBasis₁ exampleBasis₂ exampleMap₁ =
      Matrix.of ![![(-1 : ℂ), 0], ![2, 1], ![2, 0]] :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply] <;> norm_num

/-- Matrix representation $[T_2]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of $T_2(a, b) = (a - b, b, a)$
with respect to $\mathcal{B}_1$ and $\mathcal{B}_2$. -/
theorem toMatrix_exampleMap₂ :
    LinearMap.toMatrix exampleBasis₁ exampleBasis₂ exampleMap₂ =
      Matrix.of ![![(-1 : ℂ), 1], ![1, 0], ![2, 0]] :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]; norm_num

/-- Bicomplex matrix representation $[e_1 T_1 + e_2 T_2]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of the
worked $3 \times 2$ example. -/
theorem idemLinMapToMatrix_example :
    idemLinMapToMatrix exampleBasis₁ exampleBasis₂ exampleMap₁ exampleMap₂ =
      Matrix.of ![![(-1 : Bicomplex), e₂], ![(2 : ℂ) • e₁ + e₂, e₁], ![2, 0]] := by
  rw [idemLinMapToMatrix_def, toMatrix_exampleMap₁, toMatrix_exampleMap₂]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (apply ext_idem <;> simp [idemMinus_two, idemPlus_two])

/-- Subspace-element form of the worked $3 \times 2$ bicomplex matrix representation. -/
theorem idemToMatrix_example :
    idemToMatrix exampleBasis₁ exampleBasis₂
        ⟨idemLinMap exampleMap₁ exampleMap₂,
          idemLinMap_mem_idemLinSubspace exampleMap₁ exampleMap₂⟩ =
      Matrix.of ![![(-1 : Bicomplex), e₂], ![(2 : ℂ) • e₁ + e₂, e₁], ![2, 0]] := by
  rw [idemToMatrix_idemLinMap_eq_idemLinMapToMatrix, idemLinMapToMatrix_example]

/-! ### 3. Linearity of matrix representation and isomorphism with $\mathbb{C}_2^{m \times n}$ -/

private lemma bicomplex_smul_comm_complex {m n : ℕ}
    (β : Bicomplex) (α : ℂ) (M : Matrix (Fin m) (Fin n) Bicomplex) :
    β • (α • M) = α • (β • M) :=
  Matrix.ext fun i j ↦ mul_smul_comm α β (M i j)

section LinearityAndEquiv

variable {m n : ℕ} (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ))
  (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))

/-- Additivity $[e_1(T_1 + S_1) + e_2(T_2 + S_2)]^{\mathcal{B}_1}_{\mathcal{B}_2} =
[e_1 T_1 + e_2 T_2]^{\mathcal{B}_1}_{\mathcal{B}_2} +
[e_1 S_1 + e_2 S_2]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of the componentwise idempotent matrix
representation. -/
theorem idemLinMapToMatrix_add (T₁ T₂ S₁ S₂ : ComplexVecHom m n) :
    idemLinMapToMatrix b₁ b₂ (T₁ + S₁) (T₂ + S₂) =
      idemLinMapToMatrix b₁ b₂ T₁ T₂ + idemLinMapToMatrix b₁ b₂ S₁ S₂ := by
  rw [idemLinMapToMatrix_def, idemLinMapToMatrix_def, idemLinMapToMatrix_def, map_add, map_add,
    map_add, map_add, smul_add, smul_add, add_add_add_comm]

/-- Complex homogeneity $[e_1(\alpha T_1) + e_2(\alpha T_2)]^{\mathcal{B}_1}_{\mathcal{B}_2} =
\alpha [e_1 T_1 + e_2 T_2]^{\mathcal{B}_1}_{\mathcal{B}_2}$ for $\alpha \in \mathbb{C}$. -/
theorem idemLinMapToMatrix_smul (α : ℂ) (T₁ T₂ : ComplexVecHom m n) :
    idemLinMapToMatrix b₁ b₂ (α • T₁) (α • T₂) = α • idemLinMapToMatrix b₁ b₂ T₁ T₂ := by
  rw [idemLinMapToMatrix_def, idemLinMapToMatrix_def, map_smul, map_smul, map_smul, map_smul,
    smul_add, bicomplex_smul_comm_complex, bicomplex_smul_comm_complex]

/-- Additivity $[T + S]^{\mathcal{B}_1}_{\mathcal{B}_2} = [T]^{\mathcal{B}_1}_{\mathcal{B}_2} +
[S]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of the idempotent matrix representation on
$L_1^{nm} \times_e L_1^{nm}$. -/
theorem idemToMatrix_add (T S : ↥(idemLinSubspace m n)) :
    idemToMatrix b₁ b₂ (T + S) = idemToMatrix b₁ b₂ T + idemToMatrix b₁ b₂ S := by
  rw [idemToMatrix_def, idemToMatrix_def, idemToMatrix_def, Submodule.coe_add, map_add, map_add,
    idemLinMapToMatrix_add]

/-- Complex scalar homogeneity $[\alpha T]^{\mathcal{B}_1}_{\mathcal{B}_2} =
\alpha [T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ for $\alpha \in \mathbb{C}$ and
$T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem idemToMatrix_smul (α : ℂ) (T : ↥(idemLinSubspace m n)) :
    idemToMatrix b₁ b₂ (α • T) = α • idemToMatrix b₁ b₂ T := by
  rw [idemToMatrix_def, idemToMatrix_def, SetLike.val_smul, map_smul, map_smul,
    idemLinMapToMatrix_smul]

/-- Negation compatibility $[-T]^{\mathcal{B}_1}_{\mathcal{B}_2} =
-[T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ on $L_1^{nm} \times_e L_1^{nm}$. -/
theorem idemToMatrix_neg (T : ↥(idemLinSubspace m n)) :
    idemToMatrix b₁ b₂ (-T) = -idemToMatrix b₁ b₂ T := by
  rw [← neg_one_smul ℂ T, idemToMatrix_smul, neg_one_smul]

/-- Subtraction compatibility $[T - S]^{\mathcal{B}_1}_{\mathcal{B}_2} =
[T]^{\mathcal{B}_1}_{\mathcal{B}_2} - [S]^{\mathcal{B}_1}_{\mathcal{B}_2}$ on
$L_1^{nm} \times_e L_1^{nm}$. -/
theorem idemToMatrix_sub (T S : ↥(idemLinSubspace m n)) :
    idemToMatrix b₁ b₂ (T - S) = idemToMatrix b₁ b₂ T - idemToMatrix b₁ b₂ S := by
  rw [sub_eq_add_neg T S, idemToMatrix_add, idemToMatrix_neg, ← sub_eq_add_neg]

/-- The $\mathbb{C}$-linear isomorphism $(L_1^{nm} \times_e L_1^{nm}) \simeq_{\mathbb{C}}
\mathbb{C}_2^{m \times n}$ sending $T$ to $[T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ with respect to
ordered bases $\mathcal{B}_1$ of $\mathbb{C}^n$ and $\mathcal{B}_2$ of $\mathbb{C}^m$. -/
noncomputable def idemToMatrixLinearEquiv :
    ↥(idemLinSubspace m n) ≃ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex where
  toFun := idemToMatrix b₁ b₂
  invFun A :=
    ⟨idemLinMap (Matrix.toLin b₁ b₂ (matMinus A)) (Matrix.toLin b₁ b₂ (matPlus A)),
      idemLinMap_mem_idemLinSubspace _ _⟩
  left_inv T := by
    apply Subtype.ext
    simp [idemLinMap_idemFst_idemSnd_coe]
  right_inv A := by
    rw [idemToMatrix_idemLinMap, LinearMap.toMatrix_toLin, LinearMap.toMatrix_toLin,
      ← mat_eq_e₁_smul_add_e₂_smul]
  map_add' := idemToMatrix_add b₁ b₂
  map_smul' := idemToMatrix_smul b₁ b₂

lemma idemToMatrixLinearEquiv_def (T : ↥(idemLinSubspace m n)) :
    idemToMatrixLinearEquiv b₁ b₂ T = idemToMatrix b₁ b₂ T := rfl

@[simp] theorem idemToMatrixLinearEquiv_apply (T : ↥(idemLinSubspace m n)) :
    idemToMatrixLinearEquiv b₁ b₂ T = idemToMatrix b₁ b₂ T := rfl

@[simp] theorem coe_idemToMatrixLinearEquiv_symm_apply (A : Matrix (Fin m) (Fin n) Bicomplex) :
    ((idemToMatrixLinearEquiv b₁ b₂).symm A : BicomplexVecComplexHom m n) =
      idemLinMap (Matrix.toLin b₁ b₂ (matMinus A)) (Matrix.toLin b₁ b₂ (matPlus A)) := rfl

end LinearityAndEquiv

/-- The $\mathbb{C}$-vector spaces $L_1^{nm} \times_e L_1^{nm}$ and $\mathbb{C}_2^{m \times n}$ are
isomorphic for all $m, n \in \mathbb{N}$. -/
theorem nonempty_idemLinSubspace_linearEquiv_matrix (m n : ℕ) :
    Nonempty (↥(idemLinSubspace m n) ≃ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex) :=
  ⟨idemToMatrixLinearEquiv (Pi.basisFun ℂ (Fin n)) (Pi.basisFun ℂ (Fin m))⟩

/-! ### 4. Kernel, range, rank, and nullity of $e_1 T_1 + e_2 T_2$ -/

/-- Submodule kernel splitting $\ker(e_1 T_1 + e_2 T_2) = \ker T_1 \times_e \ker T_2$ in
$\mathbb{C}_2^n$. -/
theorem ker_idemLinMap_eq_idemProdSubmodule {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    LinearMap.ker (idemLinMap T₁ T₂) =
      idemProdSubmodule (LinearMap.ker T₁) (LinearMap.ker T₂) := by
  ext ξ
  rw [LinearMap.mem_ker, mem_idemProdSubmodule_iff, LinearMap.mem_ker, LinearMap.mem_ker,
    idemLinMap_apply, e₁_smul_embedVec_add_e₂_smul_embedVec_eq_zero_iff]

/-- Set-level kernel splitting $\ker(e_1 T_1 + e_2 T_2) = \ker T_1 \times_e \ker T_2$. -/
theorem coe_ker_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    (LinearMap.ker (idemLinMap T₁ T₂) : Set (Fin n → Bicomplex)) =
      idemProdVec (LinearMap.ker T₁) (LinearMap.ker T₂) := by
  rw [ker_idemLinMap_eq_idemProdSubmodule, coe_idemProdSubmodule]

/-- Submodule range splitting $\mathrm{Im}(e_1 T_1 + e_2 T_2) = \mathrm{Im}\, T_1 \times_e
\mathrm{Im}\, T_2$ in $\mathbb{C}_2^m$. -/
theorem range_idemLinMap_eq_idemProdSubmodule {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    LinearMap.range (idemLinMap T₁ T₂) =
      idemProdSubmodule (LinearMap.range T₁) (LinearMap.range T₂) := by
  ext η
  rw [LinearMap.mem_range, mem_idemProdSubmodule_iff, LinearMap.mem_range, LinearMap.mem_range]
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨⟨vecMinus ξ, vecMinus_idemLinMap_apply T₁ T₂ ξ ▸ rfl⟩,
      ⟨vecPlus ξ, vecPlus_idemLinMap_apply T₁ T₂ ξ ▸ rfl⟩⟩
  · rintro ⟨⟨z, hz⟩, ⟨w, hw⟩⟩
    refine ⟨e₁ • embedVec z + e₂ • embedVec w, ?_⟩
    rw [map_add, idemLinMap_e₁_smul_embedVec, idemLinMap_e₂_smul_embedVec, hz, hw,
      ← vec_eq_e₁_smul_add_e₂_smul]

/-- Set-level range splitting $\mathrm{Im}(e_1 T_1 + e_2 T_2) = \mathrm{Im}\, T_1 \times_e
\mathrm{Im}\, T_2$. -/
theorem coe_range_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    (LinearMap.range (idemLinMap T₁ T₂) : Set (Fin m → Bicomplex)) =
      idemProdVec (LinearMap.range T₁) (LinearMap.range T₂) := by
  rw [range_idemLinMap_eq_idemProdSubmodule, coe_idemProdSubmodule]

/-- Subspace-element kernel splitting $\ker T = \ker(\mathrm{idemFst}\, T) \times_e
\ker(\mathrm{idemSnd}\, T)$ for $T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem ker_idemLinSubspace_eq_idemProdSubmodule {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    LinearMap.ker T.1 =
      idemProdSubmodule (LinearMap.ker (idemFst T.1)) (LinearMap.ker (idemSnd T.1)) := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd_coe T]
  exact ker_idemLinMap_eq_idemProdSubmodule (idemFst T.1) (idemSnd T.1)

/-- Set-level kernel splitting for $T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem coe_ker_idemLinSubspace {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    (LinearMap.ker T.1 : Set (Fin n → Bicomplex)) =
      idemProdVec (LinearMap.ker (idemFst T.1)) (LinearMap.ker (idemSnd T.1)) := by
  rw [ker_idemLinSubspace_eq_idemProdSubmodule, coe_idemProdSubmodule]

/-- Subspace-element range splitting $\mathrm{Im}\, T = \mathrm{Im}(\mathrm{idemFst}\, T) \times_e
\mathrm{Im}(\mathrm{idemSnd}\, T)$ for $T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem range_idemLinSubspace_eq_idemProdSubmodule {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    LinearMap.range T.1 =
      idemProdSubmodule (LinearMap.range (idemFst T.1)) (LinearMap.range (idemSnd T.1)) := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd_coe T]
  exact range_idemLinMap_eq_idemProdSubmodule (idemFst T.1) (idemSnd T.1)

/-- Set-level range splitting for $T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem coe_range_idemLinSubspace {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    (LinearMap.range T.1 : Set (Fin m → Bicomplex)) =
      idemProdVec (LinearMap.range (idemFst T.1)) (LinearMap.range (idemSnd T.1)) := by
  rw [range_idemLinSubspace_eq_idemProdSubmodule, coe_idemProdSubmodule]

/-- Explicit $\mathbb{C}$-basis $\{e_1 z_i, e_2 w_j\}$ of a submodule idempotent product
$U_1 \times_e U_2 \le \mathbb{C}_2^m$ lifted from bases $\{z_i\}_{i \in \iota_1}$ of $U_1$ and
$\{w_j\}_{j \in \iota_2}$ of $U_2$. -/
noncomputable def idemProdSubmoduleBasis {ι₁ ι₂ : Type*} {m : ℕ}
    {U₁ U₂ : Submodule ℂ (Fin m → ℂ)}
    (b₁ : Module.Basis ι₁ ℂ ↥U₁) (b₂ : Module.Basis ι₂ ℂ ↥U₂) :
    Module.Basis (ι₁ ⊕ ι₂) ℂ ↥(idemProdSubmodule U₁ U₂) :=
  (b₁.prod b₂).map (idemProdSubmoduleEquiv U₁ U₂).symm

lemma idemProdSubmoduleBasis_def {ι₁ ι₂ : Type*} {m : ℕ} {U₁ U₂ : Submodule ℂ (Fin m → ℂ)}
    (b₁ : Module.Basis ι₁ ℂ ↥U₁) (b₂ : Module.Basis ι₂ ℂ ↥U₂) :
    idemProdSubmoduleBasis b₁ b₂ = (b₁.prod b₂).map (idemProdSubmoduleEquiv U₁ U₂).symm := rfl

@[simp] theorem coe_idemProdSubmoduleBasis_inl {ι₁ ι₂ : Type*} {m : ℕ}
    {U₁ U₂ : Submodule ℂ (Fin m → ℂ)} (b₁ : Module.Basis ι₁ ℂ ↥U₁)
    (b₂ : Module.Basis ι₂ ℂ ↥U₂) (i : ι₁) :
    (idemProdSubmoduleBasis b₁ b₂ (Sum.inl i) : Fin m → Bicomplex) = e₁ • embedVec (b₁ i) := by
  simp [idemProdSubmoduleBasis_def]

@[simp] theorem coe_idemProdSubmoduleBasis_inr {ι₁ ι₂ : Type*} {m : ℕ}
    {U₁ U₂ : Submodule ℂ (Fin m → ℂ)} (b₁ : Module.Basis ι₁ ℂ ↥U₁)
    (b₂ : Module.Basis ι₂ ℂ ↥U₂) (j : ι₂) :
    (idemProdSubmoduleBasis b₁ b₂ (Sum.inr j) : Fin m → Bicomplex) = e₂ • embedVec (b₂ j) := by
  simp [idemProdSubmoduleBasis_def]

/-- Explicit $\mathbb{C}$-basis $\{e_1 z_i, e_2 w_j\}$ of $\mathrm{Im}(e_1 T_1 + e_2 T_2)$ lifted
from $\mathbb{C}$-bases $\{z_i\}_{i \in \iota_1}$ of $\mathrm{Im}\, T_1$ and
$\{w_j\}_{j \in \iota_2}$ of $\mathrm{Im}\, T_2$. -/
noncomputable def rangeIdemLinMapBasis {ι₁ ι₂ : Type*} {m n : ℕ} {T₁ T₂ : ComplexVecHom m n}
    (b₁ : Module.Basis ι₁ ℂ ↥(LinearMap.range T₁))
    (b₂ : Module.Basis ι₂ ℂ ↥(LinearMap.range T₂)) :
    Module.Basis (ι₁ ⊕ ι₂) ℂ ↥(LinearMap.range (idemLinMap T₁ T₂)) :=
  (idemProdSubmoduleBasis b₁ b₂).map
    (LinearEquiv.ofEq _ _ (range_idemLinMap_eq_idemProdSubmodule T₁ T₂).symm)

lemma rangeIdemLinMapBasis_def {ι₁ ι₂ : Type*} {m n : ℕ} {T₁ T₂ : ComplexVecHom m n}
    (b₁ : Module.Basis ι₁ ℂ ↥(LinearMap.range T₁))
    (b₂ : Module.Basis ι₂ ℂ ↥(LinearMap.range T₂)) :
    rangeIdemLinMapBasis b₁ b₂ = (idemProdSubmoduleBasis b₁ b₂).map
      (LinearEquiv.ofEq _ _ (range_idemLinMap_eq_idemProdSubmodule T₁ T₂).symm) := rfl

@[simp] theorem coe_rangeIdemLinMapBasis_inl {ι₁ ι₂ : Type*} {m n : ℕ} {T₁ T₂ : ComplexVecHom m n}
    (b₁ : Module.Basis ι₁ ℂ ↥(LinearMap.range T₁))
    (b₂ : Module.Basis ι₂ ℂ ↥(LinearMap.range T₂)) (i : ι₁) :
    (rangeIdemLinMapBasis b₁ b₂ (Sum.inl i) : Fin m → Bicomplex) = e₁ • embedVec (b₁ i) := by
  simp [rangeIdemLinMapBasis_def]

@[simp] theorem coe_rangeIdemLinMapBasis_inr {ι₁ ι₂ : Type*} {m n : ℕ} {T₁ T₂ : ComplexVecHom m n}
    (b₁ : Module.Basis ι₁ ℂ ↥(LinearMap.range T₁))
    (b₂ : Module.Basis ι₂ ℂ ↥(LinearMap.range T₂)) (j : ι₂) :
    (rangeIdemLinMapBasis b₁ b₂ (Sum.inr j) : Fin m → Bicomplex) = e₂ • embedVec (b₂ j) := by
  simp [rangeIdemLinMapBasis_def]

/-- Additive rank formula $\dim_{\mathbb{C}} \mathrm{Im}(e_1 T_1 + e_2 T_2) =
\dim_{\mathbb{C}} \mathrm{Im}\, T_1 + \dim_{\mathbb{C}} \mathrm{Im}\, T_2$. -/
theorem finrank_range_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    Module.finrank ℂ (LinearMap.range (idemLinMap T₁ T₂)) =
      Module.finrank ℂ (LinearMap.range T₁) + Module.finrank ℂ (LinearMap.range T₂) := by
  rw [range_idemLinMap_eq_idemProdSubmodule, finrank_idemProdSubmodule]

/-- Subspace-element additive rank formula $\dim_{\mathbb{C}} \mathrm{Im}\, T =
\dim_{\mathbb{C}} \mathrm{Im}(\mathrm{idemFst}\, T) +
\dim_{\mathbb{C}} \mathrm{Im}(\mathrm{idemSnd}\, T)$ for $T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem finrank_range_idemLinSubspace {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    Module.finrank ℂ (LinearMap.range T.1) =
      Module.finrank ℂ (LinearMap.range (idemFst T.1)) +
        Module.finrank ℂ (LinearMap.range (idemSnd T.1)) := by
  rw [range_idemLinSubspace_eq_idemProdSubmodule, finrank_idemProdSubmodule]

/-- Rank-nullity identity $\dim_{\mathbb{C}} \mathrm{Im}(e_1 T_1 + e_2 T_2) +
\dim_{\mathbb{C}} \ker(e_1 T_1 + e_2 T_2) = 2n$ on $\mathbb{C}_2^n$. -/
theorem finrank_range_add_finrank_ker_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    Module.finrank ℂ (LinearMap.range (idemLinMap T₁ T₂)) +
      Module.finrank ℂ (LinearMap.ker (idemLinMap T₁ T₂)) = 2 * n := by
  rw [LinearMap.finrank_range_add_finrank_ker, finrank_complex_vec]

/-- Additive nullity formula $\dim_{\mathbb{C}} \ker(e_1 T_1 + e_2 T_2) =
\dim_{\mathbb{C}} \ker T_1 + \dim_{\mathbb{C}} \ker T_2$. -/
theorem finrank_ker_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    Module.finrank ℂ (LinearMap.ker (idemLinMap T₁ T₂)) =
      Module.finrank ℂ (LinearMap.ker T₁) + Module.finrank ℂ (LinearMap.ker T₂) := by
  have hrn := finrank_range_add_finrank_ker_idemLinMap T₁ T₂
  have hrn₁ := LinearMap.finrank_range_add_finrank_ker T₁
  have hrn₂ := LinearMap.finrank_range_add_finrank_ker T₂
  rw [Module.finrank_pi, Fintype.card_fin] at hrn₁ hrn₂
  rw [finrank_range_idemLinMap] at hrn
  omega

/-- Subspace-element additive nullity formula $\dim_{\mathbb{C}} \ker T =
\dim_{\mathbb{C}} \ker(\mathrm{idemFst}\, T) + \dim_{\mathbb{C}} \ker(\mathrm{idemSnd}\, T)$ for
$T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem finrank_ker_idemLinSubspace {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    Module.finrank ℂ (LinearMap.ker T.1) =
      Module.finrank ℂ (LinearMap.ker (idemFst T.1)) +
        Module.finrank ℂ (LinearMap.ker (idemSnd T.1)) := by
  rw [ker_idemLinSubspace_eq_idemProdSubmodule, finrank_idemProdSubmodule]

/-! ### 5. Invertible and non-singular linear maps -/

section LinearMapInvertibility

section SemiringDefs

variable {F V W : Type*} [Semiring F] [AddCommMonoid V] [Module F V] [AddCommMonoid W] [Module F W]

/-- A linear map $T \colon V \to W$ over $F$ is invertible if there exists an $F$-linear map
$S \colon W \to V$ satisfying $S \circ T = \mathrm{id}_V$ and $T \circ S = \mathrm{id}_W$. -/
def IsInvertibleLinearMap (T : V →ₗ[F] W) : Prop :=
  ∃ S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id

/-- A linear map $T \colon V \to W$ over $F$ is non-singular if its kernel is the zero
submodule. -/
def IsNonsingularLinearMap (T : V →ₗ[F] W) : Prop := LinearMap.ker T = ⊥

lemma isInvertibleLinearMap_def (T : V →ₗ[F] W) :
    IsInvertibleLinearMap T ↔
      ∃ S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id := Iff.rfl

lemma isNonsingularLinearMap_def (T : V →ₗ[F] W) :
    IsNonsingularLinearMap T ↔ LinearMap.ker T = ⊥ := Iff.rfl

/-- Existence and uniqueness of the two-sided linear inverse $T^{-1} \colon W \to V$ of an
invertible linear map $T \colon V \to W$. -/
theorem existsUnique_linearMap_inv_of_isInvertibleLinearMap {T : V →ₗ[F] W}
    (hT : IsInvertibleLinearMap T) :
    ∃! S : W →ₗ[F] V, S.comp T = LinearMap.id ∧ T.comp S = LinearMap.id := by
  rcases hT with ⟨S, hST, hTS⟩
  refine ⟨S, ⟨hST, hTS⟩, fun S' ⟨hS'T, _⟩ ↦ ?_⟩
  calc
    S' = S'.comp LinearMap.id := (LinearMap.comp_id S').symm
    _ = S'.comp (T.comp S) := by rw [hTS]
    _ = (S'.comp T).comp S := (LinearMap.comp_assoc S T S').symm
    _ = LinearMap.id.comp S := by rw [hS'T]
    _ = S := LinearMap.id_comp S

/-- The unique two-sided linear inverse $T^{-1} \colon W \to V$ of an invertible linear map
$T \colon V \to W$. -/
noncomputable def linearMapInv (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T) : W →ₗ[F] V :=
  hT.choose

lemma linearMapInv_def (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T) :
    linearMapInv T hT = hT.choose := rfl

/-- Two-sided inverse specification $(T^{-1}) \circ T = \mathrm{id}_V$ and
$T \circ (T^{-1}) = \mathrm{id}_W$ for `Bicomplex.linearMapInv`. -/
theorem linearMapInv_spec (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T) :
    (linearMapInv T hT).comp T = LinearMap.id ∧ T.comp (linearMapInv T hT) = LinearMap.id :=
  hT.choose_spec

@[simp] theorem linearMapInv_comp (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T) :
    (linearMapInv T hT).comp T = LinearMap.id := (linearMapInv_spec T hT).1

@[simp] theorem comp_linearMapInv (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T) :
    T.comp (linearMapInv T hT) = LinearMap.id := (linearMapInv_spec T hT).2

/-- Uniqueness characterization of `Bicomplex.linearMapInv`: any left-inverse of an invertible
linear map $T$ equals `linearMapInv T hT`. -/
theorem linearMapInv_eq (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T)
    {S : W →ₗ[F] V} (hST : S.comp T = LinearMap.id) : S = linearMapInv T hT := by
  calc
    S = S.comp LinearMap.id := (LinearMap.comp_id S).symm
    _ = S.comp (T.comp (linearMapInv T hT)) := by rw [comp_linearMapInv]
    _ = (S.comp T).comp (linearMapInv T hT) :=
      (LinearMap.comp_assoc (linearMapInv T hT) T S).symm
    _ = LinearMap.id.comp (linearMapInv T hT) := by rw [hST]
    _ = linearMapInv T hT := LinearMap.id_comp _

/-- The inverse of an invertible linear map is itself invertible. -/
theorem isInvertibleLinearMap_linearMapInv (T : V →ₗ[F] W) (hT : IsInvertibleLinearMap T) :
    IsInvertibleLinearMap (linearMapInv T hT) :=
  ⟨T, comp_linearMapInv T hT, linearMapInv_comp T hT⟩

end SemiringDefs

@[simp] theorem isInvertibleLinearMap_id {F V : Type*} [Semiring F] [AddCommMonoid V] [Module F V] :
    IsInvertibleLinearMap (LinearMap.id : V →ₗ[F] V) :=
  ⟨LinearMap.id, LinearMap.id_comp _, LinearMap.comp_id _⟩

/-- A linear map over a division ring is invertible if and only if its underlying function is
bijective. -/
theorem isInvertibleLinearMap_iff_bijective {F V W : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (T : V →ₗ[F] W) :
    IsInvertibleLinearMap T ↔ Function.Bijective T := by
  constructor
  · rintro ⟨S, hST, hTS⟩
    exact ⟨Function.LeftInverse.injective (LinearMap.congr_fun hST),
      Function.RightInverse.surjective (LinearMap.congr_fun hTS)⟩
  · intro hbij
    let e := LinearEquiv.ofBijective T hbij
    exact ⟨e.symm.toLinearMap, LinearMap.ext e.symm_apply_apply,
      LinearMap.ext e.apply_symm_apply⟩

/-- A linear map of modules over a ring is non-singular if and only if it is injective. -/
theorem isNonsingularLinearMap_iff_injective {F V W : Type*} [Ring F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W] (T : V →ₗ[F] W) :
    IsNonsingularLinearMap T ↔ Function.Injective T := by
  rw [isNonsingularLinearMap_def, LinearMap.ker_eq_bot]

/-- An invertible linear map between vector spaces over a division ring preserves cardinal
dimension `Module.rank`. -/
theorem rank_eq_of_isInvertibleLinearMap.{u, v} {F : Type u} {V W : Type v}
    [DivisionRing F] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]
    {T : V →ₗ[F] W} (hT : IsInvertibleLinearMap T) :
    Module.rank F V = Module.rank F W :=
  (LinearEquiv.ofBijective T ((isInvertibleLinearMap_iff_bijective T).mp hT)).rank_eq

/-- An invertible linear map between vector spaces over a division ring forces equal finite
dimensions `Module.finrank F V = Module.finrank F W`. -/
theorem finrank_eq_of_isInvertibleLinearMap {F V W : Type*} [DivisionRing F] [AddCommGroup V]
    [Module F V] [AddCommGroup W] [Module F W]
    {T : V →ₗ[F] W} (hT : IsInvertibleLinearMap T) :
    Module.finrank F V = Module.finrank F W :=
  (LinearEquiv.ofBijective T ((isInvertibleLinearMap_iff_bijective T).mp hT)).finrank_eq

end LinearMapInvertibility

private lemma idemProdSubmodule_eq_top_iff {m : ℕ} {U₁ U₂ : Submodule ℂ (Fin m → ℂ)} :
    idemProdSubmodule U₁ U₂ = ⊤ ↔ U₁ = ⊤ ∧ U₂ = ⊤ := by
  simp only [Submodule.eq_top_iff', mem_idemProdSubmodule_iff]
  refine ⟨fun h ↦ ⟨fun x ↦ by simpa using (h (e₁ • embedVec x)).1,
    fun y ↦ by simpa using (h (e₂ • embedVec y)).2⟩, fun ⟨h₁, h₂⟩ ξ ↦ ⟨h₁ _, h₂ _⟩⟩

/-- Kernel triviality criterion $\ker(e_1 T_1 + e_2 T_2) = \{0\} \iff \ker T_1 = \{0\} \wedge
\ker T_2 = \{0\}$. -/
theorem ker_idemLinMap_eq_bot_iff {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    LinearMap.ker (idemLinMap T₁ T₂) = ⊥ ↔ LinearMap.ker T₁ = ⊥ ∧ LinearMap.ker T₂ = ⊥ := by
  rw [ker_idemLinMap_eq_idemProdSubmodule, idemProdSubmodule_eq_bot_iff]

/-- Injectivity criterion for $e_1 T_1 + e_2 T_2$: the idempotent combination is injective if and
only if both $T_1$ and $T_2$ are injective. -/
theorem injective_idemLinMap_iff {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    Function.Injective (idemLinMap T₁ T₂) ↔ Function.Injective T₁ ∧ Function.Injective T₂ := by
  rw [← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot, ← LinearMap.ker_eq_bot,
    ker_idemLinMap_eq_bot_iff]

/-- Non-singularity criterion for $e_1 T_1 + e_2 T_2 \in L_1^{nm} \times_e L_1^{nm}$: $e_1 T_1 +
e_2 T_2$ is non-singular if and only if both $T_1$ and $T_2$ are non-singular. -/
theorem isNonsingularLinearMap_idemLinMap_iff {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    IsNonsingularLinearMap (idemLinMap T₁ T₂) ↔
      IsNonsingularLinearMap T₁ ∧ IsNonsingularLinearMap T₂ := by
  rw [isNonsingularLinearMap_def, isNonsingularLinearMap_def, isNonsingularLinearMap_def,
    ker_idemLinMap_eq_bot_iff]

/-- Surjectivity criterion for $e_1 T_1 + e_2 T_2$: the idempotent combination is surjective if and
only if both $T_1$ and $T_2$ are surjective. -/
theorem surjective_idemLinMap_iff {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    Function.Surjective (idemLinMap T₁ T₂) ↔ Function.Surjective T₁ ∧ Function.Surjective T₂ := by
  rw [← LinearMap.range_eq_top, ← LinearMap.range_eq_top, ← LinearMap.range_eq_top,
    range_idemLinMap_eq_idemProdSubmodule, idemProdSubmodule_eq_top_iff]

/-- Bijectivity criterion for $e_1 T_1 + e_2 T_2$: the idempotent combination is bijective if and
only if both $T_1$ and $T_2$ are bijective. -/
theorem bijective_idemLinMap_iff {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    Function.Bijective (idemLinMap T₁ T₂) ↔ Function.Bijective T₁ ∧ Function.Bijective T₂ := by
  rw [Function.Bijective, Function.Bijective, Function.Bijective, injective_idemLinMap_iff,
    surjective_idemLinMap_iff, and_and_and_comm]

/-- Invertibility criterion for $e_1 T_1 + e_2 T_2 \in L_1^{nm} \times_e L_1^{nm}$: $e_1 T_1 +
e_2 T_2$ is invertible if and only if both $T_1$ and $T_2$ are invertible. -/
theorem isInvertibleLinearMap_idemLinMap_iff {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    IsInvertibleLinearMap (idemLinMap T₁ T₂) ↔
      IsInvertibleLinearMap T₁ ∧ IsInvertibleLinearMap T₂ := by
  rw [isInvertibleLinearMap_iff_bijective, isInvertibleLinearMap_iff_bijective,
    isInvertibleLinearMap_iff_bijective, bijective_idemLinMap_iff]

/-- Explicit inverse formula $(e_1 T_1 + e_2 T_2)^{-1} = e_1 T_1^{-1} + e_2 T_2^{-1}$ for
invertible component maps $T_1, T_2 \in L_1^{nm}$. -/
theorem linearMapInv_idemLinMap {m n : ℕ} {T₁ T₂ : ComplexVecHom m n}
    (hT₁ : IsInvertibleLinearMap T₁) (hT₂ : IsInvertibleLinearMap T₂) :
    linearMapInv (idemLinMap T₁ T₂) ((isInvertibleLinearMap_idemLinMap_iff T₁ T₂).mpr ⟨hT₁, hT₂⟩) =
      idemLinMap (linearMapInv T₁ hT₁) (linearMapInv T₂ hT₂) := by
  symm
  apply linearMapInv_eq
  rw [idemLinMap_comp, linearMapInv_comp, linearMapInv_comp, idemLinMap_id_id]

/-- Subspace-element invertibility criterion: $T \in L_1^{nm} \times_e L_1^{nm}$ is invertible if
and only if both `idemFst T` and `idemSnd T` are invertible. -/
theorem isInvertibleLinearMap_idemLinSubspace_iff {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    IsInvertibleLinearMap T.1 ↔
      IsInvertibleLinearMap (idemFst T.1) ∧ IsInvertibleLinearMap (idemSnd T.1) := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd_coe T]
  exact isInvertibleLinearMap_idemLinMap_iff (idemFst T.1) (idemSnd T.1)

/-- Subspace-element non-singularity criterion: $T \in L_1^{nm} \times_e L_1^{nm}$ is non-singular
if and only if both `idemFst T` and `idemSnd T` are non-singular. -/
theorem isNonsingularLinearMap_idemLinSubspace_iff {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    IsNonsingularLinearMap T.1 ↔
      IsNonsingularLinearMap (idemFst T.1) ∧ IsNonsingularLinearMap (idemSnd T.1) := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd_coe T]
  exact isNonsingularLinearMap_idemLinMap_iff (idemFst T.1) (idemSnd T.1)

/-- If $T \in L_1^{nm} \times_e L_1^{nm}$ is invertible, then its $\mathbb{C}$-linear inverse
$T^{-1}$ belongs to $L_1^{mn} \times_e L_1^{mn}$. -/
theorem linearMapInv_mem_idemLinSubspace {m n : ℕ} {T : BicomplexVecComplexHom m n}
    (hmem : T ∈ idemLinSubspace m n) (hT : IsInvertibleLinearMap T) :
    linearMapInv T hT ∈ idemLinSubspace n m := by
  rw [mem_idemLinSubspace_iff_bicomplex_smul]
  intro α η
  have hTsmul := (mem_idemLinSubspace_iff_bicomplex_smul T).mp hmem
  have hinj : Function.Injective T := ((isInvertibleLinearMap_iff_bijective T).mp hT).1
  have hcomp (x : Fin m → Bicomplex) : T (linearMapInv T hT x) = x :=
    LinearMap.congr_fun (comp_linearMapInv T hT) x
  apply hinj
  rw [hTsmul, hcomp, hcomp]

/-- Bundled $\mathbb{C}$-linear equivalence $\mathbb{C}_2^n \simeq_{\mathbb{C}} \mathbb{C}_2^m$
induced by a pair of $\mathbb{C}$-linear equivalences $e_1', e_2' \colon \mathbb{C}^n
\simeq_{\mathbb{C}} \mathbb{C}^m$. -/
noncomputable def idemLinearEquiv {m n : ℕ} (e₁' e₂' : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    (Fin n → Bicomplex) ≃ₗ[ℂ] (Fin m → Bicomplex) where
  toFun := idemLinMap e₁'.toLinearMap e₂'.toLinearMap
  invFun := idemLinMap e₁'.symm.toLinearMap e₂'.symm.toLinearMap
  left_inv ξ := by
    simpa using LinearMap.congr_fun (idemLinMap_comp e₁'.symm.toLinearMap e₂'.symm.toLinearMap
      e₁'.toLinearMap e₂'.toLinearMap) ξ
  right_inv η := by
    simpa using LinearMap.congr_fun (idemLinMap_comp e₁'.toLinearMap e₂'.toLinearMap
      e₁'.symm.toLinearMap e₂'.symm.toLinearMap) η
  map_add' := (idemLinMap e₁'.toLinearMap e₂'.toLinearMap).map_add
  map_smul' := (idemLinMap e₁'.toLinearMap e₂'.toLinearMap).map_smul

lemma idemLinearEquiv_def {m n : ℕ} (e₁' e₂' : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ))
    (ξ : Fin n → Bicomplex) :
    idemLinearEquiv e₁' e₂' ξ = idemLinMap e₁'.toLinearMap e₂'.toLinearMap ξ := rfl

@[simp] theorem toLinearMap_idemLinearEquiv {m n : ℕ} (e₁' e₂' : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    (idemLinearEquiv e₁' e₂').toLinearMap = idemLinMap e₁'.toLinearMap e₂'.toLinearMap := rfl

@[simp] theorem symm_idemLinearEquiv {m n : ℕ} (e₁' e₂' : (Fin n → ℂ) ≃ₗ[ℂ] (Fin m → ℂ)) :
    (idemLinearEquiv e₁' e₂').symm = idemLinearEquiv e₁'.symm e₂'.symm := rfl

/-! ### 6. Matrix of a composition and the square operator algebra isomorphism -/

/-- Multiplicativity of the componentwise idempotent matrix representation under composition:
$[(e_1 S_1 + e_2 S_2) \circ (e_1 T_1 + e_2 T_2)]^{\mathcal{B}_1}_{\mathcal{B}_3} =
[e_1 S_1 + e_2 S_2]^{\mathcal{B}_2}_{\mathcal{B}_3} \cdot
[e_1 T_1 + e_2 T_2]^{\mathcal{B}_1}_{\mathcal{B}_2}$. -/
theorem idemLinMapToMatrix_comp {k m n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (b₃ : Module.Basis (Fin k) ℂ (Fin k → ℂ))
    (S₁ S₂ : ComplexVecHom k m) (T₁ T₂ : ComplexVecHom m n) :
    idemLinMapToMatrix b₁ b₃ (S₁.comp T₁) (S₂.comp T₂) =
      idemLinMapToMatrix b₂ b₃ S₁ S₂ * idemLinMapToMatrix b₁ b₂ T₁ T₂ := by
  rw [idemLinMapToMatrix_def, idemLinMapToMatrix_def, idemLinMapToMatrix_def,
    e₁_smul_embedMat_add_e₂_smul_embedMat_mul,
    LinearMap.toMatrix_comp b₁ b₂ b₃ S₁ T₁, LinearMap.toMatrix_comp b₁ b₂ b₃ S₂ T₂]

/-- Multiplicativity $[S \circ T]^{\mathcal{B}_1}_{\mathcal{B}_3} =
[S]^{\mathcal{B}_2}_{\mathcal{B}_3} \cdot [T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ of the idempotent
matrix representation for $S \in L_1^{mk} \times_e L_1^{mk}$ and
$T \in L_1^{nm} \times_e L_1^{nm}$. -/
theorem idemToMatrix_comp {k m n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (b₃ : Module.Basis (Fin k) ℂ (Fin k → ℂ))
    (S : ↥(idemLinSubspace k m)) (T : ↥(idemLinSubspace m n)) :
    idemToMatrix b₁ b₃ ⟨S.1.comp T.1, comp_mem_idemLinSubspace S.2 T.2⟩ =
      idemToMatrix b₂ b₃ S * idemToMatrix b₁ b₂ T := by
  rw [idemToMatrix_def, idemToMatrix_def, idemToMatrix_def, idemFst_comp_of_mem S.2 T.2,
    idemSnd_comp_of_mem S.2 T.2, idemLinMapToMatrix_comp]

/-- Single-basis multiplicativity $[e_1(S_1 \circ T_1) + e_2(S_2 \circ T_2)]_{\mathcal{B}} =
[e_1 S_1 + e_2 S_2]_{\mathcal{B}} \cdot [e_1 T_1 + e_2 T_2]_{\mathcal{B}}$ on $\mathbb{C}_2^n$. -/
theorem idemLinMapEndoToMatrix_comp {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (S₁ S₂ T₁ T₂ : ComplexVecHom n n) :
    idemLinMapEndoToMatrix b (S₁.comp T₁) (S₂.comp T₂) =
      idemLinMapEndoToMatrix b S₁ S₂ * idemLinMapEndoToMatrix b T₁ T₂ := by
  rw [idemLinMapEndoToMatrix_def, idemLinMapEndoToMatrix_def, idemLinMapEndoToMatrix_def,
    idemLinMapToMatrix_comp]

/-- Single-basis multiplicativity $[S \circ T]_{\mathcal{B}} = [S]_{\mathcal{B}} \cdot
[T]_{\mathcal{B}}$ for operators $S, T \in L_1^{nn} \times_e L_1^{nn}$. -/
theorem idemEndoToMatrix_comp {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (S T : ↥(idemLinSubspace n n)) :
    idemEndoToMatrix b ⟨S.1.comp T.1, comp_mem_idemLinSubspace S.2 T.2⟩ =
      idemEndoToMatrix b S * idemEndoToMatrix b T := by
  rw [idemEndoToMatrix_def, idemEndoToMatrix_def, idemEndoToMatrix_def, idemToMatrix_comp]

/-- The $\mathbb{C}$-subalgebra $L_1^{nn} \times_e L_1^{nn} \le
\mathrm{End}_{\mathbb{C}}(\mathbb{C}_2^n)$ of idempotent-product linear operators on
$\mathbb{C}_2^n$. -/
noncomputable def idemEndoSubalgebra (n : ℕ) :
    Subalgebra ℂ (Module.End ℂ (Fin n → Bicomplex)) where
  carrier := (idemLinSubspace n n : Set (Module.End ℂ (Fin n → Bicomplex)))
  mul_mem' {S T} hS hT := comp_mem_idemLinSubspace hS hT
  one_mem' := id_mem_idemLinSubspace n
  add_mem' {S T} hS hT := (idemLinSubspace n n).add_mem hS hT
  zero_mem' := (idemLinSubspace n n).zero_mem
  algebraMap_mem' α := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (idemLinSubspace n n).smul_mem α (id_mem_idemLinSubspace n)

lemma idemEndoSubalgebra_def (n : ℕ) :
    Subalgebra.toSubmodule (idemEndoSubalgebra n) = idemLinSubspace n n := SetLike.ext' rfl

@[simp] theorem toSubmodule_idemEndoSubalgebra (n : ℕ) :
    Subalgebra.toSubmodule (idemEndoSubalgebra n) = idemLinSubspace n n := SetLike.ext' rfl

@[simp] theorem mem_idemEndoSubalgebra_iff {n : ℕ} {f : Module.End ℂ (Fin n → Bicomplex)} :
    f ∈ idemEndoSubalgebra n ↔ f ∈ idemLinSubspace n n := Iff.rfl

/-- Bundled $\mathbb{C}$-algebra isomorphism $(L_1^{nn} \times_e L_1^{nn}) \simeq_{\mathbb{C}}
\mathbb{C}_2^{n \times n}$ sending an operator $T$ to $[T]_{\mathcal{B}}$ with respect to an
ordered basis $\mathcal{B}$ of $\mathbb{C}^n$. -/
noncomputable def idemEndoToMatrixAlgEquiv {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) :
    ↥(idemEndoSubalgebra n) ≃ₐ[ℂ] Matrix (Fin n) (Fin n) Bicomplex :=
  AlgEquiv.ofLinearEquiv (idemToMatrixLinearEquiv b b) (idemToMatrix_id b)
    (fun S T ↦ idemToMatrix_comp b b b S T)

lemma idemEndoToMatrixAlgEquiv_def {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (T : ↥(idemEndoSubalgebra n)) : idemEndoToMatrixAlgEquiv b T = idemEndoToMatrix b T := rfl

@[simp] theorem idemEndoToMatrixAlgEquiv_apply {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (T : ↥(idemEndoSubalgebra n)) : idemEndoToMatrixAlgEquiv b T = idemEndoToMatrix b T := rfl

@[simp] theorem coe_idemEndoToMatrixAlgEquiv_symm_apply {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (A : Matrix (Fin n) (Fin n) Bicomplex) :
    ((idemEndoToMatrixAlgEquiv b).symm A : Module.End ℂ (Fin n → Bicomplex)) =
      idemLinMap (Matrix.toLin b b (matMinus A)) (Matrix.toLin b b (matPlus A)) := rfl

/-! ### 7. Invertible and non-singular bicomplex matrices -/

/-- A square matrix $A \in R^{n \times n}$ over a semiring $R$ is invertible if there exists a
matrix $B \in R^{n \times n}$ satisfying $A B = I_n$ and $B A = I_n$. -/
def IsInvertibleMatrix {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R) : Prop :=
  ∃ B : Matrix (Fin n) (Fin n) R, A * B = 1 ∧ B * A = 1

lemma isInvertibleMatrix_def {n : ℕ} {R : Type*} [Semiring R] (A : Matrix (Fin n) (Fin n) R) :
    IsInvertibleMatrix A ↔ ∃ B : Matrix (Fin n) (Fin n) R, A * B = 1 ∧ B * A = 1 := Iff.rfl

@[simp] theorem isInvertibleMatrix_iff_isUnit {n : ℕ} {R : Type*} [Semiring R]
    (A : Matrix (Fin n) (Fin n) R) : IsInvertibleMatrix A ↔ IsUnit A := by
  rw [isInvertibleMatrix_def, isUnit_iff_exists]

/-- A square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$ is non-singular if its determinant
$\det A$ is a non-zero-divisor (non-singular element) of $\mathbb{C}_2$. -/
def IsNonsingularBicomplexMatrix {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) : Prop :=
  Matrix.det A ∈ nonZeroDivisors Bicomplex

lemma isNonsingularBicomplexMatrix_def {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsNonsingularBicomplexMatrix A ↔ Matrix.det A ∈ nonZeroDivisors Bicomplex := Iff.rfl

/-- Idempotent decomposition $\det A = (\det A^-) e_1 + (\det A^+) e_2$ of the determinant of a
square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$. -/
theorem det_bicomplex_eq_idem {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    Matrix.det A = Matrix.det (matMinus A) • e₁ + Matrix.det (matPlus A) • e₂ := by
  rw [← idemMinus_det, ← idemPlus_det, ← eq_idemMinus_smul_add_idemPlus_smul]

/-- Determinant splitting $\det(e_1 A_1 + e_2 A_2) = (\det A_1) e_1 + (\det A_2) e_2$ for complex
square matrices $A_1, A_2 \in \mathbb{C}^{n \times n}$. -/
theorem det_e₁_smul_add_e₂_smul {n : ℕ} (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    Matrix.det (e₁ • embedMat A₁ + e₂ • embedMat A₂) =
      Matrix.det A₁ • e₁ + Matrix.det A₂ • e₂ := by
  rw [det_bicomplex_eq_idem]
  congr 2 <;> simp

/-- Unit characterization of a square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$: $A$ is a
unit if and only if both complex idempotent components $A^-$ and $A^+$ are units. -/
theorem isUnit_bicomplex_matrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsUnit A ↔ IsUnit (matMinus A) ∧ IsUnit (matPlus A) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_idem, idemMinus_det, idemPlus_det, isUnit_iff_ne_zero, isUnit_iff_ne_zero]

/-- Unit characterization for $e_1 A_1 + e_2 A_2 \in \mathbb{C}_2^{n \times n}$: the idempotent
combination is a unit if and only if both $A_1$ and $A_2$ are units in $\mathbb{C}^{n \times n}$. -/
theorem isUnit_e₁_smul_embedMat_add_e₂_smul_embedMat_iff {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    IsUnit (e₁ • embedMat A₁ + e₂ • embedMat A₂) ↔ IsUnit A₁ ∧ IsUnit A₂ := by
  rw [isUnit_bicomplex_matrix_iff]
  simp

/-- Invertibility criterion for a square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$: $A$ is
invertible if and only if both complex components $A^-$ and $A^+$ are invertible. -/
theorem isInvertibleMatrix_bicomplex_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsInvertibleMatrix A ↔ IsInvertibleMatrix (matMinus A) ∧ IsInvertibleMatrix (matPlus A) := by
  rw [isInvertibleMatrix_iff_isUnit, isInvertibleMatrix_iff_isUnit, isInvertibleMatrix_iff_isUnit,
    isUnit_bicomplex_matrix_iff]

/-- Explicit matrix inverse formula $(e_1 A_1 + e_2 A_2)^{-1} = e_1 A_1^{-1} + e_2 A_2^{-1}$ for
invertible complex square matrices $A_1, A_2 \in \mathbb{C}^{n \times n}$. -/
theorem e₁_smul_embedMat_add_e₂_smul_embedMat_inv {n : ℕ}
    {A₁ A₂ : Matrix (Fin n) (Fin n) ℂ} (hA₁ : IsUnit A₁) (hA₂ : IsUnit A₂) :
    (e₁ • embedMat A₁ + e₂ • embedMat A₂)⁻¹ = e₁ • embedMat A₁⁻¹ + e₂ • embedMat A₂⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [e₁_smul_embedMat_add_e₂_smul_embedMat_mul,
    Matrix.mul_nonsing_inv A₁ ((Matrix.isUnit_iff_isUnit_det A₁).mp hA₁),
    Matrix.mul_nonsing_inv A₂ ((Matrix.isUnit_iff_isUnit_det A₂).mp hA₂),
    embedMat_one, ← add_smul, e₁_add_e₂, one_smul]

/-- Componentwise matrix inverse formula $A^{-1} = e_1 (A^-)^{-1} + e_2 (A^+)^{-1}$ for an
invertible square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$. -/
theorem bicomplex_matrix_inv_eq_idem {n : ℕ} {A : Matrix (Fin n) (Fin n) Bicomplex}
    (hA : IsUnit A) :
    A⁻¹ = e₁ • embedMat (matMinus A)⁻¹ + e₂ • embedMat (matPlus A)⁻¹ := by
  rcases (isUnit_bicomplex_matrix_iff A).mp hA with ⟨h₁, h₂⟩
  conv_lhs => rw [mat_eq_e₁_smul_add_e₂_smul A]
  exact e₁_smul_embedMat_add_e₂_smul_embedMat_inv h₁ h₂

/-- Non-singularity criterion for a square bicomplex matrix $A \in \mathbb{C}_2^{n \times n}$: $A$
is non-singular if and only if both $\det(A^-) \neq 0$ and $\det(A^+) \neq 0$. -/
theorem isNonsingularBicomplexMatrix_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsNonsingularBicomplexMatrix A ↔ Matrix.det (matMinus A) ≠ 0 ∧ Matrix.det (matPlus A) ≠ 0 := by
  rw [isNonsingularBicomplexMatrix_def, mem_nonZeroDivisors_iff_idem, idemMinus_det, idemPlus_det]

/-- Non-singularity criterion for $e_1 A_1 + e_2 A_2 \in \mathbb{C}_2^{n \times n}$ in terms of the
complex determinants $\det A_1$ and $\det A_2$. -/
theorem isNonsingularBicomplexMatrix_e₁_smul_add_e₂_smul_iff {n : ℕ}
    (A₁ A₂ : Matrix (Fin n) (Fin n) ℂ) :
    IsNonsingularBicomplexMatrix (e₁ • embedMat A₁ + e₂ • embedMat A₂) ↔
      Matrix.det A₁ ≠ 0 ∧ Matrix.det A₂ ≠ 0 := by
  rw [isNonsingularBicomplexMatrix_iff]
  simp

/-- Over $\mathbb{C}_2$, a square matrix is non-singular if and only if it is invertible. -/
theorem isNonsingularBicomplexMatrix_iff_isInvertibleMatrix {n : ℕ}
    (A : Matrix (Fin n) (Fin n) Bicomplex) :
    IsNonsingularBicomplexMatrix A ↔ IsInvertibleMatrix A := by
  rw [isNonsingularBicomplexMatrix_def, ← isUnit_iff_mem_nonZeroDivisors,
    ← Matrix.isUnit_iff_isUnit_det, isInvertibleMatrix_iff_isUnit]

private lemma isInvertibleLinearMap_complex_endo_iff_isUnit_toMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (f : ComplexVecHom n n) :
    IsInvertibleLinearMap f ↔ IsUnit (LinearMap.toMatrix b b f) := by
  rw [isInvertibleLinearMap_def, isUnit_iff_exists]
  constructor
  · rintro ⟨g, hgf, hfg⟩
    refine ⟨LinearMap.toMatrix b b g, ?_, ?_⟩
    · rw [← LinearMap.toMatrix_comp b b b f g, hfg, LinearMap.toMatrix_id]
    · rw [← LinearMap.toMatrix_comp b b b g f, hgf, LinearMap.toMatrix_id]
  · rintro ⟨B, hAB, hBA⟩
    refine ⟨Matrix.toLin b b B, ?_, ?_⟩
    · apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, hBA, LinearMap.toMatrix_id]
    · apply (LinearMap.toMatrix b b).injective
      rw [LinearMap.toMatrix_comp b b b, LinearMap.toMatrix_toLin, hAB, LinearMap.toMatrix_id]

/-- An operator $T \in L_1^{nn} \times_e L_1^{nn}$ is invertible if and only if its matrix
representation $[T]_{\mathcal{B}}$ with respect to an ordered basis $\mathcal{B}$ of
$\mathbb{C}^n$ is invertible. -/
theorem isInvertibleLinearMap_iff_isInvertibleMatrix_idemEndoToMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (T : ↥(idemLinSubspace n n)) :
    IsInvertibleLinearMap T.1 ↔ IsInvertibleMatrix (idemEndoToMatrix b T) := by
  rw [isInvertibleLinearMap_idemLinSubspace_iff, isInvertibleMatrix_bicomplex_iff,
    isInvertibleMatrix_iff_isUnit, isInvertibleMatrix_iff_isUnit, matMinus_idemEndoToMatrix,
    matPlus_idemEndoToMatrix, isInvertibleLinearMap_complex_endo_iff_isUnit_toMatrix b,
    isInvertibleLinearMap_complex_endo_iff_isUnit_toMatrix b]

/-- Componentwise operator-matrix invertibility equivalence: $e_1 T_1 + e_2 T_2 \in
L_1^{nn} \times_e L_1^{nn}$ is invertible if and only if $[e_1 T_1 + e_2 T_2]_{\mathcal{B}}$ is a
unit in $\mathbb{C}_2^{n \times n}$. -/
theorem isInvertibleLinearMap_idemLinMap_iff_isUnit_idemLinMapEndoToMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (T₁ T₂ : ComplexVecHom n n) :
    IsInvertibleLinearMap (idemLinMap T₁ T₂) ↔ IsUnit (idemLinMapEndoToMatrix b T₁ T₂) := by
  have h := isInvertibleLinearMap_iff_isInvertibleMatrix_idemEndoToMatrix b
    ⟨idemLinMap T₁ T₂, idemLinMap_mem_idemLinSubspace T₁ T₂⟩
  simpa using h

/-- Matrix representation of the inverse operator: $[T^{-1}]_{\mathcal{B}} =
([T]_{\mathcal{B}})^{-1}$ for every invertible operator $T \in L_1^{nn} \times_e L_1^{nn}$. -/
theorem idemEndoToMatrix_linearMapInv {n : ℕ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ))
    (T : ↥(idemLinSubspace n n)) (hT : IsInvertibleLinearMap T.1) :
    idemEndoToMatrix b ⟨linearMapInv T.1 hT, linearMapInv_mem_idemLinSubspace T.2 hT⟩ =
      (idemEndoToMatrix b T)⁻¹ := by
  symm
  apply Matrix.inv_eq_right_inv
  rw [← idemEndoToMatrix_comp]
  have hcomp :
      (⟨T.1.comp (linearMapInv T.1 hT),
          comp_mem_idemLinSubspace T.2 (linearMapInv_mem_idemLinSubspace T.2 hT)⟩ :
        ↥(idemLinSubspace n n)) =
      ⟨LinearMap.id, id_mem_idemLinSubspace n⟩ :=
    Subtype.ext (comp_linearMapInv T.1 hT)
  rw [hcomp, idemEndoToMatrix_id]

/-- Non-singularity companion for square operators: $T \in L_1^{nn} \times_e L_1^{nn}$ is
non-singular if and only if $[T]_{\mathcal{B}}$ is a non-singular bicomplex matrix. -/
theorem isNonsingularLinearMap_iff_isNonsingularBicomplexMatrix_idemEndoToMatrix {n : ℕ}
    (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (T : ↥(idemLinSubspace n n)) :
    IsNonsingularLinearMap T.1 ↔ IsNonsingularBicomplexMatrix (idemEndoToMatrix b T) := by
  rw [isNonsingularBicomplexMatrix_iff_isInvertibleMatrix,
    ← isInvertibleLinearMap_iff_isInvertibleMatrix_idemEndoToMatrix b T,
    isNonsingularLinearMap_idemLinSubspace_iff, isInvertibleLinearMap_idemLinSubspace_iff]
  have hinj_bij (f : ComplexVecHom n n) :
      IsNonsingularLinearMap f ↔ IsInvertibleLinearMap f := by
    rw [isNonsingularLinearMap_iff_injective, isInvertibleLinearMap_iff_bijective]
    exact ⟨fun h ↦ ⟨h, LinearMap.injective_iff_surjective.mp h⟩, fun h ↦ h.1⟩
  rw [hinj_bij, hinj_bij]

/-- Rectangular two-basis invertibility equivalence: a map $T \in L_1^{nm} \times_e L_1^{nm}$ is
invertible if and only if its $m \times n$ matrix representation
$[T]^{\mathcal{B}_1}_{\mathcal{B}_2}$ admits a two-sided $n \times m$ multiplicative inverse. -/
theorem isInvertibleLinearMap_iff_exists_matrix_mul_eq_one {m n : ℕ}
    (b₁ : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (b₂ : Module.Basis (Fin m) ℂ (Fin m → ℂ))
    (T : ↥(idemLinSubspace m n)) :
    IsInvertibleLinearMap T.1 ↔
      ∃ B : Matrix (Fin n) (Fin m) Bicomplex,
        B * idemToMatrix b₁ b₂ T = 1 ∧ idemToMatrix b₁ b₂ T * B = 1 := by
  constructor
  · intro hT
    let S : ↥(idemLinSubspace n m) := ⟨linearMapInv T.1 hT, linearMapInv_mem_idemLinSubspace T.2 hT⟩
    refine ⟨idemToMatrix b₂ b₁ S, ?_, ?_⟩
    · rw [← idemToMatrix_comp]
      have hST :
          (⟨S.1.comp T.1, comp_mem_idemLinSubspace S.2 T.2⟩ : ↥(idemLinSubspace n n)) =
            ⟨LinearMap.id, id_mem_idemLinSubspace n⟩ :=
        Subtype.ext (linearMapInv_comp T.1 hT)
      rw [hST, idemToMatrix_id]
    · rw [← idemToMatrix_comp]
      have hTS :
          (⟨T.1.comp S.1, comp_mem_idemLinSubspace T.2 S.2⟩ : ↥(idemLinSubspace m m)) =
            ⟨LinearMap.id, id_mem_idemLinSubspace m⟩ :=
        Subtype.ext (comp_linearMapInv T.1 hT)
      rw [hTS, idemToMatrix_id]
  · rintro ⟨B, hBA, hAB⟩
    rw [isInvertibleLinearMap_idemLinSubspace_iff]
    have h₁L : matMinus B * LinearMap.toMatrix b₁ b₂ (idemFst T.1) = 1 := by
      simpa using congr_arg matMinus hBA
    have h₁R : LinearMap.toMatrix b₁ b₂ (idemFst T.1) * matMinus B = 1 := by
      simpa using congr_arg matMinus hAB
    have h₂L : matPlus B * LinearMap.toMatrix b₁ b₂ (idemSnd T.1) = 1 := by
      simpa using congr_arg matPlus hBA
    have h₂R : LinearMap.toMatrix b₁ b₂ (idemSnd T.1) * matPlus B = 1 := by
      simpa using congr_arg matPlus hAB
    refine ⟨⟨Matrix.toLin b₂ b₁ (matMinus B), ?_, ?_⟩,
      ⟨Matrix.toLin b₂ b₁ (matPlus B), ?_, ?_⟩⟩
    · apply (LinearMap.toMatrix b₁ b₁).injective
      rw [LinearMap.toMatrix_comp b₁ b₂ b₁, LinearMap.toMatrix_toLin, h₁L, LinearMap.toMatrix_id]
    · apply (LinearMap.toMatrix b₂ b₂).injective
      rw [LinearMap.toMatrix_comp b₂ b₁ b₂, LinearMap.toMatrix_toLin, h₁R, LinearMap.toMatrix_id]
    · apply (LinearMap.toMatrix b₁ b₁).injective
      rw [LinearMap.toMatrix_comp b₁ b₂ b₁, LinearMap.toMatrix_toLin, h₂L, LinearMap.toMatrix_id]
    · apply (LinearMap.toMatrix b₂ b₂).injective
      rw [LinearMap.toMatrix_comp b₂ b₁ b₂, LinearMap.toMatrix_toLin, h₂R, LinearMap.toMatrix_id]

/-! ### 8. Non-degenerate $n = 2$ intended-domain sanity and joint-satisfiability benchmarks -/

/-- First invertible operator $T_1(a, b) = (a + b, b)$ on $\mathbb{C}^2$ for the $n = 2$
joint-satisfiability benchmark. -/
def benchmarkMap₁ : ComplexVecHom 2 2 where
  toFun v := ![v 0 + v 1, v 1]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [add_add_add_comm]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_add]

/-- Second invertible operator $T_2(a, b) = (2a, a + b)$ on $\mathbb{C}^2$ for the $n = 2$
joint-satisfiability benchmark. -/
def benchmarkMap₂ : ComplexVecHom 2 2 where
  toFun v := ![2 * v 0, v 0 + v 1]
  map_add' u v := funext fun i ↦ by fin_cases i <;> simp [mul_add, add_add_add_comm]
  map_smul' c v := funext fun i ↦ by fin_cases i <;> simp [mul_add, mul_left_comm]

lemma benchmarkMap₁_def (v : Fin 2 → ℂ) :
    (benchmarkMap₁ : ComplexVecHom 2 2) v = ![v 0 + v 1, v 1] := rfl

lemma benchmarkMap₂_def (v : Fin 2 → ℂ) :
    (benchmarkMap₂ : ComplexVecHom 2 2) v = ![2 * v 0, v 0 + v 1] := rfl

@[simp] lemma benchmarkMap₁_apply (v : Fin 2 → ℂ) : benchmarkMap₁ v = ![v 0 + v 1, v 1] := rfl
@[simp] lemma benchmarkMap₂_apply (v : Fin 2 → ℂ) : benchmarkMap₂ v = ![2 * v 0, v 0 + v 1] := rfl

/-- Explicit $2 \times 2$ bicomplex inverse matrix of
`idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂` with respect to the non-standard
ordered basis $\mathcal{B}_1 = \{(1, 1), (1, 0)\}$. -/
noncomputable def benchmarkInvMatrix : Matrix (Fin 2) (Fin 2) Bicomplex :=
  Matrix.of ![![e₁ + (2⁻¹ : ℂ) • e₂, -(2⁻¹ : ℂ) • e₂], ![-e₁, 1]]

lemma benchmarkInvMatrix_def :
    benchmarkInvMatrix =
      Matrix.of ![![e₁ + (2⁻¹ : ℂ) • e₂, -(2⁻¹ : ℂ) • e₂], ![-e₁, 1]] := rfl

private lemma toMatrix_benchmarkMap₁ :
    LinearMap.toMatrix exampleBasis₁ exampleBasis₁ benchmarkMap₁ =
      Matrix.of ![![(1 : ℂ), 0], ![1, 1]] :=
  Matrix.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply]

private lemma toMatrix_benchmarkMap₂ :
    LinearMap.toMatrix exampleBasis₁ exampleBasis₁ benchmarkMap₂ =
      Matrix.of ![![(2 : ℂ), 1], ![0, 1]] :=
  Matrix.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply] <;> norm_num

/-- Explicit $2 \times 2$ matrix representation of `idemLinMap benchmarkMap₁ benchmarkMap₂` in the
non-standard ordered basis `exampleBasis₁`. -/
theorem idemLinMapEndoToMatrix_benchmark :
    idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂ =
      Matrix.of ![![e₁ + (2 : ℂ) • e₂, e₂], ![e₁, 1]] := by
  rw [idemLinMapEndoToMatrix_def, idemLinMapToMatrix_def, toMatrix_benchmarkMap₁,
    toMatrix_benchmarkMap₂]
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;> (apply ext_idem <;> simp)

/-- Joint non-vacuity and intended-domain sanity benchmark on $\mathbb{C}_2^2$ with distinct
invertible components $T_1 \neq T_2$ and the non-standard ordered basis `exampleBasis₁`. -/
theorem benchmark_joint_satisfiability :
    benchmarkMap₁ ≠ benchmarkMap₂ ∧
      IsInvertibleLinearMap (idemLinMap benchmarkMap₁ benchmarkMap₂) ∧
      IsNonsingularLinearMap (idemLinMap benchmarkMap₁ benchmarkMap₂) ∧
      IsNonsingularBicomplexMatrix
        (idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂) ∧
      IsInvertibleMatrix
        (idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂) ∧
      Module.finrank ℂ (LinearMap.range (idemLinMap benchmarkMap₁ benchmarkMap₂)) = 4 ∧
      Module.finrank ℂ (LinearMap.ker (idemLinMap benchmarkMap₁ benchmarkMap₂)) = 0 ∧
      idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂ * benchmarkInvMatrix = 1 ∧
      benchmarkInvMatrix *
        idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂ = 1 := by
  have hne : benchmarkMap₁ ≠ benchmarkMap₂ := by
    intro h
    have hval := congr_arg (fun f : ComplexVecHom 2 2 ↦ f ![1, 0] 0) h
    norm_num [benchmarkMap₁_apply, benchmarkMap₂_apply] at hval
  have hidem_mul {M N : Matrix (Fin 2) (Fin 2) Bicomplex}
      (hm : matMinus M * matMinus N = 1) (hp : matPlus M * matPlus N = 1) : M * N = 1 :=
    matAlgEquivProd.injective (Prod.ext
      (by rw [matAlgEquivProd_apply, matAlgEquivProd_apply, matMinus_mul, matMinus_one, hm])
      (by rw [matAlgEquivProd_apply, matAlgEquivProd_apply, matPlus_mul, matPlus_one, hp]))
  have hmulR :
      idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂ * benchmarkInvMatrix = 1 :=
    hidem_mul
      (by
        rw [matMinus_idemLinMapEndoToMatrix, toMatrix_benchmarkMap₁, benchmarkInvMatrix_def]
        exact Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by
        rw [matPlus_idemLinMapEndoToMatrix, toMatrix_benchmarkMap₂, benchmarkInvMatrix_def]
        exact Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hmulL :
      benchmarkInvMatrix *
        idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂ = 1 :=
    hidem_mul
      (by
        rw [matMinus_idemLinMapEndoToMatrix, toMatrix_benchmarkMap₁, benchmarkInvMatrix_def]
        exact Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by
        rw [matPlus_idemLinMapEndoToMatrix, toMatrix_benchmarkMap₂, benchmarkInvMatrix_def]
        exact Matrix.ext fun i j ↦ by
          fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hinvMat :
      IsInvertibleMatrix (idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂) :=
    ⟨benchmarkInvMatrix, hmulR, hmulL⟩
  have hnonsingMat :
      IsNonsingularBicomplexMatrix
        (idemLinMapEndoToMatrix exampleBasis₁ benchmarkMap₁ benchmarkMap₂) :=
    (isNonsingularBicomplexMatrix_iff_isInvertibleMatrix _).mpr hinvMat
  have hinvMap : IsInvertibleLinearMap (idemLinMap benchmarkMap₁ benchmarkMap₂) := by
    rw [isInvertibleLinearMap_idemLinMap_iff_isUnit_idemLinMapEndoToMatrix exampleBasis₁,
      ← isInvertibleMatrix_iff_isUnit]
    exact hinvMat
  have hnonsingMap : IsNonsingularLinearMap (idemLinMap benchmarkMap₁ benchmarkMap₂) := by
    have h := isNonsingularLinearMap_iff_isNonsingularBicomplexMatrix_idemEndoToMatrix exampleBasis₁
      ⟨idemLinMap benchmarkMap₁ benchmarkMap₂,
        idemLinMap_mem_idemLinSubspace benchmarkMap₁ benchmarkMap₂⟩
    rw [idemEndoToMatrix_idemLinMap] at h
    exact h.mpr hnonsingMat
  have hker : Module.finrank ℂ (LinearMap.ker (idemLinMap benchmarkMap₁ benchmarkMap₂)) = 0 := by
    rw [(isNonsingularLinearMap_def _).mp hnonsingMap, finrank_bot]
  have hran : Module.finrank ℂ (LinearMap.range (idemLinMap benchmarkMap₁ benchmarkMap₂)) = 4 := by
    have hrn := finrank_range_add_finrank_ker_idemLinMap benchmarkMap₁ benchmarkMap₂
    omega
  exact ⟨hne, hinvMap, hnonsingMap, hnonsingMat, hinvMat, hran, hker, hmulR, hmulL⟩

/-- Diagonal $2 \times 2$ zero-divisor matrix $\mathrm{diag}(e_1, 1)$ demonstrating that nonzero
determinant ($\det = e_1 \neq 0$) does not suffice for bicomplex matrix non-singularity. -/
noncomputable def singularBenchmarkMatrix : Matrix (Fin 2) (Fin 2) Bicomplex :=
  Matrix.of ![![e₁, 0], ![0, 1]]

lemma singularBenchmarkMatrix_def :
    singularBenchmarkMatrix = Matrix.of ![![e₁, 0], ![0, 1]] := rfl

/-- Sharpness witness for `Bicomplex.IsNonsingularBicomplexMatrix`: `singularBenchmarkMatrix` has
nonzero determinant $e_1 \neq 0$, yet is neither non-singular nor invertible over $\mathbb{C}_2$. -/
theorem singularBenchmarkMatrix_det_ne_zero_and_not_nonsingular :
    Matrix.det singularBenchmarkMatrix = e₁ ∧
      Matrix.det singularBenchmarkMatrix ≠ 0 ∧
      ¬ IsNonsingularBicomplexMatrix singularBenchmarkMatrix ∧
      ¬ IsInvertibleMatrix singularBenchmarkMatrix := by
  have hdet : Matrix.det singularBenchmarkMatrix = e₁ := by
    rw [singularBenchmarkMatrix_def, Matrix.det_fin_two_of]
    simp
  have hnot : ¬ IsNonsingularBicomplexMatrix singularBenchmarkMatrix := by
    rw [isNonsingularBicomplexMatrix_def, hdet, mem_nonZeroDivisors_iff_idem]
    simp
  refine ⟨hdet, hdet ▸ e₁_ne_zero, hnot, ?_⟩
  rwa [← isNonsingularBicomplexMatrix_iff_isInvertibleMatrix]

end Bicomplex

end Papers.arxiv_2312_00361
