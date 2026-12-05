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

public import Papers.arxiv_2312_00361.Preliminaries

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Bicomplex Matrices and Idempotent Product Linear Transformations

This module formalizes the spaces $L_1^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}^n,
\mathbb{C}^m)$ and $L_2^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}_2^n, \mathbb{C}_2^m)$ of
$\mathbb{C}$-linear transformations, the idempotent product $L_1^{nm} \times_e L_1^{nm}$ of
$\mathbb{C}$-linear maps on bicomplex space, its algebraic and dimension-theoretic properties, and
its exact relationship with $\mathbb{C}_2$-linear maps from `arXiv:2312.00361v1`.

## Main declarations

- `Bicomplex.ComplexVecHom`, `Bicomplex.BicomplexVecComplexHom`: the $\mathbb{C}$-vector spaces
  $L_1^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}^n, \mathbb{C}^m)$ and
  $L_2^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}_2^n, \mathbb{C}_2^m)$, with parameter order
  `(m n : ℕ)` matching $m \times n$ matrices (`n` is the domain dimension and `m` is the codomain
  dimension).
- `Bicomplex.finrank_complexVecHom`, `Bicomplex.finrank_bicomplexVecComplexHom_eq_mul`,
  `Bicomplex.finrank_bicomplexVecComplexHom_eq_two_mul_mul`,
  `Bicomplex.finrank_bicomplexVecComplexHom`: complex dimension formulas
  $\dim_{\mathbb{C}} L_1^{nm} = mn$ and $\dim_{\mathbb{C}} L_2^{nm} = (2n)(2m) = 4mn$.
- `Bicomplex.nonempty_complexVecHom_linearEquiv_matrix`,
  `Bicomplex.isEmpty_bicomplexVecComplexHom_linearEquiv_matrix`,
  `Bicomplex.nonempty_bicomplexVecComplexHom_linearEquiv_matrix_iff`,
  `Bicomplex.bicomplexMatToVecHom`, `Bicomplex.bicomplexMatToVecHom_injective`,
  `Bicomplex.exists_submodule_lt_top_linearEquiv_matrix`: $\mathbb{C}$-linear isomorphism
  $L_1^{nm} \simeq_{\mathbb{C}} \mathbb{C}^{m \times n}$, non-isomorphism between $L_2^{nm}$ and
  $\mathbb{C}_2^{m \times n}$ for $m, n > 0$, and canonical injective $\mathbb{C}$-linear embedding
  of $\mathbb{C}_2^{m \times n}$ as a proper subspace of $L_2^{nm}$.
- `Bicomplex.idemLinMap`, `Bicomplex.idemProdHom`, `Bicomplex.idemLinSubspace`,
  `Bicomplex.idemFst`, `Bicomplex.idemSnd`, `Bicomplex.idemLinProdEquiv`: the idempotent
  combination $e_1 T_1 + e_2 T_2 \in L_2^{nm}$, set-level idempotent product $A_1 \times_e A_2$,
  subspace $L_1^{nm} \times_e L_1^{nm} \le L_2^{nm}$, explicit choice-free $\mathbb{C}$-linear
  component projections, and the $\mathbb{C}$-linear isomorphism
  $(L_1^{nm} \times L_1^{nm}) \simeq_{\mathbb{C}} (L_1^{nm} \times_e L_1^{nm})$.
- `Bicomplex.idemLinMap_add`, `Bicomplex.smul_idemLinMap`, `Bicomplex.idemLinMap_eq_zero_iff`,
  `Bicomplex.idemLinMap_eq_iff`, `Bicomplex.idemLinMap_comp`: linearity, uniqueness of components,
  and blockwise composition law for $e_1 T_1 + e_2 T_2$.
- `Bicomplex.finrank_idemLinSubspace_eq_two_mul`, `Bicomplex.finrank_idemLinSubspace`,
  `Bicomplex.idemLinSubspaceBasis`: $\dim_{\mathbb{C}}(L_1^{nm} \times_e L_1^{nm}) =
  2 \dim_{\mathbb{C}} L_1^{nm} = 2mn$, together with the explicit lifted basis
  $\{e_1 T_j, e_2 T_j\}$ induced by any basis $\{T_j\}$ of $L_1^{nm}$.
- `Bicomplex.idemLinSubspace_lt_top`, `Bicomplex.idemLinSubspace_ne_top`,
  `Bicomplex.idemLinSubspace_lt_top_iff`, `Bicomplex.conjVecMap`,
  `Bicomplex.conjVecMap_not_mem_idemLinSubspace`: strict subspace inclusion
  $L_1^{nm} \times_e L_1^{nm} \subsetneq L_2^{nm}$ for $m, n > 0$, witnessed explicitly on square
  spaces by componentwise bicomplex conjugation $\xi \mapsto \overline{\xi}$.
- `Bicomplex.idemLinMap_map_smul_bicomplex`,
  `Bicomplex.exists_idemLinMap_ne_components_bicomplex_linear`,
  `Bicomplex.mem_idemLinSubspace_iff_bicomplex_smul`,
  `Bicomplex.idemLinSubspaceEquivBicomplexHom`: $\mathbb{C}_2$-linearity of every element of
  $L_1^{nm} \times_e L_1^{nm}$ and the sharp $\mathbb{C}$-linear equivalence
  $(L_1^{nm} \times_e L_1^{nm}) \simeq_{\mathbb{C}}
  \mathrm{Hom}_{\mathbb{C}_2}(\mathbb{C}_2^n, \mathbb{C}_2^m)$.

## Source correspondence

Corresponds to Section 3 ("Bicomplex Matrices and Linear transformations", lines 306–420), Section
1 line 185, and the remark on $\mathbb{C}_2$-linearity at lines 304 and 434 of
`main.tex` (`arXiv:2312.00361v1`):

- Bicomplex matrix decomposition and dimension (`main.tex` lines 309–320, `\label{2mn}`): already
  formalized in `Papers/arxiv_2312_00361/Preliminaries.lean` as
  `Bicomplex.mat_eq_e₁_smul_add_e₂_smul`, `Bicomplex.finrank_complex_mat`, and
  `Bicomplex.finrank_complex_mat_eq_two_mul`.
- Spaces $L_1^{nm}$ and $L_2^{nm}$, dimension formulas, and matrix non-isomorphism (`main.tex`
  lines 322–332, `\label{rem1}`, `\label{4mn}`): `Bicomplex.ComplexVecHom`,
  `Bicomplex.BicomplexVecComplexHom`, `Bicomplex.finrank_complexVecHom`,
  `Bicomplex.finrank_bicomplexVecComplexHom_eq_mul`,
  `Bicomplex.finrank_bicomplexVecComplexHom_eq_two_mul_mul`,
  `Bicomplex.finrank_bicomplexVecComplexHom`,
  `Bicomplex.nonempty_complexVecHom_linearEquiv_matrix`,
  `Bicomplex.isEmpty_bicomplexVecComplexHom_linearEquiv_matrix`,
  `Bicomplex.nonempty_bicomplexVecComplexHom_linearEquiv_matrix_iff`,
  `Bicomplex.bicomplexMatToVecHom`, `Bicomplex.bicomplexMatToVecHom_injective`,
  `Bicomplex.range_bicomplexMatToVecHom_lt_top`,
  `Bicomplex.exists_injective_linearMap_matrix_bicomplexVecComplexHom`,
  `Bicomplex.exists_submodule_lt_top_linearEquiv_matrix`.
- Idempotent product of linear maps and subspace $L_1^{nm} \times_e L_1^{nm}$ (`main.tex` lines
  182–186 and 334–373, `\label{product}`, `\label{idemproduct}`): `Bicomplex.idemLinMap`,
  `Bicomplex.idemLinMap_apply`, `Bicomplex.vecMinus_idemLinMap_apply`,
  `Bicomplex.vecPlus_idemLinMap_apply`, `Bicomplex.idemLinMap_e₁_smul_embedVec`,
  `Bicomplex.idemLinMap_e₂_smul_embedVec`, `Bicomplex.idemLinMap_id_id`, `Bicomplex.idemProdHom`,
  `Bicomplex.mem_idemProdHom_iff`, `Bicomplex.idemFst`, `Bicomplex.idemSnd`,
  `Bicomplex.idemFst_idemLinMap`, `Bicomplex.idemSnd_idemLinMap`, `Bicomplex.idemLinSubspace`,
  `Bicomplex.coe_idemLinSubspace`, `Bicomplex.mem_idemLinSubspace_iff`,
  `Bicomplex.idemLinMap_mem_idemLinSubspace`, `Bicomplex.idemLinMap_idemFst_idemSnd`,
  `Bicomplex.range_bicomplexMatToVecHom`.
- Algebraic properties of $L_1^{nm} \times_e L_1^{nm}$ (`main.tex` lines 375–392,
  `\label{Proposition1}`, `\label{properties}`): `Bicomplex.idemLinMap_zero`,
  `Bicomplex.idemLinMap_add`, `Bicomplex.smul_idemLinMap`, `Bicomplex.idemLinMap_neg`,
  `Bicomplex.idemLinMap_sub`, `Bicomplex.idemLinMap_eq_zero_iff`, `Bicomplex.idemLinMap_eq_iff`,
  `Bicomplex.idemLinMap_comp`, `Bicomplex.comp_mem_idemLinSubspace`,
  `Bicomplex.idemFst_comp_of_mem`, `Bicomplex.idemSnd_comp_of_mem`, `Bicomplex.idemLinProdEquiv`.
- Dimension and basis lift for $L_1^{nm} \times_e L_1^{nm}$ (`main.tex` lines 394–414,
  `\label{dim1}`): `Bicomplex.finrank_idemLinSubspace_eq_two_mul`,
  `Bicomplex.finrank_idemLinSubspace`, `Bicomplex.idemLinSubspaceBasis`,
  `Bicomplex.idemLinSubspaceBasis_inl`, `Bicomplex.idemLinSubspaceBasis_inr`.
- Strict subspace property (`main.tex` lines 416–419, `\label{remark}`):
  `Bicomplex.idemLinSubspace_lt_top`, `Bicomplex.idemLinSubspace_ne_top`,
  `Bicomplex.idemProdHom_univ_ne_univ`, `Bicomplex.idemLinSubspace_lt_top_iff`,
  `Bicomplex.conjVecMap`, `Bicomplex.conjVecMap_not_mem_idemLinSubspace`.
- Clarification of $\mathbb{C}_2$-linearity of $e_1 T_1 + e_2 T_2$ (`main.tex` lines 304 and 434):
  `Bicomplex.idemLinMap_map_smul_bicomplex`,
  `Bicomplex.exists_idemLinMap_ne_components_bicomplex_linear`,
  `Bicomplex.mem_idemLinSubspace_iff_bicomplex_smul`,
  `Bicomplex.idemLinSubspaceEquivBicomplexHom`, `Bicomplex.finrank_bicomplexLinearMap`.
-/

@[expose] public section

namespace Papers.arxiv_2312_00361

namespace Bicomplex

open scoped Matrix

/-! ### 1. Complex linear map spaces $L_1^{nm}$ and $L_2^{nm}$ -/

/-- The $\mathbb{C}$-vector space $L_1^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}^n,
\mathbb{C}^m)$ of $\mathbb{C}$-linear maps from $\mathbb{C}^n$ to $\mathbb{C}^m$. Note the
parameter order `ComplexVecHom m n`, matching `Matrix (Fin m) (Fin n) ℂ` so that `n` is the domain
dimension and `m` is the codomain dimension. -/
abbrev ComplexVecHom (m n : ℕ) : Type :=
  (Fin n → ℂ) →ₗ[ℂ] (Fin m → ℂ)

/-- The $\mathbb{C}$-vector space $L_2^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}_2^n,
\mathbb{C}_2^m)$ of $\mathbb{C}$-linear maps from $\mathbb{C}_2^n$ to $\mathbb{C}_2^m$. Note the
parameter order `BicomplexVecComplexHom m n`, where `n` is the domain dimension and `m` is the
codomain dimension. -/
abbrev BicomplexVecComplexHom (m n : ℕ) : Type :=
  (Fin n → Bicomplex) →ₗ[ℂ] (Fin m → Bicomplex)

/-- The complex dimension of $L_1^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}^n, \mathbb{C}^m)$ is
$mn$. -/
theorem finrank_complexVecHom (m n : ℕ) :
    Module.finrank ℂ (ComplexVecHom m n) = m * n := by
  rw [Module.finrank_linearMap, Module.finrank_pi, Module.finrank_pi, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

/-- The complex dimension of $L_2^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}_2^n,
\mathbb{C}_2^m)$ equals $\dim_{\mathbb{C}}(\mathbb{C}_2^n) \cdot
\dim_{\mathbb{C}}(\mathbb{C}_2^m)$. -/
theorem finrank_bicomplexVecComplexHom_eq_mul (m n : ℕ) :
    Module.finrank ℂ (BicomplexVecComplexHom m n) =
      Module.finrank ℂ (Fin n → Bicomplex) * Module.finrank ℂ (Fin m → Bicomplex) :=
  Module.finrank_linearMap ℂ ℂ (Fin n → Bicomplex) (Fin m → Bicomplex)

/-- Factored complex dimension formula $\dim_{\mathbb{C}}(L_2^{nm}) = (2n)(2m)$. -/
theorem finrank_bicomplexVecComplexHom_eq_two_mul_mul (m n : ℕ) :
    Module.finrank ℂ (BicomplexVecComplexHom m n) = (2 * n) * (2 * m) := by
  rw [finrank_bicomplexVecComplexHom_eq_mul, finrank_complex_vec, finrank_complex_vec]

/-- The complex dimension of $L_2^{nm} = \mathrm{Hom}_{\mathbb{C}}(\mathbb{C}_2^n,
\mathbb{C}_2^m)$ is $4mn$. -/
theorem finrank_bicomplexVecComplexHom (m n : ℕ) :
    Module.finrank ℂ (BicomplexVecComplexHom m n) = 4 * (m * n) := by
  rw [finrank_bicomplexVecComplexHom_eq_two_mul_mul]
  ring

/-- Over the field $\mathbb{C}$, the linear map space $L_1^{nm}$ is $\mathbb{C}$-linearly
isomorphic to the matrix space $\mathbb{C}^{m \times n}$. -/
theorem nonempty_complexVecHom_linearEquiv_matrix (m n : ℕ) :
    Nonempty (ComplexVecHom m n ≃ₗ[ℂ] Matrix (Fin m) (Fin n) ℂ) :=
  ⟨LinearMap.toMatrix'⟩

/-- For positive dimensions $m > 0$ and $n > 0$, there is no $\mathbb{C}$-linear isomorphism
between $L_2^{nm}$ (of complex dimension $4mn$) and $\mathbb{C}_2^{m \times n}$ (of complex
dimension $2mn$). -/
theorem isEmpty_bicomplexVecComplexHom_linearEquiv_matrix {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    IsEmpty (BicomplexVecComplexHom m n ≃ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex) := by
  refine ⟨fun e ↦ ?_⟩
  have hdim := e.finrank_eq
  rw [finrank_bicomplexVecComplexHom, finrank_complex_mat] at hdim
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  omega

/-- The spaces $L_2^{nm}$ and $\mathbb{C}_2^{m \times n}$ are $\mathbb{C}$-linearly isomorphic if
and only if at least one of $m$ or $n$ is zero. -/
theorem nonempty_bicomplexVecComplexHom_linearEquiv_matrix_iff (m n : ℕ) :
    Nonempty (BicomplexVecComplexHom m n ≃ₗ[ℂ] Matrix (Fin m) (Fin n) Bicomplex) ↔
      m = 0 ∨ n = 0 := by
  constructor
  · intro ⟨e⟩
    by_contra h
    push Not at h
    exact (isEmpty_bicomplexVecComplexHom_linearEquiv_matrix
      (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)).false e
  · intro h
    refine ⟨LinearEquiv.ofFinrankEq _ _ ?_⟩
    rcases h with rfl | rfl <;>
      simp [finrank_bicomplexVecComplexHom, finrank_complex_mat]

/-- Canonical $\mathbb{C}$-linear embedding $\mathbb{C}_2^{m \times n} \to L_2^{nm}$ sending a
bicomplex matrix $A$ to left matrix-vector multiplication $\xi \mapsto A \xi$, viewed as a
$\mathbb{C}$-linear map. -/
def bicomplexMatToVecHom (m n : ℕ) :
    Matrix (Fin m) (Fin n) Bicomplex →ₗ[ℂ] BicomplexVecComplexHom m n where
  toFun A := (Matrix.mulVecLin A).restrictScalars ℂ
  map_add' A B := LinearMap.ext fun ξ ↦ Matrix.add_mulVec A B ξ
  map_smul' α A := LinearMap.ext fun ξ ↦ funext fun i ↦ by
    simp [Matrix.mulVec, dotProduct, Finset.smul_sum]

lemma bicomplexMatToVecHom_def (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bicomplex)
    (ξ : Fin n → Bicomplex) :
    bicomplexMatToVecHom m n A ξ = A *ᵥ ξ := rfl

@[simp]
lemma bicomplexMatToVecHom_apply (m n : ℕ) (A : Matrix (Fin m) (Fin n) Bicomplex)
    (ξ : Fin n → Bicomplex) :
    bicomplexMatToVecHom m n A ξ = A *ᵥ ξ := rfl

/-- Left matrix-vector multiplication embeds $\mathbb{C}_2^{m \times n}$ injectively into
$L_2^{nm}$. -/
theorem bicomplexMatToVecHom_injective (m n : ℕ) :
    Function.Injective (bicomplexMatToVecHom m n) := by
  intro A B h
  apply Matrix.ext fun i j ↦ ?_
  have hcol := congr_arg (fun f : BicomplexVecComplexHom m n ↦ f (Pi.single j 1) i) h
  simpa [bicomplexMatToVecHom_apply] using hcol

/-- There exists an injective $\mathbb{C}$-linear map from $\mathbb{C}_2^{m \times n}$ into
$L_2^{nm}$. -/
theorem exists_injective_linearMap_matrix_bicomplexVecComplexHom (m n : ℕ) :
    ∃ φ : Matrix (Fin m) (Fin n) Bicomplex →ₗ[ℂ] BicomplexVecComplexHom m n,
      Function.Injective φ :=
  ⟨bicomplexMatToVecHom m n, bicomplexMatToVecHom_injective m n⟩

/-- For $m > 0$ and $n > 0$, the image of `Bicomplex.bicomplexMatToVecHom` is a proper
$\mathbb{C}$-subspace of $L_2^{nm}$. -/
theorem range_bicomplexMatToVecHom_lt_top {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    LinearMap.range (bicomplexMatToVecHom m n) < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have hdim :
      Module.finrank ℂ ↥(LinearMap.range (bicomplexMatToVecHom m n)) =
        Module.finrank ℂ (BicomplexVecComplexHom m n) := by
    rw [htop, finrank_top]
  let e := LinearEquiv.ofInjective (bicomplexMatToVecHom m n) (bicomplexMatToVecHom_injective m n)
  rw [LinearEquiv.finrank_eq e.symm, finrank_complex_mat, finrank_bicomplexVecComplexHom] at hdim
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  omega

/-- For $m > 0$ and $n > 0$, the bicomplex matrix space $\mathbb{C}_2^{m \times n}$ is
$\mathbb{C}$-linearly isomorphic to a proper subspace of $L_2^{nm}$. -/
theorem exists_submodule_lt_top_linearEquiv_matrix {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ W : Submodule ℂ (BicomplexVecComplexHom m n),
      W < ⊤ ∧ Nonempty (Matrix (Fin m) (Fin n) Bicomplex ≃ₗ[ℂ] ↥W) :=
  ⟨LinearMap.range (bicomplexMatToVecHom m n), range_bicomplexMatToVecHom_lt_top hm hn,
    ⟨LinearEquiv.ofInjective (bicomplexMatToVecHom m n) (bicomplexMatToVecHom_injective m n)⟩⟩

/-! ### 2. Idempotent combination $e_1 T_1 + e_2 T_2$ and subspace $L_1^{nm} \times_e L_1^{nm}$ -/

/-- The idempotent combination $e_1 T_1 + e_2 T_2 \in L_2^{nm}$ attached to two $\mathbb{C}$-linear
maps $T_1, T_2 \in L_1^{nm}$, sending $\xi \in \mathbb{C}_2^n$ to
$e_1 \cdot T_1(\xi^-) + e_2 \cdot T_2(\xi^+) \in \mathbb{C}_2^m$. -/
noncomputable def idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    BicomplexVecComplexHom m n where
  toFun ξ := e₁ • embedVec (T₁ (vecMinus ξ)) + e₂ • embedVec (T₂ (vecPlus ξ))
  map_add' ξ η := by
    simp only [map_add, smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' α ξ := by
    simp only [AlgHom.map_smul_of_tower, LinearMap.map_smul, RingHom.id_apply, smul_add,
      smul_algebra_smul_comm]

lemma idemLinMap_def {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (ξ : Fin n → Bicomplex) :
    idemLinMap T₁ T₂ ξ = e₁ • embedVec (T₁ (vecMinus ξ)) + e₂ • embedVec (T₂ (vecPlus ξ)) := rfl

/-- Evaluation formula for `Bicomplex.idemLinMap` on a bicomplex $n$-tuple $\xi \in
\mathbb{C}_2^n$. -/
theorem idemLinMap_apply {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (ξ : Fin n → Bicomplex) :
    idemLinMap T₁ T₂ ξ = e₁ • embedVec (T₁ (vecMinus ξ)) + e₂ • embedVec (T₂ (vecPlus ξ)) := rfl

@[simp]
lemma idemLinMap_apply_coord {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (ξ : Fin n → Bicomplex)
    (i : Fin m) :
    idemLinMap T₁ T₂ ξ i =
      e₁ * algebraMap ℂ Bicomplex (T₁ (vecMinus ξ) i) +
        e₂ * algebraMap ℂ Bicomplex (T₂ (vecPlus ξ) i) := rfl

@[simp]
theorem vecMinus_idemLinMap_apply {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (ξ : Fin n → Bicomplex) :
    vecMinus (idemLinMap T₁ T₂ ξ) = T₁ (vecMinus ξ) := by
  rw [idemLinMap_def]
  simp

@[simp]
theorem vecPlus_idemLinMap_apply {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (ξ : Fin n → Bicomplex) :
    vecPlus (idemLinMap T₁ T₂ ξ) = T₂ (vecPlus ξ) := by
  rw [idemLinMap_def]
  simp

@[simp]
theorem idemLinMap_e₁_smul_embedVec {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (x : Fin n → ℂ) :
    idemLinMap T₁ T₂ (e₁ • embedVec x) = e₁ • embedVec (T₁ x) := by
  rw [idemLinMap_def]
  simp

@[simp]
theorem idemLinMap_e₂_smul_embedVec {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) (y : Fin n → ℂ) :
    idemLinMap T₁ T₂ (e₂ • embedVec y) = e₂ • embedVec (T₂ y) := by
  rw [idemLinMap_def]
  simp

@[simp]
theorem idemLinMap_id_id {n : ℕ} :
    idemLinMap (LinearMap.id : ComplexVecHom n n) LinearMap.id = LinearMap.id := by
  apply LinearMap.ext fun ξ ↦ ?_
  rw [idemLinMap_def, LinearMap.id_apply, LinearMap.id_apply, LinearMap.id_apply,
    ← vec_eq_e₁_smul_add_e₂_smul]

@[simp]
theorem idemLinMap_zero {m n : ℕ} :
    idemLinMap (0 : ComplexVecHom m n) 0 = 0 := by
  apply LinearMap.ext fun ξ ↦ ?_
  rw [idemLinMap_def]
  simp

/-- Addition law $(e_1 T_1 + e_2 T_2) + (e_1 S_1 + e_2 S_2) = e_1(T_1 + S_1) + e_2(T_2 + S_2)$ for
idempotent combinations of $\mathbb{C}$-linear maps. -/
theorem idemLinMap_add {m n : ℕ} (T₁ T₂ S₁ S₂ : ComplexVecHom m n) :
    idemLinMap T₁ T₂ + idemLinMap S₁ S₂ = idemLinMap (T₁ + S₁) (T₂ + S₂) := by
  apply LinearMap.ext fun ξ ↦ ?_
  simp only [LinearMap.add_apply, idemLinMap_def, map_add, smul_add]
  exact add_add_add_comm _ _ _ _

/-- Complex scalar multiplication law $\alpha (e_1 T_1 + e_2 T_2) = e_1(\alpha T_1) +
e_2(\alpha T_2)$ for $\alpha \in \mathbb{C}$. -/
theorem smul_idemLinMap {m n : ℕ} (α : ℂ) (T₁ T₂ : ComplexVecHom m n) :
    α • idemLinMap T₁ T₂ = idemLinMap (α • T₁) (α • T₂) := by
  apply LinearMap.ext fun ξ ↦ ?_
  simp only [LinearMap.smul_apply, idemLinMap_def, AlgHom.map_smul_of_tower, smul_add,
    smul_algebra_smul_comm]

/-- Negation law $-(e_1 T_1 + e_2 T_2) = e_1(-T_1) + e_2(-T_2)$ for idempotent combinations of
$\mathbb{C}$-linear maps. -/
theorem idemLinMap_neg {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    -idemLinMap T₁ T₂ = idemLinMap (-T₁) (-T₂) := by
  apply LinearMap.ext fun ξ ↦ ?_
  simp only [LinearMap.neg_apply, idemLinMap_def, map_neg, smul_neg, neg_add]

/-- Subtraction law $(e_1 T_1 + e_2 T_2) - (e_1 S_1 + e_2 S_2) = e_1(T_1 - S_1) + e_2(T_2 - S_2)$
for idempotent combinations of $\mathbb{C}$-linear maps. -/
theorem idemLinMap_sub {m n : ℕ} (T₁ T₂ S₁ S₂ : ComplexVecHom m n) :
    idemLinMap T₁ T₂ - idemLinMap S₁ S₂ = idemLinMap (T₁ - S₁) (T₂ - S₂) := by
  rw [sub_eq_add_neg, idemLinMap_neg, idemLinMap_add, ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Cartesian idempotent product $A_1 \times_e A_2 = \{e_1 T_1 + e_2 T_2 : T_1 \in A_1,
T_2 \in A_2\}$ of two subsets $A_1, A_2 \subseteq L_1^{nm}$ inside $L_2^{nm}$. -/
def idemProdHom {m n : ℕ} (A₁ A₂ : Set (ComplexVecHom m n)) :
    Set (BicomplexVecComplexHom m n) :=
  { f | ∃ T₁ ∈ A₁, ∃ T₂ ∈ A₂, idemLinMap T₁ T₂ = f }

lemma idemProdHom_def {m n : ℕ} (A₁ A₂ : Set (ComplexVecHom m n)) :
    idemProdHom A₁ A₂ = { f | ∃ T₁ ∈ A₁, ∃ T₂ ∈ A₂, idemLinMap T₁ T₂ = f } := rfl

/-- The $\mathbb{C}$-subspace $L_1^{nm} \times_e L_1^{nm} \le L_2^{nm}$ consisting of all maps of
the form $e_1 T_1 + e_2 T_2$ with $T_1, T_2 \in L_1^{nm}$. -/
noncomputable def idemLinSubspace (m n : ℕ) : Submodule ℂ (BicomplexVecComplexHom m n) where
  carrier := idemProdHom Set.univ Set.univ
  zero_mem' := ⟨0, Set.mem_univ 0, 0, Set.mem_univ 0, idemLinMap_zero⟩
  add_mem' := by
    rintro _ _ ⟨T₁, -, T₂, -, rfl⟩ ⟨S₁, -, S₂, -, rfl⟩
    exact ⟨T₁ + S₁, Set.mem_univ _, T₂ + S₂, Set.mem_univ _, (idemLinMap_add T₁ T₂ S₁ S₂).symm⟩
  smul_mem' := by
    rintro α _ ⟨T₁, -, T₂, -, rfl⟩
    exact ⟨α • T₁, Set.mem_univ _, α • T₂, Set.mem_univ _, (smul_idemLinMap α T₁ T₂).symm⟩

lemma idemLinSubspace_def (m n : ℕ) :
    (idemLinSubspace m n : Set (BicomplexVecComplexHom m n)) = idemProdHom Set.univ Set.univ := rfl

@[simp]
theorem coe_idemLinSubspace (m n : ℕ) :
    (idemLinSubspace m n : Set (BicomplexVecComplexHom m n)) = idemProdHom Set.univ Set.univ := rfl

/-- Membership criterion for $L_1^{nm} \times_e L_1^{nm}$: a $\mathbb{C}$-linear map
$f \in L_2^{nm}$ lies in `Bicomplex.idemLinSubspace m n` if and only if $f = e_1 T_1 + e_2 T_2$ for
some $T_1, T_2 \in L_1^{nm}$. -/
theorem mem_idemLinSubspace_iff {m n : ℕ} {f : BicomplexVecComplexHom m n} :
    f ∈ idemLinSubspace m n ↔ ∃ T₁ T₂ : ComplexVecHom m n, idemLinMap T₁ T₂ = f := by
  rw [← SetLike.mem_coe, coe_idemLinSubspace, idemProdHom_def]
  simp

@[simp]
theorem idemLinMap_mem_idemLinSubspace {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    idemLinMap T₁ T₂ ∈ idemLinSubspace m n :=
  mem_idemLinSubspace_iff.mpr ⟨T₁, T₂, rfl⟩

@[simp]
theorem id_mem_idemLinSubspace (n : ℕ) :
    (LinearMap.id : BicomplexVecComplexHom n n) ∈ idemLinSubspace n n := by
  rw [← idemLinMap_id_id]
  exact idemLinMap_mem_idemLinSubspace LinearMap.id LinearMap.id

/-- First idempotent component projection $L_2^{nm} \to L_1^{nm}$, sending $f \in L_2^{nm}$ to the
$\mathbb{C}$-linear map $x \mapsto (f(e_1 x))^-$. On $L_1^{nm} \times_e L_1^{nm}$ this extracts
$T_1$ from $e_1 T_1 + e_2 T_2$ without invoking choice. -/
noncomputable def idemFst {m n : ℕ} :
    BicomplexVecComplexHom m n →ₗ[ℂ] ComplexVecHom m n where
  toFun f :=
    vecMinus.toLinearMap.comp
      (f.comp (((LinearMap.lsmul Bicomplex (Fin n → Bicomplex) e₁).restrictScalars ℂ).comp
        embedVec.toLinearMap))
  map_add' _ _ := by ext x i; simp
  map_smul' _ _ := by ext x i; simp

/-- Second idempotent component projection $L_2^{nm} \to L_1^{nm}$, sending $f \in L_2^{nm}$ to the
$\mathbb{C}$-linear map $y \mapsto (f(e_2 y))^+$. On $L_1^{nm} \times_e L_1^{nm}$ this extracts
$T_2$ from $e_1 T_1 + e_2 T_2$ without invoking choice. -/
noncomputable def idemSnd {m n : ℕ} :
    BicomplexVecComplexHom m n →ₗ[ℂ] ComplexVecHom m n where
  toFun f :=
    vecPlus.toLinearMap.comp
      (f.comp (((LinearMap.lsmul Bicomplex (Fin n → Bicomplex) e₂).restrictScalars ℂ).comp
        embedVec.toLinearMap))
  map_add' _ _ := by ext y i; simp
  map_smul' _ _ := by ext y i; simp

lemma idemFst_def {m n : ℕ} (f : BicomplexVecComplexHom m n) (x : Fin n → ℂ) :
    idemFst f x = vecMinus (f (e₁ • embedVec x)) := rfl

lemma idemSnd_def {m n : ℕ} (f : BicomplexVecComplexHom m n) (y : Fin n → ℂ) :
    idemSnd f y = vecPlus (f (e₂ • embedVec y)) := rfl

@[simp]
lemma idemFst_apply {m n : ℕ} (f : BicomplexVecComplexHom m n) (x : Fin n → ℂ) :
    idemFst f x = vecMinus (f (e₁ • embedVec x)) := rfl

@[simp]
lemma idemSnd_apply {m n : ℕ} (f : BicomplexVecComplexHom m n) (y : Fin n → ℂ) :
    idemSnd f y = vecPlus (f (e₂ • embedVec y)) := rfl

@[simp]
theorem idemFst_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    idemFst (idemLinMap T₁ T₂) = T₁ :=
  LinearMap.ext fun x ↦ by simp

@[simp]
theorem idemSnd_idemLinMap {m n : ℕ} (T₁ T₂ : ComplexVecHom m n) :
    idemSnd (idemLinMap T₁ T₂) = T₂ :=
  LinearMap.ext fun y ↦ by simp

@[simp]
theorem idemFst_id (n : ℕ) :
    idemFst (LinearMap.id : BicomplexVecComplexHom n n) = LinearMap.id := by
  rw [← idemLinMap_id_id, idemFst_idemLinMap]

@[simp]
theorem idemSnd_id (n : ℕ) :
    idemSnd (LinearMap.id : BicomplexVecComplexHom n n) = LinearMap.id := by
  rw [← idemLinMap_id_id, idemSnd_idemLinMap]

/-- Every element $f \in L_1^{nm} \times_e L_1^{nm}$ is canonically reconstructed from its two
idempotent component projections as `idemLinMap (idemFst f) (idemSnd f) = f`. -/
theorem idemLinMap_idemFst_idemSnd {m n : ℕ} {f : BicomplexVecComplexHom m n}
    (hf : f ∈ idemLinSubspace m n) :
    idemLinMap (idemFst f) (idemSnd f) = f := by
  rcases mem_idemLinSubspace_iff.mp hf with ⟨T₁, T₂, rfl⟩
  simp

@[simp]
theorem idemLinMap_idemFst_idemSnd_coe {m n : ℕ} (T : ↥(idemLinSubspace m n)) :
    idemLinMap (idemFst T.1) (idemSnd T.1) = T.1 :=
  idemLinMap_idemFst_idemSnd T.2

/-! ### 3. Uniqueness, composition, basis lift, and dimension of $L_1^{nm} \times_e L_1^{nm}$ -/

/-- Uniqueness of components in $L_1^{nm} \times_e L_1^{nm}$:
$e_1 T_1 + e_2 T_2 = e_1 S_1 + e_2 S_2$ if and only if $T_1 = S_1$ and $T_2 = S_2$. -/
@[simp]
theorem idemLinMap_eq_iff {m n : ℕ} {T₁ T₂ S₁ S₂ : ComplexVecHom m n} :
    idemLinMap T₁ T₂ = idemLinMap S₁ S₂ ↔ T₁ = S₁ ∧ T₂ = S₂ := by
  constructor
  · intro h
    have h₁ := congr_arg idemFst h
    have h₂ := congr_arg idemSnd h
    rw [idemFst_idemLinMap, idemFst_idemLinMap] at h₁
    rw [idemSnd_idemLinMap, idemSnd_idemLinMap] at h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- An idempotent combination $e_1 T_1 + e_2 T_2$ vanishes if and only if both $T_1 = 0$ and
$T_2 = 0$. -/
@[simp]
theorem idemLinMap_eq_zero_iff {m n : ℕ} {T₁ T₂ : ComplexVecHom m n} :
    idemLinMap T₁ T₂ = 0 ↔ T₁ = 0 ∧ T₂ = 0 := by
  rw [← idemLinMap_zero, idemLinMap_eq_iff]

@[simp]
theorem mem_idemProdHom_iff {m n : ℕ} {A₁ A₂ : Set (ComplexVecHom m n)}
    {T₁ T₂ : ComplexVecHom m n} :
    idemLinMap T₁ T₂ ∈ idemProdHom A₁ A₂ ↔ T₁ ∈ A₁ ∧ T₂ ∈ A₂ := by
  rw [idemProdHom_def]
  simp

/-- Membership in $A_1 \times_e A_2$ for an arbitrary $f \in L_2^{nm}$ in terms of
`Bicomplex.idemLinSubspace`, `Bicomplex.idemFst`, and `Bicomplex.idemSnd`. -/
theorem mem_idemProdHom_iff_mem_idemLinSubspace {m n : ℕ} {A₁ A₂ : Set (ComplexVecHom m n)}
    {f : BicomplexVecComplexHom m n} :
    f ∈ idemProdHom A₁ A₂ ↔ f ∈ idemLinSubspace m n ∧ idemFst f ∈ A₁ ∧ idemSnd f ∈ A₂ := by
  constructor
  · rintro ⟨T₁, h₁, T₂, h₂, rfl⟩
    simp [h₁, h₂]
  · rintro ⟨hf, h₁, h₂⟩
    rw [← idemLinMap_idemFst_idemSnd hf]
    exact mem_idemProdHom_iff.mpr ⟨h₁, h₂⟩

/-- Blockwise composition law $(e_1 S_1 + e_2 S_2) \circ (e_1 T_1 + e_2 T_2) =
e_1 (S_1 \circ T_1) + e_2 (S_2 \circ T_2)$. -/
theorem idemLinMap_comp {k m n : ℕ} (S₁ S₂ : ComplexVecHom k m) (T₁ T₂ : ComplexVecHom m n) :
    (idemLinMap S₁ S₂).comp (idemLinMap T₁ T₂) = idemLinMap (S₁.comp T₁) (S₂.comp T₂) := by
  apply LinearMap.ext fun ξ ↦ ?_
  rw [LinearMap.comp_apply, idemLinMap_apply, vecMinus_idemLinMap_apply,
    vecPlus_idemLinMap_apply, idemLinMap_apply, LinearMap.comp_apply, LinearMap.comp_apply]

/-- Closure of idempotent linear map subspaces under composition. -/
theorem comp_mem_idemLinSubspace {k m n : ℕ} {S : BicomplexVecComplexHom k m}
    {T : BicomplexVecComplexHom m n} (hS : S ∈ idemLinSubspace k m)
    (hT : T ∈ idemLinSubspace m n) :
    S.comp T ∈ idemLinSubspace k n := by
  rw [← idemLinMap_idemFst_idemSnd hS, ← idemLinMap_idemFst_idemSnd hT, idemLinMap_comp]
  exact idemLinMap_mem_idemLinSubspace _ _

/-- First idempotent component of a composite of two maps in `Bicomplex.idemLinSubspace`. -/
theorem idemFst_comp_of_mem {k m n : ℕ} {S : BicomplexVecComplexHom k m}
    {T : BicomplexVecComplexHom m n} (hS : S ∈ idemLinSubspace k m)
    (hT : T ∈ idemLinSubspace m n) :
    idemFst (S.comp T) = (idemFst S).comp (idemFst T) := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd hS, ← idemLinMap_idemFst_idemSnd hT]
  rw [idemLinMap_comp, idemFst_idemLinMap]

/-- Second idempotent component of a composite of two maps in `Bicomplex.idemLinSubspace`. -/
theorem idemSnd_comp_of_mem {k m n : ℕ} {S : BicomplexVecComplexHom k m}
    {T : BicomplexVecComplexHom m n} (hS : S ∈ idemLinSubspace k m)
    (hT : T ∈ idemLinSubspace m n) :
    idemSnd (S.comp T) = (idemSnd S).comp (idemSnd T) := by
  conv_lhs => rw [← idemLinMap_idemFst_idemSnd hS, ← idemLinMap_idemFst_idemSnd hT]
  rw [idemLinMap_comp, idemSnd_idemLinMap]

/-- Canonical $\mathbb{C}$-linear isomorphism
$(L_1^{nm} \times L_1^{nm}) \simeq_{\mathbb{C}} (L_1^{nm} \times_e L_1^{nm})$ sending $(T_1, T_2)$
to $e_1 T_1 + e_2 T_2$, with inverse $T \mapsto (\mathrm{idemFst}\; T, \mathrm{idemSnd}\; T)$. -/
noncomputable def idemLinProdEquiv (m n : ℕ) :
    (ComplexVecHom m n × ComplexVecHom m n) ≃ₗ[ℂ] ↥(idemLinSubspace m n) where
  toFun P := ⟨idemLinMap P.1 P.2, idemLinMap_mem_idemLinSubspace P.1 P.2⟩
  invFun T := (idemFst T.1, idemSnd T.1)
  left_inv P := Prod.ext (idemFst_idemLinMap P.1 P.2) (idemSnd_idemLinMap P.1 P.2)
  right_inv T := Subtype.ext (idemLinMap_idemFst_idemSnd T.2)
  map_add' P Q := Subtype.ext (idemLinMap_add P.1 P.2 Q.1 Q.2).symm
  map_smul' α P := Subtype.ext (smul_idemLinMap α P.1 P.2).symm

lemma idemLinProdEquiv_def (m n : ℕ) (P : ComplexVecHom m n × ComplexVecHom m n) :
    (idemLinProdEquiv m n P : BicomplexVecComplexHom m n) = idemLinMap P.1 P.2 := rfl

@[simp]
lemma coe_idemLinProdEquiv_apply (m n : ℕ) (P : ComplexVecHom m n × ComplexVecHom m n) :
    (idemLinProdEquiv m n P : BicomplexVecComplexHom m n) = idemLinMap P.1 P.2 := rfl

@[simp]
lemma idemLinProdEquiv_symm_apply (m n : ℕ) (T : ↥(idemLinSubspace m n)) :
    (idemLinProdEquiv m n).symm T = (idemFst T.1, idemSnd T.1) := rfl

/-- Left matrix-vector multiplication by a bicomplex matrix $A \in \mathbb{C}_2^{m \times n}$
coincides with the idempotent combination of multiplication by $A^-$ and $A^+$. -/
theorem bicomplexMatToVecHom_eq_idemLinMap {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bicomplex) :
    bicomplexMatToVecHom m n A =
      idemLinMap (Matrix.mulVecLin (matMinus A)) (Matrix.mulVecLin (matPlus A)) := by
  apply LinearMap.ext fun ξ ↦ ?_
  apply vecAlgEquivProd.injective
  ext i <;>
    simp [Matrix.mulVec, dotProduct, ← idemMinusAlgHom_apply, ← idemPlusAlgHom_apply, map_sum]

/-- The image of $\mathbb{C}_2^{m \times n}$ under standard left matrix-vector multiplication is
precisely $L_1^{nm} \times_e L_1^{nm}$. -/
theorem range_bicomplexMatToVecHom (m n : ℕ) :
    LinearMap.range (bicomplexMatToVecHom m n) = idemLinSubspace m n := by
  ext f
  constructor
  · rintro ⟨A, rfl⟩
    rw [bicomplexMatToVecHom_eq_idemLinMap]
    exact idemLinMap_mem_idemLinSubspace _ _
  · intro hf
    rcases mem_idemLinSubspace_iff.mp hf with ⟨T₁, T₂, rfl⟩
    refine ⟨e₁ • embedMat (LinearMap.toMatrix' T₁) + e₂ • embedMat (LinearMap.toMatrix' T₂), ?_⟩
    rw [bicomplexMatToVecHom_eq_idemLinMap]
    congr 1 <;> simp [← Matrix.toLin'_apply']

/-- The complex dimension of $L_1^{nm} \times_e L_1^{nm}$ is twice that of $L_1^{nm}$. -/
theorem finrank_idemLinSubspace_eq_two_mul (m n : ℕ) :
    Module.finrank ℂ ↥(idemLinSubspace m n) = 2 * Module.finrank ℂ (ComplexVecHom m n) := by
  rw [← LinearEquiv.finrank_eq (idemLinProdEquiv m n), Module.finrank_prod, two_mul]

/-- The complex dimension of $L_1^{nm} \times_e L_1^{nm}$ is $2mn$. -/
theorem finrank_idemLinSubspace (m n : ℕ) :
    Module.finrank ℂ ↥(idemLinSubspace m n) = 2 * (m * n) := by
  rw [finrank_idemLinSubspace_eq_two_mul, finrank_complexVecHom]

/-- Any $\mathbb{C}$-basis $\mathcal{B}_1 = \{T_j\}_{j \in \iota}$ of $L_1^{nm}$ lifts to a
$\mathbb{C}$-basis $\mathcal{B}_2 = \{e_1 T_j, e_2 T_j\}$ of $L_1^{nm} \times_e L_1^{nm}$ indexed
by $\iota \oplus \iota$. -/
noncomputable def idemLinSubspaceBasis {ι : Type*} {m n : ℕ}
    (b : Module.Basis ι ℂ (ComplexVecHom m n)) :
    Module.Basis (ι ⊕ ι) ℂ ↥(idemLinSubspace m n) :=
  (b.prod b).map (idemLinProdEquiv m n)

lemma idemLinSubspaceBasis_def {ι : Type*} {m n : ℕ}
    (b : Module.Basis ι ℂ (ComplexVecHom m n)) :
    idemLinSubspaceBasis b = (b.prod b).map (idemLinProdEquiv m n) := rfl

@[simp]
theorem idemLinSubspaceBasis_inl {ι : Type*} {m n : ℕ}
    (b : Module.Basis ι ℂ (ComplexVecHom m n)) (j : ι) :
    idemLinSubspaceBasis b (Sum.inl j) =
      ⟨idemLinMap (b j) 0, idemLinMap_mem_idemLinSubspace (b j) 0⟩ :=
  Subtype.ext (by simp [idemLinSubspaceBasis_def])

@[simp]
theorem idemLinSubspaceBasis_inr {ι : Type*} {m n : ℕ}
    (b : Module.Basis ι ℂ (ComplexVecHom m n)) (j : ι) :
    idemLinSubspaceBasis b (Sum.inr j) =
      ⟨idemLinMap 0 (b j), idemLinMap_mem_idemLinSubspace 0 (b j)⟩ :=
  Subtype.ext (by simp [idemLinSubspaceBasis_def])

@[simp]
theorem idemLinSubspaceBasis_repr_inl {ι : Type*} {m n : ℕ}
    (b : Module.Basis ι ℂ (ComplexVecHom m n)) (T : ↥(idemLinSubspace m n)) (j : ι) :
    (idemLinSubspaceBasis b).repr T (Sum.inl j) = b.repr (idemFst T.1) j := rfl

@[simp]
theorem idemLinSubspaceBasis_repr_inr {ι : Type*} {m n : ℕ}
    (b : Module.Basis ι ℂ (ComplexVecHom m n)) (T : ↥(idemLinSubspace m n)) (j : ι) :
    (idemLinSubspaceBasis b).repr T (Sum.inr j) = b.repr (idemSnd T.1) j := rfl

/-! ### 4. Proper subspace inclusion $L_1^{nm} \times_e L_1^{nm} \subsetneq L_2^{nm}$ -/

/-- For positive dimensions $m > 0$ and $n > 0$, $L_1^{nm} \times_e L_1^{nm}$ is a proper
$\mathbb{C}$-subspace of $L_2^{nm}$. -/
theorem idemLinSubspace_lt_top {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    idemLinSubspace m n < ⊤ := by
  rw [← range_bicomplexMatToVecHom]
  exact range_bicomplexMatToVecHom_lt_top hm hn

/-- For positive dimensions $m > 0$ and $n > 0$, the underlying carrier of
$L_1^{nm} \times_e L_1^{nm}$ is strictly smaller than $L_2^{nm}$. -/
theorem idemLinSubspace_ne_top {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    (idemLinSubspace m n : Set (BicomplexVecComplexHom m n)) ≠ Set.univ := by
  intro h
  exact (idemLinSubspace_lt_top hm hn).ne (SetLike.ext' h)

/-- For positive dimensions $m > 0$ and $n > 0$, the idempotent product $L_1^{nm} \times_e
L_1^{nm}$ does not equal the full space $L_2^{nm}$. -/
theorem idemProdHom_univ_ne_univ {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    idemProdHom (Set.univ : Set (ComplexVecHom m n)) Set.univ ≠ Set.univ :=
  idemLinSubspace_ne_top hm hn

/-- Exact characterization of when $L_1^{nm} \times_e L_1^{nm}$ is a proper subspace of
$L_2^{nm}$: strict inclusion holds if and only if $m > 0$ and $n > 0$. -/
theorem idemLinSubspace_lt_top_iff (m n : ℕ) :
    idemLinSubspace m n < ⊤ ↔ 0 < m ∧ 0 < n := by
  constructor
  · intro hlt
    by_contra h
    have hzero : m = 0 ∨ n = 0 := by omega
    apply hlt.ne
    apply Submodule.eq_top_of_finrank_eq
    rcases hzero with rfl | rfl <;>
      simp [finrank_idemLinSubspace, finrank_bicomplexVecComplexHom]
  · rintro ⟨hm, hn⟩
    exact idemLinSubspace_lt_top hm hn

@[simp]
lemma star_e₁ : star e₁ = e₂ := by
  ext
  · simp
  · simp only [QuadraticAlgebra.im_star, im_e₁, im_e₂]
    ring

@[simp]
lemma star_e₂ : star e₂ = e₁ := by
  ext
  · simp
  · simp only [QuadraticAlgebra.im_star, im_e₂, im_e₁]
    ring

@[simp]
lemma idemMinus_star (ξ : Bicomplex) : (star ξ).idemMinus = ξ.idemPlus := by
  rw [idemMinus_def, idemPlus_def, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

@[simp]
lemma idemPlus_star (ξ : Bicomplex) : (star ξ).idemPlus = ξ.idemMinus := by
  rw [idemPlus_def, idemMinus_def, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
  ring

/-- Componentwise bicomplex conjugation $\mathbb{C}_2^n \to \mathbb{C}_2^n$ sending
$(\xi_1, \dots, \xi_n)$ to $(\overline{\xi}_1, \dots, \overline{\xi}_n)$ where
$\overline{z_1 + i_2 z_2} = z_1 - i_2 z_2$. Because conjugation swaps $e_1$ and $e_2$ while fixing
$\mathbb{C}$, it belongs to $L_2^{nn}$ and explicitly separates $L_2^{nn}$ from
$L_1^{nn} \times_e L_1^{nn}$ for $n > 0$. -/
def conjVecMap (n : ℕ) : BicomplexVecComplexHom n n where
  toFun ξ k := star (ξ k)
  map_add' ξ η := funext fun k ↦ star_add (ξ k) (η k)
  map_smul' α ξ := funext fun k ↦
    (QuadraticAlgebra.starAlgEquiv : Bicomplex ≃ₐ[ℂ] Bicomplex).toLinearMap.map_smul α (ξ k)

lemma conjVecMap_def (n : ℕ) (ξ : Fin n → Bicomplex) (k : Fin n) :
    conjVecMap n ξ k = star (ξ k) := rfl

@[simp]
lemma conjVecMap_apply (n : ℕ) (ξ : Fin n → Bicomplex) (k : Fin n) :
    conjVecMap n ξ k = star (ξ k) := rfl

@[simp]
theorem vecMinus_conjVecMap_apply (n : ℕ) (ξ : Fin n → Bicomplex) :
    vecMinus (conjVecMap n ξ) = vecPlus ξ :=
  funext fun k ↦ by simp

@[simp]
theorem vecPlus_conjVecMap_apply (n : ℕ) (ξ : Fin n → Bicomplex) :
    vecPlus (conjVecMap n ξ) = vecMinus ξ :=
  funext fun k ↦ by simp

@[simp]
theorem idemFst_conjVecMap (n : ℕ) : idemFst (conjVecMap n) = 0 :=
  LinearMap.ext fun x ↦ by simp

@[simp]
theorem idemSnd_conjVecMap (n : ℕ) : idemSnd (conjVecMap n) = 0 :=
  LinearMap.ext fun y ↦ by simp

/-- For $n > 0$, componentwise bicomplex conjugation `Bicomplex.conjVecMap n` belongs to $L_2^{nn}$
but does not belong to $L_1^{nn} \times_e L_1^{nn}$. -/
theorem conjVecMap_not_mem_idemLinSubspace {n : ℕ} (hn : 0 < n) :
    conjVecMap n ∉ idemLinSubspace n n := by
  intro hmem
  have hzero : conjVecMap n = 0 := by
    rw [← idemLinMap_idemFst_idemSnd hmem, idemFst_conjVecMap, idemSnd_conjVecMap, idemLinMap_zero]
  have h1 : conjVecMap n (fun _ ↦ 1) ⟨0, hn⟩ = 0 := by
    rw [hzero]
    rfl
  simp at h1

/-! ### 5. Bicomplex-linearity of $L_1^{nm} \times_e L_1^{nm}$ -/

/-- Every idempotent combination $e_1 T_1 + e_2 T_2 \in L_1^{nm} \times_e L_1^{nm}$ is linear with
respect to bicomplex scalars $\alpha \in \mathbb{C}_2$. -/
theorem idemLinMap_map_smul_bicomplex {m n : ℕ} (T₁ T₂ : ComplexVecHom m n)
    (α : Bicomplex) (ξ : Fin n → Bicomplex) :
    idemLinMap T₁ T₂ (α • ξ) = α • idemLinMap T₁ T₂ ξ := by
  apply vecAlgEquivProd.injective
  ext i <;> simp

/-- For positive dimensions $m > 0$ and $n > 0$, there exist distinct $\mathbb{C}$-linear maps
$T_1 \neq T_2$ in $L_1^{nm}$ whose idempotent combination $e_1 T_1 + e_2 T_2$ is nevertheless
$\mathbb{C}_2$-linear on $\mathbb{C}_2^n$. -/
theorem exists_idemLinMap_ne_components_bicomplex_linear {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∃ T₁ T₂ : ComplexVecHom m n,
      T₁ ≠ T₂ ∧
        ∀ (α : Bicomplex) (ξ : Fin n → Bicomplex),
          idemLinMap T₁ T₂ (α • ξ) = α • idemLinMap T₁ T₂ ξ := by
  let T₂ : ComplexVecHom m n :=
    { toFun := fun x _ ↦ x ⟨0, hn⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨0, T₂, ?_, idemLinMap_map_smul_bicomplex 0 T₂⟩
  intro hEq
  have hval := congr_arg (fun f : ComplexVecHom m n ↦ f (fun _ ↦ 1) ⟨0, hm⟩) hEq
  exact zero_ne_one hval

/-- Sharp characterization of $L_1^{nm} \times_e L_1^{nm}$ inside $L_2^{nm}$: a $\mathbb{C}$-linear
map $f : \mathbb{C}_2^n \to \mathbb{C}_2^m$ belongs to `Bicomplex.idemLinSubspace m n` if and only
if $f$ commutes with $\mathbb{C}_2$-scalar multiplication. -/
theorem mem_idemLinSubspace_iff_bicomplex_smul {m n : ℕ} (f : BicomplexVecComplexHom m n) :
    f ∈ idemLinSubspace m n ↔
      ∀ (α : Bicomplex) (ξ : Fin n → Bicomplex), f (α • ξ) = α • f ξ := by
  constructor
  · intro hf α ξ
    rcases mem_idemLinSubspace_iff.mp hf with ⟨T₁, T₂, rfl⟩
    exact idemLinMap_map_smul_bicomplex T₁ T₂ α ξ
  · intro hsmul
    suffices idemLinMap (idemFst f) (idemSnd f) = f by
      rw [← this]
      exact idemLinMap_mem_idemLinSubspace _ _
    apply LinearMap.ext fun ξ ↦ ?_
    conv_rhs => rw [vec_eq_e₁_smul_add_e₂_smul ξ]
    rw [map_add, idemLinMap_apply]
    have h₁ : f (e₁ • embedVec (vecMinus ξ)) = e₁ • embedVec (idemFst f (vecMinus ξ)) := by
      have he₁ : e₁ • embedVec (vecMinus ξ) = e₁ • (e₁ • embedVec (vecMinus ξ)) := by
        rw [← mul_smul, e₁_mul_e₁]
      conv_lhs => rw [he₁]
      rw [hsmul e₁, e₁_smul_vec, idemFst_apply]
    have h₂ : f (e₂ • embedVec (vecPlus ξ)) = e₂ • embedVec (idemSnd f (vecPlus ξ)) := by
      have he₂ : e₂ • embedVec (vecPlus ξ) = e₂ • (e₂ • embedVec (vecPlus ξ)) := by
        rw [← mul_smul, e₂_mul_e₂]
      conv_lhs => rw [he₂]
      rw [hsmul e₂, e₂_smul_vec, idemSnd_apply]
    rw [h₁, h₂]

/-- Canonical $\mathbb{C}$-linear equivalence identifying $L_1^{nm} \times_e L_1^{nm}$ with the
space $\mathrm{Hom}_{\mathbb{C}_2}(\mathbb{C}_2^n, \mathbb{C}_2^m)$ of $\mathbb{C}_2$-linear
transformations from $\mathbb{C}_2^n$ to $\mathbb{C}_2^m$. -/
noncomputable def idemLinSubspaceEquivBicomplexHom (m n : ℕ) :
    ↥(idemLinSubspace m n) ≃ₗ[ℂ] ((Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) where
  toFun T :=
    { toFun := T.1
      map_add' := T.1.map_add
      map_smul' := (mem_idemLinSubspace_iff_bicomplex_smul T.1).mp T.2 }
  invFun F :=
    ⟨F.restrictScalars ℂ,
      (mem_idemLinSubspace_iff_bicomplex_smul (F.restrictScalars ℂ)).mpr F.map_smul⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma idemLinSubspaceEquivBicomplexHom_def (m n : ℕ) (T : ↥(idemLinSubspace m n))
    (ξ : Fin n → Bicomplex) :
    idemLinSubspaceEquivBicomplexHom m n T ξ = T.1 ξ := rfl

@[simp]
lemma idemLinSubspaceEquivBicomplexHom_apply_apply (m n : ℕ) (T : ↥(idemLinSubspace m n))
    (ξ : Fin n → Bicomplex) :
    idemLinSubspaceEquivBicomplexHom m n T ξ = T.1 ξ := rfl

@[simp]
lemma coe_idemLinSubspaceEquivBicomplexHom_symm_apply (m n : ℕ)
    (F : (Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) :
    ((idemLinSubspaceEquivBicomplexHom m n).symm F : BicomplexVecComplexHom m n) =
      F.restrictScalars ℂ := rfl

/-- The complex dimension of $\mathrm{Hom}_{\mathbb{C}_2}(\mathbb{C}_2^n, \mathbb{C}_2^m)$ is
$2mn$. -/
theorem finrank_bicomplexLinearMap (m n : ℕ) :
    Module.finrank ℂ ((Fin n → Bicomplex) →ₗ[Bicomplex] (Fin m → Bicomplex)) = 2 * (m * n) := by
  rw [← LinearEquiv.finrank_eq (idemLinSubspaceEquivBicomplexHom m n), finrank_idemLinSubspace]

end Bicomplex

end Papers.arxiv_2312_00361
