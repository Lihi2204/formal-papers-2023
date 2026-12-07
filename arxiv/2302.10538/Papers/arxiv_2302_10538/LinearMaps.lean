module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David E. Roberson, Tim Seppelt, "Lasserre
   Hierarchy for Graph Isomorphism and Homomorphism Indistinguishability", arXiv:2302.10538,
   https://arxiv.org/abs/2302.10538, DOI: https://doi.org/10.46298/theoretics.24.20. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2302_10538.Bilabelled
public import Papers.arxiv_2302_10538.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import PaperLib.Analysis.OperatorSpace.Choi
import TauCeti.Analysis.CStarAlgebra.MatrixOrder

/-!
# Linear Maps, Choi Matrices, and Level-$t$ $\mathcal{K}$-Isomorphism Maps

This module formalizes the linear-algebraic correspondence between matrix certificates for level-$t$
$\mathcal{K}$-isomorphism (`KIsomorphismMatrix`) and linear maps between matrix algebras via the
Choi--Jamiołkowski isomorphism, for $\mathcal{K} \in \{\mathcal{S}_+, \mathcal{DNN}\}$.

## Main declarations

* `Papers.arxiv_2302_10538.choiMatrix`, `blockTensorMap`, `CompletelyKPreserving`, `hsAdjoint`:
  Choi matrix, block amplification $\mathrm{id}_r \otimes \Phi$, complete
  $\mathcal{K}$-preservation, and Hilbert--Schmidt adjoint $\Phi^*$.
* `Papers.arxiv_2302_10538.completely_kPreserving_tfae`,
  `completely_sPlus_preserving_tfae`, `completely_dnn_preserving_tfae`:
  Choi characterization of complete $\mathcal{S}_+$- and $\mathcal{DNN}$-preservation (Lemma 2.1).
* `Papers.arxiv_2302_10538.mulVec_hadamard_eq_iff`: intertwining of diagonal multiplication via
  matrix support and adjoints (Lemma 2.4).
* `Papers.arxiv_2302_10538.mul_eq_of_cp_tp_unital_adjoint`: multiplicative domain property for
  completely positive trace-preserving unital maps via Kraus operators (Lemma 2.2).
* `Papers.arxiv_2302_10538.IsKIsomorphismMap`, `isKIsomorphismMap_tfae`,
  `hsAdjoint_allOnes_eq_implies_sum_eq`, `isKIsomorphismMap_card_eq`: characterization of level-$t$
  $\mathcal{K}$-isomorphism maps (Theorem 3.6), sum preservation, and vertex-count equality
  (Remark 3.7).

## Source correspondence

Corresponds to Section 2.1 (Lemmas 2.1, 2.2, 2.4 / `lem:mg-4.4`, `lem:mg-4.9`, `lem:mg-4.5`) and
Section 3.2 (`sec:choi`, Theorem 3.6 / `thm4.7`, Remark 3.7 / `rem:num-vertices`) of
`final-theoretics.tex` (`arXiv:2302.10538v3`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2302_10538

open scoped ComplexOrder Matrix

universe u

section MatrixLinearMaps

/-- The all-ones matrix $J \in \mathbb{C}^{n \times n}$. -/
@[expose] def allOnes (n : Type*) : Matrix n n ℂ := Matrix.of fun _ _ ↦ 1

lemma allOnes_def (n : Type*) : allOnes n = Matrix.of (fun _ _ ↦ (1 : ℂ)) := rfl

@[simp, grind =] lemma allOnes_apply (n : Type*) (i j : n) : allOnes n i j = 1 := rfl

@[simp] lemma allOnes_conjTranspose (n : Type*) : (allOnes n)ᴴ = allOnes n := by ext i j; simp

@[simp] lemma allOnes_transpose (n : Type*) : (allOnes n)ᵀ = allOnes n := by ext i j; simp

lemma allOnes_eq_homTensor_atomicJ (t : ℕ) {V : Type*} (G : SimpleGraph V) :
    allOnes (Fin t → V) = (atomicJ t).homTensor G := by ext u v; simp

@[simp] lemma hadamard_allOnes {n : Type*} (A : Matrix n n ℂ) : A ⊙ allOnes n = A := by
  ext i j; simp

@[simp] lemma allOnes_hadamard {n : Type*} (A : Matrix n n ℂ) : allOnes n ⊙ A = A := by
  ext i j; simp

/-- The Choi matrix $C_\Phi \in \mathbb{C}^{(m \times n) \times (m \times n)}$ of a complex
linear map $\Phi : \mathbb{C}^{m \times m} \to \mathbb{C}^{n \times n}$, with
`((i, a), (j, b))`-entry $\Phi(E_{ij})_{ab}$. -/
@[expose] def choiMatrix {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix (m × n) (m × n) ℂ :=
  Matrix.of fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2

lemma choiMatrix_def {m n : Type*} [DecidableEq m] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    choiMatrix Φ = Matrix.of (fun p q ↦ Φ (Matrix.single p.1 q.1 1) p.2 q.2) := rfl

@[simp, grind =] lemma choiMatrix_apply {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (i j : m) (a b : n) :
    choiMatrix Φ (i, a) (j, b) = Φ (Matrix.single i j 1) a b := rfl

private lemma matrix_eq_sum_single {m : Type*} [Fintype m] [DecidableEq m] (X : Matrix m m ℂ) :
    X = ∑ i : m, ∑ j : m, X i j • Matrix.single i j 1 := by
  ext k l; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
  rw [Fintype.sum_eq_single k fun i hi ↦ Fintype.sum_eq_zero _ fun j ↦ by simp [hi]]
  rw [Fintype.sum_eq_single l fun j hj ↦ by simp [hj]]; simp

/-- Reconstruction of $\Phi(X)$ from its Choi matrix $C_\Phi$. -/
lemma apply_eq_sum_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) (a b : n) :
    Φ X a b = ∑ i : m, ∑ j : m, X i j * choiMatrix Φ (i, a) (j, b) := by
  conv_lhs => rw [matrix_eq_sum_single X]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiMatrix_apply]

lemma choiMatrix_injective {m n : Type*} [Finite m] [DecidableEq m] :
    Function.Injective (choiMatrix (m := m) (n := n)) := by
  let _ := Fintype.ofFinite m; intro Φ Ψ h; ext X a b
  rw [apply_eq_sum_choiMatrix Φ X a b, apply_eq_sum_choiMatrix Ψ X a b]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [congrArg (fun C ↦ C (i, a) (j, b)) h]

/-- Inverse of the Choi--Jamiołkowski correspondence, building a linear map
$\mathbb{C}^{m \times m} \to \mathbb{C}^{n \times n}$ from a matrix
$C \in \mathbb{C}^{(m \times n) \times (m \times n)}$. -/
@[expose] def choiFromMatrix {m n : Type*} [Fintype m]
    (C : Matrix (m × n) (m × n) ℂ) : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun X := Matrix.of fun a b ↦ ∑ i : m, ∑ j : m, X i j * C (i, a) (j, b)
  map_add' X Y := by ext a b; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    ext a b; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

lemma choiFromMatrix_def {m n : Type*} [Fintype m] (C : Matrix (m × n) (m × n) ℂ) :
    ⇑(choiFromMatrix C) =
      fun X ↦ Matrix.of fun a b ↦ ∑ i : m, ∑ j : m, X i j * C (i, a) (j, b) := rfl

@[simp, grind =] lemma choiFromMatrix_apply {m n : Type*} [Fintype m]
    (C : Matrix (m × n) (m × n) ℂ) (X : Matrix m m ℂ) (a b : n) :
    choiFromMatrix C X a b = ∑ i : m, ∑ j : m, X i j * C (i, a) (j, b) := rfl

@[simp] lemma choiMatrix_choiFromMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (C : Matrix (m × n) (m × n) ℂ) : choiMatrix (choiFromMatrix C) = C := by
  ext ⟨i, a⟩ ⟨j, b⟩; simp only [choiMatrix_apply, choiFromMatrix_apply, Matrix.single_apply]
  rw [Fintype.sum_eq_single i fun l hl ↦ Fintype.sum_eq_zero _ fun k ↦ by simp [hl.symm]]
  rw [Fintype.sum_eq_single j fun k hk ↦ by simp [hk.symm]]; simp

@[simp] lemma choiFromMatrix_choiMatrix {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : choiFromMatrix (choiMatrix Φ) = Φ := by
  ext X a b; rw [choiFromMatrix_apply, apply_eq_sum_choiMatrix]

/-- Block amplification $\mathrm{id}_r \otimes \Phi$ acting on block matrices
$\mathbb{C}^{(r \times m) \times (r \times m)} \to \mathbb{C}^{(r \times n) \times (r \times n)}$.
-/
@[expose] def blockTensorMap {r m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    Matrix (r × m) (r × m) ℂ →ₗ[ℂ] Matrix (r × n) (r × n) ℂ where
  toFun M := Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) p.2 q.2
  map_add' M N := by
    ext p q; change Φ ((Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) +
      (Matrix.of fun i j ↦ N (p.1, i) (q.1, j))) p.2 q.2 = _; rw [map_add]; rfl
  map_smul' c M := by
    ext p q; change Φ (c • (Matrix.of fun i j ↦ M (p.1, i) (q.1, j))) p.2 q.2 = _
    rw [map_smul]; rfl

lemma blockTensorMap_def {r m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    ⇑(blockTensorMap (r := r) Φ) =
      fun M ↦ Matrix.of fun p q ↦ Φ (Matrix.of fun i j ↦ M (p.1, i) (q.1, j)) p.2 q.2 := rfl

@[simp, grind =] lemma blockTensorMap_apply {r m n : Type*}
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (M : Matrix (r × m) (r × m) ℂ) (a b : r) (x y : n) :
    blockTensorMap Φ M (a, x) (b, y) = Φ (Matrix.of fun i j ↦ M (a, i) (b, j)) x y := rfl

lemma blockTensorMap_apply_eq_sum_choiMatrix {r m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (M : Matrix (r × m) (r × m) ℂ) (a b : r) (x y : n) :
    blockTensorMap Φ M (a, x) (b, y) =
      ∑ i : m, ∑ j : m, M (a, i) (b, j) * choiMatrix Φ (i, x) (j, y) := by
  rw [blockTensorMap_apply, apply_eq_sum_choiMatrix]; rfl

/-- A linear map $\Phi$ is completely $\mathcal{K}$-preserving if $\mathrm{id}_r \otimes \Phi$
preserves membership in $\mathcal{K}$ for all $r \in \mathbb{N}$. -/
@[expose] def CompletelyKPreserving {m n : Type u} [Fintype m] [Fintype n]
    (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ (r : ℕ) (M : Matrix (Fin r × m) (Fin r × m) ℂ), K M → K (blockTensorMap Φ M)

lemma completelyKPreserving_def {m n : Type u} [Fintype m] [Fintype n]
    (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : CompletelyKPreserving K Φ =
      (∀ (r : ℕ) (M : Matrix (Fin r × m) (Fin r × m) ℂ), K M → K (blockTensorMap Φ M)) := rfl

@[simp, grind =] lemma completelyKPreserving_iff {m n : Type u} [Fintype m] [Fintype n]
    (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : CompletelyKPreserving K Φ ↔
      ∀ (r : ℕ) (M : Matrix (Fin r × m) (Fin r × m) ℂ), K M → K (blockTensorMap Φ M) := Iff.rfl

lemma CompletelyKPreserving.congr_K {m n : Type u} [Fintype m] [Fintype n]
    {K₁ K₂ : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    (hK : ∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K₁ M ↔ K₂ M)
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ} :
    CompletelyKPreserving K₁ Φ ↔ CompletelyKPreserving K₂ Φ := by
  simp only [completelyKPreserving_iff, hK]

/-- A linear map $\Phi : \mathbb{C}^{m \times m} \to \mathbb{C}^{n \times n}$ is unital if
$\Phi(I_m) = I_n$. -/
@[expose] def IsUnital {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop := Φ 1 = 1

lemma isUnital_def {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : IsUnital Φ = (Φ 1 = 1) := rfl

@[simp, grind =] lemma isUnital_iff {m n : Type*} [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : IsUnital Φ ↔ Φ 1 = 1 := Iff.rfl

/-- A linear map $\Phi$ is trace-preserving if $\mathrm{tr} \Phi(X) = \mathrm{tr} X$
for all $X$. -/
@[expose] def IsTracePreserving {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X : Matrix m m ℂ, (Φ X).trace = X.trace

lemma isTracePreserving_def {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsTracePreserving Φ = (∀ X : Matrix m m ℂ, (Φ X).trace = X.trace) := rfl

@[simp, grind =] lemma isTracePreserving_iff {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsTracePreserving Φ ↔ ∀ X : Matrix m m ℂ, (Φ X).trace = X.trace := Iff.rfl

/-- A linear map $\Phi$ is sum-preserving if the sum of entries of $\Phi(X)$ equals the sum of
entries of $X$ for all $X$. -/
@[expose] def IsSumPreserving {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Prop :=
  ∀ X : Matrix m m ℂ, (∑ a : n, ∑ b : n, Φ X a b) = ∑ i : m, ∑ j : m, X i j

lemma isSumPreserving_def {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : IsSumPreserving Φ =
      (∀ X : Matrix m m ℂ, (∑ a : n, ∑ b : n, Φ X a b) = ∑ i : m, ∑ j : m, X i j) := rfl

@[simp, grind =] lemma isSumPreserving_iff {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : IsSumPreserving Φ ↔
      ∀ X : Matrix m m ℂ, (∑ a : n, ∑ b : n, Φ X a b) = ∑ i : m, ∑ j : m, X i j := Iff.rfl

/-- The Hilbert--Schmidt adjoint $\Phi^* : \mathbb{C}^{n \times n} \to \mathbb{C}^{m \times m}$
of $\Phi$, satisfying $\mathrm{tr}(\Phi(X) Y^*) = \mathrm{tr}(X \Phi^*(Y)^*)$. -/
@[expose] noncomputable def hsAdjoint {m n : Type*} [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ where
  toFun Y := Matrix.of fun i j ↦
    let _ := Classical.decEq m
    ∑ a : n, ∑ b : n, star (Φ (Matrix.single i j 1) a b) * Y a b
  map_add' Y Z := by ext i j; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c Y := by
    ext i j; simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

lemma hsAdjoint_apply {m n : Type*} [Fintype n] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (Y : Matrix n n ℂ) (i j : m) :
    hsAdjoint Φ Y i j = ∑ a : n, ∑ b : n, star (Φ (Matrix.single i j 1) a b) * Y a b := by
  dsimp [hsAdjoint]; congr!

private lemma trace_mul_conjTranspose {p q : Type*} [Fintype p] [Fintype q] (A B : Matrix p q ℂ) :
    (A * Bᴴ).trace = ∑ i : p, ∑ j : q, A i j * star (B i j) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

private lemma trace_single_mul_conjTranspose {p : Type*} [Fintype p] [DecidableEq p]
    (i j : p) (B : Matrix p p ℂ) : (Matrix.single i j (1 : ℂ) * Bᴴ).trace = star (B i j) := by
  rw [trace_mul_conjTranspose]
  rw [Fintype.sum_eq_single i fun l hl ↦ Fintype.sum_eq_zero _ fun k ↦ by simp [hl.symm]]
  rw [Fintype.sum_eq_single j fun k hk ↦ by simp [hk.symm]]; simp

private lemma sum_single_one {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    (∑ k : m, ∑ l : m, Matrix.single i j (1 : ℂ) k l) = 1 := by
  simp only [Matrix.single_apply]
  rw [Fintype.sum_eq_single i fun l hl ↦ Fintype.sum_eq_zero _ fun k ↦ by simp [hl.symm]]
  rw [Fintype.sum_eq_single j fun k hk ↦ by simp [hk.symm]]; simp

lemma choiMatrix_hsAdjoint {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (a b : n) (i j : m) :
    choiMatrix (hsAdjoint Φ) (a, i) (b, j) = star (choiMatrix Φ (i, a) (j, b)) := by
  rw [choiMatrix_apply, hsAdjoint_apply, choiMatrix_apply]
  rw [Fintype.sum_eq_single a fun c hc ↦ Fintype.sum_eq_zero _ fun d ↦ by simp [hc.symm]]
  rw [Fintype.sum_eq_single b fun d hd ↦ by simp [hd.symm]]; simp

lemma hsAdjoint_trace_mul_conjTranspose {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    (Φ X * Yᴴ).trace = (X * (hsAdjoint Φ Y)ᴴ).trace := by
  let _ := Classical.decEq m
  rw [trace_mul_conjTranspose, trace_mul_conjTranspose]
  have h1 : ∑ a : n, ∑ b : n, Φ X a b * star (Y a b) = ∑ a : n, ∑ b : n,
      (∑ i : m, ∑ j : m, X i j * Φ (Matrix.single i j 1) a b) * star (Y a b) :=
    Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
      rw [apply_eq_sum_choiMatrix]; rfl
  rw [h1]; simp only [Finset.sum_mul, hsAdjoint_apply, star_sum, star_mul', star_star,
    Finset.mul_sum]
  calc
    ∑ a : n, ∑ b : n, ∑ i : m, ∑ j : m, X i j * Φ (Matrix.single i j 1) a b * star (Y a b)
        = ∑ a : n, ∑ i : m, ∑ b : n, ∑ j : m,
            X i j * Φ (Matrix.single i j 1) a b * star (Y a b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : m, ∑ a : n, ∑ b : n, ∑ j : m,
            X i j * Φ (Matrix.single i j 1) a b * star (Y a b) := Finset.sum_comm
    _ = ∑ i : m, ∑ a : n, ∑ j : m, ∑ b : n,
            X i j * Φ (Matrix.single i j 1) a b * star (Y a b) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ i : m, ∑ j : m, ∑ a : n, ∑ b : n,
            X i j * (Φ (Matrix.single i j 1) a b * star (Y a b)) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm.trans
            (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
              Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _)

lemma hsAdjoint_eq_iff {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ) :
    Ψ = hsAdjoint Φ ↔
      ∀ (X : Matrix m m ℂ) (Y : Matrix n n ℂ), (Φ X * Yᴴ).trace = (X * (Ψ Y)ᴴ).trace := by
  let _ := Classical.decEq m
  refine ⟨fun h X Y ↦ h ▸ hsAdjoint_trace_mul_conjTranspose Φ X Y, fun h ↦ ?_⟩
  ext Y i j; have htr := h (Matrix.single i j 1) Y
  rw [hsAdjoint_trace_mul_conjTranspose, trace_single_mul_conjTranspose,
    trace_single_mul_conjTranspose] at htr; exact star_injective htr.symm

@[simp] lemma hsAdjoint_hsAdjoint {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : hsAdjoint (hsAdjoint Φ) = Φ := by
  let _ := Classical.decEq m; let _ := Classical.decEq n
  apply choiMatrix_injective; ext ⟨i, a⟩ ⟨j, b⟩
  rw [choiMatrix_hsAdjoint, choiMatrix_hsAdjoint, star_star]

lemma isTracePreserving_iff_hsAdjoint_one {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsTracePreserving Φ ↔ hsAdjoint Φ 1 = 1 := by
  refine ⟨fun htp ↦ ?_, fun h1 X ↦ ?_⟩
  · ext i j; have htr := hsAdjoint_trace_mul_conjTranspose Φ (Matrix.single i j 1) 1
    rw [Matrix.conjTranspose_one, Matrix.mul_one, htp, trace_single_mul_conjTranspose] at htr
    have h1 : (Matrix.single i j (1 : ℂ)).trace = star ((1 : Matrix m m ℂ) i j) := by
      simpa using trace_single_mul_conjTranspose i j (1 : Matrix m m ℂ)
    exact star_injective (htr.symm.trans h1)
  · have htr := hsAdjoint_trace_mul_conjTranspose Φ X 1
    simpa only [h1, Matrix.conjTranspose_one, Matrix.mul_one] using htr

lemma isUnital_iff_hsAdjoint_isTracePreserving {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsUnital Φ ↔ IsTracePreserving (hsAdjoint Φ) := by
  rw [isTracePreserving_iff_hsAdjoint_one, hsAdjoint_hsAdjoint, isUnital_iff]

/-- Characterization of $\Phi^*(J) = J$ as preservation of matrix entry sums. -/
theorem hsAdjoint_allOnes_eq_iff_isSumPreserving {m n : Type*} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    hsAdjoint Φ (allOnes n) = allOnes m ↔ IsSumPreserving Φ := by
  let _ := Classical.decEq m
  have hsum (X : Matrix m m ℂ) :
      (∑ a : n, ∑ b : n, Φ X a b) = (X * (hsAdjoint Φ (allOnes n))ᴴ).trace :=
    (by rw [trace_mul_conjTranspose]; simp :
      (∑ a : n, ∑ b : n, Φ X a b) = (Φ X * (allOnes n)ᴴ).trace).trans
      (hsAdjoint_trace_mul_conjTranspose Φ X (allOnes n))
  refine ⟨fun hJ X ↦ by rw [hsum X, hJ, trace_mul_conjTranspose]; simp, fun hsp ↦ ?_⟩
  ext i j; have htr := (hsum (Matrix.single i j 1)).symm.trans (hsp (Matrix.single i j 1))
  rw [trace_single_mul_conjTranspose, sum_single_one] at htr
  simpa [allOnes_apply] using star_injective (by simpa using htr)

/-- If $\Phi^*(J) = J$, then the sum of entries of $\Phi(X)$ equals that of $X$ for all $X$. -/
theorem hsAdjoint_allOnes_eq_implies_sum_eq {m n : Type*} [Fintype m] [Fintype n]
    {Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ}
    (hJ : hsAdjoint Φ (allOnes n) = allOnes m) (X : Matrix m m ℂ) :
    (∑ a : n, ∑ b : n, Φ X a b) = ∑ i : m, ∑ j : m, X i j :=
  (hsAdjoint_allOnes_eq_iff_isSumPreserving Φ).mp hJ X

end MatrixLinearMaps

section ExtendedPreliminaries

section ChoiCharacterization

open scoped CStarAlgebra MatrixOrder

private def toCStarLinearMap {m n : Type*} (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    CStarMatrix m m ℂ →ₗ[ℂ] CStarMatrix n n ℂ where
  toFun X := CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X))
  map_add' X Y := by
    change CStarMatrix.ofMatrix (Φ (CStarMatrix.ofMatrix.symm X + CStarMatrix.ofMatrix.symm Y)) = _
    rw [map_add]; rfl
  map_smul' c X := by
    change CStarMatrix.ofMatrix (Φ (c • CStarMatrix.ofMatrix.symm X)) = _
    rw [map_smul]; rfl

private lemma cstar_choiMatrix_nonneg_iff {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    0 ≤ CStarMatrix.choiMatrix (toCStarLinearMap Φ) ↔ (choiMatrix Φ).PosSemidef := by
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
  have heq : CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv
      (CStarMatrix.choiMatrix (toCStarLinearMap Φ))) = choiMatrix Φ := by ext ⟨i, a⟩ ⟨j, b⟩; rfl
  rw [heq]

private lemma cstar_blockMap_nonneg_iff {r m n : Type*} [Fintype r] [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (M : Matrix (r × m) (r × m) ℂ) :
    0 ≤ (CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix M)).map
        (toCStarLinearMap Φ) ↔ (blockTensorMap Φ M).PosSemidef := by
  rw [← CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff, CStarMatrix.nonneg_iff_posSemidef]
  have heq : CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv
      ((CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix M)).map
        (toCStarLinearMap Φ))) = blockTensorMap Φ M := by ext ⟨a, x⟩ ⟨b, y⟩; rfl
  rw [heq]

private lemma cstar_block_preserves_iff {r m n : Type*} [Fintype r] [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    (∀ M : Matrix (r × m) (r × m) ℂ, IsSPlus M → IsSPlus (blockTensorMap Φ M)) ↔
      (∀ M : CStarMatrix r r (CStarMatrix m m ℂ), 0 ≤ M → 0 ≤ M.map (toCStarLinearMap Φ)) := by
  constructor <;> intro h M hM
  · let M₀ : Matrix (r × m) (r × m) ℂ :=
      CStarMatrix.ofMatrix.symm (CStarMatrix.blockNonUnitalStarAlgEquiv M)
    have hM₀ : IsSPlus M₀ := by
      simpa [isSPlus_iff, M₀, CStarMatrix.nonneg_iff_posSemidef] using
        (CStarMatrix.blockNonUnitalStarAlgEquiv_nonneg_iff M).mpr hM
    have hres := isSPlus_iff.mp (h M₀ hM₀)
    have hblock : CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix M₀) = M := by
      simp [M₀]
    rw [← hblock, cstar_blockMap_nonneg_iff]; exact hres
  · rw [isSPlus_iff] at hM ⊢
    have hM' : 0 ≤ CStarMatrix.blockNonUnitalStarAlgEquiv.symm (CStarMatrix.ofMatrix M) := by
      rwa [CStarMatrix.blockNonUnitalStarAlgEquiv_symm_nonneg_iff,
        CStarMatrix.nonneg_iff_posSemidef]
    exact (cstar_blockMap_nonneg_iff Φ M).mp (h _ hM')

/-- Choi characterization of complete $\mathcal{S}_+$-preservation (`m × m` amplification
form). -/
theorem completely_sPlus_preserving_tfae {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : List.TFAE [
      ∀ M : Matrix (m × m) (m × m) ℂ, IsSPlus M → IsSPlus (blockTensorMap Φ M),
      IsSPlus (choiMatrix Φ),
      CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ] := by
  classical
  have htfae := CStarMatrix.choi_tfae (toCStarLinearMap Φ)
  have hchoi : IsSPlus (choiMatrix Φ) ↔ 0 ≤ CStarMatrix.choiMatrix (toCStarLinearMap Φ) := by
    rw [isSPlus_iff, cstar_choiMatrix_nonneg_iff]
  have hcp : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ ↔
      (∀ (k : ℕ) (M : CStarMatrix (Fin k) (Fin k) (CStarMatrix m m ℂ)),
        0 ≤ M → 0 ≤ M.map (toCStarLinearMap Φ)) := by
    rw [completelyKPreserving_iff]
    exact forall_congr' fun k ↦ cstar_block_preserves_iff (r := Fin k) Φ
  tfae_have 1 ↔ 2 := (cstar_block_preserves_iff (r := m) Φ).trans
    ((htfae.out 3 4).trans hchoi.symm)
  tfae_have 2 ↔ 3 := hchoi.trans ((htfae.out 4 1).trans hcp.symm)
  tfae_finish

/-- Choi characterization of complete $\mathcal{S}_+$-preservation (`Fin (Fintype.card m)`
amplification form). -/
theorem completely_sPlus_preserving_card_tfae {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : List.TFAE [
      ∀ M : Matrix (Fin (Fintype.card m) × m) (Fin (Fintype.card m) × m) ℂ,
        IsSPlus M → IsSPlus (blockTensorMap Φ M),
      IsSPlus (choiMatrix Φ),
      CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ] := by
  classical
  have htfae := CStarMatrix.choi_tfae (toCStarLinearMap Φ)
  have htfae' := completely_sPlus_preserving_tfae Φ
  tfae_have 1 ↔ 2 := ((cstar_block_preserves_iff (r := Fin (Fintype.card m)) Φ).trans
    ((htfae.out 2 3).trans (cstar_block_preserves_iff (r := m) Φ).symm)).trans (htfae'.out 1 2)
  tfae_have 2 ↔ 3 := htfae'.out 2 3; tfae_finish

private def universalMatrix (m : Type*) [DecidableEq m] : Matrix (m × m) (m × m) ℂ :=
  Matrix.of fun p q ↦ if p.1 = p.2 ∧ q.1 = q.2 then 1 else 0

private lemma universalMatrix_isDNN {m : Type*} [Finite m] [DecidableEq m] :
    IsDNN (universalMatrix m) := by
  let _ := Fintype.ofFinite m; rw [isDNN_iff]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_, fun p q ↦ by
    simp only [universalMatrix, Matrix.of_apply]; split_ifs <;> simp⟩
  · ext ⟨i, a⟩ ⟨j, b⟩; simp only [Matrix.conjTranspose_apply, universalMatrix, Matrix.of_apply]
    split_ifs <;> simp_all
  · intro x; let s : ℂ := ∑ i : m, x (i, i)
    have hsplit : (∑ p : m × m, star (x p) * ∑ q : m × m,
        (if p.1 = p.2 ∧ q.1 = q.2 then (1 : ℂ) else 0) * x q) =
        ∑ p : m × m, if p.1 = p.2 then star (x p) * s else 0 :=
      Finset.sum_congr rfl fun p _ ↦ by
        by_cases hp : p.1 = p.2
        · simp only [hp, true_and, ↓reduceIte, s, Fintype.sum_prod_type, ite_mul, one_mul,
            zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
        · simp [hp]
    have hcalc : star x ⬝ᵥ (universalMatrix m *ᵥ x) = star s * s := by
      simp only [dotProduct, Matrix.mulVec, universalMatrix, Matrix.of_apply, Pi.star_apply]
      rw [hsplit, Fintype.sum_prod_type]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, s, star_sum]
    rw [hcalc]; exact star_mul_self_nonneg s

private lemma blockTensorMap_universalMatrix {m n : Type*} [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    blockTensorMap Φ (universalMatrix m) = choiMatrix Φ := by
  ext ⟨i, a⟩ ⟨j, b⟩; rw [blockTensorMap_apply, choiMatrix_apply]
  exact congrArg (fun X ↦ Φ X a b)
    (by ext p q; simp only [Matrix.of_apply, universalMatrix, Matrix.single_apply])

private lemma isRealNonneg_mul {z w : ℂ} (hz : z.im = 0 ∧ 0 ≤ z.re) (hw : w.im = 0 ∧ 0 ≤ w.re) :
    (z * w).im = 0 ∧ 0 ≤ (z * w).re :=
  ⟨by simp [hz.1, hw.1], by simpa [Complex.mul_re, hz.1, hw.1] using mul_nonneg hz.2 hw.2⟩

private lemma isRealNonneg_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ)
    (hf : ∀ i ∈ s, (f i).im = 0 ∧ 0 ≤ (f i).re) :
    (∑ i ∈ s, f i).im = 0 ∧ 0 ≤ (∑ i ∈ s, f i).re := by
  simp only [Complex.im_sum, Complex.re_sum]
  exact ⟨Finset.sum_eq_zero fun i hi ↦ (hf i hi).1, Finset.sum_nonneg fun i hi ↦ (hf i hi).2⟩

private lemma isDNN_submatrix_equiv {ι κ : Type*} (e : ι ≃ κ) (M : Matrix κ κ ℂ) :
    IsDNN (M.submatrix e e) ↔ IsDNN M := by
  rw [isDNN_iff, isDNN_iff, Matrix.posSemidef_submatrix_equiv]
  exact and_congr_right fun _ ↦
    ⟨fun h i j ↦ by simpa using h (e.symm i) (e.symm j), fun h i j ↦ h (e i) (e j)⟩

private lemma blockTensorMap_preserves_dnn_mp {r₁ r₂ m n : Type*} (f : r₁ ≃ r₂)
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (h : ∀ M : Matrix (r₁ × m) (r₁ × m) ℂ, IsDNN M → IsDNN (blockTensorMap Φ M))
    (N : Matrix (r₂ × m) (r₂ × m) ℂ) (hN : IsDNN N) : IsDNN (blockTensorMap Φ N) := by
  let fIn : (r₁ × m) ≃ (r₂ × m) := Equiv.prodCongr f (Equiv.refl m)
  let fOut : (r₁ × n) ≃ (r₂ × n) := Equiv.prodCongr f (Equiv.refl n)
  have hres := h (N.submatrix fIn fIn) ((isDNN_submatrix_equiv fIn N).mpr hN)
  have hsub : (blockTensorMap Φ N).submatrix fOut fOut =
      blockTensorMap Φ (N.submatrix fIn fIn) := by ext ⟨x, i⟩ ⟨y, j⟩; rfl
  rwa [← isDNN_submatrix_equiv fOut, hsub]

/-- Choi characterization of complete $\mathcal{DNN}$-preservation (`m × m` amplification
form). -/
theorem completely_dnn_preserving_tfae {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : List.TFAE [
      ∀ M : Matrix (m × m) (m × m) ℂ, IsDNN M → IsDNN (blockTensorMap Φ M),
      IsDNN (choiMatrix Φ),
      CompletelyKPreserving (fun {_} _ ↦ IsDNN) Φ] := by
  tfae_have 1 → 2 := fun h ↦ by
    rw [← blockTensorMap_universalMatrix Φ]; exact h (universalMatrix m) universalMatrix_isDNN
  tfae_have 2 → 3 := fun hC ↦ by
    rw [isDNN_iff] at hC; rw [completelyKPreserving_iff]; intro r M hM; rw [isDNN_iff] at hM ⊢
    have hcpS : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ :=
      ((completely_sPlus_preserving_tfae Φ).out 2 3).mp hC.1
    refine ⟨hcpS r M hM.1, fun ⟨a, x⟩ ⟨b, y⟩ ↦ ?_⟩
    rw [blockTensorMap_apply_eq_sum_choiMatrix]
    exact isRealNonneg_sum Finset.univ _ fun i _ ↦ isRealNonneg_sum Finset.univ _ fun j _ ↦
      isRealNonneg_mul (hM.2 (a, i) (b, j)) (hC.2 (i, x) (j, y))
  tfae_have 3 → 1 := fun hcp ↦
    blockTensorMap_preserves_dnn_mp (Fintype.equivFin m).symm Φ fun M hM ↦ hcp (Fintype.card m) M hM
  tfae_finish

/-- Choi characterization of complete $\mathcal{DNN}$-preservation (`Fin (Fintype.card m)`
amplification form). -/
theorem completely_dnn_preserving_card_tfae {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : List.TFAE [
      ∀ M : Matrix (Fin (Fintype.card m) × m) (Fin (Fintype.card m) × m) ℂ,
        IsDNN M → IsDNN (blockTensorMap Φ M),
      IsDNN (choiMatrix Φ),
      CompletelyKPreserving (fun {_} _ ↦ IsDNN) Φ] := by
  have htfae := completely_dnn_preserving_tfae Φ
  tfae_have 1 → 2 := fun h ↦
    (htfae.out 1 2).mp (blockTensorMap_preserves_dnn_mp (Fintype.equivFin m).symm Φ h)
  tfae_have 2 → 3 := (htfae.out 2 3).mp
  tfae_have 3 → 1 := fun hcp M hM ↦ hcp (Fintype.card m) M hM; tfae_finish

/-- Unified Choi characterization of complete $\mathcal{K}$-preservation for
$\mathcal{K} \in \{\mathcal{S}_+, \mathcal{DNN}\}$. -/
theorem completely_kPreserving_tfae {m n : Type u} [Fintype m] [DecidableEq m] [Fintype n]
    (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M))
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : List.TFAE [
      ∀ M : Matrix (Fin (Fintype.card m) × m) (Fin (Fintype.card m) × m) ℂ,
        K M → K (blockTensorMap Φ M),
      K (choiMatrix Φ), CompletelyKPreserving K Φ] := by
  rcases hK with hK | hK
  · have htfae := completely_sPlus_preserving_card_tfae Φ
    simp only [hK, CompletelyKPreserving.congr_K hK (Φ := Φ)]; exact htfae
  · have htfae := completely_dnn_preserving_card_tfae Φ
    simp only [hK, CompletelyKPreserving.congr_K hK (Φ := Φ)]; exact htfae

private lemma posSemidef_map_star_iff {ι : Type*} [Finite ι] {M : Matrix ι ι ℂ} :
    (M.map star).PosSemidef ↔ M.PosSemidef := by
  let _ := Fintype.ofFinite ι
  have fwd : ∀ A : Matrix ι ι ℂ, A.PosSemidef → (A.map star).PosSemidef := fun A hA ↦ by
    have heq : A.map star = Aᵀ := by
      ext i j; exact congrArg (fun Z : Matrix ι ι ℂ ↦ Z j i) hA.isHermitian.eq
    exact heq ▸ hA.transpose
  refine ⟨fun h ↦ ?_, fwd M⟩
  exact (by ext i j; simp : (M.map star).map star = M) ▸ fwd (M.map star) h

private lemma choiMatrix_hsAdjoint_eq {m n : Type*} [Fintype n] [DecidableEq m] [DecidableEq n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) : choiMatrix (hsAdjoint Φ) =
      ((choiMatrix Φ).map star).submatrix (Equiv.prodComm n m) (Equiv.prodComm n m) := by
  ext ⟨a, i⟩ ⟨b, j⟩; rw [choiMatrix_hsAdjoint]; rfl

lemma choiMatrix_hsAdjoint_isSPlus_iff {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsSPlus (choiMatrix (hsAdjoint Φ)) ↔ IsSPlus (choiMatrix Φ) := by
  rw [isSPlus_iff, isSPlus_iff, choiMatrix_hsAdjoint_eq, Matrix.posSemidef_submatrix_equiv,
    posSemidef_map_star_iff]

lemma choiMatrix_hsAdjoint_isDNN_iff {m n : Type*} [Finite m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) :
    IsDNN (choiMatrix (hsAdjoint Φ)) ↔ IsDNN (choiMatrix Φ) := by
  rw [isDNN_iff, isDNN_iff, choiMatrix_hsAdjoint_eq, Matrix.posSemidef_submatrix_equiv,
    posSemidef_map_star_iff]
  constructor <;> rintro ⟨hpsd, hent⟩ <;> refine ⟨hpsd, ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩; simpa [Complex.star_def] using hent (a, i) (b, j)
  · rintro ⟨a, i⟩ ⟨b, j⟩; simpa [Complex.star_def] using hent (i, a) (j, b)

end ChoiCharacterization

section HadamardAndKraus

/-- Matrix-vector intertwining of coordinatewise multiplication is equivalent to vanishing of
entries where eigenvalues disagree and to the conjugate-transpose intertwining identity. -/
theorem mulVec_hadamard_eq_iff {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℂ) (u : n → ℂ) (v : m → ℂ) : List.TFAE [
      ∀ w : n → ℂ, D *ᵥ (fun j ↦ u j * w j) = fun i ↦ v i * (D *ᵥ w) i,
      ∀ i j, v i ≠ u j → D i j = 0,
      ∀ z : m → ℂ, Dᴴ *ᵥ (fun i ↦ v i * z i) = fun j ↦ u j * (Dᴴ *ᵥ z) j] := by
  classical
  tfae_have 1 → 2 := fun h i j hne ↦ by
    have hi := congrFun (h (Pi.single j 1)) i
    simp only [Matrix.mulVec, dotProduct, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Pi.single_apply] at hi
    exact (mul_eq_zero.mp (by linear_combination -hi : D i j * (v i - u j) = 0)).resolve_right
      (sub_ne_zero.mpr hne)
  tfae_have 2 → 3 := fun h z ↦ by
    ext j; simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hij : v i = u j <;> simp_all [mul_left_comm]
  tfae_have 3 → 2 := fun h i j hne ↦ by
    have hj := congrFun (h (Pi.single i 1)) j
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.single_apply] at hj
    exact star_eq_zero.mp ((mul_eq_zero.mp
      (by linear_combination hj : star (D i j) * (v i - u j) = 0)).resolve_right
      (sub_ne_zero.mpr hne))
  tfae_have 2 → 1 := fun h w ↦ by
    ext i; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hij : v i = u j <;> simp_all [mul_left_comm]
  tfae_finish

private lemma linearMap_hadamard_iff_mulVec {m n : Type*} [Fintype m] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (u : Matrix m m ℂ) (v : Matrix n n ℂ) :
    (∀ X : Matrix m m ℂ, Φ (u ⊙ X) = v ⊙ Φ X) ↔
      (∀ w : m × m → ℂ,
        (Matrix.of fun (p : n × n) (q : m × m) ↦ choiMatrix Φ (q.1, p.1) (q.2, p.2)) *ᵥ
            (fun q ↦ u q.1 q.2 * w q) =
          fun p ↦ v p.1 p.2 *
            ((Matrix.of fun (p : n × n) (q : m × m) ↦ choiMatrix Φ (q.1, p.1) (q.2, p.2)) *ᵥ
              w) p) := by
  refine ⟨fun h w ↦ ?_, fun h X ↦ ?_⟩
  · ext ⟨a, b⟩
    have hab := congrArg (fun M : Matrix n n ℂ ↦ M a b) (h (Matrix.of fun i j ↦ w (i, j)))
    simp only [Matrix.mulVec, dotProduct, apply_eq_sum_choiMatrix, Matrix.hadamard_apply,
      Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum] at hab ⊢
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (hab.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))
  · ext a b; have hab := congrFun (h (fun q ↦ X q.1 q.2)) (a, b)
    simp only [Matrix.mulVec, dotProduct, apply_eq_sum_choiMatrix, Matrix.hadamard_apply,
      Fintype.sum_prod_type, Matrix.of_apply, Finset.mul_sum] at hab ⊢
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans
      (hab.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring))

lemma linearMap_hadamard_eq_iff {m n : Type*} [Finite m] [Finite n] [DecidableEq m]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (u : Matrix m m ℂ) (v : Matrix n n ℂ) :
    (∀ X : Matrix m m ℂ, Φ (u ⊙ X) = v ⊙ Φ X) ↔
      (∀ (i j : m) (a b : n), v a b ≠ u i j → choiMatrix Φ (i, a) (j, b) = 0) := by
  let _ := Fintype.ofFinite m; let _ := Fintype.ofFinite n
  let D : Matrix (n × n) (m × m) ℂ := Matrix.of fun p q ↦ choiMatrix Φ (q.1, p.1) (q.2, p.2)
  have htfae := mulVec_hadamard_eq_iff D (fun q ↦ u q.1 q.2) (fun p ↦ v p.1 p.2)
  have h2 : (∀ p q, v p.1 p.2 ≠ u q.1 q.2 → D p q = 0) ↔
      (∀ i j a b, v a b ≠ u i j → choiMatrix Φ (i, a) (j, b) = 0) :=
    ⟨fun h i j a b hne ↦ h (a, b) (i, j) hne, fun h ⟨a, b⟩ ⟨i, j⟩ hne ↦ h i j a b hne⟩
  exact (linearMap_hadamard_iff_mulVec Φ u v).trans ((htfae.out 1 2).trans h2)

lemma linearMap_hadamard_iff_hsAdjoint {m n : Type*} [Finite m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ) (u : Matrix m m ℂ) (v : Matrix n n ℂ) :
    (∀ X : Matrix m m ℂ, Φ (u ⊙ X) = v ⊙ Φ X) ↔
      (∀ Y : Matrix n n ℂ, hsAdjoint Φ (v ⊙ Y) = u ⊙ hsAdjoint Φ Y) := by
  let _ := Fintype.ofFinite m; let _ := Classical.decEq m
  let D : Matrix (n × n) (m × m) ℂ := Matrix.of fun p q ↦ choiMatrix Φ (q.1, p.1) (q.2, p.2)
  have htfae := mulVec_hadamard_eq_iff D (fun q ↦ u q.1 q.2) (fun p ↦ v p.1 p.2)
  have h3 : (∀ Y : Matrix n n ℂ, hsAdjoint Φ (v ⊙ Y) = u ⊙ hsAdjoint Φ Y) ↔
      (∀ z : n × n → ℂ, Dᴴ *ᵥ (fun p ↦ v p.1 p.2 * z p) = fun q ↦ u q.1 q.2 * (Dᴴ *ᵥ z) q) := by
    constructor <;> intro h
    · intro z; ext ⟨i, j⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, D, choiMatrix_apply,
        hsAdjoint_apply, Matrix.hadamard_apply, Fintype.sum_prod_type] using
        congrArg (fun M : Matrix m m ℂ ↦ M i j) (h (Matrix.of fun a b ↦ z (a, b)))
    · intro Y; ext i j
      simpa [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, D, choiMatrix_apply,
        hsAdjoint_apply, Matrix.hadamard_apply, Fintype.sum_prod_type] using
        congrFun (h (fun p ↦ Y p.1 p.2)) (i, j)
  exact (linearMap_hadamard_iff_mulVec Φ u v).trans ((htfae.out 1 3).trans h3.symm)

section KrausProof

open scoped CStarAlgebra MatrixOrder

private lemma exists_kraus_of_completelySPlus {m n : Type u} [Fintype m] [Fintype n]
    (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hcp : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ) :
    ∃ K : (m × n) → Matrix m n ℂ, ∀ W : Matrix m m ℂ, Φ W = ∑ s : m × n, (K s)ᴴ * W * K s := by
  let _ := Classical.decEq m
  have hC_psd : IsSPlus (choiMatrix Φ) := ((completely_sPlus_preserving_tfae Φ).out 3 2).mp hcp
  rw [isSPlus_iff, ← cstar_choiMatrix_nonneg_iff] at hC_psd
  obtain ⟨K, hK⟩ := (CStarMatrix.choiMatrix_nonneg_iff_exists_kraus (toCStarLinearMap Φ)).mp hC_psd
  refine ⟨fun s ↦ CStarMatrix.ofMatrix.symm (K s), fun W ↦ ?_⟩
  have hW := congrArg CStarMatrix.ofMatrix.symm (hK (CStarMatrix.ofMatrix W)); ext a b
  simpa [toCStarLinearMap, Matrix.sum_apply, CStarMatrix.sum_apply, Matrix.mul_apply,
    CStarMatrix.mul_apply, Matrix.conjTranspose_apply, CStarMatrix.conjTranspose_apply] using
    congrArg (fun M : Matrix n n ℂ ↦ M a b) hW

end KrausProof

private lemma trace_mul_conjTranspose_self_re {p q : Type*} [Fintype p] [Fintype q]
    (A : Matrix p q ℂ) :
    (A * Aᴴ).trace = ∑ i : p, ∑ j : q, ((Complex.normSq (A i j) : ℝ) : ℂ) := by
  rw [trace_mul_conjTranspose]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
    rw [Complex.star_def, Complex.mul_conj]

private lemma normSq_sum_zero_imp {ι p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    (D : ι → Matrix p q ℂ) (h : ∑ s : ι, ∑ i : p, ∑ j : q, Complex.normSq (D s i j) = 0)
    (s : ι) : D s = 0 := by
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦ Finset.sum_nonneg fun i _ ↦
    Finset.sum_nonneg fun j _ ↦ Complex.normSq_nonneg _).mp h s (Finset.mem_univ s)
  ext i j
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ Complex.normSq_nonneg _).mp hs i (Finset.mem_univ i)
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j))

private lemma normSq_sum_add_eq_zero {ι p q : Type*} [Fintype ι] [Fintype p] [Fintype q]
    (D₁ : ι → Matrix p q ℂ) (D₂ : ι → Matrix q p ℂ)
    (h : (∑ s : ι, ∑ i : p, ∑ j : q, Complex.normSq (D₁ s i j)) +
      (∑ s : ι, ∑ i : q, ∑ j : p, Complex.normSq (D₂ s i j)) = 0) :
    (∀ s, D₁ s = 0) ∧ (∀ s, D₂ s = 0) := by
  have h1 : 0 ≤ ∑ s : ι, ∑ i : p, ∑ j : q, Complex.normSq (D₁ s i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have h2 : 0 ≤ ∑ s : ι, ∑ i : q, ∑ j : p, Complex.normSq (D₂ s i j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  exact ⟨normSq_sum_zero_imp D₁ (by linarith), normSq_sum_zero_imp D₂ (by linarith)⟩

/-- Rectangular multiplicative domain property for completely positive, trace-preserving, unital
linear maps $\Phi : \mathbb{C}^{m \times m} \to \mathbb{C}^{n \times n}$. -/
theorem mul_eq_of_cp_tp_unital_adjoint_hetero {m n : Type u} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (Φ : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ)
    (hcp : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ)
    (htp : IsTracePreserving Φ) (hunital : IsUnital Φ) {X : Matrix m m ℂ} {Y : Matrix n n ℂ}
    (hΦ : Φ X = Y) (hadj : hsAdjoint Φ Y = X) :
    ∀ W : Matrix m m ℂ, Φ (X * W) = Φ X * Φ W ∧ Φ (W * X) = Φ W * Φ X := by
  obtain ⟨K, hK⟩ := exists_kraus_of_completelySPlus Φ hcp
  have hKadj : ∀ Z : Matrix n n ℂ, hsAdjoint Φ Z = ∑ s : m × n, K s * Z * (K s)ᴴ := by
    let Ψ : Matrix n n ℂ →ₗ[ℂ] Matrix m m ℂ :=
      { toFun := fun Z ↦ ∑ s : m × n, K s * Z * (K s)ᴴ
        map_add' := fun A B ↦ by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
        map_smul' := fun c A ↦ by simp [Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum] }
    have hEq : Ψ = hsAdjoint Φ := by
      rw [hsAdjoint_eq_iff]; intro A B
      simp only [hK, Ψ, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul, Matrix.trace_sum,
        Matrix.conjTranspose_sum, Matrix.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
    exact fun Z ↦ congrArg (fun f ↦ f Z) hEq.symm
  have hΦ_star (W : Matrix m m ℂ) : Φ Wᴴ = (Φ W)ᴴ := by
    simp only [hK, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAdj_star (Z : Matrix n n ℂ) : hsAdjoint Φ Zᴴ = (hsAdjoint Φ Z)ᴴ := by
    simp only [hKadj, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hAdj_one : hsAdjoint Φ 1 = 1 := (isTracePreserving_iff_hsAdjoint_one Φ).mp htp
  have hAdj_tp : ∀ Z : Matrix n n ℂ, (hsAdjoint Φ Z).trace = Z.trace :=
    (isUnital_iff_hsAdjoint_isTracePreserving Φ).mp hunital
  have htp' : ∀ W : Matrix m m ℂ, (Φ W).trace = W.trace := htp
  let D₁ : (m × n) → Matrix n m ℂ := fun s ↦ (K s)ᴴ * X - Y * (K s)ᴴ
  let D₂ : (m × n) → Matrix m n ℂ := fun s ↦ X * K s - K s * Y
  have hsum1 : ∑ s : m × n, (D₁ s * (D₁ s)ᴴ).trace = (X * Xᴴ).trace - (Y * Yᴴ).trace := by
    have hterm (s : m × n) : (D₁ s * (D₁ s)ᴴ).trace =
        ((K s)ᴴ * (X * Xᴴ) * K s).trace - ((K s)ᴴ * X * K s * Yᴴ).trace -
          (Y * ((K s)ᴴ * Xᴴ * K s)).trace +
          (Y * ((K s)ᴴ * (1 : Matrix m m ℂ) * K s) * Yᴴ).trace := by
      simp only [D₁, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.trace_sub,
        Matrix.mul_one, Matrix.mul_assoc]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.trace_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, ← hK, htp', hΦ_star, hΦ, (isUnital_iff Φ).mp hunital,
      Matrix.mul_one]
    ring
  have hsum2 : ∑ s : m × n, (D₂ s * (D₂ s)ᴴ).trace = (Y * Yᴴ).trace - (X * Xᴴ).trace := by
    have hterm (s : m × n) : (D₂ s * (D₂ s)ᴴ).trace =
        (X * (K s * (1 : Matrix n n ℂ) * (K s)ᴴ) * Xᴴ).trace - (X * (K s * Yᴴ * (K s)ᴴ)).trace -
          ((K s * Y * (K s)ᴴ) * Xᴴ).trace + (K s * (Y * Yᴴ) * (K s)ᴴ).trace := by
      simp only [D₂, Matrix.sub_mul, Matrix.mul_sub, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, Matrix.trace_sub, Matrix.mul_one, Matrix.mul_assoc]; abel
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Matrix.trace_sum,
      ← Finset.sum_mul, ← Finset.mul_sum, ← hKadj, hAdj_one, Matrix.mul_one, hAdj_star, hadj,
      hAdj_tp]
    ring
  have htot : (∑ s : m × n, (D₁ s * (D₁ s)ᴴ).trace) +
      (∑ s : m × n, (D₂ s * (D₂ s)ᴴ).trace) = 0 := by rw [hsum1, hsum2]; ring
  have hre_tot : (∑ s : m × n, ∑ i : n, ∑ j : m, Complex.normSq (D₁ s i j)) +
      (∑ s : m × n, ∑ i : m, ∑ j : n, Complex.normSq (D₂ s i j)) = 0 := by
    simpa only [trace_mul_conjTranspose_self_re, Complex.add_re, Complex.re_sum,
      Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re htot
  obtain ⟨hD₁_z, hD₂_z⟩ := normSq_sum_add_eq_zero D₁ D₂ hre_tot
  have hD₁ : ∀ s : m × n, (K s)ᴴ * X = Y * (K s)ᴴ := fun s ↦ sub_eq_zero.mp (hD₁_z s)
  have hD₂ : ∀ s : m × n, X * K s = K s * Y := fun s ↦ sub_eq_zero.mp (hD₂_z s)
  intro W; refine ⟨?_, ?_⟩
  · rw [hΦ, hK, hK, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by
      rw [← Matrix.mul_assoc ((K s)ᴴ) X W, hD₁ s]; simp only [Matrix.mul_assoc]
  · rw [hΦ, hK, hK, Finset.sum_mul]
    exact Finset.sum_congr rfl fun s _ ↦ by simp only [Matrix.mul_assoc, ← hD₂ s]

/-- Multiplicative domain property for completely positive, trace-preserving, unital linear maps
$\Phi : \mathbb{C}^{n \times n} \to \mathbb{C}^{n \times n}$. -/
theorem mul_eq_of_cp_tp_unital_adjoint {n : Type u} [Fintype n] [DecidableEq n]
    (Φ : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ) (hcp : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ)
    (htp : IsTracePreserving Φ) (hunital : IsUnital Φ) {X Y : Matrix n n ℂ}
    (hΦ : Φ X = Y) (hadj : hsAdjoint Φ Y = X) :
    ∀ W : Matrix n n ℂ, Φ (X * W) = Φ X * Φ W ∧ Φ (W * X) = Φ W * Φ X :=
  mul_eq_of_cp_tp_unital_adjoint_hetero Φ hcp htp hunital hΦ hadj

end HadamardAndKraus

end ExtendedPreliminaries

section IsomorphismMapsAndTheorem47

/-- Equivalence between pairs of `t`-tuples and `t`-tuples of pairs. -/
@[expose] def prodPiEquiv (t : ℕ) (V W : Type*) : (Fin t → V) × (Fin t → W) ≃ (Fin t → V × W) where
  toFun p i := (p.1 i, p.2 i); invFun f := (fun i ↦ (f i).1, fun i ↦ (f i).2)
  left_inv _ := by ext <;> rfl
  right_inv _ := by ext <;> rfl

/-- Reindex the Choi matrix of $\Phi : \mathbb{C}^{V^t \times V^t} \to \mathbb{C}^{W^t \times W^t}$
to a matrix indexed by `(Fin t → V × W) × (Fin t → V × W)`. -/
@[expose] def choiToIsoMatrix {t : ℕ} {V W : Type*} [DecidableEq V]
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    Matrix (Fin t → V × W) (Fin t → V × W) ℂ :=
  (choiMatrix Φ).submatrix (prodPiEquiv t V W).symm (prodPiEquiv t V W).symm

lemma choiToIsoMatrix_def {t : ℕ} {V W : Type*} [DecidableEq V]
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    choiToIsoMatrix Φ =
      (choiMatrix Φ).submatrix (prodPiEquiv t V W).symm (prodPiEquiv t V W).symm := rfl

@[simp, grind =] lemma choiToIsoMatrix_apply {t : ℕ} {V W : Type*} [DecidableEq V]
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ)
    (x y : Fin t → V × W) : choiToIsoMatrix Φ x y =
      choiMatrix Φ (fun i ↦ (x i).1, fun i ↦ (x i).2)
        (fun i ↦ (y i).1, fun i ↦ (y i).2) := rfl

private lemma choiToIsoMatrix_split {t : ℕ} {V W : Type*} [DecidableEq V]
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ)
    (g : Fin (2 * t) → V) (h : Fin (2 * t) → W) :
    choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k))) =
      choiMatrix Φ (splitLeft g, splitLeft h) (splitRight g, splitRight h) := rfl

private def diagGraph (t : ℕ) : BilabelledGraph t t where
  Vertex := Fin t; finite := inferInstance; graph := LoopGraph.bot (Fin t)
  inLabel := id; outLabel := id

private lemma isAtomic_diagGraph (t : ℕ) : IsAtomic (diagGraph t) := fun x ↦ .inl ⟨x, rfl⟩

private lemma homTensor_diagGraph {t : ℕ} {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    (diagGraph t).homTensor G = 1 := by
  ext u v; rw [BilabelledGraph.homTensor_apply]
  by_cases huv : u = v
  · subst huv; simp only [Matrix.one_apply_eq]
    have huniq : Unique {h : (diagGraph t).graph.Hom G //
        (∀ i, h ((diagGraph t).inLabel i) = u i) ∧ (∀ j, h ((diagGraph t).outLabel j) = u j)} :=
      ⟨⟨⟨u, fun hab ↦ hab.elim⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun ⟨_, hi, _⟩ ↦ by ext i; exact hi i⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩,
      ⟨huniq.default⟩⟩, Nat.cast_one]
  · simp only [Matrix.one_apply_ne huv]
    have hemp : IsEmpty {h : (diagGraph t).graph.Hom G //
        (∀ i, h ((diagGraph t).inLabel i) = u i) ∧ (∀ j, h ((diagGraph t).outLabel j) = v j)} :=
      ⟨fun ⟨_, hi, ho⟩ ↦ huv (funext fun i ↦ (hi i).symm.trans (ho i))⟩
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

private def diagExcept (t : ℕ) (k : Fin t) : BilabelledGraph t t where
  Vertex := Fin t ⊕ Fin 1; finite := inferInstance; graph := LoopGraph.bot _
  inLabel i := .inl i; outLabel j := if j = k then .inr 0 else .inl j

private lemma isAtomic_diagExcept (t : ℕ) (k : Fin t) : IsAtomic (diagExcept t k) := by
  rintro (i | a)
  · exact .inl ⟨i, rfl⟩
  · exact .inr ⟨k, by simp [diagExcept, Fin.eq_zero a]⟩

private lemma homTensor_diagExcept {t : ℕ} {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (k : Fin t) (u v : Fin t → V) :
    (diagExcept t k).homTensor G u v = if ∀ j : Fin t, j ≠ k → u j = v j then 1 else 0 := by
  rw [BilabelledGraph.homTensor_apply]; split_ifs with hcond
  · have huniq : Unique {h : (diagExcept t k).graph.Hom G //
        (∀ i, h ((diagExcept t k).inLabel i) = u i) ∧
        (∀ j, h ((diagExcept t k).outLabel j) = v j)} :=
      ⟨⟨⟨Sum.elim u (fun _ ↦ v k), fun hab ↦ hab.elim⟩, fun _ ↦ rfl, fun j ↦ by
          dsimp [diagExcept]; split_ifs with hjk <;> first | (subst hjk; rfl) | exact hcond j hjk⟩,
        fun ⟨h, hi, ho⟩ ↦ by
          ext (i | a)
          · exact hi i
          · rw [Fin.eq_zero a]; change h (.inr 0) = v k; simpa [diagExcept] using ho k⟩
    rw [Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b ↦ (huniq.uniq a).trans (huniq.uniq b).symm⟩,
      ⟨huniq.default⟩⟩, Nat.cast_one]
  · have hemp : IsEmpty {h : (diagExcept t k).graph.Hom G //
        (∀ i, h ((diagExcept t k).inLabel i) = u i) ∧
        (∀ j, h ((diagExcept t k).outLabel j) = v j)} :=
      ⟨fun ⟨h, hi, ho⟩ ↦ hcond fun j hjk ↦ by
        have h1 := hi j; have h2 := ho j; simp only [diagExcept, hjk, ↓reduceIte] at h1 h2
        exact h1.symm.trans h2⟩
    rw [@Nat.card_of_isEmpty _ hemp, Nat.cast_zero]

private noncomputable def atomicHomTransport {t : ℕ} {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {g₁ g₂ : Fin t → V} {h₁ h₂ : Fin t → W}
    (hrel : SameRelType G H (concatTuple g₁ g₂) (concatTuple h₁ h₂))
    {A : BilabelledGraph t t} (hA : IsAtomic A) :
    {f : A.graph.Hom G // (∀ i, f (A.inLabel i) = g₁ i) ∧ (∀ j, f (A.outLabel j) = g₂ j)} →
    {f' : A.graph.Hom H // (∀ i, f' (A.inLabel i) = h₁ i) ∧ (∀ j, f' (A.outLabel j) = h₂ j)} :=
  fun ⟨f, hfi, hfo⟩ ↦
    have hex (x : A.Vertex) : ∃ k : Fin (2 * t), concatTuple A.inLabel A.outLabel k = x := by
      rcases hA x with ⟨i, rfl⟩ | ⟨j, rfl⟩
      · exact ⟨joinFin t (.inl i), concatTuple_inl _ _ i⟩
      · exact ⟨joinFin t (.inr j), concatTuple_inr _ _ j⟩
    let idx (x : A.Vertex) : Fin (2 * t) := Classical.choose (hex x)
    have hidx (x : A.Vertex) : concatTuple A.inLabel A.outLabel (idx x) = x :=
      Classical.choose_spec (hex x)
    have hf_all (k : Fin (2 * t)) :
        f (concatTuple A.inLabel A.outLabel k) = concatTuple g₁ g₂ k := by
      rcases hk : (joinFin t).symm k with a | b <;>
        have hk' := (Equiv.symm_apply_eq (joinFin t)).mp hk
      · rw [hk', concatTuple_inl, concatTuple_inl]; exact hfi a
      · rw [hk', concatTuple_inr, concatTuple_inr]; exact hfo b
    have hf_idx (x : A.Vertex) : f x = concatTuple g₁ g₂ (idx x) := by
      rw [← hf_all (idx x), hidx x]
    have hk_eq (k : Fin (2 * t)) :
        concatTuple h₁ h₂ (idx (concatTuple A.inLabel A.outLabel k)) = concatTuple h₁ h₂ k :=
      ((hrel _ k).1).mp (by rw [← hf_idx, hf_all k])
    ⟨⟨fun x ↦ concatTuple h₁ h₂ (idx x), fun {x y} hxy ↦
      ((hrel (idx x) (idx y)).2).mp (by rw [← hf_idx x, ← hf_idx y]; exact f.map_adj hxy)⟩,
      fun i ↦ by simpa [concatTuple_inl] using hk_eq (joinFin t (.inl i)),
      fun j ↦ by simpa [concatTuple_inr] using hk_eq (joinFin t (.inr j))⟩

private lemma atomicHom_subsingleton {t : ℕ} {U : Type*} (K : SimpleGraph U)
    {A : BilabelledGraph t t} (hA : IsAtomic A) (u₁ u₂ : Fin t → U) :
    Subsingleton
      {f : A.graph.Hom K // (∀ i, f (A.inLabel i) = u₁ i) ∧ (∀ j, f (A.outLabel j) = u₂ j)} :=
  ⟨fun ⟨f₁, hi₁, ho₁⟩ ⟨f₂, hi₂, ho₂⟩ ↦ by
    ext x; rcases hA x with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · exact (hi₁ i).trans (hi₂ i).symm
    · exact (ho₁ j).trans (ho₂ j).symm⟩

/-- Two `2t`-tuples have the same atomic relation type iff all atomic homomorphism tensors agree on
them. -/
theorem sameRelType_iff_forall_isAtomic_homTensor_eq {t : ℕ} {V W : Type*}
    (G : SimpleGraph V) (H : SimpleGraph W) (g₁ g₂ : Fin t → V) (h₁ h₂ : Fin t → W) :
    SameRelType G H (concatTuple g₁ g₂) (concatTuple h₁ h₂) ↔
      ∀ A : BilabelledGraph t t, IsAtomic A → A.homTensor G g₁ g₂ = A.homTensor H h₁ h₂ := by
  classical
  refine ⟨fun hrel A hA ↦ ?_, fun hatom i j ↦ ?_⟩
  · have hrel' : SameRelType H G (concatTuple h₁ h₂) (concatTuple g₁ g₂) := fun i j ↦
      ⟨(hrel i j).1.symm, (hrel i j).2.symm⟩
    simp only [BilabelledGraph.homTensor_apply]; congr 1
    exact Nat.card_congr
      { toFun := atomicHomTransport hrel hA, invFun := atomicHomTransport hrel' hA
        left_inv := fun _ ↦ @Subsingleton.elim _ (atomicHom_subsingleton G hA g₁ g₂) _ _
        right_inv := fun _ ↦ @Subsingleton.elim _ (atomicHom_subsingleton H hA h₁ h₂) _ _ }
  · have hI := hatom (atomicI t i j) (isAtomic_atomicI t i j)
    have hA := hatom (atomicA t i j) (isAtomic_atomicA t i j)
    simp only [homTensor_atomicI, homTensor_atomicA] at hI hA
    constructor
    · by_cases hg : concatTuple g₁ g₂ i = concatTuple g₁ g₂ j <;>
        by_cases hh : concatTuple h₁ h₂ i = concatTuple h₁ h₂ j <;> simp_all
    · by_cases hg : G.Adj (concatTuple g₁ g₂ i) (concatTuple g₁ g₂ j) <;>
        by_cases hh : H.Adj (concatTuple h₁ h₂ i) (concatTuple h₁ h₂ j) <;> simp_all

/-- Level-$t$ $\mathcal{K}$-isomorphism map from `G` to `H`, characterized by complete
$\mathcal{K}$-preservation, atomic Schur intertwining, preservation of the all-ones matrix together
with its Hilbert--Schmidt adjoint, and $\mathfrak{S}_{2t}$-equivariance. -/
structure IsKIsomorphismMap (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (t : ℕ) {V W : Type u} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) : Prop where
  /-- $\Phi$ is completely $\mathcal{K}$-preserving. -/
  completely_kPreserving : CompletelyKPreserving K Φ
  /-- $\Phi$ intertwines Schur multiplication with atomic homomorphism tensors. -/
  atomic_hadamard : ∀ (A : BilabelledGraph t t), IsAtomic A →
    ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X
  /-- $\Phi(J) = J$ and $\Phi^*(J) = J$. -/
  allOnes_fixed : Φ (allOnes (Fin t → V)) = allOnes (Fin t → W) ∧
    hsAdjoint Φ (allOnes (Fin t → W)) = allOnes (Fin t → V)
  /-- $\Phi$ is $\mathfrak{S}_{2t}$-equivariant. -/
  perm_equivariant : ∀ (σ : Equiv.Perm (Fin (2 * t))) (X : Matrix (Fin t → V) (Fin t → V) ℂ),
    Φ (permActMatrix σ X) = permActMatrix σ (Φ X)

lemma isKIsomorphismMap_iff (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (t : ℕ) {V W : Type u} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    IsKIsomorphismMap K t G H Φ ↔ CompletelyKPreserving K Φ ∧
      (∀ (A : BilabelledGraph t t), IsAtomic A →
        ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X) ∧
      (Φ (allOnes (Fin t → V)) = allOnes (Fin t → W) ∧
        hsAdjoint Φ (allOnes (Fin t → W)) = allOnes (Fin t → V)) ∧
      (∀ (σ : Equiv.Perm (Fin (2 * t))) (X : Matrix (Fin t → V) (Fin t → V) ℂ),
        Φ (permActMatrix σ X) = permActMatrix σ (Φ X)) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

lemma map_atomic_of_hadamard_allOnes {t : ℕ} {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hatom : ∀ (A : BilabelledGraph t t), IsAtomic A →
      ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X)
    (hJ : Φ (allOnes (Fin t → V)) = allOnes (Fin t → W))
    {A : BilabelledGraph t t} (hA : IsAtomic A) : Φ (A.homTensor G) = A.homTensor H := by
  have h1 := hatom A hA (allOnes (Fin t → V)); rwa [hadamard_allOnes, hJ, hadamard_allOnes] at h1

lemma IsKIsomorphismMap.map_atomic {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) {A : BilabelledGraph t t} (hA : IsAtomic A) :
    Φ (A.homTensor G) = A.homTensor H :=
  map_atomic_of_hadamard_allOnes hΦ.atomic_hadamard hΦ.allOnes_fixed.1 hA

lemma isUnital_of_atomic_hadamard_allOnes {t : ℕ} {V W : Type*} [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hatom : ∀ (A : BilabelledGraph t t), IsAtomic A →
      ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X)
    (hJ : Φ (allOnes (Fin t → V)) = allOnes (Fin t → W)) : IsUnital Φ := by
  rw [isUnital_iff, ← homTensor_diagGraph (t := t) G, ← homTensor_diagGraph (t := t) H]
  exact map_atomic_of_hadamard_allOnes hatom hJ (isAtomic_diagGraph t)

lemma IsKIsomorphismMap.isUnital {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) : IsUnital Φ :=
  isUnital_of_atomic_hadamard_allOnes hΦ.atomic_hadamard hΦ.allOnes_fixed.1

lemma IsKIsomorphismMap.isSumPreserving {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) : IsSumPreserving Φ :=
  (hsAdjoint_allOnes_eq_iff_isSumPreserving Φ).mp hΦ.allOnes_fixed.2

lemma isTracePreserving_of_atomic_hadamard_allOnes {t : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hatom : ∀ (A : BilabelledGraph t t), IsAtomic A →
      ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X)
    (hJ : Φ (allOnes (Fin t → V)) = allOnes (Fin t → W) ∧
      hsAdjoint Φ (allOnes (Fin t → W)) = allOnes (Fin t → V)) : IsTracePreserving Φ := by
  let _ := Classical.decEq V; let _ := Classical.decEq W
  rw [isTracePreserving_iff_hsAdjoint_one]
  exact isUnital_of_atomic_hadamard_allOnes
    (fun A hA ↦ (linearMap_hadamard_iff_hsAdjoint Φ (A.homTensor G) (A.homTensor H)).mp
      (hatom A hA)) hJ.2

lemma IsKIsomorphismMap.isTracePreserving {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} {V W : Type u} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) : IsTracePreserving Φ :=
  isTracePreserving_of_atomic_hadamard_allOnes hΦ.atomic_hadamard hΦ.allOnes_fixed

private lemma sum_one_matrix (t : ℕ) (U : Type*) [Fintype U] [DecidableEq U] :
    (∑ u : Fin t → U, ∑ v : Fin t → U, (1 : Matrix (Fin t → U) (Fin t → U) ℂ) u v) =
      ((Fintype.card U : ℂ) ^ t) := by
  have h1 : (∑ u : Fin t → U, ∑ v : Fin t → U, (1 : Matrix (Fin t → U) (Fin t → U) ℂ) u v) =
      ∑ _ : Fin t → U, (1 : ℂ) :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [Fintype.sum_eq_single u fun v hv ↦ by simp [Matrix.one_apply_ne hv.symm]]; simp
  rw [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow]

/-- Any linear map satisfying atomic Schur intertwining and fixing the all-ones matrix together
with its Hilbert--Schmidt adjoint forces equal graph vertex counts for $t \ge 1$. -/
theorem card_eq_of_atomic_hadamard_allOnes {t : ℕ} (ht : 1 ≤ t) {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hatom : ∀ (A : BilabelledGraph t t), IsAtomic A →
      ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X)
    (hJ : Φ (allOnes (Fin t → V)) = allOnes (Fin t → W) ∧
      hsAdjoint Φ (allOnes (Fin t → W)) = allOnes (Fin t → V)) :
    Fintype.card V = Fintype.card W := by
  let _ := Classical.decEq V; let _ := Classical.decEq W
  have hunital : Φ 1 = 1 := isUnital_of_atomic_hadamard_allOnes hatom hJ.1
  have hsum := hsAdjoint_allOnes_eq_implies_sum_eq hJ.2 1
  rw [hunital, sum_one_matrix t W, sum_one_matrix t V] at hsum
  exact (Nat.pow_left_injective (by omega : t ≠ 0) (by exact_mod_cast hsum)).symm

/-- Any level-$t$ $\mathcal{K}$-isomorphism map for $t \ge 1$ forces equal vertex counts. -/
theorem isKIsomorphismMap_card_eq {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) : Fintype.card V = Fintype.card W :=
  card_eq_of_atomic_hadamard_allOnes ht hΦ.atomic_hadamard hΦ.allOnes_fixed

private lemma permActMatrix_single {t : ℕ} {V : Type*} [DecidableEq V]
    (σ : Equiv.Perm (Fin (2 * t))) (g₁ g₂ : Fin t → V) :
    permActMatrix σ (Matrix.single g₁ g₂ (1 : ℂ)) =
      Matrix.single (splitLeft (fun k ↦ concatTuple g₁ g₂ (σ k)))
        (splitRight (fun k ↦ concatTuple g₁ g₂ (σ k))) 1 := by
  ext x₁ x₂; simp only [permActMatrix_apply, Matrix.single_apply]
  have hiff :
      (g₁ = splitLeft (fun k ↦ concatTuple x₁ x₂ (σ⁻¹ k)) ∧
        g₂ = splitRight (fun k ↦ concatTuple x₁ x₂ (σ⁻¹ k))) ↔
      (splitLeft (fun k ↦ concatTuple g₁ g₂ (σ k)) = x₁ ∧
        splitRight (fun k ↦ concatTuple g₁ g₂ (σ k)) = x₂) := by
    constructor <;> rintro ⟨rfl, rfl⟩ <;> simp [concatTuple_split]
  by_cases h1 : g₁ = splitLeft (fun k ↦ concatTuple x₁ x₂ (σ⁻¹ k)) ∧
      g₂ = splitRight (fun k ↦ concatTuple x₁ x₂ (σ⁻¹ k))
  · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h1),
      ite_eq_left_iff.mpr fun hn ↦ False.elim (hn (hiff.mp h1))]
  · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 hp),
      ite_eq_right_iff.mpr fun hp ↦ False.elim (h1 (hiff.mpr hp))]

private lemma permActMatrix_sum {t : ℕ} {V ι : Type*} (s : Finset ι)
    (σ : Equiv.Perm (Fin (2 * t))) (f : ι → Matrix (Fin t → V) (Fin t → V) ℂ) :
    permActMatrix σ (∑ i ∈ s, f i) = ∑ i ∈ s, permActMatrix σ (f i) := by
  ext u v; simp [permActMatrix_apply, Matrix.sum_apply]

private lemma permActMatrix_smul {t : ℕ} {V : Type*} (σ : Equiv.Perm (Fin (2 * t)))
    (c : ℂ) (X : Matrix (Fin t → V) (Fin t → V) ℂ) :
    permActMatrix σ (c • X) = c • permActMatrix σ X := by ext u v; simp [permActMatrix_apply]

private def concatEquiv (t : ℕ) (α : Type*) :
    (Fin t → α) × (Fin t → α) ≃ (Fin (2 * t) → α) where
  toFun p := concatTuple p.1 p.2; invFun w := (splitLeft w, splitRight w)
  left_inv p := Prod.ext (splitLeft_concatTuple p.1 p.2) (splitRight_concatTuple p.1 p.2)
  right_inv := concatTuple_split

private lemma m2_iff_i3 {t : ℕ} {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    ((∀ g : Fin (2 * t) → V, (∑ h : Fin (2 * t) → W,
        choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, h k)))
          (splitRight (fun k ↦ (g k, h k)))) = 1) ∧
      (∀ h : Fin (2 * t) → W, (∑ g : Fin (2 * t) → V,
        choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, h k)))
          (splitRight (fun k ↦ (g k, h k)))) = 1)) ↔
    (Φ (allOnes (Fin t → V)) = allOnes (Fin t → W) ∧
      hsAdjoint Φ (allOnes (Fin t → W)) = allOnes (Fin t → V)) := by
  have hsumL (h₁ h₂ : Fin t → W) :
      (∑ g : Fin (2 * t) → V, choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, concatTuple h₁ h₂ k)))
          (splitRight (fun k ↦ (g k, concatTuple h₁ h₂ k)))) =
      Φ (allOnes (Fin t → V)) h₁ h₂ := by
    rw [apply_eq_sum_choiMatrix]; simp only [allOnes_apply, one_mul]
    rw [← Fintype.sum_prod_type
      (fun p : (Fin t → V) × (Fin t → V) ↦ choiMatrix Φ (p.1, h₁) (p.2, h₂))]
    refine Fintype.sum_equiv (concatEquiv t V).symm _ _ fun g ↦ ?_
    rw [choiToIsoMatrix_split, splitLeft_concatTuple, splitRight_concatTuple]; rfl
  have hsumR (g₁ g₂ : Fin t → V) :
      star (∑ h : Fin (2 * t) → W,
        choiToIsoMatrix Φ (splitLeft (fun k ↦ (concatTuple g₁ g₂ k, h k)))
          (splitRight (fun k ↦ (concatTuple g₁ g₂ k, h k)))) =
      hsAdjoint Φ (allOnes (Fin t → W)) g₁ g₂ := by
    rw [hsAdjoint_apply, star_sum]; simp only [allOnes_apply, mul_one]
    rw [← Fintype.sum_prod_type (fun p : (Fin t → W) × (Fin t → W) ↦
      star (Φ (Matrix.single g₁ g₂ 1) p.1 p.2))]
    refine Fintype.sum_equiv (concatEquiv t W).symm _ _ fun h ↦ ?_
    rw [choiToIsoMatrix_split, splitLeft_concatTuple, splitRight_concatTuple, choiMatrix_apply]
    rfl
  refine ⟨fun ⟨hr, hl⟩ ↦ ⟨by ext h₁ h₂; rw [← hsumL h₁ h₂]; exact hl _,
      by ext g₁ g₂; rw [← hsumR g₁ g₂, hr _, star_one]; rfl⟩,
    fun ⟨hJ, hJadj⟩ ↦ ⟨fun g ↦ ?_, fun h ↦ ?_⟩⟩
  · have hval := congrArg (fun M : Matrix (Fin t → V) (Fin t → V) ℂ ↦
        star (M (splitLeft g) (splitRight g))) hJadj
    rw [← hsumR (splitLeft g) (splitRight g), star_star] at hval
    simpa [concatTuple_split] using hval
  · have hval := congrArg (fun M : Matrix (Fin t → W) (Fin t → W) ℂ ↦
        M (splitLeft h) (splitRight h)) hJ
    rw [← hsumL (splitLeft h) (splitRight h)] at hval; simpa [concatTuple_split] using hval

private lemma m3_iff_i2 {t : ℕ} {V W : Type*} [Finite V] [Finite W] [DecidableEq V]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    (∀ (g : Fin (2 * t) → V) (h : Fin (2 * t) → W), ¬ SameRelType G H g h →
      choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, h k)))
        (splitRight (fun k ↦ (g k, h k))) = 0) ↔
    (∀ (A : BilabelledGraph t t), IsAtomic A →
      ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X) := by
  have hm3 : (∀ (g : Fin (2 * t) → V) (h : Fin (2 * t) → W), ¬ SameRelType G H g h →
        choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, h k)))
          (splitRight (fun k ↦ (g k, h k))) = 0) ↔
      (∀ (g₁ g₂ : Fin t → V) (h₁ h₂ : Fin t → W),
        ¬ SameRelType G H (concatTuple g₁ g₂) (concatTuple h₁ h₂) →
        choiMatrix Φ (g₁, h₁) (g₂, h₂) = 0) :=
    ⟨fun hm g₁ g₂ h₁ h₂ hrel ↦ by
        simpa only [choiToIsoMatrix_split, splitLeft_concatTuple, splitRight_concatTuple] using
          hm (concatTuple g₁ g₂) (concatTuple h₁ h₂) hrel,
      fun hm g h hrel ↦ by
        rw [choiToIsoMatrix_split]; exact hm (splitLeft g) (splitRight g) (splitLeft h)
          (splitRight h) (by simpa [concatTuple_split] using hrel)⟩
  have hi2 : (∀ (A : BilabelledGraph t t), IsAtomic A →
        ∀ X : Matrix (Fin t → V) (Fin t → V) ℂ, Φ (A.homTensor G ⊙ X) = A.homTensor H ⊙ Φ X) ↔
      (∀ (g₁ g₂ : Fin t → V) (h₁ h₂ : Fin t → W),
        ¬ SameRelType G H (concatTuple g₁ g₂) (concatTuple h₁ h₂) →
        choiMatrix Φ (g₁, h₁) (g₂, h₂) = 0) := by
    simp_rw [linearMap_hadamard_eq_iff, sameRelType_iff_forall_isAtomic_homTensor_eq, not_forall]
    exact ⟨fun hm g₁ g₂ h₁ h₂ ⟨A, hA, hne⟩ ↦ hm A hA g₁ g₂ h₁ h₂ (Ne.symm hne),
      fun hm A hA g₁ g₂ h₁ h₂ hne ↦ hm g₁ g₂ h₁ h₂ ⟨A, hA, hne.symm⟩⟩
  exact hm3.trans hi2.symm

private lemma m4_iff_i4 {t : ℕ} {V W : Type*} [Finite V] [DecidableEq V]
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    (∀ (σ : Equiv.Perm (Fin (2 * t))) (g : Fin (2 * t) → V) (h : Fin (2 * t) → W),
      choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, h k))) (splitRight (fun k ↦ (g k, h k))) =
        choiToIsoMatrix Φ (splitLeft (fun k ↦ (g (σ k), h (σ k))))
          (splitRight (fun k ↦ (g (σ k), h (σ k))))) ↔
    (∀ (σ : Equiv.Perm (Fin (2 * t))) (X : Matrix (Fin t → V) (Fin t → V) ℂ),
      Φ (permActMatrix σ X) = permActMatrix σ (Φ X)) := by
  let _ := Fintype.ofFinite V; refine ⟨fun hm4 σ X ↦ ?_, fun hi4 σ g h ↦ ?_⟩
  · conv_lhs => rw [matrix_eq_sum_single X]
    conv_rhs => rw [matrix_eq_sum_single X]
    simp only [permActMatrix_sum, permActMatrix_smul, map_sum, map_smul]
    refine Finset.sum_congr rfl fun g₁ _ ↦ Finset.sum_congr rfl fun g₂ _ ↦
      congrArg (X g₁ g₂ • ·) ?_
    rw [permActMatrix_single]; ext h₁ h₂
    have heq := hm4 σ (concatTuple g₁ g₂) (fun k ↦ concatTuple h₁ h₂ (σ⁻¹ k))
    rw [choiToIsoMatrix_split, choiToIsoMatrix_split, splitLeft_concatTuple,
      splitRight_concatTuple, (by ext k; simp : (fun k ↦ concatTuple h₁ h₂ (σ⁻¹ (σ k))) =
      concatTuple h₁ h₂), splitLeft_concatTuple, splitRight_concatTuple] at heq
    simpa [permActMatrix_apply, choiMatrix_apply] using heq.symm
  · rw [choiToIsoMatrix_split, choiToIsoMatrix_split, choiMatrix_apply, choiMatrix_apply]
    have hX := congrArg (fun M : Matrix (Fin t → W) (Fin t → W) ℂ ↦
        M (splitLeft (fun k ↦ h (σ k))) (splitRight (fun k ↦ h (σ k))))
      (hi4 σ (Matrix.single (splitLeft g) (splitRight g) 1))
    rw [permActMatrix_single, concatTuple_split] at hX
    rw [hX, permActMatrix_apply, concatTuple_split,
      (by ext k; simp : (fun k ↦ h (σ (σ⁻¹ k))) = h)]

private lemma choiToIsoMatrix_mem_K_iff {t : ℕ} {V W : Type u} [Fintype V] [Fintype W]
    [DecidableEq V] {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M))
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    K (choiToIsoMatrix Φ) ↔ K (choiMatrix Φ) := by
  rcases hK with hK | hK
  · rw [hK, hK, isSPlus_iff, isSPlus_iff, choiToIsoMatrix_def, Matrix.posSemidef_submatrix_equiv]
  · rw [hK, hK, choiToIsoMatrix_def, isDNN_submatrix_equiv]

private lemma isKIsomorphismMap_to_hsAdjoint {t : ℕ} {V W : Type u} [Fintype V] [Fintype W]
    {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M))
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) : IsKIsomorphismMap K t H G (hsAdjoint Φ) := by
  let _ := Classical.decEq V; let _ := Classical.decEq W; refine ⟨?_, ?_, ?_, ?_⟩
  · have hC : K (choiMatrix Φ) :=
      ((completely_kPreserving_tfae K hK Φ).out 3 2).mp hΦ.completely_kPreserving
    have hCadj : K (choiMatrix (hsAdjoint Φ)) := by
      rcases hK with hK | hK
      · rwa [hK, choiMatrix_hsAdjoint_isSPlus_iff, ← hK]
      · rwa [hK, choiMatrix_hsAdjoint_isDNN_iff, ← hK]
    exact ((completely_kPreserving_tfae K hK (hsAdjoint Φ)).out 2 3).mp hCadj
  · exact fun A hA ↦ (linearMap_hadamard_iff_hsAdjoint Φ (A.homTensor G) (A.homTensor H)).mp
      (hΦ.atomic_hadamard A hA)
  · rw [hsAdjoint_hsAdjoint]; exact ⟨hΦ.allOnes_fixed.2, hΦ.allOnes_fixed.1⟩
  · rw [← m4_iff_i4]; have hm4 := (m4_iff_i4 Φ).mpr hΦ.perm_equivariant
    intro σ h g; rw [choiToIsoMatrix_split, choiToIsoMatrix_split, choiMatrix_hsAdjoint,
      choiMatrix_hsAdjoint]; exact congrArg star (hm4 σ g h)

/-- Equivalence between $\Phi$ being a level-$t$ $\mathcal{K}$-isomorphism map from $G$ to $H$ and
$\Phi^*$ being one from $H$ to $G$. -/
theorem isKIsomorphismMap_iff_hsAdjoint (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M))
    (t : ℕ) {V W : Type u} [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    IsKIsomorphismMap K t G H Φ ↔ IsKIsomorphismMap K t H G (hsAdjoint Φ) :=
  ⟨isKIsomorphismMap_to_hsAdjoint hK, fun h ↦ by
    simpa [hsAdjoint_hsAdjoint] using isKIsomorphismMap_to_hsAdjoint hK h⟩

private lemma diagExcept_mul_eq_sum_update {t : ℕ} {W : Type*} [Fintype W]
    (H : SimpleGraph W) (k : Fin t) (M : Matrix (Fin t → W) (Fin t → W) ℂ) (h₁ h₂ : Fin t → W) :
    ((diagExcept t k).homTensor H * M) h₁ h₂ = ∑ w : W, M (Function.update h₁ k w) h₂ := by
  let _ := Classical.decEq W; rw [Matrix.mul_apply]
  simp only [homTensor_diagExcept, ite_mul, one_mul, zero_mul, ← Finset.sum_filter]
  refine Finset.sum_bij (fun z _ ↦ z k) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro z₁ hz₁ z₂ hz₂ hkz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    ext j; exact if hjk : j = k then hjk ▸ hkz else (hz₁ j hjk).symm.trans (hz₂ j hjk)
  · intro w _; exact ⟨Function.update h₁ k w, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun j hjk ↦ by simp [Function.update, hjk]⟩, by simp⟩
  · intro z hz; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    congr 1; ext j; by_cases hjk : j = k <;> simp [Function.update, hjk, fun h ↦ (hz j h).symm]

private lemma diagExcept_mul_single {t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : Fin t) (g₁ g₂ : Fin t → V) :
    (diagExcept t k).homTensor G * Matrix.single g₁ g₂ (1 : ℂ) =
      ∑ v : V, Matrix.single (Function.update g₁ k v) g₂ 1 := by
  ext u₁ u₂; rw [diagExcept_mul_eq_sum_update, Matrix.sum_apply]; simp only [Matrix.single_apply]
  by_cases hcond : (∀ j : Fin t, j ≠ k → u₁ j = g₁ j) ∧ g₂ = u₂
  · have hup : Function.update u₁ k (g₁ k) = g₁ :=
      funext fun j ↦ by by_cases hj : j = k <;> simp [Function.update, hj, hcond.1 j]
    have hup' : Function.update g₁ k (u₁ k) = u₁ :=
      funext fun j ↦ by by_cases hj : j = k <;> simp [Function.update, hj, hcond.1 j]
    rw [Fintype.sum_eq_single (g₁ k) fun v hv ↦ ite_eq_right_iff.mpr fun ⟨heq, _⟩ ↦
        False.elim (hv (by simpa using (congrFun heq k).symm)),
      Fintype.sum_eq_single (u₁ k) fun v hv ↦ ite_eq_right_iff.mpr fun ⟨heq, _⟩ ↦
        False.elim (hv (by simpa using congrFun heq k))]
    simp [hup, hup', hcond.2]
  · rw [Fintype.sum_eq_zero _ fun v ↦ ite_eq_right_iff.mpr fun ⟨hup, rfl⟩ ↦
        False.elim (hcond ⟨fun j hj ↦ by simpa [Function.update, hj] using (congrFun hup j).symm,
          rfl⟩),
      Fintype.sum_eq_zero _ fun v ↦ ite_eq_right_iff.mpr fun ⟨hup, rfl⟩ ↦
        False.elim (hcond ⟨fun j hj ↦ by simpa [Function.update, hj] using (congrFun hup j).symm,
          rfl⟩)]

private lemma splitLeft_update_inl {t : ℕ} {U : Type*} (k₀ : Fin t) (f : Fin (2 * t) → U)
    (v : U) :
    splitLeft (Function.update f (joinFin t (.inl k₀)) v) = Function.update (splitLeft f) k₀ v :=
  funext fun j ↦ by
    change Function.update f _ v _ = Function.update (splitLeft f) k₀ v j
    by_cases hjk : j = k₀
    · subst hjk; rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne (fun h ↦ hjk (Sum.inl.inj ((joinFin t).injective h))),
        Function.update_of_ne hjk]; rfl

private lemma splitRight_update_inl {t : ℕ} {U : Type*} (k₀ : Fin t) (f : Fin (2 * t) → U)
    (v : U) : splitRight (Function.update f (joinFin t (.inl k₀)) v) = splitRight f :=
  funext fun j ↦ Function.update_of_ne (fun h ↦ by cases ((joinFin t).injective h)) _ _

private lemma swap_update_apply {t : ℕ} {U : Type*} (i₀ i : Fin (2 * t))
    (f : Fin (2 * t) → U) (x : U) (k : Fin (2 * t)) :
    Function.update (fun r ↦ f (Equiv.swap i₀ i r)) i₀ x (Equiv.swap i₀ i k) =
      Function.update f i x k := by
  by_cases hk : k = i; · subst hk; simp
  · have hsk : Equiv.swap i₀ i k ≠ i₀ :=
      fun hc ↦ hk ((Equiv.swap i₀ i).injective (by simpa using hc))
    simp [Function.update, hk, hsk]

private lemma marginal_of_isKIsomorphismMap {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] {K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop}
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M))
    {G : SimpleGraph V} {H : SimpleGraph W}
    {Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ}
    (hΦ : IsKIsomorphismMap K t G H Φ) :
    ∀ (i : Fin (2 * t)) (g : Fin (2 * t) → V) (h : Fin (2 * t) → W),
      (∑ v : V, choiToIsoMatrix Φ (splitLeft (fun k ↦ (Function.update g i v k, h k)))
        (splitRight (fun k ↦ (Function.update g i v k, h k)))) =
      (∑ w : W, choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, Function.update h i w k)))
        (splitRight (fun k ↦ (g k, Function.update h i w k)))) := by
  let _ := Classical.decEq W
  let k₀ : Fin t := ⟨0, ht⟩; let i₀ : Fin (2 * t) := joinFin t (.inl k₀)
  have hcp_sPlus : CompletelyKPreserving (fun {_} _ ↦ IsSPlus) Φ := by
    rcases hK with hK | hK
    · exact (CompletelyKPreserving.congr_K hK).mp hΦ.completely_kPreserving
    · exact ((completely_sPlus_preserving_tfae Φ).out 2 3).mp
        (isDNN_iff.mp (((completely_dnn_preserving_tfae Φ).out 3 2).mp
          ((CompletelyKPreserving.congr_K hK).mp hΦ.completely_kPreserving))).1
  have hm1_base (g : Fin (2 * t) → V) (h : Fin (2 * t) → W) :
      (∑ v : V, choiToIsoMatrix Φ (splitLeft (fun k ↦ (Function.update g i₀ v k, h k)))
        (splitRight (fun k ↦ (Function.update g i₀ v k, h k)))) =
      (∑ w : W, choiToIsoMatrix Φ (splitLeft (fun k ↦ (g k, Function.update h i₀ w k)))
        (splitRight (fun k ↦ (g k, Function.update h i₀ w k)))) := by
    let X₀ := (diagExcept t k₀).homTensor G; let Y₀ := (diagExcept t k₀).homTensor H
    have hΦX₀ : Φ X₀ = Y₀ := hΦ.map_atomic (isAtomic_diagExcept t k₀)
    have hadjY₀ : hsAdjoint Φ Y₀ = X₀ :=
      (isKIsomorphismMap_to_hsAdjoint hK hΦ).map_atomic (isAtomic_diagExcept t k₀)
    have hval := congrArg (fun M : Matrix (Fin t → W) (Fin t → W) ℂ ↦
        M (splitLeft h) (splitRight h))
      (mul_eq_of_cp_tp_unital_adjoint_hetero Φ hcp_sPlus hΦ.isTracePreserving
        hΦ.isUnital hΦX₀ hadjY₀ (Matrix.single (splitLeft g) (splitRight g) 1)).1
    rw [diagExcept_mul_single, map_sum, Matrix.sum_apply, hΦX₀,
      diagExcept_mul_eq_sum_update] at hval
    dsimp only [i₀]
    simpa only [choiToIsoMatrix_split, choiMatrix_apply, splitLeft_update_inl,
      splitRight_update_inl] using hval
  intro i g h; let σ : Equiv.Perm (Fin (2 * t)) := Equiv.swap i₀ i
  have hm4 := (m4_iff_i4 Φ).mpr hΦ.perm_equivariant
  refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans
    ((hm1_base (fun r ↦ g (σ r)) (fun r ↦ h (σ r))).trans (Finset.sum_congr rfl fun w _ ↦ ?_))
  · have hfun : (fun k ↦ (Function.update (fun r ↦ g (σ r)) i₀ v (σ k), h (σ (σ k)))) =
        fun k ↦ (Function.update g i v k, h k) :=
      funext fun k ↦ Prod.ext (swap_update_apply i₀ i g v k) (by simp [σ])
    simpa [hfun] using (hm4 σ (Function.update (fun r ↦ g (σ r)) i₀ v) (fun r ↦ h (σ r))).symm
  · have hfun : (fun k ↦ (g (σ (σ k)), Function.update (fun r ↦ h (σ r)) i₀ w (σ k))) =
        fun k ↦ (g k, Function.update h i w k) :=
      funext fun k ↦ Prod.ext (by simp [σ]) (swap_update_apply i₀ i h w k)
    simpa [hfun] using hm4 σ (fun r ↦ g (σ r)) (Function.update (fun r ↦ h (σ r)) i₀ w)

/-- Characterization of level-$t$ $\mathcal{K}$-isomorphism maps
($\mathcal{K} \in \{\mathcal{S}_+, \mathcal{DNN}\}$, $t \ge 1$) in terms of their Choi matrix and
Hilbert--Schmidt adjoint. -/
theorem isKIsomorphismMap_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u} [Fintype V] [Fintype W]
    [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M))
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    List.TFAE [
      ∃ M : KIsomorphismMatrix K t G H, M.mat = choiToIsoMatrix Φ,
      IsKIsomorphismMap K t G H Φ,
      IsKIsomorphismMap K t H G (hsAdjoint Φ)] := by
  tfae_have 1 → 2 := fun ⟨M, hM⟩ ↦ by
    refine ⟨((completely_kPreserving_tfae K hK Φ).out 2 3).mp
      ((choiToIsoMatrix_mem_K_iff hK Φ).mp (hM ▸ M.mem_K)),
      (m3_iff_i2 G H Φ).mp fun g h hrel ↦ by rw [← hM]; exact M.support_rel g h hrel,
      (m2_iff_i3 Φ).mp ⟨fun g ↦ by rw [← hM]; exact M.sum_right_eq_one g,
        fun h ↦ by rw [← hM]; exact M.sum_left_eq_one h⟩,
      (m4_iff_i4 Φ).mp fun σ g h ↦ by rw [← hM]; exact M.perm_symm σ g h⟩
  tfae_have 2 → 1 := fun hΦ ↦ by
    have hKchoi : K (choiToIsoMatrix Φ) := (choiToIsoMatrix_mem_K_iff hK Φ).mpr
      (((completely_kPreserving_tfae K hK Φ).out 3 2).mp hΦ.completely_kPreserving)
    have hm2 := (m2_iff_i3 Φ).mpr hΦ.allOnes_fixed
    exact ⟨⟨choiToIsoMatrix Φ, hKchoi, marginal_of_isKIsomorphismMap ht hK hΦ,
      hm2.1, hm2.2, (m3_iff_i2 G H Φ).mpr hΦ.atomic_hadamard,
      (m4_iff_i4 Φ).mpr hΦ.perm_equivariant⟩, rfl⟩
  tfae_have 2 ↔ 3 := isKIsomorphismMap_iff_hsAdjoint K hK t G H Φ; tfae_finish

/-- Characterization of level-$t$ $\mathcal{S}_+$-isomorphism maps ($t \ge 1$) via Choi matrices
and Hilbert--Schmidt adjoints. -/
theorem isKIsomorphismMap_sPlus_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    List.TFAE [
      ∃ M : KIsomorphismMatrix (fun {_} _ ↦ IsSPlus) t G H, M.mat = choiToIsoMatrix Φ,
      IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ,
      IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t H G (hsAdjoint Φ)] :=
  isKIsomorphismMap_tfae ht G H (fun {_} _ ↦ IsSPlus) (Or.inl fun _ ↦ Iff.rfl) Φ

/-- Characterization of level-$t$ $\mathcal{DNN}$-isomorphism maps ($t \ge 1$) via Choi matrices
and Hilbert--Schmidt adjoints. -/
theorem isKIsomorphismMap_dnn_tfae {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    List.TFAE [
      ∃ M : KIsomorphismMatrix (fun {_} _ ↦ IsDNN) t G H, M.mat = choiToIsoMatrix Φ,
      IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ,
      IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t H G (hsAdjoint Φ)] :=
  isKIsomorphismMap_tfae ht G H (fun {_} _ ↦ IsDNN) (Or.inr fun _ ↦ Iff.rfl) Φ

lemma isKIsomorphismMap_iff_choi_sPlus {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ ↔
      ∃ M : KIsomorphismMatrix (fun {_} _ ↦ IsSPlus) t G H, M.mat = choiToIsoMatrix Φ :=
  (isKIsomorphismMap_sPlus_tfae ht G H Φ).out 2 1

lemma isKIsomorphismMap_iff_choi_dnn {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] [DecidableEq V] (G : SimpleGraph V) (H : SimpleGraph W)
    (Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ) :
    IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ ↔
      ∃ M : KIsomorphismMatrix (fun {_} _ ↦ IsDNN) t G H, M.mat = choiToIsoMatrix Φ :=
  (isKIsomorphismMap_dnn_tfae ht G H Φ).out 2 1

/-- Existence of a level-$t$ $\mathcal{K}$-isomorphism map is equivalent to
$G \cong_\mathcal{K}^t H$ for $\mathcal{K} \in \{\mathcal{S}_+, \mathcal{DNN}\}$ and $t \ge 1$. -/
theorem exists_isKIsomorphismMap_iff_kIsomorphic {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (K : ∀ {ι : Type u}, [Fintype ι] → Matrix ι ι ℂ → Prop)
    (hK : (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsSPlus M) ∨
      (∀ {ι : Type u} [Fintype ι] (M : Matrix ι ι ℂ), K M ↔ IsDNN M)) :
    (∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap K t G H Φ) ↔ KIsomorphic K t G H := by
  let _ := Classical.decEq V
  have hKeq : KIsomorphic K t G H ↔ Nonempty (KIsomorphismMatrix K t G H) := by
    simp only [kIsomorphic_def]; congr!
  rw [hKeq]; constructor
  · rintro ⟨Φ, hΦ⟩
    obtain ⟨M, _⟩ := ((isKIsomorphismMap_tfae ht G H K hK Φ).out 2 1).mp hΦ; exact ⟨M⟩
  · rintro ⟨M⟩
    let Φ := choiFromMatrix (M.mat.submatrix (prodPiEquiv t V W) (prodPiEquiv t V W))
    have hchoi : choiToIsoMatrix Φ = M.mat := by
      rw [choiToIsoMatrix_def, choiMatrix_choiFromMatrix]; ext x y; simp
    have h12 := (isKIsomorphismMap_tfae ht G H K hK Φ).out 1 2
    exact ⟨Φ, h12.mp ⟨M, hchoi.symm⟩⟩

/-- Existence of a level-$t$ $\mathcal{S}_+$-isomorphism map is equivalent to
$G \cong_{\mathcal{S}_+}^t H$ for $t \ge 1$. -/
theorem exists_isKIsomorphismMap_sPlus_iff_kIsomorphic {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsSPlus) t G H Φ) ↔
      KIsomorphic (fun {_} _ ↦ IsSPlus) t G H :=
  exists_isKIsomorphismMap_iff_kIsomorphic ht G H _ (Or.inl fun _ ↦ Iff.rfl)

/-- Existence of a level-$t$ $\mathcal{DNN}$-isomorphism map is equivalent to
$G \cong_{\mathcal{DNN}}^t H$ for $t \ge 1$. -/
theorem exists_isKIsomorphismMap_dnn_iff_kIsomorphic {t : ℕ} (ht : 1 ≤ t) {V W : Type u}
    [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (∃ Φ : Matrix (Fin t → V) (Fin t → V) ℂ →ₗ[ℂ] Matrix (Fin t → W) (Fin t → W) ℂ,
        IsKIsomorphismMap (fun {_} _ ↦ IsDNN) t G H Φ) ↔
      KIsomorphic (fun {_} _ ↦ IsDNN) t G H :=
  exists_isKIsomorphismMap_iff_kIsomorphic ht G H _ (Or.inr fun _ ↦ Iff.rfl)

end IsomorphismMapsAndTheorem47

end Papers.arxiv_2302_10538
