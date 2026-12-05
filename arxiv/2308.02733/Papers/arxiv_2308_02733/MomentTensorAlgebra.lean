module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. W. Burby, "Variable-moment fluid
   closures with Hamiltonian structure", arXiv:2308.02733 (v1),
   https://arxiv.org/abs/2308.02733. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic

/-!
# Variable-Moment Fluid Closures: Symmetric Tensor Fields and Binomial Moment Transformation

This module formalizes the symmetric tensor algebra of fluid moments and comoments and the
invertible upper-triangular binomial transformation between centered and raw fluid moments from
J. W. Burby, *"Variable-moment fluid closures with Hamiltonian structure"* (`arXiv:2308.02733v1`).
All theorems are proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2308.02733».TensorArray`, `Papers.«arxiv-2308.02733».TensorField`,
  `Papers.«arxiv-2308.02733».IsSymmetricTensor`,
  `Papers.«arxiv-2308.02733».symmetrizeTensor`, `Papers.«arxiv-2308.02733».symmTensorProd`:
  degree-$k$ tensor arrays and fields on configuration space $Q = \mathbb{R}^N$, index permutation
  symmetry, the index symmetrization projection, and the symmetrized tensor product $\odot$.
* `Papers.«arxiv-2308.02733».FluidMoment`, `Papers.«arxiv-2308.02733».FluidComoment`,
  `Papers.«arxiv-2308.02733».FluidMomentVec`, `Papers.«arxiv-2308.02733».FluidComomentVec`:
  symmetric covariant fluid moments $\mathcal{M}_n^{m_0}$ and symmetric contravariant fluid
  comoments $\mathcal{C}_n^{m_0}$, together with their duality pairing integrand.
* `Papers.«arxiv-2308.02733».binomialRawMoment`,
  `Papers.«arxiv-2308.02733».binomialCenteredMoment`,
  `Papers.«arxiv-2308.02733».binomialCenteredMoment_binomialRawMoment`,
  `Papers.«arxiv-2308.02733».binomialRawMoment_binomialCenteredMoment`:
  the degree-$k$ binomial transformation between centered moments $\bm{\mu}$ and raw moments
  $\bm{M}$ and its exact two-sided inversion on symmetric tensors of arbitrary truncation order.
* `Papers.«arxiv-2308.02733».thirdMomentClosureCentered_eq_raw`:
  explicit equivalence between the centered and non-centered formulas for the degree-3 fluid moment
  closure $\mathcal{T}$ when $m_0 = 2$.

## Source correspondence

* Section 1, lines 55–65: Fluid moment definition $M_{i_1 \dots i_k}$.
* Section 4, lines 340–371, 457: Spaces of fluid moments $\mathcal{M}_n^{m_0}$ and comoments
  $\mathcal{C}_n^{m_0}$, duality pairing, and dyad symmetrization $A_s = A + A^T$.
* Section 5, lines 579–594: Low-order centered/non-centered moment relations and degree-3 closure
  $\mathcal{T}$.
* Section 6, lines 655–662: General degree-$k$ binomial transformation
  Eq. `\eqref{binomial_formula}`.
-/

@[expose] public section

namespace Papers.arxiv_2308_02733

/-! ### Symmetric Tensor Fields, Fluid Moments, Comoments, and Symmetrized Product -/

/-- A degree-$k$ tensor array over $\mathbb{R}^N$, assigning a real component to each multi-index
$i : \mathrm{Fin}\,k \to \mathrm{Fin}\,N$. -/
abbrev TensorArray (N k : ℕ) : Type := (Fin k → Fin N) → ℝ

/-- A degree-$k$ tensor field on configuration space $Q = \mathbb{R}^N$. -/
abbrev TensorField (N k : ℕ) : Type := (Fin k → Fin N) → (Fin N → ℝ) → ℝ

/-- A scalar field on configuration space $Q = \mathbb{R}^N$. -/
abbrev ScalarField (N : ℕ) : Type := (Fin N → ℝ) → ℝ

/-- A rank-1 vector field on configuration space $Q = \mathbb{R}^N$. -/
abbrev VecField (N : ℕ) : Type := Fin N → (Fin N → ℝ) → ℝ

/-- A rank-2 matrix / dyad field on configuration space $Q = \mathbb{R}^N$. -/
abbrev MatField (N : ℕ) : Type := Fin N → Fin N → (Fin N → ℝ) → ℝ

/-- A rank-3 tensor field on configuration space $Q = \mathbb{R}^N$. -/
abbrev Rank3Field (N : ℕ) : Type := Fin N → Fin N → Fin N → (Fin N → ℝ) → ℝ

/-- A degree-$k$ tensor $T$ is symmetric if it is invariant under all index permutations
$\sigma \in S_k$. -/
def IsSymmetricTensor {N k : ℕ} {α : Type*} (T : (Fin k → Fin N) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin N), T (idx ∘ σ) = T idx

@[simp, grind =]
theorem isSymmetricTensor_iff {N k : ℕ} {α : Type*} (T : (Fin k → Fin N) → α) :
    IsSymmetricTensor T ↔
      ∀ (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin N), T (idx ∘ σ) = T idx := by
  rfl

theorem IsSymmetricTensor.apply {N k : ℕ} {α : Type*} {T : (Fin k → Fin N) → α}
    (hT : IsSymmetricTensor T) (σ : Equiv.Perm (Fin k)) (idx : Fin k → Fin N) :
    T (idx ∘ σ) = T idx :=
  hT σ idx

theorem isSymmetricTensor_zero {N k : ℕ} :
    IsSymmetricTensor (0 : (Fin k → Fin N) → ℝ) := by
  intro _ _
  rfl

theorem IsSymmetricTensor.add {N k : ℕ} {A B : (Fin k → Fin N) → ℝ}
    (hA : IsSymmetricTensor A) (hB : IsSymmetricTensor B) :
    IsSymmetricTensor (A + B) := by
  intro σ idx
  change A (idx ∘ σ) + B (idx ∘ σ) = A idx + B idx
  rw [hA σ idx, hB σ idx]

theorem IsSymmetricTensor.sub {N k : ℕ} {A B : (Fin k → Fin N) → ℝ}
    (hA : IsSymmetricTensor A) (hB : IsSymmetricTensor B) :
    IsSymmetricTensor (A - B) := by
  intro σ idx
  change A (idx ∘ σ) - B (idx ∘ σ) = A idx - B idx
  rw [hA σ idx, hB σ idx]

theorem IsSymmetricTensor.smul {N k : ℕ} (c : ℝ) {A : (Fin k → Fin N) → ℝ}
    (hA : IsSymmetricTensor A) :
    IsSymmetricTensor (c • A) := by
  intro σ idx
  change c * A (idx ∘ σ) = c * A idx
  rw [hA σ idx]

/-- Index symmetrization operator averaging a degree-$k$ tensor array over all $k!$ index
permutations in `Equiv.Perm (Fin k)`. -/
noncomputable def symmetrizeTensor {N k : ℕ}
    (T : (Fin k → Fin N) → ℝ) : (Fin k → Fin N) → ℝ :=
  fun idx ↦ ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ)

/-- Pointwise index symmetrization operator on degree-$k$ tensor fields on $Q = \mathbb{R}^N$. -/
noncomputable def symmetrizeTensorField {N k : ℕ}
    (T : TensorField N k) : TensorField N k :=
  fun idx q ↦ ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ) q

@[simp, grind =]
theorem symmetrizeTensor_apply {N k : ℕ} (T : (Fin k → Fin N) → ℝ) (idx : Fin k → Fin N) :
    symmetrizeTensor T idx =
      ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ) := by
  rfl

@[simp, grind =]
theorem symmetrizeTensorField_apply {N k : ℕ} (T : TensorField N k)
    (idx : Fin k → Fin N) (q : Fin N → ℝ) :
    symmetrizeTensorField T idx q =
      ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k), T (idx ∘ σ) q := by
  rfl

theorem symmetrizeTensorField_eq_pointwise {N k : ℕ} (T : TensorField N k)
    (idx : Fin k → Fin N) (q : Fin N → ℝ) :
    symmetrizeTensorField T idx q = symmetrizeTensor (fun i ↦ T i q) idx := by
  rfl

/-- The index symmetrization of any degree-$k$ tensor array is symmetric. -/
theorem isSymmetricTensor_symmetrizeTensor {N k : ℕ} (T : (Fin k → Fin N) → ℝ) :
    IsSymmetricTensor (symmetrizeTensor T) := by
  intro τ idx
  simp only [symmetrizeTensor_apply]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft τ)
    (fun σ ↦ T ((idx ∘ τ) ∘ σ)) (fun σ ↦ T (idx ∘ σ)) (fun _ ↦ rfl)

/-- The index symmetrization of any degree-$k$ tensor field is symmetric. -/
theorem isSymmetricTensor_symmetrizeTensorField {N k : ℕ} (T : TensorField N k) :
    IsSymmetricTensor (symmetrizeTensorField T) := by
  intro τ idx
  funext q
  exact isSymmetricTensor_symmetrizeTensor (fun i ↦ T i q) τ idx

/-- Symmetrizing an already symmetric tensor array returns the tensor unchanged. -/
theorem symmetrizeTensor_eq_self {N k : ℕ} {T : (Fin k → Fin N) → ℝ}
    (hT : IsSymmetricTensor T) :
    symmetrizeTensor T = T := by
  funext idx
  simp only [symmetrizeTensor_apply, hT.apply, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Symmetrizing an already symmetric tensor field returns the field unchanged. -/
theorem symmetrizeTensorField_eq_self {N k : ℕ} {T : TensorField N k}
    (hT : IsSymmetricTensor T) :
    symmetrizeTensorField T = T := by
  funext idx q
  have hTq : IsSymmetricTensor (fun i ↦ T i q) := fun σ i ↦ congrFun (hT σ i) q
  exact congrFun (symmetrizeTensor_eq_self hTq) idx

/-- Index symmetrization is idempotent. -/
@[simp]
theorem symmetrizeTensor_idem {N k : ℕ} (T : (Fin k → Fin N) → ℝ) :
    symmetrizeTensor (symmetrizeTensor T) = symmetrizeTensor T :=
  symmetrizeTensor_eq_self (isSymmetricTensor_symmetrizeTensor T)

/-- A degree-$k$ fluid moment $M^k \in \mathcal{M}_k^k$ is a symmetric covariant degree-$k$ tensor
field on configuration space $Q = \mathbb{R}^N$. -/
structure FluidMoment (N k : ℕ) where
  /-- Component tensor field $M_{i_1 \dots i_k}(q)$. -/
  val : TensorField N k
  /-- Symmetry under all permutations of the $k$ indices. -/
  isSymmetric : IsSymmetricTensor val

/-- A degree-$k$ fluid comoment $C^k \in \mathcal{C}_k^k$ is a symmetric contravariant degree-$k$
tensor field on configuration space $Q = \mathbb{R}^N$. -/
structure FluidComoment (N k : ℕ) where
  /-- Component tensor field $C^{i_1 \dots i_k}(q)$. -/
  val : TensorField N k
  /-- Symmetry under all permutations of the $k$ indices. -/
  isSymmetric : IsSymmetricTensor val

/-- A fluid moment vector $\bm{M} = (M^n, \dots, M^{m_0}) \in \mathcal{M}_n^{m_0}$ containing
fluid moments of each degree $k \in [n, m_0]$. -/
def FluidMomentVec (N n m₀ : ℕ) : Type :=
  ∀ k : Finset.Icc n m₀, FluidMoment N k.1

/-- A fluid comoment vector $\bm{C} = (C^n, \dots, C^{m_0}) \in \mathcal{C}_n^{m_0}$ containing
fluid comoments of each degree $k \in [n, m_0]$. -/
def FluidComomentVec (N n m₀ : ℕ) : Type :=
  ∀ k : Finset.Icc n m₀, FluidComoment N k.1

/-- Pointwise full index contraction $M_{i_1 \dots i_k}(q) C^{i_1 \dots i_k}(q)$ between a
degree-$k$ moment tensor field and a degree-$k$ comoment tensor field at $q \in Q$. -/
def tensorContraction {N k : ℕ} (M C : TensorField N k) (q : Fin N → ℝ) : ℝ :=
  ∑ idx : Fin k → Fin N, M idx q * C idx q

/-- Pointwise duality pairing integrand $\sum_{k=n}^{m_0} M_{i_1 \dots i_k}(q) C^{i_1 \dots i_k}(q)$
between $\bm{M} \in \mathcal{M}_n^{m_0}$ and $\bm{C} \in \mathcal{C}_n^{m_0}$. -/
def momentComomentPairingIntegrand {N n m₀ : ℕ}
    (M : FluidMomentVec N n m₀) (C : FluidComomentVec N n m₀) (q : Fin N → ℝ) : ℝ :=
  ∑ k : Finset.Icc n m₀, tensorContraction (M k).val (C k).val q

/-- First $k_1$ indices of a multi-index of length $k_1 + k_2$. -/
def splitIdxLeft {N k₁ k₂ : ℕ} (idx : Fin (k₁ + k₂) → Fin N) : Fin k₁ → Fin N :=
  fun i ↦ idx (Fin.castAdd k₂ i)

@[simp]
theorem splitIdxLeft_apply {N k₁ k₂ : ℕ} (idx : Fin (k₁ + k₂) → Fin N) (i : Fin k₁) :
    splitIdxLeft idx i = idx (Fin.castAdd k₂ i) := rfl

/-- Last $k_2$ indices of a multi-index of length $k_1 + k_2$. -/
def splitIdxRight {N k₁ k₂ : ℕ} (idx : Fin (k₁ + k₂) → Fin N) : Fin k₂ → Fin N :=
  fun j ↦ idx (Fin.natAdd k₁ j)

@[simp]
theorem splitIdxRight_apply {N k₁ k₂ : ℕ} (idx : Fin (k₁ + k₂) → Fin N) (j : Fin k₂) :
    splitIdxRight idx j = idx (Fin.natAdd k₁ j) := rfl

/-- Unsymmetrized tensor product $A \otimes B$ of a degree-$k_1$ tensor array and a degree-$k_2$
tensor array. -/
def rawTensorProd {N k₁ k₂ : ℕ}
    (A : (Fin k₁ → Fin N) → ℝ) (B : (Fin k₂ → Fin N) → ℝ) :
    (Fin (k₁ + k₂) → Fin N) → ℝ :=
  fun idx ↦ A (splitIdxLeft idx) * B (splitIdxRight idx)

/-- Unsymmetrized tensor product $A \otimes B$ of a degree-$k_1$ tensor field and a degree-$k_2$
tensor field. -/
def rawTensorFieldProd {N k₁ k₂ : ℕ}
    (A : TensorField N k₁) (B : TensorField N k₂) : TensorField N (k₁ + k₂) :=
  fun idx q ↦ A (splitIdxLeft idx) q * B (splitIdxRight idx) q

/-- Symmetrized tensor product $A \odot B$ of a degree-$k_1$ tensor array and a degree-$k_2$
tensor array, defined by symmetrizing $A \otimes B$ over `Equiv.Perm (Fin (k₁ + k₂))`. -/
noncomputable def symmTensorProd {N k₁ k₂ : ℕ}
    (A : (Fin k₁ → Fin N) → ℝ) (B : (Fin k₂ → Fin N) → ℝ) :
    (Fin (k₁ + k₂) → Fin N) → ℝ :=
  symmetrizeTensor (rawTensorProd A B)

/-- Symmetrized tensor product $A \odot B$ of a degree-$k_1$ tensor field and a degree-$k_2$
tensor field on configuration space $Q = \mathbb{R}^N$. -/
noncomputable def symmTensorFieldProd {N k₁ k₂ : ℕ}
    (A : TensorField N k₁) (B : TensorField N k₂) : TensorField N (k₁ + k₂) :=
  symmetrizeTensorField (rawTensorFieldProd A B)

theorem isSymmetricTensor_symmTensorProd {N k₁ k₂ : ℕ}
    (A : (Fin k₁ → Fin N) → ℝ) (B : (Fin k₂ → Fin N) → ℝ) :
    IsSymmetricTensor (symmTensorProd A B) :=
  isSymmetricTensor_symmetrizeTensor (rawTensorProd A B)

theorem isSymmetricTensor_symmTensorFieldProd {N k₁ k₂ : ℕ}
    (A : TensorField N k₁) (B : TensorField N k₂) :
    IsSymmetricTensor (symmTensorFieldProd A B) :=
  isSymmetricTensor_symmetrizeTensorField (rawTensorFieldProd A B)

/-- Symmetry predicate $S_{ij}(q) = S_{ji}(q)$ for a rank-2 matrix field on $Q = \mathbb{R}^N$. -/
def IsSymmetricMat {N : ℕ} (S : MatField N) : Prop :=
  ∀ i j q, S i j q = S j i q

/-- Dyad sum symmetrization $A_s = A + A^T$ of a rank-2 matrix field. -/
def dyadSymm {N : ℕ} (A : MatField N) : MatField N :=
  fun i j q ↦ A i j q + A j i q

@[simp, grind =]
theorem dyadSymm_apply {N : ℕ} (A : MatField N) (i j : Fin N) (q : Fin N → ℝ) :
    dyadSymm A i j q = A i j q + A j i q := by
  rfl

theorem isSymmetricMat_dyadSymm {N : ℕ} (A : MatField N) :
    IsSymmetricMat (dyadSymm A) := by
  intro i j q
  simp only [dyadSymm_apply, add_comm]

/-- Rank-3 symmetrized product $(\bm{v} \odot \mathbb{S})_{i_1 i_2 i_3} =
\frac{1}{3}(v_{i_1} S_{i_2 i_3} + v_{i_2} S_{i_1 i_3} + v_{i_3} S_{i_1 i_2})$ of a vector field
$\bm{v}$ and a symmetric matrix field $\mathbb{S}$. -/
noncomputable def vecMatSymmProd {N : ℕ} (v : VecField N) (S : MatField N) : Rank3Field N :=
  fun i₁ i₂ i₃ q ↦
    (1 / 3 : ℝ) * (v i₁ q * S i₂ i₃ q + v i₂ q * S i₁ i₃ q + v i₃ q * S i₁ i₂ q)

/-- Rank-3 symmetrized product $(\bm{v}\bm{v} \odot \bm{P})_{i_1 i_2 i_3} =
\frac{1}{3}(v_{i_1} v_{i_2} P_{i_3} + v_{i_1} v_{i_3} P_{i_2} + v_{i_2} v_{i_3} P_{i_1})$. -/
noncomputable def vecVecVecSymmProd {N : ℕ} (v P : VecField N) : Rank3Field N :=
  fun i₁ i₂ i₃ q ↦
    (1 / 3 : ℝ) *
      (v i₁ q * v i₂ q * P i₃ q + v i₁ q * v i₃ q * P i₂ q + v i₂ q * v i₃ q * P i₁ q)

/-- Rank-3 triple tensor power $(\bm{v}\bm{v}\bm{v})_{i_1 i_2 i_3} = v_{i_1} v_{i_2} v_{i_3}$. -/
def vecCubeProd {N : ℕ} (v : VecField N) : Rank3Field N :=
  fun i₁ i₂ i₃ q ↦ v i₁ q * v i₂ q * v i₃ q

/-- View a rank-1 vector field as a degree-1 `TensorField N 1`. -/
def vecToTensorField {N : ℕ} (v : VecField N) : TensorField N 1 :=
  fun idx q ↦ v (idx 0) q

/-- View a rank-2 matrix field as a degree-2 `TensorField N 2`. -/
def matToTensorField {N : ℕ} (S : MatField N) : TensorField N 2 :=
  fun idx q ↦ S (idx 0) (idx 1) q

private theorem sum_perm_fin_three (f : Equiv.Perm (Fin 3) → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), f σ) =
      ∑ p : Fin 3, ∑ q : Fin 2,
        f (Equiv.Perm.decomposeFin.symm (p, Equiv.Perm.decomposeFin.symm (q, 1))) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  exact Fintype.sum_unique _

private theorem sum_perm_fin_three_apply (g : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    (∑ σ : Equiv.Perm (Fin 3), g (σ 0) (σ 1) (σ 2)) =
      g 0 1 2 + g 0 2 1 + (g 1 0 2 + g 1 2 0) + (g 2 1 0 + g 2 0 1) := by
  rw [sum_perm_fin_three, Fin.sum_univ_three]
  simp only [Fin.sum_univ_two]
  congr

/-- For any symmetric rank-2 field $\mathbb{S}$, the permutation-averaged product
$\bm{v} \odot \mathbb{S}$ satisfies
$3 (\bm{v} \odot \mathbb{S})_{i_1 i_2 i_3} =
v_{i_1} S_{i_2 i_3} + v_{i_2} S_{i_1 i_3} + v_{i_3} S_{i_1 i_2}$. -/
theorem three_mul_symmTensorFieldProd_vec_mat {N : ℕ} (v : VecField N) (S : MatField N)
    (hS : IsSymmetricMat S) (i₁ i₂ i₃ : Fin N) (q : Fin N → ℝ) :
    3 * symmTensorFieldProd (vecToTensorField v) (matToTensorField S) ![i₁, i₂, i₃] q =
      v i₁ q * S i₂ i₃ q + v i₂ q * S i₁ i₃ q + v i₃ q * S i₁ i₂ q := by
  simp only [symmTensorFieldProd, symmetrizeTensorField_apply, rawTensorFieldProd,
    vecToTensorField, matToTensorField, splitIdxLeft, splitIdxRight, Function.comp_apply]
  change 3 * (((Nat.factorial 3 : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin 3),
    v (![i₁, i₂, i₃] (σ 0)) q * S (![i₁, i₂, i₃] (σ 1)) (![i₁, i₂, i₃] (σ 2)) q) = _
  rw [sum_perm_fin_three_apply
    (fun a b c ↦ v (![i₁, i₂, i₃] a) q * S (![i₁, i₂, i₃] b) (![i₁, i₂, i₃] c) q)]
  have hfac : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac]
  dsimp
  rw [hS i₃ i₂ q, hS i₃ i₁ q, hS i₂ i₁ q]
  ring

/-- The permutation-averaged degree-3 product `symmTensorFieldProd` of a vector field $\bm{v}$ and
a symmetric matrix field $\mathbb{S}$ coincides with `vecMatSymmProd v S`. -/
theorem symmTensorFieldProd_vec_mat_eq_vecMatSymmProd {N : ℕ} (v : VecField N) (S : MatField N)
    (hS : IsSymmetricMat S) (i₁ i₂ i₃ : Fin N) (q : Fin N → ℝ) :
    symmTensorFieldProd (vecToTensorField v) (matToTensorField S) ![i₁, i₂, i₃] q =
      vecMatSymmProd v S i₁ i₂ i₃ q := by
  have h3 := three_mul_symmTensorFieldProd_vec_mat v S hS i₁ i₂ i₃ q
  unfold vecMatSymmProd
  linarith

/-! ### Binomial Transformation Between Centered and Raw Moments -/

/-- The $\ell$-th tensor power $u^\ell$ of a vector $u \in \mathbb{R}^N$, with components
$(u^\ell)_{i_1 \dots i_\ell} = \prod_{r=1}^\ell u_{i_r}$. -/
def vecTensorPower {N : ℕ} (u : Fin N → ℝ) (ℓ : ℕ) : (Fin ℓ → Fin N) → ℝ :=
  fun idx ↦ ∏ r : Fin ℓ, u (idx r)

@[simp, grind =]
theorem vecTensorPower_apply {N : ℕ} (u : Fin N → ℝ) (ℓ : ℕ) (idx : Fin ℓ → Fin N) :
    vecTensorPower u ℓ idx = ∏ r : Fin ℓ, u (idx r) := by
  rfl

theorem isSymmetricTensor_vecTensorPower {N : ℕ} (u : Fin N → ℝ) (ℓ : ℕ) :
    IsSymmetricTensor (vecTensorPower u ℓ) := by
  intro σ idx
  simp only [vecTensorPower_apply, Function.comp_apply]
  exact Equiv.prod_comp σ (fun r ↦ u (idx r))

/-- The degree-$k$ symmetrized tensor product $(u^\ell \odot T)_{i_1 \dots i_k}$ of the $\ell$-th
tensor power of $u \in \mathbb{R}^N$ with a degree-$(k - \ell)$ tensor $T$. -/
noncomputable def symmVecPowerProd {N : ℕ} (u : Fin N → ℝ) (k ℓ : ℕ)
    (T : (Fin (k - ℓ) → Fin N) → ℝ) : (Fin k → Fin N) → ℝ :=
  if hℓ : ℓ ≤ k then
    fun idx ↦
      ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ i)))) *
          T (fun j : Fin (k - ℓ) ↦
            idx (σ (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j))))
  else 0

theorem symmVecPowerProd_of_le {N : ℕ} (u : Fin N → ℝ) {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (T : (Fin (k - ℓ) → Fin N) → ℝ) (idx : Fin k → Fin N) :
    symmVecPowerProd u k ℓ T idx =
      ((k.factorial : ℝ)⁻¹) * ∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin ℓ, u (idx (σ (Fin.castLE hℓ i)))) *
          T (fun j : Fin (k - ℓ) ↦
            idx (σ (Fin.cast (Nat.add_sub_of_le hℓ) (Fin.natAdd ℓ j)))) := by
  simp only [symmVecPowerProd, hℓ, ↓reduceDIte]

/-- `symmVecPowerProd u k ℓ T` agrees with the permutation-averaged `symmTensorProd` of
`vecTensorPower u ℓ` and `T` cast along `ℓ + (k - ℓ) = k`. -/
theorem symmVecPowerProd_eq_symmTensorProd {N : ℕ} (u : Fin N → ℝ) {k ℓ : ℕ} (hℓ : ℓ ≤ k)
    (T : (Fin (k - ℓ) → Fin N) → ℝ) (idx : Fin k → Fin N) :
    symmVecPowerProd u k ℓ T idx =
      symmTensorProd (vecTensorPower u ℓ) T (idx ∘ Fin.cast (Nat.add_sub_of_le hℓ)) := by
  rw [symmVecPowerProd_of_le u hℓ T idx]
  simp only [symmTensorProd, symmetrizeTensor_apply, rawTensorProd, vecTensorPower_apply,
    splitIdxLeft, Function.comp_apply]
  have hcast : ℓ + (k - ℓ) = k := Nat.add_sub_of_le hℓ
  have hfac : ((ℓ + (k - ℓ)).factorial : ℝ) = (k.factorial : ℝ) := by rw [hcast]
  rw [hfac]
  congr 1
  let e : Fin (ℓ + (k - ℓ)) ≃ Fin k := (Fin.castOrderIso hcast).toEquiv
  refine Fintype.sum_equiv (Equiv.permCongr e).symm _ _ fun σ ↦ ?_
  rfl

theorem isSymmetricTensor_symmVecPowerProd {N : ℕ} (u : Fin N → ℝ) (k ℓ : ℕ)
    (T : (Fin (k - ℓ) → Fin N) → ℝ) :
    IsSymmetricTensor (symmVecPowerProd u k ℓ T) := by
  by_cases hℓ : ℓ ≤ k
  · intro τ idx
    simp only [symmVecPowerProd_of_le u hℓ]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ ↦ rfl)
  · intro τ idx
    simp only [symmVecPowerProd, hℓ, ↓reduceDIte, Pi.zero_apply]

private theorem apply_mu_cast {N : ℕ} (μ : ∀ m, (Fin m → Fin N) → ℝ)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (f : Fin m₂ → Fin N) :
    μ m₁ (fun j ↦ f (Fin.cast h j)) = μ m₂ f := by
  subst h
  rfl

@[simp]
theorem symmVecPowerProd_zero_left {N k : ℕ} (u : Fin N → ℝ) (T : (Fin k → Fin N) → ℝ) :
    symmVecPowerProd u k 0 T = symmetrizeTensor T := by
  funext idx
  rw [symmVecPowerProd_of_le u (Nat.zero_le k) T idx]
  simp only [symmetrizeTensor_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  congr 1
  funext j
  congr 1
  ext
  simp

theorem symmVecPowerProd_zero {N : ℕ} (u : Fin N → ℝ) (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) :
    symmVecPowerProd u k 0 (μ (k - 0)) = symmetrizeTensor (μ k) := by
  funext idx
  rw [symmVecPowerProd_of_le u (Nat.zero_le k) (μ (k - 0)) idx]
  simp only [symmetrizeTensor_apply, Finset.univ_eq_empty, Finset.prod_empty, one_mul]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [← apply_mu_cast μ (Nat.sub_zero k) (idx ∘ σ)]
  congr 1
  funext j
  congr 1
  ext
  simp

/-- Parameterized degree-$k$ binomial shift operator:
$\mathcal{B}_{c, u}(\mu)^k = \sum_{\ell=0}^k c^\ell \binom{k}{\ell} u^\ell \odot \mu^{k-\ell}$. -/
noncomputable def binomialShiftMoment {N : ℕ} (c : ℝ) (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) : (Fin k → Fin N) → ℝ :=
  fun idx ↦
    ∑ ℓ ∈ Finset.range (k + 1),
      c ^ ℓ * (Nat.choose k ℓ : ℝ) * symmVecPowerProd u k ℓ (μ (k - ℓ)) idx

/-- General degree-$k$ binomial transformation from centered moments $\mu^0, \dots, \mu^k$ and
shift vector $u = \nabla\psi$ to raw moments $M^k$:
$M^k = \sum_{\ell=0}^k (-1)^\ell \binom{k}{\ell} u^\ell \odot \mu^{k-\ell}$. -/
noncomputable def binomialRawMoment {N : ℕ} (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) : (Fin k → Fin N) → ℝ :=
  fun idx ↦
    ∑ ℓ ∈ Finset.range (k + 1),
      (-1 : ℝ) ^ ℓ * (Nat.choose k ℓ : ℝ) * symmVecPowerProd u k ℓ (μ (k - ℓ)) idx

/-- Inverse degree-$k$ binomial transformation from raw moments $M^0, \dots, M^k$ and shift
vector $u = \nabla\psi$ to centered moments $\mu^k$:
$\mu^k = \sum_{\ell=0}^k \binom{k}{\ell} u^\ell \odot M^{k-\ell}$. -/
noncomputable def binomialCenteredMoment {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) : (Fin k → Fin N) → ℝ :=
  fun idx ↦
    ∑ ℓ ∈ Finset.range (k + 1),
      (Nat.choose k ℓ : ℝ) * symmVecPowerProd u k ℓ (M (k - ℓ)) idx

theorem binomialRawMoment_eq_shift {N : ℕ} (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) :
    binomialRawMoment u μ = binomialShiftMoment (-1) u μ := by
  rfl

theorem binomialCenteredMoment_eq_shift {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) :
    binomialCenteredMoment u M = binomialShiftMoment 1 u M := by
  funext k idx
  simp only [binomialCenteredMoment, binomialShiftMoment, one_pow, one_mul]

theorem isSymmetricTensor_binomialShiftMoment {N : ℕ} (c : ℝ) (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) :
    IsSymmetricTensor (binomialShiftMoment c u μ k) := by
  intro σ idx
  simp only [binomialShiftMoment]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [isSymmetricTensor_symmVecPowerProd u k ℓ (μ (k - ℓ)) σ idx]

theorem isSymmetricTensor_binomialRawMoment {N : ℕ} (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) :
    IsSymmetricTensor (binomialRawMoment u μ k) :=
  isSymmetricTensor_binomialShiftMoment (-1) u μ k

theorem isSymmetricTensor_binomialCenteredMoment {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) :
    IsSymmetricTensor (binomialCenteredMoment u M k) := by
  rw [binomialCenteredMoment_eq_shift]
  exact isSymmetricTensor_binomialShiftMoment 1 u M k

@[simp]
theorem binomialShiftMoment_zero_scalar {N : ℕ} (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) :
    binomialShiftMoment 0 u μ k = symmetrizeTensor (μ k) := by
  funext idx
  simp only [binomialShiftMoment]
  rw [Finset.sum_range_succ']
  simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, Finset.sum_const_zero, zero_add,
    pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, symmVecPowerProd_zero]

private def liftRightPermFin {k a : ℕ} (ha : a ≤ k) (τ : Equiv.Perm (Fin (k - a))) :
    Equiv.Perm (Fin k) :=
  let e : Fin a ⊕ Fin (k - a) ≃ Fin k :=
    finSumFinEquiv.trans (Fin.castOrderIso (Nat.add_sub_of_le ha)).toEquiv
  e.symm.trans ((Equiv.refl (Fin a)).sumCongr τ) |>.trans e

private theorem liftRightPermFin_castLE {k a : ℕ} (ha : a ≤ k) (τ : Equiv.Perm (Fin (k - a)))
    (i : Fin a) :
    liftRightPermFin ha τ (Fin.castLE ha i) = Fin.castLE ha i := by
  have hcast : Fin.castLE ha i = Fin.cast (Nat.add_sub_of_le ha) (Fin.castAdd (k - a) i) := rfl
  rw [hcast]
  simp [liftRightPermFin]

private theorem liftRightPermFin_natAdd {k a : ℕ} (ha : a ≤ k) (τ : Equiv.Perm (Fin (k - a)))
    (j : Fin (k - a)) :
    liftRightPermFin ha τ (Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a j)) =
      Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a (τ j)) := by
  simp [liftRightPermFin]

/-- Composition of `symmVecPowerProd`: shifting by $u^a$ after shifting by $u^b$ is shifting by
$u^{a+b}$. -/
theorem symmVecPowerProd_comp {N : ℕ} (u : Fin N → ℝ) (μ : ∀ m, (Fin m → Fin N) → ℝ)
    {k a b : ℕ} (ha : a ≤ k) (hb : b ≤ k - a) (idx : Fin k → Fin N) :
    symmVecPowerProd u k a (symmVecPowerProd u (k - a) b (μ (k - a - b))) idx =
      symmVecPowerProd u k (a + b) (μ (k - (a + b))) idx := by
  have hab : a + b ≤ k := by omega
  rw [symmVecPowerProd_of_le u ha, symmVecPowerProd_of_le u hab]
  simp only [symmVecPowerProd_of_le u hb]
  have h_inner (τ : Equiv.Perm (Fin (k - a))) :
      (∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin a, u (idx (σ (Fin.castLE ha i)))) *
          ((∏ i : Fin b,
              u (idx (σ (Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a (τ (Fin.castLE hb i))))))) *
            μ (k - a - b) (fun j ↦
              idx (σ (Fin.cast (Nat.add_sub_of_le ha)
                (Fin.natAdd a (τ (Fin.cast (Nat.add_sub_of_le hb) (Fin.natAdd b j))))))))) =
      ∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin (a + b), u (idx (σ (Fin.castLE hab i)))) *
          μ (k - (a + b)) (fun j ↦
            idx (σ (Fin.cast (Nat.add_sub_of_le hab) (Fin.natAdd (a + b) j)))) := by
    refine Fintype.sum_equiv (Equiv.mulRight (liftRightPermFin ha τ)) _ _ fun σ ↦ ?_
    have h1 : (∏ i : Fin a, u (idx (σ (Fin.castLE ha i)))) =
        ∏ i : Fin a, u (idx ((σ * liftRightPermFin ha τ) (Fin.castLE ha i))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change _ = u (idx (σ (liftRightPermFin ha τ (Fin.castLE ha i))))
      rw [liftRightPermFin_castLE]
    have h2 : (∏ i : Fin b,
          u (idx (σ (Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a (τ (Fin.castLE hb i))))))) =
        ∏ i : Fin b,
          u (idx ((σ * liftRightPermFin ha τ) (Fin.castLE hab (Fin.natAdd a i)))) := by
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      change _ = u (idx (σ (liftRightPermFin ha τ (Fin.castLE hab (Fin.natAdd a i)))))
      have h_idx : Fin.castLE hab (Fin.natAdd a i) =
          Fin.cast (Nat.add_sub_of_le ha) (Fin.natAdd a (Fin.castLE hb i)) := by
        ext
        simp
      rw [h_idx, liftRightPermFin_natAdd]
    have h3 : μ (k - a - b) (fun j ↦
          idx (σ (Fin.cast (Nat.add_sub_of_le ha)
            (Fin.natAdd a (τ (Fin.cast (Nat.add_sub_of_le hb) (Fin.natAdd b j))))))) =
        μ (k - (a + b)) (fun j ↦
          idx ((σ * liftRightPermFin ha τ)
            (Fin.cast (Nat.add_sub_of_le hab) (Fin.natAdd (a + b) j)))) := by
      rw [← apply_mu_cast μ (Nat.sub_sub k a b)]
      congr 1
      funext j
      change _ = idx (σ (liftRightPermFin ha τ
        (Fin.cast (Nat.add_sub_of_le hab) (Fin.natAdd (a + b) (Fin.cast (Nat.sub_sub k a b) j)))))
      have h_idx :
          Fin.cast (Nat.add_sub_of_le hab) (Fin.natAdd (a + b) (Fin.cast (Nat.sub_sub k a b) j)) =
            Fin.cast (Nat.add_sub_of_le ha)
              (Fin.natAdd a (Fin.cast (Nat.add_sub_of_le hb) (Fin.natAdd b j))) := by
        ext
        simp [Nat.add_assoc]
      rw [h_idx, liftRightPermFin_natAdd]
    rw [h1, h2, h3, ← mul_assoc]
    congr 1
    rw [Fin.prod_univ_add]
    rfl
  calc
    (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
        (∏ i : Fin a, u (idx (σ (Fin.castLE ha i)))) *
          (((k - a).factorial : ℝ)⁻¹ * ∑ τ : Equiv.Perm (Fin (k - a)),
            (∏ i : Fin b,
              u (idx (σ (Fin.cast (Nat.add_sub_of_le ha)
                (Fin.natAdd a (τ (Fin.castLE hb i))))))) *
            μ (k - a - b) (fun j ↦
              idx (σ (Fin.cast (Nat.add_sub_of_le ha)
                (Fin.natAdd a (τ (Fin.cast (Nat.add_sub_of_le hb) (Fin.natAdd b j))))))))
      = (k.factorial : ℝ)⁻¹ * (((k - a).factorial : ℝ)⁻¹ *
          ∑ τ : Equiv.Perm (Fin (k - a)), ∑ σ : Equiv.Perm (Fin k),
            (∏ i : Fin a, u (idx (σ (Fin.castLE ha i)))) *
              ((∏ i : Fin b,
                u (idx (σ (Fin.cast (Nat.add_sub_of_le ha)
                  (Fin.natAdd a (τ (Fin.castLE hb i))))))) *
              μ (k - a - b) (fun j ↦
                idx (σ (Fin.cast (Nat.add_sub_of_le ha)
                  (Fin.natAdd a (τ (Fin.cast (Nat.add_sub_of_le hb) (Fin.natAdd b j))))))))) := by
        congr 1
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ ↦ ?_
        ring
    _ = (k.factorial : ℝ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
          (∏ i : Fin (a + b), u (idx (σ (Fin.castLE hab i)))) *
            μ (k - (a + b)) (fun j ↦
              idx (σ (Fin.cast (Nat.add_sub_of_le hab) (Fin.natAdd (a + b) j)))) := by
        rw [Finset.sum_congr rfl fun τ _ ↦ h_inner τ]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        have hfac : ((k - a).factorial : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - a))
        rw [← mul_assoc ((k - a).factorial : ℝ)⁻¹, inv_mul_cancel₀ hfac, one_mul]

private theorem sum_triangle_reindex (G : ℕ → ℕ → ℝ) (k : ℕ) :
    (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k - a + 1), G a b) =
      ∑ r ∈ Finset.range (k + 1), ∑ a ∈ Finset.range (r + 1), G a (r - a) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.sub_self, Finset.sum_range_one]
    have h_split :
        (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1 - a + 1), G a b) =
          (∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k - a + 1), G a b) +
            ∑ a ∈ Finset.range (k + 1), G a (k + 1 - a) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hsub : k + 1 - a = k - a + 1 := Nat.succ_sub ha'
      rw [hsub, Finset.sum_range_succ]
    rw [h_split, ih, add_assoc]
    rw [Finset.sum_range_succ (fun r ↦ ∑ a ∈ Finset.range (r + 1), G a (r - a)) (k + 1)]
    congr 1
    rw [Finset.sum_range_succ (fun a ↦ G a (k + 1 - a)) (k + 1), Nat.sub_self]

private theorem binomial_double_sum_identity (c₁ c₂ : ℝ) (F : ℕ → ℝ) (k : ℕ) :
    (∑ a ∈ Finset.range (k + 1),
      ∑ b ∈ Finset.range (k - a + 1),
        c₁ ^ a * (Nat.choose k a : ℝ) * (c₂ ^ b * (Nat.choose (k - a) b : ℝ) * F (a + b))) =
      ∑ r ∈ Finset.range (k + 1), (c₁ + c₂) ^ r * (Nat.choose k r : ℝ) * F r := by
  rw [sum_triangle_reindex]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  rw [add_pow]
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hadd : a + (r - a) = r := Nat.add_sub_of_le har
  have hchoose : Nat.choose k r * Nat.choose r a = Nat.choose k a * Nat.choose (k - a) (r - a) :=
    Nat.choose_mul har
  have hchoose_real :
      (Nat.choose k r : ℝ) * (Nat.choose r a : ℝ) =
        (Nat.choose k a : ℝ) * (Nat.choose (k - a) (r - a) : ℝ) := by
    exact_mod_cast hchoose
  rw [hadd]
  linear_combination F r * c₁ ^ a * c₂ ^ (r - a) * hchoose_real.symm

/-- Master composition law for `binomialShiftMoment`:
$\mathcal{B}_{c_1, u}(\mathcal{B}_{c_2, u}(\mu))^k = \mathcal{B}_{c_1 + c_2, u}(\mu)^k$. -/
theorem binomialShiftMoment_comp {N : ℕ} (c₁ c₂ : ℝ) (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) :
    binomialShiftMoment c₁ u (binomialShiftMoment c₂ u μ) k =
      binomialShiftMoment (c₁ + c₂) u μ k := by
  funext idx
  change (∑ a ∈ Finset.range (k + 1),
      c₁ ^ a * (Nat.choose k a : ℝ) *
        symmVecPowerProd u k a (binomialShiftMoment c₂ u μ (k - a)) idx) =
    ∑ r ∈ Finset.range (k + 1),
      (c₁ + c₂) ^ r * (Nat.choose k r : ℝ) * symmVecPowerProd u k r (μ (k - r)) idx
  have h_expand (a : ℕ) (ha : a ∈ Finset.range (k + 1)) :
      c₁ ^ a * (Nat.choose k a : ℝ) *
        symmVecPowerProd u k a (binomialShiftMoment c₂ u μ (k - a)) idx =
      ∑ b ∈ Finset.range (k - a + 1),
        c₁ ^ a * (Nat.choose k a : ℝ) *
          (c₂ ^ b * (Nat.choose (k - a) b : ℝ) *
            symmVecPowerProd u k (a + b) (μ (k - (a + b))) idx) := by
    have ha' : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have h_lin :
        symmVecPowerProd u k a (binomialShiftMoment c₂ u μ (k - a)) idx =
        ∑ b ∈ Finset.range (k - a + 1),
          c₂ ^ b * (Nat.choose (k - a) b : ℝ) *
            symmVecPowerProd u k a (symmVecPowerProd u (k - a) b (μ (k - a - b))) idx := by
      rw [symmVecPowerProd_of_le u ha']
      simp only [binomialShiftMoment, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [symmVecPowerProd_of_le u ha', Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rw [h_lin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb ↦ ?_
    have hb' : b ≤ k - a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    rw [symmVecPowerProd_comp u μ ha' hb' idx]
  refine (Finset.sum_congr rfl h_expand).trans ?_
  exact binomial_double_sum_identity c₁ c₂
    (fun r ↦ symmVecPowerProd u k r (μ (k - r)) idx) k

/-- Exact left-inversion theorem: applying `binomialCenteredMoment` to `binomialRawMoment`
recovers any family of symmetric centered moments $\mu^k$. -/
theorem binomialCenteredMoment_binomialRawMoment {N : ℕ} (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) (hμ : IsSymmetricTensor (μ k)) :
    binomialCenteredMoment u (binomialRawMoment u μ) k = μ k := by
  rw [binomialCenteredMoment_eq_shift, binomialRawMoment_eq_shift,
    binomialShiftMoment_comp, add_neg_cancel, binomialShiftMoment_zero_scalar,
    symmetrizeTensor_eq_self hμ]

/-- Exact right-inversion theorem: applying `binomialRawMoment` to `binomialCenteredMoment`
recovers any family of symmetric raw moments $M^k$. -/
theorem binomialRawMoment_binomialCenteredMoment {N : ℕ} (u : Fin N → ℝ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (k : ℕ) (hM : IsSymmetricTensor (M k)) :
    binomialRawMoment u (binomialCenteredMoment u M) k = M k := by
  rw [binomialRawMoment_eq_shift, binomialCenteredMoment_eq_shift,
    binomialShiftMoment_comp, neg_add_cancel, binomialShiftMoment_zero_scalar,
    symmetrizeTensor_eq_self hM]

/-- For every truncation order $m_0$ and target symmetric raw moments $M$, setting
$\mu = \mathrm{binomialCenteredMoment}\;u\;M$ reproduces all moments $M^k$ ($k \le m_0$) via
Eq. `\eqref{binomial_formula}`, confirming that the ansatz `\eqref{f_ansatz_basic}` can reproduce
the first $m_0$ moments of any distribution. -/
theorem exists_centeredMoments_reproducing_rawMoments {N : ℕ} (u : Fin N → ℝ) (m₀ : ℕ)
    (M : ∀ m, (Fin m → Fin N) → ℝ) (hM : ∀ k ≤ m₀, IsSymmetricTensor (M k)) :
    ∃ μ : ∀ m, (Fin m → Fin N) → ℝ,
      (∀ k ≤ m₀, IsSymmetricTensor (μ k)) ∧
      (∀ k ≤ m₀, binomialRawMoment u μ k = M k) := by
  refine ⟨binomialCenteredMoment u M,
    fun k _ ↦ isSymmetricTensor_binomialCenteredMoment u M k,
    fun k hk ↦ binomialRawMoment_binomialCenteredMoment u M k (hM k hk)⟩

/-- Explicit degree-$0$ raw moment identity $M^0 = \mu^0$. -/
@[simp]
theorem binomialRawMoment_zero {N : ℕ} (u : Fin N → ℝ)
    (μ : ∀ m, (Fin m → Fin N) → ℝ) (idx : Fin 0 → Fin N) :
    binomialRawMoment u μ 0 idx = μ 0 idx := by
  have hsymm : IsSymmetricTensor (μ 0) := by
    intro σ i
    congr 1
    funext x
    exact Fin.elim0 x
  rw [binomialRawMoment_eq_shift]
  change (∑ ℓ ∈ Finset.range 1,
    (-1 : ℝ) ^ ℓ * (Nat.choose 0 ℓ : ℝ) * symmVecPowerProd u 0 ℓ (μ (0 - ℓ)) idx) = μ 0 idx
  rw [Finset.sum_range_one]
  simp only [pow_zero, Nat.choose_self, Nat.cast_one, one_mul, symmVecPowerProd_zero]
  exact congrFun (symmetrizeTensor_eq_self hsymm) idx

/-- Explicit degree-$1$ raw moment formula
$\bm{P} = \bm{P}_0 - n \nabla\psi = \bm{P}_0 + m n \bm{v}$ when $\bm{v} = -m^{-1} \nabla\psi$. -/
theorem rawMomentum_eq_centered_add_mnv {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P₀ gradPsi v : VecField N) (hv : ∀ i q, gradPsi i q = -m * v i q)
    (i : Fin N) (q : Fin N → ℝ) :
    P₀ i q - n q * gradPsi i q = P₀ i q + m * n q * v i q := by
  rw [hv i q]
  ring

/-- Equality of the two expressions in line 554 for the $m_0 = 1$ normalized momentum flux tensor
$\mathbb{S}$ when $\bm{P} = \bm{P}_0 - n \nabla\psi$:
$-m^{-1} \nabla\psi \bm{P}_0 - m^{-1} \bm{P}_0 \nabla\psi + m^{-1} n \nabla\psi \nabla\psi =
-m^{-1} \nabla\psi \bm{P} - m^{-1} \bm{P} \nabla\psi - m^{-1} n \nabla\psi \nabla\psi$. -/
theorem m1_momentumFlux_centered_eq_raw {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P₀ P gradPsi : VecField N) (hP : ∀ k q, P k q = P₀ k q - n q * gradPsi k q)
    (i j : Fin N) (q : Fin N → ℝ) :
    -m⁻¹ * gradPsi i q * P₀ j q - m⁻¹ * P₀ i q * gradPsi j q +
        m⁻¹ * n q * gradPsi i q * gradPsi j q =
      -m⁻¹ * gradPsi i q * P j q - m⁻¹ * P i q * gradPsi j q -
        m⁻¹ * n q * gradPsi i q * gradPsi j q := by
  rw [hP i q, hP j q]
  ring

/-- Explicit $m_0 = 2$ non-centered degree-1 moment $\bm{P} = \bm{P}_0 + m n \bm{v}$ (line 579). -/
def rawMomentumFromCentered {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P₀ v : VecField N) : VecField N :=
  fun i q ↦ P₀ i q + m * n q * v i q

/-- Explicit $m_0 = 2$ non-centered degree-2 moment
$\mathbb{S} = \mathbb{S}_0 + m(\bm{v}\bm{P}_0 + \bm{P}_0\bm{v}) + m^2 n \bm{v}\bm{v}$
(line 580). -/
def rawMomentumFluxFromCentered {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P₀ v : VecField N) (S₀ : MatField N) : MatField N :=
  fun i j q ↦
    S₀ i j q + m * (v i q * P₀ j q + P₀ i q * v j q) + m ^ 2 * n q * v i q * v j q

/-- Centered closure formula for the third-degree fluid moment $\mathcal{T}$ (line 591):
$\mathcal{T} = 3 m \bm{v} \odot \mathbb{S}_0 + 3 m^2 \bm{v}\bm{v} \odot \bm{P}_0 +
m^3 n \bm{v}\bm{v}\bm{v}$. -/
noncomputable def thirdMomentClosureCentered {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P₀ v : VecField N) (S₀ : MatField N) : Rank3Field N :=
  fun i₁ i₂ i₃ q ↦
    3 * m * vecMatSymmProd v S₀ i₁ i₂ i₃ q +
      3 * m ^ 2 * vecVecVecSymmProd v P₀ i₁ i₂ i₃ q +
      m ^ 3 * n q * vecCubeProd v i₁ i₂ i₃ q

/-- Non-centered closure formula for the third-degree fluid moment $\mathcal{T}$ (line 592):
$\mathcal{T} = 3 m \bm{v} \odot \mathbb{S} - 3 m^2 \bm{v}\bm{v} \odot \bm{P} +
m^3 n \bm{v}\bm{v}\bm{v}$. -/
noncomputable def thirdMomentClosureRaw {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P v : VecField N) (S : MatField N) : Rank3Field N :=
  fun i₁ i₂ i₃ q ↦
    3 * m * vecMatSymmProd v S i₁ i₂ i₃ q -
      3 * m ^ 2 * vecVecVecSymmProd v P i₁ i₂ i₃ q +
      m ^ 3 * n q * vecCubeProd v i₁ i₂ i₃ q

/-- Equivalence of the centered and non-centered degree-3 closure formulas (lines 591–592):
substituting $\bm{P} = \bm{P}_0 + m n \bm{v}$ and
$\mathbb{S} = \mathbb{S}_0 + m(\bm{v}\bm{P}_0 + \bm{P}_0\bm{v}) + m^2 n \bm{v}\bm{v}$ into
$3 m \bm{v} \odot \mathbb{S} - 3 m^2 \bm{v}\bm{v} \odot \bm{P} + m^3 n \bm{v}\bm{v}\bm{v}$
yields $3 m \bm{v} \odot \mathbb{S}_0 + 3 m^2 \bm{v}\bm{v} \odot \bm{P}_0 +
m^3 n \bm{v}\bm{v}\bm{v}$. -/
theorem thirdMomentClosureCentered_eq_raw {N : ℕ} (m : ℝ) (n : ScalarField N)
    (P₀ v : VecField N) (S₀ : MatField N) (i₁ i₂ i₃ : Fin N) (q : Fin N → ℝ) :
    thirdMomentClosureCentered m n P₀ v S₀ i₁ i₂ i₃ q =
      thirdMomentClosureRaw m n (rawMomentumFromCentered m n P₀ v) v
        (rawMomentumFluxFromCentered m n P₀ v S₀) i₁ i₂ i₃ q := by
  unfold thirdMomentClosureCentered thirdMomentClosureRaw vecMatSymmProd vecVecVecSymmProd
    vecCubeProd rawMomentumFromCentered rawMomentumFluxFromCentered
  ring

end Papers.arxiv_2308_02733
