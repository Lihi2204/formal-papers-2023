module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Pickard, Can Chen, Cooper Stansbury,
   Amit Surana, Anthony M. Bloch, Indika Rajapakse, "Kronecker Product of Tensors and
   Hypergraphs: Structure and Dynamics", arXiv:2305.03875v2, https://arxiv.org/abs/2305.03875,
   DOI: https://doi.org/10.1137/23m1592547. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.NonnegativeTensor.Basic
public import PaperLib.LinearAlgebra.TensorProduct.ModeProduct

/-!
# Tensor Preliminaries, Block Kronecker Product, Z-Eigenpairs, and Pair Contraction

Formalization of Sections 2.1.1 and 2.2 (`main.tex`,
lines 200–271 and 337–354) of Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v2`),
together with shared Z-eigenpair (`main.tex:283–288, 492–495`) and two-mode contraction
infrastructure on `Hypermatrix`.

## Main declarations

- **Norms, inner product, fibers, slices, and sub-tensors (Section 2.1.1)**:
  `tensorL1Norm`, `AreOrthogonalTensors`, `sq_frobeniusNorm_eq_inner`, `tensorFiber`,
  `tensorSlice`, `subtensor`, `finSubtensor`, `sum_frobeniusInner_subtensor`.
- **Outer product, mode-matrix product, homogeneous polynomial, and Einstein product
  (Section 2.1.1)**: `tensorOuterProd`, `finTensorOuterProd`, `tensorModeMul`,
  `tensorMultilinearEval`, `EvenModeFamily`, `interleaveEvenIdx`, `evenModeSplitEquiv`,
  `einsteinProd`.
- **Block and row-major tensor Kronecker products (Section 2.2)**:
  `piProdEquiv`, `tensorKronecker`, `tensorBlock`, `tensorBlock_tensorKronecker`,
  `finTensorKronecker`, `finTensorKronecker_rowMajor_index`, `finTensorBlock`,
  `finTensorBlock_finTensorKronecker`, `finMatrixKronecker`.
- **Shared Z-eigenpair and pair-contraction primitives**:
  `IsZEigenpair`, `IsZEigenpair.kronecker`, `contractPair`, `contractPair_kronecker`.
-/

public section

universe u v

open Matrix Hypermatrix
open scoped Finset Kronecker

namespace Papers.arxiv_2305_03875

/-! ### Section 1: Tensor norms, inner product, fibers, slices, and sub-tensors -/

section NormsFibersSlices

variable {ι : Type*} {Θ : ι → Type*}

/-- Entrywise $\ell_1$-norm $\|\mathsf{T}\|_1 = \sum_{j_1,\dots,j_k} |\mathsf{T}_{j_1\dots j_k}|$
of a finite-dimensional real multiway array (`main.tex:206–212`). -/
def tensorL1Norm [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T : ((p : ι) → Θ p) → ℝ) : ℝ :=
  ∑ idx : (p : ι) → Θ p, |T idx|

theorem tensorL1Norm_def [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T : ((p : ι) → Θ p) → ℝ) :
    tensorL1Norm T = ∑ idx : (p : ι) → Θ p, |T idx| := by rfl

theorem tensorL1Norm_nonneg [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T : ((p : ι) → Θ p) → ℝ) :
    0 ≤ tensorL1Norm T :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp, grind =]
theorem tensorL1Norm_zero [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)] :
    tensorL1Norm (0 : ((p : ι) → Θ p) → ℝ) = 0 := by
  simp [tensorL1Norm_def]

theorem tensorL1Norm_smul [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (c : ℝ) (T : ((p : ι) → Θ p) → ℝ) :
    tensorL1Norm (c • T) = |c| * tensorL1Norm T := by
  simp_rw [tensorL1Norm_def, Pi.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

theorem tensorL1Norm_eq_zero_iff [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T : ((p : ι) → Θ p) → ℝ) :
    tensorL1Norm T = 0 ↔ T = 0 := by
  rw [tensorL1Norm_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _, funext_iff]
  simp

/-- Two real tensors of the same shape are orthogonal if their Frobenius inner product vanishes
(`main.tex:233`). -/
def AreOrthogonalTensors [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T S : ((p : ι) → Θ p) → ℝ) : Prop :=
  Matrix.frobeniusInner T S = 0

theorem areOrthogonalTensors_def [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T S : ((p : ι) → Θ p) → ℝ) :
    AreOrthogonalTensors T S = (Matrix.frobeniusInner T S = 0) := by rfl

@[simp, grind =]
theorem areOrthogonalTensors_iff [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T S : ((p : ι) → Θ p) → ℝ) :
    AreOrthogonalTensors T S ↔ Matrix.frobeniusInner T S = 0 := by rfl

/-- Squared Frobenius norm identity $\|\mathsf{T}\|_F^2 = \langle \mathsf{T}, \mathsf{T} \rangle$
(`main.tex:233`). -/
theorem sq_frobeniusNorm_eq_inner [Fintype ι] [DecidableEq ι] [∀ p, Fintype (Θ p)]
    (T : ((p : ι) → Θ p) → ℝ) :
    Matrix.frobeniusNorm T ^ 2 = Matrix.frobeniusInner T T :=
  Matrix.sq_frobeniusNorm T

/-- Mode-$p$ fiber $\mathsf{T}_{i_1 \dots i_{p-1} : i_{p+1} \dots i_k}$ obtained by fixing all
indices according to `idx` except mode `p` (`main.tex:217–219`). -/
def tensorFiber [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p : ι)
    (idx : (q : ι) → Θ q) : Θ p → R :=
  fun a ↦ T (Function.update idx p a)

theorem tensorFiber_def [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p : ι)
    (idx : (q : ι) → Θ q) :
    tensorFiber T p idx = fun a ↦ T (Function.update idx p a) := by rfl

@[simp, grind =]
theorem tensorFiber_apply [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p : ι)
    (idx : (q : ι) → Θ q) (a : Θ p) :
    tensorFiber T p idx a = T (Function.update idx p a) := by rfl

/-- Mode-$(p_1, p_2)$ slice matrix obtained by fixing all indices according to `idx` except
modes $p_1$ and $p_2$ (`main.tex:217–221`). -/
def tensorSlice [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p₁ p₂ : ι)
    (idx : (q : ι) → Θ q) : Matrix (Θ p₁) (Θ p₂) R :=
  Matrix.of fun a₁ a₂ ↦ T (Function.update (Function.update idx p₁ a₁) p₂ a₂)

theorem tensorSlice_def [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p₁ p₂ : ι)
    (idx : (q : ι) → Θ q) :
    tensorSlice T p₁ p₂ idx =
      Matrix.of fun a₁ a₂ ↦ T (Function.update (Function.update idx p₁ a₁) p₂ a₂) := by rfl

@[simp, grind =]
theorem tensorSlice_apply [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p₁ p₂ : ι)
    (idx : (q : ι) → Θ q) (a₁ : Θ p₁) (a₂ : Θ p₂) :
    tensorSlice T p₁ p₂ idx a₁ a₂ =
      T (Function.update (Function.update idx p₁ a₁) p₂ a₂) := by rfl

/-- Mode-$p$ sub-tensor $\mathsf{T}_{j_p = \alpha}$ obtained by fixing mode $p$ to $\alpha \in
\Theta_p$ (`main.tex:221`). -/
def subtensor [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p : ι) (α : Θ p) :
    ((q : {q : ι // q ≠ p}) → Θ q) → R :=
  fun rem ↦ T ((Equiv.piSplitAt p Θ).symm (α, rem))

theorem subtensor_def [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p : ι) (α : Θ p) :
    subtensor T p α = fun rem ↦ T ((Equiv.piSplitAt p Θ).symm (α, rem)) := by rfl

@[simp, grind =]
theorem subtensor_apply [DecidableEq ι] {R : Type*} (T : ((q : ι) → Θ q) → R) (p : ι) (α : Θ p)
    (rem : (q : {q : ι // q ≠ p}) → Θ q) :
    subtensor T p α rem = T ((Equiv.piSplitAt p Θ).symm (α, rem)) := by rfl

/-- Order-$k$ `Fin`-indexed sub-tensor $\mathsf{T}_{j_p = \alpha}$ of an order-$(k+1)$ tensor via
`Fin.insertNth` (`main.tex:221`). -/
def finSubtensor {k : ℕ} {Θ : Fin (k + 1) → Type*} {R : Type*}
    (T : ((q : Fin (k + 1)) → Θ q) → R) (p : Fin (k + 1)) (α : Θ p) :
    ((q : Fin k) → Θ (p.succAbove q)) → R :=
  fun rem ↦ T (p.insertNth α rem)

theorem finSubtensor_def {k : ℕ} {Θ : Fin (k + 1) → Type*} {R : Type*}
    (T : ((q : Fin (k + 1)) → Θ q) → R) (p : Fin (k + 1)) (α : Θ p) :
    finSubtensor T p α = fun rem ↦ T (p.insertNth α rem) := by rfl

@[simp, grind =]
theorem finSubtensor_apply {k : ℕ} {Θ : Fin (k + 1) → Type*} {R : Type*}
    (T : ((q : Fin (k + 1)) → Θ q) → R) (p : Fin (k + 1)) (α : Θ p)
    (rem : (q : Fin k) → Θ (p.succAbove q)) :
    finSubtensor T p α rem = T (p.insertNth α rem) := by rfl

/-- Decomposition of the Frobenius inner product into the sum of mode-$p$ sub-tensor inner
products. -/
theorem sum_frobeniusInner_subtensor [Fintype ι] [DecidableEq ι] [∀ q, Fintype (Θ q)]
    (T S : ((q : ι) → Θ q) → ℝ) (p : ι) :
    (∑ α : Θ p, Matrix.frobeniusInner (subtensor T p α) (subtensor S p α)) =
      Matrix.frobeniusInner T S := by
  simp only [Matrix.frobeniusInner_def, subtensor_apply]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (Equiv.piSplitAt p Θ).symm fun idx ↦ T idx * S idx

end NormsFibersSlices

/-! ### Section 2: Tensor outer product, mode-matrix multiplication, and Einstein product -/

section TensorProducts

/-- Tensor outer product $\mathsf{T} \circ \mathsf{S}$ of an order-$k_1$ tensor and an order-$k_2$
tensor (`main.tex:235–240`). -/
def tensorOuterProd {k₁ k₂ : ℕ} {Θ₁ : Fin k₁ → Type u} {Θ₂ : Fin k₂ → Type u} {R : Type*} [Mul R]
    (T : ((a : Fin k₁) → Θ₁ a) → R) (S : ((b : Fin k₂) → Θ₂ b) → R) :
    ((c : Fin (k₁ + k₂)) → Fin.addCases Θ₁ Θ₂ c) → R :=
  fun idx ↦
    T (fun a ↦ cast (Fin.addCases_left (motive := fun _ ↦ Type u) (left := Θ₁) (right := Θ₂) a)
      (idx (Fin.castAdd k₂ a))) *
      S (fun b ↦ cast (Fin.addCases_right (motive := fun _ ↦ Type u) (left := Θ₁) (right := Θ₂) b)
        (idx (Fin.natAdd k₁ b)))

theorem tensorOuterProd_def {k₁ k₂ : ℕ} {Θ₁ : Fin k₁ → Type u} {Θ₂ : Fin k₂ → Type u}
    {R : Type*} [Mul R] (T : ((a : Fin k₁) → Θ₁ a) → R) (S : ((b : Fin k₂) → Θ₂ b) → R) :
    tensorOuterProd T S = fun idx ↦
      T (fun a ↦ cast (Fin.addCases_left (motive := fun _ ↦ Type u) (left := Θ₁) (right := Θ₂) a)
        (idx (Fin.castAdd k₂ a))) *
        S (fun b ↦ cast
          (Fin.addCases_right (motive := fun _ ↦ Type u) (left := Θ₁) (right := Θ₂) b)
          (idx (Fin.natAdd k₁ b))) := by rfl

@[simp, grind =]
theorem tensorOuterProd_apply {k₁ k₂ : ℕ} {Θ₁ : Fin k₁ → Type u} {Θ₂ : Fin k₂ → Type u}
    {R : Type*} [Mul R] (T : ((a : Fin k₁) → Θ₁ a) → R) (S : ((b : Fin k₂) → Θ₂ b) → R)
    (idx : (c : Fin (k₁ + k₂)) → Fin.addCases Θ₁ Θ₂ c) :
    tensorOuterProd T S idx =
      T (fun a ↦ cast (Fin.addCases_left (motive := fun _ ↦ Type u) (left := Θ₁) (right := Θ₂) a)
        (idx (Fin.castAdd k₂ a))) *
        S (fun b ↦ cast
          (Fin.addCases_right (motive := fun _ ↦ Type u) (left := Θ₁) (right := Θ₂) b)
          (idx (Fin.natAdd k₁ b))) := by rfl

/-- `Fin`-dimensioned tensor outer product $\mathsf{T} \circ \mathsf{S} \in
\mathbb{R}^{n_1 \times \dots \times n_{k_1} \times m_1 \times \dots \times m_{k_2}}$
(`main.tex:235–240`). -/
def finTensorOuterProd {k₁ k₂ : ℕ} {n : Fin k₁ → ℕ} {m : Fin k₂ → ℕ} {R : Type*} [Mul R]
    (T : ((a : Fin k₁) → Fin (n a)) → R) (S : ((b : Fin k₂) → Fin (m b)) → R) :
    ((c : Fin (k₁ + k₂)) → Fin (Fin.append n m c)) → R :=
  fun idx ↦
    T (fun a ↦ Fin.cast (Fin.append_left n m a) (idx (Fin.castAdd k₂ a))) *
      S (fun b ↦ Fin.cast (Fin.append_right n m b) (idx (Fin.natAdd k₁ b)))

theorem finTensorOuterProd_def {k₁ k₂ : ℕ} {n : Fin k₁ → ℕ} {m : Fin k₂ → ℕ} {R : Type*} [Mul R]
    (T : ((a : Fin k₁) → Fin (n a)) → R) (S : ((b : Fin k₂) → Fin (m b)) → R) :
    finTensorOuterProd T S = fun idx ↦
      T (fun a ↦ Fin.cast (Fin.append_left n m a) (idx (Fin.castAdd k₂ a))) *
        S (fun b ↦ Fin.cast (Fin.append_right n m b) (idx (Fin.natAdd k₁ b))) := by rfl

@[simp, grind =]
theorem finTensorOuterProd_apply {k₁ k₂ : ℕ} {n : Fin k₁ → ℕ} {m : Fin k₂ → ℕ} {R : Type*} [Mul R]
    (T : ((a : Fin k₁) → Fin (n a)) → R) (S : ((b : Fin k₂) → Fin (m b)) → R)
    (idx : (c : Fin (k₁ + k₂)) → Fin (Fin.append n m c)) :
    finTensorOuterProd T S idx =
      T (fun a ↦ Fin.cast (Fin.append_left n m a) (idx (Fin.castAdd k₂ a))) *
        S (fun b ↦ Fin.cast (Fin.append_right n m b) (idx (Fin.natAdd k₁ b))) := by rfl

/-- Mode-$p$ tensor-matrix multiplication $\mathsf{T} \times_p \mathbf{A}$ on general finite mode
types (`main.tex:245–250`, `\label{def: tmm}`). -/
def tensorModeMul {ι : Type*} [DecidableEq ι] {Θ : ι → Type u} (p : ι) [Fintype (Θ p)]
    {Φ : Type u} {R : Type*} [CommSemiring R] (T : ((q : ι) → Θ q) → R) (A : Matrix Φ (Θ p) R) :
    ((q : ι) → Function.update Θ p Φ q) → R :=
  fun idx ↦ ∑ jp : Θ p,
    T (fun q ↦ if hq : q = p then hq ▸ jp
      else cast (Function.update_of_ne hq Φ Θ) (idx q)) *
      A (cast (Function.update_self p Φ Θ) (idx p)) jp

theorem tensorModeMul_def {ι : Type*} [DecidableEq ι] {Θ : ι → Type u} (p : ι) [Fintype (Θ p)]
    {Φ : Type u} {R : Type*} [CommSemiring R] (T : ((q : ι) → Θ q) → R) (A : Matrix Φ (Θ p) R) :
    tensorModeMul p T A = fun idx ↦ ∑ jp : Θ p,
      T (fun q ↦ if hq : q = p then hq ▸ jp
        else cast (Function.update_of_ne hq Φ Θ) (idx q)) *
        A (cast (Function.update_self p Φ Θ) (idx p)) jp := by rfl

@[simp, grind =]
theorem tensorModeMul_apply {ι : Type*} [DecidableEq ι] {Θ : ι → Type u} (p : ι) [Fintype (Θ p)]
    {Φ : Type u} {R : Type*} [CommSemiring R] (T : ((q : ι) → Θ q) → R) (A : Matrix Φ (Θ p) R)
    (idx : (q : ι) → Function.update Θ p Φ q) :
    tensorModeMul p T A idx = ∑ jp : Θ p,
      T (fun q ↦ if hq : q = p then hq ▸ jp
        else cast (Function.update_of_ne hq Φ Θ) (idx q)) *
        A (cast (Function.update_self p Φ Θ) (idx p)) jp := by rfl

/-- Multi-mode tensor-vector contraction $\mathsf{T} \times_1 \mathbf{v}_1 \times_2 \dots \times_k
\mathbf{v}_k \in R$ (`main.tex:254–260`, Eq. `(2.1)`). -/
def tensorMultilinearEval {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    [∀ p, Fintype (Θ p)] {R : Type*} [CommSemiring R]
    (T : ((p : ι) → Θ p) → R) (v : (p : ι) → Θ p → R) : R :=
  ∑ idx : (p : ι) → Θ p, T idx * ∏ p : ι, v p (idx p)

theorem tensorMultilinearEval_def {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*}
    [∀ p, Fintype (Θ p)] {R : Type*} [CommSemiring R]
    (T : ((p : ι) → Θ p) → R) (v : (p : ι) → Θ p → R) :
    tensorMultilinearEval T v = ∑ idx : (p : ι) → Θ p, T idx * ∏ p : ι, v p (idx p) := by rfl

/-- When all mode vectors equal $\mathbf{v}$, `tensorMultilinearEval` reduces to the homogeneous
polynomial `Hypermatrix.eval T v` ($\mathsf{T}\mathbf{v}^k$, `main.tex:260`). -/
@[simp]
theorem tensorMultilinearEval_const_eq_eval {k : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (T : Hypermatrix k V R) (v : V → R) :
    tensorMultilinearEval T (fun _ ↦ v) = Hypermatrix.eval T v := by
  rw [tensorMultilinearEval_def, Hypermatrix.eval_def]

/-- Interleaved even-order ($2k$) mode family $N_1 \times M_1 \times \dots \times N_k \times M_k$
on `Fin (2 * k)` (`main.tex:264`). -/
def EvenModeFamily {k : ℕ} (N M : Fin k → Type u) (r : Fin (2 * k)) : Type u :=
  if r.1 % 2 = 0 then N ⟨r.1 / 2, by omega⟩ else M ⟨r.1 / 2, by omega⟩

/-- Interleaving multi-indices `j : (q : Fin k) → N q` and `i : (q : Fin k) → M q` into a single
`Fin (2 * k)` multi-index $(j_1, i_1, \dots, j_k, i_k)$. -/
def interleaveEvenIdx {k : ℕ} {N M : Fin k → Type u}
    (j : (q : Fin k) → N q) (i : (q : Fin k) → M q) (r : Fin (2 * k)) :
    EvenModeFamily N M r :=
  if h : r.1 % 2 = 0 then
    cast (by simp [EvenModeFamily, h]) (j ⟨r.1 / 2, by omega⟩)
  else
    cast (by simp [EvenModeFamily, h]) (i ⟨r.1 / 2, by omega⟩)

/-- Bijection between interleaved `Fin (2 * k)` multi-indices and pairs of order-$k$ multi-indices
$(j_1 \dots j_k, i_1 \dots i_k)$. -/
def evenModeSplitEquiv {k : ℕ} (N M : Fin k → Type u) :
    ((r : Fin (2 * k)) → EvenModeFamily N M r) ≃
      ((q : Fin k) → N q) × ((q : Fin k) → M q) where
  toFun m :=
    (fun q ↦ cast (by
        have hev : (2 * q.1) % 2 = 0 := by omega
        simp only [EvenModeFamily, hev, ↓reduceIte]
        congr 1; ext; dsimp; omega) (m ⟨2 * q.1, by omega⟩),
     fun q ↦ cast (by
        have hodd : ¬ (2 * q.1 + 1) % 2 = 0 := by omega
        simp only [EvenModeFamily, hodd, ↓reduceIte]
        congr 1; ext; dsimp; omega) (m ⟨2 * q.1 + 1, by omega⟩))
  invFun p := interleaveEvenIdx p.1 p.2
  left_inv m := by
    funext r
    dsimp [interleaveEvenIdx]
    split_ifs with hev
    · exact eq_of_heq ((cast_heq _ _).trans
        ((cast_heq _ _).trans (congr_arg_heq m (by ext; dsimp; omega))))
    · exact eq_of_heq ((cast_heq _ _).trans
        ((cast_heq _ _).trans (congr_arg_heq m (by ext; dsimp; omega))))
  right_inv := fun ⟨j, i⟩ ↦ by
    ext q
    · have hev : (2 * q.1) % 2 = 0 := by omega
      dsimp [interleaveEvenIdx]
      simp only [hev, ↓reduceDIte]
      exact eq_of_heq ((cast_heq _ _).trans
        ((cast_heq _ _).trans (congr_arg_heq j (by ext; dsimp; omega))))
    · have hodd : ¬ (2 * q.1 + 1) % 2 = 0 := by omega
      dsimp [interleaveEvenIdx]
      simp only [hodd, ↓reduceDIte]
      exact eq_of_heq ((cast_heq _ _).trans
        ((cast_heq _ _).trans (congr_arg_heq i (by ext; dsimp; omega))))

@[simp]
theorem evenModeSplitEquiv_symm_apply {k : ℕ} {N M : Fin k → Type u}
    (j : (q : Fin k) → N q) (i : (q : Fin k) → M q) :
    (evenModeSplitEquiv N M).symm (j, i) = interleaveEvenIdx j i := by rfl

private theorem cast_prod_fst {α₁ α₂ : Type u} {β₁ β₂ : Type v}
    (ha : α₁ = α₂) (hb : β₁ = β₂) (H : (α₁ × β₁) = (α₂ × β₂)) (p : α₁ × β₁) :
    (cast H p).1 = cast ha p.1 := by
  subst ha; subst hb; rfl

private theorem cast_prod_snd {α₁ α₂ : Type u} {β₁ β₂ : Type v}
    (ha : α₁ = α₂) (hb : β₁ = β₂) (H : (α₁ × β₁) = (α₂ × β₂)) (p : α₁ × β₁) :
    (cast H p).2 = cast hb p.2 := by
  subst ha; subst hb; rfl

/-- Canonical equivalence identifying `EvenModeFamily (N₁ × N₂) (M₁ × M₂) r` with
`EvenModeFamily N₁ M₁ r × EvenModeFamily N₂ M₂ r`. -/
def evenModeProdEquiv {k : ℕ} (N₁ M₁ : Fin k → Type u) (N₂ M₂ : Fin k → Type v)
    (r : Fin (2 * k)) :
    EvenModeFamily (fun q ↦ N₁ q × N₂ q) (fun q ↦ M₁ q × M₂ q) r ≃
      EvenModeFamily N₁ M₁ r × EvenModeFamily N₂ M₂ r :=
  Equiv.cast (by by_cases h : r.1 % 2 = 0 <;> simp [EvenModeFamily, h])

@[simp]
theorem evenModeProdEquiv_interleaveEvenIdx_fst {k : ℕ}
    {N₁ M₁ : Fin k → Type u} {N₂ M₂ : Fin k → Type v}
    (j : (q : Fin k) → N₁ q × N₂ q) (i₁ : (q : Fin k) → M₁ q) (i₂ : (q : Fin k) → M₂ q)
    (r : Fin (2 * k)) :
    (evenModeProdEquiv N₁ M₁ N₂ M₂ r
      (interleaveEvenIdx j (fun q ↦ (i₁ q, i₂ q)) r)).1 =
      interleaveEvenIdx (fun q ↦ (j q).1) i₁ r := by
  dsimp [evenModeProdEquiv, interleaveEvenIdx]
  split_ifs with hev
  · simp only [cast_cast]
    exact cast_prod_fst (by simp [EvenModeFamily, hev]) (by simp [EvenModeFamily, hev]) _ _
  · simp only [cast_cast]
    exact cast_prod_fst (by simp [EvenModeFamily, hev]) (by simp [EvenModeFamily, hev]) _ _

@[simp]
theorem evenModeProdEquiv_interleaveEvenIdx_snd {k : ℕ}
    {N₁ M₁ : Fin k → Type u} {N₂ M₂ : Fin k → Type v}
    (j : (q : Fin k) → N₁ q × N₂ q) (i₁ : (q : Fin k) → M₁ q) (i₂ : (q : Fin k) → M₂ q)
    (r : Fin (2 * k)) :
    (evenModeProdEquiv N₁ M₁ N₂ M₂ r
      (interleaveEvenIdx j (fun q ↦ (i₁ q, i₂ q)) r)).2 =
      interleaveEvenIdx (fun q ↦ (j q).2) i₂ r := by
  dsimp [evenModeProdEquiv, interleaveEvenIdx]
  split_ifs with hev
  · simp only [cast_cast]
    exact cast_prod_snd (by simp [EvenModeFamily, hev]) (by simp [EvenModeFamily, hev]) _ _
  · simp only [cast_cast]
    exact cast_prod_snd (by simp [EvenModeFamily, hev]) (by simp [EvenModeFamily, hev]) _ _

/-- Einstein product $(\mathsf{T} * \mathsf{X})_{j_1 \dots j_k} = \sum_{i_1,\dots,i_k}
\mathsf{T}_{j_1 i_1 \dots j_k i_k} \mathsf{X}_{i_1 \dots i_k}$ (`main.tex:262–268`,
`\label{def: tem}`). -/
def einsteinProd {k : ℕ} {N M : Fin k → Type u} [∀ q, Fintype (M q)] {R : Type*} [CommSemiring R]
    (T : ((r : Fin (2 * k)) → EvenModeFamily N M r) → R)
    (X : ((q : Fin k) → M q) → R) : ((q : Fin k) → N q) → R :=
  fun j ↦ ∑ i : (q : Fin k) → M q, T (interleaveEvenIdx j i) * X i

theorem einsteinProd_def {k : ℕ} {N M : Fin k → Type u} [∀ q, Fintype (M q)]
    {R : Type*} [CommSemiring R]
    (T : ((r : Fin (2 * k)) → EvenModeFamily N M r) → R)
    (X : ((q : Fin k) → M q) → R) :
    einsteinProd T X = fun j ↦ ∑ i : (q : Fin k) → M q, T (interleaveEvenIdx j i) * X i := by rfl

@[simp, grind =]
theorem einsteinProd_apply {k : ℕ} {N M : Fin k → Type u} [∀ q, Fintype (M q)]
    {R : Type*} [CommSemiring R]
    (T : ((r : Fin (2 * k)) → EvenModeFamily N M r) → R)
    (X : ((q : Fin k) → M q) → R) (j : (q : Fin k) → N q) :
    einsteinProd T X j = ∑ i : (q : Fin k) → M q, T (interleaveEvenIdx j i) * X i := by rfl

theorem einsteinProd_smul_right {k : ℕ} {N M : Fin k → Type u} [∀ q, Fintype (M q)]
    {R : Type*} [CommSemiring R] (c : R)
    (T : ((r : Fin (2 * k)) → EvenModeFamily N M r) → R)
    (X : ((q : Fin k) → M q) → R) :
    einsteinProd T (c • X) = c • einsteinProd T X := by
  funext j
  simp only [einsteinProd_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

end TensorProducts

/-! ### Section 3: Block and index-mapped tensor Kronecker products (Section 2.2) -/

section BlockKronecker

/-- Dependent coordinate splitting equivalence `((p : ι) → Θ₁ p × Θ₂ p) ≃
((p : ι) → Θ₁ p) × ((p : ι) → Θ₂ p)` with definitional `rfl` inverses. -/
def piProdEquiv {ι : Type*} (Θ₁ : ι → Type u) (Θ₂ : ι → Type v) :
    ((p : ι) → Θ₁ p × Θ₂ p) ≃ ((p : ι) → Θ₁ p) × ((p : ι) → Θ₂ p) where
  toFun m := (fun p ↦ (m p).1, fun p ↦ (m p).2)
  invFun fg p := (fg.1 p, fg.2 p)
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem piProdEquiv_symm_apply {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    (i : (p : ι) → Θ₁ p) (j : (p : ι) → Θ₂ p) (p : ι) :
    (piProdEquiv Θ₁ Θ₂).symm (i, j) p = (i p, j p) := by rfl

/-- Rectangular tensor Kronecker product $\mathsf{B} \otimes \mathsf{C}$ on product mode types
`Θ₁ p × Θ₂ p` (`main.tex:342–347`, `\label{def: tensor Kronecker product}`). -/
def tensorKronecker {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {R : Type*} [Mul R]
    (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) :
    ((p : ι) → Θ₁ p × Θ₂ p) → R :=
  fun m ↦ B (fun p ↦ (m p).1) * C (fun p ↦ (m p).2)

theorem tensorKronecker_def {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {R : Type*} [Mul R]
    (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) :
    tensorKronecker B C = fun m ↦ B (fun p ↦ (m p).1) * C (fun p ↦ (m p).2) := by rfl

@[simp, grind =]
theorem tensorKronecker_apply {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {R : Type*} [Mul R]
    (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R)
    (m : (p : ι) → Θ₁ p × Θ₂ p) :
    tensorKronecker B C m = B (fun p ↦ (m p).1) * C (fun p ↦ (m p).2) := by rfl

/-- On cubical hypermatrices, `tensorKronecker` coincides with `Hypermatrix.kronecker`. -/
@[simp]
theorem tensorKronecker_eq_kronecker {k : ℕ} {V W R : Type*} [Mul R]
    (B : Hypermatrix k V R) (C : Hypermatrix k W R) :
    tensorKronecker B C = Hypermatrix.kronecker B C := by rfl

/-- Extraction of the $(i_1, \dots, i_k)$th block $[\mathsf{T}]_{i_1 \dots i_k}$ from a block
tensor on `Θ₁ p × Θ₂ p` (`main.tex:338`). -/
def tensorBlock {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {R : Type*}
    (T : ((p : ι) → Θ₁ p × Θ₂ p) → R) (i : (p : ι) → Θ₁ p) : ((p : ι) → Θ₂ p) → R :=
  fun j ↦ T (fun p ↦ (i p, j p))

theorem tensorBlock_def {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {R : Type*}
    (T : ((p : ι) → Θ₁ p × Θ₂ p) → R) (i : (p : ι) → Θ₁ p) :
    tensorBlock T i = fun j ↦ T (fun p ↦ (i p, j p)) := by rfl

@[simp, grind =]
theorem tensorBlock_apply {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v} {R : Type*}
    (T : ((p : ι) → Θ₁ p × Θ₂ p) → R) (i : (p : ι) → Θ₁ p) (j : (p : ι) → Θ₂ p) :
    tensorBlock T i j = T (fun p ↦ (i p, j p)) := by rfl

/-- **Block characterization of the tensor Kronecker product** (`main.tex:344–346`,
Definition 2.13): $[\mathsf{B} \otimes \mathsf{C}]_{i_1 \dots i_k} = \mathsf{B}_{i_1 \dots i_k}
\mathsf{C}$. -/
@[simp]
theorem tensorBlock_tensorKronecker {ι : Type*} {Θ₁ : ι → Type u} {Θ₂ : ι → Type v}
    {R : Type*} [Semiring R]
    (B : ((p : ι) → Θ₁ p) → R) (C : ((p : ι) → Θ₂ p) → R) (i : (p : ι) → Θ₁ p) :
    tensorBlock (tensorKronecker B C) i = B i • C := by
  funext j; simp [tensorBlock_apply, tensorKronecker_apply, smul_eq_mul]

/-- Row-major (`finProdFinEquiv`) `Fin`-dimensioned tensor Kronecker product
$\mathsf{B} \otimes \mathsf{C} \in \mathbb{R}^{n_1 m_1 \times \dots \times n_k m_k}$
(`main.tex:342–352`, Section 2.2, Definition 2.13). -/
def finTensorKronecker {ι : Type*} {n m : ι → ℕ} {R : Type*} [Mul R]
    (B : ((p : ι) → Fin (n p)) → R) (C : ((p : ι) → Fin (m p)) → R) :
    ((p : ι) → Fin (n p * m p)) → R :=
  fun idx ↦
    B (fun p ↦ (finProdFinEquiv.symm (idx p)).1) *
      C (fun p ↦ (finProdFinEquiv.symm (idx p)).2)

theorem finTensorKronecker_def {ι : Type*} {n m : ι → ℕ} {R : Type*} [Mul R]
    (B : ((p : ι) → Fin (n p)) → R) (C : ((p : ι) → Fin (m p)) → R) :
    finTensorKronecker B C = fun idx ↦
      B (fun p ↦ (finProdFinEquiv.symm (idx p)).1) *
        C (fun p ↦ (finProdFinEquiv.symm (idx p)).2) := by rfl

@[simp, grind =]
theorem finTensorKronecker_apply {ι : Type*} {n m : ι → ℕ} {R : Type*} [Mul R]
    (B : ((p : ι) → Fin (n p)) → R) (C : ((p : ι) → Fin (m p)) → R)
    (idx : (p : ι) → Fin (n p * m p)) :
    finTensorKronecker B C idx =
      B (fun p ↦ (finProdFinEquiv.symm (idx p)).1) *
        C (fun p ↦ (finProdFinEquiv.symm (idx p)).2) := by rfl

/-- Zero-indexed row-major index formula `(finProdFinEquiv (i, j) : ℕ) = i * m + j` matching
1-indexed `(i - 1) * m + j` in `main.tex:351` (`\label{eq: kron tensor index mapping inv}`). -/
theorem val_finProdFinEquiv_eq_mul_add {n m : ℕ} (i : Fin n) (j : Fin m) :
    (finProdFinEquiv (i, j) : ℕ) = (i : ℕ) * m + (j : ℕ) := by
  change (j : ℕ) + m * (i : ℕ) = (i : ℕ) * m + (j : ℕ)
  ring

/-- **Elementwise index formula for `finTensorKronecker`** (`main.tex:350–352`, Section 2.2). -/
theorem finTensorKronecker_rowMajor_index {ι : Type*} {n m : ι → ℕ} {R : Type*} [Mul R]
    (B : ((p : ι) → Fin (n p)) → R) (C : ((p : ι) → Fin (m p)) → R)
    (i : (p : ι) → Fin (n p)) (j : (p : ι) → Fin (m p)) :
    finTensorKronecker B C (fun p ↦ finProdFinEquiv (i p, j p)) = B i * C j := by
  simp [finTensorKronecker_apply]

/-- Block extraction on `Fin (n p * m p)` tensors via `finProdFinEquiv`. -/
def finTensorBlock {ι : Type*} {n m : ι → ℕ} {R : Type*}
    (T : ((p : ι) → Fin (n p * m p)) → R) (i : (p : ι) → Fin (n p)) :
    ((p : ι) → Fin (m p)) → R :=
  fun j ↦ T (fun p ↦ finProdFinEquiv (i p, j p))

@[simp]
theorem finTensorBlock_finTensorKronecker {ι : Type*} {n m : ι → ℕ} {R : Type*} [Semiring R]
    (B : ((p : ι) → Fin (n p)) → R) (C : ((p : ι) → Fin (m p)) → R)
    (i : (p : ι) → Fin (n p)) :
    finTensorBlock (finTensorKronecker B C) i = B i • C := by
  funext j; simp [finTensorBlock, finTensorKronecker_apply, smul_eq_mul]

/-- `Fin`-indexed matrix Kronecker product `Matrix (Fin (r₁ * r₂)) (Fin (c₁ * c₂)) R`
reindexed along `finProdFinEquiv`. -/
def finMatrixKronecker {r₁ c₁ r₂ c₂ : ℕ} {R : Type*} [Mul R]
    (X : Matrix (Fin r₁) (Fin c₁) R) (Y : Matrix (Fin r₂) (Fin c₂) R) :
    Matrix (Fin (r₁ * r₂)) (Fin (c₁ * c₂)) R :=
  (X ⊗ₖ Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm

theorem finMatrixKronecker_def {r₁ c₁ r₂ c₂ : ℕ} {R : Type*} [Mul R]
    (X : Matrix (Fin r₁) (Fin c₁) R) (Y : Matrix (Fin r₂) (Fin c₂) R) :
    finMatrixKronecker X Y =
      (X ⊗ₖ Y).submatrix finProdFinEquiv.symm finProdFinEquiv.symm := by rfl

@[simp, grind =]
theorem finMatrixKronecker_apply {r₁ c₁ r₂ c₂ : ℕ} {R : Type*} [Mul R]
    (X : Matrix (Fin r₁) (Fin c₁) R) (Y : Matrix (Fin r₂) (Fin c₂) R)
    (a : Fin (r₁ * r₂)) (b : Fin (c₁ * c₂)) :
    finMatrixKronecker X Y a b =
      X (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm b).1 *
        Y (finProdFinEquiv.symm a).2 (finProdFinEquiv.symm b).2 := by rfl

/-- Elementwise entry formula for `finMatrixKronecker` at `finProdFinEquiv`-paired indices. -/
theorem finMatrixKronecker_finProdFinEquiv {r₁ c₁ r₂ c₂ : ℕ} {R : Type*} [Mul R]
    (X : Matrix (Fin r₁) (Fin c₁) R) (Y : Matrix (Fin r₂) (Fin c₂) R)
    (i₁ : Fin r₁) (i₂ : Fin r₂) (j₁ : Fin c₁) (j₂ : Fin c₂) :
    finMatrixKronecker X Y (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂)) =
      X i₁ j₁ * Y i₂ j₂ := by
  simp [finMatrixKronecker_apply]

end BlockKronecker

/-! ### Section 4: Shared Z-eigenpair and two-mode contraction API on `Hypermatrix` -/

section ZEigenpairsAndPairContraction

variable {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]

/-- A real pair `(lam, x)` is a *Z-eigenpair* of `A : Hypermatrix r V ℝ` if `∑ v, (x v) ^ 2 = 1`
and `Hypermatrix.contract A x = lam • x` (`main.tex:283–288`, `\label{def: Zeigen}`). -/
def IsZEigenpair (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) : Prop :=
  (∑ v : V, (x v) ^ 2 = 1) ∧ Hypermatrix.contract A x = lam • x

theorem isZEigenpair_def (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    IsZEigenpair A lam x =
      ((∑ v : V, (x v) ^ 2 = 1) ∧ Hypermatrix.contract A x = lam • x) := by rfl

@[simp, grind =]
theorem isZEigenpair_iff (A : Hypermatrix r V ℝ) (lam : ℝ) (x : V → ℝ) :
    IsZEigenpair A lam x ↔
      (∑ v : V, (x v) ^ 2 = 1) ∧ Hypermatrix.contract A x = lam • x := by rfl

theorem IsZEigenpair.ne_zero {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ}
    (h : IsZEigenpair A lam x) : x ≠ 0 := fun hx0 ↦ by
  have hsum := h.1; rw [hx0] at hsum; norm_num at hsum

theorem IsZEigenpair.eval_eq (hr : 1 ≤ r) {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ}
    (h : IsZEigenpair A lam x) : Hypermatrix.eval A x = lam := by
  rw [Hypermatrix.eval_eq_sum_mul_contract hr, h.2]
  have hsq : (∑ i : V, x i * (lam • x) i) = lam * ∑ i : V, (x i) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hsq, h.1, mul_one]

theorem IsZEigenpair.smul_left (c : ℝ) {A : Hypermatrix r V ℝ} {lam : ℝ} {x : V → ℝ}
    (h : IsZEigenpair A lam x) : IsZEigenpair (c • A) (c * lam) x :=
  ⟨h.1, by rw [Hypermatrix.contract_smul_left, h.2, mul_smul]⟩

@[simp]
theorem kroneckerVec_one_one {U T R : Type*} [MulOneClass R] :
    Hypermatrix.kroneckerVec (1 : U → R) (1 : T → R) = (1 : U × T → R) :=
  funext fun _ ↦ mul_one 1

theorem sum_sq_kroneckerVec (x : V → ℝ) (y : W → ℝ) :
    (∑ p : V × W, (Hypermatrix.kroneckerVec x y p) ^ 2) =
      (∑ u : V, (x u) ^ 2) * (∑ w : W, (y w) ^ 2) := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun w _ ↦ by simp only [Hypermatrix.kroneckerVec_apply]; ring

/-- **Property 2.11 (Z-eigenpairs of Kronecker products)** (`main.tex:492–495`,
`\label{prop: Z-eigenpair}`). -/
theorem IsZEigenpair.kronecker {A : Hypermatrix r V ℝ} {B : Hypermatrix r W ℝ}
    {lam mu : ℝ} {x : V → ℝ} {y : W → ℝ}
    (hx : IsZEigenpair A lam x) (hy : IsZEigenpair B mu y) :
    IsZEigenpair (Hypermatrix.kronecker A B) (lam * mu) (Hypermatrix.kroneckerVec x y) := by
  refine ⟨by rw [sum_sq_kroneckerVec, hx.1, hy.1, mul_one], ?_⟩
  rw [Hypermatrix.contract_kronecker, hx.2, hy.2]
  funext ⟨_, _⟩; simp only [Hypermatrix.kroneckerVec_apply, Pi.smul_apply, smul_eq_mul]; ring

/-- The `(r - 2)`-mode vector contraction of an order-`r` hypermatrix `A`, leaving the first two
modes uncontracted (`0` when `r < 2`). -/
def contractPair {R : Type*} [CommSemiring R] :
    {r : ℕ} → Hypermatrix r V R → (V → R) → V → V → R
  | 0, _, _ => 0
  | 1, _, _ => 0
  | _ + 2, A, x => fun u v ↦ ∑ m, A (Fin.cons u (Fin.cons v m)) * ∏ j, x (m j)

@[simp, grind =]
theorem contractPair_zero_order {R : Type*} [CommSemiring R] (A : Hypermatrix 0 V R) (x : V → R) :
    contractPair A x = 0 := by rfl

@[simp, grind =]
theorem contractPair_one_order {R : Type*} [CommSemiring R] (A : Hypermatrix 1 V R) (x : V → R) :
    contractPair A x = 0 := by rfl

@[simp, grind =]
theorem contractPair_apply_add_two {R : Type*} [CommSemiring R] {m : ℕ}
    (A : Hypermatrix (m + 2) V R) (x : V → R) (u v : V) :
    contractPair A x u v =
      ∑ idx : Fin m → V, A (Fin.cons u (Fin.cons v idx)) * ∏ j : Fin m, x (idx j) := by rfl

theorem contractPair_one_apply_of_two_le {R : Type*} [CommSemiring R] (hr : 2 ≤ r)
    (A : Hypermatrix r V R) (u v : V) :
    contractPair A (1 : V → R) u v =
      ∑ m : Fin (r - 2) → V,
        A (fun j ↦ Hypermatrix.consIdx u (Hypermatrix.consIdx v m)
          (Fin.cast (Nat.sub_add_cancel hr).symm j)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [contractPair_apply_add_two, Pi.one_apply, Finset.prod_const_one, mul_one,
    Fin.cast_refl, id_eq, Hypermatrix.consIdx_def]
  rfl

theorem contractPair_smul_left {R : Type*} [CommSemiring R] (c : R)
    (A : Hypermatrix r V R) (x : V → R) :
    contractPair (c • A) x = c • contractPair A x := by
  cases r with
  | zero => simp
  | succ n => cases n with
    | zero => simp
    | succ m =>
      funext u v
      simp only [contractPair_apply_add_two, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _

theorem contractPair_kronecker {R : Type*} [CommSemiring R]
    (A : Hypermatrix r V R) (B : Hypermatrix r W R)
    (x : V → R) (y : W → R) (p q : V × W) :
    contractPair (Hypermatrix.kronecker A B) (Hypermatrix.kroneckerVec x y) p q =
      contractPair A x p.1 q.1 * contractPair B y p.2 q.2 := by
  cases r with
  | zero => simp
  | succ n => cases n with
    | zero => simp
    | succ m =>
      let e := piProdEquiv (fun _ : Fin m ↦ V) (fun _ : Fin m ↦ W)
      rw [contractPair_apply_add_two, ← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      simp only [contractPair_apply_add_two, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      have hfst : Prod.fst ∘ e.symm (m₁, m₂) = m₁ := rfl
      have hsnd : Prod.snd ∘ e.symm (m₁, m₂) = m₂ := rfl
      have hprod : (∏ j : Fin m, Hypermatrix.kroneckerVec x y (e.symm (m₁, m₂) j)) =
          (∏ j : Fin m, x (m₁ j)) * (∏ j : Fin m, y (m₂ j)) := by
        rw [← Finset.prod_mul_distrib]; rfl
      simp only [Hypermatrix.kronecker_apply, ← Hypermatrix.consIdx_def,
        Hypermatrix.fst_comp_consIdx, Hypermatrix.snd_comp_consIdx, hfst, hsnd, hprod]
      ring

end ZEigenpairsAndPairContraction

end Papers.arxiv_2305_03875
