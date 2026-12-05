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

public import Papers.arxiv_2305_03875.TensorKroneckerAlgebra
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import Mathlib.Data.Set.Card

import PaperLib.LinearAlgebra.TensorProduct.TensorTrain

/-!
# Tucker, Canonical Polyadic, and Orthogonal Tensor Decompositions under Kronecker Products

Formalization of the Tucker decomposition, canonical polyadic decomposition (CPD), and orthogonal
symmetric decomposition portions of Sections 2.1.3 and 2.6
(`main.tex`, lines 309–317 and 508–539; Definition 2.11 and
Properties 2.14–2.16) of Pickard, Chen, Stansbury, Surana, Bloch, and Rajapakse,
*Kronecker Product of Tensors and Hypergraphs: Structure and Dynamics* (`arXiv:2305.03875v2`).

## Main declarations

- **Tucker decomposition, sub-tensors, and modewise reindexing**:
  `seqModeProd_eq_tuckerEval`, `finTuckerKronecker`, `finTuckerKronecker_eval`,
  `seqModeProd_finTuckerKronecker`, `subtensor_finTensorKronecker`, `permuteCore`,
  `frobeniusInner_subtensor_permuteCore`, `permuteTuckerCoreAndFactors`,
  `permuteTuckerCoreAndFactors_eval`, `isOrthogonal_permuteTuckerCoreAndFactors`.
- **Canonical polyadic decomposition (CPD)**:
  `HasUnitColNorms`, `HasUnitColNorms.finMatrixKronecker`, `IsCubicalCoreDiagonal`,
  `IsCubicalCoreDiagonal.finTensorKronecker`, `IsCPD`, `cpCoreRank`,
  `tuckerEval_eq_sum_outerProd_of_isCubicalCoreDiagonal`, `cpRank_eval_le_cpCoreRank`,
  `finTensorKronecker_outerProd`, `IsCPD.finTuckerKronecker`, `cpCoreRank_finTensorKronecker`.
- **Orthogonal symmetric decomposition**:
  `isOrthonormalCols_finMatrixKronecker`, `isOrthogonal_finTuckerKronecker`,
  `IsOrthogonalSymDecomp`, `IsOrthogonalSymDecomp.isCPD`,
  `IsOrthogonalSymDecomp.isNormalizedOrthogonalCPD`, `IsOrthogonalSymDecomp.finTensorKronecker`.

## Source correspondence

- Definition 2.11 (`\label{def: eq: tucker decomposition}`, `main.tex:309–315`):
  `seqModeProd_eq_tuckerEval`.
- Section 2.1.3 CPD and orthogonal decomposition definitions (`main.tex:317`):
  `IsCubicalCoreDiagonal`, `IsCPD`, `cpCoreRank`,
  `tuckerEval_eq_sum_outerProd_of_isCubicalCoreDiagonal`, `IsOrthogonalSymDecomp`,
  `IsOrthogonalSymDecomp.isNormalizedOrthogonalCPD`.
- Property 2.14 (`\label{prop: kron tucker}`, `main.tex:511–524`):
  `finTuckerKronecker`, `finTuckerKronecker_eval`, `seqModeProd_finTuckerKronecker`.
- Property 2.15 (`\label{prop: kron cpd}`, `main.tex:528–533`):
  `IsCPD.finTuckerKronecker`, `cpCoreRank_finTensorKronecker`.
- Property 2.16 (`\label{prop: kron od}`, `main.tex:535–538`):
  `IsOrthogonalSymDecomp.finTensorKronecker`.
-/

public section

open Matrix Hypermatrix
open scoped Finset Kronecker

namespace Papers.arxiv_2305_03875

private theorem ncard_ne_zero_eq_card_filter {α : Type*} [Fintype α] (f : α → ℝ)
    [DecidablePred fun x ↦ f x ≠ 0] :
    Set.ncard {x : α | f x ≠ 0} = (Finset.univ.filter fun x ↦ f x ≠ 0).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext; simp

private theorem ncard_finProdFinEquiv_mul_ne_zero {a b : ℕ}
    (f : Fin a → ℝ) (g : Fin b → ℝ) (h : Fin (a * b) → ℝ)
    (hfg : ∀ (i : Fin a) (j : Fin b), h (finProdFinEquiv (i, j)) = f i * g j) :
    Set.ncard {k : Fin (a * b) | h k ≠ 0} =
      Set.ncard {i : Fin a | f i ≠ 0} * Set.ncard {j : Fin b | g j ≠ 0} := by
  rw [← Set.ncard_prod, ← Set.ncard_image_of_injective _ finProdFinEquiv.injective]
  congr 1; ext k; obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective k; simp [hfg]

private theorem isSymmetric_finTensorKronecker {k n m : ℕ} {R : Type*} [Mul R]
    {B : Hypermatrix k (Fin n) R} {C : Hypermatrix k (Fin m) R}
    (hB : B.IsSymmetric) (hC : C.IsSymmetric) :
    Hypermatrix.IsSymmetric (finTensorKronecker B C) := fun σ idx ↦ by
  simp only [finTensorKronecker_apply]
  exact congr_arg₂ (· * ·) (hB σ fun p ↦ (finProdFinEquiv.symm (idx p)).1)
    (hC σ fun p ↦ (finProdFinEquiv.symm (idx p)).2)

private theorem isOrthonormalCols_submatrix_equiv {m m' n n' R : Type*}
    [Fintype m] [Fintype m'] [DecidableEq n] [DecidableEq n'] [CommSemiring R]
    {Q : Matrix m n R} (hQ : Q.IsOrthonormalCols) (e : m' ≃ m) (f : n' ≃ n) :
    (Q.submatrix e f).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  have hentry := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ) (f j₁)) (f j₂)
  have hsum : ((Q.submatrix e f)ᵀ * Q.submatrix e f) j₁ j₂ = (Qᵀ * Q) (f j₁) (f j₂) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    exact e.sum_comp fun i ↦ Q i (f j₁) * Q i (f j₂)
  rw [hsum, hentry, Matrix.one_apply, Matrix.one_apply]
  by_cases hj : j₁ = j₂; · subst hj; simp
  · simp [hj, f.injective.ne hj]

/-! ### Tucker decomposition -/

/-- Sequential $p$-mode matrix multiplication of the core tensor by all factor matrices agrees with
multilinear contraction `Matrix.TuckerDecomp.eval`. -/
theorem seqModeProd_eq_tuckerEval {k : ℕ} {n m : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (D : Matrix.TuckerDecomp k n m R) :
    Matrix.castDimTensor (Matrix.seqModeProdDim_self m n)
      (Matrix.seqModeProd D.factors D.core k le_rfl) = D.eval :=
  Matrix.seqModeProd_eq_multilinearContract D.factors D.core

/-- Kronecker product of two `Fin`-dimensioned Tucker decompositions, formed from the tensor
Kronecker product of their cores and modewise matrix Kronecker products of their factors. -/
def finTuckerKronecker {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*} [Mul R]
    (D₁ : Matrix.TuckerDecomp k n₁ m₁ R) (D₂ : Matrix.TuckerDecomp k n₂ m₂ R) :
    Matrix.TuckerDecomp k (fun p ↦ n₁ p * n₂ p) (fun p ↦ m₁ p * m₂ p) R :=
  ⟨finTensorKronecker D₁.core D₂.core, fun p ↦ finMatrixKronecker (D₁.factors p) (D₂.factors p)⟩

theorem finTuckerKronecker_def {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*} [Mul R]
    (D₁ : Matrix.TuckerDecomp k n₁ m₁ R) (D₂ : Matrix.TuckerDecomp k n₂ m₂ R) :
    finTuckerKronecker D₁ D₂ = ⟨finTensorKronecker D₁.core D₂.core,
      fun p ↦ finMatrixKronecker (D₁.factors p) (D₂.factors p)⟩ := by rfl

@[simp, grind =] theorem finTuckerKronecker_core {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*}
    [Mul R] (D₁ : Matrix.TuckerDecomp k n₁ m₁ R) (D₂ : Matrix.TuckerDecomp k n₂ m₂ R) :
    (finTuckerKronecker D₁ D₂).core = finTensorKronecker D₁.core D₂.core := by rfl

@[simp, grind =] theorem finTuckerKronecker_factors {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*}
    [Mul R] (D₁ : Matrix.TuckerDecomp k n₁ m₁ R) (D₂ : Matrix.TuckerDecomp k n₂ m₂ R) (p : Fin k) :
    (finTuckerKronecker D₁ D₂).factors p = finMatrixKronecker (D₁.factors p) (D₂.factors p) := by
  rfl

/-- Evaluating the Kronecker Tucker decomposition `finTuckerKronecker D₁ D₂` yields the tensor
Kronecker product `finTensorKronecker D₁.eval D₂.eval`. -/
@[simp] theorem finTuckerKronecker_eval {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*}
    [CommSemiring R] (D₁ : Matrix.TuckerDecomp k n₁ m₁ R) (D₂ : Matrix.TuckerDecomp k n₂ m₂ R) :
    (finTuckerKronecker D₁ D₂).eval = finTensorKronecker D₁.eval D₂.eval :=
  multilinearContract_finTensorKronecker D₁.factors D₂.factors D₁.core D₂.core

/-- Sequential mode-product factorization of the Kronecker product of two Tucker decompositions. -/
theorem seqModeProd_finTuckerKronecker {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*}
    [CommSemiring R] (D₁ : Matrix.TuckerDecomp k n₁ m₁ R) (D₂ : Matrix.TuckerDecomp k n₂ m₂ R) :
    Matrix.castDimTensor
        (Matrix.seqModeProdDim_self (fun p ↦ m₁ p * m₂ p) (fun p ↦ n₁ p * n₂ p))
        (Matrix.seqModeProd (fun p ↦ finMatrixKronecker (D₁.factors p) (D₂.factors p))
          (finTensorKronecker D₁.core D₂.core) k le_rfl) =
      finTensorKronecker
        (Matrix.castDimTensor (Matrix.seqModeProdDim_self m₁ n₁)
          (Matrix.seqModeProd D₁.factors D₁.core k le_rfl))
        (Matrix.castDimTensor (Matrix.seqModeProdDim_self m₂ n₂)
          (Matrix.seqModeProd D₂.factors D₂.core k le_rfl)) := by
  change Matrix.castDimTensor _
    (Matrix.seqModeProd (finTuckerKronecker D₁ D₂).factors
      (finTuckerKronecker D₁ D₂).core k le_rfl) = _
  rw [seqModeProd_eq_tuckerEval, finTuckerKronecker_eval, seqModeProd_eq_tuckerEval,
    seqModeProd_eq_tuckerEval]

/-- Mode-$p$ sub-tensor of a `Fin`-dimensioned tensor Kronecker product splits as the tensor
Kronecker product of the corresponding factor sub-tensors. -/
theorem subtensor_finTensorKronecker {ι : Type*} [DecidableEq ι] {n m : ι → ℕ} {R : Type*} [Mul R]
    (B : ((q : ι) → Fin (n q)) → R) (C : ((q : ι) → Fin (m q)) → R)
    (p : ι) (α : Fin (n p)) (γ : Fin (m p)) :
    subtensor (finTensorKronecker B C) p (finProdFinEquiv (α, γ)) =
      finTensorKronecker (subtensor B p α) (subtensor C p γ) := by
  funext rem; simp only [subtensor_apply, finTensorKronecker_apply]
  congr 2 <;> { funext q; by_cases hq : q = p; · cases hq; simp [Equiv.piSplitAt]
                · simp [Equiv.piSplitAt, hq] }

/-- Reindexing a core tensor `S` along modewise permutations `σ`. -/
def permuteCore {k : ℕ} {m : Fin k → ℕ} {R : Type*}
    (S : ((p : Fin k) → Fin (m p)) → R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    ((p : Fin k) → Fin (m p)) → R := fun idx ↦ S (fun p ↦ σ p (idx p))

theorem permuteCore_def {k : ℕ} {m : Fin k → ℕ} {R : Type*}
    (S : ((p : Fin k) → Fin (m p)) → R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    permuteCore S σ = fun idx ↦ S (fun p ↦ σ p (idx p)) := by rfl

@[simp, grind =] theorem permuteCore_apply {k : ℕ} {m : Fin k → ℕ} {R : Type*}
    (S : ((p : Fin k) → Fin (m p)) → R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p)))
    (idx : (p : Fin k) → Fin (m p)) :
    permuteCore S σ idx = S (fun p ↦ σ p (idx p)) := by rfl

/-- Sub-tensor Frobenius inner products of `permuteCore S σ` in mode `p` depend only on `σ p` and
are invariant under permutations in all other modes. -/
theorem frobeniusInner_subtensor_permuteCore {k : ℕ} {m : Fin k → ℕ}
    (S : ((p : Fin k) → Fin (m p)) → ℝ) (σ : (p : Fin k) → Equiv.Perm (Fin (m p)))
    (p : Fin k) (α β : Fin (m p)) :
    Matrix.frobeniusInner (subtensor (permuteCore S σ) p α) (subtensor (permuteCore S σ) p β) =
      Matrix.frobeniusInner (subtensor S p (σ p α)) (subtensor S p (σ p β)) := by
  let e := Equiv.piCongrRight fun q : {q : Fin k // q ≠ p} ↦ σ q.1
  have hsub : ∀ γ rem, subtensor (permuteCore S σ) p γ rem = subtensor S p (σ p γ) (e rem) := by
    intro γ rem; simp only [subtensor_apply, permuteCore_apply]; congr 1; funext q
    by_cases hq : q = p; · subst hq; simp [Equiv.piSplitAt]
    · simp [Equiv.piSplitAt, hq, e]
  simp only [Matrix.frobeniusInner_def, hsub]
  exact e.sum_comp fun rem ↦ subtensor S p (σ p α) rem * subtensor S p (σ p β) rem

/-- Simultaneously permuting core mode indices and the corresponding factor-matrix columns in a
Tucker decomposition. -/
def permuteTuckerCoreAndFactors {k : ℕ} {n m : Fin k → ℕ} {R : Type*}
    (D : Matrix.TuckerDecomp k n m R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    Matrix.TuckerDecomp k n m R := ⟨permuteCore D.core σ, fun p ↦ (D.factors p).submatrix id (σ p)⟩

theorem permuteTuckerCoreAndFactors_def {k : ℕ} {n m : Fin k → ℕ} {R : Type*}
    (D : Matrix.TuckerDecomp k n m R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    permuteTuckerCoreAndFactors D σ =
      ⟨permuteCore D.core σ, fun p ↦ (D.factors p).submatrix id (σ p)⟩ := by rfl

@[simp, grind =] theorem permuteTuckerCoreAndFactors_core {k : ℕ} {n m : Fin k → ℕ} {R : Type*}
    (D : Matrix.TuckerDecomp k n m R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    (permuteTuckerCoreAndFactors D σ).core = permuteCore D.core σ := by rfl

@[simp, grind =] theorem permuteTuckerCoreAndFactors_factors {k : ℕ} {n m : Fin k → ℕ} {R : Type*}
    (D : Matrix.TuckerDecomp k n m R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) (p : Fin k) :
    (permuteTuckerCoreAndFactors D σ).factors p = (D.factors p).submatrix id (σ p) := by rfl

/-- Simultaneous permutation of core modes and factor columns preserves `TuckerDecomp.eval`. -/
@[simp] theorem permuteTuckerCoreAndFactors_eval {k : ℕ} {n m : Fin k → ℕ} {R : Type*}
    [CommSemiring R] (D : Matrix.TuckerDecomp k n m R) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    (permuteTuckerCoreAndFactors D σ).eval = D.eval := by
  funext ω
  simp only [Matrix.TuckerDecomp.eval_apply, permuteTuckerCoreAndFactors_core,
    permuteTuckerCoreAndFactors_factors, permuteCore_apply, Matrix.submatrix_apply, id_eq]
  exact (Equiv.piCongrRight σ).sum_comp fun θ ↦ (∏ p : Fin k, D.factors p (ω p) (θ p)) * D.core θ

/-- Permuting factor-matrix columns preserves `TuckerDecomp.IsOrthogonal`. -/
theorem isOrthogonal_permuteTuckerCoreAndFactors {k : ℕ} {n m : Fin k → ℕ} {R : Type*}
    [CommSemiring R] {D : Matrix.TuckerDecomp k n m R}
    (hD : D.IsOrthogonal) (σ : (p : Fin k) → Equiv.Perm (Fin (m p))) :
    (permuteTuckerCoreAndFactors D σ).IsOrthogonal :=
  fun p ↦ isOrthonormalCols_submatrix_equiv (hD p) (Equiv.refl _) (σ p)

/-! ### Canonical polyadic decomposition (CPD) -/

/-- Every column of `U : Matrix (Fin n) (Fin r) ℝ` has unit Euclidean $\ell_2$-norm. -/
def HasUnitColNorms {n r : ℕ} (U : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∀ j : Fin r, ∑ i : Fin n, (U i j) ^ 2 = 1

@[simp, grind =] theorem hasUnitColNorms_iff {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ} :
    HasUnitColNorms U ↔ ∀ j : Fin r, ∑ i : Fin n, (U i j) ^ 2 = 1 := by rfl

/-- Any real matrix with orthonormal columns has unit-norm columns. -/
theorem HasUnitColNorms.of_isOrthonormalCols {n r : ℕ} {U : Matrix (Fin n) (Fin r) ℝ}
    (hU : U.IsOrthonormalCols) : HasUnitColNorms U := fun j ↦ by
  have hjj := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) j) j
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq, sq] using hjj

/-- Unit column norms are preserved under `finMatrixKronecker`. -/
theorem HasUnitColNorms.finMatrixKronecker {n₁ r₁ n₂ r₂ : ℕ}
    {U : Matrix (Fin n₁) (Fin r₁) ℝ} {V : Matrix (Fin n₂) (Fin r₂) ℝ}
    (hU : HasUnitColNorms U) (hV : HasUnitColNorms V) :
    HasUnitColNorms (Papers.arxiv_2305_03875.finMatrixKronecker U V) := fun b ↦ by
  obtain ⟨⟨j₁, j₂⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hmul : (∑ i₁ : Fin n₁, ∑ i₂ : Fin n₂,
      (Papers.arxiv_2305_03875.finMatrixKronecker U V
        (finProdFinEquiv (i₁, i₂)) (finProdFinEquiv (j₁, j₂))) ^ 2) =
      (∑ i₁ : Fin n₁, (U i₁ j₁) ^ 2) * (∑ i₂ : Fin n₂, (V i₂ j₂) ^ 2) := by
    rw [Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
    rw [finMatrixKronecker_finProdFinEquiv]; ring
  rw [hmul, hU j₁, hV j₂, mul_one]

/-- A cubical order-$k$ core tensor $\mathsf{S} \in R^{r \times \dots \times r}$ is diagonal if
$\mathsf{S}_{j_1 \dots j_k} = 0$ whenever two mode indices differ. -/
def IsCubicalCoreDiagonal {k r : ℕ} {R : Type*} [Zero R] (S : ((p : Fin k) → Fin r) → R) : Prop :=
  ∀ m : (p : Fin k) → Fin r, (∃ p q : Fin k, m p ≠ m q) → S m = 0

@[simp, grind =] theorem isCubicalCoreDiagonal_iff {k r : ℕ} {R : Type*} [Zero R]
    {S : ((p : Fin k) → Fin r) → R} :
    IsCubicalCoreDiagonal S ↔ ∀ m : (p : Fin k) → Fin r, (∃ p q : Fin k, m p ≠ m q) → S m = 0 := by
  rfl

/-- Cubical diagonal structure is preserved under `finTensorKronecker`. -/
theorem IsCubicalCoreDiagonal.finTensorKronecker {k r₁ r₂ : ℕ} {R : Type*} [MulZeroClass R]
    {S : ((p : Fin k) → Fin r₁) → R} {R_core : ((p : Fin k) → Fin r₂) → R}
    (hS : IsCubicalCoreDiagonal S) (hR : IsCubicalCoreDiagonal R_core) :
    IsCubicalCoreDiagonal (Papers.arxiv_2305_03875.finTensorKronecker S R_core) := by
  rintro m ⟨p, q, hpq⟩; rw [finTensorKronecker_apply]
  have hpair : finProdFinEquiv.symm (m p) ≠ finProdFinEquiv.symm (m q) :=
    fun h ↦ hpq (finProdFinEquiv.symm.injective h)
  by_cases h1 : (finProdFinEquiv.symm (m p)).1 = (finProdFinEquiv.symm (m q)).1
  · rw [hR _ ⟨p, q, fun h2 ↦ hpair (Prod.ext h1 h2)⟩, mul_zero]
  · rw [hS _ ⟨p, q, h1⟩, zero_mul]

/-- A Tucker decomposition with cubical core $\mathsf{S}$ is a canonical polyadic decomposition
(CPD) if $\mathsf{S}$ is diagonal and every factor matrix has unit-length columns. -/
def IsCPD {k r : ℕ} {n : Fin k → ℕ}
    (D : Matrix.TuckerDecomp k n (fun _ : Fin k ↦ r) ℝ) : Prop :=
  IsCubicalCoreDiagonal D.core ∧ ∀ p : Fin k, HasUnitColNorms (D.factors p)

@[simp, grind =] theorem isCPD_iff {k r : ℕ} {n : Fin k → ℕ}
    {D : Matrix.TuckerDecomp k n (fun _ : Fin k ↦ r) ℝ} :
    IsCPD D ↔ IsCubicalCoreDiagonal D.core ∧ ∀ p : Fin k, HasUnitColNorms (D.factors p) := by rfl

/-- Number of nonzero main-diagonal entries of a cubical core tensor $\mathsf{S}$. -/
noncomputable def cpCoreRank {k r : ℕ} (S : ((p : Fin k) → Fin r) → ℝ) : ℕ :=
  Set.ncard {α : Fin r | S (fun _ ↦ α) ≠ 0}

theorem cpCoreRank_def {k r : ℕ} (S : ((p : Fin k) → Fin r) → ℝ) :
    cpCoreRank S = Set.ncard {α : Fin r | S (fun _ ↦ α) ≠ 0} := by rfl

/-- Rank-one outer-product expansion of a cubical diagonal-core Tucker decomposition for
$k \ge 1$. -/
theorem tuckerEval_eq_sum_outerProd_of_isCubicalCoreDiagonal {k r : ℕ} {n : Fin k → ℕ}
    {R : Type*} [CommSemiring R] (hk : 1 ≤ k)
    {D : Matrix.TuckerDecomp k n (fun _ : Fin k ↦ r) R} (hdiag : IsCubicalCoreDiagonal D.core) :
    D.eval = ∑ α : Fin r, D.core (fun _ ↦ α) • Matrix.outerProd (fun p i ↦ D.factors p i α) := by
  let p₀ : Fin k := ⟨0, hk⟩
  let c : Fin r → ((p : Fin k) → Fin r) := fun α _ ↦ α
  funext ω
  simp only [Matrix.TuckerDecomp.eval_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.outerProd_apply]
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image c))]
  · rw [Finset.sum_image fun a _ b _ hab ↦ congr_fun hab p₀]
    exact Finset.sum_congr rfl fun α _ ↦ mul_comm _ _
  · intro idx _ hnot
    have hne : ∃ p : Fin k, idx p ≠ idx p₀ := by
      by_contra! hall
      exact hnot (Finset.mem_image.mpr ⟨idx p₀, Finset.mem_univ _, funext fun p ↦ (hall p).symm⟩)
    obtain ⟨p, hp⟩ := hne; rw [hdiag idx ⟨p, p₀, hp⟩, mul_zero]

/-- For $k \ge 1$, the canonical polyadic rank of `D.eval` is bounded above by `cpCoreRank D.core`
whenever `D.core` is cubically diagonal. -/
theorem cpRank_eval_le_cpCoreRank {k r : ℕ} {n : Fin k → ℕ} (hk : 1 ≤ k)
    {D : Matrix.TuckerDecomp k n (fun _ : Fin k ↦ r) ℝ} (hdiag : IsCubicalCoreDiagonal D.core) :
    Matrix.cpRank D.eval ≤ cpCoreRank D.core := by
  classical
  let s := Finset.univ.filter fun α : Fin r ↦ D.core (fun _ ↦ α) ≠ 0
  let e : Fin s.card ≃ s := s.equivFin.symm
  rw [cpCoreRank_def, ncard_ne_zero_eq_card_filter]
  refine Matrix.cpRank_le_of_isCPDecomp ⟨fun t ↦ D.core (fun _ ↦ (e t).1),
    fun t p i ↦ D.factors p i (e t).1, ?_⟩
  rw [tuckerEval_eq_sum_outerProd_of_isCubicalCoreDiagonal hk hdiag]
  have hfilter : (∑ α : Fin r, D.core (fun _ ↦ α) • Matrix.outerProd (fun p i ↦ D.factors p i α)) =
      ∑ α ∈ s, D.core (fun _ ↦ α) • Matrix.outerProd (fun p i ↦ D.factors p i α) := by
    refine (Finset.sum_subset (Finset.subset_univ s) fun α _ hnot ↦ ?_).symm
    have hz : D.core (fun _ ↦ α) = 0 := by simpa [s] using hnot
    rw [hz, zero_smul]
  rw [hfilter, ← Finset.sum_attach s]; exact Fintype.sum_equiv e.symm _ _ fun _ ↦ by simp

/-- The tensor Kronecker product of two rank-one vector outer products is the outer product of
their modewise vector Kronecker products. -/
theorem finTensorKronecker_outerProd {k : ℕ} {n m : Fin k → ℕ} {R : Type*} [CommSemiring R]
    (u : (p : Fin k) → Fin (n p) → R) (v : (p : Fin k) → Fin (m p) → R) :
    finTensorKronecker (Matrix.outerProd u) (Matrix.outerProd v) =
      Matrix.outerProd (fun p ↦ Matrix.vecKronecker (u p) (v p)) := by
  funext idx
  simp only [finTensorKronecker_apply, Matrix.outerProd_apply, Matrix.vecKronecker_apply,
    Finset.prod_mul_distrib]

/-- If `D₁` and `D₂` are CPDs, then their Kronecker Tucker decomposition `finTuckerKronecker D₁ D₂`
is a CPD. -/
theorem IsCPD.finTuckerKronecker {k r₁ r₂ : ℕ} {n₁ n₂ : Fin k → ℕ}
    {D₁ : Matrix.TuckerDecomp k n₁ (fun _ : Fin k ↦ r₁) ℝ}
    {D₂ : Matrix.TuckerDecomp k n₂ (fun _ : Fin k ↦ r₂) ℝ}
    (h₁ : IsCPD D₁) (h₂ : IsCPD D₂) :
    IsCPD (Papers.arxiv_2305_03875.finTuckerKronecker D₁ D₂) :=
  ⟨h₁.1.finTensorKronecker h₂.1, fun p ↦ (h₁.2 p).finMatrixKronecker (h₂.2 p)⟩

/-- Multiplicativity of `cpCoreRank` under `finTensorKronecker`. -/
theorem cpCoreRank_finTensorKronecker {k r₁ r₂ : ℕ}
    (S : ((p : Fin k) → Fin r₁) → ℝ) (R_core : ((p : Fin k) → Fin r₂) → ℝ) :
    cpCoreRank (finTensorKronecker S R_core) = cpCoreRank S * cpCoreRank R_core :=
  ncard_finProdFinEquiv_mul_ne_zero (fun α ↦ S (fun _ ↦ α)) (fun β ↦ R_core (fun _ ↦ β))
    (fun γ ↦ finTensorKronecker S R_core (fun _ ↦ γ))
    fun α β ↦ finTensorKronecker_rowMajor_index S R_core (fun _ ↦ α) (fun _ ↦ β)

/-! ### Orthogonal symmetric decomposition -/

/-- `finMatrixKronecker` preserves column orthonormality `Matrix.IsOrthonormalCols`. -/
theorem isOrthonormalCols_finMatrixKronecker {n₁ r₁ n₂ r₂ : ℕ} {R : Type*} [CommSemiring R]
    {U : Matrix (Fin n₁) (Fin r₁) R} {V : Matrix (Fin n₂) (Fin r₂) R}
    (hU : U.IsOrthonormalCols) (hV : V.IsOrthonormalCols) :
    (finMatrixKronecker U V).IsOrthonormalCols := by
  rw [finMatrixKronecker_def]
  exact isOrthonormalCols_submatrix_equiv (hU.kronecker hV) finProdFinEquiv.symm
    finProdFinEquiv.symm

/-- `finTuckerKronecker` preserves `Matrix.TuckerDecomp.IsOrthogonal`. -/
theorem isOrthogonal_finTuckerKronecker {k : ℕ} {n₁ m₁ n₂ m₂ : Fin k → ℕ} {R : Type*}
    [CommSemiring R] {D₁ : Matrix.TuckerDecomp k n₁ m₁ R} {D₂ : Matrix.TuckerDecomp k n₂ m₂ R}
    (h₁ : D₁.IsOrthogonal) (h₂ : D₂.IsOrthogonal) :
    (finTuckerKronecker D₁ D₂).IsOrthogonal :=
  fun p ↦ isOrthonormalCols_finMatrixKronecker (h₁ p) (h₂ p)

/-- Orthogonal decomposition of a supersymmetric tensor $\mathsf{B}$ into a diagonal cubical core
$\mathsf{S}$ and a shared orthonormal-column factor matrix $\mathbf{U}$. -/
def IsOrthogonalSymDecomp {k n r : ℕ} (B : Hypermatrix k (Fin n) ℝ)
    (S : Hypermatrix k (Fin r) ℝ) (U : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  B.IsSymmetric ∧ IsCubicalCoreDiagonal S ∧ U.IsOrthonormalCols ∧
    B = Matrix.multilinearContract (fun _ ↦ U) S

@[simp, grind =] theorem isOrthogonalSymDecomp_iff {k n r : ℕ} {B : Hypermatrix k (Fin n) ℝ}
    {S : Hypermatrix k (Fin r) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} :
    IsOrthogonalSymDecomp B S U ↔ B.IsSymmetric ∧ IsCubicalCoreDiagonal S ∧ U.IsOrthonormalCols ∧
      B = Matrix.multilinearContract (fun _ ↦ U) S := by rfl

/-- Every orthogonal symmetric decomposition defines a CPD with identical mode factors. -/
theorem IsOrthogonalSymDecomp.isCPD {k n r : ℕ} {B : Hypermatrix k (Fin n) ℝ}
    {S : Hypermatrix k (Fin r) ℝ} {U : Matrix (Fin n) (Fin r) ℝ} (h : IsOrthogonalSymDecomp B S U) :
    IsCPD (⟨S, fun _ ↦ U⟩ : Matrix.TuckerDecomp k (fun _ ↦ n) (fun _ ↦ r) ℝ) :=
  ⟨h.2.1, fun _ ↦ HasUnitColNorms.of_isOrthonormalCols h.2.2.1⟩

/-- For $k \ge 1$, every orthogonal symmetric decomposition induces a normalized orthogonal CPD. -/
theorem IsOrthogonalSymDecomp.isNormalizedOrthogonalCPD {k n r : ℕ} (hk : 1 ≤ k)
    {B : Hypermatrix k (Fin n) ℝ} {S : Hypermatrix k (Fin r) ℝ} {U : Matrix (Fin n) (Fin r) ℝ}
    (h : IsOrthogonalSymDecomp B S U) : Matrix.IsNormalizedOrthogonalCPD B r := by
  rcases h with ⟨-, hdiag, hU, rfl⟩
  refine ⟨fun α ↦ S (fun _ ↦ α), fun α _ i ↦ U i α,
    tuckerEval_eq_sum_outerProd_of_isCubicalCoreDiagonal hk
      (D := (⟨S, fun _ ↦ U⟩ : Matrix.TuckerDecomp k (fun _ ↦ n) (fun _ ↦ r) ℝ)) hdiag,
    fun α _ ↦ by simpa only [dotProduct, sq] using HasUnitColNorms.of_isOrthonormalCols hU α,
    fun α β hαβ ↦ ?_⟩
  dsimp only
  rw [Matrix.frobeniusInner_outerProd_eq_zero_iff]; refine ⟨⟨0, hk⟩, ?_⟩
  have hentry := congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hU) α) β
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply_ne hαβ]
    using hentry

/-- Orthogonal decomposition of the Kronecker product of two orthogonally decomposable
supersymmetric tensors, with core `finTensorKronecker S R_core` and factor
`finMatrixKronecker U V`. -/
theorem IsOrthogonalSymDecomp.finTensorKronecker {k n₁ r₁ n₂ r₂ : ℕ}
    {B : Hypermatrix k (Fin n₁) ℝ} {S : Hypermatrix k (Fin r₁) ℝ} {U : Matrix (Fin n₁) (Fin r₁) ℝ}
    {C : Hypermatrix k (Fin n₂) ℝ} {R_core : Hypermatrix k (Fin r₂) ℝ}
    {V : Matrix (Fin n₂) (Fin r₂) ℝ}
    (hB : IsOrthogonalSymDecomp B S U) (hC : IsOrthogonalSymDecomp C R_core V) :
    IsOrthogonalSymDecomp (Papers.arxiv_2305_03875.finTensorKronecker B C)
      (Papers.arxiv_2305_03875.finTensorKronecker S R_core) (finMatrixKronecker U V) := by
  rcases hB with ⟨hBsym, hSdiag, hU, rfl⟩
  rcases hC with ⟨hCsym, hRdiag, hV, rfl⟩
  exact ⟨isSymmetric_finTensorKronecker hBsym hCsym, hSdiag.finTensorKronecker hRdiag,
    isOrthonormalCols_finMatrixKronecker hU hV, (multilinearContract_finTensorKronecker ..).symm⟩

end Papers.arxiv_2305_03875
