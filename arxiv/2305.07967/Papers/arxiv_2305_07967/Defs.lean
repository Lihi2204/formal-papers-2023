module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev Naram, Tanmay Kumar Sinha, Pawan
   Kumar, "Structured Low-Rank Tensor Learning", arXiv:2305.07967 (v1),
   https://arxiv.org/abs/2305.07967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.NuclearNorm
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SpectralPseudoinverse
public import PaperLib.LinearAlgebra.TensorProduct.OverlappedTraceNorm
public import PaperLib.LinearAlgebra.TensorProduct.Rank
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius

/-!
# Tensor Unfolding, Partial Observations, and Structured Low-Rank Primal Formulations

This module formalizes the foundational notation, tensor operations, matrix inner products,
unit-trace positive-semidefinite spectrahedron, and primal/dual objective functions from
Sections 1–5 of Jayadev Naram, Tanmay Kumar Sinha, and Pawan Kumar, *Structured Low-Rank Tensor
Learning* (`arXiv:2305.07967v1`), reusing canonical `PaperLib` carriers `Matrix.nuclearNorm`,
`Matrix.modeUnfold`, `Matrix.modeFold`, `Matrix.modeUnfoldLinearEquiv`, and
`Matrix.tensorTraceNorm`.

## Main declarations

* `Papers.arxiv_2305_07967.modeFiber`, `Papers.arxiv_2305_07967.matInner_modeUnfold`,
  `Papers.arxiv_2305_07967.matInner_modeUnfold_right`,
  `Papers.arxiv_2305_07967.frobeniusInner_modeFold_left`: mode-`k` fibers and Frobenius
  isometry/adjointness identities between `Matrix.modeUnfold` and `Matrix.modeFold`.
* `Papers.arxiv_2305_07967.modeUnfold_modeProd_apply`,
  `Papers.arxiv_2305_07967.modeUnfold_modeEndo`,
  `Papers.arxiv_2305_07967.eq_modeEndo_iff_modeUnfold_eq`: the mode-`k` product unfolding laws
  $\mathrm{unfold}_k(\mathcal{W} \times_k U) = U W_k$ and
  $\mathcal{X} = \mathcal{W} \times_k U \iff X_k = U W_k$.
* `Papers.arxiv_2305_07967.obsProj`, `Papers.arxiv_2305_07967.obsSubspace`: partial observation
  projection $\mathcal{W}_\Omega$ on an index set $\Omega$ and the subspace
  $\mathcal{C} = \{\mathcal{Z} : \mathcal{Z} = \mathcal{Z}_\Omega\}$, with idempotence and
  self-adjointness with respect to `Matrix.frobeniusInner`.
* `Papers.arxiv_2305_07967.matInner`, `Papers.arxiv_2305_07967.matNormSq`,
  `Papers.arxiv_2305_07967.IsUnitTracePSD`, `Papers.arxiv_2305_07967.unitTraceSpectrahedron`:
  matrix Frobenius inner product $\langle A, B \rangle = \mathrm{tr}(A^T B)$, squared Frobenius
  norm, and the spectrahedron $P^d = \{S \in \mathbb{R}^{d \times d} : S \succeq 0,
  \mathrm{tr}(S) = 1\}$.
* `Papers.arxiv_2305_07967.overlappedTraceNormReg`,
  `Papers.arxiv_2305_07967.latentTraceNormReg`,
  `Papers.arxiv_2305_07967.squaredNuclearNormReg`,
  `Papers.arxiv_2305_07967.primalObjective`,
  `Papers.arxiv_2305_07967.rewrittenPrimalObjective`,
  `Papers.arxiv_2305_07967.partialDualObjective`,
  `Papers.arxiv_2305_07967.dualUpperObjectiveG1`,
  `Papers.arxiv_2305_07967.fixedRankInnerObjective`,
  `Papers.arxiv_2305_07967.fixedRankOuterObjective`: low-rank tensor regularizers and primal/dual
  objectives from Sections 1, 3, 4, 5, and Appendix C.

## Source correspondence

* `main_arxiv.tex`, Section 1 (,
  lines 125–138), Section 2 (Notation, lines 149–165), Section 3 (Related Work, lines 186–193),
  Section 4 (, , lines 208–232),
  Section 5 (, ,
  lines 246–256), and Appendix C (lines 660–665).

## Formalization notes

Equation (2) in Section 1 writes the regularizer with weight $1/\lambda_k$ whereas equation (3) in
Section 4 includes the conventional factor $1/(2\lambda_k)$ from [27]; both weights are provided
and related explicitly.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07967

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### 1. Matrix Frobenius inner product, squared norm, nuclear norm, and spectrahedron -/

section MatrixPreliminaries

variable {d T m : Type*} [Fintype d] [Fintype T] [Fintype m]

/-- The Frobenius inner product
$\langle A, B \rangle = \mathrm{tr}(A^T B) = \sum_{i,j} A_{i,j} B_{i,j}$
of two real matrices of shape $d \times T$. -/
def matInner (A B : Matrix d T ℝ) : ℝ := (Aᵀ * B).trace

/-- Definitional expansion of `matInner`. -/
theorem matInner_def (A B : Matrix d T ℝ) : matInner A B = (Aᵀ * B).trace := by rfl

/-- Explicit entrywise sum expansion of `matInner`. -/
theorem matInner_eq_sum (A B : Matrix d T ℝ) :
    matInner A B = ∑ i : d, ∑ j : T, A i j * B i j := by
  rw [matInner_def, Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply]

/-- Symmetry of the matrix Frobenius inner product:
$\langle A, B \rangle = \langle B, A \rangle$. -/
theorem matInner_comm (A B : Matrix d T ℝ) : matInner A B = matInner B A := by
  simp only [matInner_eq_sum, mul_comm]

/-- Left additivity of `matInner`. -/
@[simp] theorem matInner_add_left (A₁ A₂ B : Matrix d T ℝ) :
    matInner (A₁ + A₂) B = matInner A₁ B + matInner A₂ B := by
  rw [matInner_def, matInner_def, matInner_def, transpose_add, Matrix.add_mul, Matrix.trace_add]

/-- Right additivity of `matInner`. -/
@[simp] theorem matInner_add_right (A B₁ B₂ : Matrix d T ℝ) :
    matInner A (B₁ + B₂) = matInner A B₁ + matInner A B₂ := by
  rw [matInner_def, matInner_def, matInner_def, Matrix.mul_add, Matrix.trace_add]

/-- Left scalar linearity of `matInner`. -/
@[simp] theorem matInner_smul_left (c : ℝ) (A B : Matrix d T ℝ) :
    matInner (c • A) B = c * matInner A B := by
  simp [matInner_def]

/-- Right scalar linearity of `matInner`. -/
@[simp] theorem matInner_smul_right (c : ℝ) (A B : Matrix d T ℝ) :
    matInner A (c • B) = c * matInner A B := by
  simp [matInner_def]

/-- Left zero property of `matInner`. -/
@[simp] theorem matInner_zero_left (B : Matrix d T ℝ) : matInner 0 B = 0 := by
  simp [matInner_def]

/-- Right zero property of `matInner`. -/
@[simp] theorem matInner_zero_right (A : Matrix d T ℝ) : matInner A 0 = 0 := by
  simp [matInner_def]

/-- Left negation property of `matInner`. -/
@[simp] theorem matInner_neg_left (A B : Matrix d T ℝ) :
    matInner (-A) B = -matInner A B := by
  simp [matInner_def]

/-- Right negation property of `matInner`. -/
@[simp] theorem matInner_neg_right (A B : Matrix d T ℝ) :
    matInner A (-B) = -matInner A B := by
  simp [matInner_def]

/-- Left subtraction linearity of `matInner`. -/
theorem matInner_sub_left (A₁ A₂ B : Matrix d T ℝ) :
    matInner (A₁ - A₂) B = matInner A₁ B - matInner A₂ B := by
  simp [sub_eq_add_neg]

/-- Right subtraction linearity of `matInner`. -/
theorem matInner_sub_right (A B₁ B₂ : Matrix d T ℝ) :
    matInner A (B₁ - B₂) = matInner A B₁ - matInner A B₂ := by
  simp [sub_eq_add_neg]

/-- Transposition preserves the matrix Frobenius inner product. -/
theorem matInner_transpose (A B : Matrix d T ℝ) :
    matInner Aᵀ Bᵀ = matInner A B := by
  rw [matInner_eq_sum, matInner_eq_sum, Finset.sum_comm]
  rfl

/-- Adjointness of left matrix multiplication with respect to `matInner`:
$\langle M A, B \rangle = \langle A, M^T B \rangle$. -/
theorem matInner_mul_left (M : Matrix m d ℝ) (A : Matrix d T ℝ) (B : Matrix m T ℝ) :
    matInner (M * A) B = matInner A (Mᵀ * B) := by
  simp [matInner_def, transpose_mul, Matrix.mul_assoc]

/-- Adjointness of right matrix multiplication with respect to `matInner`:
$\langle A M, B \rangle = \langle A, B M^T \rangle$. -/
theorem matInner_mul_right (A : Matrix d m ℝ) (M : Matrix m T ℝ) (B : Matrix d T ℝ) :
    matInner (A * M) B = matInner A (B * Mᵀ) := by
  rw [matInner_def, matInner_def, transpose_mul, Matrix.mul_assoc,
    Matrix.trace_mul_comm Mᵀ (Aᵀ * B), Matrix.mul_assoc]

/-- Cyclic trace representation $\langle S X, X \rangle = \mathrm{tr}(S X X^T)$ for a symmetric
matrix $S^T = S$. -/
theorem matInner_symm_mul_self {S : Matrix d d ℝ} (hS : S.IsSymm) (X : Matrix d T ℝ) :
    matInner (S * X) X = (S * (X * Xᵀ)).trace := by
  rw [matInner_def, transpose_mul, hS.eq, Matrix.mul_assoc, Matrix.trace_mul_comm Xᵀ (S * X),
    Matrix.mul_assoc]

/-- The squared Frobenius norm $\|A\|_F^2 = \langle A, A \rangle = \sum_{i,j} A_{i,j}^2$ of a real
matrix $A \in \mathbb{R}^{d \times T}$. -/
def matNormSq (A : Matrix d T ℝ) : ℝ := matInner A A

/-- Definitional expansion of `matNormSq`. -/
theorem matNormSq_def (A : Matrix d T ℝ) : matNormSq A = matInner A A := by rfl

/-- Explicit entrywise sum-of-squares expansion of `matNormSq`. -/
theorem matNormSq_eq_sum_sq (A : Matrix d T ℝ) :
    matNormSq A = ∑ i : d, ∑ j : T, A i j ^ 2 := by
  rw [matNormSq_def, matInner_eq_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ (sq (A i j)).symm

/-- Trace formula `matNormSq A = (Aᵀ * A).trace`. -/
theorem matNormSq_eq_trace_transpose_mul (A : Matrix d T ℝ) :
    matNormSq A = (Aᵀ * A).trace := by rfl

/-- Trace formula `matNormSq A = (A * Aᵀ).trace`. -/
theorem matNormSq_eq_trace_mul_transpose (A : Matrix d T ℝ) :
    matNormSq A = (A * Aᵀ).trace := by
  rw [matNormSq_eq_trace_transpose_mul, Matrix.trace_mul_comm]

/-- Nonnegativity of `matNormSq`. -/
theorem matNormSq_nonneg (A : Matrix d T ℝ) : 0 ≤ matNormSq A := by
  rw [matNormSq_eq_sum_sq]
  exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)

/-- `matNormSq 0 = 0`. -/
@[simp] theorem matNormSq_zero : matNormSq (0 : Matrix d T ℝ) = 0 := by
  simp [matNormSq_def]

/-- `matNormSq (-A) = matNormSq A`. -/
@[simp] theorem matNormSq_neg (A : Matrix d T ℝ) : matNormSq (-A) = matNormSq A := by
  simp [matNormSq_def]

/-- `matNormSq Aᵀ = matNormSq A`. -/
@[simp] theorem matNormSq_transpose (A : Matrix d T ℝ) : matNormSq Aᵀ = matNormSq A :=
  matInner_transpose A A

/-- Homogeneity of `matNormSq` under scalar multiplication: $\|c A\|_F^2 = c^2 \|A\|_F^2$. -/
@[simp] theorem matNormSq_smul (c : ℝ) (A : Matrix d T ℝ) :
    matNormSq (c • A) = c ^ 2 * matNormSq A := by
  rw [matNormSq_def, matInner_smul_left, matInner_smul_right, ← mul_assoc, ← sq, matNormSq_def]

/-- `matNormSq A = 0 ↔ A = 0`. -/
@[simp] theorem matNormSq_eq_zero_iff (A : Matrix d T ℝ) : matNormSq A = 0 ↔ A = 0 := by
  rw [matNormSq_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg (A i j)]
  simp only [Finset.mem_univ, forall_true_left,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (A _ j), sq_eq_zero_iff]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ by subst h; rfl⟩

/-- Expansion of `matNormSq (A + B)`. -/
theorem matNormSq_add (A B : Matrix d T ℝ) :
    matNormSq (A + B) = matNormSq A + 2 * matInner A B + matNormSq B := by
  rw [matNormSq_def, matInner_add_left, matInner_add_right, matInner_add_right,
    matInner_comm B A, ← matNormSq_def, ← matNormSq_def]
  ring

/-- Expansion of `matNormSq (A - B)`. -/
theorem matNormSq_sub (A B : Matrix d T ℝ) :
    matNormSq (A - B) = matNormSq A - 2 * matInner A B + matNormSq B := by
  rw [sub_eq_add_neg, matNormSq_add, matInner_neg_right, matNormSq_neg]
  ring

/-- For a factor matrix $U \in \mathbb{R}^{d \times r}$ and $\Theta = U U^T$,
$\langle M, \Theta M \rangle = \|U^T M\|_F^2$. -/
theorem matInner_mul_transpose_mul_self {r : Type*} [Fintype r]
    (U : Matrix d r ℝ) (M : Matrix d T ℝ) :
    matInner M ((U * Uᵀ) * M) = matNormSq (Uᵀ * M) := by
  rw [matNormSq_def, matInner_def, matInner_def, transpose_mul, transpose_transpose,
    Matrix.mul_assoc, Matrix.mul_assoc]

/-- Cauchy–Schwarz inequality for `matInner`: $\langle A, B \rangle^2 \le \|A\|_F^2 \|B\|_F^2$. -/
theorem sq_matInner_le_mul_matNormSq (A B : Matrix d T ℝ) :
    matInner A B ^ 2 ≤ matNormSq A * matNormSq B := by
  have hA : matNormSq A = ∑ p : d × T, A p.1 p.2 ^ 2 := by
    rw [matNormSq_eq_sum_sq, ← Fintype.sum_prod_type']
  have hB : matNormSq B = ∑ p : d × T, B p.1 p.2 ^ 2 := by
    rw [matNormSq_eq_sum_sq, ← Fintype.sum_prod_type']
  have hAB : matInner A B = ∑ p : d × T, A p.1 p.2 * B p.1 p.2 := by
    rw [matInner_eq_sum, ← Fintype.sum_prod_type']
  rw [hA, hB, hAB]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p : d × T ↦ A p.1 p.2)
    (fun p : d × T ↦ B p.1 p.2)

/-- For a positive-semidefinite matrix $A \succeq 0$ and any matrix $X$,
$\langle A X, X \rangle_F \ge 0$. -/
theorem matInner_posSemidef_mul_self_nonneg {A : Matrix d d ℝ} (hA : A.PosSemidef)
    (X : Matrix d T ℝ) : 0 ≤ matInner (A * X) X := by
  have hcol : matInner (A * X) X =
      ∑ j : T, star (fun i : d ↦ X i j) ⬝ᵥ A.mulVec (fun i : d ↦ X i j) := by
    rw [matInner_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [dotProduct, Matrix.mulVec, Matrix.mul_apply, mul_comm]
  rw [hcol]
  exact Finset.sum_nonneg fun j _ ↦ hA.dotProduct_mulVec_nonneg (fun i : d ↦ X i j)

/-- Predicate for membership in the unit-trace positive-semidefinite spectrahedron
$P^d = \{S \in \mathbb{R}^{d \times d} : S \succeq 0 \wedge \mathrm{tr}(S) = 1\}$ from Lemma 1. -/
def IsUnitTracePSD (Θ : Matrix d d ℝ) : Prop :=
  Θ.PosSemidef ∧ Θ.trace = 1

/-- Definitional expansion of `IsUnitTracePSD`. -/
theorem isUnitTracePSD_def (Θ : Matrix d d ℝ) :
    IsUnitTracePSD Θ ↔ Θ.PosSemidef ∧ Θ.trace = 1 := Iff.rfl

/-- Simplification equivalence for `IsUnitTracePSD`. -/
@[simp, grind =] theorem isUnitTracePSD_iff {Θ : Matrix d d ℝ} :
    IsUnitTracePSD Θ ↔ Θ.PosSemidef ∧ Θ.trace = 1 := Iff.rfl

/-- Every matrix in $P^d$ is positive semidefinite. -/
theorem IsUnitTracePSD.posSemidef {Θ : Matrix d d ℝ} (hΘ : IsUnitTracePSD Θ) :
    Θ.PosSemidef := hΘ.1

/-- Every matrix in $P^d$ is symmetric ($\Theta^T = \Theta$). -/
theorem IsUnitTracePSD.isSymm {Θ : Matrix d d ℝ} (hΘ : IsUnitTracePSD Θ) :
    Θ.IsSymm := hΘ.1.isHermitian

/-- Every matrix in $P^d$ is Hermitian. -/
theorem IsUnitTracePSD.isHermitian {Θ : Matrix d d ℝ} (hΘ : IsUnitTracePSD Θ) :
    Θ.IsHermitian := hΘ.1.isHermitian

/-- Every matrix in $P^d$ has trace $1$. -/
theorem IsUnitTracePSD.trace_eq_one {Θ : Matrix d d ℝ} (hΘ : IsUnitTracePSD Θ) :
    Θ.trace = 1 := hΘ.2

/-- The unit-trace positive-semidefinite spectrahedron
$P^d = \{S \in \mathbb{R}^{d \times d} : S \succeq 0 \wedge \mathrm{tr}(S) = 1\}$. -/
def unitTraceSpectrahedron : Set (Matrix d d ℝ) :=
  {Θ : Matrix d d ℝ | IsUnitTracePSD Θ}

/-- Definitional expansion of `unitTraceSpectrahedron`. -/
theorem unitTraceSpectrahedron_def :
    unitTraceSpectrahedron (d := d) = {Θ : Matrix d d ℝ | IsUnitTracePSD Θ} := by rfl

/-- Membership in `unitTraceSpectrahedron` unfolds to `IsUnitTracePSD`. -/
@[simp, grind =] theorem mem_unitTraceSpectrahedron_iff {Θ : Matrix d d ℝ} :
    Θ ∈ unitTraceSpectrahedron ↔ IsUnitTracePSD Θ := by rfl

/-- For any nonempty index type `d`, the spectrahedron `unitTraceSpectrahedron` is nonempty
(witnessed by $\Theta = e_{i_0} e_{i_0}^T$). -/
theorem unitTraceSpectrahedron_nonempty [Nonempty d] :
    (unitTraceSpectrahedron (d := d)).Nonempty := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty d›
  let U : Matrix d (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = i₀ then 1 else 0
  refine ⟨U * Uᴴ, (mem_unitTraceSpectrahedron_iff).mpr
    ⟨Matrix.posSemidef_self_mul_conjTranspose U, ?_⟩⟩
  simp [Matrix.trace, Matrix.mul_apply, U]

end MatrixPreliminaries

/-! ### 2. Tensor fibers, mode-`k` unfolding/folding, and mode-`k` product laws (Section 2) -/

section TensorOperations

variable {K : ℕ} {n : Fin K → ℕ} {R : Type*}

/-- The mode-`k` fiber $w_{i_1,\ldots,i_{k-1},:,i_{k+1},\ldots,i_K} \in \mathbb{R}^{n_k}$ of a
coordinate tensor $\mathcal{W} \in \mathbb{R}^{n_1 \times \cdots \times n_K}$ obtained by fixing all
indices except mode $k$ (Section 2, line 159). -/
def modeFiber (k : Fin K) (W : ((j : Fin K) → Fin (n j)) → R)
    (rest : (j : {j : Fin K // j ≠ k}) → Fin (n j)) : Fin (n k) → R :=
  fun i_k ↦ W fun j ↦ if h : j = k then h ▸ i_k else rest ⟨j, h⟩

/-- Definitional expansion of `modeFiber`. -/
theorem modeFiber_def (k : Fin K) (W : ((j : Fin K) → Fin (n j)) → R)
    (rest : (j : {j : Fin K // j ≠ k}) → Fin (n j)) :
    modeFiber k W rest = fun i_k ↦ W fun j ↦ if h : j = k then h ▸ i_k else rest ⟨j, h⟩ := by rfl

/-- Entrywise evaluation of `modeFiber`, matching the columns of `Matrix.modeUnfold k W`. -/
@[simp, grind =] theorem modeFiber_apply (k : Fin K) (W : ((j : Fin K) → Fin (n j)) → R)
    (rest : (j : {j : Fin K // j ≠ k}) → Fin (n j)) (i_k : Fin (n k)) :
    modeFiber k W rest i_k = Matrix.modeUnfold k W i_k rest := by rfl

/-- Mode-`k` unfolding of the zero tensor is zero. -/
theorem modeUnfold_zero [Zero R] (k : Fin K) :
    Matrix.modeUnfold k (0 : ((j : Fin K) → Fin (n j)) → R) = 0 := by rfl

/-- Mode-`k` unfolding of a sum of tensors is the sum of their unfoldings. -/
theorem modeUnfold_add [Add R] (k : Fin K)
    (W₁ W₂ : ((j : Fin K) → Fin (n j)) → R) :
    Matrix.modeUnfold k (W₁ + W₂) = Matrix.modeUnfold k W₁ + Matrix.modeUnfold k W₂ := by rfl

/-- Mode-`k` unfolding of a difference of tensors is the difference of their unfoldings. -/
theorem modeUnfold_sub [Sub R] (k : Fin K)
    (W₁ W₂ : ((j : Fin K) → Fin (n j)) → R) :
    Matrix.modeUnfold k (W₁ - W₂) = Matrix.modeUnfold k W₁ - Matrix.modeUnfold k W₂ := by rfl

/-- Mode-`k` unfolding commutes with scalar multiplication. -/
theorem modeUnfold_smul {S : Type*} [SMul S R] (k : Fin K) (c : S)
    (W : ((j : Fin K) → Fin (n j)) → R) :
    Matrix.modeUnfold k (c • W) = c • Matrix.modeUnfold k W := by rfl

/-- Mode-`k` unfolding commutes with finite sums. -/
theorem modeUnfold_sum {α : Type*} [AddCommMonoid R] (k : Fin K) (s : Finset α)
    (W : α → ((j : Fin K) → Fin (n j)) → R) :
    Matrix.modeUnfold k (∑ a ∈ s, W a) = ∑ a ∈ s, Matrix.modeUnfold k (W a) := by
  ext i_k rest
  simp [Matrix.sum_apply]

/-- Mode-`k` unfolding is a Frobenius inner-product isometry:
$\langle \mathrm{unfold}_k(\mathcal{W}), \mathrm{unfold}_k(\mathcal{U}) \rangle_F =
\langle \mathcal{W}, \mathcal{U} \rangle$. -/
theorem matInner_modeUnfold (k : Fin K) (W U : ((j : Fin K) → Fin (n j)) → ℝ) :
    matInner (Matrix.modeUnfold k W) (Matrix.modeUnfold k U) = Matrix.frobeniusInner W U := by
  rw [matInner_eq_sum]
  exact Matrix.frobeniusInner_modeUnfold k W U

/-- Adjointness of `Matrix.modeUnfold k` and `Matrix.modeFold k` with respect to the Frobenius
inner products (used in Appendix B equation (22), line 639):
$\langle \Lambda_k, W_k \rangle_F = \langle \mathrm{fold}_k(\Lambda_k), \mathcal{W} \rangle$. -/
theorem matInner_modeUnfold_right (k : Fin K)
    (Λ : Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (W : ((j : Fin K) → Fin (n j)) → ℝ) :
    matInner Λ (Matrix.modeUnfold k W) = Matrix.frobeniusInner (Matrix.modeFold k Λ) W := by
  simpa only [Matrix.modeUnfold_modeFold] using matInner_modeUnfold k (Matrix.modeFold k Λ) W

/-- Dual form of unfolding/folding adjointness:
$\langle \mathrm{fold}_k(\Lambda_k), \mathcal{W} \rangle = \langle \Lambda_k, W_k \rangle_F$. -/
theorem frobeniusInner_modeFold_left (k : Fin K)
    (Λ : Matrix (Fin (n k)) ((j : {j : Fin K // j ≠ k}) → Fin (n j)) ℝ)
    (W : ((j : Fin K) → Fin (n j)) → ℝ) :
    Matrix.frobeniusInner (Matrix.modeFold k Λ) W = matInner Λ (Matrix.modeUnfold k W) :=
  (matInner_modeUnfold_right k Λ W).symm

/-- Mode-`k` unfolding preserves the squared Frobenius norm:
$\|\mathrm{unfold}_k(\mathcal{W})\|_F^2 = \|\mathcal{W}\|^2$. -/
theorem matNormSq_modeUnfold (k : Fin K) (W : ((j : Fin K) → Fin (n j)) → ℝ) :
    matNormSq (Matrix.modeUnfold k W) = Matrix.frobeniusNorm W ^ 2 := by
  rw [matNormSq_def, matInner_modeUnfold, Matrix.sq_frobeniusNorm]

/-- Mode-`k` unfolding of a square mode-`k` product $\mathcal{W} \times_k \Theta_k$
(`Matrix.modeEndo k Θ W`) is the matrix product $\Theta_k W_k$ (Section 2, line 163). -/
theorem modeUnfold_modeEndo [CommSemiring R] (k : Fin K)
    (Θ : Matrix (Fin (n k)) (Fin (n k)) R) (W : ((j : Fin K) → Fin (n j)) → R) :
    Matrix.modeUnfold k (Matrix.modeEndo k Θ W) = Θ * Matrix.modeUnfold k W := by
  ext i_k rest
  simp only [Matrix.modeUnfold_apply, Matrix.modeEndo_apply, ↓reduceDIte, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2; ext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Equivalently, folding $\Theta_k W_k$ along mode $k$ gives $\mathcal{W} \times_k \Theta_k$. -/
theorem modeFold_mul_modeUnfold [CommSemiring R] (k : Fin K)
    (Θ : Matrix (Fin (n k)) (Fin (n k)) R) (W : ((j : Fin K) → Fin (n j)) → R) :
    Matrix.modeFold k (Θ * Matrix.modeUnfold k W) = Matrix.modeEndo k Θ W := by
  rw [← modeUnfold_modeEndo, Matrix.modeFold_modeUnfold]

/-- Matrix–tensor mode-`k` product characterization (Section 2, line 163):
$\mathcal{X} = \mathcal{W} \times_k \Theta_k \iff X_k = \Theta_k W_k$. -/
theorem eq_modeEndo_iff_modeUnfold_eq [CommSemiring R] (k : Fin K)
    (Θ : Matrix (Fin (n k)) (Fin (n k)) R) (X W : ((j : Fin K) → Fin (n j)) → R) :
    X = Matrix.modeEndo k Θ W ↔ Matrix.modeUnfold k X = Θ * Matrix.modeUnfold k W := by
  constructor
  · rintro rfl; exact modeUnfold_modeEndo k Θ W
  · intro h
    calc X = Matrix.modeFold k (Matrix.modeUnfold k X) := (Matrix.modeFold_modeUnfold k X).symm
      _ = Matrix.modeFold k (Θ * Matrix.modeUnfold k W) := by rw [h]
      _ = Matrix.modeEndo k Θ W := modeFold_mul_modeUnfold k Θ W

/-- Rectangular mode-`k` product unfolding law (Section 2, line 163): for a rectangular matrix
$U \in \mathbb{R}^{m \times n_k}$, the mode-`k` unfolding of $\mathcal{W} \times_k U$
(`Matrix.modeProd k U W`) equals $U W_k$ up to the canonical column cast on modes $j \ne k$. -/
theorem modeUnfold_modeProd_apply [CommSemiring R] (k : Fin K) {m : ℕ}
    (U : Matrix (Fin m) (Fin (n k)) R) (W : ((j : Fin K) → Fin (n j)) → R)
    (i_k : Fin (Function.update n k m k))
    (rest : (j : {j : Fin K // j ≠ k}) → Fin (Function.update n k m j.1)) :
    Matrix.modeUnfold k (Matrix.modeProd k U W) i_k rest =
      (U * Matrix.modeUnfold k W) (Fin.cast (Function.update_self k m n) i_k)
        (fun j ↦ Fin.cast (Function.update_of_ne j.2 m n) (rest j)) := by
  simp only [Matrix.modeUnfold_apply, Matrix.modeProd_apply, ↓reduceDIte, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  congr 2; ext j
  by_cases h : j = k
  · subst h; simp [Matrix.updateModeIndex_same]
  · simp [Matrix.updateModeIndex_ne h, h]

end TensorOperations

/-! ### 3. Partial observations $\mathcal{W}_\Omega$ and subspace $\mathcal{C}$ (Sections 1 & 4) -/

section PartialObservations

variable {K : ℕ} {n : Fin K → ℕ}

/-- Partial observation projection $\mathcal{W}_\Omega$ of a tensor
$\mathcal{W} \in \mathbb{R}^{n_1 \times \cdots \times n_K}$ onto an observed index set
$\Omega \subseteq \prod_{k=1}^K \mathrm{Fin}(n_k)$, keeping entries in $\Omega$ and zeroing
unobserved entries (Section 1, line 132; Section 4, line 225). -/
def obsProj (Ω : Set ((k : Fin K) → Fin (n k)))
    (W : ((k : Fin K) → Fin (n k)) → ℝ) : ((k : Fin K) → Fin (n k)) → ℝ :=
  fun i ↦ @ite ℝ (i ∈ Ω) (Classical.propDecidable (i ∈ Ω)) (W i) 0

/-- Definitional expansion of `obsProj`. -/
theorem obsProj_def (Ω : Set ((k : Fin K) → Fin (n k)))
    (W : ((k : Fin K) → Fin (n k)) → ℝ) (i : (k : Fin K) → Fin (n k)) :
    obsProj Ω W i =
      @ite ℝ (i ∈ Ω) (Classical.propDecidable (i ∈ Ω)) (W i) 0 := by rfl

/-- Evaluation of `obsProj Ω W` at an observed index $i \in \Omega$. -/
@[simp] theorem obsProj_apply_of_mem {Ω : Set ((k : Fin K) → Fin (n k))}
    (W : ((k : Fin K) → Fin (n k)) → ℝ) {i : (k : Fin K) → Fin (n k)} (hi : i ∈ Ω) :
    obsProj Ω W i = W i := by
  simp [obsProj_def, hi]

/-- Evaluation of `obsProj Ω W` at an unobserved index $i \notin \Omega$. -/
@[simp] theorem obsProj_apply_of_notMem {Ω : Set ((k : Fin K) → Fin (n k))}
    (W : ((k : Fin K) → Fin (n k)) → ℝ) {i : (k : Fin K) → Fin (n k)} (hi : i ∉ Ω) :
    obsProj Ω W i = 0 := by
  simp [obsProj_def, hi]

/-- `obsProj Ω 0 = 0`. -/
@[simp] theorem obsProj_zero (Ω : Set ((k : Fin K) → Fin (n k))) :
    obsProj Ω (0 : ((k : Fin K) → Fin (n k)) → ℝ) = 0 := by
  ext i; simp [obsProj_def]

/-- `obsProj Ω` is additive: $(\mathcal{W}_1 + \mathcal{W}_2)_\Omega =
(\mathcal{W}_1)_\Omega + (\mathcal{W}_2)_\Omega$. -/
@[simp] theorem obsProj_add (Ω : Set ((k : Fin K) → Fin (n k)))
    (W₁ W₂ : ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω (W₁ + W₂) = obsProj Ω W₁ + obsProj Ω W₂ := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- `obsProj Ω` commutes with negation. -/
@[simp] theorem obsProj_neg (Ω : Set ((k : Fin K) → Fin (n k)))
    (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω (-W) = -obsProj Ω W := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- `obsProj Ω` commutes with subtraction. -/
@[simp] theorem obsProj_sub (Ω : Set ((k : Fin K) → Fin (n k)))
    (W₁ W₂ : ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω (W₁ - W₂) = obsProj Ω W₁ - obsProj Ω W₂ := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- `obsProj Ω` commutes with scalar multiplication. -/
@[simp] theorem obsProj_smul (Ω : Set ((k : Fin K) → Fin (n k))) (c : ℝ)
    (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω (c • W) = c • obsProj Ω W := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- `obsProj Ω` commutes with finite sums. -/
theorem obsProj_sum {α : Type*} (Ω : Set ((k : Fin K) → Fin (n k))) (s : Finset α)
    (W : α → ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω (∑ a ∈ s, W a) = ∑ a ∈ s, obsProj Ω (W a) := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- Idempotence of partial observation projection: $(\mathcal{W}_\Omega)_\Omega =
\mathcal{W}_\Omega$. -/
@[simp] theorem obsProj_obsProj (Ω : Set ((k : Fin K) → Fin (n k)))
    (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω (obsProj Ω W) = obsProj Ω W := by
  ext i
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- Self-adjointness of `obsProj Ω` with respect to `Matrix.frobeniusInner`:
$\langle \mathcal{Z}_\Omega, \mathcal{W} \rangle =
\langle \mathcal{Z}, \mathcal{W}_\Omega \rangle$. -/
theorem frobeniusInner_obsProj_left (Ω : Set ((k : Fin K) → Fin (n k)))
    (Z W : ((k : Fin K) → Fin (n k)) → ℝ) :
    Matrix.frobeniusInner (obsProj Ω Z) W = Matrix.frobeniusInner Z (obsProj Ω W) := by
  simp only [Matrix.frobeniusInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i ∈ Ω <;> simp [hi]

/-- Idempotent inner-product property:
$\langle \mathcal{Z}_\Omega, \mathcal{W}_\Omega \rangle =
\langle \mathcal{Z}_\Omega, \mathcal{W} \rangle$. -/
theorem frobeniusInner_obsProj_both (Ω : Set ((k : Fin K) → Fin (n k)))
    (Z W : ((k : Fin K) → Fin (n k)) → ℝ) :
    Matrix.frobeniusInner (obsProj Ω Z) (obsProj Ω W) =
      Matrix.frobeniusInner (obsProj Ω Z) W := by
  rw [← frobeniusInner_obsProj_left, obsProj_obsProj]

/-- The observation-supported tensor set
$\mathcal{C} = \{\mathcal{Z} \in \mathbb{R}^{n_1 \times \cdots \times n_K} :
\mathcal{Z} = \mathcal{Z}_\Omega\}$ from Theorem 2 (, line 225). -/
def obsSubspace (Ω : Set ((k : Fin K) → Fin (n k))) :
    Set (((k : Fin K) → Fin (n k)) → ℝ) :=
  {Z | Z = obsProj Ω Z}

/-- Definitional expansion of `obsSubspace`. -/
theorem obsSubspace_def (Ω : Set ((k : Fin K) → Fin (n k))) :
    obsSubspace Ω = {Z | Z = obsProj Ω Z} := by rfl

/-- Membership in `obsSubspace Ω` iff `Z = obsProj Ω Z`. -/
@[simp, grind =] theorem mem_obsSubspace_iff {Ω : Set ((k : Fin K) → Fin (n k))}
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} :
    Z ∈ obsSubspace Ω ↔ Z = obsProj Ω Z := Iff.rfl

/-- Characterization of `obsSubspace Ω` by vanishing outside $\Omega$. -/
theorem mem_obsSubspace_iff_forall_notMem {Ω : Set ((k : Fin K) → Fin (n k))}
    {Z : ((k : Fin K) → Fin (n k)) → ℝ} :
    Z ∈ obsSubspace Ω ↔ ∀ i ∉ Ω, Z i = 0 := by
  rw [mem_obsSubspace_iff]
  constructor
  · intro hZ i hi
    rw [hZ, obsProj_apply_of_notMem _ hi]
  · intro h
    ext i
    by_cases hi : i ∈ Ω
    · simp [hi]
    · simp [hi, h i hi]

/-- The zero tensor belongs to `obsSubspace Ω`. -/
theorem zero_mem_obsSubspace (Ω : Set ((k : Fin K) → Fin (n k))) :
    (0 : ((k : Fin K) → Fin (n k)) → ℝ) ∈ obsSubspace Ω := by
  simp

/-- For any tensor `W`, `obsProj Ω W` belongs to `obsSubspace Ω`. -/
theorem obsProj_mem_obsSubspace (Ω : Set ((k : Fin K) → Fin (n k)))
    (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    obsProj Ω W ∈ obsSubspace Ω := by
  simp

/-- For $\mathcal{Z} \in \mathcal{C}$, $\langle \mathcal{Z}, \mathcal{W} \rangle =
\langle \mathcal{Z}, \mathcal{W}_\Omega \rangle$ (step `(*)` in Appendix B equation (22),
line 641). -/
theorem frobeniusInner_eq_obsProj_right_of_mem_obsSubspace
    {Ω : Set ((k : Fin K) → Fin (n k))} {Z : ((k : Fin K) → Fin (n k)) → ℝ}
    (hZ : Z ∈ obsSubspace Ω) (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    Matrix.frobeniusInner Z W = Matrix.frobeniusInner Z (obsProj Ω W) := by
  have hZ' : Z = obsProj Ω Z := mem_obsSubspace_iff.mp hZ
  calc Matrix.frobeniusInner Z W
      = Matrix.frobeniusInner (obsProj Ω Z) W := by rw [← hZ']
    _ = Matrix.frobeniusInner Z (obsProj Ω W) := frobeniusInner_obsProj_left Ω Z W

end PartialObservations

/-! ### 4. Low-rank tensor regularizers and primal formulations (Sections 1, 3, 4 & 5) -/

section PrimalFormulations

variable {K : ℕ} {n : Fin K → ℕ}

/-- The overlapped trace-norm regularizer $R_{\mathrm{overlap}}(\mathcal{W}) =
\sum_{k=1}^K \|W_k\|_*$ discussed in Section 3 (line 189), reusing canonical
`Matrix.tensorTraceNorm` with unit mode weights. -/
def overlappedTraceNormReg (W : ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  Matrix.tensorTraceNorm (fun _ ↦ 1) W

/-- Definitional expansion of `overlappedTraceNormReg`. -/
theorem overlappedTraceNormReg_def (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    overlappedTraceNormReg W = Matrix.tensorTraceNorm (fun _ ↦ 1) W := by rfl

/-- `overlappedTraceNormReg` equals the sum of mode-`k` matrix nuclear norms
$\sum_{k=1}^K \|W_k\|_*$. -/
theorem overlappedTraceNormReg_eq_sum_nuclearNorm (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    overlappedTraceNormReg W = ∑ k : Fin K, Matrix.nuclearNorm (Matrix.modeUnfold k W) := by
  rw [overlappedTraceNormReg_def, Matrix.tensorTraceNorm_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [one_mul, Matrix.traceNorm_eq_nuclear, Matrix.nuclearNorm_def]

/-- The latent trace-norm regularizer $R_{\mathrm{latent}}(\mathcal{W}) =
\inf_{\sum_{k=1}^K \mathcal{W}^{(k)} = \mathcal{W}} \sum_{k=1}^K \|W_k^{(k)}\|_*$ discussed in
Section 3 (lines 190–192). -/
def latentTraceNormReg (W : ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  sInf {r : ℝ | ∃ W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ,
    (∑ k : Fin K, W_comp k) = W ∧
      r = ∑ k : Fin K, Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k))}

/-- Definitional expansion of `latentTraceNormReg`. -/
theorem latentTraceNormReg_def (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    latentTraceNormReg W =
      sInf {r : ℝ | ∃ W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ,
        (∑ k : Fin K, W_comp k) = W ∧
          r = ∑ k : Fin K, Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k))} := by rfl

/-- The squared mode-$k$ nuclear-norm regularizer
$R_{1/2}(\mathcal{W}^{(1)}, \dots, \mathcal{W}^{(K)}) =
\sum_{k=1}^K \frac{1}{2\lambda_k} \|W_k^{(k)}\|_*^2$ matching equation (3) via Lemma 1. -/
def squaredNuclearNormReg (lam : Fin K → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  ∑ k : Fin K, (1 / (2 * lam k)) * Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k)) ^ 2

/-- Definitional expansion of `squaredNuclearNormReg`. -/
theorem squaredNuclearNormReg_def (lam : Fin K → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    squaredNuclearNormReg lam W_comp =
      ∑ k : Fin K, (1 / (2 * lam k)) *
        Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k)) ^ 2 := by rfl

/-- The unhalved squared nuclear-norm regularizer
$R_1(\mathcal{W}^{(1)}, \dots, \mathcal{W}^{(K)}) =
\sum_{k=1}^K \frac{1}{\lambda_k} \|W_k^{(k)}\|_*^2$ written in display equation (2) (Section 1,
line 137). -/
def unhalvedSquaredNuclearNormReg (lam : Fin K → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  ∑ k : Fin K, (1 / lam k) * Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k)) ^ 2

/-- Definitional expansion of `unhalvedSquaredNuclearNormReg`. -/
theorem unhalvedSquaredNuclearNormReg_def (lam : Fin K → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    unhalvedSquaredNuclearNormReg lam W_comp =
      ∑ k : Fin K, (1 / lam k) *
        Matrix.nuclearNorm (Matrix.modeUnfold k (W_comp k)) ^ 2 := by rfl

/-- Scaling equivalence between display equation (2) (`unhalvedSquaredNuclearNormReg`) and
equation (3) (`squaredNuclearNormReg`):
$R_{1/2}(\lambda, \mathcal{W}) = \frac{1}{2} R_1(\lambda, \mathcal{W})$. -/
theorem squaredNuclearNormReg_eq_half_unhalved (lam : Fin K → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    squaredNuclearNormReg lam W_comp =
      (1 / 2 : ℝ) * unhalvedSquaredNuclearNormReg lam W_comp := by
  rw [squaredNuclearNormReg_def, unhalvedSquaredNuclearNormReg_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- The primal objective function of equation (1) (, Section 1,
line 128) for a decomposition $\mathcal{W} = \sum_{k=1}^K \mathcal{W}^{(k)}$:
$$C \left\|\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega - \mathcal{Y}_\Omega\right\|^2 +
\sum_{k=1}^K \frac{1}{2\lambda_k} \|W_k^{(k)}\|_*^2.$$ -/
def primalObjective (C : ℝ) (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
    squaredNuclearNormReg lam W_comp

/-- Definitional expansion of `primalObjective`. -/
theorem primalObjective_def (C : ℝ) (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    primalObjective C lam Ω Y_Ω W_comp =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
        squaredNuclearNormReg lam W_comp := by rfl

/-- The rewritten primal objective function of equation (3) (,
Section 4, line 215):
$$C \left\|\left(\sum_{k=1}^K \mathcal{W}^{(k)}\right)_\Omega - \mathcal{Y}_\Omega\right\|^2 +
\sum_{k=1}^K \frac{1}{2\lambda_k} \langle \Theta_k^\dagger W_k^{(k)}, W_k^{(k)} \rangle_F.$$ -/
def rewrittenPrimalObjective (C : ℝ) (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
    ∑ k : Fin K, (1 / (2 * lam k)) *
      matInner ((Θ k).hermitianPseudoInverse * Matrix.modeUnfold k (W_comp k))
        (Matrix.modeUnfold k (W_comp k))

/-- Definitional expansion of `rewrittenPrimalObjective`. -/
theorem rewrittenPrimalObjective_def (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
        ∑ k : Fin K, (1 / (2 * lam k)) *
          matInner ((Θ k).hermitianPseudoInverse * Matrix.modeUnfold k (W_comp k))
            (Matrix.modeUnfold k (W_comp k)) := by rfl

/-- Structural inequality constraint $A(\mathcal{W}) \ge 0$ in $\mathbb{R}^m$ for the sum tensor
$\mathcal{W} = \sum_{k=1}^K \mathcal{W}^{(k)}$ (equations (1) and (3), ,
). -/
def IsStructurallyFeasible {m : Type*} (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : Prop :=
  0 ≤ A (∑ k : Fin K, W_comp k)

/-- Definitional expansion of `IsStructurallyFeasible`. -/
theorem isStructurallyFeasible_def {m : Type*}
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    IsStructurallyFeasible A W_comp ↔ 0 ≤ A (∑ k : Fin K, W_comp k) := Iff.rfl

/-- Simplification equivalence for `IsStructurallyFeasible`. -/
@[simp, grind =] theorem isStructurallyFeasible_iff {m : Type*}
    {A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ)}
    {W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ} :
    IsStructurallyFeasible A W_comp ↔ 0 ≤ A (∑ k : Fin K, W_comp k) := Iff.rfl

/-- Adjointness predicate $\langle s, A(\mathcal{W}) \rangle = \langle A^*(s), \mathcal{W} \rangle$
for the linear structural constraint operator $A : \mathbb{R}^{n_1 \times \cdots \times n_K} \to
\mathbb{R}^m$ and its adjoint $A^* : \mathbb{R}^m \to \mathbb{R}^{n_1 \times \cdots \times n_K}$
(Appendix B, line 615). -/
def IsStructuralAdjoint {m : Type*} [Fintype m]
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)) : Prop :=
  ∀ (s : m → ℝ) (W : ((k : Fin K) → Fin (n k)) → ℝ),
    s ⬝ᵥ A W = Matrix.frobeniusInner (A_adj s) W

/-- Definitional expansion of `IsStructuralAdjoint`. -/
theorem isStructuralAdjoint_def {m : Type*} [Fintype m]
    (A : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (m → ℝ))
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ)) :
    IsStructuralAdjoint A A_adj ↔
      ∀ (s : m → ℝ) (W : ((k : Fin K) → Fin (n k)) → ℝ),
        s ⬝ᵥ A W = Matrix.frobeniusInner (A_adj s) W := Iff.rfl

/-- The partial dual minimax objective function from Theorem 2 (,
, line 223):
$$\langle \mathcal{Z}, \mathcal{Y}_\Omega \rangle - \frac{1}{4C} \|\mathcal{Z}\|^2 -
\sum_{k=1}^K \frac{\lambda_k}{2}
\langle Z_k + (A^*(s))_k, \Theta_k [Z_k + (A^*(s))_k] \rangle_F.$$ -/
def partialDualObjective {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) : ℝ :=
  Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
    ∑ k : Fin K, (lam k / 2) *
      matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
        (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))

/-- Definitional expansion of `partialDualObjective`. -/
theorem partialDualObjective_def {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    partialDualObjective C lam Y_Ω A_adj Θ Z s =
      Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
        ∑ k : Fin K, (lam k / 2) *
          matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
            (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))) := by rfl

/-- The outer dual minimax objective $G_1(\Theta) =
\sup_{\mathcal{Z} \in \mathcal{C}(\Omega),\, s \in S_{\mathrm{dom}}}
\mathrm{partialDualObjective}(C, \lambda, \mathcal{Y}_\Omega, A^*, \Theta, \mathcal{Z}, s)$
from Theorem 2 and Appendix C (line 663). Parameterizing over
`S_dom` uniformly captures both the dual nonnegative orthant $\{s : s \ge 0\}$ (inequality
constraints $A(\mathcal{W}) \ge 0$) and $\mathbb{R}^m$ (equality constraints $A(\mathcal{W}) = 0$).
-/
def dualUpperObjectiveG1 {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ) : ℝ :=
  sSup ((fun p : (((k : Fin K) → Fin (n k)) → ℝ) × (m → ℝ) ↦
    partialDualObjective C lam Y_Ω A_adj Θ p.1 p.2) '' (obsSubspace Ω ×ˢ S_dom))

/-- Definitional expansion of `dualUpperObjectiveG1`. -/
theorem dualUpperObjectiveG1_def {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ) :
    dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom Θ =
      sSup ((fun p : (((k : Fin K) → Fin (n k)) → ℝ) × (m → ℝ) ↦
        partialDualObjective C lam Y_Ω A_adj Θ p.1 p.2) '' (obsSubspace Ω ×ˢ S_dom)) := by rfl

/-- Uniform quadratic upper bound on `partialDualObjective`: whenever $C > 0$, $\lambda_k \ge 0$,
and $\Theta_k \succeq 0$,
$\mathrm{partialDualObjective}(C, \lambda, \mathcal{Y}_\Omega, A^*, \Theta, \mathcal{Z}, s)
\le C \|\mathcal{Y}_\Omega\|^2$ for all $(\mathcal{Z}, s)$. -/
theorem partialDualObjective_le_quad_bound {m : Type*} {C : ℝ} (hC : 0 < C)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).PosSemidef)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    partialDualObjective C lam Y_Ω A_adj Θ Z s ≤ C * Matrix.frobeniusNorm Y_Ω ^ 2 := by
  have hquad : Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 ≤
      C * Matrix.frobeniusNorm Y_Ω ^ 2 := by
    have hsq : 0 ≤ (1 / (4 * C)) * Matrix.frobeniusNorm (Z - (2 * C) • Y_Ω) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hexp : (1 / (4 * C)) * Matrix.frobeniusNorm (Z - (2 * C) • Y_Ω) ^ 2 =
        (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 - Matrix.frobeniusInner Z Y_Ω +
          C * Matrix.frobeniusNorm Y_Ω ^ 2 := by
      have hCne : C ≠ 0 := hC.ne'
      simp only [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def, Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp [hCne]
      ring
    linarith
  have hpen : 0 ≤ ∑ k : Fin K, (lam k / 2) *
      matInner (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))
        (Θ k * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))) := by
    refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (div_nonneg (hlam k) zero_le_two) ?_
    rw [matInner_comm]
    exact matInner_posSemidef_mul_self_nonneg (hΘ k) _
  rw [partialDualObjective_def]
  linarith

/-- Whenever $C > 0$, $\lambda_k \ge 0$, and $\Theta_k \succeq 0$, the image of
`partialDualObjective` over `obsSubspace Ω ×ˢ S_dom` is bounded above by
$C \|\mathcal{Y}_\Omega\|^2$. -/
theorem bddAbove_partialDualObjective_image {m : Type*} {C : ℝ} (hC : 0 < C)
    {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 ≤ lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    {Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ}
    (hΘ : ∀ k : Fin K, (Θ k).PosSemidef) :
    BddAbove ((fun p : (((k : Fin K) → Fin (n k)) → ℝ) × (m → ℝ) ↦
      partialDualObjective C lam Y_Ω A_adj Θ p.1 p.2) '' (obsSubspace Ω ×ˢ S_dom)) := by
  refine ⟨C * Matrix.frobeniusNorm Y_Ω ^ 2, ?_⟩
  rintro _ ⟨⟨Z, s⟩, _, rfl⟩
  exact partialDualObjective_le_quad_bound hC hlam Y_Ω A_adj hΘ Z s

/-- When $(\hat{\mathcal{Z}}, \hat{s}) \in \mathcal{C}(\Omega) \times S_{\mathrm{dom}}$ maximizes
`partialDualObjective` at $\Theta$, `dualUpperObjectiveG1` attains its value at
$(\hat{\mathcal{Z}}, \hat{s})$. -/
theorem dualUpperObjectiveG1_eq_of_isMax {m : Type*} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    {Z_hat : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat : m → ℝ}
    (hZ : Z_hat ∈ obsSubspace Ω) (hs : s_hat ∈ S_dom)
    (hmax : ∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → s' ∈ S_dom →
      partialDualObjective C lam Y_Ω A_adj Θ Z' s' ≤
        partialDualObjective C lam Y_Ω A_adj Θ Z_hat s_hat) :
    dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom Θ =
      partialDualObjective C lam Y_Ω A_adj Θ Z_hat s_hat := by
  rw [dualUpperObjectiveG1_def]
  refine IsGreatest.csSup_eq ⟨⟨(Z_hat, s_hat), ⟨hZ, hs⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨Z', s'⟩, ⟨hZ', hs'⟩, rfl⟩
  exact hmax Z' s' hZ' hs'

/-- The $k$-th summand $\bar{\mathcal{W}}^{(k)} = \lambda_k (\bar{\mathcal{Z}} + A^*(\bar{s}))
\times_k \bar{\Theta}_k$ in the primal-dual reconstruction formula (5)
(, line 230). -/
def primalDualComponent {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    ((j : Fin K) → Fin (n j)) → ℝ :=
  lam k • Matrix.modeEndo k (Θ k) (Z + A_adj s)

/-- Definitional expansion of `primalDualComponent`. -/
theorem primalDualComponent_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) (k : Fin K) :
    primalDualComponent lam A_adj Θ Z s k =
      lam k • Matrix.modeEndo k (Θ k) (Z + A_adj s) := by rfl

/-- The primal-dual optimal tensor reconstruction formula (5) (,
Theorem 2, line 230):
$$\bar{\mathcal{W}} = \sum_{k=1}^K \lambda_k (\bar{\mathcal{Z}} + A^*(\bar{s})) \times_k
\bar{\Theta}_k.$$ -/
def primalDualReconstruction {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    ((j : Fin K) → Fin (n j)) → ℝ :=
  ∑ k : Fin K, primalDualComponent lam A_adj Θ Z s k

/-- Definitional expansion of `primalDualReconstruction`. -/
theorem primalDualReconstruction_def {m : Type*} (lam : Fin K → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (Θ : (k : Fin K) → Matrix (Fin (n k)) (Fin (n k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    primalDualReconstruction lam A_adj Θ Z s =
      ∑ k : Fin K, primalDualComponent lam A_adj Θ Z s k := by rfl

/-- Unit Frobenius-norm sphere predicate $U \in S_r^d = \{U \in \mathbb{R}^{d \times r} :
\|U\|_F = 1\}$ (equivalently $\|U\|_F^2 = 1$, Section 5, line 250). -/
def IsUnitFrobenius {d r : Type*} [Fintype d] [Fintype r] (U : Matrix d r ℝ) : Prop :=
  matNormSq U = 1

/-- Definitional expansion of `IsUnitFrobenius`. -/
theorem isUnitFrobenius_def {d r : Type*} [Fintype d] [Fintype r] (U : Matrix d r ℝ) :
    IsUnitFrobenius U ↔ matNormSq U = 1 := Iff.rfl

/-- Simplification equivalence for `IsUnitFrobenius`. -/
@[simp, grind =] theorem isUnitFrobenius_iff {d r : Type*} [Fintype d] [Fintype r]
    {U : Matrix d r ℝ} : IsUnitFrobenius U ↔ matNormSq U = 1 := Iff.rfl

/-- Feasibility predicate $U = (U_1, \dots, U_K) \in S_{r_1}^{n_1} \times \cdots \times
S_{r_K}^{n_K}$ for the outer manifold optimization problem (6)
(, Section 5, line 248). -/
def IsManifoldFeasible {r : Fin K → ℕ}
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) : Prop :=
  ∀ k : Fin K, IsUnitFrobenius (U k)

/-- Definitional expansion of `IsManifoldFeasible`. -/
theorem isManifoldFeasible_def {r : Fin K → ℕ}
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    IsManifoldFeasible U ↔ ∀ k : Fin K, IsUnitFrobenius (U k) := Iff.rfl

/-- Fixed-rank factorized matrix $\Theta_k(U) = U_k U_k^T$ (Section 5, line 246; Theorem 5,
line 296). -/
def factorizedTheta {r : Fin K → ℕ}
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (k : Fin K) :
    Matrix (Fin (n k)) (Fin (n k)) ℝ :=
  U k * (U k)ᵀ

/-- Definitional expansion of `factorizedTheta`. -/
theorem factorizedTheta_def {r : Fin K → ℕ}
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (k : Fin K) :
    factorizedTheta U k = U k * (U k)ᵀ := by rfl

/-- The inner objective function of problem (7) (,
Section 5, line 252):
$$\langle \mathcal{Z}, \mathcal{Y}_\Omega \rangle - \frac{1}{4C} \|\mathcal{Z}\|^2 -
\sum_{k=1}^K \frac{\lambda_k}{2} \|U_k^T (Z_k + (A^*(s))_k)\|_F^2.$$ -/
def fixedRankInnerObjective {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) : ℝ :=
  Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
    ∑ k : Fin K, (lam k / 2) *
      matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s)))

/-- Definitional expansion of `fixedRankInnerObjective`. -/
theorem fixedRankInnerObjective_def {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    fixedRankInnerObjective C lam Y_Ω A_adj U Z s =
      Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
        ∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * (Matrix.modeUnfold k Z + Matrix.modeUnfold k (A_adj s))) := by rfl

/-- Under $\Theta_k = U_k U_k^T$, the partial dual objective `partialDualObjective` coincides
identically with `fixedRankInnerObjective` (Section 5, lines 246–253). -/
theorem partialDualObjective_factorizedTheta {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (s : m → ℝ) :
    partialDualObjective C lam Y_Ω A_adj (factorizedTheta U) Z s =
      fixedRankInnerObjective C lam Y_Ω A_adj U Z s := by
  rw [partialDualObjective_def, fixedRankInnerObjective_def]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [factorizedTheta_def, matInner_mul_transpose_mul_self]

/-- The outer manifold objective $g(U) =
\sup_{\mathcal{Z} \in \mathcal{C}(\Omega),\, s \in S_{\mathrm{dom}}}
\mathrm{fixedRankInnerObjective}(C, \lambda, \mathcal{Y}_\Omega, A^*, U, \mathcal{Z}, s)$
from Section 5, equations (6)–(7) (,
, lines 247–253). -/
def fixedRankOuterObjective {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) : ℝ :=
  sSup ((fun p : (((k : Fin K) → Fin (n k)) → ℝ) × (m → ℝ) ↦
    fixedRankInnerObjective C lam Y_Ω A_adj U p.1 p.2) '' (obsSubspace Ω ×ˢ S_dom))

/-- Definitional expansion of `fixedRankOuterObjective`. -/
theorem fixedRankOuterObjective_def {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    fixedRankOuterObjective C lam Ω Y_Ω A_adj S_dom U =
      sSup ((fun p : (((k : Fin K) → Fin (n k)) → ℝ) × (m → ℝ) ↦
        fixedRankInnerObjective C lam Y_Ω A_adj U p.1 p.2) '' (obsSubspace Ω ×ˢ S_dom)) := by rfl

/-- Under $\Theta_k = U_k U_k^T$, the outer dual objective $G_1(\Theta(U))$ coincides identically
with $g(U)$ (`fixedRankOuterObjective`). -/
theorem dualUpperObjectiveG1_factorizedTheta {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) :
    dualUpperObjectiveG1 C lam Ω Y_Ω A_adj S_dom (factorizedTheta U) =
      fixedRankOuterObjective C lam Ω Y_Ω A_adj S_dom U := by
  rw [dualUpperObjectiveG1_def, fixedRankOuterObjective_def]
  congr 1
  ext y
  simp only [Set.mem_image, partialDualObjective_factorizedTheta]

/-- When $(\hat{\mathcal{Z}}, \hat{s}) \in \mathcal{C}(\Omega) \times S_{\mathrm{dom}}$ maximizes
`fixedRankInnerObjective` at $U$, `fixedRankOuterObjective` attains its value at
$(\hat{\mathcal{Z}}, \hat{s})$. -/
theorem fixedRankOuterObjective_eq_of_isMax {m : Type*} {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (A_adj : (m → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
    (S_dom : Set (m → ℝ))
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    {Z_hat : ((k : Fin K) → Fin (n k)) → ℝ} {s_hat : m → ℝ}
    (hZ : Z_hat ∈ obsSubspace Ω) (hs : s_hat ∈ S_dom)
    (hmax : ∀ (Z' : ((k : Fin K) → Fin (n k)) → ℝ) (s' : m → ℝ),
      Z' ∈ obsSubspace Ω → s' ∈ S_dom →
      fixedRankInnerObjective C lam Y_Ω A_adj U Z' s' ≤
        fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat) :
    fixedRankOuterObjective C lam Ω Y_Ω A_adj S_dom U =
      fixedRankInnerObjective C lam Y_Ω A_adj U Z_hat s_hat := by
  rw [fixedRankOuterObjective_def]
  refine IsGreatest.csSup_eq ⟨⟨(Z_hat, s_hat), ⟨hZ, hs⟩, rfl⟩, ?_⟩
  rintro _ ⟨⟨Z', s'⟩, ⟨hZ', hs'⟩, rfl⟩
  exact hmax Z' s' hZ' hs'

end PrimalFormulations

end Papers.arxiv_2305_07967
