module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: B. P. Duggal, "On strict isometric and
   strict symmetric commuting $d$-tuples of Banach space operators", arXiv:2305.00898,
   https://arxiv.org/abs/2305.00898. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Definitions and Introductory Properties of $m$-Isometric and $m$-Symmetric Operator Tuples

This module formalizes Section 1 and Section 2 of B. P. Duggal, *"On strict isometric and strict
symmetric commuting $d$-tuples of Banach space operators"* (`arXiv:2305.00898`).

## Main declarations

- `Papers.arxiv_2305_00898.BanachOp`: bounded linear operators
  $B(\mathcal{X}) = \mathcal{X} \toL[\mathbb{C}] \mathcal{X}$ on a complex Banach space.
- `Papers.arxiv_2305_00898.TensorBanachOp`: tensor product algebra
  $B(\mathcal{X}) \otimes_{\mathbb{C}} B(\mathcal{X})$.
- `Papers.arxiv_2305_00898.leftMul`, `Papers.arxiv_2305_00898.rightMul`: left and right
  multiplication operators $L_A(X) = AX$ and $R_B(X) = XB$.
- `Papers.arxiv_2305_00898.tupleLeftMul`, `Papers.arxiv_2305_00898.tupleRightMul`:
  tuple sum multiplication operators $\mathbb{L}_{\mathbb{A}} = \sum_{i=1}^d L_{A_i}$ and
  $\mathbb{R}_{\mathbb{B}} = \sum_{i=1}^d R_{B_i}$.
- `Papers.arxiv_2305_00898.elemOp`: elementary convolution operator
  $\mathcal{E}_{\mathbb{A},\mathbb{B}}(X) = (\mathbb{L}_{\mathbb{A}} * \mathbb{R}_{\mathbb{B}})(X)$.
- `Papers.arxiv_2305_00898.bracketPow`: iterated bracket operator
  $\lfloor \sum_{i=1}^d A_i X B_i \rfloor^n$.
- `Papers.arxiv_2305_00898.isoDelta`, `Papers.arxiv_2305_00898.symDelta`: difference operators
  $\triangle_{\mathbb{A},\mathbb{B}}^m$ and $\delta_{\mathbb{A},\mathbb{B}}^n$.
- `Papers.arxiv_2305_00898.IsMIsometric`, `Papers.arxiv_2305_00898.IsStrictMIsometric`,
  `Papers.arxiv_2305_00898.IsMSymmetric`, `Papers.arxiv_2305_00898.IsStrictMSymmetric`.
-/

public section

namespace Papers.arxiv_2305_00898

open scoped TensorProduct
open Finset

/-! ### Canonical Banach Space Operator Carriers -/

/-- The Banach algebra $B(\mathcal{X}) = \mathcal{X} \toL[\mathbb{C}] \mathcal{X}$ of bounded linear
operators on a complex normed space $\mathcal{X}$. -/
abbrev BanachOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Type _ :=
  X →L[ℂ] X

/-- The tensor product algebra $B(\mathcal{X}) \otimes_{\mathbb{C}} B(\mathcal{X})$ of bounded
linear operators on $\mathcal{X}$. -/
abbrev TensorBanachOp (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] : Type _ :=
  BanachOp X ⊗[ℂ] BanachOp X

/-! ### Ring-Level Tuple Definitions -/

section RingTuples

variable {𝒜 : Type*} [Ring 𝒜]

/-- A $d$-tuple $\mathbb{A} = (A_1, \dots, A_d)$ is a commuting $d$-tuple if $[A_i, A_j] = 0$
for all $1 \le i, j \le d$ (`main.tex` line 72). -/
def IsCommutingTuple {d : ℕ} (A : Fin d → 𝒜) : Prop :=
  ∀ i j : Fin d, Commute (A i) (A j)

lemma isCommutingTuple_def {d : ℕ} (A : Fin d → 𝒜) :
    IsCommutingTuple A ↔ ∀ i j : Fin d, Commute (A i) (A j) := by rfl

@[simp]
lemma isCommutingTuple_iff {d : ℕ} (A : Fin d → 𝒜) :
    IsCommutingTuple A ↔ ∀ i j : Fin d, A i * A j = A j * A i := by
  simp [IsCommutingTuple, Commute, SemiconjBy]

/-- Two tuples $\mathbb{A}$ and $\mathbb{B}$ commute, written $[\mathbb{A}, \mathbb{B}] = 0$,
if $[A_i, B_j] = 0$ for all $i, j$ (`main.tex` lines 136–139). -/
def TuplesCommute {d₁ d₂ : ℕ} (A : Fin d₁ → 𝒜) (B : Fin d₂ → 𝒜) : Prop :=
  ∀ i : Fin d₁, ∀ j : Fin d₂, Commute (A i) (B j)

lemma tuplesCommute_def {d₁ d₂ : ℕ} (A : Fin d₁ → 𝒜) (B : Fin d₂ → 𝒜) :
    TuplesCommute A B ↔ ∀ i : Fin d₁, ∀ j : Fin d₂, Commute (A i) (B j) := by rfl

@[simp]
lemma tuplesCommute_iff {d₁ d₂ : ℕ} (A : Fin d₁ → 𝒜) (B : Fin d₂ → 𝒜) :
    TuplesCommute A B ↔ ∀ i : Fin d₁, ∀ j : Fin d₂, A i * B j = B j * A i := by
  simp [TuplesCommute, Commute, SemiconjBy]

lemma TuplesCommute.symm {d₁ d₂ : ℕ} {A : Fin d₁ → 𝒜} {B : Fin d₂ → 𝒜}
    (h : TuplesCommute A B) : TuplesCommute B A :=
  fun j i => (h i j).symm

/-- The product $d^2$-tuple $\mathbb{A}_1 \mathbb{A}_2 = (A_{1i} A_{2k})_{1 \le i, k \le d}$
of two $d$-tuples (`main.tex` lines 290–297, 431–435). -/
def tupleProd {d : ℕ} (A₁ A₂ : Fin d → 𝒜) : Fin (d * d) → 𝒜 :=
  fun ik => A₁ (finProdFinEquiv.symm ik).1 * A₂ (finProdFinEquiv.symm ik).2

@[simp]
lemma tupleProd_apply {d : ℕ} (A₁ A₂ : Fin d → 𝒜) (ik : Fin (d * d)) :
    tupleProd A₁ A₂ ik = A₁ (finProdFinEquiv.symm ik).1 * A₂ (finProdFinEquiv.symm ik).2 := by rfl

lemma IsCommutingTuple.tupleProd {d : ℕ} {A₁ A₂ : Fin d → 𝒜}
    (h₁ : IsCommutingTuple A₁) (h₂ : IsCommutingTuple A₂) (h₁₂ : TuplesCommute A₁ A₂) :
    IsCommutingTuple (tupleProd A₁ A₂) := by
  intro ik jl
  simp only [tupleProd_apply]
  exact ((h₁ _ _).mul_right (h₁₂ _ _)).mul_left ((h₁₂ _ _).symm.mul_right (h₂ _ _))

/-- The sum of the entries of a $d$-tuple, $\sum_{i=1}^d A_i$. -/
def tupleSum {d : ℕ} (A : Fin d → 𝒜) : 𝒜 :=
  ∑ i : Fin d, A i

lemma tupleSum_def {d : ℕ} (A : Fin d → 𝒜) : tupleSum A = ∑ i : Fin d, A i := by rfl

@[simp]
lemma tupleSum_tupleProd {d : ℕ} (A₁ A₂ : Fin d → 𝒜) :
    tupleSum (tupleProd A₁ A₂) = tupleSum A₁ * tupleSum A₂ := by
  rw [tupleSum_def, tupleSum_def, tupleSum_def]
  calc ∑ ik : Fin (d * d), tupleProd A₁ A₂ ik
      = ∑ p : Fin d × Fin d, A₁ p.1 * A₂ p.2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun ik => by
          simp [tupleProd_apply]
    _ = (∑ i : Fin d, A₁ i) * ∑ k : Fin d, A₂ k := by
        rw [Fintype.sum_prod_type, sum_mul_sum]

lemma TuplesCommute.commute_tupleSum {d₁ d₂ : ℕ} {A : Fin d₁ → 𝒜} {B : Fin d₂ → 𝒜}
    (h : TuplesCommute A B) : Commute (tupleSum A) (tupleSum B) := by
  rw [tupleSum_def, tupleSum_def]
  exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => h i j

/-- Iterated bracket operator $\lfloor \sum_{i=1}^d A_i X B_i \rfloor^n$ defined recursively by
$\lfloor \sum_{i=1}^d A_i X B_i \rfloor^0 = X$ and
$\lfloor \sum_{i=1}^d A_i X B_i \rfloor^{n+1} = \sum_{i=1}^d A_i \lfloor \cdot \rfloor^n B_i$
(`main.tex` lines 128–132). -/
def bracketPow {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) : ℕ → 𝒜
  | 0 => X
  | n + 1 => ∑ i : Fin d, A i * bracketPow A B X n * B i

@[simp]
lemma bracketPow_zero {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) :
    bracketPow A B X 0 = X := by rfl

@[simp]
lemma bracketPow_succ {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) (n : ℕ) :
    bracketPow A B X (n + 1) = ∑ i : Fin d, A i * bracketPow A B X n * B i := by rfl

/-- For a $1$-tuple $(A, B)$, $\lfloor A B \rfloor^n = A^n B^n$ (`main.tex` line 132). -/
lemma bracketPow_fin_one (A B : 𝒜) (n : ℕ) :
    bracketPow (fun _ : Fin 1 => A) (fun _ : Fin 1 => B) 1 n = A ^ n * B ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [bracketPow_succ, Finset.univ_unique, Finset.sum_singleton, ih, pow_succ', pow_succ]
    simp [mul_assoc]

/-- For a $1$-tuple $(A, 1)$, $\lfloor A \rfloor^n = A^n$ (`main.tex` line 132). -/
lemma bracketPow_fin_one_id (A : 𝒜) (n : ℕ) :
    bracketPow (fun _ : Fin 1 => A) (fun _ : Fin 1 => (1 : 𝒜)) 1 n = A ^ n := by
  rw [bracketPow_fin_one, one_pow, mul_one]

/-- A $d$-tuple $\mathbb{A}$ is left invertible (in the sense of Remark 3.2 and Theorem 3.4,
`main.tex` lines 264, 339, 362) if $\sum_{i=1}^d A_i$ has a left inverse $E \in \mathcal{A}$
with $E (\sum_{i=1}^d A_i) = I$. -/
def IsTupleLeftInvertible {d : ℕ} (A : Fin d → 𝒜) : Prop :=
  ∃ E : 𝒜, E * tupleSum A = 1

lemma isTupleLeftInvertible_def {d : ℕ} (A : Fin d → 𝒜) :
    IsTupleLeftInvertible A ↔ ∃ E : 𝒜, E * tupleSum A = 1 := by rfl

/-- A $d$-tuple $\mathbb{S}$ is invertible (in the sense of Theorem 4.5, `main.tex` lines 631, 646)
if $\sum_{i=1}^d S_i$ is an invertible operator. -/
def IsTupleInvertible {d : ℕ} (S : Fin d → 𝒜) : Prop :=
  IsUnit (tupleSum S)

lemma isTupleInvertible_def {d : ℕ} (S : Fin d → 𝒜) :
    IsTupleInvertible S ↔ IsUnit (tupleSum S) := by rfl

lemma IsTupleInvertible.isTupleLeftInvertible {d : ℕ} {S : Fin d → 𝒜}
    (h : IsTupleInvertible S) : IsTupleLeftInvertible S := by
  rcases h with ⟨u, hu⟩
  exact ⟨↑u⁻¹, by rw [← hu, Units.inv_mul]⟩

end RingTuples

/-! ### Left/Right Multiplication, Elementary Operators, and Difference Operators -/

section AlgebraOperators

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜]

/-- Left multiplication operator $L_A(X) = AX$ on a $\mathbb{C}$-algebra of operators. -/
def leftMul (A : 𝒜) : Module.End ℂ 𝒜 :=
  LinearMap.mulLeft ℂ A

lemma leftMul_def (A : 𝒜) : leftMul A = LinearMap.mulLeft ℂ A := by rfl

@[simp]
lemma leftMul_apply (A X : 𝒜) : leftMul A X = A * X := by rfl

@[simp]
lemma leftMul_one : leftMul (1 : 𝒜) = 1 := by
  ext X; simp

@[simp]
lemma leftMul_zero : leftMul (0 : 𝒜) = 0 := by
  ext X; simp

lemma leftMul_add (A B : 𝒜) : leftMul (A + B) = leftMul A + leftMul B := by
  ext X; simp [add_mul]

lemma leftMul_sub (A B : 𝒜) : leftMul (A - B) = leftMul A - leftMul B := by
  ext X; simp [sub_mul]

lemma leftMul_mul (A B : 𝒜) : leftMul (A * B) = leftMul A * leftMul B := by
  ext X; simp [mul_assoc]

lemma leftMul_smul (c : ℂ) (A : 𝒜) : leftMul (c • A) = c • leftMul A := by
  ext X; simp

@[simp]
lemma leftMul_pow (A : 𝒜) (n : ℕ) : (leftMul A) ^ n = leftMul (A ^ n) := by
  induction n with
  | zero => ext X; simp
  | succ n ih => rw [pow_succ, pow_succ, ih, leftMul_mul]

lemma leftMul_pow_apply (A : 𝒜) (n : ℕ) (X : 𝒜) : ((leftMul A) ^ n) X = A ^ n * X := by
  rw [leftMul_pow, leftMul_apply]

/-- Right multiplication operator $R_B(X) = XB$ on a $\mathbb{C}$-algebra of operators. -/
def rightMul (B : 𝒜) : Module.End ℂ 𝒜 :=
  LinearMap.mulRight ℂ B

lemma rightMul_def (B : 𝒜) : rightMul B = LinearMap.mulRight ℂ B := by rfl

@[simp]
lemma rightMul_apply (B X : 𝒜) : rightMul B X = X * B := by rfl

@[simp]
lemma rightMul_one : rightMul (1 : 𝒜) = 1 := by
  ext X; simp

@[simp]
lemma rightMul_zero : rightMul (0 : 𝒜) = 0 := by
  ext X; simp

lemma rightMul_add (A B : 𝒜) : rightMul (A + B) = rightMul A + rightMul B := by
  ext X; simp [mul_add]

lemma rightMul_sub (A B : 𝒜) : rightMul (A - B) = rightMul A - rightMul B := by
  ext X; simp [mul_sub]

lemma rightMul_mul (A B : 𝒜) : rightMul (A * B) = rightMul B * rightMul A := by
  ext X; simp [mul_assoc]

lemma rightMul_smul (c : ℂ) (B : 𝒜) : rightMul (c • B) = c • rightMul B := by
  ext X; simp

@[simp]
lemma rightMul_pow (B : 𝒜) (n : ℕ) : (rightMul B) ^ n = rightMul (B ^ n) := by
  induction n with
  | zero => ext X; simp
  | succ n ih => rw [pow_succ, pow_succ', ih, rightMul_mul]

lemma rightMul_pow_apply (B : 𝒜) (n : ℕ) (X : 𝒜) : ((rightMul B) ^ n) X = X * B ^ n := by
  rw [rightMul_pow, rightMul_apply]

/-- Left multiplication $L_A$ and right multiplication $R_B$ always commute. -/
lemma commute_leftMul_rightMul (A B : 𝒜) : Commute (leftMul A) (rightMul B) := by
  ext X; simp [mul_assoc]

lemma leftMul_comp_rightMul_apply (A B X : 𝒜) : (leftMul A * rightMul B) X = A * X * B := by
  simp [mul_assoc]

lemma leftMul_commute_of_commute {A B : 𝒜} (h : Commute A B) :
    Commute (leftMul A) (leftMul B) := by
  rw [Commute, SemiconjBy, ← leftMul_mul, ← leftMul_mul, h.eq]

lemma rightMul_commute_of_commute {A B : 𝒜} (h : Commute A B) :
    Commute (rightMul A) (rightMul B) := by
  rw [Commute, SemiconjBy, ← rightMul_mul, ← rightMul_mul, h.eq]

/-- Scalar multiple $c\mathbb{T} = (c T_1, \dots, c T_d)$ of a $d$-tuple. -/
def scaleTuple {d : ℕ} (c : ℂ) (T : Fin d → 𝒜) : Fin d → 𝒜 :=
  fun i => c • T i

@[simp]
lemma scaleTuple_apply {d : ℕ} (c : ℂ) (T : Fin d → 𝒜) (i : Fin d) :
    scaleTuple c T i = c • T i := by rfl

lemma IsCommutingTuple.scaleTuple {d : ℕ} {T : Fin d → 𝒜} (hT : IsCommutingTuple T) (c : ℂ) :
    IsCommutingTuple (scaleTuple c T) := by
  intro i j
  exact (hT i j).smul_left c |>.smul_right c

@[simp]
lemma tupleSum_scaleTuple {d : ℕ} (c : ℂ) (A : Fin d → 𝒜) :
    tupleSum (scaleTuple c A) = c • tupleSum A := by
  simp [tupleSum, smul_sum]

/-- The tensor product $d^2$-tuple
$\mathbb{A} \otimes \mathbb{B} = (A_1 \otimes B_1, \dots, A_d \otimes B_d)$
of two $d$-tuples (`main.tex` lines 267–269). -/
def tupleTensor {d : ℕ} (A B : Fin d → 𝒜) : Fin (d * d) → (𝒜 ⊗[ℂ] 𝒜) :=
  fun ik => A (finProdFinEquiv.symm ik).1 ⊗ₜ[ℂ] B (finProdFinEquiv.symm ik).2

@[simp]
lemma tupleTensor_apply {d : ℕ} (A B : Fin d → 𝒜) (ik : Fin (d * d)) :
    tupleTensor A B ik =
      A (finProdFinEquiv.symm ik).1 ⊗ₜ[ℂ] B (finProdFinEquiv.symm ik).2 := by rfl

lemma IsCommutingTuple.tupleTensor {d : ℕ} {A B : Fin d → 𝒜}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B) :
    IsCommutingTuple (tupleTensor A B) := by
  intro ik jl
  rw [Commute, SemiconjBy, tupleTensor_apply, tupleTensor_apply,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    (hA _ _).eq, (hB _ _).eq]

@[simp]
lemma tupleSum_tupleTensor {d : ℕ} (A B : Fin d → 𝒜) :
    tupleSum (tupleTensor A B) = tupleSum A ⊗ₜ[ℂ] tupleSum B := by
  rw [tupleSum_def, tupleSum_def, tupleSum_def]
  calc ∑ ik : Fin (d * d), tupleTensor A B ik
      = ∑ p : Fin d × Fin d, A p.1 ⊗ₜ[ℂ] B p.2 :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun ik => by
          simp [tupleTensor_apply]
    _ = (∑ i : Fin d, A i) ⊗ₜ[ℂ] ∑ k : Fin d, B k := by
        rw [Fintype.sum_prod_type, TensorProduct.sum_tmul]
        refine sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]

/-- Tuple left multiplication operator $\mathbb{L}_{\mathbb{A}} = \sum_{i=1}^d L_{A_i}$
(`main.tex` lines 126, 158–160). -/
def tupleLeftMul {d : ℕ} (A : Fin d → 𝒜) : Module.End ℂ 𝒜 :=
  ∑ i : Fin d, leftMul (A i)

lemma tupleLeftMul_def {d : ℕ} (A : Fin d → 𝒜) :
    tupleLeftMul A = ∑ i : Fin d, leftMul (A i) := by rfl

lemma tupleLeftMul_eq_leftMul_tupleSum {d : ℕ} (A : Fin d → 𝒜) :
    tupleLeftMul A = leftMul (tupleSum A) := by
  ext X
  simp [tupleLeftMul, tupleSum, LinearMap.sum_apply, sum_mul]

@[simp]
lemma tupleLeftMul_apply {d : ℕ} (A : Fin d → 𝒜) (X : 𝒜) :
    tupleLeftMul A X = tupleSum A * X := by
  rw [tupleLeftMul_eq_leftMul_tupleSum, leftMul_apply]

@[simp]
lemma tupleLeftMul_pow_apply {d : ℕ} (A : Fin d → 𝒜) (n : ℕ) (X : 𝒜) :
    ((tupleLeftMul A) ^ n) X = (tupleSum A) ^ n * X := by
  rw [tupleLeftMul_eq_leftMul_tupleSum, leftMul_pow_apply]

@[simp]
lemma tupleLeftMul_scaleTuple {d : ℕ} (c : ℂ) (A : Fin d → 𝒜) :
    tupleLeftMul (scaleTuple c A) = c • tupleLeftMul A := by
  rw [tupleLeftMul_eq_leftMul_tupleSum, tupleLeftMul_eq_leftMul_tupleSum,
    tupleSum_scaleTuple, leftMul_smul]

@[simp]
lemma tupleLeftMul_tupleProd {d : ℕ} (A₁ A₂ : Fin d → 𝒜) :
    tupleLeftMul (tupleProd A₁ A₂) = tupleLeftMul A₁ * tupleLeftMul A₂ := by
  rw [tupleLeftMul_eq_leftMul_tupleSum, tupleLeftMul_eq_leftMul_tupleSum,
    tupleLeftMul_eq_leftMul_tupleSum, tupleSum_tupleProd, leftMul_mul]

/-- Tuple right multiplication operator $\mathbb{R}_{\mathbb{B}} = \sum_{i=1}^d R_{B_i}$
(`main.tex` lines 126, 158–160). -/
def tupleRightMul {d : ℕ} (B : Fin d → 𝒜) : Module.End ℂ 𝒜 :=
  ∑ i : Fin d, rightMul (B i)

lemma tupleRightMul_def {d : ℕ} (B : Fin d → 𝒜) :
    tupleRightMul B = ∑ i : Fin d, rightMul (B i) := by rfl

lemma tupleRightMul_eq_rightMul_tupleSum {d : ℕ} (B : Fin d → 𝒜) :
    tupleRightMul B = rightMul (tupleSum B) := by
  ext X
  simp [tupleRightMul, tupleSum, LinearMap.sum_apply, mul_sum]

@[simp]
lemma tupleRightMul_apply {d : ℕ} (B : Fin d → 𝒜) (X : 𝒜) :
    tupleRightMul B X = X * tupleSum B := by
  rw [tupleRightMul_eq_rightMul_tupleSum, rightMul_apply]

@[simp]
lemma tupleRightMul_pow_apply {d : ℕ} (B : Fin d → 𝒜) (n : ℕ) (X : 𝒜) :
    ((tupleRightMul B) ^ n) X = X * (tupleSum B) ^ n := by
  rw [tupleRightMul_eq_rightMul_tupleSum, rightMul_pow_apply]

@[simp]
lemma tupleRightMul_scaleTuple {d : ℕ} (c : ℂ) (B : Fin d → 𝒜) :
    tupleRightMul (scaleTuple c B) = c • tupleRightMul B := by
  rw [tupleRightMul_eq_rightMul_tupleSum, tupleRightMul_eq_rightMul_tupleSum,
    tupleSum_scaleTuple, rightMul_smul]

@[simp]
lemma tupleRightMul_tupleProd {d : ℕ} (B₁ B₂ : Fin d → 𝒜) :
    tupleRightMul (tupleProd B₁ B₂) = tupleRightMul B₂ * tupleRightMul B₁ := by
  rw [tupleRightMul_eq_rightMul_tupleSum, tupleRightMul_eq_rightMul_tupleSum,
    tupleRightMul_eq_rightMul_tupleSum, tupleSum_tupleProd, rightMul_mul]

/-- Multiplication operation $(\mathbb{L}_{\mathbb{A}} \times \mathbb{R}_{\mathbb{B}})(X) =
(\sum_{i=1}^d L_{A_i})(\sum_{i=1}^d R_{B_i})(X)$ (`main.tex` line 126). -/
def tupleMulOp {d : ℕ} (A B : Fin d → 𝒜) : Module.End ℂ 𝒜 :=
  tupleLeftMul A * tupleRightMul B

@[simp]
lemma tupleMulOp_apply {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) :
    tupleMulOp A B X = tupleSum A * X * tupleSum B := by
  simp [tupleMulOp, mul_assoc]

/-- `[\mathbb{L}_{\mathbb{A}}, \mathbb{R}_{\mathbb{B}}] = 0` (`main.tex` line 142). -/
lemma commute_tupleLeftMul_tupleRightMul {d₁ d₂ : ℕ} (A : Fin d₁ → 𝒜) (B : Fin d₂ → 𝒜) :
    Commute (tupleLeftMul A) (tupleRightMul B) := by
  rw [tupleLeftMul_eq_leftMul_tupleSum, tupleRightMul_eq_rightMul_tupleSum]
  exact commute_leftMul_rightMul _ _

/-- If $[\mathbb{A}, \mathbb{B}] = 0$, then $[\mathbb{L}_{\mathbb{A}}, \mathbb{L}_{\mathbb{B}}] = 0$
(`main.tex` line 146). -/
lemma TuplesCommute.commute_tupleLeftMul {d₁ d₂ : ℕ} {A : Fin d₁ → 𝒜} {B : Fin d₂ → 𝒜}
    (h : TuplesCommute A B) : Commute (tupleLeftMul A) (tupleLeftMul B) := by
  rw [tupleLeftMul_eq_leftMul_tupleSum, tupleLeftMul_eq_leftMul_tupleSum]
  exact leftMul_commute_of_commute h.commute_tupleSum

/-- If $[\mathbb{A}, \mathbb{B}] = 0$, then $[\mathbb{R}_{\mathbb{A}}, \mathbb{R}_{\mathbb{B}}] = 0$
(`main.tex` line 146). -/
lemma TuplesCommute.commute_tupleRightMul {d₁ d₂ : ℕ} {A : Fin d₁ → 𝒜} {B : Fin d₂ → 𝒜}
    (h : TuplesCommute A B) : Commute (tupleRightMul A) (tupleRightMul B) := by
  rw [tupleRightMul_eq_rightMul_tupleSum, tupleRightMul_eq_rightMul_tupleSum]
  exact rightMul_commute_of_commute h.commute_tupleSum

/-- Multi-index left multiplication
$\mathbb{L}_{\mathbb{A}}^\alpha = \prod_{i=1}^d L_{A_i}^{\alpha_i}$ (`main.tex` line 120). -/
def multiLeftMul {d : ℕ} (A : Fin d → 𝒜) (α : Fin d → ℕ) : Module.End ℂ 𝒜 :=
  (List.finRange d).foldr (fun i acc => (leftMul (A i)) ^ (α i) * acc) 1

lemma multiLeftMul_def {d : ℕ} (A : Fin d → 𝒜) (α : Fin d → ℕ) :
    multiLeftMul A α =
      (List.finRange d).foldr (fun i acc => (leftMul (A i)) ^ (α i) * acc) 1 := by rfl

/-- Multi-index right multiplication
$\mathbb{R}_{\mathbb{B}}^\alpha = \prod_{i=1}^d R_{B_i}^{\alpha_i}$ (`main.tex` line 120). -/
def multiRightMul {d : ℕ} (B : Fin d → 𝒜) (α : Fin d → ℕ) : Module.End ℂ 𝒜 :=
  (List.finRange d).foldr (fun i acc => (rightMul (B i)) ^ (α i) * acc) 1

lemma multiRightMul_def {d : ℕ} (B : Fin d → 𝒜) (α : Fin d → ℕ) :
    multiRightMul B α =
      (List.finRange d).foldr (fun i acc => (rightMul (B i)) ^ (α i) * acc) 1 := by rfl

private lemma list_foldr_mul_eq_map_prod {ι R : Type*} [Monoid R] (l : List ι) (f : ι → R) :
    l.foldr (fun i acc => f i * acc) 1 = (l.map f).prod := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [ih]

private lemma list_map_mul_prod_of_commute {ι R : Type*} [Monoid R] (l : List ι) (f g : ι → R)
    (hfg : ∀ i j, Commute (f i) (g j)) :
    (l.map (fun i => f i * g i)).prod = (l.map f).prod * (l.map g).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons]
    have hc : Commute (g a) (t.map f).prod :=
      Commute.list_prod_right _ _ fun x hx => by
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact (hfg j a).symm
    calc f a * g a * ((t.map f).prod * (t.map g).prod)
        = f a * (g a * (t.map f).prod) * (t.map g).prod := by simp only [mul_assoc]
      _ = f a * ((t.map f).prod * g a) * (t.map g).prod := by rw [hc.eq]
      _ = f a * (t.map f).prod * (g a * (t.map g).prod) := by simp only [mul_assoc]

private lemma multiLeftMul_foldr_apply {d : ℕ} (A : Fin d → 𝒜) (α : Fin d → ℕ)
    (l : List (Fin d)) (X : 𝒜) :
    (l.foldr (fun i acc => (leftMul (A i)) ^ (α i) * acc) 1) X =
      (l.map (fun i => A i ^ α i)).prod * X := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr_cons, mul_apply_eq_comp, ih, leftMul_pow_apply, List.map_cons, List.prod_cons,
      mul_assoc]

/-- Evaluation of $\mathbb{L}_{\mathbb{A}}^\alpha(X) = \left(\prod_{i=1}^d A_i^{\alpha_i}\right) X$
(`main.tex` line 120). -/
@[simp]
lemma multiLeftMul_apply {d : ℕ} (A : Fin d → 𝒜) (α : Fin d → ℕ) (X : 𝒜) :
    multiLeftMul A α X = ((List.finRange d).map (fun i => A i ^ α i)).prod * X :=
  multiLeftMul_foldr_apply A α (List.finRange d) X

private lemma multiRightMul_foldr_apply {d : ℕ} {B : Fin d → 𝒜} (hB : IsCommutingTuple B)
    (α : Fin d → ℕ) (l : List (Fin d)) (X : 𝒜) :
    (l.foldr (fun i acc => (rightMul (B i)) ^ (α i) * acc) 1) X =
      X * (l.map (fun i => B i ^ α i)).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.foldr_cons, mul_apply_eq_comp, ih, rightMul_pow_apply, List.map_cons, List.prod_cons]
    have hc : Commute (t.map (fun i => B i ^ α i)).prod (B a ^ α a) :=
      Commute.list_prod_left _ _ fun x hx => by
        rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
        exact ((isCommutingTuple_def B).mp hB j a).pow_pow (α j) (α a)
    rw [mul_assoc, hc.eq]

/-- Evaluation of $\mathbb{R}_{\mathbb{B}}^\alpha(X) = X \prod_{i=1}^d B_i^{\alpha_i}$ for a
commuting $d$-tuple $\mathbb{B}$ (`main.tex` line 120). -/
lemma multiRightMul_apply {d : ℕ} {B : Fin d → 𝒜} (hB : IsCommutingTuple B)
    (α : Fin d → ℕ) (X : 𝒜) :
    multiRightMul B α X = X * ((List.finRange d).map (fun i => B i ^ α i)).prod :=
  multiRightMul_foldr_apply hB α (List.finRange d) X

/-- Elementary convolution operator
$\mathcal{E}_{\mathbb{A},\mathbb{B}}(X) = \sum_{i=1}^d L_{A_i} R_{B_i}(X) = \sum_{i=1}^d A_i X B_i$
(`main.tex` lines 124, 201). -/
def elemOp {d : ℕ} (A B : Fin d → 𝒜) : Module.End ℂ 𝒜 :=
  ∑ i : Fin d, leftMul (A i) * rightMul (B i)

lemma elemOp_def {d : ℕ} (A B : Fin d → 𝒜) :
    elemOp A B = ∑ i : Fin d, leftMul (A i) * rightMul (B i) := by rfl

@[simp]
lemma elemOp_apply {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) :
    elemOp A B X = ∑ i : Fin d, A i * X * B i := by
  simp [elemOp, LinearMap.sum_apply, mul_assoc]

@[simp]
lemma elemOp_scaleTuple_right {d : ℕ} (c : ℂ) (A B : Fin d → 𝒜) :
    elemOp A (scaleTuple c B) = c • elemOp A B := by
  ext X; simp [elemOp_apply, smul_sum]

@[simp]
lemma elemOp_scaleTuple_left {d : ℕ} (c : ℂ) (A B : Fin d → 𝒜) :
    elemOp (scaleTuple c A) B = c • elemOp A B := by
  ext X; simp [elemOp_apply, smul_sum]

lemma elemOp_pow_scaleTuple_right {d : ℕ} (c : ℂ) (A B : Fin d → 𝒜) (j : ℕ) :
    (elemOp A (scaleTuple c B)) ^ j = (c ^ j) • (elemOp A B) ^ j := by
  rw [elemOp_scaleTuple_right, smul_pow]

lemma bracketPow_eq_elemOp_pow {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) (n : ℕ) :
    bracketPow A B X n = ((elemOp A B) ^ n) X := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bracketPow_succ, pow_succ', mul_apply_eq_comp, ← ih, elemOp_apply]

/-- Multinomial expansion of $(\mathbb{L}_{\mathbb{A}} * \mathbb{R}_{\mathbb{B}})^j =
\left(\sum_{i=1}^d L_{A_i} R_{B_i}\right)^j =
\sum_{|\alpha|=j} \frac{j!}{\alpha!} \mathbb{L}_{\mathbb{A}}^\alpha \mathbb{R}_{\mathbb{B}}^\alpha$
for commuting $d$-tuples $\mathbb{A}, \mathbb{B}$ (`main.tex` line 124). -/
lemma elemOp_pow_eq_multinomial {d : ℕ} {A B : Fin d → 𝒜}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B) (j : ℕ) :
    (elemOp A B) ^ j =
      ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) j,
        (Nat.multinomial Finset.univ α : ℕ) •
          (multiLeftMul A α * multiRightMul B α) := by
  have hc : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).Pairwise
      (Function.onFun Commute (fun i : Fin d => leftMul (A i) * rightMul (B i))) := by
    intro i _ k _ _
    have hL : Commute (leftMul (A i)) (leftMul (A k)) :=
      leftMul_commute_of_commute ((isCommutingTuple_def A).mp hA i k)
    have hR : Commute (rightMul (B i)) (rightMul (B k)) :=
      rightMul_commute_of_commute ((isCommutingTuple_def B).mp hB i k)
    exact (hL.mul_right (commute_leftMul_rightMul (A i) (B k))).mul_left
      ((commute_leftMul_rightMul (A k) (B i)).symm.mul_right hR)
  rw [elemOp_def, Finset.sum_pow_eq_sum_piAntidiag_of_commute Finset.univ
    (fun i : Fin d => leftMul (A i) * rightMul (B i)) hc j]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [nsmul_eq_mul]
  congr 1
  have hto : (List.finRange d).toFinset = Finset.univ := by
    ext i
    simp
  have hprod :
      (Finset.univ : Finset (Fin d)).noncommProd
        (fun i => (leftMul (A i) * rightMul (B i)) ^ α i)
        (hc.mono' fun _ _ h => h.pow_pow _ _) =
      ((List.finRange d).map (fun i => (leftMul (A i) * rightMul (B i)) ^ α i)).prod := by
    simpa [hto] using Finset.noncommProd_toFinset (List.finRange d)
      (fun i => (leftMul (A i) * rightMul (B i)) ^ α i)
      (by simpa [hto] using (hc.mono' fun _ _ h => h.pow_pow _ _))
      (List.nodup_finRange d)
  rw [hprod]
  have hpow : (List.finRange d).map (fun i => (leftMul (A i) * rightMul (B i)) ^ α i) =
      (List.finRange d).map (fun i => (leftMul (A i)) ^ α i * (rightMul (B i)) ^ α i) := by
    refine List.map_congr_left fun i _ => ?_
    exact (commute_leftMul_rightMul (A i) (B i)).mul_pow (α i)
  rw [hpow, list_map_mul_prod_of_commute (List.finRange d)
    (fun i => (leftMul (A i)) ^ α i) (fun i => (rightMul (B i)) ^ α i)
    (fun i k => (commute_leftMul_rightMul (A i) (B k)).pow_pow (α i) (α k)),
    ← list_foldr_mul_eq_map_prod, ← list_foldr_mul_eq_map_prod,
    multiLeftMul_def, multiRightMul_def]

/-- When $[\mathbb{B}_1, \mathbb{B}_2] = 0$,
$\mathcal{E}_{\mathbb{A}_1 \mathbb{A}_2, \mathbb{B}_1 \mathbb{B}_2} =
\mathcal{E}_{\mathbb{A}_1, \mathbb{B}_1} \circ \mathcal{E}_{\mathbb{A}_2, \mathbb{B}_2}$. -/
lemma elemOp_tupleProd {d : ℕ} {A₁ A₂ B₁ B₂ : Fin d → 𝒜}
    (hB : TuplesCommute B₁ B₂) :
    elemOp (tupleProd A₁ A₂) (tupleProd B₁ B₂) = elemOp A₁ B₁ * elemOp A₂ B₂ := by
  ext X
  rw [elemOp_apply, mul_apply_eq_comp, elemOp_apply, elemOp_apply]
  calc ∑ ik : Fin (d * d), tupleProd A₁ A₂ ik * X * tupleProd B₁ B₂ ik
      = ∑ p : Fin d × Fin d, (A₁ p.1 * A₂ p.2) * X * (B₁ p.1 * B₂ p.2) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun ik => by
          simp [tupleProd_apply]
    _ = ∑ i : Fin d, A₁ i * (∑ k : Fin d, A₂ k * X * B₂ k) * B₁ i := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum, sum_mul]
        refine sum_congr rfl fun k _ => ?_
        dsimp only
        rw [(hB i k).eq]
        noncomm_ring

/-- When $[\mathbb{A}_1, \mathbb{A}_2] = 0$ and $[\mathbb{B}_1, \mathbb{B}_2] = 0$,
$\mathcal{E}_{\mathbb{A}_1, \mathbb{B}_1}$ and $\mathcal{E}_{\mathbb{A}_2, \mathbb{B}_2}$
commute (`main.tex` line 381). -/
lemma commute_elemOp {d₁ d₂ : ℕ} {A₁ B₁ : Fin d₁ → 𝒜} {A₂ B₂ : Fin d₂ → 𝒜}
    (hA : TuplesCommute A₁ A₂) (hB : TuplesCommute B₁ B₂) :
    Commute (elemOp A₁ B₁) (elemOp A₂ B₂) := by
  rw [elemOp_def, elemOp_def]
  refine Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun k _ => ?_
  have hL : Commute (leftMul (A₁ i)) (leftMul (A₂ k)) := leftMul_commute_of_commute (hA i k)
  have hR : Commute (rightMul (B₁ i)) (rightMul (B₂ k)) := rightMul_commute_of_commute (hB i k)
  have hLR1 : Commute (leftMul (A₁ i)) (rightMul (B₂ k)) := commute_leftMul_rightMul _ _
  have hLR2 : Commute (rightMul (B₁ i)) (leftMul (A₂ k)) := (commute_leftMul_rightMul _ _).symm
  exact (hL.mul_right hLR1).mul_left (hLR2.mul_right hR)

/-- On pure tensors $X \otimes Y$,
$\mathcal{E}_{\mathbb{A}_1 \otimes \mathbb{A}_2, \mathbb{B}_1 \otimes \mathbb{B}_2}(X \otimes Y)
= \mathcal{E}_{\mathbb{A}_1, \mathbb{B}_1}(X) \otimes \mathcal{E}_{\mathbb{A}_2, \mathbb{B}_2}(Y)$
(`main.tex` lines 546–549). -/
lemma elemOp_tupleTensor_tmul {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) (X Y : 𝒜) :
    elemOp (tupleTensor A₁ A₂) (tupleTensor B₁ B₂) (X ⊗ₜ[ℂ] Y) =
      elemOp A₁ B₁ X ⊗ₜ[ℂ] elemOp A₂ B₂ Y := by
  rw [elemOp_apply, elemOp_apply, elemOp_apply]
  calc ∑ ik : Fin (d * d),
          tupleTensor A₁ A₂ ik * (X ⊗ₜ[ℂ] Y) * tupleTensor B₁ B₂ ik
      = ∑ p : Fin d × Fin d,
          (A₁ p.1 * X * B₁ p.1) ⊗ₜ[ℂ] (A₂ p.2 * Y * B₂ p.2) :=
        Fintype.sum_equiv finProdFinEquiv.symm _ _ fun ik => by
          simp [tupleTensor_apply, Algebra.TensorProduct.tmul_mul_tmul]
    _ = (∑ i : Fin d, A₁ i * X * B₁ i) ⊗ₜ[ℂ] ∑ k : Fin d, A₂ k * Y * B₂ k := by
        rw [Fintype.sum_prod_type, TensorProduct.sum_tmul]
        refine sum_congr rfl fun i _ => ?_
        rw [TensorProduct.tmul_sum]

lemma elemOp_tupleTensor_pow_tmul {d : ℕ} (A₁ A₂ B₁ B₂ : Fin d → 𝒜) (X Y : 𝒜) (j : ℕ) :
    ((elemOp (tupleTensor A₁ A₂) (tupleTensor B₁ B₂)) ^ j) (X ⊗ₜ[ℂ] Y) =
      ((elemOp A₁ B₁) ^ j) X ⊗ₜ[ℂ] ((elemOp A₂ B₂) ^ j) Y := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      mul_apply_eq_comp, ih, elemOp_tupleTensor_tmul]

/-! ### Difference Operators $\triangle^m$ and $\delta^n$ -/

/-- The single-step isometric difference operator
$\triangle_{\mathbb{A},\mathbb{B}}(X) = (I - \mathcal{E}_{\mathbb{A},\mathbb{B}})(X)$
(`main.tex` line 149). -/
def isoStep {d : ℕ} (A B : Fin d → 𝒜) : Module.End ℂ 𝒜 :=
  1 - elemOp A B

lemma isoStep_def {d : ℕ} (A B : Fin d → 𝒜) :
    isoStep A B = 1 - elemOp A B := by rfl

@[simp]
lemma isoStep_apply {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) :
    isoStep A B X = X - elemOp A B X := by
  simp [isoStep]

/-- The $m$-th order isometric difference operator
$\triangle_{\mathbb{A},\mathbb{B}}^m(X) = (I - \mathcal{E}_{\mathbb{A},\mathbb{B}})^m(X)$
(`main.tex` lines 149–154). -/
def isoDelta {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) : Module.End ℂ 𝒜 :=
  (isoStep A B) ^ m

lemma isoDelta_def {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) :
    isoDelta A B m = (1 - elemOp A B) ^ m := by rfl

lemma isoDelta_eq_isoStep_pow {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) :
    isoDelta A B m = (isoStep A B) ^ m := by rfl

@[simp]
lemma isoDelta_zero {d : ℕ} (A B : Fin d → 𝒜) :
    isoDelta A B 0 = 1 := by rfl

@[simp]
lemma isoDelta_one {d : ℕ} (A B : Fin d → 𝒜) :
    isoDelta A B 1 = 1 - elemOp A B := pow_one _

lemma isoDelta_succ {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) :
    isoDelta A B (m + 1) = isoStep A B * isoDelta A B m :=
  pow_succ' _ m

lemma isoDelta_succ' {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) :
    isoDelta A B (m + 1) = isoDelta A B m * isoStep A B :=
  pow_succ _ m

lemma isoDelta_add {d : ℕ} (A B : Fin d → 𝒜) (m k : ℕ) :
    isoDelta A B (m + k) = isoDelta A B m * isoDelta A B k :=
  pow_add _ m k

/-- $\mathcal{E}_{\mathbb{A},\mathbb{B}}$ commutes with $\triangle_{\mathbb{A},\mathbb{B}}^m$
(`main.tex` line 216). -/
lemma commute_elemOp_isoDelta {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) :
    Commute (elemOp A B) (isoDelta A B m) :=
  ((Commute.one_right (elemOp A B)).sub_right (Commute.refl (elemOp A B))).pow_right m

/-- Binomial expansion of $\triangle_{\mathbb{A},\mathbb{B}}^m(X)$ (`main.tex` lines 150–152). -/
lemma isoDelta_eq_sum {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) (X : 𝒜) :
    isoDelta A B m X =
      ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (((elemOp A B) ^ j) X)) := by
  have hcomm : Commute (-elemOp A B) (1 : Module.End ℂ 𝒜) := Commute.one_right _
  have hpow : isoDelta A B m =
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ j • ((m.choose j : ℕ) • (elemOp A B) ^ j) := by
    rw [isoDelta_def, sub_eq_neg_add, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (-elemOp A B) ^ j = (-1 : ℂ) ^ j • (elemOp A B) ^ j := by
      rw [← neg_one_smul ℂ (elemOp A B), smul_pow]
    rw [one_pow, mul_one, hneg, ← nsmul_eq_mul', smul_comm]
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Bracket-power expansion of $\triangle_{\mathbb{A},\mathbb{B}}^m(1)$ (`main.tex` line 152). -/
lemma isoDelta_one_eq_sum_bracketPow {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) :
    isoDelta A B m 1 =
      ∑ j ∈ range (m + 1), (-1 : ℂ) ^ j • ((m.choose j : ℕ) • bracketPow A B 1 j) := by
  rw [isoDelta_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [bracketPow_eq_elemOp_pow]

/-- Multi-index expansion of
$\triangle_{\mathbb{A},\mathbb{B}}^m(I) =
\sum_{j=0}^m (-1)^j \binom{m}{j} \left(\sum_{|\alpha|=j} \frac{j!}{\alpha!}
\mathbb{A}^\alpha \mathbb{B}^\alpha\right)$
for commuting $d$-tuples $\mathbb{A}, \mathbb{B}$ (`main.tex` line 153). -/
lemma isoDelta_eq_multinomial {d : ℕ} {A B : Fin d → 𝒜}
    (hA : IsCommutingTuple A) (hB : IsCommutingTuple B) (m : ℕ) :
    isoDelta A B m 1 =
      ∑ j ∈ range (m + 1),
        (-1 : ℂ) ^ j • ((m.choose j : ℕ) •
          (∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) j,
            (Nat.multinomial Finset.univ α : ℕ) •
              (((List.finRange d).map (fun i => A i ^ α i)).prod *
                ((List.finRange d).map (fun i => B i ^ α i)).prod))) := by
  rw [isoDelta_eq_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 2
  rw [elemOp_pow_eq_multinomial hA hB j, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [LinearMap.smul_apply, mul_apply_eq_comp, multiRightMul_apply hB, multiLeftMul_apply, one_mul]

/-- The single-step symmetric difference operator
$\delta_{\mathbb{A},\mathbb{B}}(X) = (\mathbb{L}_{\mathbb{A}} - \mathbb{R}_{\mathbb{B}})(X)$
(`main.tex` line 158). -/
def symStep {d : ℕ} (A B : Fin d → 𝒜) : Module.End ℂ 𝒜 :=
  tupleLeftMul A - tupleRightMul B

lemma symStep_def {d : ℕ} (A B : Fin d → 𝒜) :
    symStep A B = tupleLeftMul A - tupleRightMul B := by rfl

@[simp]
lemma symStep_apply {d : ℕ} (A B : Fin d → 𝒜) (X : 𝒜) :
    symStep A B X = tupleSum A * X - X * tupleSum B := by
  simp [symStep]

/-- The $n$-th order symmetric difference operator
$\delta_{\mathbb{A},\mathbb{B}}^n(X) = (\mathbb{L}_{\mathbb{A}} - \mathbb{R}_{\mathbb{B}})^n(X)$
(`main.tex` lines 158–162). -/
def symDelta {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) : Module.End ℂ 𝒜 :=
  (symStep A B) ^ n

lemma symDelta_def {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    symDelta A B n = (tupleLeftMul A - tupleRightMul B) ^ n := by rfl

lemma symDelta_eq_symStep_pow {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    symDelta A B n = (symStep A B) ^ n := by rfl

@[simp]
lemma symDelta_zero {d : ℕ} (A B : Fin d → 𝒜) :
    symDelta A B 0 = 1 := by rfl

@[simp]
lemma symDelta_one {d : ℕ} (A B : Fin d → 𝒜) :
    symDelta A B 1 = tupleLeftMul A - tupleRightMul B := pow_one _

lemma symDelta_succ {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    symDelta A B (n + 1) = symStep A B * symDelta A B n :=
  pow_succ' _ n

lemma symDelta_succ' {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    symDelta A B (n + 1) = symDelta A B n * symStep A B :=
  pow_succ _ n

lemma symDelta_add {d : ℕ} (A B : Fin d → 𝒜) (n k : ℕ) :
    symDelta A B (n + k) = symDelta A B n * symDelta A B k :=
  pow_add _ n k

/-- $\mathbb{L}_{\mathbb{A}}$ commutes with $\delta_{\mathbb{A},\mathbb{B}}^n$
(`main.tex` line 249). -/
lemma commute_tupleLeftMul_symDelta {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    Commute (tupleLeftMul A) (symDelta A B n) :=
  ((Commute.refl (tupleLeftMul A)).sub_right (commute_tupleLeftMul_tupleRightMul A B)).pow_right n

/-- $\mathbb{R}_{\mathbb{B}}$ commutes with $\delta_{\mathbb{A},\mathbb{B}}^n$. -/
lemma commute_tupleRightMul_symDelta {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    Commute (tupleRightMul B) (symDelta A B n) :=
  (((commute_tupleLeftMul_tupleRightMul A B).symm).sub_right
    (Commute.refl (tupleRightMul B))).pow_right n

/-- Binomial expansion of $\delta_{\mathbb{A},\mathbb{B}}^n(X)$ (`main.tex` lines 159–160). -/
lemma symDelta_eq_sum {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) (X : 𝒜) :
    symDelta A B n X =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j • ((n.choose j : ℕ) •
          (((tupleLeftMul A) ^ (n - j) * (tupleRightMul B) ^ j) X)) := by
  have hcomm : Commute (-tupleRightMul B) (tupleLeftMul A) :=
    (commute_tupleLeftMul_tupleRightMul A B).symm.neg_left
  have hpow : symDelta A B n =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j •
          ((n.choose j : ℕ) • ((tupleLeftMul A) ^ (n - j) * (tupleRightMul B) ^ j)) := by
    rw [symDelta_def, sub_eq_neg_add, hcomm.add_pow]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hneg : (-tupleRightMul B) ^ j = (-1 : ℂ) ^ j • (tupleRightMul B) ^ j := by
      rw [← neg_one_smul ℂ (tupleRightMul B), smul_pow]
    have hlr : Commute ((tupleRightMul B) ^ j) ((tupleLeftMul A) ^ (n - j)) :=
      (commute_tupleLeftMul_tupleRightMul A B).symm.pow_left j |>.pow_right (n - j)
    rw [hneg, smul_mul_assoc, hlr.eq, ← nsmul_eq_mul', smul_comm]
  rw [hpow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp

/-- Explicit expansion of $\delta_{\mathbb{A},\mathbb{B}}^n(1)$ (`main.tex` lines 160–161). -/
lemma symDelta_one_eq_sum {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) :
    symDelta A B n 1 =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j • ((n.choose j : ℕ) • ((tupleSum A) ^ (n - j) * (tupleSum B) ^ j)) := by
  rw [symDelta_eq_sum]
  refine sum_congr rfl fun j _ => ?_
  simp

/-! ### $m$-Isometric and $n$-Symmetric Predicates -/

/-- A pair $(\mathbb{A}, \mathbb{B})$ of $d$-tuples is $m$-isometric if
$\triangle_{\mathbb{A},\mathbb{B}}^m(I) = 0$ (`main.tex` lines 148–155). -/
def IsMIsometric {d : ℕ} (m : ℕ) (A B : Fin d → 𝒜) : Prop :=
  isoDelta A B m 1 = 0

lemma isMIsometric_def {d : ℕ} (m : ℕ) (A B : Fin d → 𝒜) :
    IsMIsometric m A B ↔ isoDelta A B m 1 = 0 := by rfl

@[simp]
lemma isMIsometric_iff {d : ℕ} (m : ℕ) (A B : Fin d → 𝒜) :
    IsMIsometric m A B ↔ isoDelta A B m 1 = 0 := by rfl

/-- A pair $(\mathbb{A}, \mathbb{B})$ of $d$-tuples is strict $m$-isometric if $m \ge 1$,
$\triangle_{\mathbb{A},\mathbb{B}}^m(I) = 0$, and $\triangle_{\mathbb{A},\mathbb{B}}^{m-1}(I) \ne 0$
(`main.tex` lines 99, 203). -/
def IsStrictMIsometric {d : ℕ} (m : ℕ) (A B : Fin d → 𝒜) : Prop :=
  1 ≤ m ∧ IsMIsometric m A B ∧ isoDelta A B (m - 1) 1 ≠ 0

lemma isStrictMIsometric_def {d : ℕ} (m : ℕ) (A B : Fin d → 𝒜) :
    IsStrictMIsometric m A B ↔
      1 ≤ m ∧ IsMIsometric m A B ∧ isoDelta A B (m - 1) 1 ≠ 0 := by rfl

@[simp]
lemma isStrictMIsometric_iff {d : ℕ} (m : ℕ) (A B : Fin d → 𝒜) :
    IsStrictMIsometric m A B ↔
      1 ≤ m ∧ isoDelta A B m 1 = 0 ∧ isoDelta A B (m - 1) 1 ≠ 0 := by rfl

lemma IsStrictMIsometric.isMIsometric {d : ℕ} {m : ℕ} {A B : Fin d → 𝒜}
    (h : IsStrictMIsometric m A B) : IsMIsometric m A B :=
  h.2.1

/-- A pair $(\mathbb{A}, \mathbb{B})$ of $d$-tuples is $n$-symmetric if
$\delta_{\mathbb{A},\mathbb{B}}^n(I) = 0$ (`main.tex` lines 156–163). -/
def IsMSymmetric {d : ℕ} (n : ℕ) (A B : Fin d → 𝒜) : Prop :=
  symDelta A B n 1 = 0

lemma isMSymmetric_def {d : ℕ} (n : ℕ) (A B : Fin d → 𝒜) :
    IsMSymmetric n A B ↔ symDelta A B n 1 = 0 := by rfl

@[simp]
lemma isMSymmetric_iff {d : ℕ} (n : ℕ) (A B : Fin d → 𝒜) :
    IsMSymmetric n A B ↔ symDelta A B n 1 = 0 := by rfl

/-- A pair $(\mathbb{A}, \mathbb{B})$ of $d$-tuples is strict $n$-symmetric if $n \ge 1$,
$\delta_{\mathbb{A},\mathbb{B}}^n(I) = 0$, and $\delta_{\mathbb{A},\mathbb{B}}^{n-1}(I) \ne 0$
(`main.tex` lines 99, 203). -/
def IsStrictMSymmetric {d : ℕ} (n : ℕ) (A B : Fin d → 𝒜) : Prop :=
  1 ≤ n ∧ IsMSymmetric n A B ∧ symDelta A B (n - 1) 1 ≠ 0

lemma isStrictMSymmetric_def {d : ℕ} (n : ℕ) (A B : Fin d → 𝒜) :
    IsStrictMSymmetric n A B ↔
      1 ≤ n ∧ IsMSymmetric n A B ∧ symDelta A B (n - 1) 1 ≠ 0 := by rfl

@[simp]
lemma isStrictMSymmetric_iff {d : ℕ} (n : ℕ) (A B : Fin d → 𝒜) :
    IsStrictMSymmetric n A B ↔
      1 ≤ n ∧ symDelta A B n 1 = 0 ∧ symDelta A B (n - 1) 1 ≠ 0 := by rfl

lemma IsStrictMSymmetric.isMSymmetric {d : ℕ} {n : ℕ} {A B : Fin d → 𝒜}
    (h : IsStrictMSymmetric n A B) : IsMSymmetric n A B :=
  h.2.1

lemma IsTupleLeftInvertible.tupleLeftMul_pow_injective {d : ℕ} {A : Fin d → 𝒜}
    (h : IsTupleLeftInvertible A) (k : ℕ) :
    Function.Injective ((tupleLeftMul A) ^ k) := by
  rcases h with ⟨E, hE⟩
  have hEk : E ^ k * (tupleSum A) ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      calc E ^ (k + 1) * (tupleSum A) ^ (k + 1)
          = E ^ k * (E * tupleSum A) * (tupleSum A) ^ k := by
            rw [pow_succ, pow_succ']
            noncomm_ring
        _ = 1 := by rw [hE, mul_one, ih]
  intro X Y hXY
  simp only [tupleLeftMul_pow_apply] at hXY
  calc X = 1 * X := (one_mul X).symm
    _ = E ^ k * ((tupleSum A) ^ k * X) := by rw [← mul_assoc, hEk]
    _ = E ^ k * ((tupleSum A) ^ k * Y) := by rw [hXY]
    _ = Y := by rw [← mul_assoc, hEk, one_mul]

/-! ### Introductory Properties from Section 2 (`main.tex` lines 164–196) -/

/-- If $\triangle_{\mathbb{A},\mathbb{B}}^m(X) = 0$, then
$\triangle_{\mathbb{A},\mathbb{B}}^t(X) = 0$ for all $t \ge m$ (`main.tex` line 164). -/
lemma isoDelta_eq_zero_of_le {d : ℕ} {A B : Fin d → 𝒜} {m t : ℕ} {X : 𝒜}
    (hm : isoDelta A B m X = 0) (hmt : m ≤ t) :
    isoDelta A B t X = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmt
  rw [add_comm, isoDelta_add, mul_apply_eq_comp, hm, map_zero]

/-- If $(\mathbb{A}, \mathbb{B})$ is $m$-isometric, then $(\mathbb{A}, \mathbb{B})$ is
$t$-isometric for all $t \ge m$ (`main.tex` line 164). -/
lemma IsMIsometric.mono {d : ℕ} {A B : Fin d → 𝒜} {m t : ℕ}
    (hm : IsMIsometric m A B) (hmt : m ≤ t) :
    IsMIsometric t A B :=
  isoDelta_eq_zero_of_le hm hmt

/-- If $\delta_{\mathbb{A},\mathbb{B}}^m(X) = 0$, then $\delta_{\mathbb{A},\mathbb{B}}^t(X) = 0$
for all $t \ge m$ (`main.tex` line 164). -/
lemma symDelta_eq_zero_of_le {d : ℕ} {A B : Fin d → 𝒜} {m t : ℕ} {X : 𝒜}
    (hm : symDelta A B m X = 0) (hmt : m ≤ t) :
    symDelta A B t X = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmt
  rw [add_comm, symDelta_add, mul_apply_eq_comp, hm, map_zero]

/-- If $(\mathbb{A}, \mathbb{B})$ is $m$-symmetric, then $(\mathbb{A}, \mathbb{B})$ is
$t$-symmetric for all $t \ge m$ (`main.tex` line 164). -/
lemma IsMSymmetric.mono {d : ℕ} {A B : Fin d → 𝒜} {m t : ℕ}
    (hm : IsMSymmetric m A B) (hmt : m ≤ t) :
    IsMSymmetric t A B :=
  symDelta_eq_zero_of_le hm hmt

/-- Fixed-point characterization of $\triangle_{\mathbb{A},\mathbb{B}}^{m+1}(X) = 0$
(`main.tex` lines 179–180). -/
lemma isoDelta_succ_eq_zero_iff {d : ℕ} (A B : Fin d → 𝒜) (m : ℕ) (X : 𝒜) :
    isoDelta A B (m + 1) X = 0 ↔ elemOp A B (isoDelta A B m X) = isoDelta A B m X := by
  rw [isoDelta_succ, mul_apply_eq_comp, isoStep_apply, sub_eq_zero, eq_comm]

/-- Iterated fixed-point property (`main.tex` line 181):
if $\triangle_{\mathbb{A},\mathbb{B}}^{m+1}(X) = 0$, then
$\mathcal{E}_{\mathbb{A},\mathbb{B}}^t(\triangle_{\mathbb{A},\mathbb{B}}^m(X)) =
\triangle_{\mathbb{A},\mathbb{B}}^m(X)$ for all $t \ge 0$. -/
lemma elemOp_pow_isoDelta_eq {d : ℕ} {A B : Fin d → 𝒜} {m : ℕ} {X : 𝒜}
    (h : isoDelta A B (m + 1) X = 0) (t : ℕ) :
    ((elemOp A B) ^ t) (isoDelta A B m X) = isoDelta A B m X := by
  have h1 : elemOp A B (isoDelta A B m X) = isoDelta A B m X :=
    (isoDelta_succ_eq_zero_iff A B m X).mp h
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, h1]

/-- Shift characterization of $\delta_{\mathbb{A},\mathbb{B}}^{n+1}(X) = 0$
(`main.tex` lines 184–185). -/
lemma symDelta_succ_eq_zero_iff {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) (X : 𝒜) :
    symDelta A B (n + 1) X = 0 ↔
      tupleLeftMul A (symDelta A B n X) = tupleRightMul B (symDelta A B n X) := by
  rw [symDelta_succ, mul_apply_eq_comp, symStep_apply, tupleLeftMul_apply,
    tupleRightMul_apply, sub_eq_zero]

/-- Iterated shift property (`main.tex` line 186):
if $\delta_{\mathbb{A},\mathbb{B}}^{n+1}(X) = 0$, then
$\mathbb{L}_{\mathbb{A}}^t(\delta_{\mathbb{A},\mathbb{B}}^n(X)) =
\mathbb{R}_{\mathbb{B}}^t(\delta_{\mathbb{A},\mathbb{B}}^n(X))$ for all $t \ge 0$. -/
lemma tupleLeftMul_pow_symDelta_eq_tupleRightMul_pow {d : ℕ} {A B : Fin d → 𝒜} {n : ℕ} {X : 𝒜}
    (h : symDelta A B (n + 1) X = 0) (t : ℕ) :
    ((tupleLeftMul A) ^ t) (symDelta A B n X) = ((tupleRightMul B) ^ t) (symDelta A B n X) := by
  have h1 : tupleLeftMul A (symDelta A B n X) = tupleRightMul B (symDelta A B n X) :=
    (symDelta_succ_eq_zero_iff A B n X).mp h
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    have hcomm : Commute (tupleLeftMul A) ((tupleRightMul B) ^ t) :=
      (commute_tupleLeftMul_tupleRightMul A B).pow_right t
    change (tupleLeftMul A * (tupleRightMul B) ^ t) (symDelta A B n X) = _
    rw [hcomm.eq, mul_apply_eq_comp, h1, ← mul_apply_eq_comp, ← pow_succ]

/-- Binomial expansion of $\mathbb{L}_{\mathbb{A}}(\delta_{\mathbb{A},\mathbb{B}}^n(X))$
(`main.tex` lines 190–191). -/
lemma tupleLeftMul_symDelta_eq_sum {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) (X : 𝒜) :
    tupleLeftMul A (symDelta A B n X) =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j • ((n.choose j : ℕ) •
          (((tupleLeftMul A) ^ (n + 1 - j) * (tupleRightMul B) ^ j) X)) := by
  rw [symDelta_eq_sum, map_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  rw [map_smul, map_nsmul]
  congr 2
  have hsub : n - j + 1 = n + 1 - j := by omega
  change (tupleLeftMul A * ((tupleLeftMul A) ^ (n - j) * (tupleRightMul B) ^ j)) X = _
  rw [← hsub, pow_succ', mul_assoc]

/-- Binomial expansion of $\mathbb{R}_{\mathbb{B}}(\delta_{\mathbb{A},\mathbb{B}}^n(X))$
(`main.tex` line 195). -/
lemma tupleRightMul_symDelta_eq_sum {d : ℕ} (A B : Fin d → 𝒜) (n : ℕ) (X : 𝒜) :
    tupleRightMul B (symDelta A B n X) =
      ∑ j ∈ range (n + 1),
        (-1 : ℂ) ^ j • ((n.choose j : ℕ) •
          (((tupleLeftMul A) ^ (n - j) * (tupleRightMul B) ^ (j + 1)) X)) := by
  rw [symDelta_eq_sum, map_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [map_smul, map_nsmul]
  congr 2
  have hcomm : Commute (tupleRightMul B) ((tupleLeftMul A) ^ (n - j)) :=
    (commute_tupleLeftMul_tupleRightMul A B).symm.pow_right (n - j)
  change (tupleRightMul B * ((tupleLeftMul A) ^ (n - j) * (tupleRightMul B) ^ j)) X = _
  rw [← mul_assoc, hcomm.eq, mul_assoc, ← pow_succ']

/-- Existence of a strict order $1 \le t \le m$ for any $m$-isometric pair in a nontrivial algebra
(`main.tex` line 303). -/
lemma IsMIsometric.exists_isStrictMIsometric [Nontrivial 𝒜] {d : ℕ} {m : ℕ} {A B : Fin d → 𝒜}
    (hm : IsMIsometric m A B) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ IsStrictMIsometric t A B := by
  classical
  have hexists : ∃ t : ℕ, IsMIsometric t A B := ⟨m, hm⟩
  let t := Nat.find hexists
  have ht_iso : IsMIsometric t A B := Nat.find_spec hexists
  have ht_le : t ≤ m := Nat.find_min' hexists hm
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, isMIsometric_iff, isoDelta_zero, one_apply_eq_self] at ht_iso
    exact one_ne_zero ht_iso
  have ht_prev : isoDelta A B (t - 1) 1 ≠ 0 := by
    have hlt : t - 1 < t := by omega
    exact Nat.find_min hexists hlt
  exact ⟨t, ht_pos, ht_le, ht_pos, ht_iso, ht_prev⟩

/-- Existence of a strict order $1 \le t \le m$ for any $m$-symmetric pair in a nontrivial algebra
(`main.tex` line 353). -/
lemma IsMSymmetric.exists_isStrictMSymmetric [Nontrivial 𝒜] {d : ℕ} {m : ℕ} {A B : Fin d → 𝒜}
    (hm : IsMSymmetric m A B) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ m ∧ IsStrictMSymmetric t A B := by
  classical
  have hexists : ∃ t : ℕ, IsMSymmetric t A B := ⟨m, hm⟩
  let t := Nat.find hexists
  have ht_sym : IsMSymmetric t A B := Nat.find_spec hexists
  have ht_le : t ≤ m := Nat.find_min' hexists hm
  have ht_pos : 1 ≤ t := by
    by_contra h0
    have ht0 : t = 0 := by omega
    rw [ht0, isMSymmetric_iff, symDelta_zero, one_apply_eq_self] at ht_sym
    exact one_ne_zero ht_sym
  have ht_prev : symDelta A B (t - 1) 1 ≠ 0 := by
    have hlt : t - 1 < t := by omega
    exact Nat.find_min hexists hlt
  exact ⟨t, ht_pos, ht_le, ht_pos, ht_sym, ht_prev⟩

end AlgebraOperators

end Papers.arxiv_2305_00898
