module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Bartusek, Dakshita Khurana, Giulio
   Malavolta, Alexander Poremba, Michael Walter, "Weakening Assumptions for Publicly-Verifiable
   Deletion", arXiv:2304.09846, https://arxiv.org/abs/2304.09846. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix.TraceDistanceDataProcessing
public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Computability.Circuit.Quantum.HadamardLayer
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quantum Information Preliminaries for Publicly-Verifiable Deletion

This module formalizes Section 2 (`Preliminaries`, `main.tex`,
lines 802–827) and the core deletion-state algebra of `arXiv:2304.09846` (*Weakening Assumptions
for Publicly-Verifiable Deletion* by Bartusek, Khurana, Malavolta, Poremba, and Walter), built on
canonical `Cslib.Quantum` density matrices, trace distance, and Hadamard circuit layers.

## Main definitions

* `Papers.arxiv_2304_09846.IsProjector`: Hermitian idempotent matrix (`Pᴴ = P` and `P * P = P`).
* `Papers.arxiv_2304_09846.optionBlock`: block-diagonal density matrix on `Option ι` with `none`
  representing the abort symbol `⊥` and `some` representing the residual register `A'`.
* `Papers.arxiv_2304_09846.deletionState`: the single-bit deletion superposition
  `(|x₀⟩ + (-1)^b |x₁⟩) / √2`.
* `Papers.arxiv_2304_09846.purifiedDeletionState`: the purified joint state
  `(1/2) ∑_c |c⟩ ⊗ (|x₀⟩ + (-1)^c |x₁⟩) = (|+⟩|x₀⟩ + |-⟩|x₁⟩) / √2`.
* `Papers.arxiv_2304_09846.hadamardAllMatrix`: the `n`-qubit Hadamard transform `H^{⊗ n}`.

## Main results

* `Papers.arxiv_2304_09846.gentle_measurement`: Winter's Gentle Measurement Lemma
  (`lemma:gentle-measurement`, `main.tex:819-821`).
* `Papers.arxiv_2304_09846.gentle_measurement_abort`: abort-to-`⊥` gentle measurement bound
  without positivity restriction on `Tr(P ρ)`.
* `Papers.arxiv_2304_09846.distinguishing_implies_mapping`: Distinguishing implies Mapping
  (`impthm:DS`, `main.tex:823-827`).
* `Papers.arxiv_2304_09846.purifiedDeletionState_eq_hadamard`: the Hadamard purification
  identity (`main.tex:768`, `main.tex:937`).
* `Papers.arxiv_2304_09846.hadamard_measure_deletionState`: measuring `H^{⊗ n} |ψ_{x₀,x₁,b}⟩`
  yields `w` with `(x₀ ⊕ x₁) · w = b` with probability `1` (`main.tex:751`, `main.tex:1055`).
* `Papers.arxiv_2304_09846.computational_measure_deletionState`: computational-basis deletion
  measurement yields `x₀` or `x₁` each with probability `1/2` (`main.tex:1045`).
-/

public section

namespace Papers.arxiv_2304_09846

open Cslib.Quantum Matrix Finset
open scoped MatrixOrder ComplexOrder Kronecker BigOperators

/-! ### Bitstring operations and signs -/

/-- Bitwise XOR on length-`n` Boolean strings. -/
@[expose] def bitXor {n : ℕ} (x y : Fin n → Bool) : Fin n → Bool :=
  fun i ↦ xor (x i) (y i)

/-- The all-zero bitstring `0^n`. -/
@[expose] def bitZero (n : ℕ) : Fin n → Bool :=
  fun _ ↦ false

/-- The binary inner product `x · y ∈ {0, 1}` over `𝔽₂`. -/
@[expose] def bitInnerProd {n : ℕ} (x y : Fin n → Bool) : Bool :=
  decide ((∑ i : Fin n, if x i && y i then (1 : ZMod 2) else 0) = 1)

/-- The sign `(-1)^b ∈ {+1, -1} ⊆ ℂ`. -/
@[expose] def phaseSign (b : Bool) : ℂ :=
  if b then -1 else 1

@[simp] theorem bitXor_apply {n : ℕ} (x y : Fin n → Bool) (i : Fin n) :
    bitXor x y i = xor (x i) (y i) :=
  rfl

@[simp] theorem bitZero_apply {n : ℕ} (i : Fin n) : bitZero n i = false :=
  rfl

@[simp] theorem bitXor_self {n : ℕ} (x : Fin n → Bool) : bitXor x x = bitZero n := by
  funext i
  simp [bitXor, bitZero]

@[simp] theorem bitXor_zero_left {n : ℕ} (x : Fin n → Bool) : bitXor (bitZero n) x = x := by
  funext i
  simp [bitXor, bitZero]

@[simp] theorem bitXor_zero_right {n : ℕ} (x : Fin n → Bool) : bitXor x (bitZero n) = x := by
  funext i
  simp [bitXor, bitZero]

theorem bitXor_comm {n : ℕ} (x y : Fin n → Bool) : bitXor x y = bitXor y x := by
  funext i
  simp [bitXor, Bool.xor_comm]

theorem bitXor_assoc {n : ℕ} (x y z : Fin n → Bool) :
    bitXor (bitXor x y) z = bitXor x (bitXor y z) := by
  funext i
  simp [bitXor]

theorem bitXor_left_cancel {n : ℕ} (x y : Fin n → Bool) : bitXor x (bitXor x y) = y := by
  rw [← bitXor_assoc, bitXor_self, bitXor_zero_left]

theorem bitXor_ne_zero_iff {n : ℕ} {x y : Fin n → Bool} :
    bitXor x y ≠ bitZero n ↔ x ≠ y := by
  constructor
  · intro h hxy
    subst hxy
    exact h (bitXor_self x)
  · intro hxy h
    apply hxy
    funext i
    have hi := congrFun h i
    simp only [bitXor_apply, bitZero_apply] at hi
    cases hx : x i <;> cases hy : y i <;> simp_all

@[simp] theorem phaseSign_false : phaseSign false = 1 := rfl

@[simp] theorem phaseSign_true : phaseSign true = -1 := rfl

theorem phaseSign_eq_ite (b : Bool) : phaseSign b = if b then -1 else 1 := rfl

theorem bitInnerProd_eq_decide {n : ℕ} (x y : Fin n → Bool) :
    bitInnerProd x y = decide ((∑ i : Fin n, if x i && y i then (1 : ZMod 2) else 0) = 1) := rfl

theorem phaseSign_xor (a b : Bool) : phaseSign (xor a b) = phaseSign a * phaseSign b := by
  cases a <;> cases b <;> simp [phaseSign]

@[simp] theorem phaseSign_mul_self (b : Bool) : phaseSign b * phaseSign b = 1 := by
  cases b <;> simp [phaseSign]

@[simp] theorem norm_phaseSign (b : Bool) : ‖phaseSign b‖ = 1 := by
  cases b <;> simp [phaseSign]

@[simp] theorem star_phaseSign (b : Bool) : star (phaseSign b) = phaseSign b := by
  cases b <;> simp [phaseSign]

private theorem zmod2_decide_add (a b : ZMod 2) :
    decide (a + b = 1) = xor (decide (a = 1)) (decide (b = 1)) := by
  decide +revert

/-- Bilinearity of `bitInnerProd` in its first argument over `𝔽₂`. -/
theorem bitInnerProd_xor_left {n : ℕ} (x y w : Fin n → Bool) :
    bitInnerProd (bitXor x y) w = xor (bitInnerProd x w) (bitInnerProd y w) := by
  have hbit : ∀ a b c : Bool,
      (if xor a b && c then (1 : ZMod 2) else 0) =
        (if a && c then (1 : ZMod 2) else 0) + (if b && c then (1 : ZMod 2) else 0) := by
    decide
  have hsum :
      (∑ i : Fin n, if bitXor x y i && w i then (1 : ZMod 2) else 0) =
        (∑ i : Fin n, if x i && w i then (1 : ZMod 2) else 0) +
          (∑ i : Fin n, if y i && w i then (1 : ZMod 2) else 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hbit (x i) (y i) (w i)
  simp only [bitInnerProd, hsum, zmod2_decide_add]

theorem bitInnerProd_comm {n : ℕ} (x y : Fin n → Bool) :
    bitInnerProd x y = bitInnerProd y x := by
  simp only [bitInnerProd, Bool.and_comm]

private theorem phaseSign_zmod2_step (b : Bool) (t : ZMod 2) :
    phaseSign (decide ((if b then (1 : ZMod 2) else 0) + t = 1)) =
      phaseSign b * phaseSign (decide (t = 1)) := by
  have h : decide ((if b then (1 : ZMod 2) else 0) + t = 1) = xor b (decide (t = 1)) := by
    cases b <;> revert t <;> decide
  rw [h, phaseSign_xor]

theorem phaseSign_bitInnerProd_eq_prod {n : ℕ} (x y : Fin n → Bool) :
    phaseSign (bitInnerProd x y) = ∏ i : Fin n, phaseSign (x i && y i) := by
  have hprod :
      ∀ s : Finset (Fin n),
        phaseSign (decide ((∑ i ∈ s, if x i && y i then (1 : ZMod 2) else 0) = 1)) =
          ∏ i ∈ s, phaseSign (x i && y i) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp [phaseSign]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih, phaseSign_zmod2_step]
  exact hprod Finset.univ

/-! ### Orthogonal projectors and trace-norm helpers -/

/-- An orthogonal projector `P` on `ℂ^ι`: Hermitian (`Pᴴ = P`) and idempotent (`P * P = P`). -/
structure IsProjector {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Matrix ι ι ℂ) : Prop where
  /-- Hermiticity `Pᴴ = P`. -/
  isHermitian : P.IsHermitian
  /-- Idempotence `P * P = P`. -/
  mul_self : P * P = P

namespace IsProjector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The complementary projector `I - P`. -/
theorem one_sub {P : Matrix ι ι ℂ} (hP : IsProjector P) : IsProjector (1 - P) where
  isHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_sub, conjTranspose_one, hP.isHermitian.eq]
  mul_self := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hP.mul_self]
    abel

/-- Every orthogonal projector is positive semidefinite. -/
theorem posSemidef {P : Matrix ι ι ℂ} (hP : IsProjector P) : P.PosSemidef := by
  have h : P = Pᴴ * P := by rw [hP.isHermitian.eq, hP.mul_self]
  rw [h]
  exact Matrix.posSemidef_conjTranspose_mul_self P

/-- Orthogonal sum of mutually orthogonal projectors is a projector. -/
theorem add_of_mul_eq_zero {P₀ P₁ : Matrix ι ι ℂ} (h₀ : IsProjector P₀) (h₁ : IsProjector P₁)
    (horth : P₀ * P₁ = 0) : IsProjector (P₀ + P₁) where
  isHermitian := h₀.isHermitian.add h₁.isHermitian
  mul_self := by
    have horth' : P₁ * P₀ = 0 := by
      have h := congrArg Matrix.conjTranspose horth
      rw [conjTranspose_mul, conjTranspose_zero, h₀.isHermitian.eq, h₁.isHermitian.eq] at h
      exact h
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, h₀.mul_self, h₁.mul_self, horth, horth',
      add_zero, zero_add]

/-- Conjugate of a projector by a unitary matrix is a projector. -/
theorem conj_unitary {P U : Matrix ι ι ℂ} (hP : IsProjector P) (hU : U ∈ unitaryGroup ι ℂ) :
    IsProjector (Uᴴ * P * U) where
  isHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
      hP.isHermitian.eq, Matrix.mul_assoc]
  mul_self := by
    have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
    calc
      (Uᴴ * P * U) * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U := by
        simp only [Matrix.mul_assoc]
      _ = Uᴴ * (P * P) * U := by rw [hUU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Uᴴ * P * U := by rw [hP.mul_self]

/-- A pure state `|ψ⟩⟨ψ|` of a unit vector is a rank-one orthogonal projector. -/
theorem pureState {ψ : EuclideanSpace ℂ ι} (hψ : ‖ψ‖ = 1) :
    IsProjector (Cslib.Quantum.pureState ψ) where
  isHermitian := (posSemidef_pureState ψ).isHermitian
  mul_self := pureState_mul_self_of_norm_eq_one ψ hψ

/-- Tensor product of two orthogonal projectors is an orthogonal projector. -/
theorem kronecker {κ : Type*} [Fintype κ] [DecidableEq κ] {A : Matrix ι ι ℂ}
    {B : Matrix κ κ ℂ} (hA : IsProjector A) (hB : IsProjector B) :
    IsProjector (A ⊗ₖ B) where
  isHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_kronecker, hA.isHermitian.eq, hB.isHermitian.eq]
  mul_self := by
    rw [← Matrix.mul_kronecker_mul, hA.mul_self, hB.mul_self]

/-- The identity matrix is an orthogonal projector. -/
theorem one : IsProjector (1 : Matrix ι ι ℂ) where
  isHermitian := Matrix.isHermitian_one
  mul_self := Matrix.one_mul 1

/-- The zero matrix is an orthogonal projector. -/
theorem zero : IsProjector (0 : Matrix ι ι ℂ) where
  isHermitian := Matrix.isHermitian_zero
  mul_self := Matrix.zero_mul 0

/-- Diagonal 0-1 matrices are orthogonal projectors. -/
theorem diagonal_ite (p : ι → Prop) [DecidablePred p] :
    IsProjector (Matrix.diagonal fun i : ι ↦ if p i then (1 : ℂ) else 0) where
  isHermitian := by
    rw [Matrix.IsHermitian, diagonal_conjTranspose]
    congr 1
    funext i
    by_cases hp : p i <;> simp [hp]
  mul_self := by
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases hp : p i <;> simp [hp]

end IsProjector

private theorem re_trace_mul_conjTranspose_le {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι ℂ) :
    (A * Bᴴ).trace.re ≤
      Real.sqrt (A * Aᴴ).trace.re * Real.sqrt (B * Bᴴ).trace.re := by
  let a : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij ↦ A ij.1 ij.2
  let b : EuclideanSpace ℂ (ι × ι) := WithLp.toLp 2 fun ij ↦ B ij.1 ij.2
  have ha : coefficients a = A := rfl
  have hb : coefficients b = B := rfl
  have hn (x : EuclideanSpace ℂ (ι × ι)) :
      ‖x‖ = Real.sqrt ((coefficients x) * (coefficients x)ᴴ).trace.re := by
    rw [trace_mul_comm, ← inner_eq_trace_coefficients]
    change ‖x‖ = Real.sqrt (RCLike.re (inner ℂ x x))
    rw [← norm_sq_eq_re_inner]
    exact (Real.sqrt_sq (norm_nonneg _)).symm
  have h := re_inner_le_norm (𝕜 := ℂ) b a
  change (inner ℂ b a).re ≤ _ at h
  rw [inner_eq_trace_coefficients, ha, hb, trace_mul_comm, hn b, hn a, ha, hb] at h
  exact h.trans_eq (mul_comm _ _)

/-- **Cauchy–Schwarz inequality for the matrix trace norm**:
`‖X Y‖₁ ≤ √(Tr(Xᴴ X)) · √(Tr(Yᴴ Y))`. -/
theorem traceNorm_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] (X Y : Matrix ι ι ℂ) :
    (X * Y).traceNorm ≤ Real.sqrt (Xᴴ * X).trace.re * Real.sqrt (Yᴴ * Y).trace.re := by
  obtain ⟨U, hU, hval, _⟩ := traceNorm_eq_max_re_trace (X * Y)
  have hUU : U * Uᴴ = 1 := (Matrix.mem_unitaryGroup_iff).mp hU
  have hrew : (Uᴴ * (X * Y)).trace = ((Uᴴ * X) * (Yᴴ)ᴴ).trace := by
    rw [conjTranspose_conjTranspose, Matrix.mul_assoc]
  have hcs := re_trace_mul_conjTranspose_le (Uᴴ * X) Yᴴ
  rw [← hrew, hval] at hcs
  have hX : ((Uᴴ * X) * (Uᴴ * X)ᴴ).trace = (Xᴴ * X).trace := by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, ← Matrix.mul_assoc X Xᴴ,
      trace_mul_comm Uᴴ, Matrix.mul_assoc, hUU, Matrix.mul_one, trace_mul_comm]
  have hY : (Yᴴ * (Yᴴ)ᴴ).trace = (Yᴴ * Y).trace := by
    rw [conjTranspose_conjTranspose]
  rwa [hX, hY] at hcs

/-- The trace norm of a positive semidefinite matrix equals the real part of its trace. -/
theorem traceNorm_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) : A.traceNorm = A.trace.re := by
  unfold Matrix.traceNorm
  have hsqrt : CFC.sqrt (Aᴴ * A) = A :=
    CFC.sqrt_unique (by rw [hA.isHermitian.eq]) hA.nonneg
  rw [hsqrt]

/-- Block-diagonal matrix on `Option ι` placing `A` on the `some` block and `c` on the `none`
(`⊥`) entry. -/
@[expose] def optionBlock {ι : Type*} (A : Matrix ι ι ℂ) (c : ℂ) :
    Matrix (Option ι) (Option ι) ℂ :=
  fun i j ↦ match i, j with
  | some a, some b => A a b
  | none, none => c
  | _, _ => 0

@[simp] theorem optionBlock_some_some {ι : Type*} (A : Matrix ι ι ℂ) (c : ℂ) (a b : ι) :
    optionBlock A c (some a) (some b) = A a b := rfl

@[simp] theorem optionBlock_none_none {ι : Type*} (A : Matrix ι ι ℂ) (c : ℂ) :
    optionBlock A c none none = c := rfl

@[simp] theorem optionBlock_some_none {ι : Type*} (A : Matrix ι ι ℂ) (c : ℂ) (a : ι) :
    optionBlock A c (some a) none = 0 := rfl

@[simp] theorem optionBlock_none_some {ι : Type*} (A : Matrix ι ι ℂ) (c : ℂ) (b : ι) :
    optionBlock A c none (some b) = 0 := rfl

theorem optionBlock_add {ι : Type*} (A B : Matrix ι ι ℂ) (a b : ℂ) :
    optionBlock A a + optionBlock B b = optionBlock (A + B) (a + b) := by
  ext i j
  cases i <;> cases j <;> simp [optionBlock]

theorem optionBlock_sub {ι : Type*} (A B : Matrix ι ι ℂ) (a b : ℂ) :
    optionBlock A a - optionBlock B b = optionBlock (A - B) (a - b) := by
  ext i j
  cases i <;> cases j <;> simp [optionBlock]

theorem optionBlock_smul {ι : Type*} (s : ℂ) (A : Matrix ι ι ℂ) (c : ℂ) :
    s • optionBlock A c = optionBlock (s • A) (s * c) := by
  ext i j
  cases i <;> cases j <;> simp [optionBlock]

theorem optionBlock_conjTranspose {ι : Type*} (A : Matrix ι ι ℂ) (c : ℂ) :
    (optionBlock A c)ᴴ = optionBlock Aᴴ (star c) := by
  ext i j
  cases i <;> cases j <;> simp [optionBlock]

theorem optionBlock_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) (a b : ℂ) :
    optionBlock A a * optionBlock B b = optionBlock (A * B) (a * b) := by
  ext i j
  cases i <;> cases j <;>
    simp [optionBlock, Matrix.mul_apply, Fintype.sum_option]

theorem trace_optionBlock {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) (c : ℂ) :
    (optionBlock A c).trace = A.trace + c := by
  simp [Matrix.trace, Fintype.sum_option, add_comm]

theorem posSemidef_optionBlock {ι : Type*} [Finite ι] {A : Matrix ι ι ℂ} {c : ℂ}
    (hA : A.PosSemidef) (hc : 0 ≤ c) : (optionBlock A c).PosSemidef := by
  have : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, optionBlock_conjTranspose, hA.isHermitian.eq]
    congr 1
    have him : c.im = 0 := (Complex.nonneg_iff.mp hc).2.symm
    exact Complex.ext (by simp) (by simp [him])
  · have hquad : star v ⬝ᵥ optionBlock A c *ᵥ v =
        (star (v ∘ some) ⬝ᵥ A *ᵥ (v ∘ some)) + star (v none) * c * v none := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, optionBlock_none_none,
        optionBlock_none_some, optionBlock_some_none, optionBlock_some_some, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Pi.star_apply, Function.comp_apply]
      ring
    rw [hquad]
    have h1 : 0 ≤ star (v ∘ some) ⬝ᵥ A *ᵥ (v ∘ some) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (v ∘ some)
    have h2 : 0 ≤ star (v none) * c * v none := by
      have hre : star (v none) * c * v none = c * (star (v none) * v none) := by ring
      rw [hre]
      exact mul_nonneg hc (star_mul_self_nonneg (v none))
    exact add_nonneg h1 h2

theorem isDensityMatrix_optionBlock {ι : Type*} [Fintype ι] {A : Matrix ι ι ℂ} {c : ℝ}
    (hA : A.PosSemidef) (hc : 0 ≤ c) (htr : A.trace + (c : ℂ) = 1) :
    IsDensityMatrix (optionBlock A c) where
  posSemidef := posSemidef_optionBlock hA (Complex.nonneg_iff.mpr ⟨hc, rfl⟩)
  trace_eq_one := by rw [trace_optionBlock, htr]

/-- The trace norm of a block-diagonal `optionBlock` matrix is the sum of the two block norms. -/
theorem traceNorm_optionBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (c : ℂ) :
    (optionBlock A c).traceNorm = A.traceNorm + ‖c‖ := by
  unfold Matrix.traceNorm
  have hgram : (optionBlock A c)ᴴ * optionBlock A c =
      optionBlock (Aᴴ * A) ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    rw [optionBlock_conjTranspose, optionBlock_mul]
    congr 1
    rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
  have hH : (CFC.sqrt (Aᴴ * A)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hsqrt : CFC.sqrt ((optionBlock A c)ᴴ * optionBlock A c) =
      optionBlock (CFC.sqrt (Aᴴ * A)) (‖c‖ : ℂ) := by
    rw [hgram]
    apply CFC.sqrt_unique _
      (posSemidef_optionBlock hH (Complex.nonneg_iff.mpr ⟨norm_nonneg c, rfl⟩)).nonneg
    rw [optionBlock_mul, CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self A).nonneg]
    congr 1
    norm_cast
    ring
  rw [hsqrt, trace_optionBlock, Complex.add_re, Complex.ofReal_re]

/-- Trace distance between two block-diagonal `optionBlock` matrices splits additively across the
quantum register block and the `⊥` probability mass. -/
theorem traceDistance_optionBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℂ) (a b : ℝ) :
    traceDistance (optionBlock A a) (optionBlock B b) =
      traceDistance A B + |a - b| / 2 := by
  unfold traceDistance
  rw [optionBlock_sub, ← Complex.ofReal_sub, traceNorm_optionBlock, Complex.norm_real,
    Real.norm_eq_abs, add_div]

/-! ### Gentle Measurement Lemma (`lemma:gentle-measurement`, `main.tex:819-821`) -/

/-- The trace of `P ρ` lies in `[0, 1]` for a density matrix `ρ` and orthogonal projector `P`. -/
theorem trace_projector_mul_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ P : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) (hP : IsProjector P) :
    0 ≤ (P * ρ).trace.re ∧ (P * ρ).trace.re ≤ 1 := by
  have h1 : (P * ρ * P).PosSemidef := by
    simpa only [hP.isHermitian.eq] using hρ.posSemidef.mul_mul_conjTranspose_same P
  have htr1 : (P * ρ * P).trace = (P * ρ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.mul_self]
  have hge : 0 ≤ (P * ρ).trace.re := by
    rw [← htr1]
    exact (Complex.nonneg_iff.mp h1.trace_nonneg).1
  have h2 : ((1 - P) * ρ * (1 - P)).PosSemidef := by
    have h := hρ.posSemidef.mul_mul_conjTranspose_same (1 - P)
    rwa [hP.one_sub.isHermitian.eq] at h
  have htr2 : ((1 - P) * ρ * (1 - P)).trace = 1 - (P * ρ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.one_sub.mul_self, Matrix.sub_mul,
      Matrix.one_mul, Matrix.trace_sub, hρ.trace_eq_one]
  have hle : 0 ≤ 1 - (P * ρ).trace.re := by
    have hnn := (Complex.nonneg_iff.mp h2.trace_nonneg).1
    rw [htr2, Complex.sub_re, Complex.one_re] at hnn
    exact hnn
  exact ⟨hge, by linarith⟩

/-- **Subnormalized Gentle Measurement**: for a density matrix `ρ` and orthogonal projector `P`
with `Tr(P ρ) ≥ 1 - δ`, the trace norm `‖ρ - P ρ P‖₁` is at most `2 √δ`. -/
theorem gentle_measurement_subnormalized {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ P : Matrix ι ι ℂ} {δ : ℝ} (hρ : IsDensityMatrix ρ) (hP : IsProjector P)
    (hδ : 1 - δ ≤ (P * ρ).trace.re) :
    (ρ - P * ρ * P).traceNorm ≤ 2 * Real.sqrt δ := by
  set p : ℝ := (P * ρ).trace.re
  have ⟨_, hp1⟩ := trace_projector_mul_bounds hρ hP
  have h1mp : 1 - p ≤ δ := by linarith
  let A := CFC.sqrt ρ
  have hA_psd : A.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hA_herm : Aᴴ = A := hA_psd.isHermitian.eq
  have hA2 : A * A = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.posSemidef.nonneg
  have hsplit : ρ - P * ρ * P = A * (A * (1 - P)) + ((1 - P) * A) * (A * P) := by
    rw [← Matrix.mul_assoc A A (1 - P), hA2, ← Matrix.mul_assoc ((1 - P) * A) A P,
      Matrix.mul_assoc (1 - P) A A, hA2, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul,
      Matrix.one_mul, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : (Aᴴ * A).trace.re = 1 := by
    rw [hA_herm, hA2, hρ.trace_eq_one, Complex.one_re]
  have h2 : ((A * (1 - P))ᴴ * (A * (1 - P))).trace.re = 1 - p := by
    rw [conjTranspose_mul, hA_herm, hP.one_sub.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc A A (1 - P), hA2, Matrix.trace_mul_comm (1 - P),
      Matrix.mul_assoc ρ (1 - P) (1 - P), hP.one_sub.mul_self, Matrix.mul_sub, Matrix.mul_one,
      Matrix.trace_sub, hρ.trace_eq_one, Matrix.trace_mul_comm ρ P, Complex.sub_re, Complex.one_re]
  have h3 : (((1 - P) * A)ᴴ * ((1 - P) * A)).trace.re = 1 - p := by
    rw [conjTranspose_mul, hA_herm, hP.one_sub.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc (1 - P) (1 - P) A, hP.one_sub.mul_self, Matrix.trace_mul_comm A,
      Matrix.mul_assoc, hA2, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      hρ.trace_eq_one, Complex.sub_re, Complex.one_re]
  have h4 : ((A * P)ᴴ * (A * P)).trace.re = p := by
    rw [conjTranspose_mul, hA_herm, hP.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc A A P, hA2, Matrix.trace_mul_comm P, Matrix.mul_assoc ρ P P,
      hP.mul_self, Matrix.trace_mul_comm ρ P]
  have hcs₁ := traceNorm_mul_le A (A * (1 - P))
  have hcs₂ := traceNorm_mul_le ((1 - P) * A) (A * P)
  rw [h1, h2, Real.sqrt_one, one_mul] at hcs₁
  rw [h3, h4] at hcs₂
  have hp_sqrt : Real.sqrt p ≤ 1 := Real.sqrt_le_one.mpr hp1
  have hcs₂' : (((1 - P) * A) * (A * P)).traceNorm ≤ Real.sqrt (1 - p) := by
    calc
      (((1 - P) * A) * (A * P)).traceNorm ≤ Real.sqrt (1 - p) * Real.sqrt p := hcs₂
      _ ≤ Real.sqrt (1 - p) * 1 :=
        mul_le_mul_of_nonneg_left hp_sqrt (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 - p) := mul_one _
  have hsqrt_le : Real.sqrt (1 - p) ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1mp
  calc
    (ρ - P * ρ * P).traceNorm
        = (A * (A * (1 - P)) + ((1 - P) * A) * (A * P)).traceNorm := by rw [hsplit]
    _ ≤ (A * (A * (1 - P))).traceNorm + (((1 - P) * A) * (A * P)).traceNorm :=
      traceNorm_add_le _ _
    _ ≤ Real.sqrt (1 - p) + Real.sqrt (1 - p) := add_le_add hcs₁ hcs₂'
    _ ≤ 2 * Real.sqrt δ := by linarith

/-- **Gentle Measurement Lemma** (Winter 1999; `lemma:gentle-measurement`, `main.tex:819-821`):
for a quantum state `ρ` and projective measurement `(P, I - P)` with `Tr(P ρ) ≥ 1 - δ` and
`Tr(P ρ) > 0`, the post-selected state `ρ' = P ρ P / Tr(P ρ)` satisfies
`TD(ρ, ρ') ≤ 2 √δ`. -/
theorem gentle_measurement {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ P : Matrix ι ι ℂ} {δ : ℝ} (hρ : IsDensityMatrix ρ) (hP : IsProjector P)
    (hδ : 1 - δ ≤ (P * ρ).trace.re) (hpos : 0 < (P * ρ).trace.re) :
    traceDistance ρ ((((P * ρ).trace.re : ℂ)⁻¹) • (P * ρ * P)) ≤ 2 * Real.sqrt δ := by
  set p : ℝ := (P * ρ).trace.re
  have ⟨_, hp1⟩ := trace_projector_mul_bounds hρ hP
  have h1mp : 1 - p ≤ δ := by linarith
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have hsub := gentle_measurement_subnormalized hρ hP (δ := 1 - p) (by linarith)
  have hPρP_psd : (P * ρ * P).PosSemidef := by
    simpa only [hP.isHermitian.eq] using hρ.posSemidef.mul_mul_conjTranspose_same P
  have hPρP_tr : (P * ρ * P).trace.re = p := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hP.mul_self]
  have hdiff : ρ - ((p : ℂ)⁻¹ • (P * ρ * P)) =
      (ρ - P * ρ * P) - ((((p⁻¹ - 1 : ℝ) : ℂ)) • (P * ρ * P)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, sub_smul, one_smul]
    abel
  have hscale_nn : 0 ≤ p⁻¹ - 1 := by
    have : (1 : ℝ) ≤ p⁻¹ := (one_le_inv₀ hpos).mpr hp1
    linarith
  have htail : ((((p⁻¹ - 1 : ℝ) : ℂ)) • (P * ρ * P)).traceNorm = 1 - p := by
    rw [traceNorm_smul, Complex.norm_real, Real.norm_of_nonneg hscale_nn,
      traceNorm_posSemidef hPρP_psd, hPρP_tr]
    have hp_ne : p ≠ 0 := ne_of_gt hpos
    field_simp [hp_ne]
  have h1mp_le_sqrt : 1 - p ≤ Real.sqrt (1 - p) := by
    have hsq : (1 - p) ^ 2 ≤ 1 - p := by nlinarith
    calc
      1 - p = Real.sqrt ((1 - p) ^ 2) := (Real.sqrt_sq h1mp_nn).symm
      _ ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt hsq
  have hsqrt_le : Real.sqrt (1 - p) ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1mp
  unfold traceDistance
  rw [hdiff, sub_eq_add_neg]
  have htri := traceNorm_add_le (ρ - P * ρ * P) (-((((p⁻¹ - 1 : ℝ) : ℂ)) • (P * ρ * P)))
  rw [traceNorm_neg, htail] at htri
  linarith

/-- **Abort-to-`⊥` Gentle Measurement**: replacing `ρ` (embedded in `Option ι`) with the
block-diagonal state `P ρ P ⊕ (1 - Tr(P ρ)) |⊥⟩⟨⊥|` incurs trace distance at most `2 √δ`,
holding unconditionally even if `Tr(P ρ) = 0`. -/
theorem gentle_measurement_abort {ι : Type*} [Fintype ι] [DecidableEq ι]
    {ρ P : Matrix ι ι ℂ} {δ : ℝ} (hρ : IsDensityMatrix ρ) (hP : IsProjector P)
    (hδ : 1 - δ ≤ (P * ρ).trace.re) :
    traceDistance (optionBlock ρ 0) (optionBlock (P * ρ * P) (1 - (P * ρ).trace.re)) ≤
      2 * Real.sqrt δ := by
  set p : ℝ := (P * ρ).trace.re
  have ⟨_, hp1⟩ := trace_projector_mul_bounds hρ hP
  have h1mp : 1 - p ≤ δ := by linarith
  have h1mp_nn : 0 ≤ 1 - p := by linarith
  have h1mp_le_sqrt : 1 - p ≤ Real.sqrt (1 - p) := by
    have hsq : (1 - p) ^ 2 ≤ 1 - p := by nlinarith
    calc
      1 - p = Real.sqrt ((1 - p) ^ 2) := (Real.sqrt_sq h1mp_nn).symm
      _ ≤ Real.sqrt (1 - p) := Real.sqrt_le_sqrt hsq
  have hsub := gentle_measurement_subnormalized hρ hP (δ := 1 - p) (by linarith)
  have hsqrt_le : Real.sqrt (1 - p) ≤ Real.sqrt δ := Real.sqrt_le_sqrt h1mp
  rw [show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
    show (1 - (p : ℂ)) = (((1 - p : ℝ) : ℂ)) by push_cast; rfl,
    traceDistance_optionBlock]
  unfold traceDistance
  rw [zero_sub, abs_neg, abs_of_nonneg h1mp_nn]
  linarith

/-! ### Distinguishing implies Mapping (`impthm:DS`, `main.tex:823-827`) -/

private theorem toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    (A.toEuclideanLin x).ofLp = A *ᵥ x.ofLp :=
  rfl

private theorem toEuclideanLin_conjTranspose_inner {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℂ x (A.toEuclideanLin y) = inner ℂ (Aᴴ.toEuclideanLin x) y := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, toEuclideanLin_ofLp, dotProduct,
    Matrix.mulVec, conjTranspose_apply, Pi.star_apply]
  trans (∑ i : ι, ∑ j : ι, A i j * y.ofLp j * star (x.ofLp i))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [star_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [star_mul, star_star]
    ring

/-- **Distinguishing implies Mapping** (`impthm:DS`, `main.tex:823-827`, Bartusek–Khurana 2022):
for a projector `D`, orthogonal projectors `P₀, P₁`, and a state `ψ ∈ Im(P₀ + P₁)` with `‖ψ‖ ≤ 1`,
`‖P₁ D P₀ ψ‖² + ‖P₀ D P₁ ψ‖² ≥ (1/2) (‖D ψ‖² - (‖D P₀ ψ‖² + ‖D P₁ ψ‖²))²`. -/
theorem distinguishing_implies_mapping {ι : Type*} [Fintype ι] [DecidableEq ι]
    {D P₀ P₁ : Matrix ι ι ℂ} (hD : IsProjector D) (h₀ : IsProjector P₀) (h₁ : IsProjector P₁)
    (horth : P₀ * P₁ = 0) {ψ : EuclideanSpace ℂ ι} (hψ_norm : ‖ψ‖ ≤ 1)
    (hψ_im : (P₀ + P₁).toEuclideanLin ψ = ψ) :
    (1 / 2 : ℝ) * (‖D.toEuclideanLin ψ‖ ^ 2 -
        (‖D.toEuclideanLin (P₀.toEuclideanLin ψ)‖ ^ 2 +
          ‖D.toEuclideanLin (P₁.toEuclideanLin ψ)‖ ^ 2)) ^ 2 ≤
      ‖P₁.toEuclideanLin (D.toEuclideanLin (P₀.toEuclideanLin ψ))‖ ^ 2 +
        ‖P₀.toEuclideanLin (D.toEuclideanLin (P₁.toEuclideanLin ψ))‖ ^ 2 := by
  set ψ₀ := P₀.toEuclideanLin ψ
  set ψ₁ := P₁.toEuclideanLin ψ
  have hsum : ψ = ψ₀ + ψ₁ := by
    rw [← hψ_im, map_add, LinearMap.add_apply]
  have hmul_apply (M N : Matrix ι ι ℂ) (v : EuclideanSpace ℂ ι) :
      M.toEuclideanLin (N.toEuclideanLin v) = (M * N).toEuclideanLin v := by
    ext i
    simp [Matrix.mulVec_mulVec]
  have horth_inner : inner ℂ ψ₀ ψ₁ = 0 := by
    dsimp only [ψ₀, ψ₁]
    rw [toEuclideanLin_conjTranspose_inner, h₁.isHermitian.eq, hmul_apply]
    have h10 : P₁ * P₀ = 0 := by
      have h := congrArg Matrix.conjTranspose horth
      rw [conjTranspose_mul, conjTranspose_zero, h₀.isHermitian.eq, h₁.isHermitian.eq] at h
      exact h
    rw [h10, map_zero, LinearMap.zero_apply, inner_zero_left]
  have hnorm_sum : ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 ≤ 1 := by
    have hpyth : ‖ψ₀ + ψ₁‖ ^ 2 = ‖ψ₀‖ ^ 2 + ‖ψ₁‖ ^ 2 := by
      rw [norm_add_sq (𝕜 := ℂ), horth_inner, map_zero, mul_zero, add_zero]
    rw [← hpyth, ← hsum]
    nlinarith [norm_nonneg ψ]
  have hD_expand : ‖D.toEuclideanLin ψ‖ ^ 2 =
      ‖D.toEuclideanLin ψ₀‖ ^ 2 + ‖D.toEuclideanLin ψ₁‖ ^ 2 +
        2 * (inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)).re := by
    rw [hsum, map_add, norm_add_sq (𝕜 := ℂ)]
    change ‖D.toEuclideanLin ψ₀‖ ^ 2 +
        2 * (inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)).re +
        ‖D.toEuclideanLin ψ₁‖ ^ 2 = _
    ring
  have hdiff : ‖D.toEuclideanLin ψ‖ ^ 2 -
      (‖D.toEuclideanLin ψ₀‖ ^ 2 + ‖D.toEuclideanLin ψ₁‖ ^ 2) =
      2 * (inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)).re := by
    linarith
  have hcross₁ :
      inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁) =
        inner ℂ ψ₀ (P₀.toEuclideanLin (D.toEuclideanLin ψ₁)) := by
    have h00 : P₀.toEuclideanLin ψ₀ = ψ₀ := by
      dsimp only [ψ₀]
      rw [hmul_apply, h₀.mul_self]
    calc
      inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)
          = inner ℂ (Dᴴ.toEuclideanLin (D.toEuclideanLin ψ₀)) ψ₁ :=
        toEuclideanLin_conjTranspose_inner D (D.toEuclideanLin ψ₀) ψ₁
      _ = inner ℂ (D.toEuclideanLin ψ₀) ψ₁ := by rw [hD.isHermitian.eq, hmul_apply, hD.mul_self]
      _ = inner ℂ (Dᴴ.toEuclideanLin ψ₀) ψ₁ := by rw [hD.isHermitian.eq]
      _ = inner ℂ ψ₀ (D.toEuclideanLin ψ₁) :=
        (toEuclideanLin_conjTranspose_inner D ψ₀ ψ₁).symm
      _ = inner ℂ (P₀ᴴ.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁) := by
        rw [h₀.isHermitian.eq, h00]
      _ = inner ℂ ψ₀ (P₀.toEuclideanLin (D.toEuclideanLin ψ₁)) :=
        (toEuclideanLin_conjTranspose_inner P₀ ψ₀ (D.toEuclideanLin ψ₁)).symm
  have hcross₂ :
      inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁) =
        inner ℂ (P₁.toEuclideanLin (D.toEuclideanLin ψ₀)) ψ₁ := by
    have hDD : D.toEuclideanLin (D.toEuclideanLin ψ₀) = D.toEuclideanLin ψ₀ := by
      rw [hmul_apply, hD.mul_self]
    have h11 : P₁.toEuclideanLin ψ₁ = ψ₁ := by
      dsimp only [ψ₁]
      rw [hmul_apply, h₁.mul_self]
    calc
      inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)
          = inner ℂ (Dᴴ.toEuclideanLin (D.toEuclideanLin ψ₀)) ψ₁ := by
        rw [toEuclideanLin_conjTranspose_inner]
      _ = inner ℂ (D.toEuclideanLin ψ₀) ψ₁ := by rw [hD.isHermitian.eq, hDD]
      _ = inner ℂ (D.toEuclideanLin ψ₀) (P₁.toEuclideanLin ψ₁) := by rw [h11]
      _ = inner ℂ (P₁.toEuclideanLin (D.toEuclideanLin ψ₀)) ψ₁ := by
        rw [toEuclideanLin_conjTranspose_inner, h₁.isHermitian.eq]
  set x : ℝ := |(inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)).re|
  set a : ℝ := ‖ψ₀‖
  set b : ℝ := ‖ψ₁‖
  set u : ℝ := ‖P₀.toEuclideanLin (D.toEuclideanLin ψ₁)‖
  set v : ℝ := ‖P₁.toEuclideanLin (D.toEuclideanLin ψ₀)‖
  have hx_le_au : x ≤ a * u := by
    calc
      x ≤ ‖inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖inner ℂ ψ₀ (P₀.toEuclideanLin (D.toEuclideanLin ψ₁))‖ := by rw [hcross₁]
      _ ≤ a * u := norm_inner_le_norm _ _
  have hx_le_bv : x ≤ b * v := by
    calc
      x ≤ ‖inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)‖ :=
        Complex.abs_re_le_norm _
      _ = ‖inner ℂ (P₁.toEuclideanLin (D.toEuclideanLin ψ₀)) ψ₁‖ := by rw [hcross₂]
      _ ≤ v * b := norm_inner_le_norm _ _
      _ = b * v := mul_comm _ _
  have ha_le1 : a ≤ 1 := by
    have : a ^ 2 ≤ 1 := by nlinarith [sq_nonneg b]
    nlinarith [norm_nonneg ψ₀]
  have hb_le1 : b ≤ 1 := by
    have : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg a]
    nlinarith [norm_nonneg ψ₁]
  have hx_le_u : x ≤ u :=
    hx_le_au.trans (by nlinarith [norm_nonneg (P₀.toEuclideanLin (D.toEuclideanLin ψ₁))])
  have hx_le_v : x ≤ v :=
    hx_le_bv.trans (by nlinarith [norm_nonneg (P₁.toEuclideanLin (D.toEuclideanLin ψ₀))])
  have h2x_sq : (2 * x) ^ 2 ≤ 2 * (v ^ 2 + u ^ 2) := by
    have h1 : 2 * x ≤ v + u := by linarith
    have h2 : (2 * x) ^ 2 ≤ (v + u) ^ 2 := by
      nlinarith [abs_nonneg (inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)).re]
    nlinarith [sq_nonneg (v - u)]
  rw [hdiff]
  have hre_sq :
      (2 * (inner ℂ (D.toEuclideanLin ψ₀) (D.toEuclideanLin ψ₁)).re) ^ 2 = (2 * x) ^ 2 := by
    simp [x, mul_pow, sq_abs]
  rw [hre_sq]
  linarith

/-! ### Deletion superposition states, purification, and Hadamard basis -/

/-- The single-qubit Hadamard basis state `|+⟩` (`false`) or `|-⟩` (`true`). -/
noncomputable def ketHadamard (c : Bool) : EuclideanSpace ℂ Bool :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket false + phaseSign c • ket true)

/-- The rank-one projector `|+⟩⟨+|` (`false`) or `|-⟩⟨-|` (`true`) on a single qubit. -/
noncomputable def hadamardProj (c : Bool) : Matrix Bool Bool ℂ :=
  pureState (ketHadamard c)

/-- The single-bit deletion superposition `(|x₀⟩ + (-1)^b |x₁⟩) / √2` on `n` qubits. -/
noncomputable def deletionState {n : ℕ} (x₀ x₁ : Fin n → Bool) (b : Bool) : Qubits n :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (ket x₀ + phaseSign b • ket x₁)

/-- The purified challenger–adversary state
`(1/2) ∑_{c ∈ {0,1}} |c⟩_C ⊗ (|x₀⟩ + (-1)^c |x₁⟩)_A` (`main.tex:768`, `main.tex:884`). -/
noncomputable def purifiedDeletionState {n : ℕ} (x₀ x₁ : Fin n → Bool) :
    EuclideanSpace ℂ (Bool × (Fin n → Bool)) :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
    (prodState (ket false) (deletionState x₀ x₁ false) +
      prodState (ket true) (deletionState x₀ x₁ true))

private theorem inv_sqrt_two_mul_self_complex :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2⁻¹ : ℂ) := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  rw [← mul_inv, h]

@[simp] theorem ketHadamard_apply (c b : Bool) :
    (ketHadamard c).ofLp b =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b then phaseSign c else 1) := by
  cases b <;> simp [ketHadamard]

@[simp] theorem norm_ketHadamard (c : Bool) : ‖ketHadamard c‖ = 1 := by
  have hsq : ‖ketHadamard c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_bool]
    cases c <;> simp [ketHadamard] <;> ring
  nlinarith [norm_nonneg (ketHadamard c)]

theorem isProjector_hadamardProj (c : Bool) : IsProjector (hadamardProj c) :=
  IsProjector.pureState (norm_ketHadamard c)

theorem hadamardProj_false_add_true : hadamardProj false + hadamardProj true = 1 := by
  ext a b
  cases a <;> cases b <;>
    simp [hadamardProj, pureState_apply, ketHadamard, phaseSign, inv_sqrt_two_mul_self_complex] <;>
    ring

theorem hadamardProj_mul_compl (c : Bool) : hadamardProj c * hadamardProj (!c) = 0 := by
  ext a b
  cases c <;> cases a <;> cases b <;>
    simp [hadamardProj, Matrix.mul_apply, pureState_apply, ketHadamard, phaseSign]

/-- Explicit matrix entry of `hadamardProj c`:
`(1/2) * (if a then (-1)^c else 1) * (if b then (-1)^c else 1)`. -/
theorem hadamardProj_apply (c a b : Bool) :
    hadamardProj c a b =
      ((1 / 2 : ℝ) : ℂ) * (if a then phaseSign c else 1) * (if b then phaseSign c else 1) := by
  cases c <;> cases a <;> cases b <;>
    simp [hadamardProj, pureState_apply, ketHadamard_apply, phaseSign,
      inv_sqrt_two_mul_self_complex]

/-- Explicit coordinate formula for `purifiedDeletionState x₀ x₁`. -/
theorem purifiedDeletionState_apply {n : ℕ} (x₀ x₁ : Fin n → Bool) (c : Bool)
    (y : Fin n → Bool) :
    (purifiedDeletionState x₀ x₁).ofLp (c, y) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (deletionState x₀ x₁ c).ofLp y := by
  cases c <;> simp [purifiedDeletionState, prodState_apply, ket_apply]

/-- The diagonal entry `⟨b|+|⟩⟨+|b⟩ = ⟨b|-|⟩⟨-|b⟩ = 1/2` of either Hadamard projector in the
computational basis (`main.tex:916`). -/
theorem hadamardProj_diag (c b : Bool) : hadamardProj c b b = 1 / 2 := by
  cases c <;> cases b <;>
    simp [hadamardProj, pureState_apply, ketHadamard, phaseSign, inv_sqrt_two_mul_self_complex]

theorem deletionState_apply {n : ℕ} (x₀ x₁ : Fin n → Bool) (b : Bool) (y : Fin n → Bool) :
    (deletionState x₀ x₁ b).ofLp y =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        ((if y = x₀ then 1 else 0) + phaseSign b * (if y = x₁ then 1 else 0)) := by
  simp only [deletionState, WithLp.ofLp_smul, WithLp.ofLp_add, Pi.smul_apply, Pi.add_apply,
    ket_apply, smul_eq_mul]

/-- For distinct `x₀ ≠ x₁`, `deletionState x₀ x₁ b` is a unit vector. -/
theorem norm_deletionState {n : ℕ} {x₀ x₁ : Fin n → Bool} (h : x₀ ≠ x₁) (b : Bool) :
    ‖deletionState x₀ x₁ b‖ = 1 := by
  have hsq : ‖deletionState x₀ x₁ b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm (y : Fin n → Bool) :
        ‖(deletionState x₀ x₁ b).ofLp y‖ ^ 2 =
          if y = x₀ then (1 / 2 : ℝ) else if y = x₁ then (1 / 2 : ℝ) else 0 := by
      rw [deletionState_apply]
      by_cases h0 : y = x₀
      · subst h0
        simp [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · by_cases h1 : y = x₁
        · subst h1
          simp [h0, norm_phaseSign, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        · simp [h0, h1]
    simp only [hterm]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₀)]
    simp only [↓reduceIte]
    have herase :
        (∑ y ∈ Finset.univ.erase x₀,
            if y = x₀ then (1 / 2 : ℝ) else if y = x₁ then (1 / 2 : ℝ) else 0) = 1 / 2 := by
      have hcongr :
          (∑ y ∈ Finset.univ.erase x₀,
              if y = x₀ then (1 / 2 : ℝ) else if y = x₁ then (1 / 2 : ℝ) else 0) =
            ∑ y ∈ Finset.univ.erase x₀, if y = x₁ then (1 / 2 : ℝ) else 0 :=
        Finset.sum_congr rfl fun y hy ↦ by simp [(Finset.mem_erase.mp hy).1]
      rw [hcongr, Finset.sum_ite_eq']
      simp [h.symm]
    rw [herase]
    norm_num
  nlinarith [norm_nonneg (deletionState x₀ x₁ b)]

/-- **Purification Hadamard identity** (`main.tex:768`, `main.tex:937`):
`(1/2) ∑_c |c⟩_C ⊗ (|x₀⟩ + (-1)^c |x₁⟩)_A = (1/√2) (|+⟩_C ⊗ |x₀⟩_A + |-⟩_C ⊗ |x₁⟩_A)`. -/
theorem purifiedDeletionState_eq_hadamard {n : ℕ} (x₀ x₁ : Fin n → Bool) :
    purifiedDeletionState x₀ x₁ =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) •
        (prodState (ketHadamard false) (ket x₀) + prodState (ketHadamard true) (ket x₁)) := by
  ext ⟨c, y⟩
  cases c <;> by_cases hx0 : y = x₀ <;> by_cases hx1 : y = x₁ <;>
    simp [purifiedDeletionState, prodState_apply, ket_apply, deletionState_apply,
      ketHadamard_apply, phaseSign, hx0, hx1] <;>
    split_ifs <;> ring

/-- For distinct `x₀ ≠ x₁`, `purifiedDeletionState x₀ x₁` is a unit vector. -/
theorem norm_purifiedDeletionState {n : ℕ} {x₀ x₁ : Fin n → Bool} (h : x₀ ≠ x₁) :
    ‖purifiedDeletionState x₀ x₁‖ = 1 := by
  have hsq : ‖purifiedDeletionState x₀ x₁‖ ^ 2 = 1 := by
    rw [purifiedDeletionState, norm_smul, mul_pow]
    have horth :
        inner ℂ (prodState (ket false) (deletionState x₀ x₁ false))
          (prodState (ket true) (deletionState x₀ x₁ true)) = 0 := by
      rw [inner_prodState]
      have hk : inner ℂ (ket false) (ket true) = 0 := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
      rw [hk, zero_mul]
    rw [norm_add_sq (𝕜 := ℂ), horth, map_zero, mul_zero, add_zero, norm_prodState, norm_prodState,
      norm_ket, norm_ket, norm_deletionState h false, norm_deletionState h true]
    simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  nlinarith [norm_nonneg (purifiedDeletionState x₀ x₁)]

/-- Measuring `deletionState x₀ x₁ b` in the computational basis yields `x₀` with probability `1/2`,
`x₁` with probability `1/2`, and every other string with probability `0` (`main.tex:1045`). -/
theorem computational_measure_deletionState {n : ℕ} {x₀ x₁ : Fin n → Bool} (h : x₀ ≠ x₁)
    (b : Bool) (y : Fin n → Bool) :
    ‖(deletionState x₀ x₁ b).ofLp y‖ ^ 2 =
      if y = x₀ ∨ y = x₁ then (1 / 2 : ℝ) else 0 := by
  rw [deletionState_apply]
  by_cases h0 : y = x₀
  · subst h0
    simp [h, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  · by_cases h1 : y = x₁
    · subst h1
      simp [h0, norm_phaseSign, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    · simp [h0, h1]

/-- The `n`-qubit Hadamard transform matrix `H^{⊗ n}`. -/
noncomputable def hadamardAllMatrix (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  fun y x ↦ (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * phaseSign (bitInnerProd y x)

/-- Evaluating `hadamardCodes 0 k` on any computational basis state `|z⟩` applies Hadamard gates
with exact phase signs `(-1)^{r_i ∧ z_i}` on the first `k` qubits. -/
theorem eval_hadamardCodes_ket_any {n k : ℕ} (hk : 0 + k ≤ n) (z : Fin n → Bool) :
    Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 k)) (ket z) =
      ∑ r : Fin k → Bool,
        ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ k *
          ∏ i : Fin k, phaseSign (r i && z (blockEmb 0 hk i))) •
        ket (glue (blockEmb 0 hk) r z) := by
  induction k with
  | zero =>
    have hg (r : Fin 0 → Bool) : glue (blockEmb 0 hk) r z = z := by
      funext i
      rw [glue_blockEmb_apply]
      exact dite_eq_right_iff.mpr fun h ↦ by omega
    simp [hadamardCodes, hg]
  | succ k ih =>
    have hk' : 0 + k ≤ n := by omega
    have hkt : k < n := by omega
    rw [hadamardCodes, List.range_succ, List.map_append, Circuit.ofCodes_append,
      Circuit.eval_append, List.map_singleton, Nat.zero_add]
    change Circuit.eval (Circuit.ofCodes n [(true, k, [])])
      (Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 k)) (ket z)) = _
    rw [ih hk']
    obtain ⟨g, hg⟩ : ∃ g, GateCode.toPlacedGate? n (true, k, []) = some g :=
      Option.isSome_iff_exists.mp (GateCode.isSome_toPlacedGate?_iff.mpr ⟨hkt, rfl⟩)
    have hC : Circuit.ofCodes n [(true, k, [])] = [g] := by
      simp [Circuit.ofCodes, hg]
    rw [hC, Circuit.eval_cons, Circuit.eval_nil, map_sum]
    simp only [map_smul, GateCode.eval_toPlacedGate_hadamard_ket hg hkt]
    have hlast (r : Fin k → Bool) : glue (blockEmb 0 hk') r z ⟨k, hkt⟩ = z ⟨k, hkt⟩ := by
      rw [glue_blockEmb_apply, dite_eq_right (by simp)]
    have hupd (r : Fin k → Bool) (c : Bool) :
        Function.update (glue (blockEmb 0 hk') r z) ⟨k, hkt⟩ c =
          glue (blockEmb 0 hk) (Fin.snoc r c) z := by
      funext i
      by_cases hi : (i : ℕ) = k
      · rw [show i = ⟨k, hkt⟩ from Fin.ext hi, Function.update_self, glue_blockEmb_apply,
          dite_eq_left (by simp)]
        simp [Fin.snoc]
      · rw [Function.update_of_ne (fun h ↦ hi (congrArg Fin.val h)), glue_blockEmb_apply,
          glue_blockEmb_apply]
        by_cases hi' : 0 ≤ (i : ℕ) ∧ (i : ℕ) < 0 + k
        · rw [dite_eq_left hi', dite_eq_left ⟨hi'.1, by omega⟩]
          rw [show (⟨i - 0, by omega⟩ : Fin (k + 1)) = Fin.castSucc ⟨i - 0, by omega⟩ from rfl,
            Fin.snoc_castSucc]
        · rw [dite_eq_right hi', dite_eq_right (by omega)]
    simp only [hlast, hupd, smul_sum, smul_smul]
    rw [← (Fin.snocEquiv fun _ ↦ Bool).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.snocEquiv_apply]
    apply Finset.sum_congr rfl
    intro c _
    apply Finset.sum_congr rfl
    intro r _
    congr 1
    rw [pow_succ, Fin.prod_univ_castSucc]
    have hcast (i : Fin k) :
        (Fin.snoc r c : Fin (k + 1) → Bool) i.castSucc = r i ∧
          blockEmb 0 hk i.castSucc = blockEmb 0 hk' i := by
      refine ⟨by simp, Fin.ext (by simp [blockEmb])⟩
    have hlast_emb :
        (Fin.snoc r c : Fin (k + 1) → Bool) (Fin.last k) = c ∧
          blockEmb 0 hk (Fin.last k) = ⟨k, hkt⟩ := by
      refine ⟨by simp, Fin.ext (by simp [blockEmb])⟩
    have hprod_eq :
        (∏ i : Fin k, phaseSign ((Fin.snoc r c : Fin (k + 1) → Bool) i.castSucc &&
            z (blockEmb 0 hk i.castSucc))) =
          ∏ i : Fin k, phaseSign (r i && z (blockEmb 0 hk' i)) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [(hcast i).1, (hcast i).2]
    rw [hprod_eq, hlast_emb.1, hlast_emb.2, Bool.and_comm c (z ⟨k, hkt⟩)]
    simp only [phaseSign]
    ring

/-- The `n`-qubit Hadamard transform `hadamardAllMatrix n` coincides with the circuit matrix of
`hadamardCodes 0 n`. -/
theorem hadamardAllMatrix_eq_circuit_matrix (n : ℕ) :
    hadamardAllMatrix n =
      (Circuit.matrix (Circuit.ofCodes n (hadamardCodes 0 n)) :
        Matrix (Fin n → Bool) (Fin n → Bool) ℂ) := by
  ext y x
  have hn : 0 + n ≤ n := by omega
  rw [← Circuit.eval_ket_apply, eval_hadamardCodes_ket_any hn x,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hglue (r : Fin n → Bool) : glue (blockEmb 0 hn) r x = r := by
    funext i
    rw [glue_blockEmb_apply, dite_eq_left ⟨Nat.zero_le _, by omega⟩]
    simp
  have hemb (i : Fin n) : blockEmb 0 hn i = i := Fin.ext (by simp [blockEmb])
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hglue, hemb, ket_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hadamardAllMatrix, phaseSign_bitInnerProd_eq_prod]

/-- The `n`-qubit Hadamard transform `H^{⊗ n}` is unitary. -/
theorem hadamardAllMatrix_mem_unitaryGroup (n : ℕ) :
    hadamardAllMatrix n ∈ unitaryGroup (Fin n → Bool) ℂ := by
  rw [hadamardAllMatrix_eq_circuit_matrix]
  exact (Circuit.matrix (Circuit.ofCodes n (hadamardCodes 0 n))).2

/-- Applying `H^{⊗ n}` to `deletionState x₀ x₁ b` produces an amplitude at `w` that vanishes
whenever `(x₀ ⊕ x₁) · w ≠ b` (`main.tex:751`, `main.tex:1055`). -/
theorem hadamardAll_deletionState_apply {n : ℕ} (x₀ x₁ : Fin n → Bool) (b : Bool)
    (w : Fin n → Bool) :
    ((hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b)).ofLp w =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (n + 1) * phaseSign (bitInnerProd w x₀) *
        (1 + phaseSign (xor b (bitInnerProd (bitXor x₀ x₁) w))) := by
  have hlin (z : Fin n → Bool) :
      ((hadamardAllMatrix n).toEuclideanLin (ket z)).ofLp w =
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ n * phaseSign (bitInnerProd w z) := by
    simp [Matrix.mulVec, dotProduct, ket_apply, hadamardAllMatrix]
  rw [deletionState, map_smul, map_add, map_smul, WithLp.ofLp_smul, WithLp.ofLp_add,
    WithLp.ofLp_smul, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    hlin x₀, hlin x₁]
  have hphase : phaseSign (bitInnerProd w x₁) =
      phaseSign (bitInnerProd w x₀) * phaseSign (bitInnerProd (bitXor x₀ x₁) w) := by
    rw [bitInnerProd_comm w x₁, bitInnerProd_comm w x₀, bitInnerProd_xor_left, phaseSign_xor,
      ← mul_assoc, phaseSign_mul_self, one_mul]
  rw [hphase, phaseSign_xor, pow_succ]
  ring

/-- **Correctness of Hadamard decryption** (`main.tex:751`, `main.tex:1055`): measuring
`H^{⊗ n} |ψ_{x₀,x₁,b}⟩` in the computational basis yields a string `w` with `(x₀ ⊕ x₁) · w = b`
with probability `1`. -/
theorem hadamard_measure_deletionState {n : ℕ} {x₀ x₁ : Fin n → Bool} (h : x₀ ≠ x₁) (b : Bool) :
    measureProb ((hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b))
      (Finset.univ.filter fun w ↦ bitInnerProd (bitXor x₀ x₁) w = b) = 1 := by
  set ψ := (hadamardAllMatrix n).toEuclideanLin (deletionState x₀ x₁ b)
  have hψ_norm : ‖ψ‖ = 1 := by
    have hU := hadamardAllMatrix_eq_circuit_matrix n
    have heq :
        ψ = Circuit.eval (Circuit.ofCodes n (hadamardCodes 0 n)) (deletionState x₀ x₁ b) := by
      ext w
      simp [ψ, hU, Circuit.eval, unitaryEquiv_apply]
    rw [heq, Circuit.norm_eval, norm_deletionState h b]
  have hcompl :
      measureProb ψ (Finset.univ.filter fun w ↦ bitInnerProd (bitXor x₀ x₁) w = b)ᶜ = 0 := by
    rw [measureProb]
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    have hne : bitInnerProd (bitXor x₀ x₁) w ≠ b := by
      simpa using hw
    have hxor : xor b (bitInnerProd (bitXor x₀ x₁) w) = true := by
      cases hb : b <;> cases hi : bitInnerProd (bitXor x₀ x₁) w <;> simp_all
    have hval : ψ.ofLp w = 0 := by
      dsimp only [ψ]
      rw [hadamardAll_deletionState_apply, hxor, phaseSign_true]
      ring
    simp [hval]
  have htot := measureProb_compl ψ (Finset.univ.filter fun w ↦ bitInnerProd (bitXor x₀ x₁) w = b)
  rw [hcompl, hψ_norm, one_pow] at htot
  linarith

/-! ### Non-degenerate witnesses for `gentle_measurement` and `distinguishing_implies_mapping` -/

/-- Concrete non-degenerate witness for `gentle_measurement` on a 1-qubit pure state `|+⟩`
measured with `|0⟩⟨0|` (`Tr(P ρ) = 1/2`, `δ = 1/2`). -/
theorem gentle_measurement_nonvacuous :
    let ρ : Matrix Bool Bool ℂ := hadamardProj false
    let P : Matrix Bool Bool ℂ := Matrix.diagonal fun b : Bool ↦ if b = false then 1 else 0
    IsDensityMatrix ρ ∧ IsProjector P ∧ 1 - (1 / 2 : ℝ) ≤ (P * ρ).trace.re ∧
      0 < (P * ρ).trace.re ∧
      traceDistance ρ ((((P * ρ).trace.re : ℂ)⁻¹) • (P * ρ * P)) ≤ 2 * Real.sqrt (1 / 2) := by
  intro ρ P
  have hρ : IsDensityMatrix ρ := isDensityMatrix_pureState (norm_ketHadamard false)
  have hP : IsProjector P := IsProjector.diagonal_ite (fun b ↦ b = false)
  have htr : (P * ρ).trace.re = 1 / 2 := by
    simp [P, ρ, Matrix.trace, Matrix.mul_apply, hadamardProj_diag]
  have hδ : 1 - (1 / 2 : ℝ) ≤ (P * ρ).trace.re := by linarith
  have hpos : 0 < (P * ρ).trace.re := by linarith
  exact ⟨hρ, hP, hδ, hpos, gentle_measurement hρ hP hδ hpos⟩

/-- Concrete non-degenerate witness for `distinguishing_implies_mapping` on `|+⟩ = (|0⟩ + |1⟩)/√2`
with `P₀ = |0⟩⟨0|`, `P₁ = |1⟩⟨1|`, and `D = |+⟩⟨+|`. -/
theorem distinguishing_implies_mapping_nonvacuous :
    let D : Matrix Bool Bool ℂ := hadamardProj false
    let P₀ : Matrix Bool Bool ℂ := Matrix.diagonal fun b : Bool ↦ if b = false then 1 else 0
    let P₁ : Matrix Bool Bool ℂ := Matrix.diagonal fun b : Bool ↦ if b = true then 1 else 0
    let ψ : EuclideanSpace ℂ Bool := ketHadamard false
    IsProjector D ∧ IsProjector P₀ ∧ IsProjector P₁ ∧ P₀ * P₁ = 0 ∧ ‖ψ‖ ≤ 1 ∧
      (P₀ + P₁).toEuclideanLin ψ = ψ ∧
      (1 / 2 : ℝ) * (‖D.toEuclideanLin ψ‖ ^ 2 -
          (‖D.toEuclideanLin (P₀.toEuclideanLin ψ)‖ ^ 2 +
            ‖D.toEuclideanLin (P₁.toEuclideanLin ψ)‖ ^ 2)) ^ 2 ≤
        ‖P₁.toEuclideanLin (D.toEuclideanLin (P₀.toEuclideanLin ψ))‖ ^ 2 +
          ‖P₀.toEuclideanLin (D.toEuclideanLin (P₁.toEuclideanLin ψ))‖ ^ 2 := by
  intro D P₀ P₁ ψ
  have hD : IsProjector D := isProjector_hadamardProj false
  have h0 : IsProjector P₀ := IsProjector.diagonal_ite (fun b ↦ b = false)
  have h1 : IsProjector P₁ := IsProjector.diagonal_ite (fun b ↦ b = true)
  have horth : P₀ * P₁ = 0 := by
    ext a b
    cases a <;> cases b <;> simp [P₀, P₁, Matrix.mul_apply]
  have hnorm : ‖ψ‖ ≤ 1 := by rw [norm_ketHadamard]
  have him : (P₀ + P₁).toEuclideanLin ψ = ψ := by
    have hsum : P₀ + P₁ = 1 := by
      ext a b
      cases a <;> cases b <;> simp [P₀, P₁]
    rw [hsum]
    ext b
    simp
  exact ⟨hD, h0, h1, horth, hnorm, him,
    distinguishing_implies_mapping hD h0 h1 horth hnorm him⟩

end Papers.arxiv_2304_09846
