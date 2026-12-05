module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro C. S. Costa, Dong An, Ryan Babbush,
   Dominic Berry, "The discrete adiabatic quantum linear system solver has lower constant
   factors than the randomized adiabatic solver", arXiv:2312.07690,
   https://arxiv.org/abs/2312.07690, DOI: https://doi.org/10.22331/q-2025-10-20-1887. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.Ring

/-!
# Shared Quantum Linear-Algebra Definitions for arXiv:2312.07690

Shared matrix units, orthogonal-complement projectors, tensor embeddings, and adiabatic
Hamiltonian definitions used across the formalization of Costa, An, Babbush, and Berry,
*"The discrete adiabatic quantum linear system solver has lower constant factors than the
randomized adiabatic solver"* (`arXiv:2312.07690`, DOI `10.22331/q-2025-10-20-1887`).

## Main definitions

* `ketBraBit`, `ketBra`, `projPerp`: elementary qubit matrix units `|a⟩⟨b|`, rank-1 projector
  `|b⟩⟨b|`, and orthogonal-complement projector `Q_b = I - |b⟩⟨b|` (Section 2.1.1).
* `zeroKetProd`, `oneKetProd`: tensor embeddings `|0, v⟩` and `|1, v⟩` into `ℂ^{Bool × ι}`.
* `pdH0`, `pdH1`, `pdHamiltonian`: positive-definite QLSP adiabatic Hamiltonians (Eqs. 1–3,
  `eq:Ham_prob`, `eq:H0`, `eq:H1`).
* `hermitianDilation`, `nonHermAf`, `nonHermHamiltonian`: non-Hermitian QLSP dilation and
  interpolating Hamiltonian (Eqs. 8–10, `eq:Avec`, `eq:Hsencoding`, `eq:Af`).
-/

public section

namespace Papers.arxiv_2312_07690

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

/-! ### Elementary Qubit Matrix Units and Projectors -/

/-- The single-qubit matrix unit `|a⟩⟨b|` on `Bool` (`false = |0⟩`, `true = |1⟩`). -/
def ketBraBit (a b : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j ↦ if i = a ∧ j = b then 1 else 0

/-- Entrywise formula for `ketBraBit`. -/
theorem ketBraBit_apply (a b i j : Bool) :
    ketBraBit a b i j = if i = a ∧ j = b then 1 else 0 := by rfl

/-- Product of single-qubit matrix units: `|a⟩⟨b| * |c⟩⟨d| = δ_{b,c} |a⟩⟨d|`. -/
theorem ketBraBit_mul (a b c d : Bool) :
    ketBraBit a b * ketBraBit c d = if b = c then ketBraBit a d else 0 := by
  ext i j
  simp only [Matrix.mul_apply, ketBraBit_apply, Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> cases d <;> cases i <;> cases j <;> simp [ketBraBit_apply]

/-- Conjugate transpose of `|a⟩⟨b|` is `|b⟩⟨a|`. -/
@[simp]
theorem ketBraBit_conjTranspose (a b : Bool) :
    (ketBraBit a b)ᴴ = ketBraBit b a := by
  ext i j
  simp only [Matrix.conjTranspose_apply, ketBraBit_apply]
  cases a <;> cases b <;> cases i <;> cases j <;> simp

/-- `|a⟩⟨a|` is Hermitian. -/
theorem ketBraBit_isHermitian (a : Bool) : (ketBraBit a a).IsHermitian := by
  rw [Matrix.IsHermitian, ketBraBit_conjTranspose]

/-- Completeness relation `|0⟩⟨0| + |1⟩⟨1| = I₂`. -/
theorem ketBraBit_add_compl :
    ketBraBit false false + ketBraBit true true = (1 : Matrix Bool Bool ℂ) := by
  ext i j
  cases i <;> cases j <;> simp [ketBraBit_apply]

/-- Decomposition of Pauli `X` as `|0⟩⟨1| + |1⟩⟨0|`. -/
theorem pauliX_eq_ketBraBit :
    Cslib.Quantum.pauliX = ketBraBit false true + ketBraBit true false := by
  ext i j
  cases i <;> cases j <;> simp [Cslib.Quantum.pauliX_apply, ketBraBit_apply]

/-- Decomposition of Pauli `Z` as `|0⟩⟨0| - |1⟩⟨1|`. -/
theorem pauliZ_eq_ketBraBit :
    Cslib.Quantum.pauliZ = ketBraBit false false - ketBraBit true true := by
  ext i j
  cases i <;> cases j <;> simp [Cslib.Quantum.pauliZ_apply, ketBraBit_apply]

/-- Action of `|a⟩⟨b| ⊗ M` on a vector in `Bool × ι`. -/
theorem ketBraBit_kronecker_mulVec {ι : Type*} [Fintype ι]
    (a b : Bool) (M : Matrix ι ι ℂ) (v : Bool × ι → ℂ) (c : Bool) (i : ι) :
    ((ketBraBit a b ⊗ₖ M) *ᵥ v) (c, i) =
      if c = a then (M *ᵥ fun j ↦ v (b, j)) i else 0 := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, ketBraBit_apply,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> simp

/-- Tensor embedding `|0, v⟩ ∈ ℂ^{Bool × ι}`. -/
noncomputable def zeroKetProd {ι : Type*} (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 = false then v.ofLp p.2 else 0

/-- Tensor embedding `|1, v⟩ ∈ ℂ^{Bool × ι}`. -/
noncomputable def oneKetProd {ι : Type*} (v : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Bool × ι) :=
  WithLp.toLp 2 fun p ↦ if p.1 = true then v.ofLp p.2 else 0

/-- Coordinate formula for `|0, v⟩`. -/
theorem zeroKetProd_apply {ι : Type*} (v : EuclideanSpace ℂ ι) (b : Bool) (i : ι) :
    (zeroKetProd v).ofLp (b, i) = if b = false then v.ofLp i else 0 := by rfl

/-- Coordinate formula for `|1, v⟩`. -/
theorem oneKetProd_apply {ι : Type*} (v : EuclideanSpace ℂ ι) (b : Bool) (i : ι) :
    (oneKetProd v).ofLp (b, i) = if b = true then v.ofLp i else 0 := by rfl

/-- Norm preservation of `|0, v⟩`. -/
theorem norm_zeroKetProd {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖zeroKetProd v‖ = ‖v‖ := by
  have hsq : ‖zeroKetProd v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [zeroKetProd_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Norm preservation of `|1, v⟩`. -/
theorem norm_oneKetProd {ι : Type*} [Fintype ι] (v : EuclideanSpace ℂ ι) :
    ‖oneKetProd v‖ = ‖v‖ := by
  have hsq : ‖oneKetProd v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type,
      Fintype.sum_bool]
    simp [oneKetProd_apply]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- The rank-1 outer product `|b⟩⟨b|` on `ι`. -/
noncomputable def ketBra {ι : Type*} (b : EuclideanSpace ℂ ι) : Matrix ι ι ℂ :=
  Matrix.of fun i j ↦ b.ofLp i * star (b.ofLp j)

/-- Entrywise formula for `|b⟩⟨b|`. -/
theorem ketBra_apply {ι : Type*} (b : EuclideanSpace ℂ ι) (i j : ι) :
    ketBra b i j = b.ofLp i * star (b.ofLp j) := by rfl

/-- `|b⟩⟨b|` is Hermitian. -/
theorem ketBra_isHermitian {ι : Type*} (b : EuclideanSpace ℂ ι) :
    (ketBra b).IsHermitian := by
  ext i j
  simp [ketBra_apply, mul_comm]

/-- Action of `|b⟩⟨b|` on a vector: `(|b⟩⟨b|) v = ⟨b|v⟩ b`. -/
theorem ketBra_mulVec {ι : Type*} [Fintype ι] (b : EuclideanSpace ℂ ι) (v : ι → ℂ) :
    ketBra b *ᵥ v = (∑ j, star (b.ofLp j) * v j) • b.ofLp := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ketBra_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Squared norm identity `∑ j, star (b j) * b j = (‖b‖ ^ 2 : ℂ)`. -/
theorem sum_star_mul_self_eq_norm_sq {ι : Type*} [Fintype ι] (b : EuclideanSpace ℂ ι) :
    (∑ j : ι, star (b.ofLp j) * b.ofLp j) = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul']

/-- For unit `b`, `|b⟩⟨b|` is idempotent. -/
theorem ketBra_mul_self {ι : Type*} [Fintype ι] {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    ketBra b * ketBra b = ketBra b := by
  ext i k
  simp only [Matrix.mul_apply, ketBra_apply]
  calc
    ∑ j, b.ofLp i * star (b.ofLp j) * (b.ofLp j * star (b.ofLp k))
      = b.ofLp i * (∑ j, star (b.ofLp j) * b.ofLp j) * star (b.ofLp k) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    _ = b.ofLp i * ((‖b‖ ^ 2 : ℝ) : ℂ) * star (b.ofLp k) := by
        rw [sum_star_mul_self_eq_norm_sq]
    _ = b.ofLp i * star (b.ofLp k) := by simp [hb]

/-- Unitary conjugation of `|i₀⟩⟨i₀|` by `U` with `U |i₀⟩ = |b⟩` equals `|b⟩⟨b|`. -/
theorem unitary_mul_ketBra_ket_mul_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (i₀ : ι) (b : EuclideanSpace ℂ ι)
    (hUb : U *ᵥ (Cslib.Quantum.ket i₀).ofLp = b.ofLp) :
    U * ketBra (Cslib.Quantum.ket i₀) * Uᴴ = ketBra b := by
  have hcol : ∀ i, U i i₀ = b.ofLp i := fun i ↦ by
    have h := congrFun hUb i
    simpa [Matrix.mulVec, dotProduct, Cslib.Quantum.ket_apply] using h
  ext i j
  simp only [Matrix.mul_apply, ketBra_apply, Cslib.Quantum.ket_apply,
    Matrix.conjTranspose_apply, mul_ite, mul_zero, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Finset.sum_eq_single i₀]
  · simp [hcol i, hcol j]
  · intro k _ hk
    simp [hk]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- The orthogonal-complement projector `Q_b = I - |b⟩⟨b|` (Section 2.1.1, L204). -/
noncomputable def projPerp {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    Matrix ι ι ℂ :=
  1 - ketBra b

/-- Representation of `Q_b` as `1 - |b⟩⟨b|`. -/
theorem projPerp_eq_one_sub {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    projPerp b = 1 - ketBra b := by rfl

/-- Entrywise formula for `Q_b`. -/
theorem projPerp_apply {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) (i j : ι) :
    projPerp b i j = (if i = j then 1 else 0) - b.ofLp i * star (b.ofLp j) := by
  simp [projPerp, Matrix.one_apply, ketBra_apply]

/-- `Q_b` is Hermitian. -/
theorem projPerp_isHermitian {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    (projPerp b).IsHermitian := by
  rw [projPerp, Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    ketBra_isHermitian]

/-- For unit `b`, `Q_b` is idempotent: `Q_b * Q_b = Q_b`. -/
theorem projPerp_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    projPerp b * projPerp b = projPerp b := by
  rw [projPerp, sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, ketBra_mul_self hb]
  abel

/-- For unit `b`, `Q_b |b⟩ = 0`. -/
theorem projPerp_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) :
    projPerp b *ᵥ b.ofLp = 0 := by
  rw [projPerp, Matrix.sub_mulVec, Matrix.one_mulVec, ketBra_mulVec,
    sum_star_mul_self_eq_norm_sq, hb]
  simp

/-- Any vector in the range of `Q_b` is fixed by `Q_b`. -/
theorem projPerp_mulVec_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {b : EuclideanSpace ℂ ι} (hb : ‖b‖ = 1) {v w : ι → ℂ} (h : v = projPerp b *ᵥ w) :
    projPerp b *ᵥ v = v := by
  rw [h, Matrix.mulVec_mulVec, projPerp_mul_self hb]

/-! ### Adiabatic Hamiltonians for Positive-Definite and Non-Hermitian QLSP (Section 2.1) -/

/-- Initial Hamiltonian `H_0 = [[0, Q_b], [Q_b, 0]]` for positive-definite `A` (Eq. 2, `eq:H0`). -/
noncomputable def pdH0 {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  Cslib.Quantum.pauliX ⊗ₖ projPerp b

/-- Block decomposition of `pdH0`. -/
theorem pdH0_eq_blocks {ι : Type*} [DecidableEq ι] (b : EuclideanSpace ℂ ι) :
    pdH0 b = ketBraBit false true ⊗ₖ projPerp b + ketBraBit true false ⊗ₖ projPerp b := by
  rw [pdH0, pauliX_eq_ketBraBit, Matrix.add_kronecker]

/-- Final Hamiltonian `H_1 = [[0, A Q_b], [Q_b A, 0]]` for positive-definite `A`
(Eq. 3, `eq:H1`). -/
noncomputable def pdH1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  ketBraBit false true ⊗ₖ (A * projPerp b) + ketBraBit true false ⊗ₖ (projPerp b * A)

/-- Block decomposition of `pdH1`. -/
theorem pdH1_eq_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    pdH1 A b =
      ketBraBit false true ⊗ₖ (A * projPerp b) + ketBraBit true false ⊗ₖ (projPerp b * A) := by
  rfl

/-- Interpolating Hamiltonian `H(s) = (1 - f) H_0 + f H_1` for positive-definite `A`
(Eq. 1, `eq:Ham_prob`). -/
noncomputable def pdHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  ((1 - f : ℝ) : ℂ) • pdH0 b + (f : ℂ) • pdH1 A b

/-- Linear interpolation formula `H(f) = (1 - f) H_0 + f H_1`. -/
theorem pdHamiltonian_eq_linear {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    pdHamiltonian A b f = ((1 - f : ℝ) : ℂ) • pdH0 b + (f : ℂ) • pdH1 A b := by rfl

/-- Block form of `pdHamiltonian A b f` with `A_f = (1 - f) I + f A`. -/
theorem pdHamiltonian_eq_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    pdHamiltonian A b f =
      ketBraBit false true ⊗ₖ ((((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A) *
        projPerp b) +
      ketBraBit true false ⊗ₖ (projPerp b *
        (((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) + (f : ℂ) • A)) := by
  rw [pdHamiltonian, pdH0_eq_blocks, pdH1_eq_blocks]
  simp only [smul_add, Matrix.kronecker_smul, add_mul, mul_add,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, Matrix.kronecker_add]
  abel

/-- Hermitian dilation `𝐀 = [[0, A], [A†, 0]]` of a general matrix `A` (Eq. 8, `eq:Avec`). -/
def hermitianDilation {ι : Type*} (A : Matrix ι ι ℂ) : Matrix (Bool × ι) (Bool × ι) ℂ :=
  ketBraBit false true ⊗ₖ A + ketBraBit true false ⊗ₖ Aᴴ

/-- Block decomposition of `hermitianDilation A`. -/
theorem hermitianDilation_eq_blocks {ι : Type*} (A : Matrix ι ι ℂ) :
    hermitianDilation A = ketBraBit false true ⊗ₖ A + ketBraBit true false ⊗ₖ Aᴴ := by rfl

/-- Interpolated Hermitianized matrix `A(f) = (1 - f) (σ_z ⊗ I) + f 𝐀` (Eq. 10, `eq:Af`). -/
noncomputable def nonHermAf {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (f : ℝ) :
    Matrix (Bool × ι) (Bool × ι) ℂ :=
  ((1 - f : ℝ) : ℂ) • (Cslib.Quantum.pauliZ ⊗ₖ (1 : Matrix ι ι ℂ)) +
    (f : ℂ) • hermitianDilation A

/-- Block decomposition of `nonHermAf A f` (Eq. 10). -/
theorem nonHermAf_eq_blocks {ι : Type*} [DecidableEq ι] (A : Matrix ι ι ℂ) (f : ℝ) :
    nonHermAf A f =
      ketBraBit false false ⊗ₖ (((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) +
      ketBraBit false true ⊗ₖ ((f : ℂ) • A) +
      ketBraBit true false ⊗ₖ ((f : ℂ) • Aᴴ) +
      ketBraBit true true ⊗ₖ (-(((1 - f : ℝ) : ℂ) • (1 : Matrix ι ι ℂ))) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [nonHermAf, hermitianDilation, Matrix.add_apply, Matrix.smul_apply,
    Matrix.kroneckerMap_apply, Matrix.neg_apply, Cslib.Quantum.pauliZ_apply, ketBraBit_apply,
    smul_eq_mul]
  cases a <;> cases b <;> simp

/-- Non-Hermitian adiabatic Hamiltonian `H(s) = [[0, A(f) Q_b], [Q_b A(f), 0]]`
(Eq. 9, `eq:Hsencoding`). -/
noncomputable def nonHermHamiltonian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    Matrix (Bool × Bool × ι) (Bool × Bool × ι) ℂ :=
  ketBraBit false true ⊗ₖ (nonHermAf A f * projPerp (zeroKetProd b)) +
    ketBraBit true false ⊗ₖ (projPerp (zeroKetProd b) * nonHermAf A f)

/-- Block decomposition of `nonHermHamiltonian A b f`. -/
theorem nonHermHamiltonian_eq_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) (f : ℝ) :
    nonHermHamiltonian A b f =
      ketBraBit false true ⊗ₖ (nonHermAf A f * projPerp (zeroKetProd b)) +
      ketBraBit true false ⊗ₖ (projPerp (zeroKetProd b) * nonHermAf A f) := by rfl

end Papers.arxiv_2312_07690
