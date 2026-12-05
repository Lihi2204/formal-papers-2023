module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Wills, Ting-Chun Lin, Min-Hsiu Hsieh,
   "General Distance Balancing for Quantum Locally Testable Codes", arXiv:2305.00689,
   https://arxiv.org/abs/2305.00689. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import PaperLib.InformationTheory.Coding.StabilizerCode.Defs
public import Papers.arxiv_2305_00689.Defs

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Quantum Locally Testable CSS Codes and Lemma 2.1

Formalizes the Hilbert-space definition of quantum locally testable codes (qLTCs) for CSS codes
on `QubitHilbert Q = EuclideanSpace ℂ (Q → ZMod 2)` (Section 2.2 of arXiv:2305.00689) and proves
Lemma 2.1 (`\label{componentSoundness}`, citing Eldar–Harrow Fact 17):

* **Genuine Hilbert-space operators**: stabilizer check projectors `checkProjector`, code
  Hamiltonian `cssHamiltonian`, codespace `cssCodespace`, literal tensor-product $t$-fattening
  `fattening` (proved equal to the Pauli-weight $t$-fattening `fattening_eq_pauli_span`), distance
  observable `distanceObservable` ($D_C = \sum_{t=1}^n t (\Pi_{C_t} - \Pi_{C_{t-1}})$), and
  operator-inequality soundness `IsQuantumLTC`.
* **Exact syndrome-eigenspace decomposition**: `isQuantumLTC_iff_syndrome`, co-complex invariance
  `isQuantumLTC_coComplex_iff`, and antitonicity `IsQuantumLTC.anti`.
* **Lemma 2.1**:
  - Forward direction (`componentSoundness_forward`, plus sharp `componentSoundness_forward_sharp`):
    if `CSS(H_X, H_Z)` has quantum soundness `ρ`, then `H_X` and `H_Z` each have classical soundness
    at least `ρ / 2` (in fact at least `ρ` when `0 ≤ ρ`).
  - Counterexample to the literal converse (`componentSoundness_converse_counterexample`): on the
    `[[4, 2, 2]]` CSS code `fourTwoTwoCSS` (`n = 4, n_X = 1, n_Z = 1`), both `H_X` and `H_Z` have
    classical soundness `4`, yet `CSS(H_X, H_Z)` has exact quantum soundness `2 < 4` due to the
    check-count normalization `1 / (n_X + n_Z)` vs `1 / n_X`, `1 / n_Z`.
  - Sharp repaired converse (`componentSoundness_converse_repaired` and
    `componentSoundness_converse_equal`): if `H_X` has soundness `ρ_X` and `H_Z` has soundness
    `ρ_Z`, then `CSS(H_X, H_Z)` has quantum soundness at least
    `min (n_X * ρ_X) (n_Z * ρ_Z) / (n_X + n_Z)` (giving `ρ / 2` when `n_X = n_Z` and
    `ρ_X = ρ_Z = ρ ≥ 0`).
-/

public section

noncomputable section

open Complex Finset InformationTheory.Coding Matrix QuantumCoding Submodule TauCeti
open scoped BigOperators ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2305_00689

/-! ### 1. Stabilizer Projectors, Code Hamiltonian, Fattening, and Distance Observable -/

section HilbertDefs

variable {Q C_X C_Z : Type*} [Fintype Q] [DecidableEq Q]

/-- The single-stabilizer check projector $\Pi_P = (I - P) / 2$ on `QubitHilbert Q`. -/
def checkProjector (P : PauliOp Q) : QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
  ((1 / 2 : ℂ)) • (LinearMap.id - P.toLin)

/-- The CSS code Hamiltonian $\sum_{j} \Pi^X_j + \sum_{k} \Pi^Z_k$ on `QubitHilbert Q`
(Section 2.2 of arXiv:2305.00689). -/
def cssHamiltonian [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) :
    QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
  (∑ j : C_X, checkProjector (PauliOp.pauliX (C.hX.row j))) +
    ∑ k : C_Z, checkProjector (PauliOp.pauliZ (C.hZ.row k))

/-- The CSS stabilizer codespace in `QubitHilbert Q`: the joint `+1`-eigenspace of all `X`- and
`Z`-check operators. -/
def cssCodespace (C : CSSCode Q C_X C_Z) : Submodule ℂ (QubitHilbert Q) where
  carrier := { ψ | (∀ j : C_X, (PauliOp.pauliX (C.hX.row j)).toLin ψ = ψ) ∧
    (∀ k : C_Z, (PauliOp.pauliZ (C.hZ.row k)).toLin ψ = ψ) }
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨hX₁, hZ₁⟩ ⟨hX₂, hZ₂⟩
    exact ⟨fun j ↦ by rw [map_add, hX₁ j, hX₂ j], fun k ↦ by rw [map_add, hZ₁ k, hZ₂ k]⟩
  zero_mem' := ⟨fun _ ↦ map_zero _, fun _ ↦ map_zero _⟩
  smul_mem' := by
    rintro c ψ ⟨hX, hZ⟩
    exact ⟨fun j ↦ by rw [map_smul, hX j], fun k ↦ by rw [map_smul, hZ k]⟩

/-- Membership characterization for `cssCodespace C`. -/
theorem mem_cssCodespace_iff (C : CSSCode Q C_X C_Z) (ψ : QubitHilbert Q) :
    ψ ∈ cssCodespace C ↔
      (∀ j : C_X, (PauliOp.pauliX (C.hX.row j)).toLin ψ = ψ) ∧
      (∀ k : C_Z, (PauliOp.pauliZ (C.hZ.row k)).toLin ψ = ψ) := by rfl

/-- Matrix of the tensor product operator $\bigotimes_{q \in Q} A_q$ on computational basis states
`Q → ZMod 2`. -/
def localTensorMatrix (A : Q → Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (Q → ZMod 2) (Q → ZMod 2) ℂ :=
  Matrix.of fun u v ↦ ∏ q : Q, A q (u q) (v q)

/-- Tensor product operator $\bigotimes_{q \in Q} A_q$ acting on `QubitHilbert Q`. -/
def localTensorOp (A : Q → Matrix (ZMod 2) (ZMod 2) ℂ) :
    QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
  Matrix.toEuclideanLin (localTensorMatrix A)

/-- The $t$-fattening $C_t$ of `cssCodespace C`: the complex span of $(A_1 \otimes \dots \otimes
A_n) |\psi\rangle$ over $|\psi\rangle \in C$ and tensor-product operators acting nontrivially on
at most $t$ qubits (Section 2.2 of arXiv:2305.00689). -/
def fattening (C : CSSCode Q C_X C_Z) (t : ℕ) : Submodule ℂ (QubitHilbert Q) := by
  classical
  exact Submodule.span ℂ { φ | ∃ (A : Q → Matrix (ZMod 2) (ZMod 2) ℂ) (ψ : QubitHilbert Q),
    ψ ∈ cssCodespace C ∧ (Finset.univ.filter fun q : Q ↦ A q ≠ 1).card ≤ t ∧
      φ = localTensorOp A ψ }

/-- The distance observable $D_C = \sum_{t = 1}^{|Q|} t (\Pi_{C_t} - \Pi_{C_{t-1}})$ on
`QubitHilbert Q` (Section 2.2 of arXiv:2305.00689). -/
def distanceObservable (C : CSSCode Q C_X C_Z) : QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
  ∑ t ∈ Finset.Icc 1 (Fintype.card Q),
    (t : ℂ) • ((fattening C t).starProjection.toLinearMap -
      (fattening C (t - 1)).starProjection.toLinearMap)

/-- A CSS code `C` is a quantum locally testable code (qLTC) with soundness `ρ : ℝ` if the
operator inequality $\frac{1}{m} \sum_{i=1}^m \Pi_i \succeq \frac{\rho}{n} D_C$ holds on
`QubitHilbert Q`, where $m = |C_X| + |C_Z|$ and $n = |Q|$ (Section 2.2 of arXiv:2305.00689). -/
def IsQuantumLTC [Fintype C_X] [Fintype C_Z] (C : CSSCode Q C_X C_Z) (ρ : ℝ) : Prop :=
  ∀ ψ : QubitHilbert Q,
    (ρ / (Fintype.card Q : ℝ)) * (⟪ψ, distanceObservable C ψ⟫_ℂ).re ≤
      (1 / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) *
        (⟪ψ, cssHamiltonian C ψ⟫_ℂ).re

end HilbertDefs

/-! ### 2. Pauli Operator Helpers and Equivalence of Tensor and Pauli Fattenings -/

section PauliHelpers

private lemma toEuclideanLin_ofLp {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) (x : ι) :
    (Matrix.toEuclideanLin A ψ).ofLp x = (A *ᵥ ψ.ofLp) x := by
  simp [Matrix.toEuclideanLin, Matrix.toLin'_apply]

private lemma pauliX_mul_self {Q : Type*} [Fintype Q] (u : Q → ZMod 2) :
    PauliOp.pauliX u * PauliOp.pauliX u = 1 := by
  rw [PauliOp.pauliX_mul_pauliX, fun_zmod2_add_self, PauliOp.pauliX_zero]

private lemma pauliZ_mul_self {Q : Type*} [Fintype Q] (v : Q → ZMod 2) :
    PauliOp.pauliZ v * PauliOp.pauliZ v = 1 := by
  rw [PauliOp.pauliZ_mul_pauliZ, fun_zmod2_add_self, PauliOp.pauliZ_zero]

private lemma toLin_pauliX_comp_self {Q : Type*} [Fintype Q] [DecidableEq Q] (u : Q → ZMod 2) :
    (PauliOp.pauliX u).toLin ∘ₗ (PauliOp.pauliX u).toLin = LinearMap.id := by
  rw [← PauliOp.toLin_mul, pauliX_mul_self, PauliOp.toLin_one]

private lemma toLin_pauliZ_comp_self {Q : Type*} [Fintype Q] [DecidableEq Q] (v : Q → ZMod 2) :
    (PauliOp.pauliZ v).toLin ∘ₗ (PauliOp.pauliZ v).toLin = LinearMap.id := by
  rw [← PauliOp.toLin_mul, pauliZ_mul_self, PauliOp.toLin_one]

private lemma toLin_pauliX_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (u : Q → ZMod 2) (ψ : QubitHilbert Q) (x : Q → ZMod 2) :
    ((PauliOp.pauliX u).toLin ψ).ofLp x = ψ.ofLp (x + u) := by
  rw [PauliOp.toLin_def, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (x + u)]
  · have hx : x + u + u = x := by rw [add_assoc, fun_zmod2_add_self, add_zero]
    simp [PauliOp.toMatrix_apply, hx]
  · intro y _ hy
    have hne : x ≠ y + u := by
      intro hEq
      apply hy
      calc y = y + (u + u) := by rw [fun_zmod2_add_self, add_zero]
        _ = (y + u) + u := (add_assoc y u u).symm
        _ = x + u := by rw [← hEq]
    simp [PauliOp.toMatrix_apply, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [zmod2_add_self, ZMod.val_one]

private lemma prod_neg_one_pow_zmod2 {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (∏ i ∈ s, (-1 : ℂ) ^ (f i).val) = (-1 : ℂ) ^ (∑ i ∈ s, f i).val := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.sum_insert hat, neg_one_pow_zmod2_add, ih]

private lemma toLin_pauliZ_apply {Q : Type*} [Fintype Q] [DecidableEq Q]
    (v : Q → ZMod 2) (ψ : QubitHilbert Q) (x : Q → ZMod 2) :
    ((PauliOp.pauliZ v).toLin ψ).ofLp x = ((-1 : ℂ) ^ (v ⬝ᵥ x).val) * ψ.ofLp x := by
  rw [PauliOp.toLin_def, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [PauliOp.toMatrix_apply, prod_neg_one_pow_zmod2, dotProduct]
  · intro y _ hy
    simp [PauliOp.toMatrix_apply, Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma pauliOp_conjTranspose_eq_inv {Q : Type*} [Fintype Q] (P : PauliOp Q) :
    P.toMatrix.conjTranspose = (P⁻¹).toMatrix := by
  classical
  calc P.toMatrix.conjTranspose
      = P.toMatrix.conjTranspose * (P * P⁻¹).toMatrix := by simp
    _ = (P.toMatrix.conjTranspose * P.toMatrix) * (P⁻¹).toMatrix := by
        rw [PauliOp.toMatrix_mul, Matrix.mul_assoc]
    _ = (P⁻¹).toMatrix := by rw [PauliOp.toMatrix_conjTranspose_mul_self, Matrix.one_mul]

private lemma isSymmetric_toLin_of_mul_self {Q : Type*} [Fintype Q] [DecidableEq Q]
    {P : PauliOp Q} (hP : P * P = 1) : P.toLin.IsSymmetric := by
  rw [PauliOp.toLin_def, Matrix.isSymmetric_toEuclideanLin_iff]
  change P.toMatrix.conjTranspose = P.toMatrix
  rw [pauliOp_conjTranspose_eq_inv, inv_eq_of_mul_eq_one_right hP]

private lemma pauli_phase_toLin {Q : Type*} [Fintype Q] [DecidableEq Q]
    (α : ZMod 4) (ψ : QubitHilbert Q) :
    (⟨α, 0, 0⟩ : PauliOp Q).toLin ψ = (Complex.I ^ α.val) • ψ := by
  ext x
  rw [PauliOp.toLin_def, toEuclideanLin_ofLp, Matrix.mulVec, dotProduct, Finset.sum_eq_single x]
  · simp [PauliOp.toMatrix_apply]
  · intro y _ hy; simp [PauliOp.toMatrix_apply, Ne.symm hy]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma I_pow_two_mul_val (a : ZMod 2) :
    (Complex.I : ℂ) ^ (2 * (a.val : ZMod 4)).val = (-1 : ℂ) ^ a.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · simp
  · have h2 : (2 * ((1 : ZMod 2).val : ZMod 4)).val = 2 := by decide
    rw [h2, ZMod.val_one, pow_one, Complex.I_sq]

private lemma toLin_pauliX_pauliOp_comm {Q : Type*} [Fintype Q] [DecidableEq Q]
    (u : Q → ZMod 2) (P : PauliOp Q) (ψ : QubitHilbert Q) :
    (PauliOp.pauliX u).toLin (P.toLin ψ) =
      ((-1 : ℂ) ^ (u ⬝ᵥ P.zVec).val) • P.toLin ((PauliOp.pauliX u).toLin ψ) := by
  have hmul : PauliOp.pauliX u * P =
      (⟨2 * ((u ⬝ᵥ P.zVec).val : ZMod 4), 0, 0⟩ : PauliOp Q) * (P * PauliOp.pauliX u) := by
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_pauliX, PauliOp.zVec_pauliX, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_add,
        add_zero, PauliOp.xVec_pauliX]
      have hcomm : ∑ i : Q, P.zVec i * u i = u ⬝ᵥ P.zVec :=
        Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcomm]
      have h4 : ∀ a : ZMod 2, 2 * (a.val : ZMod 4) + 2 * (a.val : ZMod 4) = 0 := by decide
      calc P.phase = P.phase + 0 := (add_zero _).symm
        _ = P.phase + (2 * ((u ⬝ᵥ P.zVec).val : ZMod 4) +
              2 * ((u ⬝ᵥ P.zVec).val : ZMod 4)) := by rw [h4]
        _ = 2 * ((u ⬝ᵥ P.zVec).val : ZMod 4) +
              (P.phase + 2 * ((u ⬝ᵥ P.zVec).val : ZMod 4)) := by ring
    · simp [add_comm]
    · simp
  calc (PauliOp.pauliX u).toLin (P.toLin ψ)
      = (PauliOp.pauliX u * P).toLin ψ := by rw [PauliOp.toLin_mul, LinearMap.comp_apply]
    _ = ((⟨2 * ((u ⬝ᵥ P.zVec).val : ZMod 4), 0, 0⟩ : PauliOp Q) *
          (P * PauliOp.pauliX u)).toLin ψ := by rw [hmul]
    _ = ((-1 : ℂ) ^ (u ⬝ᵥ P.zVec).val) • P.toLin ((PauliOp.pauliX u).toLin ψ) := by
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, pauli_phase_toLin, I_pow_two_mul_val,
          PauliOp.toLin_mul, LinearMap.comp_apply]

private lemma toLin_pauliZ_pauliOp_comm {Q : Type*} [Fintype Q] [DecidableEq Q]
    (v : Q → ZMod 2) (P : PauliOp Q) (ψ : QubitHilbert Q) :
    (PauliOp.pauliZ v).toLin (P.toLin ψ) =
      ((-1 : ℂ) ^ (v ⬝ᵥ P.xVec).val) • P.toLin ((PauliOp.pauliZ v).toLin ψ) := by
  have hmul : PauliOp.pauliZ v * P =
      (⟨2 * ((v ⬝ᵥ P.xVec).val : ZMod 4), 0, 0⟩ : PauliOp Q) * (P * PauliOp.pauliZ v) := by
    ext q
    · simp only [PauliOp.phase_mul, PauliOp.phase_pauliZ, PauliOp.zVec_pauliZ, PauliOp.xVec_pauliZ,
        Pi.zero_apply, mul_zero, zero_mul, Finset.sum_const_zero, ZMod.val_zero, Nat.cast_zero,
        zero_add, add_zero, dotProduct]
      ring
    · simp
    · simp [add_comm]
  calc (PauliOp.pauliZ v).toLin (P.toLin ψ)
      = (PauliOp.pauliZ v * P).toLin ψ := by rw [PauliOp.toLin_mul, LinearMap.comp_apply]
    _ = ((⟨2 * ((v ⬝ᵥ P.xVec).val : ZMod 4), 0, 0⟩ : PauliOp Q) *
          (P * PauliOp.pauliZ v)).toLin ψ := by rw [hmul]
    _ = ((-1 : ℂ) ^ (v ⬝ᵥ P.xVec).val) • P.toLin ((PauliOp.pauliZ v).toLin ψ) := by
        rw [PauliOp.toLin_mul, LinearMap.comp_apply, pauli_phase_toLin, I_pow_two_mul_val,
          PauliOp.toLin_mul, LinearMap.comp_apply]

private def singlePauli (p : ZMod 2 × ZMod 2) : Matrix (ZMod 2) (ZMod 2) ℂ :=
  Matrix.of fun a b ↦ if a = b + p.1 then (-1 : ℂ) ^ (p.2 * b).val else 0

private def singlePauliCoeff (M : Matrix (ZMod 2) (ZMod 2) ℂ) : ZMod 2 × ZMod 2 → ℂ
  | (0, 0) => (M 0 0 + M 1 1) / 2
  | (0, 1) => (M 0 0 - M 1 1) / 2
  | (1, 0) => (M 1 0 + M 0 1) / 2
  | (1, 1) => (M 1 0 - M 0 1) / 2

private lemma singlePauli_decomp (M : Matrix (ZMod 2) (ZMod 2) ℂ) (a b : ZMod 2) :
    M a b = ∑ p : ZMod 2 × ZMod 2, singlePauliCoeff M p * singlePauli p a b := by
  have hsum : ∀ f : ZMod 2 × ZMod 2 → ℂ,
      ∑ p : ZMod 2 × ZMod 2, f p = f (0, 0) + f (0, 1) + f (1, 0) + f (1, 1) := fun f ↦ by
    rw [Fintype.sum_prod_type]
    have h2 : ∀ g : ZMod 2 → ℂ, ∑ x : ZMod 2, g x = g 0 + g 1 := fun g ↦ by
      rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide]
      rw [Finset.sum_pair (by decide)]
    rw [h2, h2, h2]
    ring
  rw [hsum]
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have h01 : (0 : ZMod 2) ≠ 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp only [singlePauliCoeff, singlePauli, Matrix.of_apply, add_zero, zero_add, h11, h01, h10,
      ↓reduceIte, mul_zero, zero_mul, mul_one, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one] <;>
    ring

private lemma singlePauliCoeff_one_eq_zero {p : ZMod 2 × ZMod 2} (hp : p ≠ (0, 0)) :
    singlePauliCoeff 1 p = 0 := by
  rcases p with ⟨a, b⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one b with rfl | rfl
  · exact absurd rfl hp
  · simp [singlePauliCoeff]
  · simp [singlePauliCoeff]
  · simp [singlePauliCoeff]

/-- The literal tensor-product $t$-fattening `fattening C t` equals the complex span of
`P.toLin ψ` over `ψ ∈ cssCodespace C` and multi-qubit Pauli operators `P` of weight at most `t`. -/
theorem fattening_eq_pauli_span {Q C_X C_Z : Type*} [Fintype Q] [DecidableEq Q]
    (C : CSSCode Q C_X C_Z) (t : ℕ) :
    fattening C t =
      Submodule.span ℂ { φ | ∃ (P : PauliOp Q) (ψ : QubitHilbert Q),
        ψ ∈ cssCodespace C ∧ P.weight ≤ t ∧ φ = P.toLin ψ } := by
  classical
  apply le_antisymm
  · rw [fattening, Submodule.span_le]
    rintro _ ⟨A, ψ, hψ, hA, rfl⟩
    have hmat : localTensorMatrix A =
        ∑ f : Q → ZMod 2 × ZMod 2,
          (∏ q : Q, singlePauliCoeff (A q) (f q)) •
            (PauliOp.mk 0 (fun q ↦ (f q).1) (fun q ↦ (f q).2)).toMatrix := by
      ext u v
      simp only [localTensorMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul]
      have hexp : ∀ q : Q, A q (u q) (v q) =
          ∑ p : ZMod 2 × ZMod 2, singlePauliCoeff (A q) p * singlePauli p (u q) (v q) :=
        fun q ↦ singlePauli_decomp (A q) (u q) (v q)
      simp_rw [hexp, Fintype.prod_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      rw [Finset.prod_mul_distrib]
      congr 1
      simp only [PauliOp.toMatrix_apply, ZMod.val_zero, pow_zero, one_mul, singlePauli,
        Matrix.of_apply]
      by_cases huv : u = v + fun q ↦ (f q).1
      · simp only [huv, ↓reduceIte, Pi.add_apply]
      · simp only [huv, ↓reduceIte]
        have hex : ∃ q : Q, u q ≠ v q + (f q).1 := by
          by_contra hall
          push Not at hall
          exact huv (funext hall)
        obtain ⟨q₀, hq₀⟩ := hex
        exact Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀])
    have hop : localTensorOp A ψ =
        ∑ f : Q → ZMod 2 × ZMod 2,
          (∏ q : Q, singlePauliCoeff (A q) (f q)) •
            (PauliOp.mk 0 (fun q ↦ (f q).1) (fun q ↦ (f q).2)).toLin ψ := by
      simp only [localTensorOp, hmat, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
        PauliOp.toLin_def]
    rw [hop]
    refine Submodule.sum_mem _ fun f _ ↦ ?_
    by_cases hcoeff : (∏ q : Q, singlePauliCoeff (A q) (f q)) = 0
    · rw [hcoeff, zero_smul]; exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      refine ⟨PauliOp.mk 0 (fun q ↦ (f q).1) (fun q ↦ (f q).2), ψ, hψ, ?_, rfl⟩
      rw [PauliOp.weight_def]
      refine (Finset.card_le_card ?_).trans hA
      intro q hq
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ q, fun hAq ↦ ?_⟩
      rw [PauliOp.mem_support_iff] at hq
      have hfne : f q ≠ (0, 0) := by
        intro h0
        have h1 : (f q).1 = 0 := congrArg Prod.fst h0
        have h2 : (f q).2 = 0 := congrArg Prod.snd h0
        simp [h1, h2] at hq
      have hz := singlePauliCoeff_one_eq_zero hfne
      rw [← hAq] at hz
      exact hcoeff (Finset.prod_eq_zero (Finset.mem_univ q) hz)
  · rw [Submodule.span_le]
    rintro _ ⟨P, ψ, hψ, hP, rfl⟩
    let A : Q → Matrix (ZMod 2) (ZMod 2) ℂ := fun q ↦ singlePauli (P.xVec q, P.zVec q)
    have hA_card : (Finset.univ.filter fun q : Q ↦ A q ≠ 1).card ≤ t := by
      rw [PauliOp.weight_def] at hP
      refine (Finset.card_le_card ?_).trans hP
      intro q hq
      rw [Finset.mem_filter] at hq
      rw [PauliOp.mem_support_iff]
      by_contra h0
      push Not at h0
      apply hq.2
      ext a b
      simp only [A, singlePauli, Matrix.of_apply, h0.1, h0.2, add_zero, zero_mul, ZMod.val_zero,
        pow_zero, Matrix.one_apply]
    have hmat : P.toMatrix = (Complex.I ^ P.phase.val) • localTensorMatrix A := by
      ext u v
      simp only [PauliOp.toMatrix_apply, Matrix.smul_apply, smul_eq_mul, localTensorMatrix,
        Matrix.of_apply, A, singlePauli]
      by_cases huv : u = v + P.xVec
      · simp only [huv, ↓reduceIte, Pi.add_apply]
      · simp only [huv, ↓reduceIte]
        have hex : ∃ q : Q, u q ≠ v q + P.xVec q := by
          by_contra hall; push Not at hall; exact huv (funext hall)
        obtain ⟨q₀, hq₀⟩ := hex
        rw [Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp [hq₀]), mul_zero]
    have hop : P.toLin ψ = (Complex.I ^ P.phase.val) • localTensorOp A ψ := by
      simp only [PauliOp.toLin_def, localTensorOp, hmat, map_smul, LinearMap.smul_apply]
    rw [hop]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨A, ψ, hψ, hA_card, rfl⟩)

end PauliHelpers

/-! ### 3. Syndrome Eigenspace Decomposition and Spectral Equivalence -/

section SyndromeDecomposition

variable {Q C_X C_Z : Type*} [Fintype Q] [DecidableEq Q]

/-- Joint stabilizer syndrome eigenspace $\mathcal{H}_{\sigma_X, \sigma_Z}$ in `QubitHilbert Q`. -/
def syndromeSpace (C : CSSCode Q C_X C_Z) (σX : C_X → ZMod 2) (σZ : C_Z → ZMod 2) :
    Submodule ℂ (QubitHilbert Q) where
  carrier := { ψ | (∀ j : C_X, (PauliOp.pauliX (C.hX.row j)).toLin ψ =
      ((-1 : ℂ) ^ (σX j).val) • ψ) ∧
    (∀ k : C_Z, (PauliOp.pauliZ (C.hZ.row k)).toLin ψ = ((-1 : ℂ) ^ (σZ k).val) • ψ) }
  add_mem' := by
    rintro ψ₁ ψ₂ ⟨hX₁, hZ₁⟩ ⟨hX₂, hZ₂⟩
    exact ⟨fun j ↦ by rw [map_add, hX₁ j, hX₂ j, smul_add],
      fun k ↦ by rw [map_add, hZ₁ k, hZ₂ k, smul_add]⟩
  zero_mem' := ⟨fun _ ↦ by simp, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro c ψ ⟨hX, hZ⟩
    exact ⟨fun j ↦ by rw [map_smul, hX j, smul_comm],
      fun k ↦ by rw [map_smul, hZ k, smul_comm]⟩

/-- The zero-syndrome eigenspace coincides with `cssCodespace C`. -/
theorem syndromeSpace_zero_zero (C : CSSCode Q C_X C_Z) :
    syndromeSpace C 0 0 = cssCodespace C := by
  ext ψ
  simp [syndromeSpace, cssCodespace]

omit [DecidableEq Q] in
/-- Minimum Pauli error weight realizing syndrome pair `(σX, σZ)`. -/
def syndromeMinWeight (C : CSSCode Q C_X C_Z) (σX : C_X → ZMod 2) (σZ : C_Z → ZMod 2) : ℕ :=
  sInf { w : ℕ | ∃ (x z : Q → ZMod 2),
    C.hX *ᵥ z = σX ∧ C.hZ *ᵥ x = σZ ∧ (PauliOp.pauliX x * PauliOp.pauliZ z).weight = w }

/-- Distinct joint syndrome eigenspaces are mutually orthogonal in `QubitHilbert Q`. -/
theorem inner_eq_zero_of_mem_syndromeSpace_ne {C : CSSCode Q C_X C_Z}
    {σX τX : C_X → ZMod 2} {σZ τZ : C_Z → ZMod 2}
    (hne : σX ≠ τX ∨ σZ ≠ τZ) {ψ φ : QubitHilbert Q}
    (hψ : ψ ∈ syndromeSpace C σX σZ) (hφ : φ ∈ syndromeSpace C τX τZ) :
    ⟪ψ, φ⟫_ℂ = 0 := by
  have hsign : ∀ {P : PauliOp Q} {a b : ZMod 2}, P * P = 1 → a ≠ b →
      P.toLin ψ = ((-1 : ℂ) ^ a.val) • ψ → P.toLin φ = ((-1 : ℂ) ^ b.val) • φ →
      ⟪ψ, φ⟫_ℂ = 0 := fun {P a b} hP hab h1 h2 ↦ by
    have hsym : ⟪P.toLin ψ, φ⟫_ℂ = ⟪ψ, P.toLin φ⟫_ℂ := isSymmetric_toLin_of_mul_self hP ψ φ
    rw [h1, h2, inner_smul_left, inner_smul_right] at hsym
    have hstar : starRingEnd ℂ ((-1 : ℂ) ^ a.val) = (-1 : ℂ) ^ a.val := by
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;> simp
    rw [hstar] at hsym
    rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
      rcases zmod2_eq_zero_or_one b with rfl | rfl
    · exact absurd rfl hab
    · simp only [ZMod.val_zero, pow_zero, one_mul, ZMod.val_one, pow_one, neg_mul] at hsym
      linear_combination (1 / 2 : ℂ) * hsym
    · simp only [ZMod.val_one, pow_one, neg_mul, one_mul, ZMod.val_zero, pow_zero] at hsym
      linear_combination (-1 / 2 : ℂ) * hsym
    · exact absurd rfl hab
  rcases hne with hneX | hneZ
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hneX
    exact hsign (pauliX_mul_self _) hj (hψ.1 j) (hφ.1 j)
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hneZ
    exact hsign (pauliZ_mul_self _) hk (hψ.2 k) (hφ.2 k)

/-- Action of `cssHamiltonian C` on a syndrome eigenstate: eigenvalue is `|σX| + |σZ|`. -/
theorem cssHamiltonian_apply_of_mem_syndromeSpace [Fintype C_X] [Fintype C_Z]
    {C : CSSCode Q C_X C_Z} {σX : C_X → ZMod 2} {σZ : C_Z → ZMod 2}
    {ψ : QubitHilbert Q} (hψ : ψ ∈ syndromeSpace C σX σZ) :
    cssHamiltonian C ψ = ((hammingNorm σX + hammingNorm σZ : ℕ) : ℂ) • ψ := by
  classical
  have hterm : ∀ (a : ZMod 2),
      ((1 / 2 : ℂ) * (1 - (-1 : ℂ) ^ a.val)) = if a ≠ 0 then 1 else 0 := fun a ↦ by
    rcases zmod2_eq_zero_or_one a with rfl | rfl
    · simp
    · simp [ZMod.val_one]; norm_num
  have hsingle : ∀ a : ZMod 2,
      (1 / 2 : ℂ) • (ψ - ((-1 : ℂ) ^ a.val) • ψ) =
        (if a ≠ 0 then (1 : ℂ) else 0) • ψ := fun a ↦ by
    have h1 : ψ - ((-1 : ℂ) ^ a.val) • ψ = (1 - (-1 : ℂ) ^ a.val) • ψ := by
      rw [sub_smul, one_smul]
    rw [h1, smul_smul, hterm]
  have hX : (∑ j : C_X, checkProjector (PauliOp.pauliX (C.hX.row j))) ψ =
      (hammingNorm σX : ℂ) • ψ := by
    simp only [LinearMap.sum_apply, checkProjector, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hψ.1]
    calc ∑ j : C_X, (1 / 2 : ℂ) • (ψ - ((-1 : ℂ) ^ (σX j).val) • ψ)
        = ∑ j : C_X, (if σX j ≠ 0 then (1 : ℂ) else 0) • ψ :=
          Finset.sum_congr rfl fun j _ ↦ hsingle (σX j)
      _ = (∑ j : C_X, if σX j ≠ 0 then (1 : ℂ) else 0) • ψ :=
          (Finset.sum_smul (s := Finset.univ)
            (f := fun j : C_X ↦ if σX j ≠ 0 then (1 : ℂ) else 0) (x := ψ)).symm
      _ = (hammingNorm σX : ℂ) • ψ := by
          rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; split_ifs <;> simp
  have hZ : (∑ k : C_Z, checkProjector (PauliOp.pauliZ (C.hZ.row k))) ψ =
      (hammingNorm σZ : ℂ) • ψ := by
    simp only [LinearMap.sum_apply, checkProjector, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.id_apply, hψ.2]
    calc ∑ k : C_Z, (1 / 2 : ℂ) • (ψ - ((-1 : ℂ) ^ (σZ k).val) • ψ)
        = ∑ k : C_Z, (if σZ k ≠ 0 then (1 : ℂ) else 0) • ψ :=
          Finset.sum_congr rfl fun k _ ↦ hsingle (σZ k)
      _ = (∑ k : C_Z, if σZ k ≠ 0 then (1 : ℂ) else 0) • ψ :=
          (Finset.sum_smul (s := Finset.univ)
            (f := fun k : C_Z ↦ if σZ k ≠ 0 then (1 : ℂ) else 0) (x := ψ)).symm
      _ = (hammingNorm σZ : ℂ) • ψ := by
          rw [hammingNorm, Finset.card_filter, Nat.cast_sum]
          congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> simp
  simp only [cssHamiltonian, LinearMap.add_apply, hX, hZ, Nat.cast_add, add_smul]

/-- Under `C.Commutes`, the stabilizer codespace `cssCodespace C` is nontrivial (`≠ ⊥`). -/
theorem cssCodespace_ne_bot [Finite C_X] {C : CSSCode Q C_X C_Z} (hC : C.Commutes) :
    cssCodespace C ≠ ⊥ := by
  classical
  let _ := Fintype.ofFinite C_X
  let ψ₀ : QubitHilbert Q := WithLp.toLp 2 fun x : Q → ZMod 2 ↦
    if x ∈ C.xStabilizerCode then (1 : ℂ) else 0
  have hne : ψ₀ ≠ 0 := by
    intro h0
    have hval := congrFun (congrArg WithLp.ofLp h0) 0
    simp [ψ₀, C.xStabilizerCode.zero_mem] at hval
  have hmem : ψ₀ ∈ cssCodespace C := by
    refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · ext x
      rw [toLin_pauliX_apply]
      have hrow : C.hX.row j ∈ C.xStabilizerCode := by
        rw [CSSCode.mem_xStabilizerCode_iff]
        refine ⟨Pi.single j 1, ?_⟩
        ext q
        rw [Matrix.vecMul, dotProduct, Finset.sum_eq_single j]
        · simp
        · intro j' _ hj'; simp [Pi.single_eq_of_ne hj']
        · intro h; exact absurd (Finset.mem_univ j) h
      have hiff : x + C.hX.row j ∈ C.xStabilizerCode ↔ x ∈ C.xStabilizerCode := by
        constructor
        · intro h
          have h' := C.xStabilizerCode.add_mem h hrow
          rwa [add_assoc, fun_zmod2_add_self, add_zero] at h'
        · intro h
          exact C.xStabilizerCode.add_mem h hrow
      simp [ψ₀, hiff]
    · ext x
      rw [toLin_pauliZ_apply]
      by_cases hx : x ∈ C.xStabilizerCode
      · have hxN : x ∈ C.xNormalizerCode := hC.xStabilizerCode_le_xNormalizerCode hx
        rw [CSSCode.mem_xNormalizerCode_iff] at hxN
        have hdot : C.hZ.row k ⬝ᵥ x = 0 := congrFun hxN k
        simp [ψ₀, hx, hdot]
      · simp [ψ₀, hx]
  intro hbot
  rw [hbot, Submodule.mem_bot] at hmem
  exact hne hmem

/-- `PauliOp.toLin P` maps `cssCodespace C` into
`syndromeSpace C (C.hX *ᵥ P.zVec) (C.hZ *ᵥ P.xVec)`. -/
theorem pauli_mem_syndromeSpace {C : CSSCode Q C_X C_Z} (P : PauliOp Q) {ψ : QubitHilbert Q}
    (hψ : ψ ∈ cssCodespace C) :
    P.toLin ψ ∈ syndromeSpace C (C.hX *ᵥ P.zVec) (C.hZ *ᵥ P.xVec) := by
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [toLin_pauliX_pauliOp_comm, hψ.1 j]; rfl
  · rw [toLin_pauliZ_pauliOp_comm, hψ.2 k]; rfl

/-- Conversely, `P⁻¹.toLin` maps `syndromeSpace C (C.hX *ᵥ P.zVec) (C.hZ *ᵥ P.xVec)` into
`cssCodespace C`. -/
theorem pauli_inv_mem_cssCodespace {C : CSSCode Q C_X C_Z} (P : PauliOp Q) {ψ : QubitHilbert Q}
    (hψ : ψ ∈ syndromeSpace C (C.hX *ᵥ P.zVec) (C.hZ *ᵥ P.xVec)) :
    (P⁻¹).toLin ψ ∈ cssCodespace C := by
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · have hdot : (C.hX *ᵥ P.zVec) j = C.hX.row j ⬝ᵥ P.zVec := rfl
    rw [toLin_pauliX_pauliOp_comm, PauliOp.zVec_inv, hψ.1 j, hdot, map_smul, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]
  · have hdot : (C.hZ *ᵥ P.xVec) k = C.hZ.row k ⬝ᵥ P.xVec := rfl
    rw [toLin_pauliZ_pauliOp_comm, PauliOp.xVec_inv, hψ.2 k, hdot, map_smul, smul_smul, ← pow_add,
      ← two_mul, pow_mul, neg_one_sq, one_pow, one_smul]

omit [DecidableEq Q] in
/-- For a reachable syndrome pair `(C.hX *ᵥ z, C.hZ *ᵥ x)`, `syndromeMinWeight` is attained by
some `(x', z')`. -/
theorem exists_attain_syndromeMinWeight (C : CSSCode Q C_X C_Z) (x z : Q → ZMod 2) :
    ∃ (x' z' : Q → ZMod 2), C.hX *ᵥ z' = C.hX *ᵥ z ∧ C.hZ *ᵥ x' = C.hZ *ᵥ x ∧
      (PauliOp.pauliX x' * PauliOp.pauliZ z').weight =
        syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) := by
  have hne : { w : ℕ | ∃ (x' z' : Q → ZMod 2),
      C.hX *ᵥ z' = C.hX *ᵥ z ∧ C.hZ *ᵥ x' = C.hZ *ᵥ x ∧
      (PauliOp.pauliX x' * PauliOp.pauliZ z').weight = w }.Nonempty :=
    ⟨_, x, z, rfl, rfl, rfl⟩
  exact Nat.sInf_mem hne

omit [DecidableEq Q] in
/-- `syndromeMinWeight` never exceeds `Fintype.card Q`. -/
theorem syndromeMinWeight_le_card (C : CSSCode Q C_X C_Z) (x z : Q → ZMod 2) :
    syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) ≤ Fintype.card Q := by
  have hle : syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) ≤
      (PauliOp.pauliX x * PauliOp.pauliZ z).weight :=
    Nat.sInf_le ⟨x, z, rfl, rfl, rfl⟩
  rw [PauliOp.weight_def] at hle
  exact hle.trans (Finset.card_le_univ _)

omit [DecidableEq Q] in
/-- Pure `Z`-error specialization: `syndromeMinWeight C (C.hX *ᵥ z) 0 = d(z, ker H_X)`. -/
theorem syndromeMinWeight_zero_right (C : CSSCode Q C_X C_Z) (z : Q → ZMod 2) :
    syndromeMinWeight C (C.hX *ᵥ z) 0 =
      hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) := by
  apply le_antisymm
  · obtain ⟨c, hc, hceq⟩ := exists_mem_checkedBy_hammingNorm_add_eq C.hX z
    have hsyn : C.hX *ᵥ (z + c) = C.hX *ᵥ z := by
      rw [Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hc, add_zero]
    have hwt : (PauliOp.pauliX (0 : Q → ZMod 2) * PauliOp.pauliZ (z + c)).weight =
        hammingNorm (z + c) := by
      rw [PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def, hammingNorm]
      congr 1; ext q; simp
    calc syndromeMinWeight C (C.hX *ᵥ z) 0
        ≤ (PauliOp.pauliX (0 : Q → ZMod 2) * PauliOp.pauliZ (z + c)).weight :=
          Nat.sInf_le ⟨0, z + c, hsyn, by simp, rfl⟩
      _ = hammingNorm (z + c) := hwt
      _ = hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) := hceq
  · obtain ⟨x', z', hz', _, hwt⟩ := exists_attain_syndromeMinWeight C 0 z
    have hdiff : z + z' ∈ C.hX.checkedBy := by
      rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_add, hz', fun_zmod2_add_self]
    have hle_wt : hammingNorm z' ≤ (PauliOp.pauliX x' * PauliOp.pauliZ z').weight := by
      rw [PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def, hammingNorm]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact PauliOp.mem_support_iff.mpr (Or.inr hq)
    calc hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2))
        ≤ hammingDist z (z + z') := hammingDistInf_le hdiff
      _ = hammingNorm z' := by
          rw [hammingDist_eq_hammingNorm_add, ← add_assoc, fun_zmod2_add_self, zero_add]
      _ ≤ (PauliOp.pauliX x' * PauliOp.pauliZ z').weight := hle_wt
      _ = syndromeMinWeight C (C.hX *ᵥ z) 0 := by simpa using hwt

omit [DecidableEq Q] in
/-- Pure `X`-error specialization: `syndromeMinWeight C 0 (C.hZ *ᵥ x) = d(x, ker H_Z)`. -/
theorem syndromeMinWeight_zero_left (C : CSSCode Q C_X C_Z) (x : Q → ZMod 2) :
    syndromeMinWeight C 0 (C.hZ *ᵥ x) =
      hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) := by
  apply le_antisymm
  · obtain ⟨c, hc, hceq⟩ := exists_mem_checkedBy_hammingNorm_add_eq C.hZ x
    have hsyn : C.hZ *ᵥ (x + c) = C.hZ *ᵥ x := by
      rw [Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hc, add_zero]
    have hwt : (PauliOp.pauliX (x + c) * PauliOp.pauliZ (0 : Q → ZMod 2)).weight =
        hammingNorm (x + c) := by
      rw [PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def, hammingNorm]
      congr 1; ext q; simp
    calc syndromeMinWeight C 0 (C.hZ *ᵥ x)
        ≤ (PauliOp.pauliX (x + c) * PauliOp.pauliZ (0 : Q → ZMod 2)).weight :=
          Nat.sInf_le ⟨x + c, 0, by simp, hsyn, rfl⟩
      _ = hammingNorm (x + c) := hwt
      _ = hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) := hceq
  · obtain ⟨x', z', _, hx', hwt⟩ := exists_attain_syndromeMinWeight C x 0
    have hdiff : x + x' ∈ C.hZ.checkedBy := by
      rw [Matrix.mem_checkedBy_iff, Matrix.mulVec_add, hx', fun_zmod2_add_self]
    have hle_wt : hammingNorm x' ≤ (PauliOp.pauliX x' * PauliOp.pauliZ z').weight := by
      rw [PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def, hammingNorm]
      refine Finset.card_le_card fun q hq ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact PauliOp.mem_support_iff.mpr (Or.inl hq)
    calc hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2))
        ≤ hammingDist x (x + x') := hammingDistInf_le hdiff
      _ = hammingNorm x' := by
          rw [hammingDist_eq_hammingNorm_add, ← add_assoc, fun_zmod2_add_self, zero_add]
      _ ≤ (PauliOp.pauliX x' * PauliOp.pauliZ z').weight := hle_wt
      _ = syndromeMinWeight C 0 (C.hZ *ᵥ x) := by simpa using hwt

omit [DecidableEq Q] in
/-- Subadditivity of `syndromeMinWeight`:
`syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) ≤ d(z, ker H_X) + d(x, ker H_Z)`. -/
theorem syndromeMinWeight_le_add (C : CSSCode Q C_X C_Z) (x z : Q → ZMod 2) :
    syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) ≤
      hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) +
        hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) := by
  classical
  obtain ⟨cz, hcz, hzeq⟩ := exists_mem_checkedBy_hammingNorm_add_eq C.hX z
  obtain ⟨cx, hcx, hxeq⟩ := exists_mem_checkedBy_hammingNorm_add_eq C.hZ x
  have hsynZ : C.hX *ᵥ (z + cz) = C.hX *ᵥ z := by
    rw [Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hcz, add_zero]
  have hsynX : C.hZ *ᵥ (x + cx) = C.hZ *ᵥ x := by
    rw [Matrix.mulVec_add, Matrix.mem_checkedBy_iff.mp hcx, add_zero]
  have hwt_le : (PauliOp.pauliX (x + cx) * PauliOp.pauliZ (z + cz)).weight ≤
      hammingNorm (z + cz) + hammingNorm (x + cx) := by
    rw [PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def]
    have hsub : (⟨0, x + cx, z + cz⟩ : PauliOp Q).support ⊆
        (Finset.univ.filter fun q ↦ (z + cz) q ≠ 0) ∪
          (Finset.univ.filter fun q ↦ (x + cx) q ≠ 0) := by
      intro q hq
      rw [PauliOp.mem_support_iff] at hq
      rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
      rcases hq with h1 | h2
      · exact Or.inr ⟨Finset.mem_univ q, h1⟩
      · exact Or.inl ⟨Finset.mem_univ q, h2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  calc syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x)
      ≤ (PauliOp.pauliX (x + cx) * PauliOp.pauliZ (z + cz)).weight :=
        Nat.sInf_le ⟨x + cx, z + cz, hsynZ, hsynX, rfl⟩
    _ ≤ hammingNorm (z + cz) + hammingNorm (x + cx) := hwt_le
    _ = hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) +
          hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) := by rw [hzeq, hxeq]

/-- Action of `distanceObservable C` on a reachable syndrome eigenstate: the eigenvalue is
exactly `syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x)`. -/
theorem distanceObservable_apply_of_mem_syndromeSpace {C : CSSCode Q C_X C_Z}
    {x z : Q → ZMod 2} {ψ : QubitHilbert Q}
    (hψ : ψ ∈ syndromeSpace C (C.hX *ᵥ z) (C.hZ *ᵥ x)) :
    distanceObservable C ψ = (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℂ) • ψ := by
  set d := syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x)
  have hmem_of_le : ∀ t : ℕ, d ≤ t → ψ ∈ fattening C t := fun t ht ↦ by
    rw [fattening_eq_pauli_span]
    obtain ⟨x', z', hz', hx', hwt⟩ := exists_attain_syndromeMinWeight C x z
    let P : PauliOp Q := PauliOp.pauliX x' * PauliOp.pauliZ z'
    have hψ' : ψ ∈ syndromeSpace C (C.hX *ᵥ P.zVec) (C.hZ *ᵥ P.xVec) := by
      simpa [P, hz', hx'] using hψ
    have hcode : (P⁻¹).toLin ψ ∈ cssCodespace C := pauli_inv_mem_cssCodespace P hψ'
    have hPψ : P.toLin ((P⁻¹).toLin ψ) = ψ := by
      rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, mul_inv_cancel, PauliOp.toLin_one,
        LinearMap.id_apply]
    exact Submodule.subset_span ⟨P, (P⁻¹).toLin ψ, hcode, hwt.trans_le ht, hPψ.symm⟩
  have horth_of_lt : ∀ t : ℕ, t < d → ψ ∈ (fattening C t)ᗮ := fun t ht ↦ by
    rw [fattening_eq_pauli_span, Submodule.mem_orthogonal]
    intro φ hφ
    refine Submodule.span_induction ?_ (by simp) (fun u v _ _ hu hv ↦ by
      rw [inner_add_left, hu, hv, add_zero]) (fun c u _ hu ↦ by
      rw [inner_smul_left, hu, mul_zero]) hφ
    rintro _ ⟨P, χ, hχ, hPwt, rfl⟩
    have hPmem := pauli_mem_syndromeSpace P hχ
    have hne : C.hX *ᵥ P.zVec ≠ C.hX *ᵥ z ∨ C.hZ *ᵥ P.xVec ≠ C.hZ *ᵥ x := by
      by_contra heq
      push Not at heq
      have hwt_eq : (PauliOp.pauliX P.xVec * PauliOp.pauliZ P.zVec).weight = P.weight := by
        rw [PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def, PauliOp.weight_def]
        congr 1; ext q; simp
      have hd_le : d ≤ P.weight := Nat.sInf_le ⟨P.xVec, P.zVec, heq.1, heq.2, hwt_eq⟩
      omega
    exact inner_eq_zero_of_mem_syndromeSpace_ne hne hPmem hψ
  have hproj : ∀ t : ℕ, (fattening C t).starProjection ψ = if d ≤ t then ψ else 0 := fun t ↦ by
    by_cases ht : d ≤ t
    · simp only [ht, ↓reduceIte]
      exact (Submodule.starProjection_eq_self_iff (K := fattening C t)).mpr (hmem_of_le t ht)
    · simp only [ht, ↓reduceIte]
      exact (Submodule.starProjection_apply_eq_zero_iff (K := fattening C t)).mpr
        (horth_of_lt t (Nat.lt_of_not_ge ht))
  simp only [distanceObservable, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, hproj]
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero hd0
    have hd_le : d ≤ Fintype.card Q := syndromeMinWeight_le_card C x z
    rw [Finset.sum_eq_single d]
    · have hlt : ¬ d ≤ d - 1 := by omega
      simp [hlt]
    · intro t ht htd
      have h1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
      by_cases hdt : d ≤ t
      · have hdt1 : d ≤ t - 1 := by omega
        simp [hdt, hdt1]
      · have hdt1 : ¬ d ≤ t - 1 := by omega
        simp [hdt, hdt1]
    · intro hnot
      exact absurd (Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩) hnot

private lemma linearMap_comp_sum {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (A : E →ₗ[ℂ] E) (s : Finset ι) (f : ι → E →ₗ[ℂ] E) :
    A ∘ₗ ∑ i ∈ s, f i = ∑ i ∈ s, A ∘ₗ f i := by
  ext x
  simp

private def eigProjList {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (g : ι → E →ₗ[ℂ] E) (l : List ι) (σ : ι → ZMod 2) : E →ₗ[ℂ] E :=
  match l with
  | [] => LinearMap.id
  | i :: rest =>
    ((1 / 2 : ℂ) • (LinearMap.id + ((-1 : ℂ) ^ (σ i).val) • g i)) ∘ₗ eigProjList g rest σ

private lemma eigProjList_comm {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (g : ι → E →ₗ[ℂ] E) (T : E →ₗ[ℂ] E) (l : List ι) (σ : ι → ZMod 2)
    (hcomm : ∀ i ∈ l, T ∘ₗ g i = g i ∘ₗ T) :
    T ∘ₗ eigProjList g l σ = eigProjList g l σ ∘ₗ T := by
  induction l with
  | nil => simp [eigProjList]
  | cons i rest ih =>
    simp only [eigProjList]
    have hi : T ∘ₗ g i = g i ∘ₗ T := hcomm i (List.mem_cons_self ..)
    have hrest : T ∘ₗ eigProjList g rest σ = eigProjList g rest σ ∘ₗ T :=
      ih fun j hj ↦ hcomm j (List.mem_cons_of_mem i hj)
    have hstep : T ∘ₗ ((1 / 2 : ℂ) • (LinearMap.id + ((-1 : ℂ) ^ (σ i).val) • g i)) =
        ((1 / 2 : ℂ) • (LinearMap.id + ((-1 : ℂ) ^ (σ i).val) • g i)) ∘ₗ T := by
      apply LinearMap.ext; intro ψ
      have hTgi : T (g i ψ) = g i (T ψ) := LinearMap.congr_fun hi ψ
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
        LinearMap.id_apply, map_smul, map_add, hTgi]
    rw [← LinearMap.comp_assoc, hstep, LinearMap.comp_assoc, hrest, LinearMap.comp_assoc]

private lemma eigProjList_eigen {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (g : ι → E →ₗ[ℂ] E) (l : List ι) (σ : ι → ZMod 2)
    (hsq : ∀ i ∈ l, g i ∘ₗ g i = LinearMap.id)
    (hcomm : ∀ i ∈ l, ∀ j ∈ l, g i ∘ₗ g j = g j ∘ₗ g i)
    {i : ι} (hi : i ∈ l) (ψ : E) :
    g i (eigProjList g l σ ψ) = ((-1 : ℂ) ^ (σ i).val) • eigProjList g l σ ψ := by
  induction l with
  | nil => exact absurd hi List.not_mem_nil
  | cons a rest ih =>
    simp only [eigProjList, LinearMap.comp_apply]
    rcases List.mem_cons.mp hi with rfl | hrest
    · set φ := eigProjList g rest σ ψ
      have ha : g i (g i φ) = φ := LinearMap.congr_fun (hsq i (List.mem_cons_self ..)) φ
      simp only [LinearMap.smul_apply, LinearMap.add_apply, LinearMap.id_apply, map_smul, map_add,
        ha]
      rcases zmod2_eq_zero_or_one (σ i) with h0 | h1
      · simp [h0, add_comm]
      · simp only [h1, ZMod.val_one, pow_one, neg_smul, one_smul, smul_add, smul_neg]
        abel
    · have hcomm_ia : g i ∘ₗ g a = g a ∘ₗ g i :=
        hcomm i (List.mem_cons_of_mem a hrest) a (List.mem_cons_self ..)
      have hstep : g i ∘ₗ ((1 / 2 : ℂ) • (LinearMap.id + ((-1 : ℂ) ^ (σ a).val) • g a)) =
          ((1 / 2 : ℂ) • (LinearMap.id + ((-1 : ℂ) ^ (σ a).val) • g a)) ∘ₗ g i := by
        apply LinearMap.ext; intro χ
        have hia : g i (g a χ) = g a (g i χ) := LinearMap.congr_fun hcomm_ia χ
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.id_apply, map_smul, map_add, hia]
      have h1 := LinearMap.congr_fun hstep (eigProjList g rest σ ψ)
      simp only [LinearMap.comp_apply] at h1
      rw [h1, ih (fun j hj ↦ hsq j (List.mem_cons_of_mem a hj))
        (fun j₁ hj₁ j₂ hj₂ ↦ hcomm j₁ (List.mem_cons_of_mem a hj₁) j₂ (List.mem_cons_of_mem a hj₂))
        hrest, map_smul]

private lemma eigProjList_congr {E ι : Type*} [AddCommGroup E] [Module ℂ E]
    (g : ι → E →ₗ[ℂ] E) (l : List ι) {σ₁ σ₂ : ι → ZMod 2} (h : ∀ i ∈ l, σ₁ i = σ₂ i) :
    eigProjList g l σ₁ = eigProjList g l σ₂ := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [eigProjList, h a (List.mem_cons_self ..),
      ih fun j hj ↦ h j (List.mem_cons_of_mem a hj)]

private lemma sum_eigProjList {E ι : Type*} [AddCommGroup E] [Module ℂ E] [DecidableEq ι]
    (g : ι → E →ₗ[ℂ] E) (l : List ι) (hl : l.Nodup) :
    ∑ s ∈ l.toFinset.powerset, eigProjList g l (fun i ↦ if i ∈ s then 1 else 0) = LinearMap.id := by
  induction l with
  | nil => simp [eigProjList]
  | cons a rest ih =>
    obtain ⟨ha_not, hrest_nd⟩ := List.nodup_cons.mp hl
    have ha_not_fs : a ∉ rest.toFinset := by simpa using ha_not
    rw [List.toFinset_cons, Finset.powerset_insert, Finset.sum_union]
    · have hsum_no : ∑ s ∈ rest.toFinset.powerset,
          eigProjList g (a :: rest) (fun i ↦ if i ∈ s then 1 else 0) =
          ((1 / 2 : ℂ) • (LinearMap.id + g a)) ∘ₗ
            ∑ s ∈ rest.toFinset.powerset,
              eigProjList g rest (fun i ↦ if i ∈ s then 1 else 0) := by
        rw [linearMap_comp_sum]
        refine Finset.sum_congr rfl fun s hs ↦ ?_
        have has : a ∉ s := fun h ↦ ha_not_fs (Finset.mem_powerset.mp hs h)
        simp [eigProjList, has]
      have hsum_yes : ∑ s ∈ rest.toFinset.powerset.image (insert a),
          eigProjList g (a :: rest) (fun i ↦ if i ∈ s then 1 else 0) =
          ((1 / 2 : ℂ) • (LinearMap.id - g a)) ∘ₗ
            ∑ s ∈ rest.toFinset.powerset,
              eigProjList g rest (fun i ↦ if i ∈ s then 1 else 0) := by
        rw [Finset.sum_image, linearMap_comp_sum]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hcongr : eigProjList g rest (fun i ↦ if i ∈ insert a s then 1 else 0) =
              eigProjList g rest (fun i ↦ if i ∈ s then 1 else 0) := by
            refine eigProjList_congr g rest fun j hj ↦ ?_
            have hja : j ≠ a := fun h ↦ ha_not (h ▸ hj)
            simp [Finset.mem_insert, hja]
          rw [eigProjList, hcongr]
          simp [ZMod.val_one, sub_eq_add_neg]
        · intro s₁ hs₁ s₂ hs₂ hEq
          have h1 : a ∉ s₁ := fun h ↦ ha_not_fs (Finset.mem_powerset.mp hs₁ h)
          have h2 : a ∉ s₂ := fun h ↦ ha_not_fs (Finset.mem_powerset.mp hs₂ h)
          have := congrArg (fun t ↦ t.erase a) hEq
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this
      rw [hsum_no, hsum_yes, ih hrest_nd, LinearMap.comp_id, LinearMap.comp_id]
      apply LinearMap.ext; intro ψ
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        LinearMap.id_apply, smul_add, smul_sub]
      calc (1 / 2 : ℂ) • ψ + (1 / 2 : ℂ) • g a ψ + ((1 / 2 : ℂ) • ψ - (1 / 2 : ℂ) • g a ψ)
          = ((1 / 2 : ℂ) + (1 / 2 : ℂ)) • ψ := by rw [add_smul]; abel
        _ = ψ := by norm_num
    · rw [Finset.disjoint_left]
      intro s hs1 hs2
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hs2
      exact ha_not_fs (Finset.mem_powerset.mp hs1 (Finset.mem_insert_self a t))

private lemma sum_zmod2_eq_sum_powerset {α M : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid M]
    (F : (α → ZMod 2) → M) :
    ∑ σ : α → ZMod 2, F σ =
      ∑ s ∈ (Finset.univ : Finset α).powerset, F (fun i ↦ if i ∈ s then 1 else 0) := by
  refine (Finset.sum_bij (fun s _ ↦ fun i : α ↦ if i ∈ s then (1 : ZMod 2) else 0)
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ (fun _ _ ↦ rfl)).symm
  · intro s₁ _ s₂ _ hEq
    ext i
    have hi := congrFun hEq i
    by_cases h1 : i ∈ s₁ <;> by_cases h2 : i ∈ s₂ <;> simp [h1, h2] at hi ⊢
  · intro σ _
    refine ⟨Finset.univ.filter fun i ↦ σ i = 1,
      Finset.mem_powerset.mpr (Finset.subset_univ _), ?_⟩
    ext i
    rcases zmod2_eq_zero_or_one (σ i) with h | h <;> simp [h]

omit [DecidableEq Q] in
private lemma exists_vecMul_zero_dotProduct_one {E : Type*} [Fintype E]
    (H : Matrix E Q (ZMod 2)) {σ : E → ZMod 2} (hσ : σ ∉ Set.range H.mulVec) :
    ∃ c : E → ZMod 2, c ᵥ* H = 0 ∧ c ⬝ᵥ σ = 1 := by
  classical
  let R : Submodule (ZMod 2) (E → ZMod 2) := LinearMap.range H.mulVecLin
  have hnot : σ ∉ R := hσ
  rw [← Submodule.euclideanDual_euclideanDual R, Submodule.mem_euclideanDual] at hnot
  push Not at hnot
  obtain ⟨c, hcR, hcdot⟩ := hnot
  refine ⟨c, ?_, (zmod2_eq_zero_or_one _).resolve_left hcdot⟩
  ext q
  have hq : H.mulVecLin (Pi.single q 1) ⬝ᵥ c = 0 :=
    (Submodule.mem_euclideanDual.mp hcR) _ ⟨Pi.single q 1, rfl⟩
  rw [dotProduct_comm] at hq
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.vecMul, dotProduct] using hq

private lemma pauliX_prod_list_toLin {E : Type*} (row : E → Q → ZMod 2)
    (l : List E) (σ : E → ZMod 2) {ψ : QubitHilbert Q}
    (hψ : ∀ j, (PauliOp.pauliX (row j)).toLin ψ = ((-1 : ℂ) ^ (σ j).val) • ψ) :
    (PauliOp.pauliX (l.map row).sum).toLin ψ =
      ((-1 : ℂ) ^ (l.map σ).sum.val) • ψ := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ← PauliOp.pauliX_mul_pauliX, PauliOp.toLin_mul,
      LinearMap.comp_apply, ih, map_smul, hψ a, smul_smul, neg_one_pow_zmod2_add, mul_comm]

private lemma pauliZ_prod_list_toLin {E : Type*} (row : E → Q → ZMod 2)
    (l : List E) (σ : E → ZMod 2) {ψ : QubitHilbert Q}
    (hψ : ∀ k, (PauliOp.pauliZ (row k)).toLin ψ = ((-1 : ℂ) ^ (σ k).val) • ψ) :
    (PauliOp.pauliZ (l.map row).sum).toLin ψ =
      ((-1 : ℂ) ^ (l.map σ).sum.val) • ψ := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    simp only [List.map_cons, List.sum_cons, ← PauliOp.pauliZ_mul_pauliZ, PauliOp.toLin_mul,
      LinearMap.comp_apply, ih, map_smul, hψ a, smul_smul, neg_one_pow_zmod2_add, mul_comm]

private lemma finset_toList_map_sum {α M : Type*} [AddCommMonoid M] (S : Finset α) (f : α → M) :
    (S.toList.map f).sum = ∑ x ∈ S, f x := by
  rw [Finset.sum_eq_multiset_sum, ← S.coe_toList]
  rfl

/-- Any unreachable syndrome pair `(σX, σZ)` has trivial eigenspace `syndromeSpace C σX σZ = ⊥`. -/
theorem syndromeSpace_eq_bot_of_not_mem_range [Finite C_X] [Finite C_Z]
    (C : CSSCode Q C_X C_Z) {σX : C_X → ZMod 2} {σZ : C_Z → ZMod 2}
    (hnot : σX ∉ Set.range C.hX.mulVec ∨ σZ ∉ Set.range C.hZ.mulVec) :
    syndromeSpace C σX σZ = ⊥ := by
  classical
  let _ := Fintype.ofFinite C_X
  let _ := Fintype.ofFinite C_Z
  rw [Submodule.eq_bot_iff]
  intro ψ hψ
  rcases hnot with hX | hZ
  · obtain ⟨c, hc0, hcdot⟩ := exists_vecMul_zero_dotProduct_one C.hX hX
    let S : Finset C_X := Finset.univ.filter fun j ↦ c j = 1
    have hsum_row : (S.toList.map C.hX.row).sum = 0 := by
      rw [finset_toList_map_sum, ← hc0]
      ext q
      simp only [Finset.sum_apply, Matrix.row_apply, Matrix.vecMul, dotProduct]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases zmod2_eq_zero_or_one (c j) with hj | hj <;> simp [hj]
    have hsum_σ : (S.toList.map σX).sum = 1 := by
      rw [finset_toList_map_sum, ← hcdot, dotProduct, Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases zmod2_eq_zero_or_one (c j) with hj | hj <;> simp [hj]
    have hact := pauliX_prod_list_toLin C.hX.row S.toList σX hψ.1
    rw [hsum_row, hsum_σ, PauliOp.pauliX_zero, PauliOp.toLin_one, LinearMap.id_apply,
      ZMod.val_one, pow_one, neg_smul, one_smul] at hact
    have h2 : (2 : ℂ) • ψ = 0 := by
      calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
        _ = (-ψ) + ψ := by nth_rw 1 [hact]
        _ = 0 := neg_add_cancel ψ
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · obtain ⟨c, hc0, hcdot⟩ := exists_vecMul_zero_dotProduct_one C.hZ hZ
    let S : Finset C_Z := Finset.univ.filter fun k ↦ c k = 1
    have hsum_row : (S.toList.map C.hZ.row).sum = 0 := by
      rw [finset_toList_map_sum, ← hc0]
      ext q
      simp only [Finset.sum_apply, Matrix.row_apply, Matrix.vecMul, dotProduct]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases zmod2_eq_zero_or_one (c k) with hk | hk <;> simp [hk]
    have hsum_σ : (S.toList.map σZ).sum = 1 := by
      rw [finset_toList_map_sum, ← hcdot, dotProduct, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases zmod2_eq_zero_or_one (c k) with hk | hk <;> simp [hk]
    have hact := pauliZ_prod_list_toLin C.hZ.row S.toList σZ hψ.2
    rw [hsum_row, hsum_σ, PauliOp.pauliZ_zero, PauliOp.toLin_one, LinearMap.id_apply,
      ZMod.val_one, pow_one, neg_smul, one_smul] at hact
    have h2 : (2 : ℂ) • ψ = 0 := by
      calc (2 : ℂ) • ψ = ψ + ψ := two_smul ℂ ψ
        _ = (-ψ) + ψ := by nth_rw 1 [hact]
        _ = 0 := neg_add_cancel ψ
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

/-- Every state in `QubitHilbert Q` decomposes as an orthogonal sum of joint syndrome eigenstates
when `C.Commutes`. -/
theorem exists_syndrome_decomp [Fintype C_X] [Fintype C_Z] [DecidableEq C_X] [DecidableEq C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) (ψ : QubitHilbert Q) :
    ∃ f : (C_X → ZMod 2) × (C_Z → ZMod 2) → QubitHilbert Q,
      (∀ σ, f σ ∈ syndromeSpace C σ.1 σ.2) ∧ ψ = ∑ σ, f σ := by
  let gX : C_X → QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
    fun j ↦ (PauliOp.pauliX (C.hX.row j)).toLin
  let gZ : C_Z → QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
    fun k ↦ (PauliOp.pauliZ (C.hZ.row k)).toLin
  have hgX_sq : ∀ j, gX j ∘ₗ gX j = LinearMap.id := fun j ↦ toLin_pauliX_comp_self _
  have hgZ_sq : ∀ k, gZ k ∘ₗ gZ k = LinearMap.id := fun k ↦ toLin_pauliZ_comp_self _
  have hgX_comm : ∀ j₁ j₂, gX j₁ ∘ₗ gX j₂ = gX j₂ ∘ₗ gX j₁ := fun j₁ j₂ ↦ by
    simp only [gX, ← PauliOp.toLin_mul, PauliOp.pauliX_mul_pauliX, add_comm]
  have hgZ_comm : ∀ k₁ k₂, gZ k₁ ∘ₗ gZ k₂ = gZ k₂ ∘ₗ gZ k₁ := fun k₁ k₂ ↦ by
    simp only [gZ, ← PauliOp.toLin_mul, PauliOp.pauliZ_mul_pauliZ, add_comm]
  have hgXZ_comm : ∀ j k, gX j ∘ₗ gZ k = gZ k ∘ₗ gX j := fun j k ↦ by
    apply LinearMap.ext; intro χ
    simp only [gX, gZ, LinearMap.comp_apply, toLin_pauliX_pauliOp_comm, PauliOp.zVec_pauliZ,
      hC.dotProduct_row_eq_zero j k, ZMod.val_zero, pow_zero, one_smul]
  let lX : List C_X := Finset.univ.toList
  let lZ : List C_Z := Finset.univ.toList
  let P : (C_X → ZMod 2) × (C_Z → ZMod 2) → QubitHilbert Q →ₗ[ℂ] QubitHilbert Q :=
    fun σ ↦ eigProjList gX lX σ.1 ∘ₗ eigProjList gZ lZ σ.2
  refine ⟨fun σ ↦ P σ ψ, fun σ ↦ ?_, ?_⟩
  · refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
    · exact eigProjList_eigen gX lX σ.1 (fun a _ ↦ hgX_sq a) (fun a _ b _ ↦ hgX_comm a b)
        (Finset.mem_toList.mpr (Finset.mem_univ j)) (eigProjList gZ lZ σ.2 ψ)
    · have hc := eigProjList_comm gX (gZ k) lX σ.1 (fun j _ ↦ (hgXZ_comm j k).symm)
      have h1 := LinearMap.congr_fun hc (eigProjList gZ lZ σ.2 ψ)
      simp only [P, LinearMap.comp_apply] at h1 ⊢
      rw [h1, eigProjList_eigen gZ lZ σ.2 (fun a _ ↦ hgZ_sq a) (fun a _ b _ ↦ hgZ_comm a b)
        (Finset.mem_toList.mpr (Finset.mem_univ k)) ψ, map_smul]
  · have hsumX : ∑ σX : C_X → ZMod 2, eigProjList gX lX σX = LinearMap.id := by
      rw [sum_zmod2_eq_sum_powerset]
      have hl : lX.toFinset = Finset.univ := by simp [lX]
      rw [← hl]
      exact sum_eigProjList gX lX (Finset.nodup_toList _)
    have hsumZ : ∑ σZ : C_Z → ZMod 2, eigProjList gZ lZ σZ = LinearMap.id := by
      rw [sum_zmod2_eq_sum_powerset]
      have hl : lZ.toFinset = Finset.univ := by simp [lZ]
      rw [← hl]
      exact sum_eigProjList gZ lZ (Finset.nodup_toList _)
    have hsumP : ∑ σ : (C_X → ZMod 2) × (C_Z → ZMod 2), P σ = LinearMap.id := by
      rw [Fintype.sum_prod_type]
      simp_rw [P, ← linearMap_comp_sum, hsumZ, LinearMap.comp_id]
      exact hsumX
    have hψ' := LinearMap.congr_fun hsumP ψ
    simpa only [LinearMap.sum_apply, LinearMap.id_apply] using hψ'.symm

/-- **Exact spectral equivalence for quantum LTC soundness of CSS codes**: under `C.Commutes`,
`IsQuantumLTC C ρ` holds if and only if for all binary error pairs `(x, z)`,
`(ρ / |Q|) * syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) ≤ (|C.hX *ᵥ z| + |C.hZ *ᵥ x|) /
(|C_X| + |C_Z|)`. -/
theorem isQuantumLTC_iff_syndrome [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    (hC : C.Commutes) (ρ : ℝ) :
    IsQuantumLTC C ρ ↔
      ∀ x z : Q → ZMod 2,
        (ρ / (Fintype.card Q : ℝ)) * (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ) ≤
          ((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) /
            ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) := by
  classical
  constructor
  · intro hQ x z
    obtain ⟨ψ₀, hψ₀_mem, hψ₀_ne⟩ : ∃ ψ₀ ∈ cssCodespace C, ψ₀ ≠ 0 := by
      by_contra h
      push Not at h
      exact cssCodespace_ne_bot hC ((Submodule.eq_bot_iff _).mpr h)
    let P : PauliOp Q := PauliOp.pauliX x * PauliOp.pauliZ z
    let φ : QubitHilbert Q := P.toLin ψ₀
    have hP_x : P.xVec = x := by simp [P]
    have hP_z : P.zVec = z := by simp [P]
    have hφ_mem : φ ∈ syndromeSpace C (C.hX *ᵥ z) (C.hZ *ᵥ x) := by
      have hm := pauli_mem_syndromeSpace P hψ₀_mem
      rwa [hP_x, hP_z] at hm
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have h1 : (P⁻¹).toLin φ = 0 := by rw [h0, map_zero]
      rw [← LinearMap.comp_apply, ← PauliOp.toLin_mul, inv_mul_cancel, PauliOp.toLin_one,
        LinearMap.id_apply] at h1
      exact hψ₀_ne h1
    have hnorm_pos : 0 < ‖φ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hφ_ne)
    have hD := distanceObservable_apply_of_mem_syndromeSpace hφ_mem
    have hH := cssHamiltonian_apply_of_mem_syndromeSpace hφ_mem
    have hspec := hQ φ
    rw [hD, hH, inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K] at hspec
    simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hspec
    have hmul : (ρ / (Fintype.card Q : ℝ)) *
          (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ) * ‖φ‖ ^ 2 ≤
        (((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) /
          ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) * ‖φ‖ ^ 2 := by
      linarith [show (1 / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) *
          (((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) * ‖φ‖ ^ 2) =
        (((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) /
          ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) * ‖φ‖ ^ 2 by ring]
    exact le_of_mul_le_mul_right hmul hnorm_pos
  · intro hsyn ψ
    obtain ⟨f, hf_mem, hψ_eq⟩ := exists_syndrome_decomp hC ψ
    have hD_sum : (⟪ψ, distanceObservable C ψ⟫_ℂ).re =
        ∑ σ : (C_X → ZMod 2) × (C_Z → ZMod 2),
          (⟪f σ, distanceObservable C (f σ)⟫_ℂ).re := by
      conv_lhs => rw [hψ_eq, map_sum, sum_inner]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single σ]
      · intro τ _ hτσ
        by_cases hreach : τ.1 ∈ Set.range C.hX.mulVec ∧ τ.2 ∈ Set.range C.hZ.mulVec
        · obtain ⟨⟨z, hz⟩, ⟨x, hx⟩⟩ := hreach
          have hτ : f τ ∈ syndromeSpace C (C.hX *ᵥ z) (C.hZ *ᵥ x) := by
            rw [hz, hx]; exact hf_mem τ
          rw [distanceObservable_apply_of_mem_syndromeSpace hτ, inner_smul_right]
          have hne : σ.1 ≠ τ.1 ∨ σ.2 ≠ τ.2 := by
            by_contra heq; push Not at heq; exact hτσ (Prod.ext heq.1.symm heq.2.symm)
          rw [inner_eq_zero_of_mem_syndromeSpace_ne hne (hf_mem σ) (hf_mem τ), mul_zero]
        · have hbot : syndromeSpace C τ.1 τ.2 = ⊥ :=
            syndromeSpace_eq_bot_of_not_mem_range C (not_and_or.mp hreach)
          have h0 : f τ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hf_mem τ)
          simp [h0]
      · intro h; exact absurd (Finset.mem_univ σ) h
    have hH_sum : (⟪ψ, cssHamiltonian C ψ⟫_ℂ).re =
        ∑ σ : (C_X → ZMod 2) × (C_Z → ZMod 2),
          (⟪f σ, cssHamiltonian C (f σ)⟫_ℂ).re := by
      conv_lhs => rw [hψ_eq, map_sum, sum_inner]
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [inner_sum, Finset.sum_eq_single σ]
      · intro τ _ hτσ
        rw [cssHamiltonian_apply_of_mem_syndromeSpace (hf_mem τ), inner_smul_right]
        have hne : σ.1 ≠ τ.1 ∨ σ.2 ≠ τ.2 := by
          by_contra heq; push Not at heq; exact hτσ (Prod.ext heq.1.symm heq.2.symm)
        rw [inner_eq_zero_of_mem_syndromeSpace_ne hne (hf_mem σ) (hf_mem τ), mul_zero]
      · intro h; exact absurd (Finset.mem_univ σ) h
    rw [hD_sum, hH_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    by_cases hreach : σ.1 ∈ Set.range C.hX.mulVec ∧ σ.2 ∈ Set.range C.hZ.mulVec
    · obtain ⟨⟨z, hz⟩, ⟨x, hx⟩⟩ := hreach
      have hσ : f σ ∈ syndromeSpace C (C.hX *ᵥ z) (C.hZ *ᵥ x) := by
        rw [hz, hx]; exact hf_mem σ
      rw [distanceObservable_apply_of_mem_syndromeSpace hσ,
        cssHamiltonian_apply_of_mem_syndromeSpace hσ,
        inner_smul_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
      simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
        ← Complex.ofReal_mul, Complex.ofReal_re]
      have hterm := mul_le_mul_of_nonneg_right (hsyn x z) (sq_nonneg ‖f σ‖)
      linarith [show (1 / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) *
            (((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) * ‖f σ‖ ^ 2) =
          (((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) /
            ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) * ‖f σ‖ ^ 2 by ring]
    · have hbot : syndromeSpace C σ.1 σ.2 = ⊥ :=
        syndromeSpace_eq_bot_of_not_mem_range C (not_and_or.mp hreach)
      have h0 : f σ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hf_mem σ)
      simp [h0]

/-- Antitonicity of `IsQuantumLTC`: decreasing `ρ` preserves quantum local testability (under
`C.Commutes`). -/
theorem IsQuantumLTC.anti [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    (hC : C.Commutes) {ρ ρ' : ℝ} (h : IsQuantumLTC C ρ) (hρ : ρ' ≤ ρ) :
    IsQuantumLTC C ρ' := by
  rw [isQuantumLTC_iff_syndrome hC] at h ⊢
  intro x z
  have hnn : 0 ≤ (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ) := Nat.cast_nonneg _
  have hq : 0 ≤ (Fintype.card Q : ℝ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρ hq) hnn).trans (h x z)

/-- Taking the co-complex `coComplex C` preserves quantum LTC soundness identically. -/
theorem isQuantumLTC_coComplex_iff [Fintype C_X] [Fintype C_Z] {C : CSSCode Q C_X C_Z}
    (hC : C.Commutes) (ρ : ℝ) :
    IsQuantumLTC (coComplex C) ρ ↔ IsQuantumLTC C ρ := by
  rw [isQuantumLTC_iff_syndrome (coComplex_commutes hC), isQuantumLTC_iff_syndrome hC]
  have hwt_swap : ∀ x z : Q → ZMod 2,
      syndromeMinWeight (coComplex C) (C.hZ *ᵥ z) (C.hX *ᵥ x) =
        syndromeMinWeight C (C.hX *ᵥ x) (C.hZ *ᵥ z) := fun x z ↦ by
    unfold syndromeMinWeight
    congr 1; ext w
    constructor
    · rintro ⟨x', z', hz', hx', rfl⟩
      rw [coComplex_hX] at hz'
      rw [coComplex_hZ] at hx'
      refine ⟨z', x', hx', hz', ?_⟩
      rw [PauliOp.pauliX_mul_pauliZ, PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def,
        PauliOp.weight_def]
      congr 1; ext q; simp [or_comm]
    · rintro ⟨x', z', hz', hx', rfl⟩
      refine ⟨z', x', by rwa [coComplex_hX], by rwa [coComplex_hZ], ?_⟩
      rw [PauliOp.pauliX_mul_pauliZ, PauliOp.pauliX_mul_pauliZ, PauliOp.weight_def,
        PauliOp.weight_def]
      congr 1; ext q; simp [or_comm]
  constructor
  · intro h x z
    have h' := h z x
    simp only [coComplex_hX, coComplex_hZ, hwt_swap] at h'
    simpa only [add_comm] using h'
  · intro h x z
    have h' := h z x
    simp only [coComplex_hX, coComplex_hZ, hwt_swap]
    simpa only [add_comm] using h'

end SyndromeDecomposition

/-! ### 4. Lemma 2.1: Forward, Counterexample, and Sharp Repair -/

section ComponentSoundness

variable {Q C_X C_Z : Type*} [Fintype Q] [DecidableEq Q] [Fintype C_X] [Fintype C_Z]

/-- **Sharp forward direction of Lemma 2.1**: if a commuting CSS
code `C` is a quantum LTC with soundness `ρ`, then both component codes `C.hX` and `C.hZ` have
classical soundness at least `ρ`. -/
theorem componentSoundness_forward_sharp [Nonempty C_X] [Nonempty C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) {ρ : ℝ} (hQ : IsQuantumLTC C ρ) :
    IsClassicalLTC C.hX ρ ∧ IsClassicalLTC C.hZ ρ := by
  rw [isQuantumLTC_iff_syndrome hC] at hQ
  have hXpos : (0 : ℝ) < Fintype.card C_X := Nat.cast_pos.mpr Fintype.card_pos
  have hZpos : (0 : ℝ) < Fintype.card C_Z := Nat.cast_pos.mpr Fintype.card_pos
  have hXZ_ge_X : (Fintype.card C_X : ℝ) ≤ ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_right (Fintype.card C_X) (Fintype.card C_Z)
  have hXZ_ge_Z : (Fintype.card C_Z : ℝ) ≤ ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) := by
    exact_mod_cast Nat.le_add_left (Fintype.card C_Z) (Fintype.card C_X)
  rw [isClassicalLTC_iff, isClassicalLTC_iff]
  constructor
  · intro z
    have hz := hQ 0 z
    simp only [Matrix.mulVec_zero, hammingNorm_zero, add_zero, syndromeMinWeight_zero_right] at hz
    have hdiv : (hammingNorm (C.hX *ᵥ z) : ℝ) / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) ≤
        (hammingNorm (C.hX *ᵥ z) : ℝ) / (Fintype.card C_X : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hXpos hXZ_ge_X
    have hrew : ρ * ((hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) : ℝ) /
        (Fintype.card Q : ℝ)) =
        (ρ / (Fintype.card Q : ℝ)) * (hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) : ℝ) :=
      by ring
    rw [hrew]
    exact hz.trans hdiv
  · intro x
    have hx := hQ x 0
    simp only [Matrix.mulVec_zero, hammingNorm_zero, zero_add, syndromeMinWeight_zero_left] at hx
    have hdiv : (hammingNorm (C.hZ *ᵥ x) : ℝ) / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) ≤
        (hammingNorm (C.hZ *ᵥ x) : ℝ) / (Fintype.card C_Z : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) hZpos hXZ_ge_Z
    have hrew : ρ * ((hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) : ℝ) /
        (Fintype.card Q : ℝ)) =
        (ρ / (Fintype.card Q : ℝ)) * (hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) : ℝ) :=
      by ring
    rw [hrew]
    exact hx.trans hdiv

/-- **Lemma 2.1, forward direction** (`\label{componentSoundness}`, `main.tex:233-238`, citing
Eldar–Harrow Fact 17): if a commuting CSS code `C` is locally testable with soundness `ρ`, then
the classical codes defined by `C.hX` and `C.hZ` are each locally testable with soundness at
least `ρ / 2`. -/
theorem componentSoundness_forward [Nonempty C_X] [Nonempty C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) {ρ : ℝ} (hQ : IsQuantumLTC C ρ) :
    IsClassicalLTC C.hX (ρ / 2) ∧ IsClassicalLTC C.hZ (ρ / 2) := by
  by_cases hρ : ρ ≤ 0
  · exact ⟨isClassicalLTC_of_nonpos C.hX (by linarith),
      isClassicalLTC_of_nonpos C.hZ (by linarith)⟩
  · push Not at hρ
    obtain ⟨hX, hZ⟩ := componentSoundness_forward_sharp hC hQ
    exact ⟨hX.anti (by linarith), hZ.anti (by linarith)⟩

/-- **Sharp repaired converse of Lemma 2.1**: if `C.hX` has
classical soundness `ρX` and `C.hZ` has classical soundness `ρZ`, then the commuting CSS code `C`
is a quantum LTC with soundness at least
`min (|C_X| * ρX) (|C_Z| * ρZ) / (|C_X| + |C_Z|)`. -/
theorem componentSoundness_converse_repaired [Nonempty Q] [Nonempty C_X] [Nonempty C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) {ρX ρZ : ℝ}
    (hX : IsClassicalLTC C.hX ρX) (hZ : IsClassicalLTC C.hZ ρZ) :
    IsQuantumLTC C
      (min ((Fintype.card C_X : ℝ) * ρX) ((Fintype.card C_Z : ℝ) * ρZ) /
        ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) := by
  rw [isQuantumLTC_iff_syndrome hC]
  intro x z
  set c : ℝ := min ((Fintype.card C_X : ℝ) * ρX) ((Fintype.card C_Z : ℝ) * ρZ)
  have hQpos : (0 : ℝ) < Fintype.card Q := Nat.cast_pos.mpr Fintype.card_pos
  have hMpos : (0 : ℝ) < ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) := by
    have : 0 < Fintype.card C_X + Fintype.card C_Z := Nat.add_pos_left Fintype.card_pos _
    exact_mod_cast this
  by_cases hc : c ≤ 0
  · have h1 : (c / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) / (Fintype.card Q : ℝ)) *
        (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
        (div_nonpos_of_nonpos_of_nonneg hc hMpos.le) hQpos.le) (Nat.cast_nonneg _)
    exact h1.trans (by positivity)
  · push Not at hc
    have hXbd := hX.mul_le_hammingNorm z
    have hZbd := hZ.mul_le_hammingNorm x
    have hcX : c ≤ (Fintype.card C_X : ℝ) * ρX := min_le_left _ _
    have hcZ : c ≤ (Fintype.card C_Z : ℝ) * ρZ := min_le_right _ _
    have hwt : (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ) ≤
        (hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) : ℝ) +
          (hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) : ℝ) := by
      exact_mod_cast syndromeMinWeight_le_add C x z
    have hsum : (c / (Fintype.card Q : ℝ)) *
          (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ) ≤
        ((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) := by
      rw [Nat.cast_add]
      calc (c / (Fintype.card Q : ℝ)) *
              (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ)
          ≤ (c / (Fintype.card Q : ℝ)) *
              ((hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) : ℝ) +
                (hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) : ℝ)) :=
            mul_le_mul_of_nonneg_left hwt (div_nonneg hc.le hQpos.le)
        _ = (c / (Fintype.card Q : ℝ)) *
              (hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) : ℝ) +
            (c / (Fintype.card Q : ℝ)) *
              (hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) : ℝ) := mul_add _ _ _
        _ ≤ ((Fintype.card C_X : ℝ) * ρX / (Fintype.card Q : ℝ)) *
              (hammingDistInf z (C.hX.checkedBy : Set (Q → ZMod 2)) : ℝ) +
            ((Fintype.card C_Z : ℝ) * ρZ / (Fintype.card Q : ℝ)) *
              (hammingDistInf x (C.hZ.checkedBy : Set (Q → ZMod 2)) : ℝ) := by
            gcongr
        _ ≤ (hammingNorm (C.hX *ᵥ z) : ℝ) + (hammingNorm (C.hZ *ᵥ x) : ℝ) :=
            add_le_add hXbd hZbd
    have hdiv := div_le_div_of_nonneg_right hsum hMpos.le
    calc (c / ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) / (Fintype.card Q : ℝ)) *
            (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ)
        = ((c / (Fintype.card Q : ℝ)) *
            (syndromeMinWeight C (C.hX *ᵥ z) (C.hZ *ᵥ x) : ℝ)) /
            ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) := by ring
      _ ≤ ((hammingNorm (C.hX *ᵥ z) + hammingNorm (C.hZ *ᵥ x) : ℕ) : ℝ) /
            ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) := hdiv

/-- Equal-soundness specialization of the repaired converse of Lemma 2.1: if `C.hX` and `C.hZ`
each have classical soundness `ρ ≥ 0`, then `C` has quantum soundness at least
`(min |C_X| |C_Z| / (|C_X| + |C_Z|)) * ρ` (which equals `ρ / 2` when `|C_X| = |C_Z|`). -/
theorem componentSoundness_converse_equal [Nonempty Q] [Nonempty C_X] [Nonempty C_Z]
    {C : CSSCode Q C_X C_Z} (hC : C.Commutes) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hX : IsClassicalLTC C.hX ρ) (hZ : IsClassicalLTC C.hZ ρ) :
    IsQuantumLTC C
      ((min (Fintype.card C_X : ℝ) (Fintype.card C_Z : ℝ) /
        ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) * ρ) := by
  have h := componentSoundness_converse_repaired hC hX hZ
  have heq : min ((Fintype.card C_X : ℝ) * ρ) ((Fintype.card C_Z : ℝ) * ρ) /
      ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ) =
      (min (Fintype.card C_X : ℝ) (Fintype.card C_Z : ℝ) /
        ((Fintype.card C_X + Fintype.card C_Z : ℕ) : ℝ)) * ρ := by
    rw [← min_mul_of_nonneg _ _ hρ, mul_div_right_comm]
  rwa [heq] at h

end ComponentSoundness

end Papers.arxiv_2305_00689
