module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selman Ipek, Cihan Okay, "The degenerate
   vertices of the $2$-qubit $\Lambda$-polytope and their update rules", arXiv:2312.10734 (v1),
   https://arxiv.org/abs/2312.10734v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.UnitaryGroup

import PaperLib.LinearAlgebra.QuantumInformation.PauliGroup
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Qubit Pauli Operator Basis, Symplectic Form, and Product Phase

This module formalizes the single-qubit and two-qubit Pauli operator basis
$T_a = T_{a_1} \otimes T_{a_2}$ indexed by $E = \mathbb{Z}_2^2 \times \mathbb{Z}_2^2$, together
with Hilbert–Schmidt orthogonality, completeness of the $16$-element Pauli basis on
$\mathrm{Mat}_{4 \times 4}(\mathbb{C})$, the binary symplectic form $\omega : E \times E \to
\mathbb{Z}_2$, and the commuting product phase $\beta : E \times E \to \mathbb{Z}_2$, under
standard Lean axioms.

## Main declarations

- `SinglePauliIdx`, `PauliIdx`, `Qubit2Idx`, `Qubit2Op`, `singlePauliMat`, `pauli2Op`:
  single-qubit and two-qubit Pauli operators $T_a = T_{a_1} \otimes T_{a_2}$, with Hermiticity,
  involutivity, unitarity, Hilbert–Schmidt orthogonality (`trace_pauli2Op_mul_pauli2Op`), linear
  independence (`pauli2Op_linearIndependent`), and basis expansion (`eq_sum_trace_mul_pauli2Op`).
- `singleSymplecticOmega`, `symplecticOmega`, `singlePauliPhase`, `pauliBeta`:
  symplectic form $\omega$ and product phase $\beta$ on $E$, proving commutation
  (`pauli2Op_commutation`), commuting multiplication (`pauli2Op_mul_of_commutes`), symmetry
  (`pauliBeta_comm`), and the associativity $2$-cocycle identity (`pauliBeta_cocycle`).

## Source correspondence

- `ClassInt-v32.tex` (`arXiv:2312.10734v1`):
  - Section 2 (lines 297–325): Pauli matrices $I, X, Y, Z$ and two-qubit tensor products.
  - Section 3 (lines 561–602): indexing group $E = \mathbb{Z}_2^2 \times \mathbb{Z}_2^2$,
    commutation relation $T_a T_b = (-1)^{\omega(a,b)} T_b T_a$, and commuting product relation
    $T_a T_b = (-1)^{\beta(a,b)} T_{a+b}$.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_10734

open scoped Kronecker Matrix

/-! ### 1. Single-qubit and two-qubit Pauli operators -/

/-- Index set $\mathbb{Z}_2 \times \mathbb{Z}_2$ for single-qubit Pauli matrices. -/
abbrev SinglePauliIdx := ZMod 2 × ZMod 2

/-- Index set $E = (\mathbb{Z}_2 \times \mathbb{Z}_2) \times (\mathbb{Z}_2 \times \mathbb{Z}_2)$
for two-qubit Pauli operators. -/
abbrev PauliIdx := SinglePauliIdx × SinglePauliIdx

/-- Computational basis index type $\mathrm{Fin}\,2 \times \mathrm{Fin}\,2$ for two qubits. -/
abbrev Qubit2Idx := Fin 2 × Fin 2

/-- Space of $4 \times 4$ complex operators on two qubits. -/
abbrev Qubit2Op := Matrix Qubit2Idx Qubit2Idx ℂ

/-- Exhaustive case split on `ZMod 2`. -/
lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  rcases x with ⟨_ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · exact absurd hn (Nat.not_lt_of_le (Nat.le_add_left 2 n))

private lemma zmod4_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  rcases x with ⟨_ | _ | _ | _ | n, hn⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact absurd hn (Nat.not_lt_of_le (Nat.le_add_left 4 n))

/-- Exhaustive four-way case split on `SinglePauliIdx`. -/
lemma singlePauliIdx_cases (u : SinglePauliIdx) :
    u = (0, 0) ∨ u = (0, 1) ∨ u = (1, 0) ∨ u = (1, 1) := by
  rcases u with ⟨u1, u2⟩
  rcases zmod2_cases u1 with rfl | rfl <;> rcases zmod2_cases u2 with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-- Componentwise addition formula on `SinglePauliIdx`. -/
lemma singlePauliIdx_add_mk (a1 a2 b1 b2 : ZMod 2) :
    ((a1, a2) : SinglePauliIdx) + (b1, b2) = (a1 + b1, a2 + b2) := rfl

@[simp] private lemma zmod2_val_zero : (0 : ZMod 2).val = 0 := rfl
@[simp] private lemma zmod2_val_one : (1 : ZMod 2).val = 1 := rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

/-- Complex sign homomorphism $(-1)^{x + y} = (-1)^x (-1)^y$ for $x, y \in \mathbb{Z}_2$. -/
lemma neg_one_pow_zmod2_add (x y : ZMod 2) :
    (-1 : ℂ) ^ (x + y).val = (-1 : ℂ) ^ x.val * (-1 : ℂ) ^ y.val := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    (try rw [zmod2_one_add_one]) <;> norm_num

/-- Real sign homomorphism $(-1)^{x + y} = (-1)^x (-1)^y$ for $x, y \in \mathbb{Z}_2$. -/
lemma neg_one_pow_real_zmod2_add (x y : ZMod 2) :
    (-1 : ℝ) ^ (x + y).val = (-1 : ℝ) ^ x.val * (-1 : ℝ) ^ y.val := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;>
    (try rw [zmod2_one_add_one]) <;> norm_num

/-- Injectivity of $x \mapsto (-1)^x \in \mathbb{R}$ on `ZMod 2`. -/
lemma neg_one_pow_real_eq_iff (x y : ZMod 2) :
    (-1 : ℝ) ^ x.val = (-1 : ℝ) ^ y.val ↔ x = y := by
  rcases zmod2_cases x with rfl | rfl <;> rcases zmod2_cases y with rfl | rfl <;> norm_num

/-- Single-qubit Pauli matrix $T_u$ indexed by $u \in \mathbb{Z}_2 \times \mathbb{Z}_2$:
$(0,0) \mapsto I$, $(0,1) \mapsto X$, $(1,1) \mapsto Y$, and $(1,0) \mapsto Z$. -/
noncomputable def singlePauliMat (a : SinglePauliIdx) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a.1 = 0 then
    if a.2 = 0 then 1 else QuantumInformation.pauliXMat.map Complex.ofReal
  else
    if a.2 = 0 then QuantumInformation.pauliZMat.map Complex.ofReal
    else QuantumInformation.pauliYMat

@[simp, grind =]
lemma singlePauliMat_zero_zero : singlePauliMat (0, 0) = 1 := rfl

@[simp]
lemma singlePauliMat_zero : singlePauliMat 0 = 1 := rfl

@[simp, grind =]
lemma singlePauliMat_zero_one :
    singlePauliMat (0, 1) = QuantumInformation.pauliXMat.map Complex.ofReal := by
  simp [singlePauliMat]

@[simp, grind =]
lemma singlePauliMat_one_zero :
    singlePauliMat (1, 0) = QuantumInformation.pauliZMat.map Complex.ofReal := by
  simp [singlePauliMat]

@[simp, grind =]
lemma singlePauliMat_one_one : singlePauliMat (1, 1) = QuantumInformation.pauliYMat := by
  simp [singlePauliMat]

/-- Every single-qubit Pauli matrix `singlePauliMat u` is Hermitian. -/
lemma singlePauliMat_isHermitian (u : SinglePauliIdx) : (singlePauliMat u).IsHermitian := by
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl
  · simp [Matrix.isHermitian_one]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · simpa using QuantumInformation.pauliYMat_isHermitian

/-- Every single-qubit Pauli matrix squares to the identity matrix $I_2$. -/
@[simp]
lemma singlePauliMat_mul_self (u : SinglePauliIdx) :
    singlePauliMat u * singlePauliMat u = 1 := by
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl
  · simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp

/-- Trace of a single-qubit Pauli matrix: $\mathrm{Tr}(T_u) = 2\delta_{u, 0}$. -/
lemma trace_singlePauliMat (u : SinglePauliIdx) :
    Matrix.trace (singlePauliMat u) = if u = 0 then 2 else 0 := by
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl
  · simp [Matrix.trace]
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp [Matrix.trace, Fin.sum_univ_two]
  · simp [Matrix.trace, Fin.sum_univ_two]

/-- Hilbert–Schmidt orthogonality for single-qubit Pauli matrices:
$\mathrm{Tr}(T_u T_v) = 2\delta_{u, v}$. -/
lemma trace_singlePauliMat_mul (u v : SinglePauliIdx) :
    Matrix.trace (singlePauliMat u * singlePauliMat v) = if u = v then 2 else 0 := by
  have h2 : (1 : ℂ) + 1 = 2 := one_add_one_eq_two
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases v with rfl | rfl | rfl | rfl <;>
    simp [h2, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]

/-- Two-qubit Pauli operator $T_a = T_{a_1} \otimes T_{a_2}$ for $a = (a_1, a_2) \in E$. -/
noncomputable def pauli2Op (a : PauliIdx) : Qubit2Op :=
  Matrix.kroneckerMap (· * ·) (singlePauliMat a.1) (singlePauliMat a.2)

/-- Definitional expansion of `pauli2Op`. -/
lemma pauli2Op_def (a : PauliIdx) :
    pauli2Op a = Matrix.kroneckerMap (· * ·) (singlePauliMat a.1) (singlePauliMat a.2) :=
  rfl

@[simp]
lemma pauli2Op_zero : pauli2Op 0 = 1 := by
  simp [pauli2Op]

/-- Every two-qubit Pauli operator $T_a$ is Hermitian ($T_a^\dagger = T_a$). -/
lemma pauli2Op_isHermitian (a : PauliIdx) : (pauli2Op a).IsHermitian := by
  change (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2)ᴴ = singlePauliMat a.1 ⊗ₖ singlePauliMat a.2
  rw [Matrix.conjTranspose_kronecker, (singlePauliMat_isHermitian a.1).eq,
    (singlePauliMat_isHermitian a.2).eq]

@[simp]
lemma pauli2Op_conjTranspose (a : PauliIdx) : (pauli2Op a)ᴴ = pauli2Op a :=
  (pauli2Op_isHermitian a).eq

@[simp]
lemma pauli2Op_mul_self (a : PauliIdx) : pauli2Op a * pauli2Op a = 1 := by
  change (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2) *
      (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2) = 1
  rw [← Matrix.mul_kronecker_mul, singlePauliMat_mul_self, singlePauliMat_mul_self]
  exact Matrix.one_kronecker_one

/-- Every two-qubit Pauli operator belongs to the $4 \times 4$ unitary group $U(4)$. -/
lemma pauli2Op_mem_unitaryGroup (a : PauliIdx) :
    pauli2Op a ∈ Matrix.unitaryGroup Qubit2Idx ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    pauli2Op_conjTranspose, pauli2Op_mul_self]

/-- Trace of a two-qubit Pauli operator: $\mathrm{Tr}(T_a) = 4\delta_{a, 0}$. -/
lemma trace_pauli2Op (a : PauliIdx) :
    Matrix.trace (pauli2Op a) = if a = 0 then 4 else 0 := by
  change Matrix.trace (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2) = if a = 0 then 4 else 0
  rw [Matrix.trace_kronecker, trace_singlePauliMat, trace_singlePauliMat]
  by_cases h1 : a.1 = 0 <;> by_cases h2 : a.2 = 0
  · have ha : a = 0 := Prod.ext h1 h2
    simp [ha]; norm_num
  · have ha : a ≠ 0 := fun h => h2 (congrArg Prod.snd h)
    simp [h1, h2, ha]
  · have ha : a ≠ 0 := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, ha]
  · have ha : a ≠ 0 := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, ha]

/-- Hilbert–Schmidt trace orthogonality of two-qubit Pauli operators:
$\mathrm{Tr}(T_a T_b) = 4\delta_{a, b}$. -/
lemma trace_pauli2Op_mul_pauli2Op (a b : PauliIdx) :
    Matrix.trace (pauli2Op a * pauli2Op b) = if a = b then 4 else 0 := by
  change Matrix.trace ((singlePauliMat a.1 ⊗ₖ singlePauliMat a.2) *
    (singlePauliMat b.1 ⊗ₖ singlePauliMat b.2)) = if a = b then 4 else 0
  rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, trace_singlePauliMat_mul,
    trace_singlePauliMat_mul]
  by_cases h1 : a.1 = b.1 <;> by_cases h2 : a.2 = b.2
  · have hab : a = b := Prod.ext h1 h2
    simp [hab]; norm_num
  · have hab : a ≠ b := fun h => h2 (congrArg Prod.snd h)
    simp [h1, h2, hab]
  · have hab : a ≠ b := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hab]
  · have hab : a ≠ b := fun h => h1 (congrArg Prod.fst h)
    simp [h1, h2, hab]

/-- Every two-qubit Pauli operator $T_a$ is nonzero. -/
lemma pauli2Op_ne_zero (a : PauliIdx) : pauli2Op a ≠ 0 := by
  intro h
  have htr := trace_pauli2Op_mul_pauli2Op a a
  rw [h, zero_mul, Matrix.trace_zero] at htr
  simp at htr

/-- The $16$ two-qubit Pauli operators $\{T_a\}_{a \in E}$ are linearly independent over
$\mathbb{C}$. -/
theorem pauli2Op_linearIndependent : LinearIndependent ℂ pauli2Op := by
  rw [Fintype.linearIndependent_iff]
  intro c hc b
  have hmul : (∑ a : PauliIdx, c a • pauli2Op a) * pauli2Op b = 0 := by
    rw [hc, zero_mul]
  rw [Finset.sum_mul] at hmul
  have htr : Matrix.trace (∑ a : PauliIdx, (c a • pauli2Op a) * pauli2Op b) = 0 := by
    rw [hmul, Matrix.trace_zero]
  rw [Matrix.trace_sum] at htr
  have hsingle : ∑ a : PauliIdx, c a * (if a = b then (4 : ℂ) else 0) = 0 := by
    refine (Finset.sum_congr rfl fun a _ => ?_).symm.trans htr
    rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hsingle
  exact (mul_eq_zero.mp hsingle).resolve_right (by norm_num)

/-- The $\mathbb{C}$-linear span of `{pauli2Op a | a : PauliIdx}` is the entire space
`Qubit2Op`. -/
theorem span_range_pauli2Op_eq_top : Submodule.span ℂ (Set.range pauli2Op) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card pauli2Op_linearIndependent]
  dsimp only [Qubit2Op]
  rw [Module.finrank_matrix, Module.finrank_self, mul_one]
  decide

/-- Pauli operator basis expansion of any $4 \times 4$ complex matrix $A$:
$A = \frac{1}{4} \sum_{a \in E} \mathrm{Tr}(A T_a) T_a$. -/
theorem eq_sum_trace_mul_pauli2Op (A : Qubit2Op) :
    A = (1 / 4 : ℂ) • ∑ a : PauliIdx, Matrix.trace (A * pauli2Op a) • pauli2Op a := by
  have hmem : A ∈ Submodule.span ℂ (Set.range pauli2Op) := by
    rw [span_range_pauli2Op_eq_top]
    exact Submodule.mem_top
  let c : PauliIdx → ℂ := pauli2Op_linearIndependent.repr ⟨A, hmem⟩
  have hc : ∑ a : PauliIdx, c a • pauli2Op a = A := by
    have h := pauli2Op_linearIndependent.linearCombination_repr ⟨A, hmem⟩
    rw [Finsupp.linearCombination_apply] at h
    simpa [Finsupp.sum_fintype, c] using h
  conv_lhs => rw [← hc]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hc, Finset.sum_mul, Matrix.trace_sum]
  have htr :
      (∑ a : PauliIdx, Matrix.trace ((c a • pauli2Op a) * pauli2Op b)) = c b * 4 := by
    have h1 :
        (∑ a : PauliIdx, Matrix.trace ((c a • pauli2Op a) * pauli2Op b)) =
          ∑ a : PauliIdx, c a * (if a = b then (4 : ℂ) else 0) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [smul_mul_assoc, Matrix.trace_smul, smul_eq_mul, trace_pauli2Op_mul_pauli2Op]
    rw [h1]
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [htr, smul_smul]
  have hquarter : (1 / 4 : ℂ) * (c b * 4) = c b := by ring
  rw [hquarter]

/-! ### 2. Symplectic form $\omega$ and product phase $\beta$ -/

/-- Single-qubit symplectic pairing $\omega_1(u, v) = u_1 v_2 + u_2 v_1 \in \mathbb{Z}_2$. -/
def singleSymplecticOmega (u v : SinglePauliIdx) : ZMod 2 :=
  u.1 * v.2 + u.2 * v.1

/-- Definitional expansion of `singleSymplecticOmega`. -/
lemma singleSymplecticOmega_def (u v : SinglePauliIdx) :
    singleSymplecticOmega u v = u.1 * v.2 + u.2 * v.1 := rfl

/-- Symplectic form $\omega : E \times E \to \mathbb{Z}_2$ on
$E = \mathbb{Z}_2^2 \times \mathbb{Z}_2^2$ defined by
$\omega(a, b) = (a_{1,1} b_{1,2} + a_{1,2} b_{1,1}) + (a_{2,1} b_{2,2} + a_{2,2} b_{2,1})$. -/
def symplecticOmega (a b : PauliIdx) : ZMod 2 :=
  singleSymplecticOmega a.1 b.1 + singleSymplecticOmega a.2 b.2

/-- Definitional expansion of `symplecticOmega`. -/
lemma symplecticOmega_def (a b : PauliIdx) :
    symplecticOmega a b =
      (a.1.1 * b.1.2 + a.1.2 * b.1.1) + (a.2.1 * b.2.2 + a.2.2 * b.2.1) := rfl

/-- Decomposition of `symplecticOmega` into single-qubit symplectic pairings. -/
lemma symplecticOmega_eq_add_single (a b : PauliIdx) :
    symplecticOmega a b = singleSymplecticOmega a.1 b.1 + singleSymplecticOmega a.2 b.2 := rfl

/-- Single-qubit Pauli product phase $\phi(u, v) \in \mathbb{Z}_4$ satisfying
$T_u T_v = i^{\phi(u, v)} T_{u + v}$. -/
def singlePauliPhase (u v : SinglePauliIdx) : ZMod 4 :=
  if u = 0 ∨ v = 0 ∨ u = v then 0
  else if (u = (0, 1) ∧ v = (1, 1)) ∨ (u = (1, 1) ∧ v = (1, 0)) ∨ (u = (1, 0) ∧ v = (0, 1))
    then 1
  else 3

/-- Product phase $\beta : E \times E \to \mathbb{Z}_2$ for commuting two-qubit Pauli operators,
defined from single-qubit Pauli product phases so that $T_a T_b = (-1)^{\beta(a, b)} T_{a+b}$
whenever $\omega(a, b) = 0$. -/
def pauliBeta (a b : PauliIdx) : ZMod 2 :=
  if symplecticOmega a b = 0 then
    (((singlePauliPhase a.1 b.1 + singlePauliPhase a.2 b.2).val / 2 : ℕ) : ZMod 2)
  else 0

/-- Definitional expansion of `pauliBeta`. -/
lemma pauliBeta_def (a b : PauliIdx) :
    pauliBeta a b =
      if symplecticOmega a b = 0 then
        (((singlePauliPhase a.1 b.1 + singlePauliPhase a.2 b.2).val / 2 : ℕ) : ZMod 2)
      else 0 := rfl

private lemma singlePauliMat_mul (u v : SinglePauliIdx) :
    singlePauliMat u * singlePauliMat v =
      Complex.I ^ (singlePauliPhase u v).val • singlePauliMat (u + v) := by
  have hi3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have h40 : (0 : ZMod 4).val = 0 := rfl
  have h41 : (1 : ZMod 4).val = 1 := rfl
  have h43 : (3 : ZMod 4).val = 3 := rfl
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases v with rfl | rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [zmod2_one_add_one, singlePauliPhase,
        h40, h41, h43, hi3, Matrix.mul_apply, Fin.sum_univ_two])

private lemma singlePauliMat_comm (u v : SinglePauliIdx) :
    singlePauliMat u * singlePauliMat v =
      (-1 : ℂ) ^ (singleSymplecticOmega u v).val • (singlePauliMat v * singlePauliMat u) := by
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases v with rfl | rfl | rfl | rfl <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [singleSymplecticOmega, zmod2_one_add_one, Matrix.mul_apply, Fin.sum_univ_two])

private lemma singlePauliPhase_symm (u v : SinglePauliIdx) :
    singlePauliPhase v u = -singlePauliPhase u v := by
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases v with rfl | rfl | rfl | rfl <;>
    decide

private lemma singlePauliPhase_mod_two (u v : SinglePauliIdx) :
    (singlePauliPhase u v).val % 2 = (singleSymplecticOmega u v).val := by
  rcases singlePauliIdx_cases u with rfl | rfl | rfl | rfl <;>
    rcases singlePauliIdx_cases v with rfl | rfl | rfl | rfl <;>
    decide

@[simp]
lemma symplecticOmega_self (a : PauliIdx) : symplecticOmega a a = 0 := by
  simp only [symplecticOmega_def]
  rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  rcases zmod2_cases a1 with rfl | rfl <;> rcases zmod2_cases a2 with rfl | rfl <;>
    rcases zmod2_cases a3 with rfl | rfl <;> rcases zmod2_cases a4 with rfl | rfl <;> decide

/-- Symmetry of the symplectic form over $\mathbb{Z}_2$: $\omega(a, b) = \omega(b, a)$. -/
lemma symplecticOmega_symm (a b : PauliIdx) : symplecticOmega a b = symplecticOmega b a := by
  simp only [symplecticOmega_def]; ring

/-- Left additivity of the symplectic form: $\omega(a + b, c) = \omega(a, c) + \omega(b, c)$. -/
lemma symplecticOmega_add_left (a b c : PauliIdx) :
    symplecticOmega (a + b) c = symplecticOmega a c + symplecticOmega b c := by
  simp only [symplecticOmega_def, Prod.fst_add, Prod.snd_add]; ring

/-- Right additivity of the symplectic form: $\omega(a, b + c) = \omega(a, b) + \omega(a, c)$. -/
lemma symplecticOmega_add_right (a b c : PauliIdx) :
    symplecticOmega a (b + c) = symplecticOmega a b + symplecticOmega a c := by
  simp only [symplecticOmega_def, Prod.fst_add, Prod.snd_add]; ring

@[simp]
lemma symplecticOmega_zero_left (b : PauliIdx) : symplecticOmega 0 b = 0 := by
  simp [symplecticOmega_def]

@[simp]
lemma symplecticOmega_zero_right (a : PauliIdx) : symplecticOmega a 0 = 0 := by
  simp [symplecticOmega_def]

/-- Non-degeneracy of the symplectic form $\omega$ on $E$: if $\omega(a, b) = 0$ for all
$b \in E$, then $a = 0$. -/
lemma symplecticOmega_nondegenerate {a : PauliIdx} (h : ∀ b : PauliIdx, symplecticOmega a b = 0) :
    a = 0 := by
  rcases a with ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩
  have h1 := h ((0, 1), (0, 0))
  have h2 := h ((1, 0), (0, 0))
  have h3 := h ((0, 0), (0, 1))
  have h4 := h ((0, 0), (1, 0))
  simp only [symplecticOmega_def, mul_one, mul_zero, add_zero, zero_add] at h1 h2 h3 h4
  subst h1; subst h2; subst h3; subst h4; rfl

/-- Two-qubit Pauli commutation relation: $T_a T_b = (-1)^{\omega(a, b)} T_b T_a$. -/
theorem pauli2Op_commutation (a b : PauliIdx) :
    pauli2Op a * pauli2Op b =
      (-1 : ℂ) ^ (symplecticOmega a b).val • (pauli2Op b * pauli2Op a) := by
  change (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2) *
      (singlePauliMat b.1 ⊗ₖ singlePauliMat b.2) =
    (-1 : ℂ) ^ (symplecticOmega a b).val •
      ((singlePauliMat b.1 ⊗ₖ singlePauliMat b.2) *
        (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2))
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
    singlePauliMat_comm a.1 b.1, singlePauliMat_comm a.2 b.2,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul, ← neg_one_pow_zmod2_add]
  rfl

private lemma phase_add_div_two_pow {p1 p2 : ZMod 4} {s1 s2 : ZMod 2}
    (h1 : p1.val % 2 = s1.val) (h2 : p2.val % 2 = s2.val) (hω : s1 + s2 = 0) :
    (Complex.I : ℂ) ^ p1.val * Complex.I ^ p2.val =
      (-1 : ℂ) ^ (((p1 + p2).val / 2 : ℕ) : ZMod 2).val := by
  have hi3 : (Complex.I : ℂ) ^ 3 = -Complex.I := by
    calc (Complex.I : ℂ) ^ 3 = Complex.I ^ 2 * Complex.I := by ring
      _ = -Complex.I := by rw [Complex.I_sq]; ring
  have h40 : (0 : ZMod 4).val = 0 := rfl
  have h41 : (1 : ZMod 4).val = 1 := rfl
  have h42 : (2 : ZMod 4).val = 2 := rfl
  have h43 : (3 : ZMod 4).val = 3 := rfl
  rcases zmod4_cases p1 with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases p2 with rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases s1 with rfl | rfl <;>
    rcases zmod2_cases s2 with rfl | rfl
  all_goals
    first
    | (exfalso; revert h1 h2 hω; decide)
    | (rw [ZMod.val_add, ZMod.val_natCast]
       norm_num [h40, h41, h42, h43, Complex.I_sq, hi3])

/-- Product formula for commuting two-qubit Pauli operators: when $\omega(a, b) = 0$,
$T_a T_b = (-1)^{\beta(a, b)} T_{a + b}$. -/
theorem pauli2Op_mul_of_commutes {a b : PauliIdx} (h : symplecticOmega a b = 0) :
    pauli2Op a * pauli2Op b = (-1 : ℂ) ^ (pauliBeta a b).val • pauli2Op (a + b) := by
  change (singlePauliMat a.1 ⊗ₖ singlePauliMat a.2) *
      (singlePauliMat b.1 ⊗ₖ singlePauliMat b.2) =
    (-1 : ℂ) ^ (pauliBeta a b).val •
      (singlePauliMat (a.1 + b.1) ⊗ₖ singlePauliMat (a.2 + b.2))
  rw [← Matrix.mul_kronecker_mul, singlePauliMat_mul, singlePauliMat_mul,
    Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul]
  congr 1
  simp only [pauliBeta, h, ↓reduceIte]
  exact phase_add_div_two_pow (singlePauliPhase_mod_two a.1 b.1)
    (singlePauliPhase_mod_two a.2 b.2) h

private lemma zmod4_even_of_add {p1 p2 : ZMod 4} {s1 s2 : ZMod 2}
    (h1 : p1.val % 2 = s1.val) (h2 : p2.val % 2 = s2.val) (hω : s1 + s2 = 0) :
    (p1 + p2).val % 2 = 0 := by
  rcases zmod4_cases p1 with rfl | rfl | rfl | rfl <;>
    rcases zmod4_cases p2 with rfl | rfl | rfl | rfl <;>
    rcases zmod2_cases s1 with rfl | rfl <;>
    rcases zmod2_cases s2 with rfl | rfl
  all_goals
    first | (exfalso; revert h1 h2 hω; decide) | decide

private lemma zmod4_neg_div_two_eq {p : ZMod 4} (hp : p.val % 2 = 0) :
    (((-p).val / 2 : ℕ) : ZMod 2) = ((p.val / 2 : ℕ) : ZMod 2) := by
  rcases zmod4_cases p with rfl | rfl | rfl | rfl
  all_goals
    first | (exfalso; revert hp; decide) | decide

/-- Symmetry of the product phase $\beta$: $\beta(a, b) = \beta(b, a)$. -/
lemma pauliBeta_comm (a b : PauliIdx) : pauliBeta a b = pauliBeta b a := by
  simp only [pauliBeta, symplecticOmega_symm b a]
  split_ifs with h
  · have hsum :
        singlePauliPhase b.1 a.1 + singlePauliPhase b.2 a.2 =
          -(singlePauliPhase a.1 b.1 + singlePauliPhase a.2 b.2) := by
      rw [singlePauliPhase_symm a.1 b.1, singlePauliPhase_symm a.2 b.2]
      ring
    rw [hsum]
    exact (zmod4_neg_div_two_eq (zmod4_even_of_add (singlePauliPhase_mod_two a.1 b.1)
      (singlePauliPhase_mod_two a.2 b.2) h)).symm
  · rfl

@[simp]
lemma pauliBeta_zero_left (b : PauliIdx) : pauliBeta 0 b = 0 := by
  simp [pauliBeta, singlePauliPhase]

@[simp]
lemma pauliBeta_zero_right (a : PauliIdx) : pauliBeta a 0 = 0 := by
  simp [pauliBeta, singlePauliPhase]

@[simp]
lemma pauliBeta_self (a : PauliIdx) : pauliBeta a a = 0 := by
  simp [pauliBeta, singlePauliPhase]

/-- Associativity $2$-cocycle identity for $\beta$ on pairwise commuting triples:
if $\omega(a, b) = \omega(b, c) = \omega(a, c) = 0$, then
$\beta(a, b) + \beta(a + b, c) = \beta(a, b + c) + \beta(b, c)$. -/
lemma pauliBeta_cocycle {a b c : PauliIdx}
    (hab : symplecticOmega a b = 0) (hbc : symplecticOmega b c = 0)
    (hac : symplecticOmega a c = 0) :
    pauliBeta a b + pauliBeta (a + b) c = pauliBeta a (b + c) + pauliBeta b c := by
  have habc : symplecticOmega (a + b) c = 0 := by
    rw [symplecticOmega_add_left, hac, hbc, add_zero]
  have habc' : symplecticOmega a (b + c) = 0 := by
    rw [symplecticOmega_add_right, hab, hac, add_zero]
  have hleft :
      (pauli2Op a * pauli2Op b) * pauli2Op c =
        (-1 : ℂ) ^ (pauliBeta a b + pauliBeta (a + b) c).val • pauli2Op (a + b + c) := by
    rw [pauli2Op_mul_of_commutes hab, smul_mul_assoc, pauli2Op_mul_of_commutes habc,
      smul_smul, ← neg_one_pow_zmod2_add]
  have hright :
      pauli2Op a * (pauli2Op b * pauli2Op c) =
        (-1 : ℂ) ^ (pauliBeta a (b + c) + pauliBeta b c).val • pauli2Op (a + (b + c)) := by
    rw [pauli2Op_mul_of_commutes hbc, mul_smul_comm, pauli2Op_mul_of_commutes habc',
      smul_smul, ← neg_one_pow_zmod2_add, add_comm (pauliBeta b c)]
  rw [mul_assoc, add_assoc] at hleft
  have heq :
      (-1 : ℂ) ^ (pauliBeta a b + pauliBeta (a + b) c).val • pauli2Op (a + (b + c)) =
        (-1 : ℂ) ^ (pauliBeta a (b + c) + pauliBeta b c).val • pauli2Op (a + (b + c)) :=
    hleft.symm.trans hright
  have hmul := congrArg (fun M => Matrix.trace (M * pauli2Op (a + (b + c)))) heq
  rw [smul_mul_assoc, smul_mul_assoc, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
    smul_eq_mul, trace_pauli2Op_mul_pauli2Op] at hmul
  simp only [↓reduceIte] at hmul
  have hpow :
      (-1 : ℂ) ^ (pauliBeta a b + pauliBeta (a + b) c).val =
        (-1 : ℂ) ^ (pauliBeta a (b + c) + pauliBeta b c).val :=
    mul_right_cancel₀ (by norm_num : (4 : ℂ) ≠ 0) hmul
  rcases zmod2_cases (pauliBeta a b + pauliBeta (a + b) c) with h1 | h1 <;>
    rcases zmod2_cases (pauliBeta a (b + c) + pauliBeta b c) with h2 | h2
  · rw [h1, h2]
  · rw [h1, h2] at hpow; norm_num at hpow
  · rw [h1, h2] at hpow; norm_num at hpow
  · rw [h1, h2]

end Papers.arxiv_2312_10734
