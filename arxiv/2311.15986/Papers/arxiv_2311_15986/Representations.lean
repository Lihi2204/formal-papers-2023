module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Xie, "On rank two theories with eight
   supercharges part II: Lefschetz pencils", arXiv:2311.15986 (v1),
   https://arxiv.org/abs/2311.15986. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Papers.arxiv_2311_15986.GenusTwoMCG

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symplectic and Jones Representations of the Genus-Two Mapping Class Group

This module formalizes under standard Lean axioms the symplectic homology representation and the
five-dimensional Jones Hecke representation of the genus-two mapping class group `GenusTwoMCG`,
together with characteristic-polynomial, BPS-quiver, infinite-order, and non-conjugacy results for
rank-two four-dimensional, five-dimensional, and six-dimensional theories.

## Main definitions and results

* `homologyJ`, `genusTwoPairing`, `genusTwoTransvection`, `deltaCycle`, `homologyTauMat`:
  intersection form on `H₁(Σ₂; ℤ) ≅ ℤ⁴` in the basis `(a₁, b₁, a₂, b₂)`, Picard–Lefschetz
  transvections (`homologyTauMat_mulVec_eq_transvection`), and vanishing cycles.
* `sympBasisEquiv`, `sympTau`, `sympRep`, `sympRepReal`, `homologyMat`: basis reordering
  `(a₁, a₂, b₁, b₂)` identifying `homologyJ` with `-Matrix.J (Fin 2) ℤ`, canonical homomorphism
  `GenusTwoMCG →* Matrix.symplecticGroup (Fin 2) ℤ`, explicit matrices for `I`, `ζ`, `φ₄`, `ε`,
  `η`, Torelli kernel `sympRep_sepTwist`, and palindromic characteristic-polynomial identities
  `symplecticGroup_charpoly_reverse`, `symplecticGroup_charpoly_natDegree`,
  `symplecticGroup_charpoly_palindromic`, and `homologyMat_charpoly_palindromic`.
* `printedJonesMat`, `printedJonesMat_erratum`, `jonesHeckeMat`, `jonesGenUnit`, `jonesRep`:
  counterexample for the printed `5 × 5` matrices, repaired Hecke `(3, 3)` representation over any
  commutative ring, normalized homomorphism `GenusTwoMCG →* (Matrix (Fin 5) (Fin 5) R)ˣ`, and
  non-triviality `jonesRep_sepTwist_ne_one` and `sepTwist_ne_one` of `σ = (τ₁ τ₂)⁶`.
* `homologyMat_su3_charpoly`, `su3ChargeA`–`su3ChargeD`, `su3_charge_pairings`,
  `su3_bps_quiver_pairings`, `su3_bps_quiver_matrix`: pure `SU(3)` infinity characteristic
  polynomial and BPS quiver.
* `homologyMat_so20_5d_charpoly`, `so20_5d_pow_ne_one`, `not_isOfFinOrder_so20_5d`:
  five-dimensional `SO(20)` KK characteristic polynomial and infinite order.
* `homologyMat_Inpq_charpoly`, `homologyMat_tau1_sq_tau3_charpoly`,
  `not_isConj_tau1_sq_tau3_tau1_tau3_tau5`: six-dimensional `I_{n-p-q}` unipotent characteristic
  polynomial and non-conjugacy of `τ₁² τ₃` and `τ₁ τ₃ τ₅` in `GenusTwoMCG`.

## Source correspondence and errata

Formalizes Sections 4.1 and 4.2 and the representation-theoretic, BPS-quiver, and
characteristic-polynomial results of Sections 4.4 and 4.5 of Dan Xie, *On rank two theories with
eight supercharges part II: Lefschetz pencils*, `arXiv:2311.15986v1`
(`lefchetz.tex`, lines 3066–3239 and 3311–3455). In Section 4.2
(lines 3235–3236), the printed `5 × 5` matrices duplicate `τ₂ = τ₁` and corrupt rows 3–4 of `τ₃`
(`printedJonesMat_erratum`); `jonesHeckeMat` provides the unique repaired `(3, 3)` Hecke matrices.
In Section 4.5 (line 3454), `τ₁² τ₃` and `τ₁ τ₃ τ₅` are proved non-conjugate.
-/

public section

namespace Papers.arxiv_2311_15986

open Matrix Polynomial

@[simp] private theorem vec4_two {α : Type*} (a b c d : α) : ![a, b, c, d] 2 = c := rfl
@[simp] private theorem vec4_three {α : Type*} (a b c d : α) : ![a, b, c, d] 3 = d := rfl
@[simp] private theorem vec5_two {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 2 = c := rfl
@[simp] private theorem vec5_three {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 3 = d := rfl
@[simp] private theorem vec5_four {α : Type*} (a b c d e : α) : ![a, b, c, d, e] 4 = e := rfl

private theorem forall_fin4 {P : Fin 4 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3) :
    ∀ i : Fin 4, P i := fun i ↦ by fin_cases i <;> simp_all

private theorem forall_fin5 {P : Fin 5 → Prop} (h : P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4) :
    ∀ i : Fin 5, P i := fun i ↦ by fin_cases i <;> simp_all

private theorem mat4_mul_eq {R : Type*} [CommRing R] (A B C : Fin 4 → Fin 4 → R)
    (h : ∀ r c : Fin 4,
      A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c = C r c) :
    Matrix.of A * Matrix.of B = Matrix.of C := by
  ext r c; simpa only [Matrix.mul_apply, Fin.sum_univ_four, of_apply] using h r c

private theorem mat5_mul_eq {R : Type*} [CommRing R] (A B C : Fin 5 → Fin 5 → R)
    (h : ∀ r c : Fin 5,
      A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c + A r 4 * B 4 c = C r c) :
    Matrix.of A * Matrix.of B = Matrix.of C := by
  ext r c; simpa only [Matrix.mul_apply, Fin.sum_univ_five, of_apply] using h r c

private theorem mat5_comm_of {R : Type*} [CommRing R] (A B : Fin 5 → Fin 5 → R)
    (h : ∀ r c : Fin 5,
      A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c + A r 4 * B 4 c =
        B r 0 * A 0 c + B r 1 * A 1 c + B r 2 * A 2 c + B r 3 * A 3 c + B r 4 * A 4 c) :
    Matrix.of A * Matrix.of B = Matrix.of B * Matrix.of A := by
  ext r c; simpa only [Matrix.mul_apply, Fin.sum_univ_five, of_apply] using h r c

private theorem mat5_sq_hecke {R : Type*} [CommRing R] (A : Fin 5 → Fin 5 → R) (q : R)
    (h : ∀ r c : Fin 5,
      A r 0 * A 0 c + A r 1 * A 1 c + A r 2 * A 2 c + A r 3 * A 3 c + A r 4 * A 4 c =
        (q - 1) * A r c + if r = c then q else 0) :
    Matrix.of A ^ 2 = (q - 1) • Matrix.of A + q • (1 : Matrix (Fin 5) (Fin 5) R) := by
  rw [sq]; ext r c
  simpa only [Matrix.mul_apply, Fin.sum_univ_five, of_apply, Matrix.add_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] using h r c

private theorem mat5_mul_eq_smul_one {R : Type*} [CommRing R] (A B : Fin 5 → Fin 5 → R) (s : R)
    (h : ∀ r c : Fin 5,
      A r 0 * B 0 c + A r 1 * B 1 c + A r 2 * B 2 c + A r 3 * B 3 c + A r 4 * B 4 c =
        if r = c then s else 0) :
    Matrix.of A * Matrix.of B = s • (1 : Matrix (Fin 5) (Fin 5) R) := by
  ext r c
  simpa only [Matrix.mul_apply, Fin.sum_univ_five, of_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, mul_ite, mul_one, mul_zero] using h r c

/-! ### Section 4.1: Symplectic Intersection Form and Picard–Lefschetz Transvections -/

/-- Symplectic intersection matrix on `H₁(Σ₂; ℤ) ≅ ℤ⁴` in the ordered basis `(a₁, b₁, a₂, b₂)`
with `(a₁, b₁) = 1` and `(a₂, b₂) = 1`. -/
def homologyJ : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]]

/-- Defining formula for `homologyJ`. -/
theorem homologyJ_def :
    homologyJ = Matrix.of ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]] := (rfl)

/-- Skew-symmetry `homologyJᵀ = -homologyJ` of the genus-two intersection matrix. -/
theorem homologyJ_transpose : homologyJᵀ = -homologyJ := by decide

/-- Complex-structure identity `homologyJ * homologyJ = -1`. -/
theorem homologyJ_mul_self : homologyJ * homologyJ = -1 := by decide

/-- Unit determinant `homologyJ.det = 1`. -/
@[simp] theorem homologyJ_det : homologyJ.det = 1 := by decide

/-- Algebraic intersection pairing `(u, v) = uᵀ J v` on `ℤ⁴` in the basis `(a₁, b₁, a₂, b₂)`. -/
def genusTwoPairing (u v : Fin 4 → ℤ) : ℤ := u ⬝ᵥ homologyJ *ᵥ v

/-- Defining formula for `genusTwoPairing`. -/
theorem genusTwoPairing_def (u v : Fin 4 → ℤ) : genusTwoPairing u v = u ⬝ᵥ homologyJ *ᵥ v := (rfl)

/-- Coordinate formula `(u, v) = u₀ v₁ - u₁ v₀ + u₂ v₃ - u₃ v₂` for `genusTwoPairing`. -/
theorem genusTwoPairing_explicit (u v : Fin 4 → ℤ) :
    genusTwoPairing u v = u 0 * v 1 - u 1 * v 0 + u 2 * v 3 - u 3 * v 2 := by
  rw [genusTwoPairing_def, homologyJ_def]
  simp only [dotProduct, mulVec, Fin.sum_univ_four, of_apply, cons_val_zero, cons_val_one,
    vec4_two, vec4_three]; ring

/-- The genus-two intersection pairing is alternating: `(u, u) = 0`. -/
@[simp] theorem genusTwoPairing_self (u : Fin 4 → ℤ) : genusTwoPairing u u = 0 := by
  rw [genusTwoPairing_explicit]; ring

/-- The genus-two intersection pairing is skew-symmetric: `(u, v) = -(v, u)`. -/
theorem genusTwoPairing_skew (u v : Fin 4 → ℤ) : genusTwoPairing u v = -genusTwoPairing v u := by
  rw [genusTwoPairing_explicit, genusTwoPairing_explicit]; ring

/-- Left zero law for `genusTwoPairing`. -/
@[simp] theorem genusTwoPairing_zero_left (v : Fin 4 → ℤ) : genusTwoPairing 0 v = 0 := by
  rw [genusTwoPairing_def, zero_dotProduct]

/-- Right zero law for `genusTwoPairing`. -/
@[simp] theorem genusTwoPairing_zero_right (u : Fin 4 → ℤ) : genusTwoPairing u 0 = 0 := by
  rw [genusTwoPairing_def, mulVec_zero, dotProduct_zero]

/-- Left additivity of `genusTwoPairing`. -/
theorem genusTwoPairing_add_left (u₁ u₂ v : Fin 4 → ℤ) :
    genusTwoPairing (u₁ + u₂) v = genusTwoPairing u₁ v + genusTwoPairing u₂ v := by
  rw [genusTwoPairing_def, genusTwoPairing_def, genusTwoPairing_def, add_dotProduct]

/-- Right additivity of `genusTwoPairing`. -/
theorem genusTwoPairing_add_right (u v₁ v₂ : Fin 4 → ℤ) :
    genusTwoPairing u (v₁ + v₂) = genusTwoPairing u v₁ + genusTwoPairing u v₂ := by
  rw [genusTwoPairing_def, genusTwoPairing_def, genusTwoPairing_def, mulVec_add, dotProduct_add]

/-- Left negation law for `genusTwoPairing`. -/
@[simp] theorem genusTwoPairing_neg_left (u v : Fin 4 → ℤ) :
    genusTwoPairing (-u) v = -genusTwoPairing u v := by
  rw [genusTwoPairing_def, genusTwoPairing_def, neg_dotProduct]

/-- Right negation law for `genusTwoPairing`. -/
@[simp] theorem genusTwoPairing_neg_right (u v : Fin 4 → ℤ) :
    genusTwoPairing u (-v) = -genusTwoPairing u v := by
  rw [genusTwoPairing_def, genusTwoPairing_def, mulVec_neg, dotProduct_neg]

/-- Left scalar linearity of `genusTwoPairing`. -/
theorem genusTwoPairing_smul_left (c : ℤ) (u v : Fin 4 → ℤ) :
    genusTwoPairing (c • u) v = c * genusTwoPairing u v := by
  rw [genusTwoPairing_def, genusTwoPairing_def, smul_dotProduct, smul_eq_mul]

/-- Right scalar linearity of `genusTwoPairing`. -/
theorem genusTwoPairing_smul_right (c : ℤ) (u v : Fin 4 → ℤ) :
    genusTwoPairing u (c • v) = c * genusTwoPairing u v := by
  rw [genusTwoPairing_def, genusTwoPairing_def, mulVec_smul, dotProduct_smul, smul_eq_mul]

/-- Any `4 × 4` integer matrix preserving `homologyJ` preserves `genusTwoPairing`. -/
theorem genusTwoPairing_mulVec_of_preserves_J {M : Matrix (Fin 4) (Fin 4) ℤ}
    (hM : Mᵀ * homologyJ * M = homologyJ) (u v : Fin 4 → ℤ) :
    genusTwoPairing (M *ᵥ u) (M *ᵥ v) = genusTwoPairing u v := by
  rw [genusTwoPairing_def, genusTwoPairing_def]
  nth_rw 1 [← transpose_transpose M]
  rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hM]

/-- Picard–Lefschetz transvection `T_b(a) = a + (a, b) b` along an oriented cycle `b ∈ ℤ⁴`. -/
def genusTwoTransvection (b a : Fin 4 → ℤ) : Fin 4 → ℤ := a + genusTwoPairing a b • b

/-- Defining formula for `genusTwoTransvection`. -/
theorem genusTwoTransvection_def (b a : Fin 4 → ℤ) :
    genusTwoTransvection b a = a + genusTwoPairing a b • b := (rfl)

/-- A Picard–Lefschetz transvection fixes its own vanishing cycle. -/
@[simp] theorem genusTwoTransvection_self (b : Fin 4 → ℤ) : genusTwoTransvection b b = b := by
  rw [genusTwoTransvection_def, genusTwoPairing_self, zero_smul, add_zero]

/-- Every Picard–Lefschetz transvection preserves the symplectic intersection pairing. -/
theorem genusTwoPairing_genusTwoTransvection (b u v : Fin 4 → ℤ) :
    genusTwoPairing (genusTwoTransvection b u) (genusTwoTransvection b v) =
      genusTwoPairing u v := by
  rw [genusTwoTransvection_def, genusTwoTransvection_def, genusTwoPairing_add_left,
    genusTwoPairing_add_right, genusTwoPairing_add_right, genusTwoPairing_smul_left,
    genusTwoPairing_smul_right, genusTwoPairing_smul_left, genusTwoPairing_smul_right,
    genusTwoPairing_self, mul_zero, mul_zero, add_zero, genusTwoPairing_skew b v]; ring

/-- The five Lickorish homology vanishing cycles `δ₁, …, δ₅` in the basis `(a₁, b₁, a₂, b₂)`:
`δ₁ = a₁`, `δ₂ = b₁`, `δ₃ = a₁ + b₂`, `δ₄ = a₂`, and `δ₅ = b₂`. -/
def deltaCycle : Fin 5 → Fin 4 → ℤ
  | 0 => ![1, 0, 0, 0]
  | 1 => ![0, 1, 0, 0]
  | 2 => ![1, 0, 0, 1]
  | 3 => ![0, 0, 1, 0]
  | 4 => ![0, 0, 0, 1]

/-- Formula for `deltaCycle 0 = a₁`. -/
@[simp] theorem deltaCycle_zero : deltaCycle 0 = ![1, 0, 0, 0] := (rfl)
/-- Formula for `deltaCycle 1 = b₁`. -/
@[simp] theorem deltaCycle_one : deltaCycle 1 = ![0, 1, 0, 0] := (rfl)
/-- Formula for `deltaCycle 2 = a₁ + b₂`. -/
@[simp] theorem deltaCycle_two : deltaCycle 2 = ![1, 0, 0, 1] := (rfl)
/-- Formula for `deltaCycle 3 = a₂`. -/
@[simp] theorem deltaCycle_three : deltaCycle 3 = ![0, 0, 1, 0] := (rfl)
/-- Formula for `deltaCycle 4 = b₂`. -/
@[simp] theorem deltaCycle_four : deltaCycle 4 = ![0, 0, 0, 1] := (rfl)

/-- Homology relation `δ₃ = δ₁ + δ₅` (`a₁ + b₂`). -/
theorem deltaCycle_two_eq_add : deltaCycle 2 = deltaCycle 0 + deltaCycle 4 := by decide

/-- Basis intersections `(a₁, b₁) = 1` and `(a₂, b₂) = 1`. -/
theorem genusTwoPairing_deltaCycle_basis :
    genusTwoPairing (deltaCycle 0) (deltaCycle 1) = 1 ∧
      genusTwoPairing (deltaCycle 3) (deltaCycle 4) = 1 := by decide

/-- Non-adjacent vanishing cycles (`|i - j| ≥ 2`) have zero algebraic intersection number. -/
theorem genusTwoPairing_deltaCycle_eq_zero {i j : Fin 5}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    genusTwoPairing (deltaCycle i) (deltaCycle j) = 0 := by
  revert h; fin_cases i <;> fin_cases j <;> decide

/-- Explicit `4 × 4` integer matrices for the Dehn twist generators `τ₁, …, τ₅` in the homology
basis `(a₁, b₁, a₂, b₂)`. -/
def homologyTauMat : Fin 5 → Matrix (Fin 4) (Fin 4) ℤ
  | 0 => Matrix.of ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | 1 => Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  | 2 => Matrix.of ![![1, -1, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -1, 1, 1]]
  | 3 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]]
  | 4 => Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 1]]

/-- Formula for `homologyTauMat 0` (`τ₁`). -/
theorem homologyTauMat_zero : homologyTauMat 0 =
    Matrix.of ![![1, -1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := (rfl)
/-- Formula for `homologyTauMat 1` (`τ₂`). -/
theorem homologyTauMat_one : homologyTauMat 1 =
    Matrix.of ![![1, 0, 0, 0], ![1, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := (rfl)
/-- Formula for `homologyTauMat 2` (`τ₃`). -/
theorem homologyTauMat_two : homologyTauMat 2 =
    Matrix.of ![![1, -1, 1, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, -1, 1, 1]] := (rfl)
/-- Formula for `homologyTauMat 3` (`τ₄`). -/
theorem homologyTauMat_three : homologyTauMat 3 =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, -1], ![0, 0, 0, 1]] := (rfl)
/-- Formula for `homologyTauMat 4` (`τ₅`). -/
theorem homologyTauMat_four : homologyTauMat 4 =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 1]] := (rfl)

/-- Each `4 × 4` generator matrix `homologyTauMat i` acts on column vectors as the
Picard–Lefschetz transvection along `deltaCycle i`. -/
theorem homologyTauMat_mulVec_eq_transvection (i : Fin 5) (v : Fin 4 → ℤ) :
    homologyTauMat i *ᵥ v = genusTwoTransvection (deltaCycle i) v := by
  ext k; revert i k
  refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩
  all_goals simp only [homologyTauMat, genusTwoTransvection_def, genusTwoPairing_explicit,
    deltaCycle_zero, deltaCycle_one, deltaCycle_two, deltaCycle_three, deltaCycle_four,
    mulVec, dotProduct, Fin.sum_univ_four, of_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  all_goals dsimp
  all_goals ring

/-- Every generator matrix `homologyTauMat i` preserves the intersection form `homologyJ`. -/
theorem homologyTauMat_preserves_J (i : Fin 5) :
    (homologyTauMat i)ᵀ * homologyJ * homologyTauMat i = homologyJ := by
  fin_cases i <;> decide

/-! ### Canonical `Matrix.symplecticGroup (Fin 2) ℤ` Representation -/

/-- Basis-reordering equivalence `(a₁, a₂, b₁, b₂) ↔ (a₁, b₁, a₂, b₂)` identifying `Fin 2 ⊕ Fin 2`
with `Fin 4` via `inl 0 ↦ 0`, `inl 1 ↦ 2`, `inr 0 ↦ 1`, `inr 1 ↦ 3`, so that
`homologyJ.submatrix sympBasisEquiv sympBasisEquiv = -Matrix.J (Fin 2) ℤ`. -/
def sympBasisEquiv : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun | Sum.inl 0 => 0 | Sum.inl 1 => 2 | Sum.inr 0 => 1 | Sum.inr 1 => 3
  invFun | 0 => Sum.inl 0 | 1 => Sum.inr 0 | 2 => Sum.inl 1 | 3 => Sum.inr 1
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by fin_cases x <;> rfl

/-- Evaluation of `sympBasisEquiv` at `Sum.inl 0` (`a₁`). -/
@[simp] theorem sympBasisEquiv_inl_zero : sympBasisEquiv (Sum.inl 0) = 0 := (rfl)
/-- Evaluation of `sympBasisEquiv` at `Sum.inl 1` (`a₂`). -/
@[simp] theorem sympBasisEquiv_inl_one : sympBasisEquiv (Sum.inl 1) = 2 := (rfl)
/-- Evaluation of `sympBasisEquiv` at `Sum.inr 0` (`b₁`). -/
@[simp] theorem sympBasisEquiv_inr_zero : sympBasisEquiv (Sum.inr 0) = 1 := (rfl)
/-- Evaluation of `sympBasisEquiv` at `Sum.inr 1` (`b₂`). -/
@[simp] theorem sympBasisEquiv_inr_one : sympBasisEquiv (Sum.inr 1) = 3 := (rfl)
/-- Evaluation of `sympBasisEquiv.symm` at `0` (`a₁`). -/
@[simp] theorem sympBasisEquiv_symm_zero : sympBasisEquiv.symm 0 = Sum.inl 0 := (rfl)
/-- Evaluation of `sympBasisEquiv.symm` at `1` (`b₁`). -/
@[simp] theorem sympBasisEquiv_symm_one : sympBasisEquiv.symm 1 = Sum.inr 0 := (rfl)
/-- Evaluation of `sympBasisEquiv.symm` at `2` (`a₂`). -/
@[simp] theorem sympBasisEquiv_symm_two : sympBasisEquiv.symm 2 = Sum.inl 1 := (rfl)
/-- Evaluation of `sympBasisEquiv.symm` at `3` (`b₂`). -/
@[simp] theorem sympBasisEquiv_symm_three : sympBasisEquiv.symm 3 = Sum.inr 1 := (rfl)

/-- In the `(a₁, a₂, b₁, b₂)` basis, `homologyJ` equals `-Matrix.J (Fin 2) ℤ`. -/
theorem homologyJ_submatrix_sympBasisEquiv :
    homologyJ.submatrix sympBasisEquiv sympBasisEquiv = -Matrix.J (Fin 2) ℤ := by
  ext x y; rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

/-- Inverse basis identity expressing `homologyJ` as the reindexed negative of `Matrix.J`. -/
theorem homologyJ_eq_neg_J_submatrix :
    homologyJ = -(Matrix.J (Fin 2) ℤ).submatrix sympBasisEquiv.symm sympBasisEquiv.symm := by
  ext i j; fin_cases i <;> fin_cases j <;> decide

private def toSympMatrixRingEquiv :
    Matrix (Fin 4) (Fin 4) ℤ ≃+* Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ :=
  (Matrix.reindexAlgEquiv ℤ ℤ sympBasisEquiv.symm).toRingEquiv

private theorem toSympMatrixRingEquiv_apply (M : Matrix (Fin 4) (Fin 4) ℤ) :
    toSympMatrixRingEquiv M = M.submatrix sympBasisEquiv sympBasisEquiv := (rfl)

/-- Reindexing by `sympBasisEquiv` places a `4 × 4` integer matrix in
`Matrix.symplecticGroup (Fin 2) ℤ` if and only if it preserves `homologyJ`. -/
theorem submatrix_sympBasisEquiv_mem_symplecticGroup {M : Matrix (Fin 4) (Fin 4) ℤ} :
    M.submatrix sympBasisEquiv sympBasisEquiv ∈ Matrix.symplecticGroup (Fin 2) ℤ ↔
      Mᵀ * homologyJ * M = homologyJ := by
  rw [SymplecticGroup.mem_iff']
  have hJ : Matrix.J (Fin 2) ℤ = -toSympMatrixRingEquiv homologyJ := by
    rw [toSympMatrixRingEquiv_apply, homologyJ_submatrix_sympBasisEquiv, neg_neg]
  have hT : (M.submatrix sympBasisEquiv sympBasisEquiv)ᵀ = toSympMatrixRingEquiv Mᵀ := (rfl)
  rw [hJ, hT, ← toSympMatrixRingEquiv_apply M, ← map_neg, ← map_mul, ← map_mul,
    toSympMatrixRingEquiv.injective.eq_iff, mul_neg, neg_mul, neg_inj]

/-- The five Dehn twist generators inside `Matrix.symplecticGroup (Fin 2) ℤ`. -/
def sympTau (i : Fin 5) : Matrix.symplecticGroup (Fin 2) ℤ :=
  ⟨(homologyTauMat i).submatrix sympBasisEquiv sympBasisEquiv,
    submatrix_sympBasisEquiv_mem_symplecticGroup.mpr (homologyTauMat_preserves_J i)⟩

/-- Defining formula for `sympTau`. -/
theorem sympTau_def (i : Fin 5) :
    sympTau i =
      ⟨(homologyTauMat i).submatrix sympBasisEquiv sympBasisEquiv,
        submatrix_sympBasisEquiv_mem_symplecticGroup.mpr (homologyTauMat_preserves_J i)⟩ := (rfl)

/-- Underlying `4 × 4` block matrix of `sympTau i`. -/
@[simp] theorem coe_sympTau (i : Fin 5) :
    (sympTau i : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) =
      (homologyTauMat i).submatrix sympBasisEquiv sympBasisEquiv := (rfl)

private theorem homologyTauMat_comm {i j : Fin 5} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    homologyTauMat i * homologyTauMat j = homologyTauMat j * homologyTauMat i := by
  revert h; fin_cases i <;> fin_cases j <;> decide

private theorem homologyTauMat_braid {i j : Fin 5} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    homologyTauMat i * homologyTauMat j * homologyTauMat i =
      homologyTauMat j * homologyTauMat i * homologyTauMat j := by
  revert h; fin_cases i <;> fin_cases j <;> decide

private theorem homologyTauMat_I_eq_neg_one :
    homologyTauMat 0 * homologyTauMat 1 * homologyTauMat 2 * homologyTauMat 3 *
      homologyTauMat 4 ^ 2 * homologyTauMat 3 * homologyTauMat 2 * homologyTauMat 1 *
      homologyTauMat 0 = -1 := by decide

private theorem homologyTauMat_zeta_pow_six :
    (homologyTauMat 0 * homologyTauMat 1 * homologyTauMat 2 * homologyTauMat 3 *
      homologyTauMat 4) ^ 6 = 1 := by decide

/-- Distant Dehn twists commute in `Matrix.symplecticGroup (Fin 2) ℤ`. -/
theorem sympTau_comm {i j : Fin 5} (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    sympTau i * sympTau j = sympTau j * sympTau i := by
  apply Subtype.ext
  have hm := congrArg toSympMatrixRingEquiv (homologyTauMat_comm h)
  simpa only [map_mul, toSympMatrixRingEquiv_apply, Submonoid.coe_mul, coe_sympTau] using hm

/-- Adjacent Dehn twists satisfy the braid relation in `Matrix.symplecticGroup (Fin 2) ℤ`. -/
theorem sympTau_braid {i j : Fin 5} (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    sympTau i * sympTau j * sympTau i = sympTau j * sympTau i * sympTau j := by
  apply Subtype.ext
  have hm := congrArg toSympMatrixRingEquiv (homologyTauMat_braid h)
  simpa only [map_mul, toSympMatrixRingEquiv_apply, Submonoid.coe_mul, coe_sympTau] using hm

private theorem coe_sympTau_I :
    ((sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4 ^ 2 * sympTau 3 *
      sympTau 2 * sympTau 1 * sympTau 0 : Matrix.symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) = -1 := by
  have hm := congrArg toSympMatrixRingEquiv homologyTauMat_I_eq_neg_one
  rw [sq] at hm ⊢
  simpa only [map_mul, map_neg, map_one, toSympMatrixRingEquiv_apply, Submonoid.coe_mul,
    coe_sympTau] using hm

/-- The hyperelliptic involution word commutes with every `sympTau j`. -/
theorem sympTau_I_comm (j : Fin 5) :
    (sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4 ^ 2 * sympTau 3 *
      sympTau 2 * sympTau 1 * sympTau 0) * sympTau j =
      sympTau j * (sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4 ^ 2 *
        sympTau 3 * sympTau 2 * sympTau 1 * sympTau 0) := by
  apply Subtype.ext
  change ((sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4 ^ 2 * sympTau 3 *
      sympTau 2 * sympTau 1 * sympTau 0 : Matrix.symplecticGroup (Fin 2) ℤ) :
      Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) * (sympTau j : Matrix _ _ ℤ) =
    (sympTau j : Matrix _ _ ℤ) *
      ((sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4 ^ 2 * sympTau 3 *
        sympTau 2 * sympTau 1 * sympTau 0 : Matrix.symplecticGroup (Fin 2) ℤ) :
        Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ)
  rw [coe_sympTau_I, neg_one_mul, mul_neg_one]

/-- The hyperelliptic involution word squares to `1` in `Matrix.symplecticGroup (Fin 2) ℤ`. -/
theorem sympTau_I_sq :
    (sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4 ^ 2 * sympTau 3 *
      sympTau 2 * sympTau 1 * sympTau 0) ^ 2 = 1 := by
  apply Subtype.ext
  rw [sq, Submonoid.coe_mul, coe_sympTau_I, neg_one_mul, neg_neg, OneMemClass.coe_one]

/-- Sixth-power relation `(sympTau 0 * ⋯ * sympTau 4) ^ 6 = 1`. -/
theorem sympTau_zeta_pow_six :
    (sympTau 0 * sympTau 1 * sympTau 2 * sympTau 3 * sympTau 4) ^ 6 = 1 := by
  apply Subtype.ext
  have hm := congrArg toSympMatrixRingEquiv homologyTauMat_zeta_pow_six
  rw [pow_succ, pow_succ, pow_succ, pow_succ, pow_succ, pow_one] at hm ⊢
  simpa only [map_mul, map_one, toSympMatrixRingEquiv_apply, Submonoid.coe_mul, coe_sympTau,
    OneMemClass.coe_one] using hm

/-- Canonical symplectic homology representation
`GenusTwoMCG →* Matrix.symplecticGroup (Fin 2) ℤ`. -/
def sympRep : GenusTwoMCG →* Matrix.symplecticGroup (Fin 2) ℤ :=
  GenusTwoMCG.lift sympTau sympTau_comm sympTau_braid sympTau_I_comm sympTau_I_sq
    sympTau_zeta_pow_six

/-- Defining formula for `sympRep`. -/
theorem sympRep_def :
    sympRep =
      GenusTwoMCG.lift sympTau sympTau_comm sympTau_braid sympTau_I_comm sympTau_I_sq
        sympTau_zeta_pow_six := (rfl)

/-- `sympRep` maps each Dehn twist generator `tau i` to `sympTau i`. -/
@[simp] theorem sympRep_tau (i : Fin 5) : sympRep (tau i) = sympTau i := by
  rw [sympRep_def, GenusTwoMCG.lift_tau]

/-- Canonical scalar-extension homomorphism
`Matrix.symplecticGroup (Fin 2) ℤ →* Matrix.symplecticGroup (Fin 2) ℝ`. -/
def sympIntToReal : Matrix.symplecticGroup (Fin 2) ℤ →* Matrix.symplecticGroup (Fin 2) ℝ where
  toFun A := ⟨(A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).map (Int.castRingHom ℝ),
    SymplecticGroup.map_mem A.2 (Int.castRingHom ℝ)⟩
  map_one' := Subtype.ext (by simp)
  map_mul' A B := Subtype.ext (by ext x y; simp [Matrix.mul_apply])

/-- Underlying matrix of `sympIntToReal A`. -/
@[simp] theorem coe_sympIntToReal (A : Matrix.symplecticGroup (Fin 2) ℤ) :
    (sympIntToReal A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).map (Int.castRingHom ℝ) := (rfl)

/-- Real symplectic representation `GenusTwoMCG →* Matrix.symplecticGroup (Fin 2) ℝ` obtained by
extending scalars from `sympRep`. -/
def sympRepReal : GenusTwoMCG →* Matrix.symplecticGroup (Fin 2) ℝ :=
  sympIntToReal.comp sympRep

/-- Defining formula for `sympRepReal`. -/
theorem sympRepReal_def : sympRepReal = sympIntToReal.comp sympRep := (rfl)

/-- `sympRepReal` maps each Dehn twist `tau i` to `sympIntToReal (sympTau i)`. -/
@[simp] theorem sympRepReal_tau (i : Fin 5) :
    sympRepReal (tau i) = sympIntToReal (sympTau i) := by
  rw [sympRepReal_def, MonoidHom.comp_apply, sympRep_tau]

/-- Underlying `4 × 4` real matrix of `sympRepReal g`. -/
@[simp] theorem coe_sympRepReal (g : GenusTwoMCG) :
    (sympRepReal g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      (sympRep g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).map (Int.castRingHom ℝ) := (rfl)

/-! ### Homology Matrices in the `(a₁, b₁, a₂, b₂)` Basis and Special Elements -/

/-- The `4 × 4` integer homology matrix of `g : GenusTwoMCG` in the ordered basis
`(a₁, b₁, a₂, b₂)`. -/
def homologyMat (g : GenusTwoMCG) : Matrix (Fin 4) (Fin 4) ℤ :=
  (sympRep g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).submatrix
    sympBasisEquiv.symm sympBasisEquiv.symm

/-- Defining formula for `homologyMat`. -/
theorem homologyMat_def (g : GenusTwoMCG) :
    homologyMat g =
      (sympRep g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ).submatrix
        sympBasisEquiv.symm sympBasisEquiv.symm := (rfl)

/-- Reindexing `homologyMat g` by `sympBasisEquiv` recovers the underlying matrix of `sympRep g`. -/
theorem coe_sympRep_eq_submatrix_homologyMat (g : GenusTwoMCG) :
    (sympRep g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) =
      (homologyMat g).submatrix sympBasisEquiv sympBasisEquiv := by
  rw [homologyMat_def, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- `homologyMat` sends `1` to the `4 × 4` identity matrix. -/
@[simp] theorem homologyMat_one : homologyMat 1 = 1 := by
  rw [homologyMat_def, map_one, OneMemClass.coe_one]; exact toSympMatrixRingEquiv.symm.map_one

/-- `homologyMat` preserves multiplication. -/
@[simp] theorem homologyMat_mul (g h : GenusTwoMCG) :
    homologyMat (g * h) = homologyMat g * homologyMat h := by
  rw [homologyMat_def, map_mul, Submonoid.coe_mul]; exact toSympMatrixRingEquiv.symm.map_mul _ _

/-- `homologyMat` preserves natural powers. -/
@[simp] theorem homologyMat_pow (g : GenusTwoMCG) (n : ℕ) :
    homologyMat (g ^ n) = homologyMat g ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, homologyMat_mul, ih]

/-- Left inverse identity for `homologyMat`. -/
@[simp] theorem homologyMat_inv_mul (g : GenusTwoMCG) : homologyMat g⁻¹ * homologyMat g = 1 := by
  rw [← homologyMat_mul, inv_mul_cancel, homologyMat_one]

/-- Right inverse identity for `homologyMat`. -/
@[simp] theorem homologyMat_mul_inv (g : GenusTwoMCG) : homologyMat g * homologyMat g⁻¹ = 1 := by
  rw [← homologyMat_mul, mul_inv_cancel, homologyMat_one]

/-- `homologyMat` agrees with `homologyTauMat` on all five Dehn twist generators. -/
@[simp] theorem homologyMat_tau (i : Fin 5) : homologyMat (tau i) = homologyTauMat i := by
  rw [homologyMat_def, sympRep_tau, coe_sympTau, submatrix_submatrix, Equiv.self_comp_symm,
    submatrix_id_id]

/-- Evaluation of `homologyMat` on `tau1`. -/
@[simp] theorem homologyMat_tau1 : homologyMat tau1 = homologyTauMat 0 := by
  rw [tau1_def, homologyMat_tau]
/-- Evaluation of `homologyMat` on `tau2`. -/
@[simp] theorem homologyMat_tau2 : homologyMat tau2 = homologyTauMat 1 := by
  rw [tau2_def, homologyMat_tau]
/-- Evaluation of `homologyMat` on `tau3`. -/
@[simp] theorem homologyMat_tau3 : homologyMat tau3 = homologyTauMat 2 := by
  rw [tau3_def, homologyMat_tau]
/-- Evaluation of `homologyMat` on `tau4`. -/
@[simp] theorem homologyMat_tau4 : homologyMat tau4 = homologyTauMat 3 := by
  rw [tau4_def, homologyMat_tau]
/-- Evaluation of `homologyMat` on `tau5`. -/
@[simp] theorem homologyMat_tau5 : homologyMat tau5 = homologyTauMat 4 := by
  rw [tau5_def, homologyMat_tau]

/-- Every element of `GenusTwoMCG` preserves the genus-two intersection form `homologyJ`. -/
theorem homologyMat_preserves_J (g : GenusTwoMCG) :
    (homologyMat g)ᵀ * homologyJ * homologyMat g = homologyJ := by
  rw [← submatrix_sympBasisEquiv_mem_symplecticGroup, ← coe_sympRep_eq_submatrix_homologyMat]
  exact (sympRep g).2

/-- Every element of `GenusTwoMCG` acts on `ℤ⁴` as an isometry of `genusTwoPairing`. -/
theorem genusTwoPairing_homologyMat (g : GenusTwoMCG) (u v : Fin 4 → ℤ) :
    genusTwoPairing (homologyMat g *ᵥ u) (homologyMat g *ᵥ v) = genusTwoPairing u v :=
  genusTwoPairing_mulVec_of_preserves_J (homologyMat_preserves_J g) u v

/-- Every homology matrix `homologyMat g` has determinant `1`. -/
@[simp] theorem homologyMat_det (g : GenusTwoMCG) : (homologyMat g).det = 1 := by
  have hre : homologyMat g = Matrix.reindex sympBasisEquiv sympBasisEquiv (sympRep g) := (rfl)
  rw [hre, det_reindex_self]; exact SymplecticGroup.det_eq_one (sympRep g).2

/-- The hyperelliptic involution `I` acts on `H₁(Σ₂; ℤ)` as `-1`. -/
@[simp] theorem homologyMat_hyperellipticInv : homologyMat hyperellipticInv = -1 := by
  rw [hyperellipticInv_def]
  simp only [homologyMat_mul, homologyMat_pow, homologyMat_tau1, homologyMat_tau2,
    homologyMat_tau3, homologyMat_tau4, homologyMat_tau5]
  exact homologyTauMat_I_eq_neg_one

/-- Explicit `4 × 4` matrix form of `homologyMat hyperellipticInv`. -/
theorem homologyMat_hyperellipticInv_explicit :
    homologyMat hyperellipticInv =
      Matrix.of ![![-1, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]] := by
  rw [homologyMat_hyperellipticInv]; decide

/-- The symplectic group image `sympRep hyperellipticInv` has underlying matrix `-1`. -/
@[simp] theorem coe_sympRep_hyperellipticInv :
    (sympRep hyperellipticInv : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) = -1 := by
  rw [coe_sympRep_eq_submatrix_homologyMat, homologyMat_hyperellipticInv]
  exact toSympMatrixRingEquiv.map_neg_one

/-- Explicit `4 × 4` homology matrix for the order-6 periodic element `ζ = τ₁ τ₂ τ₃ τ₄ τ₅`. -/
theorem homologyMat_zeta :
    homologyMat zeta =
      Matrix.of ![![0, -1, 0, 0], ![1, 0, 0, -1], ![0, 0, 0, -1], ![0, -1, 1, 0]] := by
  rw [zeta_def]
  simp only [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyMat_tau3,
    homologyMat_tau4, homologyMat_tau5]; decide

/-- Explicit `4 × 4` homology matrix for the order-6 periodic element `φ₄ = τ₁ τ₂ τ₄⁻¹ τ₅⁻¹`. -/
theorem homologyMat_phi4 :
    homologyMat phi4 =
      Matrix.of ![![0, -1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 1]] := by
  let m4 : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 1], ![0, 0, 0, 1]]
  let m5 : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, -1, 1]]
  have h4 : homologyMat tau4⁻¹ = m4 := by
    rw [← mul_one (homologyMat tau4⁻¹), ← (by rw [homologyMat_tau4]; decide :
      homologyMat tau4 * m4 = 1), ← Matrix.mul_assoc, homologyMat_inv_mul, one_mul]
  have h5 : homologyMat tau5⁻¹ = m5 := by
    rw [← mul_one (homologyMat tau5⁻¹), ← (by rw [homologyMat_tau5]; decide :
      homologyMat tau5 * m5 = 1), ← Matrix.mul_assoc, homologyMat_inv_mul, one_mul]
  rw [phi4_def]; simp only [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, h4, h5]; decide

/-- Explicit `4 × 4` homology matrix for the order-8 periodic element `ε = τ₁² τ₂ τ₃ τ₄`. -/
theorem homologyMat_eps :
    homologyMat eps =
      Matrix.of ![![-1, -1, -1, 1], ![1, 0, 1, -1], ![0, 0, 1, -1], ![0, -1, 1, 0]] := by
  rw [eps_def]
  simp only [homologyMat_mul, homologyMat_pow, homologyMat_tau1, homologyMat_tau2,
    homologyMat_tau3, homologyMat_tau4]; decide

/-- Explicit `4 × 4` homology matrix for the order-10 periodic element `η = τ₁ τ₂ τ₃ τ₄`. -/
theorem homologyMat_eta :
    homologyMat eta =
      Matrix.of ![![0, -1, 0, 0], ![1, 0, 1, -1], ![0, 0, 1, -1], ![0, -1, 1, 0]] := by
  rw [eta_def]
  simp only [homologyMat_mul, homologyMat_tau1, homologyMat_tau2, homologyMat_tau3,
    homologyMat_tau4]; decide

/-- The separating Dehn twist `σ = (τ₁ τ₂)⁶` acts trivially on `H₁(Σ₂; ℤ)`. -/
@[simp] theorem homologyMat_sepTwist : homologyMat sepTwist = 1 := by
  rw [sepTwist_def, homologyMat_pow, homologyMat_mul, homologyMat_tau1, homologyMat_tau2]; decide

/-- The separating Dehn twist `σ = (τ₁ τ₂)⁶` lies in the Torelli kernel of `sympRep`. -/
@[simp] theorem sympRep_sepTwist : sympRep sepTwist = 1 := by
  apply Subtype.ext
  rw [coe_sympRep_eq_submatrix_homologyMat, homologyMat_sepTwist, OneMemClass.coe_one]
  exact toSympMatrixRingEquiv.map_one

/-- The separating Dehn twist `σ = (τ₁ τ₂)⁶` lies in the Torelli kernel of `sympRepReal`. -/
@[simp] theorem sympRepReal_sepTwist : sympRepReal sepTwist = 1 := by
  rw [sympRepReal_def, MonoidHom.comp_apply, sympRep_sepTwist, map_one]

/-! ### Palindromic Characteristic Polynomial of Symplectic Matrices -/

/-- Every symplectic matrix `A ∈ Matrix.symplecticGroup l R` satisfies
`Matrix.charpoly A = Matrix.charpolyRev A`. -/
theorem symplecticGroup_charpoly_eq_charpolyRev {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] (A : Matrix.symplecticGroup l R) :
    Matrix.charpoly (A : Matrix (l ⊕ l) (l ⊕ l) R) =
      Matrix.charpolyRev (A : Matrix (l ⊕ l) (l ⊕ l) R) := by
  let M : Matrix (l ⊕ l) (l ⊕ l) R := A
  have hdet : M.det = 1 := SymplecticGroup.det_eq_one A.2
  have hunit : IsUnit M := (isUnit_iff_isUnit_det M).mpr (by simp [hdet])
  have hinv_cp : M⁻¹.charpoly = M.charpoly := by
    rw [SymplecticGroup.inv_eq_symplectic_inv M A.2,
      Matrix.charpoly_mul_comm (-Matrix.J l R * Mᵀ) (Matrix.J l R), ← Matrix.mul_assoc,
      mul_neg, Matrix.J_squared, neg_neg, one_mul, Matrix.charpoly_transpose]
  have hcard : (-1 : R[X]) ^ Fintype.card (l ⊕ l) = 1 := by
    rw [Fintype.card_sum, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hrev := Matrix.charpoly_inv M hunit
  rw [hinv_cp, hdet, Ring.inverse_one, map_one, hcard, one_mul, one_mul] at hrev
  exact hrev

/-- Every symplectic matrix has self-reverse characteristic polynomial. -/
theorem symplecticGroup_charpoly_reverse {l R : Type*} [Fintype l] [DecidableEq l]
    [CommRing R] (A : Matrix.symplecticGroup l R) :
    (Matrix.charpoly (A : Matrix (l ⊕ l) (l ⊕ l) R)).reverse =
      Matrix.charpoly (A : Matrix (l ⊕ l) (l ⊕ l) R) := by
  rw [Matrix.reverse_charpoly, ← symplecticGroup_charpoly_eq_charpolyRev A]

/-- Constant term `coeff 0 = 1` of the characteristic polynomial in
`Matrix.symplecticGroup (Fin 2) R`. -/
theorem symplecticGroup_charpoly_coeff_zero {R : Type*} [CommRing R]
    (A : Matrix.symplecticGroup (Fin 2) R) :
    (Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).coeff 0 = 1 := by
  have h := Matrix.det_eq_sign_charpoly_coeff (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) = 4 := by decide
  rw [SymplecticGroup.det_eq_one A.2, hcard] at h; norm_num at h; exact h.symm

/-- Linear-to-cubic coefficient symmetry `coeff 1 = coeff 3` in
`Matrix.symplecticGroup (Fin 2) R`. -/
theorem symplecticGroup_charpoly_coeff_one_eq_three {R : Type*} [CommRing R]
    (A : Matrix.symplecticGroup (Fin 2) R) :
    (Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).coeff 1 =
      (Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).coeff 3 := by
  let M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R := A
  have hcard : Fintype.card (Fin 2 ⊕ Fin 2) - 1 = 3 := by decide
  have htr : M.trace = -M.charpoly.coeff 3 := by
    simpa only [hcard] using Matrix.trace_eq_neg_charpoly_coeff M
  calc M.charpoly.coeff 1
      = (Matrix.charpolyRev M).coeff 1 := by rw [← symplecticGroup_charpoly_eq_charpolyRev A]
    _ = -M.trace := Matrix.coeff_charpolyRev_eq_neg_trace M
    _ = M.charpoly.coeff 3 := by rw [htr, neg_neg]

/-- Degree `4` of the characteristic polynomial in `Matrix.symplecticGroup (Fin 2) R` over a
nontrivial commutative ring. -/
theorem symplecticGroup_charpoly_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    (A : Matrix.symplecticGroup (Fin 2) R) :
    (Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).natDegree = 4 := by
  rw [Matrix.charpoly_natDegree_eq_dim]; decide

/-- Palindromic expansion `X⁴ + c₃ X³ + c₂ X² + c₃ X + 1` of the characteristic polynomial for
every `A : Matrix.symplecticGroup (Fin 2) R` over any commutative ring `R`. -/
theorem symplecticGroup_charpoly_palindromic {R : Type*} [CommRing R]
    (A : Matrix.symplecticGroup (Fin 2) R) :
    Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) =
      X ^ 4 +
        C ((Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).coeff 3) * X ^ 3 +
        C ((Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).coeff 2) * X ^ 2 +
        C ((Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)).coeff 3) * X + 1 := by
  nontriviality R
  let p := Matrix.charpoly (A : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R)
  have hdeg : p.natDegree = 4 := symplecticGroup_charpoly_natDegree A
  have hc4 : p.coeff 4 = 1 := by
    rw [← hdeg, ← Polynomial.leadingCoeff]; exact Matrix.charpoly_monic _
  ext k; rcases k with _ | _ | _ | _ | _ | m
  · simp [symplecticGroup_charpoly_coeff_zero A]
  · simp [symplecticGroup_charpoly_coeff_one_eq_three A, Polynomial.coeff_one]
  · simp [Polynomial.coeff_one]
  · simp [Polynomial.coeff_one]
  · simp [p, hc4, Polynomial.coeff_one]
  · change p.coeff (m + 5) = _
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp [Polynomial.coeff_X_pow, Polynomial.coeff_one]

/-- Characteristic-polynomial invariance between `homologyMat g` and `sympRep g`. -/
theorem homologyMat_charpoly_eq_sympRep (g : GenusTwoMCG) :
    (homologyMat g).charpoly =
      Matrix.charpoly (sympRep g : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℤ) := by
  have hre : homologyMat g = Matrix.reindex sympBasisEquiv sympBasisEquiv (sympRep g) := (rfl)
  rw [hre, Matrix.charpoly_reindex]

/-- Palindromic characteristic polynomial `X⁴ + i₁(g) X³ + i₂(g) X² + i₁(g) X + 1` of
`homologyMat g` for every `g : GenusTwoMCG`. -/
theorem homologyMat_charpoly_palindromic (g : GenusTwoMCG) :
    (homologyMat g).charpoly =
      X ^ 4 + C ((homologyMat g).charpoly.coeff 3) * X ^ 3 +
        C ((homologyMat g).charpoly.coeff 2) * X ^ 2 +
        C ((homologyMat g).charpoly.coeff 3) * X + 1 := by
  rw [homologyMat_charpoly_eq_sympRep]
  exact symplecticGroup_charpoly_palindromic (sympRep g)

/-- Closed-form characteristic polynomial of `homologyMat g` in terms of `(homologyMat g).trace`
and `(1 - homologyMat g).det`. -/
theorem homologyMat_charpoly_eq (g : GenusTwoMCG) :
    (homologyMat g).charpoly =
      X ^ 4 + C (-(homologyMat g).trace) * X ^ 3 +
        C ((1 - homologyMat g).det - 2 + 2 * (homologyMat g).trace) * X ^ 2 +
        C (-(homologyMat g).trace) * X + 1 := by
  let M := homologyMat g
  have hp := homologyMat_charpoly_palindromic g
  have hc3 : M.charpoly.coeff 3 = -M.trace := by
    have htr := Matrix.trace_eq_neg_charpoly_coeff M
    have hcard : Fintype.card (Fin 4) - 1 = 3 := by decide
    rw [hcard] at htr; linarith
  have heval : M.charpoly.eval 1 = (1 - M).det := by
    simpa only [Matrix.scalar_apply, diagonal_one] using Matrix.eval_charpoly M 1
  have heval' : M.charpoly.eval 1 = 2 + 2 * M.charpoly.coeff 3 + M.charpoly.coeff 2 := by
    conv_lhs => rw [hp]
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]; ring
  have hc2 : M.charpoly.coeff 2 = (1 - M).det - 2 + 2 * M.trace := by linarith
  rw [hp, hc3, hc2]

/-! ### Section 4.2: Jones `5 × 5` Hecke Representation and Source Counterexample -/

/-- Exact `5 × 5` matrices printed for `τ₁, …, τ₅` over a commutative ring `R`. -/
def printedJonesMat {R : Type*} [CommRing R] (q : R) : Fin 5 → Matrix (Fin 5) (Fin 5) R
  | 0 => Matrix.of ![![-1, 0, 0, 0, q], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0], ![0, 0, 1, -1, 0],
      ![0, 0, 0, 0, q]]
  | 1 => Matrix.of ![![-1, 0, 0, 0, q], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0], ![0, 0, 1, -1, 0],
      ![0, 0, 0, 0, q]]
  | 2 => Matrix.of ![![-1, 0, 0, q, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, q, 0], ![0, 0, 1, -1, 0],
      ![0, 0, 1, 0, -1]]
  | 3 => Matrix.of ![![q, 0, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, -1, 0, q], ![1, 0, 0, -1, 0],
      ![0, 0, 0, 0, q]]
  | 4 => Matrix.of ![![-1, q, 0, 0, 0], ![0, q, 0, 0, 0], ![0, 0, q, 0, 0], ![0, 0, 1, -1, 0],
      ![0, 0, 1, 0, -1]]

/-- Formula for `printedJonesMat q 0`. -/
theorem printedJonesMat_zero {R : Type*} [CommRing R] (q : R) :
    printedJonesMat q 0 = Matrix.of ![![-1, 0, 0, 0, q], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 0, 0, q]] := (rfl)
/-- Formula for `printedJonesMat q 1`. -/
theorem printedJonesMat_one {R : Type*} [CommRing R] (q : R) :
    printedJonesMat q 1 = Matrix.of ![![-1, 0, 0, 0, q], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 0, 0, q]] := (rfl)
/-- Formula for `printedJonesMat q 2`. -/
theorem printedJonesMat_two {R : Type*} [CommRing R] (q : R) :
    printedJonesMat q 2 = Matrix.of ![![-1, 0, 0, q, 0], ![0, -1, 1, 0, 0], ![0, 0, 0, q, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 1, 0, -1]] := (rfl)
/-- Formula for `printedJonesMat q 3`. -/
theorem printedJonesMat_three {R : Type*} [CommRing R] (q : R) :
    printedJonesMat q 3 = Matrix.of ![![q, 0, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, -1, 0, q],
      ![1, 0, 0, -1, 0], ![0, 0, 0, 0, q]] := (rfl)
/-- Formula for `printedJonesMat q 4`. -/
theorem printedJonesMat_four {R : Type*} [CommRing R] (q : R) :
    printedJonesMat q 4 = Matrix.of ![![-1, q, 0, 0, 0], ![0, q, 0, 0, 0], ![0, 0, q, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 1, 0, -1]] := (rfl)

/-- The printed `τ₂` matrix duplicates the printed `τ₁` matrix for every `q`. -/
theorem printedJonesMat_one_eq_zero {R : Type*} [CommRing R] (q : R) :
    printedJonesMat q 1 = printedJonesMat q 0 := (rfl)

/-- Counterexample witness at `q = 2` showing that `printedJonesMat` duplicates `τ₁ = τ₂`, fails
the quadratic Hecke relation on `τ₃`, violates `[τ₁, τ₃] = 1`, and violates the braid relation. -/
theorem printedJonesMat_erratum :
    printedJonesMat (2 : ℤ) 1 = printedJonesMat (2 : ℤ) 0 ∧
      (printedJonesMat (2 : ℤ) 2 - (2 : ℤ) • 1) * (printedJonesMat (2 : ℤ) 2 + 1) ≠ 0 ∧
      printedJonesMat (2 : ℤ) 0 * printedJonesMat (2 : ℤ) 2 ≠
        printedJonesMat (2 : ℤ) 2 * printedJonesMat (2 : ℤ) 0 ∧
      printedJonesMat (2 : ℤ) 1 * printedJonesMat (2 : ℤ) 2 * printedJonesMat (2 : ℤ) 1 ≠
        printedJonesMat (2 : ℤ) 2 * printedJonesMat (2 : ℤ) 1 * printedJonesMat (2 : ℤ) 2 := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

/-- Repaired `5 × 5` Young-diagram `(3, 3)` Iwahori–Hecke representation matrices `T₁, …, T₅`
of `B₆` over any commutative ring `R`. -/
def jonesHeckeMat {R : Type*} [CommRing R] (q : R) : Fin 5 → Matrix (Fin 5) (Fin 5) R
  | 0 => Matrix.of ![![-1, 0, 0, 0, q], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0], ![0, 0, 1, -1, 0],
      ![0, 0, 0, 0, q]]
  | 1 => Matrix.of ![![q, 0, 0, 0, 0], ![0, q, 0, 0, 0], ![0, q, -1, 0, 0], ![1, 0, 0, -1, 0],
      ![1, 0, 0, 0, -1]]
  | 2 => Matrix.of ![![-1, 0, 0, q, 0], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0], ![0, 0, 0, q, 0],
      ![0, 0, 1, 0, -1]]
  | 3 => Matrix.of ![![q, 0, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, -1, 0, q], ![1, 0, 0, -1, 0],
      ![0, 0, 0, 0, q]]
  | 4 => Matrix.of ![![-1, q, 0, 0, 0], ![0, q, 0, 0, 0], ![0, 0, q, 0, 0], ![0, 0, 1, -1, 0],
      ![0, 0, 1, 0, -1]]

/-- Formula for `jonesHeckeMat q 0` (`T₁`). -/
theorem jonesHeckeMat_zero {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 = Matrix.of ![![-1, 0, 0, 0, q], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 0, 0, q]] := (rfl)
/-- Formula for `jonesHeckeMat q 1` (`T₂`). -/
theorem jonesHeckeMat_one {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 1 = Matrix.of ![![q, 0, 0, 0, 0], ![0, q, 0, 0, 0], ![0, q, -1, 0, 0],
      ![1, 0, 0, -1, 0], ![1, 0, 0, 0, -1]] := (rfl)
/-- Formula for `jonesHeckeMat q 2` (`T₃`). -/
theorem jonesHeckeMat_two {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 2 = Matrix.of ![![-1, 0, 0, q, 0], ![0, -1, 1, 0, 0], ![0, 0, q, 0, 0],
      ![0, 0, 0, q, 0], ![0, 0, 1, 0, -1]] := (rfl)
/-- Formula for `jonesHeckeMat q 3` (`T₄`). -/
theorem jonesHeckeMat_three {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 3 = Matrix.of ![![q, 0, 0, 0, 0], ![1, -1, 0, 0, 0], ![0, 0, -1, 0, q],
      ![1, 0, 0, -1, 0], ![0, 0, 0, 0, q]] := (rfl)
/-- Formula for `jonesHeckeMat q 4` (`T₅`). -/
theorem jonesHeckeMat_four {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 4 = Matrix.of ![![-1, q, 0, 0, 0], ![0, q, 0, 0, 0], ![0, 0, q, 0, 0],
      ![0, 0, 1, -1, 0], ![0, 0, 1, 0, -1]] := (rfl)

/-- `jonesHeckeMat` agrees with `printedJonesMat` on generators `0`, `3`, and `4`. -/
theorem jonesHeckeMat_eq_printed_zero_three_four {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 = printedJonesMat q 0 ∧
      jonesHeckeMat q 3 = printedJonesMat q 3 ∧
      jonesHeckeMat q 4 = printedJonesMat q 4 := ⟨rfl, rfl, rfl⟩

/-- Iwahori–Hecke quadratic relation `T_i² = (q - 1) T_i + q I₅` for every generator. -/
theorem jonesHeckeMat_sq {R : Type*} [CommRing R] (q : R) (i : Fin 5) :
    jonesHeckeMat q i ^ 2 = (q - 1) • jonesHeckeMat q i + q • 1 := by
  revert i; refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals refine mat5_sq_hecke _ q (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

/-- Factored Hecke quadratic relation `(T_i - q I₅)(T_i + I₅) = 0`. -/
theorem jonesHeckeMat_hecke_quad {R : Type*} [CommRing R] (q : R) (i : Fin 5) :
    (jonesHeckeMat q i - q • 1) * (jonesHeckeMat q i + 1) = 0 := by
  rw [sub_mul, mul_add, mul_add, mul_one, ← sq, jonesHeckeMat_sq, smul_mul_assoc, one_mul,
    mul_one, sub_smul, one_smul]; abel

private theorem jonesHeckeMat_comm_pair {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 * jonesHeckeMat q 2 = jonesHeckeMat q 2 * jonesHeckeMat q 0 ∧
      jonesHeckeMat q 0 * jonesHeckeMat q 3 = jonesHeckeMat q 3 * jonesHeckeMat q 0 ∧
      jonesHeckeMat q 0 * jonesHeckeMat q 4 = jonesHeckeMat q 4 * jonesHeckeMat q 0 ∧
      jonesHeckeMat q 1 * jonesHeckeMat q 3 = jonesHeckeMat q 3 * jonesHeckeMat q 1 ∧
      jonesHeckeMat q 1 * jonesHeckeMat q 4 = jonesHeckeMat q 4 * jonesHeckeMat q 1 ∧
      jonesHeckeMat q 2 * jonesHeckeMat q 4 = jonesHeckeMat q 4 * jonesHeckeMat q 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals refine mat5_comm_of _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

/-- Distant commutation `T_i T_j = T_j T_i` (`|i - j| ≥ 2`) for `jonesHeckeMat`. -/
theorem jonesHeckeMat_comm {R : Type*} [CommRing R] (q : R) {i j : Fin 5}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    jonesHeckeMat q i * jonesHeckeMat q j = jonesHeckeMat q j * jonesHeckeMat q i := by
  obtain ⟨h02, h03, h04, h13, h14, h24⟩ := jonesHeckeMat_comm_pair q
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert h; decide) | exact h02 | exact h03 | exact h04 | exact h13 |
      exact h14 | exact h24 | exact h02.symm | exact h03.symm | exact h04.symm |
      exact h13.symm | exact h14.symm | exact h24.symm

private theorem jonesHeckeMat_mul_01 {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 * jonesHeckeMat q 1 =
      Matrix.of ![![0, 0, 0, 0, -q], ![0, 0, -1, 0, 0], ![0, q ^ 2, -q, 0, 0],
        ![-1, q, -1, 1, 0], ![q, 0, 0, 0, -q]] := by
  refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

private theorem jonesHeckeMat_mul_10 {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 1 * jonesHeckeMat q 0 =
      Matrix.of ![![-q, 0, 0, 0, q ^ 2], ![0, -q, q, 0, 0], ![0, -q, 0, 0, 0],
        ![-1, 0, -1, 1, q], ![-1, 0, 0, 0, 0]] := by
  refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

private theorem jonesHeckeMat_mul_34 {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 3 * jonesHeckeMat q 4 =
      Matrix.of ![![-q, q ^ 2, 0, 0, 0], ![-1, 0, 0, 0, 0], ![0, 0, 0, 0, -q],
        ![-1, q, -1, 1, 0], ![0, 0, q, 0, -q]] := by
  refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

private theorem jonesHeckeMat_mul_43 {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 4 * jonesHeckeMat q 3 =
      Matrix.of ![![0, -q, 0, 0, 0], ![q, -q, 0, 0, 0], ![0, 0, -q, 0, q ^ 2],
        ![-1, 0, -1, 1, q], ![0, 0, -1, 0, 0]] := by
  refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

private theorem jonesHeckeMat_braid_pair {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 0 =
        jonesHeckeMat q 1 * jonesHeckeMat q 0 * jonesHeckeMat q 1 ∧
      jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 1 =
        jonesHeckeMat q 2 * jonesHeckeMat q 1 * jonesHeckeMat q 2 ∧
      jonesHeckeMat q 2 * jonesHeckeMat q 3 * jonesHeckeMat q 2 =
        jonesHeckeMat q 3 * jonesHeckeMat q 2 * jonesHeckeMat q 3 ∧
      jonesHeckeMat q 3 * jonesHeckeMat q 4 * jonesHeckeMat q 3 =
        jonesHeckeMat q 4 * jonesHeckeMat q 3 * jonesHeckeMat q 4 := by
  refine ⟨Matrix.ext (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩),
    Matrix.ext (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩),
    Matrix.ext (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩),
    Matrix.ext (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals simp only [jonesHeckeMat, Matrix.mul_apply, Fin.sum_univ_five, of_apply]
  all_goals dsimp
  all_goals ring

/-- Adjacent braid relation `T_i T_j T_i = T_j T_i T_j` (`|i - j| = 1`) for `jonesHeckeMat`. -/
theorem jonesHeckeMat_braid {R : Type*} [CommRing R] (q : R) {i j : Fin 5}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    jonesHeckeMat q i * jonesHeckeMat q j * jonesHeckeMat q i =
      jonesHeckeMat q j * jonesHeckeMat q i * jonesHeckeMat q j := by
  obtain ⟨h01, h12, h23, h34⟩ := jonesHeckeMat_braid_pair q
  fin_cases i <;> fin_cases j <;>
    first | (exfalso; revert h; decide) | exact h01 | exact h01.symm | exact h12 |
      exact h12.symm | exact h23 | exact h23.symm | exact h34 | exact h34.symm

private theorem jonesHeckeMat_zeta {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 3 *
      jonesHeckeMat q 4 =
      Matrix.of ![![0, 0, q ^ 2, 0, 0], ![0, 0, 0, 0, q ^ 2], ![q ^ 2, 0, 0, 0, 0],
        ![0, q ^ 2, 0, 0, 0], ![0, 0, 0, q ^ 2, 0]] := by
  have h234 : jonesHeckeMat q 2 * (jonesHeckeMat q 3 * jonesHeckeMat q 4) =
      Matrix.of ![![0, 0, -q, q, 0], ![1, 0, 0, 0, -q], ![0, 0, 0, 0, -q ^ 2],
        ![-q, q ^ 2, -q, q, 0], ![0, 0, -q, 0, 0]] := by
    rw [jonesHeckeMat_mul_34, jonesHeckeMat_two]
    refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
    all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp
    all_goals ring
  calc jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 3 *
          jonesHeckeMat q 4
      = (jonesHeckeMat q 0 * jonesHeckeMat q 1) *
          (jonesHeckeMat q 2 * (jonesHeckeMat q 3 * jonesHeckeMat q 4)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [jonesHeckeMat_mul_01, h234]
        refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
        all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals dsimp
        all_goals ring

private theorem jonesHeckeMat_zetaRev {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 4 * jonesHeckeMat q 3 * jonesHeckeMat q 2 * jonesHeckeMat q 1 *
      jonesHeckeMat q 0 =
      Matrix.of ![![0, 0, q ^ 2, 0, 0], ![0, 0, 0, q ^ 2, 0], ![q ^ 2, 0, 0, 0, 0],
        ![0, 0, 0, 0, q ^ 2], ![0, q ^ 2, 0, 0, 0]] := by
  have h210 : jonesHeckeMat q 2 * (jonesHeckeMat q 1 * jonesHeckeMat q 0) =
      Matrix.of ![![0, 0, -q, q, 0], ![0, 0, -q, 0, 0], ![0, -q ^ 2, 0, 0, 0],
        ![-q, 0, -q, q, q ^ 2], ![1, -q, 0, 0, 0]] := by
    rw [jonesHeckeMat_mul_10, jonesHeckeMat_two]
    refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
    all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp
    all_goals ring
  calc jonesHeckeMat q 4 * jonesHeckeMat q 3 * jonesHeckeMat q 2 * jonesHeckeMat q 1 *
          jonesHeckeMat q 0
      = (jonesHeckeMat q 4 * jonesHeckeMat q 3) *
          (jonesHeckeMat q 2 * (jonesHeckeMat q 1 * jonesHeckeMat q 0)) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [jonesHeckeMat_mul_43, h210]
        refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
        all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
        all_goals dsimp
        all_goals ring

/-- Hyperelliptic-involution word identity
`T₁ T₂ T₃ T₄ T₅² T₄ T₃ T₂ T₁ = q⁴ I₅` for `jonesHeckeMat`. -/
theorem jonesHeckeMat_I {R : Type*} [CommRing R] (q : R) :
    jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 3 *
      jonesHeckeMat q 4 ^ 2 * jonesHeckeMat q 3 * jonesHeckeMat q 2 * jonesHeckeMat q 1 *
      jonesHeckeMat q 0 = q ^ 4 • 1 := by
  have hsplit :
      jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 3 *
        jonesHeckeMat q 4 ^ 2 * jonesHeckeMat q 3 * jonesHeckeMat q 2 * jonesHeckeMat q 1 *
        jonesHeckeMat q 0 =
      (jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 3 *
        jonesHeckeMat q 4) *
      (jonesHeckeMat q 4 * jonesHeckeMat q 3 * jonesHeckeMat q 2 * jonesHeckeMat q 1 *
        jonesHeckeMat q 0) := by rw [sq]; simp only [Matrix.mul_assoc]
  rw [hsplit, jonesHeckeMat_zeta, jonesHeckeMat_zetaRev]
  refine mat5_mul_eq_smul_one _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

/-- Sixth-power identity `(T₁ T₂ T₃ T₄ T₅)⁶ = q¹² I₅` for `jonesHeckeMat`. -/
theorem jonesHeckeMat_zeta_pow_six {R : Type*} [CommRing R] (q : R) :
    (jonesHeckeMat q 0 * jonesHeckeMat q 1 * jonesHeckeMat q 2 * jonesHeckeMat q 3 *
      jonesHeckeMat q 4) ^ 6 = q ^ 12 • 1 := by
  rw [jonesHeckeMat_zeta]
  let Z : Matrix (Fin 5) (Fin 5) R :=
    Matrix.of ![![0, 0, q ^ 2, 0, 0], ![0, 0, 0, 0, q ^ 2], ![q ^ 2, 0, 0, 0, 0],
      ![0, q ^ 2, 0, 0, 0], ![0, 0, 0, q ^ 2, 0]]
  have hZ2 : Z ^ 2 =
      Matrix.of ![![q ^ 4, 0, 0, 0, 0], ![0, 0, 0, q ^ 4, 0], ![0, 0, q ^ 4, 0, 0],
        ![0, 0, 0, 0, q ^ 4], ![0, q ^ 4, 0, 0, 0]] := by
    dsimp only [Z]; rw [sq]
    refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
    all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp
    all_goals ring
  have hZ3 : Z ^ 3 =
      Matrix.of ![![0, 0, q ^ 6, 0, 0], ![0, q ^ 6, 0, 0, 0], ![q ^ 6, 0, 0, 0, 0],
        ![0, 0, 0, q ^ 6, 0], ![0, 0, 0, 0, q ^ 6]] := by
    rw [pow_succ Z 2, hZ2]; dsimp only [Z]
    refine mat5_mul_eq _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
    all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals dsimp
    all_goals ring
  rw [show (6 : ℕ) = 3 + 3 from rfl, pow_add, hZ3]
  refine mat5_mul_eq_smul_one _ _ _ (forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩)
  all_goals refine forall_fin5 ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp
  all_goals ring

/-! ### Normalized Jones Representation of `GenusTwoMCG` and Torelli Non-Triviality -/

/-- Normalized invertible `5 × 5` Jones generator `t⁻² T_i(t⁵)` over any commutative ring `R`
and unit `t : Rˣ`. -/
def jonesGenUnit {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 5) :
    (Matrix (Fin 5) (Fin 5) R)ˣ where
  val := ((↑t⁻¹ : R) ^ 2) • jonesHeckeMat ((t : R) ^ 5) i
  inv := ((↑t⁻¹ : R) ^ 3) • (jonesHeckeMat ((t : R) ^ 5) i - (((t : R) ^ 5) - 1) • 1)
  val_inv := by
    rw [smul_mul_smul, mul_sub, ← sq, jonesHeckeMat_sq, mul_smul_comm, mul_one,
      add_sub_cancel_left, smul_smul, show (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 3 * (t : R) ^ 5 =
        ((↑t⁻¹ : R) * (t : R)) ^ 5 by ring, Units.inv_mul, one_pow, one_smul]
  inv_val := by
    rw [smul_mul_smul, sub_mul, ← sq, jonesHeckeMat_sq, smul_mul_assoc, one_mul,
      add_sub_cancel_left, smul_smul, show (↑t⁻¹ : R) ^ 3 * (↑t⁻¹ : R) ^ 2 * (t : R) ^ 5 =
        ((↑t⁻¹ : R) * (t : R)) ^ 5 by ring, Units.inv_mul, one_pow, one_smul]

/-- Underlying matrix of `jonesGenUnit t i`. -/
@[simp] theorem val_jonesGenUnit {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 5) :
    (jonesGenUnit t i : Matrix (Fin 5) (Fin 5) R) =
      ((↑t⁻¹ : R) ^ 2) • jonesHeckeMat ((t : R) ^ 5) i := (rfl)

/-- Underlying inverse matrix of `jonesGenUnit t i`. -/
theorem val_inv_jonesGenUnit {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 5) :
    (↑(jonesGenUnit t i)⁻¹ : Matrix (Fin 5) (Fin 5) R) =
      ((↑t⁻¹ : R) ^ 3) • (jonesHeckeMat ((t : R) ^ 5) i - (((t : R) ^ 5) - 1) • 1) := (rfl)

/-- Distant commutation for `jonesGenUnit`. -/
theorem jonesGenUnit_comm {R : Type*} [CommRing R] (t : Rˣ) {i j : Fin 5}
    (h : (i : ℕ) + 2 ≤ j ∨ (j : ℕ) + 2 ≤ i) :
    jonesGenUnit t i * jonesGenUnit t j = jonesGenUnit t j * jonesGenUnit t i :=
  Units.ext (by simp only [Units.val_mul, val_jonesGenUnit, smul_mul_smul, jonesHeckeMat_comm _ h])

/-- Adjacent braid relation for `jonesGenUnit`. -/
theorem jonesGenUnit_braid {R : Type*} [CommRing R] (t : Rˣ) {i j : Fin 5}
    (h : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) :
    jonesGenUnit t i * jonesGenUnit t j * jonesGenUnit t i =
      jonesGenUnit t j * jonesGenUnit t i * jonesGenUnit t j :=
  Units.ext
    (by simp only [Units.val_mul, val_jonesGenUnit, smul_mul_smul, jonesHeckeMat_braid _ h])

/-- Hyperelliptic-involution word equals `1` in `(Matrix (Fin 5) (Fin 5) R)ˣ`. -/
theorem jonesGenUnit_I_eq_one {R : Type*} [CommRing R] (t : Rˣ) :
    jonesGenUnit t 0 * jonesGenUnit t 1 * jonesGenUnit t 2 * jonesGenUnit t 3 *
      jonesGenUnit t 4 ^ 2 * jonesGenUnit t 3 * jonesGenUnit t 2 * jonesGenUnit t 1 *
      jonesGenUnit t 0 = 1 := by
  apply Units.ext
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_one, val_jonesGenUnit,
    smul_pow, smul_mul_smul]
  rw [jonesHeckeMat_I, smul_smul, show (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2 *
      (↑t⁻¹ : R) ^ 2 * ((↑t⁻¹ : R) ^ 2) ^ 2 * (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2 *
      (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2 * ((t : R) ^ 5) ^ 4 =
      ((↑t⁻¹ : R) * (t : R)) ^ 20 by ring, Units.inv_mul, one_pow, one_smul]

/-- Sixth-power relation `(jonesGenUnit t 0 * ⋯ * jonesGenUnit t 4) ^ 6 = 1`. -/
theorem jonesGenUnit_zeta_pow_six {R : Type*} [CommRing R] (t : Rˣ) :
    (jonesGenUnit t 0 * jonesGenUnit t 1 * jonesGenUnit t 2 * jonesGenUnit t 3 *
      jonesGenUnit t 4) ^ 6 = 1 := by
  apply Units.ext
  simp only [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one, val_jonesGenUnit,
    smul_mul_smul, smul_pow]
  rw [jonesHeckeMat_zeta_pow_six, smul_smul, show ((↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2 *
      (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2 * (↑t⁻¹ : R) ^ 2) ^ 6 * ((t : R) ^ 5) ^ 12 =
      ((↑t⁻¹ : R) * (t : R)) ^ 60 by ring, Units.inv_mul, one_pow, one_smul]

/-- Normalized `5 × 5` Jones representation
`GenusTwoMCG →* (Matrix (Fin 5) (Fin 5) R)ˣ` parameterized by `t : Rˣ` (`q = t⁵`). -/
def jonesRep {R : Type*} [CommRing R] (t : Rˣ) :
    GenusTwoMCG →* (Matrix (Fin 5) (Fin 5) R)ˣ :=
  GenusTwoMCG.lift (jonesGenUnit t) (jonesGenUnit_comm t) (jonesGenUnit_braid t)
    (fun j ↦ by rw [jonesGenUnit_I_eq_one t, one_mul, mul_one])
    (by rw [jonesGenUnit_I_eq_one t, one_pow]) (jonesGenUnit_zeta_pow_six t)

/-- Defining formula for `jonesRep`. -/
theorem jonesRep_def {R : Type*} [CommRing R] (t : Rˣ) :
    jonesRep t =
      GenusTwoMCG.lift (jonesGenUnit t) (jonesGenUnit_comm t) (jonesGenUnit_braid t)
        (fun j ↦ by rw [jonesGenUnit_I_eq_one t, one_mul, mul_one])
        (by rw [jonesGenUnit_I_eq_one t, one_pow]) (jonesGenUnit_zeta_pow_six t) := (rfl)

/-- `jonesRep t` maps each Dehn twist `tau i` to `jonesGenUnit t i`. -/
@[simp] theorem jonesRep_tau {R : Type*} [CommRing R] (t : Rˣ) (i : Fin 5) :
    jonesRep t (tau i) = jonesGenUnit t i := by rw [jonesRep_def, GenusTwoMCG.lift_tau]

/-- The hyperelliptic involution lies in the kernel of `jonesRep t`. -/
@[simp] theorem jonesRep_hyperellipticInv {R : Type*} [CommRing R] (t : Rˣ) :
    jonesRep t hyperellipticInv = 1 := by
  rw [hyperellipticInv_def, tau1_def, tau2_def, tau3_def, tau4_def, tau5_def]
  simp only [map_mul, map_pow, jonesRep_tau]; exact jonesGenUnit_I_eq_one t

/-- Diagonal `(3, 3)` matrix entry `(t⁻¹)²⁴` of `jonesRep t sepTwist` over any commutative ring
`R` and unit `t : Rˣ`. -/
theorem jonesRep_sepTwist_entry {R : Type*} [CommRing R] (t : Rˣ) :
    ((jonesRep t sepTwist : (Matrix (Fin 5) (Fin 5) R)ˣ) : Matrix (Fin 5) (Fin 5) R) 3 3 =
      (↑t⁻¹ : R) ^ 24 := by
  let e₃ : Fin 5 → R := ![0, 0, 0, 1, 0]
  have h0 : jonesHeckeMat ((t : R) ^ 5) 0 *ᵥ e₃ = (-1 : R) • e₃ := by
    ext i; fin_cases i <;> simp [e₃, jonesHeckeMat_zero, mulVec, dotProduct, Fin.sum_univ_five]
  have h1 : jonesHeckeMat ((t : R) ^ 5) 1 *ᵥ e₃ = (-1 : R) • e₃ := by
    ext i; fin_cases i <;> simp [e₃, jonesHeckeMat_one, mulVec, dotProduct, Fin.sum_univ_five]
  let B : Matrix (Fin 5) (Fin 5) R := (jonesGenUnit t 0 * jonesGenUnit t 1 : _)
  have hB : B *ᵥ e₃ = ((↑t⁻¹ : R) ^ 4) • e₃ := by
    change (((↑t⁻¹ : R) ^ 2 • jonesHeckeMat ((t : R) ^ 5) 0) *
      ((↑t⁻¹ : R) ^ 2 • jonesHeckeMat ((t : R) ^ 5) 1)) *ᵥ e₃ = _
    rw [smul_mul_smul, smul_mulVec, ← mulVec_mulVec, h1, mulVec_smul, h0, smul_smul, smul_smul]
    congr 1; ring
  have hBpow : ∀ n : ℕ, (B ^ n) *ᵥ e₃ = (((↑t⁻¹ : R) ^ 4) ^ n) • e₃ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, hB, smul_smul]; congr 1; ring
  have hsep : ((jonesRep t sepTwist : (Matrix (Fin 5) (Fin 5) R)ˣ) :
      Matrix (Fin 5) (Fin 5) R) = B ^ 6 := by
    rw [sepTwist_def, tau1_def, tau2_def, map_pow, map_mul, jonesRep_tau, jonesRep_tau,
      Units.val_pow_eq_pow_val]
  have hentry : (B ^ 6 *ᵥ e₃) 3 = (B ^ 6) 3 3 := by
    simp [e₃, mulVec, dotProduct, Fin.sum_univ_five]
  rw [hsep, ← hentry, congrFun (hBpow 6) 3]
  simp only [e₃, Pi.smul_apply, smul_eq_mul, vec5_three, mul_one, ← pow_mul]

/-- At `t = 2 ∈ ℚˣ`, `jonesRep t sepTwist` has `(3, 3)` entry `2⁻²⁴` and is nontrivial. -/
theorem jonesRep_sepTwist_ne_one :
    let t : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
    ((jonesRep t sepTwist : (Matrix (Fin 5) (Fin 5) ℚ)ˣ) : Matrix (Fin 5) (Fin 5) ℚ) 3 3 =
        (2 : ℚ)⁻¹ ^ 24 ∧
      jonesRep t sepTwist ≠ 1 := by
  dsimp only
  let t : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  have hentry :
      ((jonesRep t sepTwist : (Matrix (Fin 5) (Fin 5) ℚ)ˣ) : Matrix (Fin 5) (Fin 5) ℚ) 3 3 =
        (2 : ℚ)⁻¹ ^ 24 := by simpa [t] using jonesRep_sepTwist_entry t
  refine ⟨hentry, fun h1 ↦ ?_⟩
  have hval :=
    congrArg (fun u : (Matrix (Fin 5) (Fin 5) ℚ)ˣ ↦ (u : Matrix (Fin 5) (Fin 5) ℚ) 3 3) h1
  rw [hentry, Units.val_one, one_apply_eq] at hval; norm_num at hval

/-- The separating Dehn twist `σ = (τ₁ τ₂)⁶` is nontrivial in `GenusTwoMCG`, even though it acts
trivially on homology (`sympRep sepTwist = 1`). -/
theorem sepTwist_ne_one : sepTwist ≠ 1 :=
  fun h ↦ jonesRep_sepTwist_ne_one.2 (by rw [h, map_one])

/-! ### Section 4.4: Pure `SU(3)` Characteristic Polynomial, Charge Vectors, and BPS Quiver -/

/-- Characteristic polynomial `X⁴ + 2 X³ + 3 X² + 2 X + 1` of the `SU(3)` infinity monodromy
`(τ₃ τ₅ τ₁)² ζ²`. -/
theorem homologyMat_su3_charpoly :
    (homologyMat ((tau3 * tau5 * tau1) ^ 2 * zeta ^ 2)).charpoly =
      X ^ 4 + 2 * X ^ 3 + 3 * X ^ 2 + 2 * X + 1 := by
  have hmat :
      homologyMat ((tau3 * tau5 * tau1) ^ 2 * zeta ^ 2) =
        Matrix.of ![![-1, 2, 2, 1], ![0, 0, -1, 0], ![0, 1, -1, 0], ![-1, 4, -2, 0]] := by
    simp only [homologyMat_mul, homologyMat_pow, homologyMat_tau1, homologyMat_tau3,
      homologyMat_tau5, homologyMat_zeta]; decide
  rw [homologyMat_charpoly_eq, hmat]
  have htr :
      (Matrix.of ![![-1, 2, 2, 1], ![0, 0, -1, 0], ![0, 1, -1, 0],
        ![-1, 4, -2, 0]] : Matrix (Fin 4) (Fin 4) ℤ).trace = -2 := by decide
  have hdet :
      (1 - (Matrix.of ![![-1, 2, 2, 1], ![0, 0, -1, 0], ![0, 1, -1, 0],
        ![-1, 4, -2, 0]] : Matrix (Fin 4) (Fin 4) ℤ)).det = 9 := by decide
  rw [htr, hdet]; norm_num

/-- First pure-`SU(3)` bulk vanishing-cycle homology vector `a = τ₅(δ₄)`. -/
def su3ChargeA : Fin 4 → ℤ := homologyMat tau5 *ᵥ deltaCycle 3
/-- Second pure-`SU(3)` bulk vanishing-cycle homology vector `b = τ₃(δ₂)`. -/
def su3ChargeB : Fin 4 → ℤ := homologyMat tau3 *ᵥ deltaCycle 1
/-- Third pure-`SU(3)` bulk vanishing-cycle homology vector `c = (τ₃ τ₅²)(δ₄)`. -/
def su3ChargeC : Fin 4 → ℤ := homologyMat (tau3 * tau5 ^ 2) *ᵥ deltaCycle 3
/-- Fourth pure-`SU(3)` bulk vanishing-cycle homology vector `d = (τ₁ τ₃²)(δ₂)`. -/
def su3ChargeD : Fin 4 → ℤ := homologyMat (tau1 * tau3 ^ 2) *ᵥ deltaCycle 1

/-- Defining formula for `su3ChargeA`. -/
theorem su3ChargeA_def : su3ChargeA = homologyMat tau5 *ᵥ deltaCycle 3 := (rfl)
/-- Defining formula for `su3ChargeB`. -/
theorem su3ChargeB_def : su3ChargeB = homologyMat tau3 *ᵥ deltaCycle 1 := (rfl)
/-- Defining formula for `su3ChargeC`. -/
theorem su3ChargeC_def : su3ChargeC = homologyMat (tau3 * tau5 ^ 2) *ᵥ deltaCycle 3 := (rfl)
/-- Defining formula for `su3ChargeD`. -/
theorem su3ChargeD_def : su3ChargeD = homologyMat (tau1 * tau3 ^ 2) *ᵥ deltaCycle 1 := (rfl)

/-- Explicit coordinates `su3ChargeA = ![0, 0, 1, 1]` (`δ₄ + δ₅`). -/
theorem su3ChargeA_eq :
    su3ChargeA = ![0, 0, 1, 1] ∧ su3ChargeA = deltaCycle 3 + deltaCycle 4 := by
  rw [su3ChargeA_def, homologyMat_tau5]; exact ⟨by decide, by decide⟩

/-- Explicit coordinates `su3ChargeB = ![-1, 1, 0, -1]` (`δ₂ - δ₁ - δ₅`). -/
theorem su3ChargeB_eq :
    su3ChargeB = ![-1, 1, 0, -1] ∧
      su3ChargeB = deltaCycle 1 - deltaCycle 0 - deltaCycle 4 := by
  rw [su3ChargeB_def, homologyMat_tau3]; exact ⟨by decide, by decide⟩

/-- Explicit coordinates `su3ChargeC = ![1, 0, 1, 3]` (`δ₄ + δ₁ + 3 δ₅`). -/
theorem su3ChargeC_eq :
    su3ChargeC = ![1, 0, 1, 3] ∧
      su3ChargeC = deltaCycle 3 + deltaCycle 0 + (3 : ℤ) • deltaCycle 4 := by
  rw [su3ChargeC_def, homologyMat_mul, homologyMat_pow, homologyMat_tau3, homologyMat_tau5]
  exact ⟨by decide, by decide⟩

/-- Explicit coordinates `su3ChargeD = ![-3, 1, 0, -2]` (`δ₂ - 3 δ₁ - 2 δ₅`). -/
theorem su3ChargeD_eq :
    su3ChargeD = ![-3, 1, 0, -2] ∧
      su3ChargeD = deltaCycle 1 - (3 : ℤ) • deltaCycle 0 - (2 : ℤ) • deltaCycle 4 := by
  rw [su3ChargeD_def, homologyMat_mul, homologyMat_pow, homologyMat_tau1, homologyMat_tau3]
  exact ⟨by decide, by decide⟩

/-- All six symplectic pairings among the pure-`SU(3)` bulk charges `(a, b, c, d)`:
`(a, b) = -1`, `(a, c) = 2`, `(a, d) = -2`, `(b, c) = 0`, `(b, d) = 2`, and `(c, d) = -1`. -/
theorem su3_charge_pairings :
    genusTwoPairing su3ChargeA su3ChargeB = -1 ∧
      genusTwoPairing su3ChargeA su3ChargeC = 2 ∧
      genusTwoPairing su3ChargeA su3ChargeD = -2 ∧
      genusTwoPairing su3ChargeB su3ChargeC = 0 ∧
      genusTwoPairing su3ChargeB su3ChargeD = 2 ∧
      genusTwoPairing su3ChargeC su3ChargeD = -1 := by
  rw [su3ChargeA_eq.1, su3ChargeB_eq.1, su3ChargeC_eq.1, su3ChargeD_eq.1]; decide

/-- Ordered BPS-quiver charge basis `(-a, -b, c, d)` for pure `SU(3)` gauge theory. -/
def su3BpsQuiverBasis : Fin 4 → Fin 4 → ℤ
  | 0 => -su3ChargeA
  | 1 => -su3ChargeB
  | 2 => su3ChargeC
  | 3 => su3ChargeD

/-- Zeroth vector `-su3ChargeA` of `su3BpsQuiverBasis`. -/
@[simp] theorem su3BpsQuiverBasis_zero : su3BpsQuiverBasis 0 = -su3ChargeA := (rfl)
/-- First vector `-su3ChargeB` of `su3BpsQuiverBasis`. -/
@[simp] theorem su3BpsQuiverBasis_one : su3BpsQuiverBasis 1 = -su3ChargeB := (rfl)
/-- Second vector `su3ChargeC` of `su3BpsQuiverBasis`. -/
@[simp] theorem su3BpsQuiverBasis_two : su3BpsQuiverBasis 2 = su3ChargeC := (rfl)
/-- Third vector `su3ChargeD` of `su3BpsQuiverBasis`. -/
@[simp] theorem su3BpsQuiverBasis_three : su3BpsQuiverBasis 3 = su3ChargeD := (rfl)

/-- Pairwise symplectic pairings on the pure-`SU(3)` BPS-quiver basis `(-a, -b, c, d)`. -/
theorem su3_bps_quiver_pairings :
    genusTwoPairing (-su3ChargeA) (-su3ChargeB) = -1 ∧
      genusTwoPairing (-su3ChargeA) su3ChargeC = -2 ∧
      genusTwoPairing (-su3ChargeA) su3ChargeD = 2 ∧
      genusTwoPairing (-su3ChargeB) su3ChargeC = 0 ∧
      genusTwoPairing (-su3ChargeB) su3ChargeD = -2 ∧
      genusTwoPairing su3ChargeC su3ChargeD = -1 := by
  rw [su3ChargeA_eq.1, su3ChargeB_eq.1, su3ChargeC_eq.1, su3ChargeD_eq.1]; decide

/-- Full `4 × 4` skew-symmetric intersection matrix of the pure-`SU(3)` BPS quiver on
`(-a, -b, c, d)`. -/
theorem su3_bps_quiver_matrix :
    Matrix.of (fun i j ↦ genusTwoPairing (su3BpsQuiverBasis i) (su3BpsQuiverBasis j)) =
      Matrix.of ![![0, -1, -2, 2], ![1, 0, 0, -2], ![2, 0, 0, -1], ![-2, 2, 1, 0]] := by
  have h0 : su3BpsQuiverBasis 0 = -![0, 0, 1, 1] := by
    rw [su3BpsQuiverBasis_zero, su3ChargeA_eq.1]
  have h1 : su3BpsQuiverBasis 1 = -![-1, 1, 0, -1] := by
    rw [su3BpsQuiverBasis_one, su3ChargeB_eq.1]
  have h2 : su3BpsQuiverBasis 2 = ![1, 0, 1, 3] := by
    rw [su3BpsQuiverBasis_two, su3ChargeC_eq.1]
  have h3 : su3BpsQuiverBasis 3 = ![-3, 1, 0, -2] := by
    rw [su3BpsQuiverBasis_three, su3ChargeD_eq.1]
  refine Matrix.ext (forall_fin4 ⟨forall_fin4 ?_, forall_fin4 ?_, forall_fin4 ?_, forall_fin4 ?_⟩)
  all_goals simp only [of_apply, h0, h1, h2, h3]
  all_goals decide

/-! ### Section 4.5: Five-Dimensional `SO(20)` KK Eigenvalues and Infinite Order -/

/-- Explicit `4 × 4` homology matrix for the five-dimensional `SO(20)` KK infinity monodromy
`τ₁² τ₂ τ₃`. -/
theorem homologyMat_so20_5d :
    homologyMat (tau1 ^ 2 * tau2 * tau3) =
      Matrix.of ![![-1, -1, -1, 0], ![1, 0, 1, 0], ![0, 0, 1, 0], ![0, -1, 1, 1]] := by
  simp only [homologyMat_mul, homologyMat_pow, homologyMat_tau1, homologyMat_tau2,
    homologyMat_tau3]; decide

/-- Characteristic polynomial `(X - 1)² (X² + X + 1)` of `homologyMat (tau1 ^ 2 * tau2 * tau3)`,
corresponding to eigenvalues `(1, 1, e^{2πi/3}, e^{4πi/3})`. -/
theorem homologyMat_so20_5d_charpoly :
    (homologyMat (tau1 ^ 2 * tau2 * tau3)).charpoly = (X - 1) ^ 2 * (X ^ 2 + X + 1) := by
  rw [homologyMat_charpoly_eq, homologyMat_so20_5d]
  have htr : (Matrix.of ![![-1, -1, -1, 0], ![1, 0, 1, 0], ![0, 0, 1, 0],
      ![0, -1, 1, 1]] : Matrix (Fin 4) (Fin 4) ℤ).trace = 1 := by decide
  have hdet : (1 - (Matrix.of ![![-1, -1, -1, 0], ![1, 0, 1, 0], ![0, 0, 1, 0],
      ![0, -1, 1, 1]] : Matrix (Fin 4) (Fin 4) ℤ)).det = 0 := by decide
  rw [htr, hdet]; norm_num; ring

/-- Unipotent third-power shear formula for `(tau1 ^ 2 * tau2 * tau3) ^ (3 * n)` on homology. -/
theorem homologyMat_so20_5d_pow_three_mul (n : ℕ) :
    homologyMat ((tau1 ^ 2 * tau2 * tau3) ^ (3 * n)) =
      Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 2 * (n : ℤ), 1]] := by
  rw [homologyMat_pow, pow_mul, homologyMat_so20_5d]
  have hcube : (Matrix.of ![![-1, -1, -1, 0], ![1, 0, 1, 0], ![0, 0, 1, 0],
      ![0, -1, 1, 1]] : Matrix (Fin 4) (Fin 4) ℤ) ^ 3 =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 2, 1]] := by decide
  rw [hcube]; induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ih]; refine mat4_mul_eq _ _ _ (forall_fin4 ⟨?_, ?_, ?_, ?_⟩)
    all_goals refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩
    all_goals simp
    ring

/-- The five-dimensional `SO(20)` KK monodromy `τ₁² τ₂ τ₃` satisfies `(τ₁² τ₂ τ₃)^k ≠ 1` for every
positive integer `k`. -/
theorem so20_5d_pow_ne_one {k : ℕ} (hk : 0 < k) : (tau1 ^ 2 * tau2 * tau3) ^ k ≠ 1 := by
  intro h1
  have h3k : (tau1 ^ 2 * tau2 * tau3) ^ (3 * k) = 1 := by rw [mul_comm, pow_mul, h1, one_pow]
  have hmat := congrArg (fun g ↦ homologyMat g 3 2) h3k
  rw [homologyMat_so20_5d_pow_three_mul, homologyMat_one] at hmat
  have hrhs : (1 : Matrix (Fin 4) (Fin 4) ℤ) 3 2 = 0 := by decide
  rw [hrhs] at hmat; simp only [of_apply, vec4_three, vec4_two] at hmat; omega

/-- The five-dimensional `SO(20)` KK monodromy `τ₁² τ₂ τ₃` is not periodic in `GenusTwoMCG`. -/
theorem not_isOfFinOrder_so20_5d : ¬ IsOfFinOrder (tau1 ^ 2 * tau2 * tau3) := by
  rw [isOfFinOrder_iff_pow_eq_one]; rintro ⟨k, hk, hpow⟩; exact so20_5d_pow_ne_one hk hpow

/-! ### Section 4.5: Six-Dimensional `I_{n-p-q}` Eigenvalues and Non-Conjugacy -/

private theorem homologyTauMat_zero_pow (n : ℕ) : homologyTauMat 0 ^ n =
    Matrix.of ![![1, -(n : ℤ), 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, ih, homologyTauMat_zero]
    refine mat4_mul_eq _ _ _ (forall_fin4 ⟨?_, ?_, ?_, ?_⟩) <;>
      refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩ <;> simp

private theorem homologyTauMat_two_pow (p : ℕ) : homologyTauMat 2 ^ p =
    Matrix.of ![![1, -(p : ℤ), (p : ℤ), 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
      ![0, -(p : ℤ), (p : ℤ), 1]] := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [pow_succ, ih, homologyTauMat_two]
    refine mat4_mul_eq _ _ _ (forall_fin4 ⟨?_, ?_, ?_, ?_⟩)
    all_goals refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩
    all_goals simp
    all_goals ring

private theorem homologyTauMat_four_pow (q : ℕ) : homologyTauMat 4 ^ q =
    Matrix.of ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, (q : ℤ), 1]] := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ, ih, homologyTauMat_four]
    refine mat4_mul_eq _ _ _ (forall_fin4 ⟨?_, ?_, ?_, ?_⟩) <;>
      refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Closed-form `4 × 4` homology matrix for the six-dimensional `I_{n-p-q}` monodromy
`τ₁ⁿ τ₃ᵖ τ₅ᵍ` for all `n p q : ℕ`. -/
theorem homologyMat_Inpq (n p q : ℕ) :
    homologyMat (tau1 ^ n * tau3 ^ p * tau5 ^ q) =
      Matrix.of ![![1, -((n : ℤ) + p), (p : ℤ), 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
        ![0, -(p : ℤ), (p : ℤ) + q, 1]] := by
  rw [homologyMat_mul, homologyMat_mul, homologyMat_pow, homologyMat_pow, homologyMat_pow,
    homologyMat_tau1, homologyMat_tau3, homologyMat_tau5, homologyTauMat_zero_pow,
    homologyTauMat_two_pow, homologyTauMat_four_pow]
  have h12 :
      (Matrix.of ![![1, -(n : ℤ), 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
          ![0, 0, 0, 1]] : Matrix (Fin 4) (Fin 4) ℤ) *
        Matrix.of ![![1, -(p : ℤ), (p : ℤ), 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
          ![0, -(p : ℤ), (p : ℤ), 1]] =
      Matrix.of ![![1, -((n : ℤ) + p), (p : ℤ), 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
        ![0, -(p : ℤ), (p : ℤ), 1]] := by
    refine mat4_mul_eq _ _ _ (forall_fin4 ⟨?_, ?_, ?_, ?_⟩) <;>
      refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩ <;> simp
  rw [h12]
  refine mat4_mul_eq _ _ _ (forall_fin4 ⟨?_, ?_, ?_, ?_⟩) <;>
    refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- For all `n p q : ℕ`, the six-dimensional `I_{n-p-q}` monodromy `τ₁ⁿ τ₃ᵖ τ₅ᵍ` has
characteristic polynomial `(X - 1)⁴` (eigenvalues `(1, 1, 1, 1)`). -/
theorem homologyMat_Inpq_charpoly (n p q : ℕ) :
    (homologyMat (tau1 ^ n * tau3 ^ p * tau5 ^ q)).charpoly = (X - 1) ^ 4 := by
  let M : Matrix (Fin 4) (Fin 4) ℤ :=
    Matrix.of ![![1, -((n : ℤ) + p), (p : ℤ), 0], ![0, 1, 0, 0], ![0, 0, 1, 0],
      ![0, -(p : ℤ), (p : ℤ) + q, 1]]
  let U := (Matrix.reindex (Equiv.swap (0 : Fin 4) 2) (Equiv.swap (0 : Fin 4) 2) M)ᵀ
  have hU_tri : U.IsUpperTriangular := by
    refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩
    all_goals refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩
    all_goals intro hij
    all_goals first | (exfalso; revert hij; decide) | simp [U, M, Equiv.swap_apply_of_ne_of_ne]
  have hU_diag : ∀ i : Fin 4, U i i = 1 := by
    refine forall_fin4 ⟨?_, ?_, ?_, ?_⟩ <;> simp [U, M, Equiv.swap_apply_of_ne_of_ne]
  rw [homologyMat_Inpq]
  calc M.charpoly
      = U.charpoly := by dsimp only [U]; rw [Matrix.charpoly_transpose, Matrix.charpoly_reindex]
    _ = ∏ i : Fin 4, (X - C (U i i)) := Matrix.charpoly_of_isUpperTriangular U hU_tri
    _ = (X - 1) ^ 4 := by simp [hU_diag]

/-- Characteristic polynomial `(X - 1)⁴` of `τ₁² τ₃`. -/
theorem homologyMat_tau1_sq_tau3_charpoly :
    (homologyMat (tau1 ^ 2 * tau3)).charpoly = (X - 1) ^ 4 := by
  simpa only [pow_one, pow_zero, mul_one] using homologyMat_Inpq_charpoly 2 1 0

/-- Despite sharing the unipotent characteristic polynomial `(X - 1)⁴` on homology, `τ₁² τ₃` and
`τ₁ τ₃ τ₅` are not conjugate in `GenusTwoMCG`, because their Weierstrass-point permutations in
`Equiv.Perm (Fin 6)` have `4` and `0` fixed points respectively. -/
theorem not_isConj_tau1_sq_tau3_tau1_tau3_tau5 :
    ¬ IsConj (tau1 ^ 2 * tau3) (tau1 * tau3 * tau5) := by
  intro hconj; obtain ⟨g, hg⟩ := isConj_iff.mp hconj
  let σ : Equiv.Perm (Fin 6) := GenusTwoMCG.toPerm g
  have hfix : GenusTwoMCG.toPerm (tau1 ^ 2 * tau3) 0 = 0 := by
    simp only [tau1_def, tau3_def, map_mul, map_pow, GenusTwoMCG.toPerm_tau,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]; decide
  have hnofix : ∀ k : Fin 6, GenusTwoMCG.toPerm (tau1 * tau3 * tau5) k ≠ k := by
    intro k; simp only [tau1_def, tau3_def, tau5_def, map_mul, GenusTwoMCG.toPerm_tau,
      TauCeti.BraidGroup.transposition_eq_swap_castSucc_succ]
    fin_cases k <;> decide
  have heval : GenusTwoMCG.toPerm (tau1 * tau3 * tau5) (σ 0) = σ 0 := by
    rw [← hg, map_mul, map_mul, map_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    change σ (GenusTwoMCG.toPerm (tau1 ^ 2 * tau3) ((σ⁻¹ * σ) 0)) = σ 0
    rw [inv_mul_cancel, Equiv.Perm.one_apply, hfix]
  exact hnofix (σ 0) heval

end Papers.arxiv_2311_15986
