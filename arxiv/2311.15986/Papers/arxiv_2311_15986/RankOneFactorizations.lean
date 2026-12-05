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

public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.LinearAlgebra.Matrix.FixedDetMatrices

/-!
# Rank-One `SL(2, ℤ)` Dehn Twist Factorizations

Formalization of the rank-one mapping class group analysis for genus-one Lefschetz pencils:
symplectic intersection pairing and Picard-Lefschetz transvections on `ℤ²`, the generators
`slTau1`, `slTau2` of `SL(2, ℤ)` and their braid/chain relations, positive Dehn twist words and
Hurwitz moves, all Kodaira singular fiber factorizations (traces `≤ 2`, orders, Euler-number word
lengths), `E₈` SCFT decompositions, and global rank-one Seiberg-Witten monodromy identities.

## Main declarations

* `Papers.arxiv_2311_15986.rankOnePairing`, `Papers.arxiv_2311_15986.rankOneTransvection`:
  symplectic pairing on `ℤ²` and Dehn twist transvection.
* `Papers.arxiv_2311_15986.slTau1`, `Papers.arxiv_2311_15986.slTau2`,
  `Papers.arxiv_2311_15986.slZeta1`, `Papers.arxiv_2311_15986.slZeta2`,
  `Papers.arxiv_2311_15986.closure_slTau1_slTau2_eq_top`: generators and relations of `SL(2, ℤ)`.
* `Papers.arxiv_2311_15986.slConj`, `Papers.arxiv_2311_15986.IsPositiveDehnTwist`,
  `Papers.arxiv_2311_15986.IsPositiveDehnWord`, `Papers.arxiv_2311_15986.hurwitz_word_move`,
  `Papers.arxiv_2311_15986.braid_word_move`: positive factorizations and braid/Hurwitz moves.
* `Papers.arxiv_2311_15986.slZeta1Word`, `Papers.arxiv_2311_15986.slZeta2Word`,
  `Papers.arxiv_2311_15986.slIkWord`, `Papers.arxiv_2311_15986.slIkStarWord`: Kodaira fiber
  factorizations (`II`, `III`, `IV`, `I₀*`, `IV*`, `III*`, `II*`, `I₀`, `I_k`, `I_k*`).
* `Papers.arxiv_2311_15986.e8_I3star_factorization`, `Papers.arxiv_2311_15986.su2_af_split`,
  `Papers.arxiv_2311_15986.su2_pure_bps_pairing`, `Papers.arxiv_2311_15986.kk5d_I9_identity`,
  `Papers.arxiv_2311_15986.n2star_I4_I1_sq`, `Papers.arxiv_2311_15986.n2star_I2_cube`:
  `E₈`, 4d SCFT/AF, 5d/6d KK, and `𝒩 = 2*` factorizations.

## Source correspondence

Section 3.2 ("Rank one theory"), Table `genus1mgp`, Example 1, and Equation `rankoneaf` of Dan Xie,
*On rank two theories with eight supercharges part II: Lefschetz pencils*, `arXiv:2311.15986v1`
(`lefchetz.tex`, lines 2345–2536).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_15986

open Matrix
open scoped MatrixGroups

/-! ### Section 1: Symplectic pairing, transvections, and `SL(2, ℤ)` generators -/

/-- The standard symplectic intersection pairing `(u, v) = u₀ v₁ - u₁ v₀` on `ℤ²`. -/
def rankOnePairing (u v : Fin 2 → ℤ) : ℤ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `rankOnePairing`. -/
theorem rankOnePairing_def (u v : Fin 2 → ℤ) :
    rankOnePairing u v = u 0 * v 1 - u 1 * v 0 := by rfl

/-- The symplectic pairing is alternating: `(u, u) = 0`. -/
@[simp]
theorem rankOnePairing_self (u : Fin 2 → ℤ) : rankOnePairing u u = 0 := by
  simp [rankOnePairing_def, mul_comm]

/-- The symplectic pairing is skew-symmetric: `(u, v) = -(v, u)`. -/
theorem rankOnePairing_skew (u v : Fin 2 → ℤ) : rankOnePairing u v = -rankOnePairing v u := by
  simp only [rankOnePairing_def]; ring

/-- Normalization `(a₁, b₁) = 1` on `a₁ = ![1, 0]`, `b₁ = ![0, 1]`. -/
@[simp]
theorem rankOnePairing_a1_b1 : rankOnePairing ![1, 0] ![0, 1] = 1 := by simp [rankOnePairing_def]

/-- Every element of `SL(2, ℤ)` preserves the symplectic pairing `rankOnePairing`. -/
@[simp]
theorem rankOnePairing_sl_mulVec (M : SL(2, ℤ)) (u v : Fin 2 → ℤ) :
    rankOnePairing ((M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ u)
      ((M : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = rankOnePairing u v := by
  have hdet : (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
      (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact M.prop
  simp only [rankOnePairing_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  calc
    ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * u 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * u 1) *
        ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * v 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * v 1) -
      ((M : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * u 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * u 1) *
        ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * v 0 + (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * v 1)
      = ((M : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1 -
          (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0) *
        (u 0 * v 1 - u 1 * v 0) := by ring
    _ = u 0 * v 1 - u 1 * v 0 := by rw [hdet, one_mul]

/-- Picard-Lefschetz Dehn twist transvection `T_b(a) = a + (a, b) b` along `b : Fin 2 → ℤ`. -/
def rankOneTransvection (b a : Fin 2 → ℤ) : Fin 2 → ℤ := a + rankOnePairing a b • b

/-- Definitional unfolding of `rankOneTransvection`. -/
theorem rankOneTransvection_def (b a : Fin 2 → ℤ) :
    rankOneTransvection b a = a + rankOnePairing a b • b := by rfl

/-- A Dehn twist transvection fixes its own vanishing cycle. -/
@[simp]
theorem rankOneTransvection_self (b : Fin 2 → ℤ) : rankOneTransvection b b = b := by
  simp [rankOneTransvection_def]

/-- The Dehn twist generator `τ₁ = [[1, -1], [0, 1]]` along `a₁ = ![1, 0]` in `SL(2, ℤ)`. -/
def slTau1 : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, -1], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩

/-- The Dehn twist generator `τ₂ = [[1, 0], [1, 1]]` along `b₁ = ![0, 1]` in `SL(2, ℤ)`. -/
def slTau2 : SL(2, ℤ) :=
  ⟨Matrix.of ![![1, 0], ![1, 1]], by rw [Matrix.det_fin_two]; simp⟩

/-- Underlying matrix of `slTau1`. -/
theorem coe_slTau1 : (slTau1 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, -1], ![0, 1]] := by
  rfl

/-- Underlying matrix of `slTau2`. -/
theorem coe_slTau2 : (slTau2 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![1, 0], ![1, 1]] := by
  rfl

/-- `slTau1` agrees with the Picard-Lefschetz transvection along `a₁ = ![1, 0]`. -/
theorem slTau1_mulVec_eq_transvection (v : Fin 2 → ℤ) :
    (slTau1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = rankOneTransvection ![1, 0] v := by
  ext i
  fin_cases i <;> simp [coe_slTau1, rankOneTransvection_def, rankOnePairing_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- `slTau2` agrees with the Picard-Lefschetz transvection along `b₁ = ![0, 1]`. -/
theorem slTau2_mulVec_eq_transvection (v : Fin 2 → ℤ) :
    (slTau2 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = rankOneTransvection ![0, 1] v := by
  ext i
  fin_cases i <;> simp [coe_slTau2, rankOneTransvection_def, rankOnePairing_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- Action of `slTau1` on the homology basis: `T₁(a₁) = a₁` and `T₁(b₁) = -a₁ + b₁`. -/
theorem slTau1_mulVec_basis :
    (slTau1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![1, 0] ∧
      (slTau1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![-1, 1] := by
  refine ⟨by rw [slTau1_mulVec_eq_transvection, rankOneTransvection_self], ?_⟩
  rw [slTau1_mulVec_eq_transvection, rankOneTransvection_def, rankOnePairing_skew,
    rankOnePairing_a1_b1]
  ext i; fin_cases i <;> simp

/-- Action of `slTau2` on the homology basis: `T₂(a₁) = a₁ + b₁` and `T₂(b₁) = b₁`. -/
theorem slTau2_mulVec_basis :
    (slTau2 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![1, 1] ∧
      (slTau2 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![0, 1] = ![0, 1] := by
  refine ⟨?_, by rw [slTau2_mulVec_eq_transvection, rankOneTransvection_self]⟩
  rw [slTau2_mulVec_eq_transvection, rankOneTransvection_def, rankOnePairing_a1_b1]
  ext i; fin_cases i <;> simp

/-- The order-6 element `ζ₁ = τ₁ τ₂` (Kodaira type `II`) in `SL(2, ℤ)`. -/
def slZeta1 : SL(2, ℤ) := slTau1 * slTau2

/-- Definitional unfolding of `slZeta1`. -/
theorem slZeta1_def : slZeta1 = slTau1 * slTau2 := by rfl

/-- The order-4 element `ζ₂ = τ₁ τ₂ τ₁` (Kodaira type `III`) in `SL(2, ℤ)`. -/
def slZeta2 : SL(2, ℤ) := slTau1 * slTau2 * slTau1

/-- Definitional unfolding of `slZeta2`. -/
theorem slZeta2_def : slZeta2 = slTau1 * slTau2 * slTau1 := by rfl

/-- Underlying matrix of `slZeta1`: `[[0, -1], [1, 1]]`. -/
theorem coe_slZeta1 : (slZeta1 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, 1]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slZeta1_def, coe_slTau1, coe_slTau2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `slZeta2`: `[[0, -1], [1, 0]]`. -/
theorem coe_slZeta2 : (slZeta2 : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![0, -1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slZeta2_def, ← slZeta1_def, coe_slZeta1, coe_slTau1, Matrix.mul_apply, Fin.sum_univ_two]

/-- Underlying matrix of `slZeta1 ^ 2`: `[[-1, -1], [1, 0]]`. -/
theorem coe_slZeta1_sq :
    ((slZeta1 ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = Matrix.of ![![-1, -1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, coe_slZeta1, Matrix.mul_apply, Fin.sum_univ_two]

/-- The braid relation `τ₁ τ₂ τ₁ = τ₂ τ₁ τ₂` in `SL(2, ℤ)`. -/
theorem slTau1_braid_slTau2 : slTau1 * slTau2 * slTau1 = slTau2 * slTau1 * slTau2 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [coe_slTau1, coe_slTau2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Identification `slZeta2 = ModularGroup.S`. -/
theorem slZeta2_eq_modularGroup_S : slZeta2 = ModularGroup.S := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slZeta2, ModularGroup.coe_S]

/-- Identification `slTau1 = ModularGroup.T⁻¹`. -/
theorem slTau1_eq_modularGroup_T_inv : slTau1 = ModularGroup.T⁻¹ := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [coe_slTau1]

/-- The Dehn twist generators `slTau1` and `slTau2` generate `SL(2, ℤ)`. -/
theorem closure_slTau1_slTau2_eq_top :
    Subgroup.closure {slTau1, slTau2} = (⊤ : Subgroup SL(2, ℤ)) := by
  rw [eq_top_iff, ← SpecialLinearGroup.SL2Z_generators, Subgroup.closure_le]
  have h1 : slTau1 ∈ Subgroup.closure {slTau1, slTau2} := Subgroup.subset_closure (by simp)
  have h2 : slTau2 ∈ Subgroup.closure {slTau1, slTau2} := Subgroup.subset_closure (by simp)
  have hS : ModularGroup.S ∈ Subgroup.closure {slTau1, slTau2} := by
    rw [← slZeta2_eq_modularGroup_S, slZeta2_def]
    exact mul_mem (mul_mem h1 h2) h1
  have hT : ModularGroup.T ∈ Subgroup.closure {slTau1, slTau2} := by
    rw [show ModularGroup.T = slTau1⁻¹ by rw [slTau1_eq_modularGroup_T_inv, inv_inv]]
    exact inv_mem h1
  exact Set.pair_subset hS hT

/-- `slZeta1 ^ 3 = -1` (the central involution `-I₂`). -/
theorem slZeta1_pow_three : slZeta1 ^ 3 = -1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, coe_slZeta1, Matrix.mul_apply, Fin.sum_univ_two]

/-- `slZeta2 ^ 2 = -1` (the central involution `-I₂`). -/
theorem slZeta2_sq : slZeta2 ^ 2 = -1 := by
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_two, coe_slZeta2, Matrix.mul_apply, Fin.sum_univ_two]

/-- Compatibility of the two `I₀*` factorizations: `ζ₁³ = ζ₂²`. -/
theorem slZeta1_cube_eq_slZeta2_sq : slZeta1 ^ 3 = slZeta2 ^ 2 := by
  rw [slZeta1_pow_three, slZeta2_sq]

/-- Fundamental chain relation `(τ₁ τ₂)^6 = 1` in `SL(2, ℤ)`. -/
theorem slZeta1_pow_six : slZeta1 ^ 6 = 1 := by
  calc slZeta1 ^ 6 = (slZeta1 ^ 3) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [slZeta1_pow_three]; simp

/-- Fundamental relation `(τ₁ τ₂ τ₁)^4 = 1` in `SL(2, ℤ)`. -/
theorem slZeta2_pow_four : slZeta2 ^ 4 = 1 := by
  calc slZeta2 ^ 4 = (slZeta2 ^ 2) ^ 2 := by rw [← pow_mul]
    _ = 1 := by rw [slZeta2_sq]; simp

/-- Matrix formula for powers of `slTau1`: `τ₁^k = [[1, -k], [0, 1]]`. -/
theorem coe_slTau1_pow (k : ℕ) :
    ((slTau1 ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, -(k : ℤ)], ![0, 1]] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih, coe_slTau1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add]

/-- Matrix formula for powers of `slTau2`: `τ₂^k = [[1, 0], [k, 1]]`. -/
theorem coe_slTau2_pow (k : ℕ) :
    ((slTau2 ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      Matrix.of ![![1, 0], ![(k : ℤ), 1]] := by
  induction k with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ k ih =>
    rw [pow_succ, SpecialLinearGroup.coe_mul, ih, coe_slTau2]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Nat.cast_add]

/-! ### Section 2: Conjugation, Hurwitz moves, and positive Dehn twist words -/

/-- Conjugation `h * x * h⁻¹` in `SL(2, ℤ)`, realizing `τ_{h(c)} = h τ_c h⁻¹`. -/
def slConj (h x : SL(2, ℤ)) : SL(2, ℤ) := h * x * h⁻¹

/-- Definitional unfolding of `slConj`. -/
theorem slConj_def (h x : SL(2, ℤ)) : slConj h x = h * x * h⁻¹ := by rfl

/-- Conjugation by `1` is the identity. -/
@[simp] theorem slConj_one (x : SL(2, ℤ)) : slConj 1 x = x := by simp [slConj_def]

/-- Conjugation fixes `1`. -/
@[simp] theorem slConj_self_one (h : SL(2, ℤ)) : slConj h 1 = 1 := by simp [slConj_def]

/-- Conjugation is multiplicative in its second argument. -/
theorem slConj_mul (h x y : SL(2, ℤ)) : slConj h (x * y) = slConj h x * slConj h y := by
  simp [slConj_def, mul_assoc]

/-- Conjugation commutes with natural-number powers. -/
theorem slConj_pow (h x : SL(2, ℤ)) (n : ℕ) : slConj h (x ^ n) = slConj h x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, slConj_mul, ih, pow_succ]

/-- Iterated conjugation composes the conjugating elements. -/
theorem slConj_slConj (h₁ h₂ x : SL(2, ℤ)) : slConj h₁ (slConj h₂ x) = slConj (h₁ * h₂) x := by
  simp [slConj_def, mul_assoc]

/-- Conjugating a Dehn twist along `c` by `h : SL(2, ℤ)` gives the transvection along `h *ᵥ c`. -/
theorem slConj_mulVec_transvection {g : SL(2, ℤ)} {c : Fin 2 → ℤ}
    (hg : ∀ v : Fin 2 → ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = rankOneTransvection c v)
    (h : SL(2, ℤ)) (v : Fin 2 → ℤ) :
    (slConj h g : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      rankOneTransvection ((h : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) v := by
  have hcancel : (h : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ
      ((h⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v = v := by
    rw [Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
      SpecialLinearGroup.coe_one, Matrix.one_mulVec]
  have hpair : rankOnePairing (((h⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) c =
      rankOnePairing v ((h : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ c) := by
    rw [← rankOnePairing_sl_mulVec h, hcancel]
  rw [slConj_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hg, rankOneTransvection_def,
    Matrix.mulVec_add, Matrix.mulVec_smul, hcancel, hpair, rankOneTransvection_def]

/-- The two standard Dehn twists are conjugate in `SL(2, ℤ)`: `ζ₂ τ₁ ζ₂⁻¹ = τ₂`. -/
theorem slConj_slZeta2_slTau1 : slConj slZeta2 slTau1 = slTau2 := by
  rw [slConj_def, mul_inv_eq_iff_eq_mul, slZeta2_def, ← mul_assoc slTau2, ← mul_assoc slTau2,
    ← slTau1_braid_slTau2]

/-- Elementary Hurwitz move: `a * b = (a b a⁻¹) * a`. -/
theorem hurwitz_move_left (a b : SL(2, ℤ)) : a * b = slConj a b * a := by
  simp [slConj_def, mul_assoc]

/-- Iterated Hurwitz move: `a ^ n * b = (a ^ n b a ^ (-n)) * a ^ n`. -/
theorem hurwitz_move_pow_left (a b : SL(2, ℤ)) (n : ℕ) :
    a ^ n * b = slConj (a ^ n) b * a ^ n := hurwitz_move_left (a ^ n) b

/-- An element of `SL(2, ℤ)` is a positive Dehn twist if it is conjugate to `slTau1`. -/
def IsPositiveDehnTwist (g : SL(2, ℤ)) : Prop := ∃ h : SL(2, ℤ), g = slConj h slTau1

/-- Characterization of `IsPositiveDehnTwist`. -/
theorem isPositiveDehnTwist_iff (g : SL(2, ℤ)) :
    IsPositiveDehnTwist g ↔ ∃ h : SL(2, ℤ), g = slConj h slTau1 := Iff.rfl

/-- `slTau1` is a positive Dehn twist. -/
theorem isPositiveDehnTwist_slTau1 : IsPositiveDehnTwist slTau1 := ⟨1, by simp⟩

/-- `slTau2` is a positive Dehn twist. -/
theorem isPositiveDehnTwist_slTau2 : IsPositiveDehnTwist slTau2 :=
  ⟨slZeta2, slConj_slZeta2_slTau1.symm⟩

/-- Every conjugate of a positive Dehn twist in `SL(2, ℤ)` is a positive Dehn twist. -/
theorem isPositiveDehnTwist_slConj {g : SL(2, ℤ)} (h : SL(2, ℤ))
    (hg : IsPositiveDehnTwist g) : IsPositiveDehnTwist (slConj h g) := by
  rcases hg with ⟨k, rfl⟩; exact ⟨h * k, slConj_slConj h k slTau1⟩

/-- Every positive Dehn twist has trace `2`. -/
theorem isPositiveDehnTwist_trace {g : SL(2, ℤ)} (hg : IsPositiveDehnTwist g) :
    Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
  rcases hg with ⟨h, rfl⟩
  rw [slConj_def, SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul,
    Matrix.trace_mul_cycle, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, one_mul, Matrix.trace_fin_two, coe_slTau1]
  simp

/-- A word in `SL(2, ℤ)` is a positive Dehn twist word if every letter is a positive Dehn twist. -/
def IsPositiveDehnWord (w : List SL(2, ℤ)) : Prop := ∀ g ∈ w, IsPositiveDehnTwist g

/-- Characterization of `IsPositiveDehnWord`. -/
theorem isPositiveDehnWord_iff (w : List SL(2, ℤ)) :
    IsPositiveDehnWord w ↔ ∀ g ∈ w, IsPositiveDehnTwist g := Iff.rfl

/-- The empty word is a positive Dehn twist word. -/
@[simp] theorem isPositiveDehnWord_nil : IsPositiveDehnWord [] := by intro g hg; simp at hg

/-- Positivity of a cons word. -/
@[simp] theorem isPositiveDehnWord_cons {g : SL(2, ℤ)} {w : List SL(2, ℤ)} :
    IsPositiveDehnWord (g :: w) ↔ IsPositiveDehnTwist g ∧ IsPositiveDehnWord w := by
  simp [IsPositiveDehnWord]

/-- Positivity of a concatenated word. -/
@[simp] theorem isPositiveDehnWord_append {w₁ w₂ : List SL(2, ℤ)} :
    IsPositiveDehnWord (w₁ ++ w₂) ↔ IsPositiveDehnWord w₁ ∧ IsPositiveDehnWord w₂ := by
  simp [IsPositiveDehnWord, or_imp, forall_and]

/-- Repeating a positive Dehn twist gives a positive Dehn twist word. -/
theorem isPositiveDehnWord_replicate {g : SL(2, ℤ)} (n : ℕ) (hg : IsPositiveDehnTwist g) :
    IsPositiveDehnWord (List.replicate n g) := by
  intro x hx; rw [List.mem_replicate] at hx; exact hx.2 ▸ hg

/-- A local Hurwitz move preserves positivity, product in `SL(2, ℤ)`, and word length. -/
theorem hurwitz_word_move {w₁ w₂ : List SL(2, ℤ)} {a b : SL(2, ℤ)}
    (hw : IsPositiveDehnWord (w₁ ++ [a, b] ++ w₂)) :
    IsPositiveDehnWord (w₁ ++ [slConj a b, a] ++ w₂) ∧
      (w₁ ++ [slConj a b, a] ++ w₂).prod = (w₁ ++ [a, b] ++ w₂).prod ∧
      (w₁ ++ [slConj a b, a] ++ w₂).length = (w₁ ++ [a, b] ++ w₂).length := by
  simp only [isPositiveDehnWord_append, isPositiveDehnWord_cons, isPositiveDehnWord_nil,
    and_true] at hw ⊢
  refine ⟨⟨⟨hw.1.1, isPositiveDehnTwist_slConj a hw.1.2.2, hw.1.2.1⟩, hw.2⟩, ?_, by simp⟩
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  rw [← hurwitz_move_left a b]

/-- A local braid move preserves positivity, product in `SL(2, ℤ)`, and word length. -/
theorem braid_word_move {w₁ w₂ : List SL(2, ℤ)}
    (hw : IsPositiveDehnWord (w₁ ++ [slTau1, slTau2, slTau1] ++ w₂)) :
    IsPositiveDehnWord (w₁ ++ [slTau2, slTau1, slTau2] ++ w₂) ∧
      (w₁ ++ [slTau2, slTau1, slTau2] ++ w₂).prod =
        (w₁ ++ [slTau1, slTau2, slTau1] ++ w₂).prod ∧
      (w₁ ++ [slTau2, slTau1, slTau2] ++ w₂).length =
        (w₁ ++ [slTau1, slTau2, slTau1] ++ w₂).length := by
  simp only [isPositiveDehnWord_append, isPositiveDehnWord_cons, isPositiveDehnWord_nil,
    and_true] at hw ⊢
  refine ⟨⟨⟨hw.1.1, isPositiveDehnTwist_slTau2, isPositiveDehnTwist_slTau1,
    isPositiveDehnTwist_slTau2⟩, hw.2⟩, ?_, by simp⟩
  simp [List.prod_append, ← mul_assoc, slTau1_braid_slTau2]

/-! ### Section 3: Table `genus1mgp` — Kodaira singular fiber factorizations -/

/-- Positive Dehn twist word `(τ₁ τ₂)^n` of length `2 n`. -/
def slZeta1Word (n : ℕ) : List SL(2, ℤ) := (List.replicate n [slTau1, slTau2]).flatten

/-- Definitional unfolding of `slZeta1Word`. -/
theorem slZeta1Word_def (n : ℕ) :
    slZeta1Word n = (List.replicate n [slTau1, slTau2]).flatten := by rfl

/-- Product of `slZeta1Word n` is `slZeta1 ^ n`. -/
@[simp] theorem slZeta1Word_prod (n : ℕ) : (slZeta1Word n).prod = slZeta1 ^ n := by
  induction n with
  | zero => simp [slZeta1Word_def]
  | succ n ih =>
    simp only [slZeta1Word_def, List.replicate_succ, List.flatten_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, ← slZeta1_def, pow_succ']

/-- Length of `slZeta1Word n` is `2 * n`. -/
@[simp] theorem slZeta1Word_length (n : ℕ) : (slZeta1Word n).length = 2 * n := by
  induction n with
  | zero => simp [slZeta1Word_def]
  | succ n ih =>
    simp only [slZeta1Word_def, List.replicate_succ, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

/-- `slZeta1Word n` is a positive Dehn twist word. -/
theorem isPositiveDehnWord_slZeta1Word (n : ℕ) : IsPositiveDehnWord (slZeta1Word n) := by
  induction n with
  | zero => simp [slZeta1Word_def]
  | succ n ih =>
    rw [slZeta1Word_def, List.replicate_succ, List.flatten_cons, isPositiveDehnWord_append]
    exact ⟨by simp [isPositiveDehnTwist_slTau1, isPositiveDehnTwist_slTau2], ih⟩

/-- Positive Dehn twist word `(τ₁ τ₂ τ₁)^n` of length `3 n`. -/
def slZeta2Word (n : ℕ) : List SL(2, ℤ) := (List.replicate n [slTau1, slTau2, slTau1]).flatten

/-- Definitional unfolding of `slZeta2Word`. -/
theorem slZeta2Word_def (n : ℕ) :
    slZeta2Word n = (List.replicate n [slTau1, slTau2, slTau1]).flatten := by rfl

/-- Product of `slZeta2Word n` is `slZeta2 ^ n`. -/
@[simp] theorem slZeta2Word_prod (n : ℕ) : (slZeta2Word n).prod = slZeta2 ^ n := by
  induction n with
  | zero => simp [slZeta2Word_def]
  | succ n ih =>
    simp only [slZeta2Word_def, List.replicate_succ, List.flatten_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, ← mul_assoc, ← slZeta2_def, pow_succ']

/-- Length of `slZeta2Word n` is `3 * n`. -/
@[simp] theorem slZeta2Word_length (n : ℕ) : (slZeta2Word n).length = 3 * n := by
  induction n with
  | zero => simp [slZeta2Word_def]
  | succ n ih =>
    simp only [slZeta2Word_def, List.replicate_succ, List.flatten_cons, List.length_append,
      List.length_cons, List.length_nil] at ih ⊢; omega

/-- `slZeta2Word n` is a positive Dehn twist word. -/
theorem isPositiveDehnWord_slZeta2Word (n : ℕ) : IsPositiveDehnWord (slZeta2Word n) := by
  induction n with
  | zero => simp [slZeta2Word_def]
  | succ n ih =>
    rw [slZeta2Word_def, List.replicate_succ, List.flatten_cons, isPositiveDehnWord_append]
    exact ⟨by simp [isPositiveDehnTwist_slTau1, isPositiveDehnTwist_slTau2], ih⟩

/-- Positive Dehn twist word `τ₁^k` of length `k` for Kodaira fiber `I_k`. -/
def slIkWord (k : ℕ) : List SL(2, ℤ) := List.replicate k slTau1

/-- Definitional unfolding of `slIkWord`. -/
theorem slIkWord_def (k : ℕ) : slIkWord k = List.replicate k slTau1 := by rfl

/-- Product of `slIkWord k` is `slTau1 ^ k`. -/
@[simp] theorem slIkWord_prod (k : ℕ) : (slIkWord k).prod = slTau1 ^ k := by simp [slIkWord_def]

/-- Length of `slIkWord k` is `k`. -/
@[simp] theorem slIkWord_length (k : ℕ) : (slIkWord k).length = k := by simp [slIkWord_def]

/-- `slIkWord k` is a positive Dehn twist word. -/
theorem isPositiveDehnWord_slIkWord (k : ℕ) : IsPositiveDehnWord (slIkWord k) :=
  isPositiveDehnWord_replicate k isPositiveDehnTwist_slTau1

/-- Positive Dehn twist word `τ₂^k (τ₁ τ₂)^3` of length `k + 6` for Kodaira fiber `I_k*`. -/
def slIkStarWord (k : ℕ) : List SL(2, ℤ) := List.replicate k slTau2 ++ slZeta1Word 3

/-- Definitional unfolding of `slIkStarWord`. -/
theorem slIkStarWord_def (k : ℕ) : slIkStarWord k = List.replicate k slTau2 ++ slZeta1Word 3 := by
  rfl

/-- Product of `slIkStarWord k` is `slTau2 ^ k * slZeta1 ^ 3`. -/
@[simp] theorem slIkStarWord_prod (k : ℕ) : (slIkStarWord k).prod = slTau2 ^ k * slZeta1 ^ 3 := by
  simp [slIkStarWord_def]

/-- Length of `slIkStarWord k` is `k + 6`. -/
@[simp] theorem slIkStarWord_length (k : ℕ) : (slIkStarWord k).length = k + 6 := by
  simp [slIkStarWord_def]

/-- `slIkStarWord k` is a positive Dehn twist word. -/
theorem isPositiveDehnWord_slIkStarWord (k : ℕ) : IsPositiveDehnWord (slIkStarWord k) :=
  isPositiveDehnWord_append.mpr
    ⟨isPositiveDehnWord_replicate k isPositiveDehnTwist_slTau2, isPositiveDehnWord_slZeta1Word 3⟩

private lemma slZeta1_ne_one : slZeta1 ≠ 1 := by
  intro h; have h0 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  rw [coe_slZeta1] at h0; simp at h0

private lemma slZeta1_sq_ne_one : slZeta1 ^ 2 ≠ 1 := by
  intro h; have h0 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  rw [coe_slZeta1_sq] at h0; simp at h0

private lemma slZeta1_cube_ne_one : slZeta1 ^ 3 ≠ 1 := by
  intro h; have h0 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  rw [slZeta1_pow_three] at h0; simp at h0

/-- Exact order of `slZeta1` in `SL(2, ℤ)` is `6` (Kodaira type `II`). -/
theorem orderOf_slZeta1 : orderOf slZeta1 = 6 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨slZeta1_pow_six, fun m hm6 hm0 ↦ ?_⟩
  have hm : m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl
  · simpa using slZeta1_ne_one
  · exact slZeta1_sq_ne_one
  · exact slZeta1_cube_ne_one
  · intro h; apply slZeta1_sq_ne_one
    calc slZeta1 ^ 2 = slZeta1 ^ 4 * slZeta1 ^ 4 := by
          rw [← pow_add, show (4 : ℕ) + 4 = 6 + 2 by norm_num, pow_add, slZeta1_pow_six, one_mul]
      _ = 1 := by rw [h, one_mul]
  · intro h; apply slZeta1_ne_one
    have := congr_arg (· * slZeta1) h
    simpa [← pow_succ, slZeta1_pow_six] using this.symm

/-- Exact order of `slZeta2` in `SL(2, ℤ)` is `4` (Kodaira type `III`). -/
theorem orderOf_slZeta2 : orderOf slZeta2 = 4 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨slZeta2_pow_four, fun m hm4 hm0 ↦ ?_⟩
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with rfl | rfl | rfl
  · intro h; have h0 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
    rw [pow_one, coe_slZeta2] at h0; simp at h0
  · rw [← slZeta1_cube_eq_slZeta2_sq]; exact slZeta1_cube_ne_one
  · intro h
    have h1 : slZeta2 = 1 := by
      have := congr_arg (· * slZeta2) h
      simpa [← pow_succ, slZeta2_pow_four] using this.symm
    have h0 := congr_arg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h1
    rw [coe_slZeta2] at h0; simp at h0

private lemma isOfFinOrder_slZeta1 : IsOfFinOrder slZeta1 :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨6, by norm_num, slZeta1_pow_six⟩

private lemma isOfFinOrder_slZeta2 : IsOfFinOrder slZeta2 :=
  isOfFinOrder_iff_pow_eq_one.mpr ⟨4, by norm_num, slZeta2_pow_four⟩

/-- Kodaira type `II` (`ζ₁`): trace `1 ≤ 2`, order `6`, positive word length `2`. -/
theorem kodaira_II :
    Matrix.trace (slZeta1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∧
      Matrix.trace (slZeta1 : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf slZeta1 = 6 ∧ (slZeta1Word 1).prod = slZeta1 ∧
      (slZeta1Word 1).length = 2 ∧ IsPositiveDehnWord (slZeta1Word 1) := by
  have htr : Matrix.trace (slZeta1 : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [coe_slZeta1, Matrix.trace_fin_two]; simp
  exact ⟨htr, by omega, orderOf_slZeta1, by simp, by simp, isPositiveDehnWord_slZeta1Word 1⟩

/-- Kodaira type `IV` (`ζ₁²`): trace `-1 ≤ 2`, order `3`, positive word length `4`. -/
theorem kodaira_IV :
    Matrix.trace ((slZeta1 ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 ∧
      Matrix.trace ((slZeta1 ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf (slZeta1 ^ 2) = 3 ∧ (slZeta1Word 2).prod = slZeta1 ^ 2 ∧
      (slZeta1Word 2).length = 4 ∧ IsPositiveDehnWord (slZeta1Word 2) := by
  have htr : Matrix.trace ((slZeta1 ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    rw [coe_slZeta1_sq, Matrix.trace_fin_two]; simp
  have hord : orderOf (slZeta1 ^ 2) = 3 := by
    rw [isOfFinOrder_slZeta1.orderOf_pow, orderOf_slZeta1]; norm_num
  exact ⟨htr, by omega, hord, by simp, by simp, isPositiveDehnWord_slZeta1Word 2⟩

/-- Kodaira type `I₀*` (`ζ₁³ = ζ₂² = -1`): trace `-2 ≤ 2`, order `2`, positive word length `6`. -/
theorem kodaira_I0star :
    Matrix.trace ((slZeta1 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -2 ∧
      Matrix.trace ((slZeta1 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf (slZeta1 ^ 3) = 2 ∧ slZeta1 ^ 3 = slZeta2 ^ 2 ∧
      (slZeta1Word 3).prod = slZeta1 ^ 3 ∧ (slZeta1Word 3).length = 6 ∧
      (slZeta2Word 2).prod = slZeta1 ^ 3 ∧ (slZeta2Word 2).length = 6 ∧
      IsPositiveDehnWord (slZeta1Word 3) ∧ IsPositiveDehnWord (slZeta2Word 2) := by
  have htr : Matrix.trace ((slZeta1 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -2 := by
    simp [slZeta1_pow_three]
  have hord : orderOf (slZeta1 ^ 3) = 2 := by
    rw [isOfFinOrder_slZeta1.orderOf_pow, orderOf_slZeta1]; norm_num
  exact ⟨htr, by omega, hord, slZeta1_cube_eq_slZeta2_sq, by simp, by simp,
    by simp [slZeta1_cube_eq_slZeta2_sq], by simp,
    isPositiveDehnWord_slZeta1Word 3, isPositiveDehnWord_slZeta2Word 2⟩

/-- Kodaira type `IV*` (`ζ₁⁴`): trace `-1 ≤ 2`, order `3`, positive word length `8`. -/
theorem kodaira_IVstar :
    Matrix.trace ((slZeta1 ^ 4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 ∧
      Matrix.trace ((slZeta1 ^ 4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf (slZeta1 ^ 4) = 3 ∧ (slZeta1Word 4).prod = slZeta1 ^ 4 ∧
      (slZeta1Word 4).length = 8 ∧ IsPositiveDehnWord (slZeta1Word 4) := by
  have hpow : slZeta1 ^ 4 = -slZeta1 := by
    rw [show (4 : ℕ) = 3 + 1 by norm_num, pow_add, pow_one, slZeta1_pow_three, neg_one_mul]
  have htr : Matrix.trace ((slZeta1 ^ 4 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -1 := by
    rw [hpow, SpecialLinearGroup.coe_neg, Matrix.trace_neg, coe_slZeta1, Matrix.trace_fin_two]; simp
  have hord : orderOf (slZeta1 ^ 4) = 3 := by
    rw [isOfFinOrder_slZeta1.orderOf_pow, orderOf_slZeta1]; norm_num
  exact ⟨htr, by omega, hord, by simp, by simp, isPositiveDehnWord_slZeta1Word 4⟩

/-- Kodaira type `II*` (`ζ₁⁵`): trace `1 ≤ 2`, order `6`, positive word length `10`. -/
theorem kodaira_IIstar :
    Matrix.trace ((slZeta1 ^ 5 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 ∧
      Matrix.trace ((slZeta1 ^ 5 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf (slZeta1 ^ 5) = 6 ∧ (slZeta1Word 5).prod = slZeta1 ^ 5 ∧
      (slZeta1Word 5).length = 10 ∧ IsPositiveDehnWord (slZeta1Word 5) := by
  have hpow : slZeta1 ^ 5 = -(slZeta1 ^ 2) := by
    rw [show (5 : ℕ) = 3 + 2 by norm_num, pow_add, slZeta1_pow_three, neg_one_mul]
  have htr : Matrix.trace ((slZeta1 ^ 5 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 1 := by
    rw [hpow, SpecialLinearGroup.coe_neg, Matrix.trace_neg, coe_slZeta1_sq, Matrix.trace_fin_two]
    simp
  have hord : orderOf (slZeta1 ^ 5) = 6 := by
    rw [isOfFinOrder_slZeta1.orderOf_pow, orderOf_slZeta1]; norm_num
  exact ⟨htr, by omega, hord, by simp, by simp, isPositiveDehnWord_slZeta1Word 5⟩

/-- Kodaira type `I₀` (`ζ₁⁶ = ζ₂⁴ = 1`): trace `2 ≤ 2`, order `1`. -/
theorem kodaira_I0 :
    Matrix.trace ((slZeta1 ^ 6 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 2 ∧
      Matrix.trace ((slZeta1 ^ 6 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf (slZeta1 ^ 6) = 1 ∧ slZeta1 ^ 6 = 1 ∧ slZeta2 ^ 4 = 1 := by
  have htr : Matrix.trace ((slZeta1 ^ 6 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
    simp [slZeta1_pow_six]
  exact ⟨htr, by omega, by simp [slZeta1_pow_six], slZeta1_pow_six, slZeta2_pow_four⟩

/-- Kodaira type `III` (`ζ₂`): trace `0 ≤ 2`, order `4`, positive word length `3`. -/
theorem kodaira_III :
    Matrix.trace (slZeta2 : Matrix (Fin 2) (Fin 2) ℤ) = 0 ∧
      Matrix.trace (slZeta2 : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf slZeta2 = 4 ∧ (slZeta2Word 1).prod = slZeta2 ∧
      (slZeta2Word 1).length = 3 ∧ IsPositiveDehnWord (slZeta2Word 1) := by
  have htr : Matrix.trace (slZeta2 : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
    rw [coe_slZeta2, Matrix.trace_fin_two]; simp
  exact ⟨htr, by omega, orderOf_slZeta2, by simp, by simp, isPositiveDehnWord_slZeta2Word 1⟩

/-- Kodaira type `III*` (`ζ₂³`): trace `0 ≤ 2`, order `4`, positive word length `9`. -/
theorem kodaira_IIIstar :
    Matrix.trace ((slZeta2 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 0 ∧
      Matrix.trace ((slZeta2 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      orderOf (slZeta2 ^ 3) = 4 ∧ (slZeta2Word 3).prod = slZeta2 ^ 3 ∧
      (slZeta2Word 3).length = 9 ∧ IsPositiveDehnWord (slZeta2Word 3) := by
  have hpow : slZeta2 ^ 3 = -slZeta2 := by
    rw [show (3 : ℕ) = 2 + 1 by norm_num, pow_add, pow_one, slZeta2_sq, neg_one_mul]
  have htr : Matrix.trace ((slZeta2 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 0 := by
    rw [hpow, SpecialLinearGroup.coe_neg, Matrix.trace_neg, coe_slZeta2, Matrix.trace_fin_two]; simp
  have hord : orderOf (slZeta2 ^ 3) = 4 := by
    rw [isOfFinOrder_slZeta2.orderOf_pow, orderOf_slZeta2]; norm_num
  exact ⟨htr, by omega, hord, by simp, by simp, isPositiveDehnWord_slZeta2Word 3⟩

/-- Kodaira type `I_k*` (`τ₂^k ζ₁³`): trace `-2 ≤ 2`, positive word length `k + 6`. -/
theorem kodaira_Ikstar (k : ℕ) :
    Matrix.trace ((slTau2 ^ k * slZeta1 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -2 ∧
      Matrix.trace ((slTau2 ^ k * slZeta1 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      (slIkStarWord k).prod = slTau2 ^ k * slZeta1 ^ 3 ∧
      (slIkStarWord k).length = k + 6 ∧ IsPositiveDehnWord (slIkStarWord k) := by
  have htr :
      Matrix.trace ((slTau2 ^ k * slZeta1 ^ 3 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = -2 := by
    rw [slZeta1_pow_three, mul_neg_one, SpecialLinearGroup.coe_neg, Matrix.trace_neg,
      coe_slTau2_pow, Matrix.trace_fin_two]
    simp
  exact ⟨htr, by omega, by simp, by simp, isPositiveDehnWord_slIkStarWord k⟩

/-- Kodaira type `I_k` (`τ₁^k`): trace `2 ≤ 2`, positive word length `k`. -/
theorem kodaira_Ik (k : ℕ) :
    Matrix.trace ((slTau1 ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 2 ∧
      Matrix.trace ((slTau1 ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) ≤ 2 ∧
      (slIkWord k).prod = slTau1 ^ k ∧ (slIkWord k).length = k ∧
      IsPositiveDehnWord (slIkWord k) := by
  have htr : Matrix.trace ((slTau1 ^ k : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = 2 := by
    rw [coe_slTau1_pow, Matrix.trace_fin_two]; simp
  exact ⟨htr, by omega, by simp, by simp, isPositiveDehnWord_slIkWord k⟩

/-! ### Section 4: Example 1 — `E₈` SCFT (`II*`) factorizations -/

/-- `E₈` SCFT (`ζ₁⁵`) factored into five type `II` singularities of total length `10`. -/
theorem e8_five_type_II :
    slZeta1 ^ 5 = (slTau1 * slTau2) ^ 5 ∧ (slZeta1Word 5).prod = slZeta1 ^ 5 ∧
      (slZeta1Word 5).length = 10 ∧ IsPositiveDehnWord (slZeta1Word 5) :=
  ⟨by rw [slZeta1_def], by simp, by simp, isPositiveDehnWord_slZeta1Word 5⟩

/-- `E₈` SCFT (`ζ₁⁵`) factored into `I₀*` and two type `II` singularities. -/
theorem e8_I0star_two_II : slZeta1 ^ 5 = slZeta1 ^ 3 * slZeta1 * slZeta1 := by group

/-- `E₈` SCFT (`ζ₁⁵`) factored into `I₁ + I₃*` via one braid move and one Hurwitz move:
`(τ₁ τ₂ τ₁) τ₂ (τ₁ τ₂)³ = (τ₂ τ₁) τ₂² (τ₁ τ₂)³ = τ_{2(1)} (τ₂³ (τ₁ τ₂)³)`. -/
theorem e8_I3star_factorization :
    slZeta1 ^ 5 = slConj slTau2 slTau1 * (slTau2 ^ 3 * slZeta1 ^ 3) := by
  calc
    slZeta1 ^ 5 = (slTau1 * slTau2 * slTau1) * slTau2 * slZeta1 ^ 3 := by
      simp only [slZeta1_def, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = (slTau2 * slTau1 * slTau2) * slTau2 * slZeta1 ^ 3 := by rw [slTau1_braid_slTau2]
    _ = (slTau2 * slTau1) * slTau2 ^ 2 * slZeta1 ^ 3 := by simp only [pow_two, mul_assoc]
    _ = (slConj slTau2 slTau1 * slTau2) * slTau2 ^ 2 * slZeta1 ^ 3 := by
      rw [hurwitz_move_left slTau2 slTau1]
    _ = slConj slTau2 slTau1 * (slTau2 ^ 3 * slZeta1 ^ 3) := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- Positive word summary for the `I₁ + I₃*` factorization of `E₈` (length `10`). -/
theorem e8_I3star_word :
    ([slConj slTau2 slTau1] ++ slIkStarWord 3).prod = slZeta1 ^ 5 ∧
      ([slConj slTau2 slTau1] ++ slIkStarWord 3).length = 10 ∧
      IsPositiveDehnWord ([slConj slTau2 slTau1] ++ slIkStarWord 3) :=
  ⟨by simp [e8_I3star_factorization], by simp,
    by simp [isPositiveDehnTwist_slConj slTau2 isPositiveDehnTwist_slTau1,
      isPositiveDehnWord_slIkStarWord 3]⟩

/-! ### Section 5: Global Seiberg-Witten geometries for rank one -/

/-- 4d SCFT pair `(ζ₁^i, ζ₁^(6 - i))`: total monodromy `1` and positive word length `12`. -/
theorem scft_pair_zeta1 {i : ℕ} (hi : i ≤ 6) :
    slZeta1 ^ i * slZeta1 ^ (6 - i) = 1 ∧ (slZeta1Word i ++ slZeta1Word (6 - i)).length = 12 ∧
      IsPositiveDehnWord (slZeta1Word i ++ slZeta1Word (6 - i)) :=
  ⟨by rw [← pow_add, Nat.add_sub_of_le hi, slZeta1_pow_six], by simp; omega,
    isPositiveDehnWord_append.mpr
      ⟨isPositiveDehnWord_slZeta1Word i, isPositiveDehnWord_slZeta1Word (6 - i)⟩⟩

/-- 4d SCFT pair `(ζ₂^i, ζ₂^(4 - i))`: total monodromy `1` and positive word length `12`. -/
theorem scft_pair_zeta2 {i : ℕ} (hi : i ≤ 4) :
    slZeta2 ^ i * slZeta2 ^ (4 - i) = 1 ∧ (slZeta2Word i ++ slZeta2Word (4 - i)).length = 12 ∧
      IsPositiveDehnWord (slZeta2Word i ++ slZeta2Word (4 - i)) :=
  ⟨by rw [← pow_add, Nat.add_sub_of_le hi, slZeta2_pow_four], by simp; omega,
    isPositiveDehnWord_append.mpr
      ⟨isPositiveDehnWord_slZeta2Word i, isPositiveDehnWord_slZeta2Word (4 - i)⟩⟩

/-- Global monodromy identity for 4d asymptotically free `SU(2)`, proved via one braid move and
one iterated Hurwitz move: `τ₁ τ_{22(1)} τ₂⁴ (τ₁ τ₂)³ = 1`. -/
theorem su2_af_identity :
    slTau1 * slConj (slTau2 ^ 2) slTau1 * slTau2 ^ 4 * slZeta1 ^ 3 = 1 := by
  symm
  calc
    (1 : SL(2, ℤ)) = slZeta1 ^ 6 := slZeta1_pow_six.symm
    _ = slTau1 * slTau2 * (slTau1 * slTau2 * slTau1) * slTau2 * slZeta1 ^ 3 := by
      simp only [slZeta1_def, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = slTau1 * slTau2 * (slTau2 * slTau1 * slTau2) * slTau2 * slZeta1 ^ 3 := by
      rw [slTau1_braid_slTau2]
    _ = slTau1 * (slTau2 ^ 2 * slTau1) * slTau2 ^ 2 * slZeta1 ^ 3 := by
      simp only [pow_two, mul_assoc]
    _ = slTau1 * (slConj (slTau2 ^ 2) slTau1 * slTau2 ^ 2) * slTau2 ^ 2 * slZeta1 ^ 3 := by
      rw [hurwitz_move_pow_left slTau2 slTau1 2]
    _ = slTau1 * slConj (slTau2 ^ 2) slTau1 * slTau2 ^ 4 * slZeta1 ^ 3 := by
      simp only [pow_succ, pow_zero, one_mul, mul_assoc]

/-- Bulk-infinity splitting for 4d asymptotically free `SU(2)` with `N_f = 4 - k` (`k ≤ 4`). -/
theorem su2_af_split {k : ℕ} (hk : k ≤ 4) :
    (slTau1 * slConj (slTau2 ^ 2) slTau1 * slTau2 ^ (4 - k)) * (slTau2 ^ k * slZeta1 ^ 3) = 1 ∧
      ([slTau1, slConj (slTau2 ^ 2) slTau1] ++ List.replicate (4 - k) slTau2 ++
        slIkStarWord k).length = 12 ∧
      IsPositiveDehnWord ([slTau1, slConj (slTau2 ^ 2) slTau1] ++
        List.replicate (4 - k) slTau2 ++ slIkStarWord k) := by
  refine ⟨?_, by simp; omega, ?_⟩
  · calc
      (slTau1 * slConj (slTau2 ^ 2) slTau1 * slTau2 ^ (4 - k)) * (slTau2 ^ k * slZeta1 ^ 3)
        = slTau1 * slConj (slTau2 ^ 2) slTau1 * (slTau2 ^ (4 - k) * slTau2 ^ k) * slZeta1 ^ 3 := by
          simp only [mul_assoc]
      _ = slTau1 * slConj (slTau2 ^ 2) slTau1 * slTau2 ^ 4 * slZeta1 ^ 3 := by
          rw [← pow_add, Nat.sub_add_cancel hk]
      _ = 1 := su2_af_identity
  · simp [isPositiveDehnTwist_slTau1,
      isPositiveDehnTwist_slConj (slTau2 ^ 2) isPositiveDehnTwist_slTau1,
      isPositiveDehnWord_replicate (4 - k) isPositiveDehnTwist_slTau2,
      isPositiveDehnWord_slIkStarWord k]

/-- Homology class of the second vanishing cycle of pure `SU(2)`: `22([1]) = [1] + 2[2]`. -/
theorem su2_pure_vanishing_cycle :
    ((slTau2 ^ 2 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ ![1, 0] = ![1, 2] := by
  rw [coe_slTau2_pow]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `τ_{22(1)} = slConj (slTau2 ^ 2) slTau1` is the Dehn twist transvection along `![1, 2]`. -/
theorem su2_pure_twist_transvection (v : Fin 2 → ℤ) :
    (slConj (slTau2 ^ 2) slTau1 : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v =
      rankOneTransvection ![1, 2] v := by
  rw [← su2_pure_vanishing_cycle]
  exact slConj_mulVec_transvection slTau1_mulVec_eq_transvection (slTau2 ^ 2) v

/-- Intersection pairing of the pure `SU(2)` vanishing cycles `[1]` and `[1] + 2[2]` is `2`. -/
theorem su2_pure_bps_pairing : rankOnePairing ![1, 0] ![1, 2] = 2 := by simp [rankOnePairing_def]

/-- 5d KK (`I₉`) global factorization from `(τ₁ τ₂)⁶ = 1` via braid and Hurwitz moves:
`τ_{1²(2)} τ_{1⁵(2)} τ_{1⁸(2)} τ₁⁹ = 1`. -/
theorem kk5d_I9_identity :
    slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
      slConj (slTau1 ^ 8) slTau2 * slTau1 ^ 9 = 1 := by
  symm
  have hbraid :
      slZeta1 ^ 6 = (slTau1 ^ 2 * slTau2) * slTau1 ^ 3 * slTau2 * slTau1 ^ 3 * slTau2 * slTau1 := by
    calc slZeta1 ^ 6 = (slTau1 * (slTau2 * slTau1 * slTau2)) *
          (slTau1 * (slTau2 * slTau1 * slTau2)) * (slTau1 * (slTau2 * slTau1 * slTau2)) := by
            simp only [slZeta1_def, pow_succ, pow_zero, one_mul, mul_assoc]
      _ = (slTau1 ^ 2 * slTau2) * slTau1 ^ 3 * slTau2 * slTau1 ^ 3 * slTau2 * slTau1 := by
            rw [← slTau1_braid_slTau2]; simp only [pow_succ, pow_zero, one_mul, mul_assoc]
  calc
    (1 : SL(2, ℤ)) = slZeta1 ^ 6 := slZeta1_pow_six.symm
    _ = (slTau1 ^ 2 * slTau2) * slTau1 ^ 3 * slTau2 * slTau1 ^ 3 * slTau2 * slTau1 := hbraid
    _ = slConj (slTau1 ^ 2) slTau2 * (slTau1 ^ 5 * slTau2) * slTau1 ^ 3 * slTau2 * slTau1 := by
      rw [hurwitz_move_pow_left slTau1 slTau2 2]
      simp only [show (5 : ℕ) = 2 + 3 by norm_num, pow_add, mul_assoc]
    _ = slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
          (slTau1 ^ 8 * slTau2) * slTau1 := by
      rw [hurwitz_move_pow_left slTau1 slTau2 5]
      simp only [show (8 : ℕ) = 5 + 3 by norm_num, pow_add, mul_assoc]
    _ = slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
          slConj (slTau1 ^ 8) slTau2 * slTau1 ^ 9 := by
      rw [hurwitz_move_pow_left slTau1 slTau2 8]
      simp only [show (9 : ℕ) = 8 + 1 by norm_num, pow_add, pow_one, mul_assoc]

/-- Positive word summary (length `3 + 9 = 12`) and `I_k` (`k ≤ 9`) split for 5d KK theory. -/
theorem kk5d_Ik_split {k : ℕ} (hk : k ≤ 9) :
    (slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
        slConj (slTau1 ^ 8) slTau2 * slTau1 ^ (9 - k)) * slTau1 ^ k = 1 ∧
      ([slConj (slTau1 ^ 2) slTau2, slConj (slTau1 ^ 5) slTau2, slConj (slTau1 ^ 8) slTau2] ++
        slIkWord 9).length = 12 ∧
      IsPositiveDehnWord ([slConj (slTau1 ^ 2) slTau2, slConj (slTau1 ^ 5) slTau2,
        slConj (slTau1 ^ 8) slTau2] ++ slIkWord 9) := by
  refine ⟨?_, by simp,
    by simp [isPositiveDehnTwist_slConj _ isPositiveDehnTwist_slTau2,
      isPositiveDehnWord_slIkWord 9]⟩
  calc
    (slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
        slConj (slTau1 ^ 8) slTau2 * slTau1 ^ (9 - k)) * slTau1 ^ k
      = slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
          slConj (slTau1 ^ 8) slTau2 * (slTau1 ^ (9 - k) * slTau1 ^ k) := by simp only [mul_assoc]
    _ = slConj (slTau1 ^ 2) slTau2 * slConj (slTau1 ^ 5) slTau2 *
          slConj (slTau1 ^ 8) slTau2 * slTau1 ^ 9 := by rw [← pow_add, Nat.sub_add_cancel hk]
    _ = 1 := kk5d_I9_identity

/-- 6d KK global factorization `(τ₁ τ₂)⁶ = 1` of positive word length `12`. -/
theorem kk6d_identity :
    slZeta1 ^ 6 = 1 ∧ (slZeta1Word 6).prod = 1 ∧ (slZeta1Word 6).length = 12 ∧
      IsPositiveDehnWord (slZeta1Word 6) :=
  ⟨slZeta1_pow_six, by simp [slZeta1_pow_six], by simp, isPositiveDehnWord_slZeta1Word 6⟩

/-- `𝒩 = 2*` realization of `I₀*` as `I₄ I₁²`:
`τ₁ (τ₂ τ₁ τ₂) τ₁ τ₂ = (τ₁² τ₂) τ₁² τ₂ = τ_{1²(2)} τ₁⁴ τ₂`. -/
theorem n2star_I4_I1_sq :
    slZeta1 ^ 3 = slConj (slTau1 ^ 2) slTau2 * slTau1 ^ 4 * slTau2 := by
  calc
    slZeta1 ^ 3 = slTau1 * (slTau2 * slTau1 * slTau2) * slTau1 * slTau2 := by
      simp only [slZeta1_def, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = slTau1 * (slTau1 * slTau2 * slTau1) * slTau1 * slTau2 := by rw [← slTau1_braid_slTau2]
    _ = (slTau1 ^ 2 * slTau2) * slTau1 ^ 2 * slTau2 := by simp only [pow_two, mul_assoc]
    _ = (slConj (slTau1 ^ 2) slTau2 * slTau1 ^ 2) * slTau1 ^ 2 * slTau2 := by
      rw [hurwitz_move_pow_left slTau1 slTau2 2]
    _ = slConj (slTau1 ^ 2) slTau2 * slTau1 ^ 4 * slTau2 := by
      simp only [show (4 : ℕ) = 2 + 2 by norm_num, pow_add, mul_assoc]

/-- Positive word summary for the `I₄ I₁²` realization of `I₀*` (length `6`). -/
theorem n2star_I4_I1_sq_word :
    ([slConj (slTau1 ^ 2) slTau2] ++ slIkWord 4 ++ [slTau2]).prod = slZeta1 ^ 3 ∧
      ([slConj (slTau1 ^ 2) slTau2] ++ slIkWord 4 ++ [slTau2]).length = 6 ∧
      IsPositiveDehnWord ([slConj (slTau1 ^ 2) slTau2] ++ slIkWord 4 ++ [slTau2]) :=
  ⟨by simp [n2star_I4_I1_sq, mul_assoc], by simp,
    by simp [isPositiveDehnTwist_slConj _ isPositiveDehnTwist_slTau2,
      isPositiveDehnWord_slIkWord 4, isPositiveDehnTwist_slTau2]⟩

/-- `𝒩 = 2*` realization of `I₀*` as `I₂³`:
`τ₁ (τ₂ τ₁ τ₂) τ₁ τ₂ = τ₁² (τ₂ τ₁²) τ₂ = τ₁² τ_{2(1)}² τ₂²`. -/
theorem n2star_I2_cube :
    slZeta1 ^ 3 = slTau1 ^ 2 * (slConj slTau2 slTau1) ^ 2 * slTau2 ^ 2 := by
  calc
    slZeta1 ^ 3 = slTau1 * (slTau2 * slTau1 * slTau2) * slTau1 * slTau2 := by
      simp only [slZeta1_def, pow_succ, pow_zero, one_mul, mul_assoc]
    _ = slTau1 * (slTau1 * slTau2 * slTau1) * slTau1 * slTau2 := by rw [← slTau1_braid_slTau2]
    _ = slTau1 ^ 2 * (slTau2 * slTau1 ^ 2) * slTau2 := by simp only [pow_two, mul_assoc]
    _ = slTau1 ^ 2 * (slConj slTau2 (slTau1 ^ 2) * slTau2) * slTau2 := by
      rw [hurwitz_move_left slTau2 (slTau1 ^ 2)]
    _ = slTau1 ^ 2 * (slConj slTau2 slTau1) ^ 2 * slTau2 ^ 2 := by
      rw [slConj_pow]; simp only [pow_two, mul_assoc]

/-- Positive word summary for the `I₂³` realization of `I₀*` (length `6`). -/
theorem n2star_I2_cube_word :
    (slIkWord 2 ++ List.replicate 2 (slConj slTau2 slTau1) ++ List.replicate 2 slTau2).prod =
        slZeta1 ^ 3 ∧
      (slIkWord 2 ++ List.replicate 2 (slConj slTau2 slTau1) ++ List.replicate 2 slTau2).length =
        6 ∧
      IsPositiveDehnWord
        (slIkWord 2 ++ List.replicate 2 (slConj slTau2 slTau1) ++ List.replicate 2 slTau2) := by
  refine ⟨?_, by simp, ?_⟩
  · rw [List.prod_append, List.prod_append, slIkWord_prod, List.prod_replicate,
      List.prod_replicate, ← n2star_I2_cube]
  · exact isPositiveDehnWord_append.mpr ⟨isPositiveDehnWord_append.mpr
      ⟨isPositiveDehnWord_slIkWord 2,
        isPositiveDehnWord_replicate 2 (isPositiveDehnTwist_slConj slTau2
          isPositiveDehnTwist_slTau1)⟩,
      isPositiveDehnWord_replicate 2 isPositiveDehnTwist_slTau2⟩

end Papers.arxiv_2311_15986
