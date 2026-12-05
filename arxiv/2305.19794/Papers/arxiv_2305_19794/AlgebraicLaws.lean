module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daizhan Cheng, "From DK-STP to Non-square
   General Linear Algebras and General Linear Groups", arXiv:2305.19794 (v1),
   https://arxiv.org/abs/2305.19794. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19794.Defs
public import Papers.arxiv_2305_19794.BlockBridge

/-!
# Algebraic Laws and Iterated Powers for Dimension-Keeping STPs

Formalizes Section 3 and Appendix-1 iterated DK-STP powers of Daizhan Cheng, *From DK-STP to
Non-square General Linear Algebras and General Linear Groups*, `arXiv:2305.19794v1`
(`DKSTP-2.tex`, lines 659–752 and 2985–2992), under standard Lean
axioms.

## Main declarations

* `weightedDkStp_add_left`, `weightedDkStp_add_right`, `weightedDkStp_assoc`, `dkStp_add_left`,
  `dkStp_add_right`, `dkStp_assoc`, `weightedRightDkStp_assoc`, `rightDkStp_assoc`:
  distributivity, scalar homogeneity, negation laws, and associativity for all four DK-STPs.
* `weightedDkStp_mul_assoc`, `mul_weightedDkStp_assoc`, `mul_weightedDkStp_mul`,
  `dkStpVec_mulVec`, `weightedDkStpVec_assoc`: mixed classical-matrix / DK-STP associativity and
  matrix-vector action associativity.
* `weightedDkPow`, `dkPow`, `weightedRightDkPow`, `rightDkPow`: iterated DK-STP powers and
  square-restriction power identities.

## Source correspondence

* Section 3 (Proposition 3.1, Remark 3.2, Proposition 3.3, Remark 3.4): distributivity,
  associativity, mixed matrix-DK-STP and matrix-vector associativity across `dkStp`, `rightDkStp`,
  `weightedDkStp`, and `weightedRightDkStp`.
* Appendix-1 (`A^{<k>}`, `A^{(k)}`, `A^{<k>_w}`, `A^{(k)_w}`): `dkPow`, `rightDkPow`,
  `weightedDkPow`, `weightedRightDkPow`, and bridge-power identities.
-/

public section

namespace Papers.arxiv_2305_19794

open Matrix

section AlgebraicLaws
variable {m n p q r s : ℕ}

section SemiringLaws
variable {R : Type*} [CommSemiring R] (w : WeightFamily R)
variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
variable (C : Matrix (Fin r) (Fin s) R)
@[simp, grind =] theorem weightedDkStp_zero_left :
    weightedDkStp w (0 : Matrix (Fin m) (Fin n) R) B = 0 := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.zero_mul, Matrix.zero_mul]
@[simp, grind =] theorem weightedDkStp_zero_right :
    weightedDkStp w A (0 : Matrix (Fin p) (Fin q) R) = 0 := by
  rw [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_zero]
@[simp, grind =] theorem dkStp_zero_left : dkStp (0 : Matrix (Fin m) (Fin n) R) B = 0 := by
  rw [dkStp_def]; exact weightedDkStp_zero_left (onesWeightFamily R) B
@[simp, grind =] theorem dkStp_zero_right : dkStp A (0 : Matrix (Fin p) (Fin q) R) = 0 := by
  rw [dkStp_def]; exact weightedDkStp_zero_right (onesWeightFamily R) A
@[simp, grind =] theorem weightedRightDkStp_zero_left :
    weightedRightDkStp w (0 : Matrix (Fin m) (Fin n) R) B = 0 := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.zero_mul, Matrix.zero_mul]
@[simp, grind =] theorem weightedRightDkStp_zero_right :
    weightedRightDkStp w A (0 : Matrix (Fin p) (Fin q) R) = 0 := by
  rw [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_zero]
@[simp, grind =] theorem rightDkStp_zero_left :
    rightDkStp (0 : Matrix (Fin m) (Fin n) R) B = 0 := by
  rw [rightDkStp_def]; exact weightedRightDkStp_zero_left (onesWeightFamily R) B
@[simp, grind =] theorem rightDkStp_zero_right :
    rightDkStp A (0 : Matrix (Fin p) (Fin q) R) = 0 := by
  rw [rightDkStp_def]; exact weightedRightDkStp_zero_right (onesWeightFamily R) A
/-- Left distributivity of `weightedDkStp`. -/
theorem weightedDkStp_add_right (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    weightedDkStp w A (B₁ + B₂) = weightedDkStp w A B₁ + weightedDkStp w A B₂ := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_add]
/-- Right distributivity of `weightedDkStp`. -/
theorem weightedDkStp_add_left (A₁ A₂ : Matrix (Fin m) (Fin n) R) :
    weightedDkStp w (A₁ + A₂) B = weightedDkStp w A₁ B + weightedDkStp w A₂ B := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.add_mul]
/-- Left distributivity of `dkStp`. -/
theorem dkStp_add_right (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    dkStp A (B₁ + B₂) = dkStp A B₁ + dkStp A B₂ := by
  simp only [dkStp_def]; exact weightedDkStp_add_right (onesWeightFamily R) A B₁ B₂
/-- Right distributivity of `dkStp`. -/
theorem dkStp_add_left (A₁ A₂ : Matrix (Fin m) (Fin n) R) :
    dkStp (A₁ + A₂) B = dkStp A₁ B + dkStp A₂ B := by
  simp only [dkStp_def]; exact weightedDkStp_add_left (onesWeightFamily R) B A₁ A₂
/-- Left distributivity of `weightedRightDkStp`. -/
theorem weightedRightDkStp_add_right (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    weightedRightDkStp w A (B₁ + B₂) = weightedRightDkStp w A B₁ + weightedRightDkStp w A B₂ := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_add]
/-- Right distributivity of `weightedRightDkStp`. -/
theorem weightedRightDkStp_add_left (A₁ A₂ : Matrix (Fin m) (Fin n) R) :
    weightedRightDkStp w (A₁ + A₂) B = weightedRightDkStp w A₁ B + weightedRightDkStp w A₂ B := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.add_mul]
/-- Left distributivity of `rightDkStp`. -/
theorem rightDkStp_add_right (B₁ B₂ : Matrix (Fin p) (Fin q) R) :
    rightDkStp A (B₁ + B₂) = rightDkStp A B₁ + rightDkStp A B₂ := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_add_right (onesWeightFamily R) A B₁ B₂
/-- Right distributivity of `rightDkStp`. -/
theorem rightDkStp_add_left (A₁ A₂ : Matrix (Fin m) (Fin n) R) :
    rightDkStp (A₁ + A₂) B = rightDkStp A₁ B + rightDkStp A₂ B := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_add_left (onesWeightFamily R) B A₁ A₂
/-- Left scalar homogeneity of `weightedDkStp`. -/
theorem smul_weightedDkStp (c : R) : weightedDkStp w (c • A) B = c • weightedDkStp w A B := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.smul_mul]
/-- Right scalar homogeneity of `weightedDkStp`. -/
theorem weightedDkStp_smul (c : R) : weightedDkStp w A (c • B) = c • weightedDkStp w A B := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_smul]
/-- Left scalar homogeneity of `dkStp`. -/
theorem smul_dkStp (c : R) : dkStp (c • A) B = c • dkStp A B := by
  simp only [dkStp_def]; exact smul_weightedDkStp (onesWeightFamily R) A B c
/-- Right scalar homogeneity of `dkStp`. -/
theorem dkStp_smul (c : R) : dkStp A (c • B) = c • dkStp A B := by
  simp only [dkStp_def]; exact weightedDkStp_smul (onesWeightFamily R) A B c
/-- Left scalar homogeneity of `weightedRightDkStp`. -/
theorem smul_weightedRightDkStp (c : R) :
    weightedRightDkStp w (c • A) B = c • weightedRightDkStp w A B := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.smul_mul]
/-- Right scalar homogeneity of `weightedRightDkStp`. -/
theorem weightedRightDkStp_smul (c : R) :
    weightedRightDkStp w A (c • B) = c • weightedRightDkStp w A B := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_smul]
/-- Left scalar homogeneity of `rightDkStp`. -/
theorem smul_rightDkStp (c : R) : rightDkStp (c • A) B = c • rightDkStp A B := by
  simp only [rightDkStp_def]; exact smul_weightedRightDkStp (onesWeightFamily R) A B c
/-- Right scalar homogeneity of `rightDkStp`. -/
theorem rightDkStp_smul (c : R) : rightDkStp A (c • B) = c • rightDkStp A B := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_smul (onesWeightFamily R) A B c
/-- Associativity of `weightedDkStp`. -/
theorem weightedDkStp_assoc :
    weightedDkStp w (weightedDkStp w A B) C = weightedDkStp w A (weightedDkStp w B C) := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_assoc]
/-- Associativity of `dkStp`. -/
theorem dkStp_assoc : dkStp (dkStp A B) C = dkStp A (dkStp B C) := by
  simp only [dkStp_def]; exact weightedDkStp_assoc (onesWeightFamily R) A B C
/-- Associativity of `weightedRightDkStp`. -/
theorem weightedRightDkStp_assoc :
    weightedRightDkStp w (weightedRightDkStp w A B) C =
      weightedRightDkStp w A (weightedRightDkStp w B C) := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_assoc]
/-- Associativity of `rightDkStp`. -/
theorem rightDkStp_assoc : rightDkStp (rightDkStp A B) C = rightDkStp A (rightDkStp B C) := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_assoc (onesWeightFamily R) A B C
/-- Action associativity for `weightedDkStpVec`. -/
theorem weightedDkStpVec_assoc (x : Fin r → R) :
    weightedDkStpVec w (weightedDkStp w A B) x = weightedDkStpVec w A (weightedDkStpVec w B x) := by
  simp only [weightedDkStpVec_eq_mulVec, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    mulVec_mulVec, Matrix.mul_assoc]
/-- Action associativity `dkStpVec (dkStp A B) x = dkStpVec A (dkStpVec B x)`. -/
theorem dkStpVec_assoc (x : Fin r → R) : dkStpVec (dkStp A B) x = dkStpVec A (dkStpVec B x) := by
  simp only [dkStpVec_def, dkStp_def]
  exact weightedDkStpVec_assoc (onesWeightFamily R) A B x
/-- Action associativity for `weightedRightDkStpVec`. -/
theorem weightedRightDkStpVec_assoc (x : Fin r → R) :
    weightedRightDkStpVec w (weightedRightDkStp w A B) x =
      weightedRightDkStpVec w A (weightedRightDkStpVec w B x) := by
  simp only [weightedRightDkStpVec_eq_mulVec, weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    mulVec_mulVec, Matrix.mul_assoc]
/-- Action associativity for `rightDkStpVec`. -/
theorem rightDkStpVec_assoc (x : Fin r → R) :
    rightDkStpVec (rightDkStp A B) x = rightDkStpVec A (rightDkStpVec B x) := by
  simp only [rightDkStpVec_def, rightDkStp_def]
  exact weightedRightDkStpVec_assoc (onesWeightFamily R) A B x
/-- Mixed associativity `weightedDkStp w A (B * C) = weightedDkStp w A B * C`. -/
theorem weightedDkStp_mul_assoc (C' : Matrix (Fin q) (Fin r) R) :
    weightedDkStp w A (B * C') = weightedDkStp w A B * C' := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_assoc]
/-- Mixed vector associativity `weightedDkStpVec w A (B *ᵥ x) = weightedDkStp w A B *ᵥ x`. -/
theorem weightedDkStpVec_mulVec (x : Fin q → R) :
    weightedDkStpVec w A (B *ᵥ x) = weightedDkStp w A B *ᵥ x := by
  simp only [weightedDkStpVec_eq_mulVec, weightedDkStp_eq_mul_weightedBridgeLeft_mul,
    mulVec_mulVec, Matrix.mul_assoc]
/-- Mixed vector associativity `dkStpVec A (B *ᵥ x) = dkStp A B *ᵥ x`. -/
theorem dkStpVec_mulVec (x : Fin q → R) : dkStpVec A (B *ᵥ x) = dkStp A B *ᵥ x := by
  simp only [dkStpVec_def, dkStp_def]; exact weightedDkStpVec_mulVec (onesWeightFamily R) A B x
/-- Mixed associativity `weightedDkStp w (A * B) C = A * weightedDkStp w B C`. -/
theorem mul_weightedDkStp_assoc (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R) :
    weightedDkStp w (A * B') C' = A * weightedDkStp w B' C' := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_assoc]
/-- Mixed associativity `weightedDkStp w (A * B) (C * D) = A * weightedDkStp w B C * D`. -/
theorem mul_weightedDkStp_mul (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R)
    (D : Matrix (Fin r) (Fin s) R) :
    weightedDkStp w (A * B') (C' * D) = A * weightedDkStp w B' C' * D := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_assoc]
/-- Mixed associativity `dkStp A (B * C) = dkStp A B * C`. -/
theorem dkStp_mul_assoc (C' : Matrix (Fin q) (Fin r) R) : dkStp A (B * C') = dkStp A B * C' := by
  simp only [dkStp_def]; exact weightedDkStp_mul_assoc (onesWeightFamily R) A B C'
/-- Mixed associativity `dkStp (A * B) C = A * dkStp B C`. -/
theorem mul_dkStp_assoc (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R) :
    dkStp (A * B') C' = A * dkStp B' C' := by
  simp only [dkStp_def]; exact mul_weightedDkStp_assoc (onesWeightFamily R) A B' C'
/-- Mixed associativity `dkStp (A * B) (C * D) = A * dkStp B C * D`. -/
theorem mul_dkStp_mul (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R)
    (D : Matrix (Fin r) (Fin s) R) : dkStp (A * B') (C' * D) = A * dkStp B' C' * D := by
  simp only [dkStp_def]; exact mul_weightedDkStp_mul (onesWeightFamily R) A B' C' D
/-- Mixed associativity `weightedRightDkStp w A (B * C) = weightedRightDkStp w A B * C`. -/
theorem weightedRightDkStp_mul_assoc (C' : Matrix (Fin q) (Fin r) R) :
    weightedRightDkStp w A (B * C') = weightedRightDkStp w A B * C' := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_assoc]
/-- Mixed vector associativity for `weightedRightDkStpVec`. -/
theorem weightedRightDkStpVec_mulVec (x : Fin q → R) :
    weightedRightDkStpVec w A (B *ᵥ x) = weightedRightDkStp w A B *ᵥ x := by
  simp only [weightedRightDkStpVec_eq_mulVec, weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
    mulVec_mulVec, Matrix.mul_assoc]
/-- Mixed vector associativity `rightDkStpVec A (B *ᵥ x) = rightDkStp A B *ᵥ x`. -/
theorem rightDkStpVec_mulVec (x : Fin q → R) :
    rightDkStpVec A (B *ᵥ x) = rightDkStp A B *ᵥ x := by
  simp only [rightDkStpVec_def, rightDkStp_def]
  exact weightedRightDkStpVec_mulVec (onesWeightFamily R) A B x
/-- Mixed associativity `weightedRightDkStp w (A * B) C = A * weightedRightDkStp w B C`. -/
theorem mul_weightedRightDkStp_assoc (B' : Matrix (Fin n) (Fin p) R)
    (C' : Matrix (Fin q) (Fin r) R) :
    weightedRightDkStp w (A * B') C' = A * weightedRightDkStp w B' C' := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_assoc]
/-- Mixed associativity for `weightedRightDkStp` with outer matrix products. -/
theorem mul_weightedRightDkStp_mul (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R)
    (D : Matrix (Fin r) (Fin s) R) :
    weightedRightDkStp w (A * B') (C' * D) = A * weightedRightDkStp w B' C' * D := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_assoc]
/-- Mixed associativity `rightDkStp A (B * C) = rightDkStp A B * C`. -/
theorem rightDkStp_mul_assoc (C' : Matrix (Fin q) (Fin r) R) :
    rightDkStp A (B * C') = rightDkStp A B * C' := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_mul_assoc (onesWeightFamily R) A B C'
/-- Mixed associativity `rightDkStp (A * B) C = A * rightDkStp B C`. -/
theorem mul_rightDkStp_assoc (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R) :
    rightDkStp (A * B') C' = A * rightDkStp B' C' := by
  simp only [rightDkStp_def]; exact mul_weightedRightDkStp_assoc (onesWeightFamily R) A B' C'
/-- Mixed associativity `rightDkStp (A * B) (C * D) = A * rightDkStp B C * D`. -/
theorem mul_rightDkStp_mul (B' : Matrix (Fin n) (Fin p) R) (C' : Matrix (Fin q) (Fin r) R)
    (D : Matrix (Fin r) (Fin s) R) : rightDkStp (A * B') (C' * D) = A * rightDkStp B' C' * D := by
  simp only [rightDkStp_def]; exact mul_weightedRightDkStp_mul (onesWeightFamily R) A B' C' D
end SemiringLaws

section RingLaws
variable {R : Type*} [CommRing R] (w : WeightFamily R)
variable (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin p) (Fin q) R)
@[simp, grind =] theorem weightedDkStp_neg_left :
    weightedDkStp w (-A) B = -weightedDkStp w A B := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.neg_mul]
@[simp, grind =] theorem weightedDkStp_neg_right :
    weightedDkStp w A (-B) = -weightedDkStp w A B := by
  simp only [weightedDkStp_eq_mul_weightedBridgeLeft_mul, Matrix.mul_neg]
@[simp, grind =] theorem dkStp_neg_left : dkStp (-A) B = -dkStp A B := by
  simp only [dkStp_def]; exact weightedDkStp_neg_left (onesWeightFamily R) A B
@[simp, grind =] theorem dkStp_neg_right : dkStp A (-B) = -dkStp A B := by
  simp only [dkStp_def]; exact weightedDkStp_neg_right (onesWeightFamily R) A B
@[simp, grind =] theorem weightedRightDkStp_neg_left :
    weightedRightDkStp w (-A) B = -weightedRightDkStp w A B := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.neg_mul]
@[simp, grind =] theorem weightedRightDkStp_neg_right :
    weightedRightDkStp w A (-B) = -weightedRightDkStp w A B := by
  simp only [weightedRightDkStp_eq_mul_weightedBridgeRight_mul, Matrix.mul_neg]
@[simp, grind =] theorem rightDkStp_neg_left : rightDkStp (-A) B = -rightDkStp A B := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_neg_left (onesWeightFamily R) A B
@[simp, grind =] theorem rightDkStp_neg_right : rightDkStp A (-B) = -rightDkStp A B := by
  simp only [rightDkStp_def]; exact weightedRightDkStp_neg_right (onesWeightFamily R) A B
end RingLaws

section DkPowers
variable {R : Type*} [Semiring R] (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)
/-- Iterated weighted left DK-STP power `A^{<k>_w}` (`0 ↦ 0`, `1 ↦ A`,
`k + 2 ↦ A^{<k+1>_w} ⋉_w A`). -/
def weightedDkPow : ℕ → Matrix (Fin m) (Fin n) R
  | 0 => 0
  | 1 => A
  | k + 2 => weightedDkStp w (weightedDkPow (k + 1)) A
@[simp, grind =] theorem weightedDkPow_zero : weightedDkPow w A 0 = 0 := by rfl
@[simp, grind =] theorem weightedDkPow_one : weightedDkPow w A 1 = A := by rfl
@[simp, grind =] theorem weightedDkPow_succ_succ (k : ℕ) :
    weightedDkPow w A (k + 2) = weightedDkStp w (weightedDkPow w A (k + 1)) A := by rfl
/-- Iterated left DK-STP power `A^{<k>}`. -/
def dkPow (k : ℕ) : Matrix (Fin m) (Fin n) R := weightedDkPow (onesWeightFamily R) A k
/-- Definitional expansion of `dkPow`. -/
theorem dkPow_def (k : ℕ) : dkPow A k = weightedDkPow (onesWeightFamily R) A k := by rfl
@[simp, grind =] theorem dkPow_zero : dkPow A 0 = 0 := by rfl
@[simp, grind =] theorem dkPow_one : dkPow A 1 = A := by rfl
@[simp, grind =] theorem dkPow_succ_succ (k : ℕ) :
    dkPow A (k + 2) = dkStp (dkPow A (k + 1)) A := by
  rw [dkPow_def, dkPow_def, dkStp_def, weightedDkPow_succ_succ]
/-- Iterated weighted right DK-STP power `A^{(k)_w}`. -/
def weightedRightDkPow : ℕ → Matrix (Fin m) (Fin n) R
  | 0 => 0
  | 1 => A
  | k + 2 => weightedRightDkStp w (weightedRightDkPow (k + 1)) A
@[simp, grind =] theorem weightedRightDkPow_zero : weightedRightDkPow w A 0 = 0 := by rfl
@[simp, grind =] theorem weightedRightDkPow_one : weightedRightDkPow w A 1 = A := by rfl
@[simp, grind =] theorem weightedRightDkPow_succ_succ (k : ℕ) :
    weightedRightDkPow w A (k + 2) = weightedRightDkStp w (weightedRightDkPow w A (k + 1)) A := by
  rfl
/-- Iterated right DK-STP power `A^{(k)}`. -/
def rightDkPow (k : ℕ) : Matrix (Fin m) (Fin n) R := weightedRightDkPow (onesWeightFamily R) A k
/-- Definitional expansion of `rightDkPow`. -/
theorem rightDkPow_def (k : ℕ) : rightDkPow A k = weightedRightDkPow (onesWeightFamily R) A k := by
  rfl
@[simp, grind =] theorem rightDkPow_zero : rightDkPow A 0 = 0 := by rfl
@[simp, grind =] theorem rightDkPow_one : rightDkPow A 1 = A := by rfl
@[simp, grind =] theorem rightDkPow_succ_succ (k : ℕ) :
    rightDkPow A (k + 2) = rightDkStp (rightDkPow A (k + 1)) A := by
  rw [rightDkPow_def, rightDkPow_def, rightDkStp_def, weightedRightDkPow_succ_succ]
end DkPowers

section DkPowerIdentities
variable {R : Type*} [CommSemiring R] (w : WeightFamily R) (A : Matrix (Fin m) (Fin n) R)
/-- Bridge power identity `weightedDkPow w A (k + 1) = (A * weightedBridgeLeft w n m) ^ k * A`. -/
theorem weightedDkPow_succ_eq_pow_mul (k : ℕ) :
    weightedDkPow w A (k + 1) = (A * weightedBridgeLeft w n m) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [weightedDkPow_succ_succ, ih, weightedDkStp_eq_mul_weightedBridgeLeft_mul, pow_succ]
    simp only [Matrix.mul_assoc]
/-- Square-restriction power identity for `weightedDkPow`. -/
theorem weightedDkPow_succ_mul_bridge (k : ℕ) :
    weightedDkPow w A (k + 1) * weightedBridgeLeft w n m =
      (A * weightedBridgeLeft w n m) ^ (k + 1) := by
  rw [weightedDkPow_succ_eq_pow_mul, Matrix.mul_assoc, ← pow_succ]
/-- Bridge power identity `dkPow A (k + 1) = (A * bridgeLeft n m R) ^ k * A`. -/
theorem dkPow_succ_eq_pow_mul (k : ℕ) : dkPow A (k + 1) = (A * bridgeLeft n m R) ^ k * A := by
  rw [dkPow_def, bridgeLeft_def]; exact weightedDkPow_succ_eq_pow_mul (onesWeightFamily R) A k
/-- Square-restriction power identity for `dkPow`. -/
theorem dkPow_succ_mul_bridge (k : ℕ) :
    dkPow A (k + 1) * bridgeLeft n m R = (A * bridgeLeft n m R) ^ (k + 1) := by
  rw [dkPow_def, bridgeLeft_def]; exact weightedDkPow_succ_mul_bridge (onesWeightFamily R) A k
@[simp, grind =] theorem transpose_weightedDkPow (k : ℕ) :
    (weightedDkPow w A k)ᵀ = weightedDkPow w Aᵀ k := by
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 =>
    rw [weightedDkPow_succ_succ, transpose_weightedDkStp, transpose_weightedDkPow (k + 1),
      weightedDkPow_succ_eq_pow_mul, weightedDkPow_succ_eq_pow_mul,
      weightedDkStp_eq_mul_weightedBridgeLeft_mul, pow_succ']
    simp only [Matrix.mul_assoc]
@[simp, grind =] theorem transpose_dkPow (k : ℕ) : (dkPow A k)ᵀ = dkPow Aᵀ k := by
  simp only [dkPow_def]; exact transpose_weightedDkPow (onesWeightFamily R) A k
/-- Right bridge power identity for `weightedRightDkPow`. -/
theorem weightedRightDkPow_succ_eq_pow_mul (k : ℕ) :
    weightedRightDkPow w A (k + 1) = (A * weightedBridgeRight w n m) ^ k * A := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [weightedRightDkPow_succ_succ, ih, weightedRightDkStp_eq_mul_weightedBridgeRight_mul,
      pow_succ]
    simp only [Matrix.mul_assoc]
/-- Right square-restriction power identity for `weightedRightDkPow`. -/
theorem weightedRightDkPow_succ_mul_bridge (k : ℕ) :
    weightedRightDkPow w A (k + 1) * weightedBridgeRight w n m =
      (A * weightedBridgeRight w n m) ^ (k + 1) := by
  rw [weightedRightDkPow_succ_eq_pow_mul, Matrix.mul_assoc, ← pow_succ]
/-- Right bridge power identity `rightDkPow A (k + 1) = (A * bridgeRight n m R) ^ k * A`. -/
theorem rightDkPow_succ_eq_pow_mul (k : ℕ) :
    rightDkPow A (k + 1) = (A * bridgeRight n m R) ^ k * A := by
  rw [rightDkPow_def, bridgeRight_def]
  exact weightedRightDkPow_succ_eq_pow_mul (onesWeightFamily R) A k
/-- Right square-restriction power identity for `rightDkPow`. -/
theorem rightDkPow_succ_mul_bridge (k : ℕ) :
    rightDkPow A (k + 1) * bridgeRight n m R = (A * bridgeRight n m R) ^ (k + 1) := by
  rw [rightDkPow_def, bridgeRight_def]
  exact weightedRightDkPow_succ_mul_bridge (onesWeightFamily R) A k
end DkPowerIdentities

end AlgebraicLaws

end Papers.arxiv_2305_19794
