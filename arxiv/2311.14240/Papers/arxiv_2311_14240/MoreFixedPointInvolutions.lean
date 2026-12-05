module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anitha G, P Vanchinathan, "Involutary
   pemutations over finite fields given by trinomials and quadrinomials", arXiv:2311.14240v1,
   https://arxiv.org/abs/2311.14240v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_14240.Basic

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.Finite.EulerCriterion

/-!
# Involutory Quadrinomials with $(q + 1)/2$ Fixed Points

This module formalizes Section 1 (`\label{t3}`) and Section 3 (proof and cycle-type remark) of
Anitha G and P Vanchinathan, *Involutary pemutations over finite fields given by trinomials and
quadrinomials* (`arXiv:2311.14240v1`):

1. **First family (`involutionQuadrinomial2A`, Theorem 3(a))**:
   for a finite field $F$ with $q = |F| \equiv 1 \pmod 4$, $d = (q - 1) / 4$, a multiplicative
   generator $g \in F^\times$, and $0 \le i < d$, the quadrinomial
   $f(X) = a_3 X^{3d+1} + a_2 X^{2d+1} + a_1 X^{d+1} + a_0 X$ with
   $a_0 = \frac{(g^{4i+2}+1)^2}{4 g^{4i+2}}$, $a_1 = a_3 = \frac{g^{2(4i+2)}-1}{4 g^{4i+2}}$, and
   $a_2 = \frac{(g^{4i+2}-1)^2}{4 g^{4i+2}}$ fixes $0$ and every non-square in $F^\times$, and
   multiplies nonzero squares by $g^{\pm(4i+2)}$, yielding an involution with $(q + 1)/2$ fixed
   points and cycle type $2^{(q-1)/4} + 1^{(q+1)/2}$.
2. **Second family (`involutionQuadrinomial2B`, Theorem 3(b))**:
   under the same hypotheses, the quadrinomial with
   $a_0 = \frac{(g^{4i+2}+1)^2}{4 g^{4i+2}}$, $a_1 = -a_3 = \frac{g^{2(4i+2)}-1}{4 g^{d+4i+2}}$,
   and $a_2 = 1 - a_0$ fixes all squares in $F$ (including $0$), and multiplies non-squares in
   $F^\times$ by $g^{\pm(4i+2)}$, yielding an involution with $(q + 1)/2$ fixed points and cycle
   type $2^{(q-1)/4} + 1^{(q+1)/2}$.

## Main declarations

- `quadrinomial2ACoeffA0`, `quadrinomial2ACoeffA1`, `quadrinomial2ACoeffA2`,
  `quadrinomial2ACoeffA3`, `involutionQuadrinomial2A`: coefficients and polynomial of
  Theorem 3(a) (`\label{t3}`).
- `eval_involutionQuadrinomial2A_of_not_isSquare`,
  `eval_involutionQuadrinomial2A_of_pow_d_eq_one`,
  `eval_involutionQuadrinomial2A_of_pow_d_eq_neg_one`, `isInvolutivePoly_involutionQuadrinomial2A`,
  `isPermutation_involutionQuadrinomial2A`, `fixedPoint_involutionQuadrinomial2A_iff`,
  `natCard_fixedPoints_involutionQuadrinomial2A`, `cycleType_involutionQuadrinomial2A`:
  piecewise evaluation, involutivity, fixed-point count $(|F| + 1)/2$, and cycle type for
  Theorem 3(a).
- `quadrinomial2BCoeffA0`, `quadrinomial2BCoeffA1`, `quadrinomial2BCoeffA2`,
  `quadrinomial2BCoeffA3`, `involutionQuadrinomial2B`: coefficients and polynomial of
  Theorem 3(b) (`\label{t3}`).
- `eval_involutionQuadrinomial2B_of_isSquare`, `eval_involutionQuadrinomial2B_of_pow_d_eq_g_pow_d`,
  `eval_involutionQuadrinomial2B_of_pow_d_eq_neg_g_pow_d`,
  `isInvolutivePoly_involutionQuadrinomial2B`, `isPermutation_involutionQuadrinomial2B`,
  `fixedPoint_involutionQuadrinomial2B_iff`, `natCard_fixedPoints_involutionQuadrinomial2B`,
  `cycleType_involutionQuadrinomial2B`: piecewise evaluation, involutivity, fixed-point count
  $(|F| + 1)/2$, and cycle type for Theorem 3(b).

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 3 (`\label{t3}`, lines 123–144) and Section 3 proof (lines 240–300):
    `involutionQuadrinomial2A`, `involutionQuadrinomial2B`, and their involutivity and
    fixed-point theorems.
  - Section 3 Remark (lines 303–305): `cycleType_involutionQuadrinomial2A` and
    `cycleType_involutionQuadrinomial2B`.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2311_14240

section Definitions

variable {F : Type*} [Field F]

/-- Coefficient $a_0 = \frac{(g^{4i+2}+1)^2}{4 g^{4i+2}}$ of the quadrinomial in Theorem 3(a). -/
def quadrinomial2ACoeffA0 (g : Fˣ) (i : ℕ) : F :=
  ((g : F) ^ (4 * i + 2) + 1) ^ 2 / (4 * (g : F) ^ (4 * i + 2))

/-- Definitional unfolding of `quadrinomial2ACoeffA0`. -/
theorem quadrinomial2ACoeffA0_def (g : Fˣ) (i : ℕ) :
    quadrinomial2ACoeffA0 g i = ((g : F) ^ (4 * i + 2) + 1) ^ 2 / (4 * (g : F) ^ (4 * i + 2)) :=
  rfl

/-- Coefficient $a_1 = \frac{g^{2(4i+2)}-1}{4 g^{4i+2}}$ of the quadrinomial in Theorem 3(a). -/
def quadrinomial2ACoeffA1 (g : Fˣ) (i : ℕ) : F :=
  ((g : F) ^ (2 * (4 * i + 2)) - 1) / (4 * (g : F) ^ (4 * i + 2))

/-- Definitional unfolding of `quadrinomial2ACoeffA1`. -/
theorem quadrinomial2ACoeffA1_def (g : Fˣ) (i : ℕ) :
    quadrinomial2ACoeffA1 g i = ((g : F) ^ (2 * (4 * i + 2)) - 1) / (4 * (g : F) ^ (4 * i + 2)) :=
  rfl

/-- Coefficient $a_2 = \frac{(g^{4i+2}-1)^2}{4 g^{4i+2}}$ of the quadrinomial in Theorem 3(a). -/
def quadrinomial2ACoeffA2 (g : Fˣ) (i : ℕ) : F :=
  ((g : F) ^ (4 * i + 2) - 1) ^ 2 / (4 * (g : F) ^ (4 * i + 2))

/-- Definitional unfolding of `quadrinomial2ACoeffA2`. -/
theorem quadrinomial2ACoeffA2_def (g : Fˣ) (i : ℕ) :
    quadrinomial2ACoeffA2 g i = ((g : F) ^ (4 * i + 2) - 1) ^ 2 / (4 * (g : F) ^ (4 * i + 2)) :=
  rfl

/-- Coefficient $a_3 = a_1$ of the quadrinomial in Theorem 3(a). -/
def quadrinomial2ACoeffA3 (g : Fˣ) (i : ℕ) : F :=
  quadrinomial2ACoeffA1 g i

/-- Definitional unfolding of `quadrinomial2ACoeffA3`. -/
theorem quadrinomial2ACoeffA3_def (g : Fˣ) (i : ℕ) :
    quadrinomial2ACoeffA3 g i = quadrinomial2ACoeffA1 g i :=
  rfl

/-- The quadrinomial $f(X) = a_3 X^{3d+1} + a_2 X^{2d+1} + a_1 X^{d+1} + a_0 X$ of Theorem 3(a)
(`\label{t3}`), where $d = (|F| - 1) / 4$. -/
noncomputable def involutionQuadrinomial2A (g : Fˣ) (i : ℕ) : F[X] :=
  let d := (Nat.card F - 1) / 4
  C (quadrinomial2ACoeffA3 g i) * X ^ (3 * d + 1) +
    C (quadrinomial2ACoeffA2 g i) * X ^ (2 * d + 1) +
    C (quadrinomial2ACoeffA1 g i) * X ^ (d + 1) +
    C (quadrinomial2ACoeffA0 g i) * X

/-- Definitional unfolding of `involutionQuadrinomial2A`. -/
theorem involutionQuadrinomial2A_def (g : Fˣ) (i : ℕ) :
    involutionQuadrinomial2A g i =
      C (quadrinomial2ACoeffA3 g i) * X ^ (3 * ((Nat.card F - 1) / 4) + 1) +
        C (quadrinomial2ACoeffA2 g i) * X ^ (2 * ((Nat.card F - 1) / 4) + 1) +
        C (quadrinomial2ACoeffA1 g i) * X ^ ((Nat.card F - 1) / 4 + 1) +
        C (quadrinomial2ACoeffA0 g i) * X :=
  rfl

/-- Coefficient $a_0 = \frac{(g^{4i+2}+1)^2}{4 g^{4i+2}}$ of the quadrinomial in Theorem 3(b). -/
def quadrinomial2BCoeffA0 (g : Fˣ) (i : ℕ) : F :=
  ((g : F) ^ (4 * i + 2) + 1) ^ 2 / (4 * (g : F) ^ (4 * i + 2))

/-- Definitional unfolding of `quadrinomial2BCoeffA0`. -/
theorem quadrinomial2BCoeffA0_def (g : Fˣ) (i : ℕ) :
    quadrinomial2BCoeffA0 g i = ((g : F) ^ (4 * i + 2) + 1) ^ 2 / (4 * (g : F) ^ (4 * i + 2)) :=
  rfl

/-- Coefficient $a_1 = \frac{g^{2(4i+2)}-1}{4 g^{d+4i+2}}$ of the quadrinomial in Theorem 3(b),
where $d = (|F| - 1) / 4$. -/
noncomputable def quadrinomial2BCoeffA1 (g : Fˣ) (i : ℕ) : F :=
  let d := (Nat.card F - 1) / 4
  ((g : F) ^ (2 * (4 * i + 2)) - 1) / (4 * (g : F) ^ (d + 4 * i + 2))

/-- Definitional unfolding of `quadrinomial2BCoeffA1`. -/
theorem quadrinomial2BCoeffA1_def (g : Fˣ) (i : ℕ) :
    quadrinomial2BCoeffA1 g i =
      ((g : F) ^ (2 * (4 * i + 2)) - 1) /
        (4 * (g : F) ^ ((Nat.card F - 1) / 4 + 4 * i + 2)) :=
  rfl

/-- Coefficient $a_2 = 1 - a_0$ of the quadrinomial in Theorem 3(b). -/
def quadrinomial2BCoeffA2 (g : Fˣ) (i : ℕ) : F :=
  1 - quadrinomial2BCoeffA0 g i

/-- Definitional unfolding of `quadrinomial2BCoeffA2`. -/
theorem quadrinomial2BCoeffA2_def (g : Fˣ) (i : ℕ) :
    quadrinomial2BCoeffA2 g i = 1 - quadrinomial2BCoeffA0 g i :=
  rfl

/-- Coefficient $a_3 = -a_1$ of the quadrinomial in Theorem 3(b). -/
noncomputable def quadrinomial2BCoeffA3 (g : Fˣ) (i : ℕ) : F :=
  -quadrinomial2BCoeffA1 g i

/-- Definitional unfolding of `quadrinomial2BCoeffA3`. -/
theorem quadrinomial2BCoeffA3_def (g : Fˣ) (i : ℕ) :
    quadrinomial2BCoeffA3 g i = -quadrinomial2BCoeffA1 g i :=
  rfl

/-- The quadrinomial $f(X) = a_3 X^{3d+1} + a_2 X^{2d+1} + a_1 X^{d+1} + a_0 X$ of Theorem 3(b)
(`\label{t3}`), where $d = (|F| - 1) / 4$. -/
noncomputable def involutionQuadrinomial2B (g : Fˣ) (i : ℕ) : F[X] :=
  let d := (Nat.card F - 1) / 4
  C (quadrinomial2BCoeffA3 g i) * X ^ (3 * d + 1) +
    C (quadrinomial2BCoeffA2 g i) * X ^ (2 * d + 1) +
    C (quadrinomial2BCoeffA1 g i) * X ^ (d + 1) +
    C (quadrinomial2BCoeffA0 g i) * X

/-- Definitional unfolding of `involutionQuadrinomial2B`. -/
theorem involutionQuadrinomial2B_def (g : Fˣ) (i : ℕ) :
    involutionQuadrinomial2B g i =
      C (quadrinomial2BCoeffA3 g i) * X ^ (3 * ((Nat.card F - 1) / 4) + 1) +
        C (quadrinomial2BCoeffA2 g i) * X ^ (2 * ((Nat.card F - 1) / 4) + 1) +
        C (quadrinomial2BCoeffA1 g i) * X ^ ((Nat.card F - 1) / 4 + 1) +
        C (quadrinomial2BCoeffA0 g i) * X :=
  rfl

private lemma quadrinomial2A_a0_eq_a2_add_one {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    quadrinomial2ACoeffA0 g i = quadrinomial2ACoeffA2 g i + 1 := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  rw [quadrinomial2ACoeffA0_def, quadrinomial2ACoeffA2_def]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  have hden : 4 * α ≠ 0 := mul_ne_zero h4 hα0
  field_simp [hden]
  ring

private lemma quadrinomial2A_pos {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    2 * quadrinomial2ACoeffA3 g i + 2 * quadrinomial2ACoeffA2 g i + 1 =
      (g : F) ^ (4 * i + 2) := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  have hα2 : (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [quadrinomial2ACoeffA3_def, quadrinomial2ACoeffA1_def, quadrinomial2ACoeffA2_def, hα2]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  have hden : 4 * α ≠ 0 := mul_ne_zero h4 hα0
  field_simp [hden]
  ring

private lemma quadrinomial2A_neg {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    -2 * quadrinomial2ACoeffA3 g i + 2 * quadrinomial2ACoeffA2 g i + 1 =
      ((g : F) ^ (4 * i + 2))⁻¹ := by
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  have hα2 : (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  rw [quadrinomial2ACoeffA3_def, quadrinomial2ACoeffA1_def, quadrinomial2ACoeffA2_def, hα2]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  have hden : 4 * α ≠ 0 := mul_ne_zero h4 hα0
  field_simp [hden, hα0]
  ring

private lemma quadrinomial2B_pos {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    2 * quadrinomial2BCoeffA1 g i * (g : F) ^ ((Nat.card F - 1) / 4) -
      2 * quadrinomial2BCoeffA2 g i + 1 = (g : F) ^ (4 * i + 2) := by
  set d := (Nat.card F - 1) / 4
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ hg0
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  have hα2 : (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hpow_split : (g : F) ^ (d + 4 * i + 2) = (g : F) ^ d * (g : F) ^ (4 * i + 2) := by
    rw [show d + 4 * i + 2 = d + (4 * i + 2) by omega, pow_add]
  rw [quadrinomial2BCoeffA2_def, quadrinomial2BCoeffA0_def, quadrinomial2BCoeffA1_def,
    hα2, hpow_split]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  generalize (g : F) ^ d = gd at hgd0 ⊢
  have hden1 : 4 * (gd * α) ≠ 0 := mul_ne_zero h4 (mul_ne_zero hgd0 hα0)
  have hden2 : 4 * α ≠ 0 := mul_ne_zero h4 hα0
  field_simp [hden1, hden2]
  ring

private lemma quadrinomial2B_neg {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    -2 * quadrinomial2BCoeffA1 g i * (g : F) ^ ((Nat.card F - 1) / 4) -
      2 * quadrinomial2BCoeffA2 g i + 1 = ((g : F) ^ (4 * i + 2))⁻¹ := by
  set d := (Nat.card F - 1) / 4
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ hg0
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  have hα2 : (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hpow_split : (g : F) ^ (d + 4 * i + 2) = (g : F) ^ d * (g : F) ^ (4 * i + 2) := by
    rw [show d + 4 * i + 2 = d + (4 * i + 2) by omega, pow_add]
  rw [quadrinomial2BCoeffA2_def, quadrinomial2BCoeffA0_def, quadrinomial2BCoeffA1_def,
    hα2, hpow_split]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  generalize (g : F) ^ d = gd at hgd0 ⊢
  have hden1 : 4 * (gd * α) ≠ 0 := mul_ne_zero h4 (mul_ne_zero hgd0 hα0)
  have hden2 : 4 * α ≠ 0 := mul_ne_zero h4 hα0
  field_simp [hden1, hden2, hα0]
  ring

end Definitions

section Proofs

variable {F : Type*} [Field F] [Finite F]

private lemma isSquare_iff_pow_two_mul_d_eq_one (hq : Nat.card F % 4 = 1) {b : F} (hb : b ≠ 0) :
    IsSquare b ↔ b ^ (2 * ((Nat.card F - 1) / 4)) = 1 := by
  have h2d : 2 * ((Nat.card F - 1) / 4) = Nat.card F / 2 := by omega
  constructor
  · rintro ⟨c, rfl⟩
    have : Fintype F := Fintype.ofFinite F
    rw [← sq, ← pow_mul, show 2 * (2 * ((Nat.card F - 1) / 4)) = Fintype.card F - 1 by
      rw [← Nat.card_eq_fintype_card]; omega]
    have hc : c ≠ 0 := by
      rintro rfl
      simp at hb
    exact FiniteField.pow_card_sub_one_eq_one c hc
  · intro hpow
    by_contra hnsq
    have hneg := TauCeti.FiniteField.pow_card_div_two_eq_neg_one hnsq
    rw [← h2d, hpow] at hneg
    have h2 : (2 : F) = 0 := by linear_combination hneg
    exact two_ne_zero_of_card_mod_four hq h2

private lemma pow_two_mul_d_eq_neg_one_of_not_isSquare (hq : Nat.card F % 4 = 1) {b : F}
    (hnsq : ¬ IsSquare b) :
    b ^ (2 * ((Nat.card F - 1) / 4)) = -1 := by
  have h2d : 2 * ((Nat.card F - 1) / 4) = Nat.card F / 2 := by omega
  rw [h2d]
  exact TauCeti.FiniteField.pow_card_div_two_eq_neg_one hnsq

private lemma pow_d_eq_one_or_neg_one_of_isSquare (hq : Nat.card F % 4 = 1) {b : F} (hb : b ≠ 0)
    (hsq : IsSquare b) :
    b ^ ((Nat.card F - 1) / 4) = 1 ∨ b ^ ((Nat.card F - 1) / 4) = -1 := by
  have h1 := (isSquare_iff_pow_two_mul_d_eq_one hq hb).mp hsq
  have hsq' : (b ^ ((Nat.card F - 1) / 4)) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm]
    exact h1
  exact sq_eq_one_iff.mp hsq'

private lemma pow_d_eq_g_pow_d_or_neg_of_not_isSquare {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {b : F} (hnsq : ¬ IsSquare b) :
    b ^ ((Nat.card F - 1) / 4) = (g : F) ^ ((Nat.card F - 1) / 4) ∨
      b ^ ((Nat.card F - 1) / 4) = -(g : F) ^ ((Nat.card F - 1) / 4) := by
  have hneg : b ^ (2 * ((Nat.card F - 1) / 4)) = -1 :=
    pow_two_mul_d_eq_neg_one_of_not_isSquare hq hnsq
  have hsq_eq : (b ^ ((Nat.card F - 1) / 4)) ^ 2 = ((g : F) ^ ((Nat.card F - 1) / 4)) ^ 2 := by
    rw [← pow_mul, mul_comm, hneg, hg.pow_d_sq hq]
  exact sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq

omit [Finite F] in
private lemma factor_quadrinomial2A (hq : Nat.card F % 4 = 1) (g : Fˣ) (i : ℕ) (b : F) :
    (involutionQuadrinomial2A g i).eval b =
      quadrinomial2ACoeffA3 g i * b ^ ((Nat.card F - 1) / 4 + 1) *
          (b ^ (2 * ((Nat.card F - 1) / 4)) + 1) +
        quadrinomial2ACoeffA2 g i * b * (b ^ (2 * ((Nat.card F - 1) / 4)) + 1) + b := by
  set d := (Nat.card F - 1) / 4
  have ha0 : quadrinomial2ACoeffA0 g i = quadrinomial2ACoeffA2 g i + 1 :=
    @quadrinomial2A_a0_eq_a2_add_one _ _ g hq i
  have ha3 : quadrinomial2ACoeffA3 g i = quadrinomial2ACoeffA1 g i :=
    quadrinomial2ACoeffA3_def g i
  rw [involutionQuadrinomial2A_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [ha0, ← ha3]
  have hp3 : b ^ (3 * d + 1) = b ^ (d + 1) * b ^ (2 * d) := by
    rw [← pow_add]
    congr 1
    omega
  have hp2 : b ^ (2 * d + 1) = b * b ^ (2 * d) := by
    rw [pow_add, pow_one, mul_comm]
  rw [hp3, hp2]
  ring

omit [Finite F] in
private lemma factor_quadrinomial2B (g : Fˣ) (i : ℕ) (b : F) :
    (involutionQuadrinomial2B g i).eval b =
      -quadrinomial2BCoeffA1 g i * b ^ ((Nat.card F - 1) / 4 + 1) *
          (b ^ (2 * ((Nat.card F - 1) / 4)) - 1) +
        quadrinomial2BCoeffA2 g i * b * (b ^ (2 * ((Nat.card F - 1) / 4)) - 1) + b := by
  set d := (Nat.card F - 1) / 4
  have ha2 : quadrinomial2BCoeffA0 g i = 1 - quadrinomial2BCoeffA2 g i := by
    rw [quadrinomial2BCoeffA2_def]
    ring
  have ha3 : quadrinomial2BCoeffA3 g i = -quadrinomial2BCoeffA1 g i :=
    quadrinomial2BCoeffA3_def g i
  rw [involutionQuadrinomial2B_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [ha2, ha3]
  have hp3 : b ^ (3 * d + 1) = b ^ (d + 1) * b ^ (2 * d) := by
    rw [← pow_add]
    congr 1
    omega
  have hp2 : b ^ (2 * d + 1) = b * b ^ (2 * d) := by
    rw [pow_add, pow_one, mul_comm]
  rw [hp3, hp2]
  ring

/-- Theorem 3(a), Case (i): every non-square $b \in F^\times$ is fixed by
`involutionQuadrinomial2A g i`. -/
theorem eval_involutionQuadrinomial2A_of_not_isSquare (hq : Nat.card F % 4 = 1)
    (g : Fˣ) (i : ℕ) {b : F} (hnsq : ¬ IsSquare b) :
    (involutionQuadrinomial2A g i).eval b = b := by
  rw [factor_quadrinomial2A hq g i b, pow_two_mul_d_eq_neg_one_of_not_isSquare hq hnsq]
  ring

omit [Finite F] in
/-- Theorem 3(a), Case (ii), Subcase (i): if $b^d = 1$ ($b \neq 0$), then
$f(b) = b g^{4i+2}$. -/
theorem eval_involutionQuadrinomial2A_of_pow_d_eq_one (hq : Nat.card F % 4 = 1)
    (g : Fˣ) (i : ℕ) {b : F} (hbd : b ^ ((Nat.card F - 1) / 4) = 1) :
    (involutionQuadrinomial2A g i).eval b = b * (g : F) ^ (4 * i + 2) := by
  set d := (Nat.card F - 1) / 4
  have hb2d : b ^ (2 * d) = 1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hbd, one_pow]
  rw [factor_quadrinomial2A hq g i b, hb2d, pow_add _ d 1, pow_one, hbd]
  have hfactor :
      quadrinomial2ACoeffA3 g i * (1 * b) * (1 + 1) + quadrinomial2ACoeffA2 g i * b * (1 + 1) + b =
        b * (2 * quadrinomial2ACoeffA3 g i + 2 * quadrinomial2ACoeffA2 g i + 1) := by
    ring
  rw [hfactor, quadrinomial2A_pos hq i]

omit [Finite F] in
/-- Theorem 3(a), Case (ii), Subcase (ii): if $b^d = -1$ ($b \neq 0$), then
$f(b) = b (g^{4i+2})^{-1}$. -/
theorem eval_involutionQuadrinomial2A_of_pow_d_eq_neg_one (hq : Nat.card F % 4 = 1)
    (g : Fˣ) (i : ℕ) {b : F} (hbd : b ^ ((Nat.card F - 1) / 4) = -1) :
    (involutionQuadrinomial2A g i).eval b = b * ((g : F) ^ (4 * i + 2))⁻¹ := by
  set d := (Nat.card F - 1) / 4
  have hb2d : b ^ (2 * d) = 1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hbd, neg_sq, one_pow]
  rw [factor_quadrinomial2A hq g i b, hb2d, pow_add _ d 1, pow_one, hbd]
  have hfactor :
      quadrinomial2ACoeffA3 g i * (-1 * b) * (1 + 1) +
        quadrinomial2ACoeffA2 g i * b * (1 + 1) + b =
      b * (-2 * quadrinomial2ACoeffA3 g i + 2 * quadrinomial2ACoeffA2 g i + 1) := by
    ring
  rw [hfactor, quadrinomial2A_neg hq i]

private lemma alpha_pow_d_eq_neg_one {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1)
    (i : ℕ) :
    ((g : F) ^ (4 * i + 2)) ^ ((Nat.card F - 1) / 4) = -1 := by
  set d := (Nat.card F - 1) / 4
  calc
    ((g : F) ^ (4 * i + 2)) ^ d
        = ((g : F) ^ ((Nat.card F - 1) / 4)) ^ (4 * i) * (g : F) ^ (2 * d) := by
          rw [← pow_mul, ← pow_mul, ← pow_add]
          congr 1
          dsimp [d]
          ring
    _ = -1 := by rw [hg.pow_d_pow_four_mul hq i, one_mul, hg.pow_two_mul_d hq]

/-- **Theorem 3(a) (`\label{t3}`)**: `involutionQuadrinomial2A g i` is an involution on $F$. -/
theorem isInvolutivePoly_involutionQuadrinomial2A {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    IsInvolutivePoly (involutionQuadrinomial2A g i) := by
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [involutionQuadrinomial2A_def]
    simp
  · by_cases hsq : IsSquare x
    · have hαd := alpha_pow_d_eq_neg_one hg hq i
      have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
      rcases pow_d_eq_one_or_neg_one_of_isSquare hq hx hsq with hbd | hbd
      · rw [eval_involutionQuadrinomial2A_of_pow_d_eq_one hq g i hbd]
        have hnext : (x * (g : F) ^ (4 * i + 2)) ^ ((Nat.card F - 1) / 4) = -1 := by
          rw [mul_pow, hbd, hαd, one_mul]
        rw [eval_involutionQuadrinomial2A_of_pow_d_eq_neg_one hq g i hnext,
          mul_assoc, mul_inv_cancel₀ hα0, mul_one]
      · rw [eval_involutionQuadrinomial2A_of_pow_d_eq_neg_one hq g i hbd]
        have hnext : (x * ((g : F) ^ (4 * i + 2))⁻¹) ^ ((Nat.card F - 1) / 4) = 1 := by
          rw [mul_pow, inv_pow, hbd, hαd]
          norm_num
        rw [eval_involutionQuadrinomial2A_of_pow_d_eq_one hq g i hnext,
          mul_assoc, inv_mul_cancel₀ hα0, mul_one]
    · rw [eval_involutionQuadrinomial2A_of_not_isSquare hq g i hsq,
        eval_involutionQuadrinomial2A_of_not_isSquare hq g i hsq]

/-- **Theorem 3(a) (`\label{t3}`)**: `involutionQuadrinomial2A g i` is a permutation polynomial
over $F$. -/
theorem isPermutation_involutionQuadrinomial2A {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    (involutionQuadrinomial2A g i).IsPermutation :=
  (isInvolutivePoly_involutionQuadrinomial2A hg hq i).isPermutation

/-- **Theorem 3(a) (`\label{t3}`)**: An element $x \in F$ is fixed by
`involutionQuadrinomial2A g i` ($0 \le i < d$) if and only if $x = 0$ or $x$ is not a square. -/
theorem fixedPoint_involutionQuadrinomial2A_iff {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) (x : F) :
    (involutionQuadrinomial2A g i).eval x = x ↔ x = 0 ∨ ¬ IsSquare x := by
  constructor
  · intro hfix
    by_cases hx : x = 0
    · exact Or.inl hx
    · right
      intro hsq
      have hslt : 4 * i + 2 < 4 * ((Nat.card F - 1) / 4) := by omega
      rcases pow_d_eq_one_or_neg_one_of_isSquare hq hx hsq with hbd | hbd
      · rw [eval_involutionQuadrinomial2A_of_pow_d_eq_one hq g i hbd] at hfix
        exact hg.mul_pow_ne_self (by omega) hslt hx hfix
      · rw [eval_involutionQuadrinomial2A_of_pow_d_eq_neg_one hq g i hbd] at hfix
        have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
        have hmul : x * (g : F) ^ (4 * i + 2) = x := by
          calc
            x * (g : F) ^ (4 * i + 2)
                = (x * ((g : F) ^ (4 * i + 2))⁻¹) * (g : F) ^ (4 * i + 2) := by rw [hfix]
            _ = x := by rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one]
        exact hg.mul_pow_ne_self (by omega) hslt hx hmul
  · rintro (rfl | hnsq)
    · rw [involutionQuadrinomial2A_def]
      simp
    · exact eval_involutionQuadrinomial2A_of_not_isSquare hq g i hnsq

/-- Theorem 3(b), Case (i): every square $b \in F$ is fixed by `involutionQuadrinomial2B g i`. -/
theorem eval_involutionQuadrinomial2B_of_isSquare (hq : Nat.card F % 4 = 1)
    (g : Fˣ) (i : ℕ) {b : F} (hsq : IsSquare b) :
    (involutionQuadrinomial2B g i).eval b = b := by
  by_cases hb : b = 0
  · subst hb
    rw [involutionQuadrinomial2B_def]
    simp
  · rw [factor_quadrinomial2B g i b, (isSquare_iff_pow_two_mul_d_eq_one hq hb).mp hsq]
    ring

/-- Theorem 3(b), Case (ii), Subcase (i): if $b^d = g^d$, then $f(b) = b g^{4i+2}$. -/
theorem eval_involutionQuadrinomial2B_of_pow_d_eq_g_pow_d {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) {b : F}
    (hbd : b ^ ((Nat.card F - 1) / 4) = (g : F) ^ ((Nat.card F - 1) / 4)) :
    (involutionQuadrinomial2B g i).eval b = b * (g : F) ^ (4 * i + 2) := by
  set d := (Nat.card F - 1) / 4
  have hb2d : b ^ (2 * d) = -1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hbd, hg.pow_d_sq hq]
  rw [factor_quadrinomial2B g i b, hb2d, pow_add _ d 1, pow_one, hbd]
  have hfactor :
      -quadrinomial2BCoeffA1 g i * ((g : F) ^ d * b) * (-1 - 1) +
        quadrinomial2BCoeffA2 g i * b * (-1 - 1) + b =
      b * (2 * quadrinomial2BCoeffA1 g i * (g : F) ^ d - 2 * quadrinomial2BCoeffA2 g i + 1) := by
    ring
  rw [hfactor, quadrinomial2B_pos hq i]

/-- Theorem 3(b), Case (ii), Subcase (ii): if $b^d = -g^d$, then $f(b) = b (g^{4i+2})^{-1}$. -/
theorem eval_involutionQuadrinomial2B_of_pow_d_eq_neg_g_pow_d {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) {b : F}
    (hbd : b ^ ((Nat.card F - 1) / 4) = -(g : F) ^ ((Nat.card F - 1) / 4)) :
    (involutionQuadrinomial2B g i).eval b = b * ((g : F) ^ (4 * i + 2))⁻¹ := by
  set d := (Nat.card F - 1) / 4
  have hb2d : b ^ (2 * d) = -1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hbd, neg_sq, hg.pow_d_sq hq]
  rw [factor_quadrinomial2B g i b, hb2d, pow_add _ d 1, pow_one, hbd]
  have hfactor :
      -quadrinomial2BCoeffA1 g i * (-(g : F) ^ d * b) * (-1 - 1) +
        quadrinomial2BCoeffA2 g i * b * (-1 - 1) + b =
      b * (-2 * quadrinomial2BCoeffA1 g i * (g : F) ^ d - 2 * quadrinomial2BCoeffA2 g i + 1) := by
    ring
  rw [hfactor, quadrinomial2B_neg hq i]

/-- **Theorem 3(b) (`\label{t3}`)**: `involutionQuadrinomial2B g i` is an involution on $F$. -/
theorem isInvolutivePoly_involutionQuadrinomial2B {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    IsInvolutivePoly (involutionQuadrinomial2B g i) := by
  intro x
  dsimp only
  by_cases hsq : IsSquare x
  · rw [eval_involutionQuadrinomial2B_of_isSquare hq g i hsq,
      eval_involutionQuadrinomial2B_of_isSquare hq g i hsq]
  · have hx : x ≠ 0 := by
      rintro rfl
      exact hsq .zero
    have hαd := alpha_pow_d_eq_neg_one hg hq i
    have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
    rcases pow_d_eq_g_pow_d_or_neg_of_not_isSquare hg hq hsq with hbd | hbd
    · rw [eval_involutionQuadrinomial2B_of_pow_d_eq_g_pow_d hg hq i hbd]
      have hnext : (x * (g : F) ^ (4 * i + 2)) ^ ((Nat.card F - 1) / 4) =
          -(g : F) ^ ((Nat.card F - 1) / 4) := by
        rw [mul_pow, hbd, hαd]
        ring
      rw [eval_involutionQuadrinomial2B_of_pow_d_eq_neg_g_pow_d hg hq i hnext,
        mul_assoc, mul_inv_cancel₀ hα0, mul_one]
    · rw [eval_involutionQuadrinomial2B_of_pow_d_eq_neg_g_pow_d hg hq i hbd]
      have hnext : (x * ((g : F) ^ (4 * i + 2))⁻¹) ^ ((Nat.card F - 1) / 4) =
          (g : F) ^ ((Nat.card F - 1) / 4) := by
        rw [mul_pow, inv_pow, hbd, hαd]
        norm_num
      rw [eval_involutionQuadrinomial2B_of_pow_d_eq_g_pow_d hg hq i hnext,
        mul_assoc, inv_mul_cancel₀ hα0, mul_one]

/-- **Theorem 3(b) (`\label{t3}`)**: `involutionQuadrinomial2B g i` is a permutation polynomial
over $F$. -/
theorem isPermutation_involutionQuadrinomial2B {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    (involutionQuadrinomial2B g i).IsPermutation :=
  (isInvolutivePoly_involutionQuadrinomial2B hg hq i).isPermutation

/-- **Theorem 3(b) (`\label{t3}`)**: An element $x \in F$ is fixed by
`involutionQuadrinomial2B g i` ($0 \le i < d$) if and only if $x$ is a square in $F$. -/
theorem fixedPoint_involutionQuadrinomial2B_iff {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) (x : F) :
    (involutionQuadrinomial2B g i).eval x = x ↔ IsSquare x := by
  constructor
  · intro hfix
    by_contra hnsq
    have hx : x ≠ 0 := by
      rintro rfl
      exact hnsq .zero
    have hslt : 4 * i + 2 < 4 * ((Nat.card F - 1) / 4) := by omega
    rcases pow_d_eq_g_pow_d_or_neg_of_not_isSquare hg hq hnsq with hbd | hbd
    · rw [eval_involutionQuadrinomial2B_of_pow_d_eq_g_pow_d hg hq i hbd] at hfix
      exact hg.mul_pow_ne_self (by omega) hslt hx hfix
    · rw [eval_involutionQuadrinomial2B_of_pow_d_eq_neg_g_pow_d hg hq i hbd] at hfix
      have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
      have hmul : x * (g : F) ^ (4 * i + 2) = x := by
        calc
          x * (g : F) ^ (4 * i + 2)
              = (x * ((g : F) ^ (4 * i + 2))⁻¹) * (g : F) ^ (4 * i + 2) := by rw [hfix]
          _ = x := by rw [mul_assoc, inv_mul_cancel₀ hα0, mul_one]
      exact hg.mul_pow_ne_self (by omega) hslt hx hmul
  · exact eval_involutionQuadrinomial2B_of_isSquare hq g i

private lemma natCard_isSquare (hq : Nat.card F % 4 = 1) :
    Nat.card {x : F // IsSquare x} = (Nat.card F + 1) / 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq
  let sqHom : Fˣ →* Fˣ := powMonoidHom 2
  have hker_card : Nat.card sqHom.ker = 2 := by
    have hset : (sqHom.ker : Set Fˣ) = {1, -1} := by
      ext u
      change u ^ 2 = (1 : Fˣ) ↔ u = 1 ∨ u = -1
      simp only [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, Units.val_neg]
      exact sq_eq_one_iff
    have hne : (1 : Fˣ) ≠ -1 := by
      intro h
      have hval : (1 : F) = -1 := congrArg Units.val h
      exact h2 (by linear_combination hval)
    have hcard_ker : Nat.card ↥sqHom.ker = Nat.card ↥(sqHom.ker : Set Fˣ) := rfl
    rw [hcard_ker, hset]
    have hbool : ↥({1, -1} : Set Fˣ) ≃ Bool :=
      { toFun := fun x ↦ decide (x.1 = 1)
        invFun := fun b ↦ bif b then ⟨1, by simp⟩ else ⟨-1, by simp⟩
        left_inv := fun x ↦ by
          rcases x with ⟨u, hu⟩
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
          rcases hu with rfl | rfl
          · simp
          · simp [hne.symm]
        right_inv := fun b ↦ by
          cases b <;> simp [hne.symm] }
    rw [Nat.card_congr hbool, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hmul : Nat.card sqHom.range * Nat.card sqHom.ker = Nat.card Fˣ := by
    rw [← Subgroup.index_ker sqHom, mul_comm]
    exact Subgroup.card_mul_index sqHom.ker
  rw [hker_card, Nat.card_units F] at hmul
  have hrange_card : Nat.card sqHom.range = (Nat.card F - 1) / 2 := by omega
  have hequiv : {x : F // IsSquare x} ≃ Option sqHom.range :=
    { toFun := fun x ↦
        if hx : x.1 = 0 then none
        else some ⟨Units.mk0 x.1 hx, by
          rcases x.2 with ⟨c, hc⟩
          have hc0 : c ≠ 0 := by
            rintro rfl
            simp [hc] at hx
          refine ⟨Units.mk0 c hc0, ?_⟩
          ext
          simp [sqHom, hc, sq]⟩
      invFun := fun o ↦ match o with
        | none => ⟨0, .zero⟩
        | some u => ⟨(u.1 : F), by
          rcases u.2 with ⟨v, hv⟩
          refine ⟨(v : F), ?_⟩
          have hv' := congrArg Units.val hv
          simpa [sqHom, sq] using hv'.symm⟩
      left_inv := fun x ↦ by
        rcases x with ⟨x, hx⟩
        by_cases hx0 : x = 0
        · simp [hx0]
        · simp [hx0]
      right_inv := fun o ↦ by
        rcases o with _ | ⟨u, hu⟩
        · simp
        · simp [Units.ne_zero u] }
  rw [Nat.card_congr hequiv, Nat.card_eq_fintype_card, Fintype.card_option,
    ← Nat.card_eq_fintype_card, hrange_card]
  have hpos : 0 < Nat.card F := Nat.card_pos
  omega

/-- **Theorem 3(a) (`\label{t3}`)**: `involutionQuadrinomial2A g i` has exactly $(|F| + 1) / 2$
fixed points in $F$. -/
theorem natCard_fixedPoints_involutionQuadrinomial2A {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) :
    Nat.card {x : F // (involutionQuadrinomial2A g i).eval x = x} = (Nat.card F + 1) / 2 := by
  classical
  have : Fintype F := Fintype.ofFinite F
  have heq_set : {x : F // (involutionQuadrinomial2A g i).eval x = x} ≃
      {x : F // x = 0 ∨ ¬ IsSquare x} :=
    Equiv.subtypeEquivRight (fixedPoint_involutionQuadrinomial2A_iff hg hq hi)
  rw [Nat.card_congr heq_set]
  have hcompl : Fintype.card {x : F // x = 0 ∨ ¬ IsSquare x} +
      Fintype.card {x : F // IsSquare x ∧ x ≠ 0} = Fintype.card F := by
    have h1 := Fintype.card_subtype_compl (fun x : F ↦ IsSquare x ∧ x ≠ 0)
    have h2 : Fintype.card {x : F // ¬ (IsSquare x ∧ x ≠ 0)} =
        Fintype.card {x : F // x = 0 ∨ ¬ IsSquare x} := by
      refine Fintype.card_congr (Equiv.subtypeEquivRight fun x ↦ ?_)
      tauto
    have hle : Fintype.card {x : F // IsSquare x ∧ x ≠ 0} ≤ Fintype.card F :=
      Fintype.card_subtype_le _
    omega
  have hsq_split : Fintype.card {x : F // IsSquare x} =
      1 + Fintype.card {x : F // IsSquare x ∧ x ≠ 0} := by
    have heq' : {x : F // IsSquare x} ≃ Option {x : F // IsSquare x ∧ x ≠ 0} :=
      { toFun := fun x ↦ if hx : x.1 = 0 then none else some ⟨x.1, ⟨x.2, hx⟩⟩
        invFun := fun o ↦ match o with
          | none => ⟨0, .zero⟩
          | some y => ⟨y.1, y.2.1⟩
        left_inv := fun x ↦ by
          by_cases hx : x.1 = 0
          · ext; simp [hx]
          · simp [hx]
        right_inv := fun o ↦ by
          rcases o with _ | ⟨y, hy⟩
          · simp
          · simp [hy.2] }
    rw [Fintype.card_congr heq', Fintype.card_option]
    omega
  have hsq_card := natCard_isSquare hq
  have hq' : Fintype.card F % 4 = 1 := Nat.card_eq_fintype_card (α := F) ▸ hq
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hsq_card ⊢
  omega

/-- **Theorem 3(b) (`\label{t3}`)**: `involutionQuadrinomial2B g i` has exactly $(|F| + 1) / 2$
fixed points in $F$. -/
theorem natCard_fixedPoints_involutionQuadrinomial2B {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) :
    Nat.card {x : F // (involutionQuadrinomial2B g i).eval x = x} = (Nat.card F + 1) / 2 := by
  have heq_set : {x : F // (involutionQuadrinomial2B g i).eval x = x} ≃
      {x : F // IsSquare x} :=
    Equiv.subtypeEquivRight (fixedPoint_involutionQuadrinomial2B_iff hg hq hi)
  rw [Nat.card_congr heq_set, natCard_isSquare hq]

end Proofs

section CycleType

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **Section 3 Remark (lines 303–305)**: As an involutory permutation of $F$,
`involutionQuadrinomial2A g i` has cycle type $2^{(|F|-1)/4} + 1^{(|F|+1)/2}$, i.e.,
$(|F| - 1)/4$ transpositions and $(|F| + 1)/2$ fixed points. -/
theorem cycleType_involutionQuadrinomial2A {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) :
    (isInvolutivePoly_involutionQuadrinomial2A hg hq i).toPerm.cycleType =
      Multiset.replicate ((Nat.card F - 1) / 4) 2 := by
  have hinv := isInvolutivePoly_involutionQuadrinomial2A hg hq i
  rw [cycleType_of_involutive hinv.toPerm hinv]
  have hfix : Nat.card {x : F // hinv.toPerm x = x} = (Nat.card F + 1) / 2 :=
    natCard_fixedPoints_involutionQuadrinomial2A hg hq hi
  rw [hfix]
  congr 1
  omega

/-- **Section 3 Remark (lines 303–305)**: As an involutory permutation of $F$,
`involutionQuadrinomial2B g i` has cycle type $2^{(|F|-1)/4} + 1^{(|F|+1)/2}$, i.e.,
$(|F| - 1)/4$ transpositions and $(|F| + 1)/2$ fixed points. -/
theorem cycleType_involutionQuadrinomial2B {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) :
    (isInvolutivePoly_involutionQuadrinomial2B hg hq i).toPerm.cycleType =
      Multiset.replicate ((Nat.card F - 1) / 4) 2 := by
  have hinv := isInvolutivePoly_involutionQuadrinomial2B hg hq i
  rw [cycleType_of_involutive hinv.toPerm hinv]
  have hfix : Nat.card {x : F // hinv.toPerm x = x} = (Nat.card F + 1) / 2 :=
    natCard_fixedPoints_involutionQuadrinomial2B hg hq hi
  rw [hfix]
  congr 1
  omega

end CycleType

end Papers.arxiv_2311_14240
