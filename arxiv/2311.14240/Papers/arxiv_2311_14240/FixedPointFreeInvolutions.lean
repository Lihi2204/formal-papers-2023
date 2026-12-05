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

/-!
# Involutory Trinomials and Quadrinomials Without Nonzero Fixed Points

This module formalizes Section 1 (`\label{t1}`, `\label{t2}`) and Section 2 of
Anitha G and P Vanchinathan, *Involutary pemutations over finite fields given by trinomials and
quadrinomials* (`arXiv:2311.14240v1`):

1. **Involutory trinomials with unique fixed point `0` (`involutionTrinomial`, Theorem 1)**:
   for a finite field $F$ with $q = |F| \equiv 1 \pmod 4$, $d = (q - 1) / 4$, a multiplicative
   generator $g \in F^\times$, and $0 \le i < d$, the trinomial
   $f(X) = a_2 X^{3d+1} + a_1 X^{d+1} + a_0 X$ swaps $g^{4k} \leftrightarrow g^{4(k+i)+2}$ and
   $g^{4k+1} \leftrightarrow g^{4(k+i)+3}$, fixes only $0 \in F$, and yields $(q - 1)/4$ distinct
   involutory permutation polynomials as $i$ varies over $\{0, \dots, d - 1\}$.
2. **Involutory quadrinomials with unique fixed point `0` (`involutionQuadrinomial1`, Theorem 2)**:
   under the same hypotheses, the quadrinomial
   $f(X) = a_3 X^{3d+1} + a_2 X^{2d+1} + a_1 X^{d+1} + a_0 X$ swaps
   $g^{4k} \leftrightarrow g^{4(k+i)+3}$ and $g^{4k+1} \leftrightarrow g^{4(k+i)+2}$, fixes only
   $0 \in F$, and yields $(q - 1)/4$ distinct involutory permutation polynomials.

## Main declarations

- `trinomialCoeffA0`, `trinomialCoeffA1`, `trinomialCoeffA2`, `involutionTrinomial`:
  coefficients and polynomial of Theorem 1 (`\label{t1}`), together with `_def` unfolding lemmas.
- `eval_involutionTrinomial_four_mul`, `eval_involutionTrinomial_four_mul_add_two`,
  `eval_involutionTrinomial_four_mul_add_one`, `eval_involutionTrinomial_four_mul_add_three`,
  `isInvolutivePoly_involutionTrinomial`, `isPermutation_involutionTrinomial`,
  `fixedPoint_involutionTrinomial_iff`, `injOn_involutionTrinomial`: residue-modulo-$4$ swap
  identities, involutivity, unique fixed point `0`, and distinctness across $0 \le i < d$.
- `quadrinomial1CoeffA0`, `quadrinomial1CoeffA1`, `quadrinomial1CoeffA2`, `quadrinomial1CoeffA3`,
  `involutionQuadrinomial1`: coefficients and polynomial of Theorem 2 (`\label{t2}`), with `_def`
  lemmas.
- `eval_involutionQuadrinomial1_four_mul`, `eval_involutionQuadrinomial1_four_mul_add_three`,
  `eval_involutionQuadrinomial1_four_mul_add_one`,
  `eval_involutionQuadrinomial1_four_mul_add_two`, `isInvolutivePoly_involutionQuadrinomial1`,
  `isPermutation_involutionQuadrinomial1`, `fixedPoint_involutionQuadrinomial1_iff`,
  `injOn_involutionQuadrinomial1`: residue-modulo-$4$ swap identities, involutivity, unique fixed
  point `0`, and distinctness across $0 \le i < d$.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem 1 (`\label{t1}`, lines 94–107) and Section 2 proof (lines 163–221):
    `involutionTrinomial`, `isInvolutivePoly_involutionTrinomial`,
    `isPermutation_involutionTrinomial`, `fixedPoint_involutionTrinomial_iff`,
    `injOn_involutionTrinomial`.
  - Section 1, Theorem 2 (`\label{t2}`, lines 112–120) and Section 2 proof (lines 225–236):
    `involutionQuadrinomial1`, `isInvolutivePoly_involutionQuadrinomial1`,
    `isPermutation_involutionQuadrinomial1`, `fixedPoint_involutionQuadrinomial1_iff`,
    `injOn_involutionQuadrinomial1`.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2311_14240

section Definitions

variable {F : Type*} [Field F]

/-- Coefficient $a_0 = \frac{g^{2(4i+2)} + 1}{2 g^{4i+2}}$ of the involutory trinomial in
Theorem 1 (`\label{t1}`). -/
def trinomialCoeffA0 (g : Fˣ) (i : ℕ) : F :=
  ((g : F) ^ (2 * (4 * i + 2)) + 1) / (2 * (g : F) ^ (4 * i + 2))

/-- Definitional unfolding of `trinomialCoeffA0`. -/
theorem trinomialCoeffA0_def (g : Fˣ) (i : ℕ) :
    trinomialCoeffA0 g i = ((g : F) ^ (2 * (4 * i + 2)) + 1) / (2 * (g : F) ^ (4 * i + 2)) :=
  rfl

/-- Coefficient $a_1 = \frac{(g^d + 1)(g^{2(4i+2)} - 1)}{4 g^{4i+d+2}}$ of the involutory
trinomial in Theorem 1 (`\label{t1}`), where $d = (|F| - 1) / 4$. -/
noncomputable def trinomialCoeffA1 (g : Fˣ) (i : ℕ) : F :=
  let d := (Nat.card F - 1) / 4
  (((g : F) ^ d + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) / (4 * (g : F) ^ (4 * i + d + 2))

/-- Definitional unfolding of `trinomialCoeffA1`. -/
theorem trinomialCoeffA1_def (g : Fˣ) (i : ℕ) :
    trinomialCoeffA1 g i =
      (((g : F) ^ ((Nat.card F - 1) / 4) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
        (4 * (g : F) ^ (4 * i + (Nat.card F - 1) / 4 + 2)) :=
  rfl

/-- Coefficient $a_2 = g^d a_1$ of the involutory trinomial in Theorem 1 (`\label{t1}`). -/
noncomputable def trinomialCoeffA2 (g : Fˣ) (i : ℕ) : F :=
  (g : F) ^ ((Nat.card F - 1) / 4) * trinomialCoeffA1 g i

/-- Definitional unfolding of `trinomialCoeffA2`. -/
theorem trinomialCoeffA2_def (g : Fˣ) (i : ℕ) :
    trinomialCoeffA2 g i = (g : F) ^ ((Nat.card F - 1) / 4) * trinomialCoeffA1 g i :=
  rfl

/-- The trinomial $f(X) = a_2 X^{3d+1} + a_1 X^{d+1} + a_0 X$ of Theorem 1 (`\label{t1}`), where
$d = (|F| - 1) / 4$. -/
noncomputable def involutionTrinomial (g : Fˣ) (i : ℕ) : F[X] :=
  let d := (Nat.card F - 1) / 4
  C (trinomialCoeffA2 g i) * X ^ (3 * d + 1) +
    C (trinomialCoeffA1 g i) * X ^ (d + 1) +
    C (trinomialCoeffA0 g i) * X

/-- Definitional unfolding of `involutionTrinomial`. -/
theorem involutionTrinomial_def (g : Fˣ) (i : ℕ) :
    involutionTrinomial g i =
      C (trinomialCoeffA2 g i) * X ^ (3 * ((Nat.card F - 1) / 4) + 1) +
        C (trinomialCoeffA1 g i) * X ^ ((Nat.card F - 1) / 4 + 1) +
        C (trinomialCoeffA0 g i) * X :=
  rfl

/-- Coefficient $a_0 = \frac{(g^2 + 1)(g^{2(4i+2)} + 1)}{4 g^{4i+3}}$ of the fixed-point-free
involutory quadrinomial in Theorem 2 (`\label{t2}`). -/
def quadrinomial1CoeffA0 (g : Fˣ) (i : ℕ) : F :=
  (((g : F) ^ 2 + 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3))

/-- Definitional unfolding of `quadrinomial1CoeffA0`. -/
theorem quadrinomial1CoeffA0_def (g : Fˣ) (i : ℕ) :
    quadrinomial1CoeffA0 g i =
      (((g : F) ^ 2 + 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) :=
  rfl

/-- Coefficient $a_1 = \frac{(g^{d+2} + 1)(g^{2(4i+2)} - 1)}{4 g^{4i+d+3}}$ of the
fixed-point-free involutory quadrinomial in Theorem 2 (`\label{t2}`). -/
noncomputable def quadrinomial1CoeffA1 (g : Fˣ) (i : ℕ) : F :=
  let d := (Nat.card F - 1) / 4
  (((g : F) ^ (d + 2) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
    (4 * (g : F) ^ (4 * i + d + 3))

/-- Definitional unfolding of `quadrinomial1CoeffA1`. -/
theorem quadrinomial1CoeffA1_def (g : Fˣ) (i : ℕ) :
    quadrinomial1CoeffA1 g i =
      (((g : F) ^ ((Nat.card F - 1) / 4 + 2) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
        (4 * (g : F) ^ (4 * i + (Nat.card F - 1) / 4 + 3)) :=
  rfl

/-- Coefficient $a_2 = \frac{(g^2 - 1)(g^{2(4i+2)} + 1)}{4 g^{4i+3}}$ of the fixed-point-free
involutory quadrinomial in Theorem 2 (`\label{t2}`). -/
def quadrinomial1CoeffA2 (g : Fˣ) (i : ℕ) : F :=
  (((g : F) ^ 2 - 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3))

/-- Definitional unfolding of `quadrinomial1CoeffA2`. -/
theorem quadrinomial1CoeffA2_def (g : Fˣ) (i : ℕ) :
    quadrinomial1CoeffA2 g i =
      (((g : F) ^ 2 - 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) :=
  rfl

/-- Coefficient $a_3 = \frac{(g^{d+2} - 1)(g^{2(4i+2)} - 1)}{4 g^{4i+d+3}}$ of the
fixed-point-free involutory quadrinomial in Theorem 2 (`\label{t2}`). -/
noncomputable def quadrinomial1CoeffA3 (g : Fˣ) (i : ℕ) : F :=
  let d := (Nat.card F - 1) / 4
  (((g : F) ^ (d + 2) - 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
    (4 * (g : F) ^ (4 * i + d + 3))

/-- Definitional unfolding of `quadrinomial1CoeffA3`. -/
theorem quadrinomial1CoeffA3_def (g : Fˣ) (i : ℕ) :
    quadrinomial1CoeffA3 g i =
      (((g : F) ^ ((Nat.card F - 1) / 4 + 2) - 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
        (4 * (g : F) ^ (4 * i + (Nat.card F - 1) / 4 + 3)) :=
  rfl

/-- The quadrinomial $f(X) = a_3 X^{3d+1} + a_2 X^{2d+1} + a_1 X^{d+1} + a_0 X$ of Theorem 2
(`\label{t2}`), where $d = (|F| - 1) / 4$. -/
noncomputable def involutionQuadrinomial1 (g : Fˣ) (i : ℕ) : F[X] :=
  let d := (Nat.card F - 1) / 4
  C (quadrinomial1CoeffA3 g i) * X ^ (3 * d + 1) +
    C (quadrinomial1CoeffA2 g i) * X ^ (2 * d + 1) +
    C (quadrinomial1CoeffA1 g i) * X ^ (d + 1) +
    C (quadrinomial1CoeffA0 g i) * X

/-- Definitional unfolding of `involutionQuadrinomial1`. -/
theorem involutionQuadrinomial1_def (g : Fˣ) (i : ℕ) :
    involutionQuadrinomial1 g i =
      C (quadrinomial1CoeffA3 g i) * X ^ (3 * ((Nat.card F - 1) / 4) + 1) +
        C (quadrinomial1CoeffA2 g i) * X ^ (2 * ((Nat.card F - 1) / 4) + 1) +
        C (quadrinomial1CoeffA1 g i) * X ^ ((Nat.card F - 1) / 4 + 1) +
        C (quadrinomial1CoeffA0 g i) * X :=
  rfl

private lemma quadrinomial1_pow_identities (g : Fˣ) (i : ℕ) :
    (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 ∧
      (g : F) ^ (4 * i + 3) = (g : F) * (g : F) ^ (4 * i + 2) ∧
      (g : F) ^ (4 * i + (Nat.card F - 1) / 4 + 3) =
        (g : F) ^ ((Nat.card F - 1) / 4) * ((g : F) * (g : F) ^ (4 * i + 2)) ∧
      (g : F) ^ ((Nat.card F - 1) / 4 + 2) = (g : F) ^ ((Nat.card F - 1) / 4) * (g : F) ^ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_comm, pow_mul]
  · rw [show 4 * i + 3 = 1 + (4 * i + 2) by omega, pow_add, pow_one]
  · rw [show 4 * i + (Nat.card F - 1) / 4 + 3 =
        (Nat.card F - 1) / 4 + (1 + (4 * i + 2)) by omega,
      pow_add, pow_add, pow_one]
  · rw [pow_add]

private lemma quadrinomial1_sum_0 {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    quadrinomial1CoeffA3 g i + quadrinomial1CoeffA2 g i +
      quadrinomial1CoeffA1 g i + quadrinomial1CoeffA0 g i = (g : F) ^ (4 * i + 3) := by
  set d := (Nat.card F - 1) / 4
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ hg0
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  obtain ⟨hα2, hp3, hpd3, hgd2⟩ := quadrinomial1_pow_identities g i
  rw [quadrinomial1CoeffA3_def, quadrinomial1CoeffA2_def, quadrinomial1CoeffA1_def,
    quadrinomial1CoeffA0_def]
  change (((g : F) ^ (d + 2) - 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3)) +
    (((g : F) ^ 2 - 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) +
    (((g : F) ^ (d + 2) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3)) +
    (((g : F) ^ 2 + 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) =
    (g : F) ^ (4 * i + 3)
  rw [hα2, hpd3, hp3, hgd2]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  generalize (g : F) ^ d = gd at hgd0 ⊢
  have hden1 : 4 * (gd * ((g : F) * α)) ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero hgd0 (mul_ne_zero hg0 hα0))
  have hden2 : 4 * ((g : F) * α) ≠ 0 := mul_ne_zero h4 (mul_ne_zero hg0 hα0)
  field_simp [hden1, hden2]
  ring

private lemma quadrinomial1_sum_3 {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    quadrinomial1CoeffA3 g i * (g : F) ^ ((Nat.card F - 1) / 4) - quadrinomial1CoeffA2 g i -
      quadrinomial1CoeffA1 g i * (g : F) ^ ((Nat.card F - 1) / 4) + quadrinomial1CoeffA0 g i =
    ((g : F) ^ (4 * i + 3))⁻¹ := by
  set d := (Nat.card F - 1) / 4
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ hg0
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  obtain ⟨hα2, hp3, hpd3, hgd2⟩ := quadrinomial1_pow_identities g i
  rw [quadrinomial1CoeffA3_def, quadrinomial1CoeffA2_def, quadrinomial1CoeffA1_def,
    quadrinomial1CoeffA0_def]
  change ((((g : F) ^ (d + 2) - 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3))) * (g : F) ^ d -
    (((g : F) ^ 2 - 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) -
    ((((g : F) ^ (d + 2) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3))) * (g : F) ^ d +
    (((g : F) ^ 2 + 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) =
    ((g : F) ^ (4 * i + 3))⁻¹
  rw [hα2, hpd3, hp3, hgd2]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  generalize (g : F) ^ d = gd at hgd0 ⊢
  have hden1 : 4 * (gd * ((g : F) * α)) ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero hgd0 (mul_ne_zero hg0 hα0))
  have hden2 : 4 * ((g : F) * α) ≠ 0 := mul_ne_zero h4 (mul_ne_zero hg0 hα0)
  have hga0 : (g : F) * α ≠ 0 := mul_ne_zero hg0 hα0
  field_simp [hden1, hden2, hga0]
  ring

private lemma quadrinomial1_sum_1 {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    -quadrinomial1CoeffA3 g i * (g : F) ^ ((Nat.card F - 1) / 4) - quadrinomial1CoeffA2 g i +
      quadrinomial1CoeffA1 g i * (g : F) ^ ((Nat.card F - 1) / 4) + quadrinomial1CoeffA0 g i =
    (g : F) ^ (4 * i + 1) := by
  set d := (Nat.card F - 1) / 4
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  have hp1_ne : (g : F) ^ (4 * i + 1) ≠ 0 := pow_ne_zero _ hg0
  obtain ⟨hα2, hp3, hpd3, hgd2⟩ := quadrinomial1_pow_identities g i
  have hα_split : (g : F) ^ (4 * i + 2) = (g : F) * (g : F) ^ (4 * i + 1) := by
    rw [show 4 * i + 2 = 1 + (4 * i + 1) by omega, pow_add, pow_one]
  rw [quadrinomial1CoeffA3_def, quadrinomial1CoeffA2_def, quadrinomial1CoeffA1_def,
    quadrinomial1CoeffA0_def]
  change -((((g : F) ^ (d + 2) - 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3))) * (g : F) ^ d -
    (((g : F) ^ 2 - 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) +
    ((((g : F) ^ (d + 2) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3))) * (g : F) ^ d +
    (((g : F) ^ 2 + 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) =
    (g : F) ^ (4 * i + 1)
  rw [hα2, hpd3, hp3, hgd2, hα_split]
  generalize (g : F) ^ (4 * i + 1) = β at hp1_ne ⊢
  generalize (g : F) ^ d = gd at hgd0 ⊢
  have hden1 : 4 * (gd * ((g : F) * ((g : F) * β))) ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero hgd0 (mul_ne_zero hg0 (mul_ne_zero hg0 hp1_ne)))
  have hden2 : 4 * ((g : F) * ((g : F) * β)) ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero hg0 (mul_ne_zero hg0 hp1_ne))
  field_simp [hden1, hden2, hp1_ne]
  ring

private lemma quadrinomial1_sum_2 {g : Fˣ} (hq : Nat.card F % 4 = 1) (i : ℕ) :
    -quadrinomial1CoeffA3 g i + quadrinomial1CoeffA2 g i -
      quadrinomial1CoeffA1 g i + quadrinomial1CoeffA0 g i =
    ((g : F) ^ (4 * i + 1))⁻¹ := by
  set d := (Nat.card F - 1) / 4
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  obtain ⟨hα2, hp3, hpd3, hgd2⟩ := quadrinomial1_pow_identities g i
  have hα_split : (g : F) ^ (4 * i + 2) = (g : F) * (g : F) ^ (4 * i + 1) := by
    rw [show 4 * i + 2 = 1 + (4 * i + 1) by omega, pow_add, pow_one]
  have hp1_ne : (g : F) ^ (4 * i + 1) ≠ 0 := pow_ne_zero _ hg0
  rw [quadrinomial1CoeffA3_def, quadrinomial1CoeffA2_def, quadrinomial1CoeffA1_def,
    quadrinomial1CoeffA0_def]
  change -((((g : F) ^ (d + 2) - 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3))) +
    (((g : F) ^ 2 - 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) -
    (((g : F) ^ (d + 2) + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) /
      (4 * (g : F) ^ (4 * i + d + 3)) +
    (((g : F) ^ 2 + 1) * ((g : F) ^ (2 * (4 * i + 2)) + 1)) / (4 * (g : F) ^ (4 * i + 3)) =
    ((g : F) ^ (4 * i + 1))⁻¹
  rw [hα2, hpd3, hp3, hgd2, hα_split]
  generalize (g : F) ^ (4 * i + 1) = β at hp1_ne ⊢
  generalize (g : F) ^ d = gd at hgd0 ⊢
  have hden1 : 4 * (gd * ((g : F) * ((g : F) * β))) ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero hgd0 (mul_ne_zero hg0 (mul_ne_zero hg0 hp1_ne)))
  have hden2 : 4 * ((g : F) * ((g : F) * β)) ≠ 0 :=
    mul_ne_zero h4 (mul_ne_zero hg0 (mul_ne_zero hg0 hp1_ne))
  field_simp [hden1, hden2, hp1_ne]
  ring

end Definitions

section Proofs

variable {F : Type*} [Field F] [Finite F]

private lemma trinomial_sum_even_pos {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1)
    (i : ℕ) :
    trinomialCoeffA2 g i + trinomialCoeffA1 g i + trinomialCoeffA0 g i =
      (g : F) ^ (4 * i + 2) := by
  set d := (Nat.card F - 1) / 4
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ hg0
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  have hsq : ((g : F) ^ d + 1) ^ 2 = 2 * (g : F) ^ d := hg.pow_d_add_one_sq hq
  have hα2 : (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hpow_split : (g : F) ^ (4 * i + d + 2) = (g : F) ^ d * (g : F) ^ (4 * i + 2) := by
    have hidx : 4 * i + d + 2 = d + (4 * i + 2) := by omega
    rw [hidx, pow_add]
  rw [trinomialCoeffA2_def, trinomialCoeffA1_def, trinomialCoeffA0_def]
  change (g : F) ^ d *
      ((((g : F) ^ d + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) / (4 * (g : F) ^ (4 * i + d + 2))) +
      (((g : F) ^ d + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) / (4 * (g : F) ^ (4 * i + d + 2)) +
      ((g : F) ^ (2 * (4 * i + 2)) + 1) / (2 * (g : F) ^ (4 * i + 2)) = (g : F) ^ (4 * i + 2)
  rw [hα2, hpow_split]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  generalize (g : F) ^ d = gd at hgd0 hsq ⊢
  have hden1 : 4 * (gd * α) ≠ 0 := mul_ne_zero h4 (mul_ne_zero hgd0 hα0)
  have hden2 : 2 * α ≠ 0 := mul_ne_zero h2 hα0
  field_simp [hden1, hden2]
  linear_combination 2 * (α ^ 2 - 1) * hsq

private lemma trinomial_sum_even_neg {g : Fˣ} (hg : IsGenerator g) (hq : Nat.card F % 4 = 1)
    (i : ℕ) :
    -trinomialCoeffA2 g i - trinomialCoeffA1 g i + trinomialCoeffA0 g i =
      ((g : F) ^ (4 * i + 2))⁻¹ := by
  set d := (Nat.card F - 1) / 4
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_card_mod_four hq
  have h4 : (4 : F) ≠ 0 := four_ne_zero_of_card_mod_four hq
  have hg0 : (g : F) ≠ 0 := Units.ne_zero g
  have hα0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ hg0
  have hgd0 : (g : F) ^ d ≠ 0 := pow_ne_zero _ hg0
  have hsq : ((g : F) ^ d + 1) ^ 2 = 2 * (g : F) ^ d := hg.pow_d_add_one_sq hq
  have hα2 : (g : F) ^ (2 * (4 * i + 2)) = ((g : F) ^ (4 * i + 2)) ^ 2 := by
    rw [mul_comm, pow_mul]
  have hpow_split : (g : F) ^ (4 * i + d + 2) = (g : F) ^ d * (g : F) ^ (4 * i + 2) := by
    have hidx : 4 * i + d + 2 = d + (4 * i + 2) := by omega
    rw [hidx, pow_add]
  rw [trinomialCoeffA2_def, trinomialCoeffA1_def, trinomialCoeffA0_def]
  change -((g : F) ^ d *
      ((((g : F) ^ d + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) / (4 * (g : F) ^ (4 * i + d + 2)))) -
      (((g : F) ^ d + 1) * ((g : F) ^ (2 * (4 * i + 2)) - 1)) / (4 * (g : F) ^ (4 * i + d + 2)) +
      ((g : F) ^ (2 * (4 * i + 2)) + 1) / (2 * (g : F) ^ (4 * i + 2)) =
    ((g : F) ^ (4 * i + 2))⁻¹
  rw [hα2, hpow_split]
  generalize (g : F) ^ (4 * i + 2) = α at hα0 ⊢
  generalize (g : F) ^ d = gd at hgd0 hsq ⊢
  have hden1 : 4 * (gd * α) ≠ 0 := mul_ne_zero h4 (mul_ne_zero hgd0 hα0)
  have hden2 : 2 * α ≠ 0 := mul_ne_zero h2 hα0
  field_simp [hden1, hden2, hα0]
  linear_combination -2 * (α ^ 2 - 1) * hsq

/-- Theorem 1 (`\label{t1}`), Case (i): $f(g^{4k}) = g^{4(k+i)+2}$. -/
theorem eval_involutionTrinomial_four_mul {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionTrinomial g i).eval ((g : F) ^ (4 * k)) = (g : F) ^ (4 * (k + i) + 2) := by
  set d := (Nat.card F - 1) / 4
  have hd_pow : ((g : F) ^ (4 * k)) ^ d = 1 := by
    rw [← pow_mul, show (4 * k) * d = ((Nat.card F - 1) / 4) * (4 * k) by dsimp [d]; ring,
      pow_mul]
    exact hg.pow_d_pow_four_mul hq k
  have h3d_pow : ((g : F) ^ (4 * k)) ^ (3 * d) = 1 := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow, one_pow]
  rw [involutionTrinomial_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ d 1, pow_one, h3d_pow, hd_pow]
  have hfactor :
      trinomialCoeffA2 g i * (1 * (g : F) ^ (4 * k)) +
        trinomialCoeffA1 g i * (1 * (g : F) ^ (4 * k)) +
        trinomialCoeffA0 g i * (g : F) ^ (4 * k) =
      (g : F) ^ (4 * k) *
        (trinomialCoeffA2 g i + trinomialCoeffA1 g i + trinomialCoeffA0 g i) := by
    ring
  rw [hfactor, trinomial_sum_even_pos hg hq i, ← pow_add]
  congr 1
  omega

/-- Theorem 1 (`\label{t1}`), Case (ii): $f(g^{4(k+i)+2}) = g^{4k}$. -/
theorem eval_involutionTrinomial_four_mul_add_two {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionTrinomial g i).eval ((g : F) ^ (4 * (k + i) + 2)) = (g : F) ^ (4 * k) := by
  set d := (Nat.card F - 1) / 4
  have h2d : (g : F) ^ (2 * d) = -1 := hg.pow_two_mul_d hq
  have hd_pow : ((g : F) ^ (4 * (k + i) + 2)) ^ d = -1 := by
    rw [← pow_mul, show (4 * (k + i) + 2) * d = d * (4 * (k + i)) + 2 * d by ring,
      pow_add, pow_mul, hg.pow_d_pow_four_mul hq (k + i), one_mul, h2d]
  have h3d_pow : ((g : F) ^ (4 * (k + i) + 2)) ^ (3 * d) = -1 := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow]
    norm_num
  rw [involutionTrinomial_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ d 1, pow_one, h3d_pow, hd_pow]
  have hfactor :
      trinomialCoeffA2 g i * (-1 * (g : F) ^ (4 * (k + i) + 2)) +
        trinomialCoeffA1 g i * (-1 * (g : F) ^ (4 * (k + i) + 2)) +
        trinomialCoeffA0 g i * (g : F) ^ (4 * (k + i) + 2) =
      (g : F) ^ (4 * (k + i) + 2) *
        (-trinomialCoeffA2 g i - trinomialCoeffA1 g i + trinomialCoeffA0 g i) := by
    ring
  have hne0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  rw [hfactor, trinomial_sum_even_neg hg hq i,
    show 4 * (k + i) + 2 = 4 * k + (4 * i + 2) by omega, pow_add,
    mul_assoc, mul_inv_cancel₀ hne0, mul_one]

/-- Theorem 1 (`\label{t1}`), Case (iii): $f(g^{4k+1}) = g^{4(k+i)+3}$. -/
theorem eval_involutionTrinomial_four_mul_add_one {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionTrinomial g i).eval ((g : F) ^ (4 * k + 1)) = (g : F) ^ (4 * (k + i) + 3) := by
  set d := (Nat.card F - 1) / 4
  have hd_pow : ((g : F) ^ (4 * k + 1)) ^ d = (g : F) ^ d := by
    rw [← pow_mul, show (4 * k + 1) * d = d * (4 * k) + d by ring,
      pow_add, pow_mul, hg.pow_d_pow_four_mul hq k, one_mul]
  have h3d_pow : ((g : F) ^ (4 * k + 1)) ^ (3 * d) = -(g : F) ^ d := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow,
      show ((g : F) ^ d) ^ 3 = ((g : F) ^ d) ^ 2 * (g : F) ^ d by ring, hg.pow_d_sq hq]
    ring
  have hcoeff :
      trinomialCoeffA2 g i * -(g : F) ^ d + trinomialCoeffA1 g i * (g : F) ^ d +
        trinomialCoeffA0 g i =
      trinomialCoeffA2 g i + trinomialCoeffA1 g i + trinomialCoeffA0 g i := by
    rw [trinomialCoeffA2_def]
    change ((g : F) ^ d * trinomialCoeffA1 g i) * -(g : F) ^ d +
        trinomialCoeffA1 g i * (g : F) ^ d + trinomialCoeffA0 g i =
      (g : F) ^ d * trinomialCoeffA1 g i + trinomialCoeffA1 g i + trinomialCoeffA0 g i
    have hgd2 : ((g : F) ^ d) ^ 2 = -1 := hg.pow_d_sq hq
    linear_combination -trinomialCoeffA1 g i * hgd2
  rw [involutionTrinomial_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ d 1, pow_one, h3d_pow, hd_pow]
  have hfactor :
      trinomialCoeffA2 g i * (-(g : F) ^ d * (g : F) ^ (4 * k + 1)) +
        trinomialCoeffA1 g i * ((g : F) ^ d * (g : F) ^ (4 * k + 1)) +
        trinomialCoeffA0 g i * (g : F) ^ (4 * k + 1) =
      (g : F) ^ (4 * k + 1) *
        (trinomialCoeffA2 g i * -(g : F) ^ d + trinomialCoeffA1 g i * (g : F) ^ d +
          trinomialCoeffA0 g i) := by
    ring
  rw [hfactor, hcoeff, trinomial_sum_even_pos hg hq i, ← pow_add]
  congr 1
  omega

/-- Theorem 1 (`\label{t1}`), Case (iv): $f(g^{4(k+i)+3}) = g^{4k+1}$. -/
theorem eval_involutionTrinomial_four_mul_add_three {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionTrinomial g i).eval ((g : F) ^ (4 * (k + i) + 3)) = (g : F) ^ (4 * k + 1) := by
  set d := (Nat.card F - 1) / 4
  have h2d : (g : F) ^ (2 * d) = -1 := hg.pow_two_mul_d hq
  have hd_pow : ((g : F) ^ (4 * (k + i) + 3)) ^ d = -(g : F) ^ d := by
    rw [← pow_mul, show (4 * (k + i) + 3) * d = d * (4 * (k + i)) + (2 * d + d) by ring,
      pow_add, pow_add, pow_mul, hg.pow_d_pow_four_mul hq (k + i), one_mul, h2d]
    ring
  have h3d_pow : ((g : F) ^ (4 * (k + i) + 3)) ^ (3 * d) = (g : F) ^ d := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow,
      show (-(g : F) ^ d) ^ 3 = -(((g : F) ^ d) ^ 2 * (g : F) ^ d) by ring, hg.pow_d_sq hq]
    ring
  have hcoeff :
      trinomialCoeffA2 g i * (g : F) ^ d + trinomialCoeffA1 g i * -(g : F) ^ d +
        trinomialCoeffA0 g i =
      -trinomialCoeffA2 g i - trinomialCoeffA1 g i + trinomialCoeffA0 g i := by
    rw [trinomialCoeffA2_def]
    change ((g : F) ^ d * trinomialCoeffA1 g i) * (g : F) ^ d +
        trinomialCoeffA1 g i * -(g : F) ^ d + trinomialCoeffA0 g i =
      -((g : F) ^ d * trinomialCoeffA1 g i) - trinomialCoeffA1 g i + trinomialCoeffA0 g i
    have hgd2 : ((g : F) ^ d) ^ 2 = -1 := hg.pow_d_sq hq
    linear_combination trinomialCoeffA1 g i * hgd2
  rw [involutionTrinomial_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ d 1, pow_one, h3d_pow, hd_pow]
  have hfactor :
      trinomialCoeffA2 g i * ((g : F) ^ d * (g : F) ^ (4 * (k + i) + 3)) +
        trinomialCoeffA1 g i * (-(g : F) ^ d * (g : F) ^ (4 * (k + i) + 3)) +
        trinomialCoeffA0 g i * (g : F) ^ (4 * (k + i) + 3) =
      (g : F) ^ (4 * (k + i) + 3) *
        (trinomialCoeffA2 g i * (g : F) ^ d + trinomialCoeffA1 g i * -(g : F) ^ d +
          trinomialCoeffA0 g i) := by
    ring
  have hne0 : (g : F) ^ (4 * i + 2) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  rw [hfactor, hcoeff, trinomial_sum_even_neg hg hq i,
    show 4 * (k + i) + 3 = (4 * k + 1) + (4 * i + 2) by omega, pow_add,
    mul_assoc, mul_inv_cancel₀ hne0, mul_one]

private lemma g_pow_four_mul_shift {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    ∀ r : ℕ, (g : F) ^ (4 * k + r) =
      (g : F) ^ (4 * ((k + (Nat.card F - 1) / 4 * i - i) + i) + r) := by
  set d := (Nat.card F - 1) / 4
  have hle : i ≤ k + d * i := by
    have hd_pos : 0 < d := by
      have := Finite.one_lt_card (α := F)
      omega
    nlinarith
  intro r
  calc
    (g : F) ^ (4 * k + r) = (g : F) ^ (4 * k) * (g : F) ^ r := pow_add _ _ _
    _ = ((g : F) ^ (4 * k) * ((g : F) ^ (4 * ((Nat.card F - 1) / 4))) ^ i) * (g : F) ^ r := by
      rw [hg.pow_four_mul_d hq, one_pow, mul_one]
    _ = (g : F) ^ (4 * (k + d * i) + r) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      dsimp [d]
      ring
    _ = (g : F) ^ (4 * ((k + d * i - i) + i) + r) := by congr 1; omega

/-- **Theorem 1 (`\label{t1}`)**: Over a finite field $F$ with $|F| \equiv 1 \pmod 4$,
$d = (|F| - 1) / 4$, generator $g \in F^\times$, and $0 \le i < d$, the trinomial
`involutionTrinomial g i` is an involution on $F$. -/
theorem isInvolutivePoly_involutionTrinomial {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    IsInvolutivePoly (involutionTrinomial g i) := by
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [involutionTrinomial_def]
    simp
  · obtain ⟨k, r, hr, rfl⟩ := hg.exists_four_mul_add_rem hx
    have hshift := g_pow_four_mul_shift hg hq i k
    set m := k + (Nat.card F - 1) / 4 * i - i
    interval_cases r
    · simp only [add_zero]
      rw [eval_involutionTrinomial_four_mul hg hq i k,
        eval_involutionTrinomial_four_mul_add_two hg hq i k]
    · rw [eval_involutionTrinomial_four_mul_add_one hg hq i k,
        eval_involutionTrinomial_four_mul_add_three hg hq i k]
    · rw [hshift 2, eval_involutionTrinomial_four_mul_add_two hg hq i m,
        eval_involutionTrinomial_four_mul hg hq i m]
    · rw [hshift 3, eval_involutionTrinomial_four_mul_add_three hg hq i m,
        eval_involutionTrinomial_four_mul_add_one hg hq i m]

/-- **Theorem 1 (`\label{t1}`)**: `involutionTrinomial g i` is a permutation polynomial over $F$. -/
theorem isPermutation_involutionTrinomial {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    (involutionTrinomial g i).IsPermutation :=
  (isInvolutivePoly_involutionTrinomial hg hq i).isPermutation

/-- **Theorem 1 (`\label{t1}`)**: Zero is the unique fixed point of `involutionTrinomial g i` in
$F$ when $0 \le i < d$. -/
theorem fixedPoint_involutionTrinomial_iff {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) (x : F) :
    (involutionTrinomial g i).eval x = x ↔ x = 0 := by
  constructor
  · intro hfix
    by_contra hx
    obtain ⟨k, r, hr, rfl⟩ := hg.exists_four_mul_add_rem hx
    have hshift := g_pow_four_mul_shift hg hq i k
    set m := k + (Nat.card F - 1) / 4 * i - i
    have hslt : 4 * i + 2 < 4 * ((Nat.card F - 1) / 4) := by omega
    interval_cases r
    · simp only [add_zero] at hfix
      rw [eval_involutionTrinomial_four_mul hg hq i k,
        show 4 * (k + i) + 2 = (4 * k) + (4 * i + 2) by omega, pow_add] at hfix
      exact hg.mul_pow_ne_self (by omega) hslt hx hfix
    · rw [eval_involutionTrinomial_four_mul_add_one hg hq i k,
        show 4 * (k + i) + 3 = (4 * k + 1) + (4 * i + 2) by omega, pow_add] at hfix
      exact hg.mul_pow_ne_self (by omega) hslt hx hfix
    · rw [hshift 2, eval_involutionTrinomial_four_mul_add_two hg hq i m] at hfix
      have hsymm : (g : F) ^ (4 * (m + i) + 2) = (g : F) ^ (4 * m) := hfix.symm
      rw [show 4 * (m + i) + 2 = 4 * m + (4 * i + 2) by omega, pow_add] at hsymm
      exact hg.mul_pow_ne_self (by omega) hslt (pow_ne_zero _ (Units.ne_zero g)) hsymm
    · rw [hshift 3, eval_involutionTrinomial_four_mul_add_three hg hq i m] at hfix
      have hsymm : (g : F) ^ (4 * (m + i) + 3) = (g : F) ^ (4 * m + 1) := hfix.symm
      rw [show 4 * (m + i) + 3 = (4 * m + 1) + (4 * i + 2) by omega, pow_add] at hsymm
      exact hg.mul_pow_ne_self (by omega) hslt (pow_ne_zero _ (Units.ne_zero g)) hsymm
  · rintro rfl
    rw [involutionTrinomial_def]
    simp

/-- As $i$ varies over $0 \le i < (|F| - 1)/4$, the trinomials `involutionTrinomial g i` are
pairwise distinct (and induce distinct permutations of $F$). -/
theorem injOn_involutionTrinomial {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < (Nat.card F - 1) / 4) (hi₂ : i₂ < (Nat.card F - 1) / 4)
    (heq : involutionTrinomial g i₁ = involutionTrinomial g i₂) :
    i₁ = i₂ := by
  have heval : (involutionTrinomial g i₁).eval ((g : F) ^ (4 * 0)) =
      (involutionTrinomial g i₂).eval ((g : F) ^ (4 * 0)) := by
    rw [heq]
  rw [eval_involutionTrinomial_four_mul hg hq i₁ 0,
    eval_involutionTrinomial_four_mul hg hq i₂ 0] at heval
  simp only [zero_add] at heval
  exact hg.injOn_four_mul_add_two hi₁ hi₂ heval

/-- Theorem 2 (`\label{t2}`), Swap 1 forward: $f(g^{4k}) = g^{4(k+i)+3}$. -/
theorem eval_involutionQuadrinomial1_four_mul {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionQuadrinomial1 g i).eval ((g : F) ^ (4 * k)) = (g : F) ^ (4 * (k + i) + 3) := by
  set d := (Nat.card F - 1) / 4
  have hd_pow : ((g : F) ^ (4 * k)) ^ d = 1 := by
    rw [← pow_mul, show (4 * k) * d = ((Nat.card F - 1) / 4) * (4 * k) by dsimp [d]; ring,
      pow_mul]
    exact hg.pow_d_pow_four_mul hq k
  have h2d_pow : ((g : F) ^ (4 * k)) ^ (2 * d) = 1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hd_pow, one_pow]
  have h3d_pow : ((g : F) ^ (4 * k)) ^ (3 * d) = 1 := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow, one_pow]
  rw [involutionQuadrinomial1_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ (2 * d) 1, pow_add _ d 1, pow_one, h3d_pow, h2d_pow, hd_pow]
  have hfactor :
      quadrinomial1CoeffA3 g i * (1 * (g : F) ^ (4 * k)) +
        quadrinomial1CoeffA2 g i * (1 * (g : F) ^ (4 * k)) +
        quadrinomial1CoeffA1 g i * (1 * (g : F) ^ (4 * k)) +
        quadrinomial1CoeffA0 g i * (g : F) ^ (4 * k) =
      (g : F) ^ (4 * k) *
        (quadrinomial1CoeffA3 g i + quadrinomial1CoeffA2 g i +
          quadrinomial1CoeffA1 g i + quadrinomial1CoeffA0 g i) := by
    ring
  rw [hfactor, quadrinomial1_sum_0 hq i, ← pow_add]
  congr 1
  omega

/-- Theorem 2 (`\label{t2}`), Swap 1 backward: $f(g^{4(k+i)+3}) = g^{4k}$. -/
theorem eval_involutionQuadrinomial1_four_mul_add_three {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionQuadrinomial1 g i).eval ((g : F) ^ (4 * (k + i) + 3)) = (g : F) ^ (4 * k) := by
  set d := (Nat.card F - 1) / 4
  have h2d : (g : F) ^ (2 * d) = -1 := hg.pow_two_mul_d hq
  have hd_pow : ((g : F) ^ (4 * (k + i) + 3)) ^ d = -(g : F) ^ d := by
    calc
      ((g : F) ^ (4 * (k + i) + 3)) ^ d
          = ((g : F) ^ ((Nat.card F - 1) / 4)) ^ (4 * (k + i)) *
              ((g : F) ^ (2 * d) * (g : F) ^ d) := by
            rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
            congr 1
            dsimp [d]
            ring
      _ = -(g : F) ^ d := by
            rw [hg.pow_d_pow_four_mul hq (k + i), one_mul, h2d]
            ring
  have h2d_pow : ((g : F) ^ (4 * (k + i) + 3)) ^ (2 * d) = -1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hd_pow, neg_sq, hg.pow_d_sq hq]
  have h3d_pow : ((g : F) ^ (4 * (k + i) + 3)) ^ (3 * d) = (g : F) ^ d := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow,
      show (-(g : F) ^ d) ^ 3 = -(((g : F) ^ d) ^ 2 * (g : F) ^ d) by ring, hg.pow_d_sq hq]
    ring
  rw [involutionQuadrinomial1_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ (2 * d) 1, pow_add _ d 1, pow_one, h3d_pow, h2d_pow, hd_pow]
  have hfactor :
      quadrinomial1CoeffA3 g i * ((g : F) ^ d * (g : F) ^ (4 * (k + i) + 3)) +
        quadrinomial1CoeffA2 g i * (-1 * (g : F) ^ (4 * (k + i) + 3)) +
        quadrinomial1CoeffA1 g i * (-(g : F) ^ d * (g : F) ^ (4 * (k + i) + 3)) +
        quadrinomial1CoeffA0 g i * (g : F) ^ (4 * (k + i) + 3) =
      (g : F) ^ (4 * (k + i) + 3) *
        (quadrinomial1CoeffA3 g i * (g : F) ^ d - quadrinomial1CoeffA2 g i -
          quadrinomial1CoeffA1 g i * (g : F) ^ d + quadrinomial1CoeffA0 g i) := by
    ring
  have hne0 : (g : F) ^ (4 * i + 3) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  rw [hfactor, quadrinomial1_sum_3 hq i,
    show 4 * (k + i) + 3 = 4 * k + (4 * i + 3) by omega, pow_add,
    mul_assoc, mul_inv_cancel₀ hne0, mul_one]

/-- Theorem 2 (`\label{t2}`), Swap 2 forward: $f(g^{4k+1}) = g^{4(k+i)+2}$. -/
theorem eval_involutionQuadrinomial1_four_mul_add_one {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionQuadrinomial1 g i).eval ((g : F) ^ (4 * k + 1)) = (g : F) ^ (4 * (k + i) + 2) := by
  set d := (Nat.card F - 1) / 4
  have hd_pow : ((g : F) ^ (4 * k + 1)) ^ d = (g : F) ^ d := by
    calc
      ((g : F) ^ (4 * k + 1)) ^ d
          = ((g : F) ^ ((Nat.card F - 1) / 4)) ^ (4 * k) * (g : F) ^ d := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            dsimp [d]
            ring
      _ = (g : F) ^ d := by rw [hg.pow_d_pow_four_mul hq k, one_mul]
  have h2d_pow : ((g : F) ^ (4 * k + 1)) ^ (2 * d) = -1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hd_pow, hg.pow_d_sq hq]
  have h3d_pow : ((g : F) ^ (4 * k + 1)) ^ (3 * d) = -(g : F) ^ d := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow,
      show ((g : F) ^ d) ^ 3 = ((g : F) ^ d) ^ 2 * (g : F) ^ d by ring, hg.pow_d_sq hq]
    ring
  rw [involutionQuadrinomial1_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ (2 * d) 1, pow_add _ d 1, pow_one, h3d_pow, h2d_pow, hd_pow]
  have hfactor :
      quadrinomial1CoeffA3 g i * (-(g : F) ^ d * (g : F) ^ (4 * k + 1)) +
        quadrinomial1CoeffA2 g i * (-1 * (g : F) ^ (4 * k + 1)) +
        quadrinomial1CoeffA1 g i * ((g : F) ^ d * (g : F) ^ (4 * k + 1)) +
        quadrinomial1CoeffA0 g i * (g : F) ^ (4 * k + 1) =
      (g : F) ^ (4 * k + 1) *
        (-quadrinomial1CoeffA3 g i * (g : F) ^ d - quadrinomial1CoeffA2 g i +
          quadrinomial1CoeffA1 g i * (g : F) ^ d + quadrinomial1CoeffA0 g i) := by
    ring
  rw [hfactor, quadrinomial1_sum_1 hq i, ← pow_add]
  congr 1
  omega

/-- Theorem 2 (`\label{t2}`), Swap 2 backward: $f(g^{4(k+i)+2}) = g^{4k+1}$. -/
theorem eval_involutionQuadrinomial1_four_mul_add_two {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i k : ℕ) :
    (involutionQuadrinomial1 g i).eval ((g : F) ^ (4 * (k + i) + 2)) = (g : F) ^ (4 * k + 1) := by
  set d := (Nat.card F - 1) / 4
  have h2d : (g : F) ^ (2 * d) = -1 := hg.pow_two_mul_d hq
  have hd_pow : ((g : F) ^ (4 * (k + i) + 2)) ^ d = -1 := by
    calc
      ((g : F) ^ (4 * (k + i) + 2)) ^ d
          = ((g : F) ^ ((Nat.card F - 1) / 4)) ^ (4 * (k + i)) * (g : F) ^ (2 * d) := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
            congr 1
            dsimp [d]
            ring
      _ = -1 := by rw [hg.pow_d_pow_four_mul hq (k + i), one_mul, h2d]
  have h2d_pow : ((g : F) ^ (4 * (k + i) + 2)) ^ (2 * d) = 1 := by
    rw [show 2 * d = d * 2 by ring, pow_mul, hd_pow, neg_sq, one_pow]
  have h3d_pow : ((g : F) ^ (4 * (k + i) + 2)) ^ (3 * d) = -1 := by
    rw [show 3 * d = d * 3 by ring, pow_mul, hd_pow]
    norm_num
  rw [involutionQuadrinomial1_def]
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
  rw [pow_add _ (3 * d) 1, pow_add _ (2 * d) 1, pow_add _ d 1, pow_one, h3d_pow, h2d_pow, hd_pow]
  have hfactor :
      quadrinomial1CoeffA3 g i * (-1 * (g : F) ^ (4 * (k + i) + 2)) +
        quadrinomial1CoeffA2 g i * (1 * (g : F) ^ (4 * (k + i) + 2)) +
        quadrinomial1CoeffA1 g i * (-1 * (g : F) ^ (4 * (k + i) + 2)) +
        quadrinomial1CoeffA0 g i * (g : F) ^ (4 * (k + i) + 2) =
      (g : F) ^ (4 * (k + i) + 2) *
        (-quadrinomial1CoeffA3 g i + quadrinomial1CoeffA2 g i -
          quadrinomial1CoeffA1 g i + quadrinomial1CoeffA0 g i) := by
    ring
  have hne0 : (g : F) ^ (4 * i + 1) ≠ 0 := pow_ne_zero _ (Units.ne_zero g)
  rw [hfactor, quadrinomial1_sum_2 hq i,
    show 4 * (k + i) + 2 = (4 * k + 1) + (4 * i + 1) by omega, pow_add,
    mul_assoc, mul_inv_cancel₀ hne0, mul_one]

/-- **Theorem 2 (`\label{t2}`)**: Over a finite field $F$ with $|F| \equiv 1 \pmod 4$,
$d = (|F| - 1) / 4$, generator $g \in F^\times$, and $0 \le i < d$, the quadrinomial
`involutionQuadrinomial1 g i` is an involution on $F$. -/
theorem isInvolutivePoly_involutionQuadrinomial1 {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    IsInvolutivePoly (involutionQuadrinomial1 g i) := by
  intro x
  dsimp only
  by_cases hx : x = 0
  · subst hx
    rw [involutionQuadrinomial1_def]
    simp
  · obtain ⟨k, r, hr, rfl⟩ := hg.exists_four_mul_add_rem hx
    have hshift := g_pow_four_mul_shift hg hq i k
    set m := k + (Nat.card F - 1) / 4 * i - i
    interval_cases r
    · simp only [add_zero]
      rw [eval_involutionQuadrinomial1_four_mul hg hq i k,
        eval_involutionQuadrinomial1_four_mul_add_three hg hq i k]
    · rw [eval_involutionQuadrinomial1_four_mul_add_one hg hq i k,
        eval_involutionQuadrinomial1_four_mul_add_two hg hq i k]
    · rw [hshift 2, eval_involutionQuadrinomial1_four_mul_add_two hg hq i m,
        eval_involutionQuadrinomial1_four_mul_add_one hg hq i m]
    · rw [hshift 3, eval_involutionQuadrinomial1_four_mul_add_three hg hq i m,
        eval_involutionQuadrinomial1_four_mul hg hq i m]

/-- **Theorem 2 (`\label{t2}`)**: `involutionQuadrinomial1 g i` is a permutation polynomial over
$F$. -/
theorem isPermutation_involutionQuadrinomial1 {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) (i : ℕ) :
    (involutionQuadrinomial1 g i).IsPermutation :=
  (isInvolutivePoly_involutionQuadrinomial1 hg hq i).isPermutation

/-- **Theorem 2 (`\label{t2}`)**: Zero is the unique fixed point of `involutionQuadrinomial1 g i`
in $F$ when $0 \le i < d$. -/
theorem fixedPoint_involutionQuadrinomial1_iff {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i : ℕ} (hi : i < (Nat.card F - 1) / 4) (x : F) :
    (involutionQuadrinomial1 g i).eval x = x ↔ x = 0 := by
  constructor
  · intro hfix
    by_contra hx
    obtain ⟨k, r, hr, rfl⟩ := hg.exists_four_mul_add_rem hx
    have hshift := g_pow_four_mul_shift hg hq i k
    set m := k + (Nat.card F - 1) / 4 * i - i
    have hslt1 : 4 * i + 1 < 4 * ((Nat.card F - 1) / 4) := by omega
    have hslt3 : 4 * i + 3 < 4 * ((Nat.card F - 1) / 4) := by omega
    interval_cases r
    · simp only [add_zero] at hfix
      rw [eval_involutionQuadrinomial1_four_mul hg hq i k,
        show 4 * (k + i) + 3 = (4 * k) + (4 * i + 3) by omega, pow_add] at hfix
      exact hg.mul_pow_ne_self (by omega) hslt3 hx hfix
    · rw [eval_involutionQuadrinomial1_four_mul_add_one hg hq i k,
        show 4 * (k + i) + 2 = (4 * k + 1) + (4 * i + 1) by omega, pow_add] at hfix
      exact hg.mul_pow_ne_self (by omega) hslt1 hx hfix
    · rw [hshift 2, eval_involutionQuadrinomial1_four_mul_add_two hg hq i m] at hfix
      have hsymm : (g : F) ^ (4 * (m + i) + 2) = (g : F) ^ (4 * m + 1) := hfix.symm
      rw [show 4 * (m + i) + 2 = (4 * m + 1) + (4 * i + 1) by omega, pow_add] at hsymm
      exact hg.mul_pow_ne_self (by omega) hslt1 (pow_ne_zero _ (Units.ne_zero g)) hsymm
    · rw [hshift 3, eval_involutionQuadrinomial1_four_mul_add_three hg hq i m] at hfix
      have hsymm : (g : F) ^ (4 * (m + i) + 3) = (g : F) ^ (4 * m) := hfix.symm
      rw [show 4 * (m + i) + 3 = (4 * m) + (4 * i + 3) by omega, pow_add] at hsymm
      exact hg.mul_pow_ne_self (by omega) hslt3 (pow_ne_zero _ (Units.ne_zero g)) hsymm
  · rintro rfl
    rw [involutionQuadrinomial1_def]
    simp

/-- As $i$ varies over $0 \le i < (|F| - 1)/4$, the quadrinomials `involutionQuadrinomial1 g i` are
pairwise distinct. -/
theorem injOn_involutionQuadrinomial1 {g : Fˣ} (hg : IsGenerator g)
    (hq : Nat.card F % 4 = 1) {i₁ i₂ : ℕ}
    (hi₁ : i₁ < (Nat.card F - 1) / 4) (hi₂ : i₂ < (Nat.card F - 1) / 4)
    (heq : involutionQuadrinomial1 g i₁ = involutionQuadrinomial1 g i₂) :
    i₁ = i₂ := by
  have heval : (involutionQuadrinomial1 g i₁).eval ((g : F) ^ (4 * 0)) =
      (involutionQuadrinomial1 g i₂).eval ((g : F) ^ (4 * 0)) := by
    rw [heq]
  rw [eval_involutionQuadrinomial1_four_mul hg hq i₁ 0,
    eval_involutionQuadrinomial1_four_mul hg hq i₂ 0] at heval
  simp only [zero_add] at heval
  have heval2 : (g : F) * (g : F) ^ (4 * i₁ + 2) = (g : F) * (g : F) ^ (4 * i₂ + 2) := by
    simpa [pow_succ'] using heval
  exact hg.injOn_four_mul_add_two hi₁ hi₂ (mul_left_cancel₀ (Units.ne_zero g) heval2)

end Proofs

end Papers.arxiv_2311_14240
