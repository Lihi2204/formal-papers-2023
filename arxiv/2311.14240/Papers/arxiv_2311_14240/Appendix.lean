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

public import Papers.arxiv_2311_14240.FixedPointFreeInvolutions
public import Papers.arxiv_2311_14240.MoreFixedPointInvolutions

import Mathlib.Data.ZMod.Basic

/-!
# Appendix: Concrete Involutory Trinomials and Quadrinomials over $\mathbf{F}_{41}$

This module formalizes the Appendix (`\section*{Appendix}`, lines 535–619) of Anitha G and
P Vanchinathan, *Involutary pemutations over finite fields given by trinomials and quadrinomials*
(`arXiv:2311.14240v1`):

1. **Primitive root $g = 6 \in \mathbf{F}_{41}^\times$ (`g41`, `isGenerator_g41`)**:
   over $\mathbf{F}_{41} = \mathbf{Z}/41\mathbf{Z}$, $q - 1 = 40 = 4 \cdot 10$ ($d = 10$), and
   $g = 6$ generates $\mathbf{F}_{41}^\times$.
2. **40 explicit involutory polynomials over $\mathbf{F}_{41}$ (`appendixTheorem1Coeffs`,
   `appendixTheorem2Coeffs`, `appendixTheorem3ACoeffs`, `appendixTheorem3BCoeffs`)**:
   evaluating `involutionTrinomial g41 i`, `involutionQuadrinomial1 g41 i`,
   `involutionQuadrinomial2A g41 i`, and `involutionQuadrinomial2B g41 i` for
   $i \in \{0, 1, \dots, 9\}$ yields the exact 40 polynomials tabulated in the Appendix
   (lines 542–619).
3. **Involutivity, fixed-point counts, and cycle types**:
   - The 20 polynomials from Theorems 1 and 2 (`\label{t1}`, `\label{t2}`) are involutions over
     $\mathbf{F}_{41}$ with $0$ as their unique fixed point (fixed-point count $1$, cycle type
     $2^{20} + 1^1$).
   - The 20 polynomials from Theorem 3(a) and 3(b) (`\label{t3}`) are involutions over
     $\mathbf{F}_{41}$ with $21$ fixed points (cycle type $2^{10} + 1^{21}$).

## Main declarations

- `g41`, `isGenerator_g41`: the primitive root $6 \in (\mathbf{Z}/41\mathbf{Z})^\times$.
- `appendixTrinomial41`, `appendixQuadrinomial41`: polynomial constructors for the Appendix
  tables over `ZMod 41`.
- `appendixTheorem1Coeffs`, `appendixTheorem2Coeffs`, `appendixTheorem3ACoeffs`,
  `appendixTheorem3BCoeffs`: the four 10-element coefficient tables from lines 542–619 of
  `main.tex`.
- `involutionTrinomial_g41_eq_appendix`, `involutionQuadrinomial1_g41_eq_appendix`,
  `involutionQuadrinomial2A_g41_eq_appendix`, `involutionQuadrinomial2B_g41_eq_appendix`:
  identification of the general Theorem 1, 2, 3(a), 3(b) formulas at
  $g = 6 \in \mathbf{F}_{41}^\times$ and $i < 10$ with the explicit Appendix polynomials.
- `forall_appendixTheorem1_involutive`, `forall_appendixTheorem2_involutive`,
  `forall_appendixTheorem3A_involutive`, `forall_appendixTheorem3B_involutive`:
  involutivity and fixed-point counts for all 40 Appendix polynomials.

## Source correspondence

- `main.tex`:
  - Appendix, Theorem 1 list (lines 540–554): `appendixTheorem1Coeffs`,
    `involutionTrinomial_g41_eq_appendix`, `forall_appendixTheorem1_involutive`.
  - Appendix, Theorem 2 list (lines 558–574): `appendixTheorem2Coeffs`,
    `involutionQuadrinomial1_g41_eq_appendix`, `forall_appendixTheorem2_involutive`.
  - Appendix, Theorem 3(a) list (lines 578–596): `appendixTheorem3ACoeffs`,
    `involutionQuadrinomial2A_g41_eq_appendix`, `forall_appendixTheorem3A_involutive`.
  - Appendix, Theorem 3(b) list (lines 599–619): `appendixTheorem3BCoeffs`,
    `involutionQuadrinomial2B_g41_eq_appendix`, `forall_appendixTheorem3B_involutive`.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2311_14240

local instance instFactPrime41 : Fact (Nat.Prime 41) := ⟨by decide⟩

section Definitions

/-- The primitive root $g = 6$ in $(\mathbf{Z}/41\mathbf{Z})^\times$. -/
def g41 : (ZMod 41)ˣ := Units.mk0 (6 : ZMod 41) (by decide)

/-- The trinomial $a_2 X^{31} + a_1 X^{11} + a_0 X$ over $\mathbf{F}_{41}$. -/
noncomputable def appendixTrinomial41 (a₂ a₁ a₀ : ZMod 41) : (ZMod 41)[X] :=
  C a₂ * X ^ 31 + C a₁ * X ^ 11 + C a₀ * X

/-- Definitional unfolding of `appendixTrinomial41`. -/
theorem appendixTrinomial41_def (a₂ a₁ a₀ : ZMod 41) :
    appendixTrinomial41 a₂ a₁ a₀ = C a₂ * X ^ 31 + C a₁ * X ^ 11 + C a₀ * X :=
  rfl

/-- The quadrinomial $a_3 X^{31} + a_2 X^{21} + a_1 X^{11} + a_0 X$ over $\mathbf{F}_{41}$. -/
noncomputable def appendixQuadrinomial41 (a₃ a₂ a₁ a₀ : ZMod 41) : (ZMod 41)[X] :=
  C a₃ * X ^ 31 + C a₂ * X ^ 21 + C a₁ * X ^ 11 + C a₀ * X

/-- Definitional unfolding of `appendixQuadrinomial41`. -/
theorem appendixQuadrinomial41_def (a₃ a₂ a₁ a₀ : ZMod 41) :
    appendixQuadrinomial41 a₃ a₂ a₁ a₀ =
      C a₃ * X ^ 31 + C a₂ * X ^ 21 + C a₁ * X ^ 11 + C a₀ * X :=
  rfl

/-- Coefficient triples $(a_2, a_1, a_0)$ for the 10 trinomials of Theorem 1 (`\label{t1}`)
over $\mathbf{F}_{41}$ (`main.tex` lines 542–554). -/
def appendixTheorem1Coeffs : List (ZMod 41 × ZMod 41 × ZMod 41) :=
  [(26, 29, 22), (3, 27, 9), (36, 37, 0), (3, 27, 32), (26, 29, 19),
   (15, 12, 19), (38, 14, 32), (5, 4, 0), (38, 14, 9), (15, 12, 22)]

/-- Coefficient quadruples $(a_3, a_2, a_1, a_0)$ for the 10 quadrinomials of Theorem 2
(`\label{t2}`) over $\mathbf{F}_{41}$ (`main.tex` lines 561–574). -/
def appendixTheorem2Coeffs : List (ZMod 41 × ZMod 41 × ZMod 41 × ZMod 41) :=
  [(11, 30, 32, 20), (6, 16, 10, 38), (31, 0, 38, 0), (6, 25, 10, 3), (11, 11, 32, 21),
   (30, 11, 9, 21), (35, 25, 31, 3), (10, 0, 3, 0), (35, 16, 31, 38), (30, 30, 9, 20)]

/-- Coefficient quadruples $(a_3, a_2, a_1, a_0)$ for the 10 quadrinomials of Theorem 3(a)
(`\label{t3}`) over $\mathbf{F}_{41}$ (`main.tex` lines 581–596). -/
def appendixTheorem3ACoeffs : List (ZMod 41 × ZMod 41 × ZMod 41 × ZMod 41) :=
  [(7, 31, 7, 32), (15, 4, 15, 5), (16, 20, 16, 21), (15, 36, 15, 37), (7, 9, 7, 10),
   (34, 9, 34, 10), (26, 36, 26, 37), (25, 20, 25, 21), (26, 4, 26, 5), (34, 31, 34, 32)]

/-- Coefficient quadruples $(a_3, a_2, a_1, a_0)$ for the 10 quadrinomials of Theorem 3(b)
(`\label{t3}`) over $\mathbf{F}_{41}$ (`main.tex` lines 602–619). -/
def appendixTheorem3BCoeffs : List (ZMod 41 × ZMod 41 × ZMod 41 × ZMod 41) :=
  [(19, 10, 22, 32), (29, 37, 12, 5), (20, 21, 21, 21), (29, 5, 12, 37), (19, 32, 22, 10),
   (22, 32, 19, 10), (12, 5, 29, 37), (21, 21, 20, 21), (12, 37, 29, 5), (22, 10, 19, 32)]

end Definitions

section Proofs

/-- $g = 6$ is a generator of $(\mathbf{Z}/41\mathbf{Z})^\times$. -/
theorem isGenerator_g41 : IsGenerator g41 := by
  intro u
  have hmem : u ∈ Finset.image (fun k : Fin 40 ↦ g41 ^ k.1) Finset.univ := by
    revert u
    decide
  rcases Finset.mem_image.mp hmem with ⟨k, _, rfl⟩
  exact ⟨(k.1 : ℤ), zpow_natCast g41 k.1⟩

private lemma d_zmod41 : (Nat.card (ZMod 41) - 1) / 4 = 10 := by
  rw [Nat.card_zmod]

private lemma card_zmod41_mod : Nat.card (ZMod 41) % 4 = 1 := by
  rw [Nat.card_zmod]

private lemma coeff_t1_zmod41 (i : Fin 10) :
    (trinomialCoeffA2 g41 i.1, trinomialCoeffA1 g41 i.1, trinomialCoeffA0 g41 i.1) =
      appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs]) := by
  have ha0 : trinomialCoeffA0 g41 i.1 =
      (appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])).2.2 := by
    rw [trinomialCoeffA0_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha1 : trinomialCoeffA1 g41 i.1 =
      (appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])).2.1 := by
    rw [trinomialCoeffA1_def, d_zmod41]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha2 : trinomialCoeffA2 g41 i.1 =
      (appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])).1 := by
    rw [trinomialCoeffA2_def, d_zmod41, ha1]
    simp only [g41, Units.val_mk0]
    fin_cases i <;> decide
  exact Prod.ext ha2 (Prod.ext ha1 ha0)

private lemma coeff_t2_zmod41 (i : Fin 10) :
    (quadrinomial1CoeffA3 g41 i.1, quadrinomial1CoeffA2 g41 i.1,
      quadrinomial1CoeffA1 g41 i.1, quadrinomial1CoeffA0 g41 i.1) =
      appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs]) := by
  have ha0 : quadrinomial1CoeffA0 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).2.2.2 := by
    rw [quadrinomial1CoeffA0_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha1 : quadrinomial1CoeffA1 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).2.2.1 := by
    rw [quadrinomial1CoeffA1_def, d_zmod41]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha2 : quadrinomial1CoeffA2 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).2.1 := by
    rw [quadrinomial1CoeffA2_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha3 : quadrinomial1CoeffA3 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).1 := by
    rw [quadrinomial1CoeffA3_def, d_zmod41]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  exact Prod.ext ha3 (Prod.ext ha2 (Prod.ext ha1 ha0))

private lemma coeff_t3a_zmod41 (i : Fin 10) :
    (quadrinomial2ACoeffA3 g41 i.1, quadrinomial2ACoeffA2 g41 i.1,
      quadrinomial2ACoeffA1 g41 i.1, quadrinomial2ACoeffA0 g41 i.1) =
      appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs]) := by
  have ha0 : quadrinomial2ACoeffA0 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).2.2.2 := by
    rw [quadrinomial2ACoeffA0_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha1 : quadrinomial2ACoeffA1 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).2.2.1 := by
    rw [quadrinomial2ACoeffA1_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha2 : quadrinomial2ACoeffA2 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).2.1 := by
    rw [quadrinomial2ACoeffA2_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha3 : quadrinomial2ACoeffA3 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).1 := by
    rw [quadrinomial2ACoeffA3_def, ha1]
    fin_cases i <;> decide
  exact Prod.ext ha3 (Prod.ext ha2 (Prod.ext ha1 ha0))

private lemma coeff_t3b_zmod41 (i : Fin 10) :
    (quadrinomial2BCoeffA3 g41 i.1, quadrinomial2BCoeffA2 g41 i.1,
      quadrinomial2BCoeffA1 g41 i.1, quadrinomial2BCoeffA0 g41 i.1) =
      appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs]) := by
  have ha0 : quadrinomial2BCoeffA0 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).2.2.2 := by
    rw [quadrinomial2BCoeffA0_def]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha1 : quadrinomial2BCoeffA1 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).2.2.1 := by
    rw [quadrinomial2BCoeffA1_def, d_zmod41]
    simp only [g41, Units.val_mk0]
    rw [div_eq_iff (by fin_cases i <;> decide)]
    fin_cases i <;> decide
  have ha2 : quadrinomial2BCoeffA2 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).2.1 := by
    rw [quadrinomial2BCoeffA2_def, ha0]
    fin_cases i <;> decide
  have ha3 : quadrinomial2BCoeffA3 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).1 := by
    rw [quadrinomial2BCoeffA3_def, ha1]
    fin_cases i <;> decide
  exact Prod.ext ha3 (Prod.ext ha2 (Prod.ext ha1 ha0))

/-- For each $i \in \{0, \dots, 9\}$, `involutionTrinomial g41 i` equals the $i$-th polynomial
listed in the Appendix under Theorem 1 (`\label{t1}`). -/
theorem involutionTrinomial_g41_eq_appendix (i : Fin 10) :
    involutionTrinomial g41 i.1 =
      let c := appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])
      appendixTrinomial41 c.1 c.2.1 c.2.2 := by
  have hc := coeff_t1_zmod41 i
  have ha2 : trinomialCoeffA2 g41 i.1 =
      (appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])).1 := congrArg Prod.fst hc
  have ha1 : trinomialCoeffA1 g41 i.1 =
      (appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])).2.1 :=
    congrArg (fun p ↦ p.2.1) hc
  have ha0 : trinomialCoeffA0 g41 i.1 =
      (appendixTheorem1Coeffs[i.1]'(by simp [appendixTheorem1Coeffs])).2.2 :=
    congrArg (fun p ↦ p.2.2) hc
  rw [involutionTrinomial_def, appendixTrinomial41_def, d_zmod41, ha2, ha1, ha0]

/-- For each $i \in \{0, \dots, 9\}$, `involutionQuadrinomial1 g41 i` equals the $i$-th polynomial
listed in the Appendix under Theorem 2 (`\label{t2}`). -/
theorem involutionQuadrinomial1_g41_eq_appendix (i : Fin 10) :
    involutionQuadrinomial1 g41 i.1 =
      let c := appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])
      appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  have hc := coeff_t2_zmod41 i
  have ha3 : quadrinomial1CoeffA3 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).1 := congrArg Prod.fst hc
  have ha2 : quadrinomial1CoeffA2 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).2.1 :=
    congrArg (fun p ↦ p.2.1) hc
  have ha1 : quadrinomial1CoeffA1 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).2.2.1 :=
    congrArg (fun p ↦ p.2.2.1) hc
  have ha0 : quadrinomial1CoeffA0 g41 i.1 =
      (appendixTheorem2Coeffs[i.1]'(by simp [appendixTheorem2Coeffs])).2.2.2 :=
    congrArg (fun p ↦ p.2.2.2) hc
  rw [involutionQuadrinomial1_def, appendixQuadrinomial41_def, d_zmod41, ha3, ha2, ha1, ha0]

/-- For each $i \in \{0, \dots, 9\}$, `involutionQuadrinomial2A g41 i` equals the $i$-th polynomial
listed in the Appendix under Theorem 3(a) (`\label{t3}`). -/
theorem involutionQuadrinomial2A_g41_eq_appendix (i : Fin 10) :
    involutionQuadrinomial2A g41 i.1 =
      let c := appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])
      appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  have hc := coeff_t3a_zmod41 i
  have ha3 : quadrinomial2ACoeffA3 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).1 := congrArg Prod.fst hc
  have ha2 : quadrinomial2ACoeffA2 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).2.1 :=
    congrArg (fun p ↦ p.2.1) hc
  have ha1 : quadrinomial2ACoeffA1 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).2.2.1 :=
    congrArg (fun p ↦ p.2.2.1) hc
  have ha0 : quadrinomial2ACoeffA0 g41 i.1 =
      (appendixTheorem3ACoeffs[i.1]'(by simp [appendixTheorem3ACoeffs])).2.2.2 :=
    congrArg (fun p ↦ p.2.2.2) hc
  rw [involutionQuadrinomial2A_def, appendixQuadrinomial41_def, d_zmod41, ha3, ha2, ha1, ha0]

/-- For each $i \in \{0, \dots, 9\}$, `involutionQuadrinomial2B g41 i` equals the $i$-th polynomial
listed in the Appendix under Theorem 3(b) (`\label{t3}`). -/
theorem involutionQuadrinomial2B_g41_eq_appendix (i : Fin 10) :
    involutionQuadrinomial2B g41 i.1 =
      let c := appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])
      appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2 := by
  have hc := coeff_t3b_zmod41 i
  have ha3 : quadrinomial2BCoeffA3 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).1 := congrArg Prod.fst hc
  have ha2 : quadrinomial2BCoeffA2 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).2.1 :=
    congrArg (fun p ↦ p.2.1) hc
  have ha1 : quadrinomial2BCoeffA1 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).2.2.1 :=
    congrArg (fun p ↦ p.2.2.1) hc
  have ha0 : quadrinomial2BCoeffA0 g41 i.1 =
      (appendixTheorem3BCoeffs[i.1]'(by simp [appendixTheorem3BCoeffs])).2.2.2 :=
    congrArg (fun p ↦ p.2.2.2) hc
  rw [involutionQuadrinomial2B_def, appendixQuadrinomial41_def, d_zmod41, ha3, ha2, ha1, ha0]

/-- All 10 trinomials in the Appendix (Theorem 1 list, `main.tex` lines 542–554) are involutions
over $\mathbf{F}_{41}$ with $0$ as their unique fixed point (cycle type $2^{20} + 1^1$). -/
theorem forall_appendixTheorem1_involutive :
    ∀ c ∈ appendixTheorem1Coeffs,
      IsInvolutivePoly (appendixTrinomial41 c.1 c.2.1 c.2.2) ∧
        (appendixTrinomial41 c.1 c.2.1 c.2.2).IsPermutation ∧
        Nat.card {x : ZMod 41 // (appendixTrinomial41 c.1 c.2.1 c.2.2).eval x = x} = 1 := by
  intro c hc
  rw [List.mem_iff_getElem] at hc
  obtain ⟨i, hi, hc_eq⟩ := hc
  have hi10 : i < 10 := by simpa [appendixTheorem1Coeffs] using hi
  rw [← hc_eq, ← involutionTrinomial_g41_eq_appendix ⟨i, hi10⟩]
  have hinv := isInvolutivePoly_involutionTrinomial isGenerator_g41 card_zmod41_mod i
  refine ⟨hinv, hinv.isPermutation, ?_⟩
  have hfix := fixedPoint_involutionTrinomial_iff isGenerator_g41 card_zmod41_mod
    (by rw [d_zmod41]; exact hi10)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfix), Nat.card_unique]

/-- All 10 quadrinomials in the Appendix (Theorem 2 list, `main.tex` lines 561–574) are
involutions over $\mathbf{F}_{41}$ with $0$ as their unique fixed point (cycle type
$2^{20} + 1^1$). -/
theorem forall_appendixTheorem2_involutive :
    ∀ c ∈ appendixTheorem2Coeffs,
      IsInvolutivePoly (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2) ∧
        (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2).IsPermutation ∧
        Nat.card {x : ZMod 41 //
          (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2).eval x = x} = 1 := by
  intro c hc
  rw [List.mem_iff_getElem] at hc
  obtain ⟨i, hi, hc_eq⟩ := hc
  have hi10 : i < 10 := by simpa [appendixTheorem2Coeffs] using hi
  rw [← hc_eq, ← involutionQuadrinomial1_g41_eq_appendix ⟨i, hi10⟩]
  have hinv := isInvolutivePoly_involutionQuadrinomial1 isGenerator_g41 card_zmod41_mod i
  refine ⟨hinv, hinv.isPermutation, ?_⟩
  have hfix := fixedPoint_involutionQuadrinomial1_iff isGenerator_g41 card_zmod41_mod
    (by rw [d_zmod41]; exact hi10)
  rw [Nat.card_congr (Equiv.subtypeEquivRight hfix), Nat.card_unique]

/-- All 10 quadrinomials in the Appendix (Theorem 3(a) list, `main.tex` lines 581–596) are
involutions over $\mathbf{F}_{41}$ with $21$ fixed points (cycle type $2^{10} + 1^{21}$). -/
theorem forall_appendixTheorem3A_involutive :
    ∀ c ∈ appendixTheorem3ACoeffs,
      IsInvolutivePoly (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2) ∧
        (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2).IsPermutation ∧
        Nat.card {x : ZMod 41 //
          (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2).eval x = x} = 21 := by
  intro c hc
  rw [List.mem_iff_getElem] at hc
  obtain ⟨i, hi, hc_eq⟩ := hc
  have hi10 : i < 10 := by simpa [appendixTheorem3ACoeffs] using hi
  rw [← hc_eq, ← involutionQuadrinomial2A_g41_eq_appendix ⟨i, hi10⟩]
  have hinv := isInvolutivePoly_involutionQuadrinomial2A isGenerator_g41 card_zmod41_mod i
  refine ⟨hinv, hinv.isPermutation, ?_⟩
  rw [natCard_fixedPoints_involutionQuadrinomial2A isGenerator_g41 card_zmod41_mod
    (by rw [d_zmod41]; exact hi10), Nat.card_zmod]

/-- All 10 quadrinomials in the Appendix (Theorem 3(b) list, `main.tex` lines 602–619) are
involutions over $\mathbf{F}_{41}$ with $21$ fixed points (cycle type $2^{10} + 1^{21}$). -/
theorem forall_appendixTheorem3B_involutive :
    ∀ c ∈ appendixTheorem3BCoeffs,
      IsInvolutivePoly (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2) ∧
        (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2).IsPermutation ∧
        Nat.card {x : ZMod 41 //
          (appendixQuadrinomial41 c.1 c.2.1 c.2.2.1 c.2.2.2).eval x = x} = 21 := by
  intro c hc
  rw [List.mem_iff_getElem] at hc
  obtain ⟨i, hi, hc_eq⟩ := hc
  have hi10 : i < 10 := by simpa [appendixTheorem3BCoeffs] using hi
  rw [← hc_eq, ← involutionQuadrinomial2B_g41_eq_appendix ⟨i, hi10⟩]
  have hinv := isInvolutivePoly_involutionQuadrinomial2B isGenerator_g41 card_zmod41_mod i
  refine ⟨hinv, hinv.isPermutation, ?_⟩
  rw [natCard_fixedPoints_involutionQuadrinomial2B isGenerator_g41 card_zmod41_mod
    (by rw [d_zmod41]; exact hi10), Nat.card_zmod]

example :
    (isInvolutivePoly_involutionQuadrinomial2A
      isGenerator_g41 card_zmod41_mod 0).toPerm.cycleType =
      Multiset.replicate 10 2 := by
  rw [cycleType_involutionQuadrinomial2A isGenerator_g41 card_zmod41_mod
    (by rw [d_zmod41]; decide), d_zmod41]

example :
    (isInvolutivePoly_involutionQuadrinomial2B
      isGenerator_g41 card_zmod41_mod 0).toPerm.cycleType =
      Multiset.replicate 10 2 := by
  rw [cycleType_involutionQuadrinomial2B isGenerator_g41 card_zmod41_mod
    (by rw [d_zmod41]; decide), d_zmod41]

end Proofs

end Papers.arxiv_2311_14240
