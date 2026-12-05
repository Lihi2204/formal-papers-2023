module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "Symmetric Functions over
   Finite Fields", arXiv:2309.13804 (v1), https://arxiv.org/abs/2309.13804, DOI:
   https://doi.org/10.4204/EPTCS.389.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import Papers.arxiv_2309_13804.ExamplesSmall

/-!
# Concrete Examples in Higher Fields and Variables (Sections 6.2–6.5 of `arXiv:2309.13804v1`)

This module formalizes the remaining concrete examples from Section 6 of Mihai Prunescu,
*Symmetric Functions over Finite Fields* (`arXiv:2309.13804v1`):

- **Section 6, Example 2 ($\mathbb{F}_3[x_1, x_2, x_3]$, lines 566–589)**:
  $\mathrm{wm}(3, 3) = 10$, $\#\mathrm{Mon}(3, 3) = 27$,
  $\dim_{\mathbb{F}_3} \mathcal{I}(3, 3) = 17$, and full basis verification (`basis_F3_3`,
  `span_basisF3_3_eq_top`) of the $17$ listed relations.
- **Section 6, Example 3 ($\mathbb{F}_4[x_1, x_2]$, lines 595–606)**:
  $\mathrm{wm}(4, 2) = 10$, $\dim_{\mathbb{F}_4} \mathcal{I}(4, 2) = 6$, full basis verification
  (`basis_F4_2`, `span_basisF4_2_eq_top`), verification that all basis coefficients belong to the
  prime field $\mathbb{F}_2$, and concrete realization `F4 := AdjoinRoot (X^2 + X + 1)` over
  $\mathbb{F}_2$.
- **Section 6, Example 4 ($\mathbb{F}_5[x_1, \dots, x_5]$, lines 612–618)**:
  $\mathrm{wm}(5, 5) = 126$, $\dim_{\mathbb{F}_5} \mathcal{I}(5, 5) = 2999$, and the $7$-term
  non-zero relation $R_{5,5} \in \mathcal{I}(5, 5)$.
- **Section 6, Example 5 ($\mathbb{F}_7[x_1, \dots, x_4]$, lines 624–631)**:
  $\mathrm{wm}(7, 4) = 210$, $\dim_{\mathbb{F}_7} \mathcal{I}(7, 4) = 2191$, and the $16$-term
  non-zero relation $R_{7,4} \in \mathcal{I}(7, 4)$.
-/

namespace Papers.arxiv_2309_13804

open Finset MvPolynomial

variable {Fq : Type*}

@[expose] public section

open scoped Papers.arxiv_2309_13804

/-! ### Computable definitions and relation tables for Sections 6.2–6.5 -/

/-- The $17$ basis relations of $\mathcal{I}(3, 3)$ (Section 6, lines 570–588). -/
noncomputable def basisF3_3 : Fin 17 → RestrictedMvPolynomial (ZMod 3) 3
  | ⟨0, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![1, 0, 1]
  | ⟨1, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![1, 0, 2]
  | ⟨2, _⟩ => monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![0, 2, 2]
  | ⟨3, _⟩ => monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![1, 1, 1]
  | ⟨4, _⟩ => monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![1, 1, 2]
  | ⟨5, _⟩ => monTerm (ZMod 3) ![0, 1, 1] + (2 : ZMod 3) • monTerm (ZMod 3) ![1, 1, 0] +
      monTerm (ZMod 3) ![1, 2, 0]
  | ⟨6, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![1, 2, 1]
  | ⟨7, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![1, 2, 2]
  | ⟨8, _⟩ => monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![0, 2, 1]
  | ⟨9, _⟩ => monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![2, 0, 1]
  | ⟨10, _⟩ => monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![2, 0, 2]
  | ⟨11, _⟩ => monTerm (ZMod 3) ![0, 1, 0] + (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 2] +
      monTerm (ZMod 3) ![0, 2, 0] + monTerm (ZMod 3) ![2, 1, 0]
  | ⟨12, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![2, 1, 1]
  | ⟨13, _⟩ => (2 : ZMod 3) • monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![2, 1, 2]
  | ⟨14, _⟩ => monTerm (ZMod 3) ![0, 1, 0] + monTerm (ZMod 3) ![0, 1, 2] +
      monTerm (ZMod 3) ![0, 2, 0] + monTerm (ZMod 3) ![2, 2, 0]
  | ⟨15, _⟩ => monTerm (ZMod 3) ![0, 1, 1] + monTerm (ZMod 3) ![2, 2, 1]
  | _ => monTerm (ZMod 3) ![0, 1, 2] + monTerm (ZMod 3) ![2, 2, 2]

/-- Pivot exponent tuples for the $17$ basis relations of $\mathcal{I}(3, 3)$. -/
def pivotExpF3_3 : Fin 17 → Fin 3 → ℕ
  | ⟨0, _⟩ => ![1, 0, 1]
  | ⟨1, _⟩ => ![1, 0, 2]
  | ⟨2, _⟩ => ![0, 2, 2]
  | ⟨3, _⟩ => ![1, 1, 1]
  | ⟨4, _⟩ => ![1, 1, 2]
  | ⟨5, _⟩ => ![1, 2, 0]
  | ⟨6, _⟩ => ![1, 2, 1]
  | ⟨7, _⟩ => ![1, 2, 2]
  | ⟨8, _⟩ => ![0, 2, 1]
  | ⟨9, _⟩ => ![2, 0, 1]
  | ⟨10, _⟩ => ![2, 0, 2]
  | ⟨11, _⟩ => ![2, 1, 0]
  | ⟨12, _⟩ => ![2, 1, 1]
  | ⟨13, _⟩ => ![2, 1, 2]
  | ⟨14, _⟩ => ![2, 2, 0]
  | ⟨15, _⟩ => ![2, 2, 1]
  | _ => ![2, 2, 2]

/-- Pivot monomials for the $17$ basis relations of $\mathcal{I}(3, 3)$. -/
noncomputable def pivotMonF3_3 (i : Fin 17) : Mon (ZMod 3) 3 :=
  mkMon (ZMod 3) (pivotExpF3_3 i) (by revert i; decide)

/-- The $6$ basis relations of $\mathcal{I}(4, 2)$ over any field $\mathbb{F}_4$ of cardinality $4$
(Section 6, lines 600–605). -/
noncomputable def basisF4_2 [CommRing Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) : Fin 6 → RestrictedMvPolynomial Fq 2
  | ⟨0, _⟩ => monTermCard hcard ![1, 1] + monTermCard hcard ![2, 2]
  | ⟨1, _⟩ => monTermCard hcard ![1, 2] + monTermCard hcard ![2, 3]
  | ⟨2, _⟩ => monTermCard hcard ![1, 3] + monTermCard hcard ![2, 1]
  | ⟨3, _⟩ => monTermCard hcard ![1, 2] + monTermCard hcard ![3, 1]
  | ⟨4, _⟩ => monTermCard hcard ![1, 3] + monTermCard hcard ![3, 2]
  | ⟨5, _⟩ => monTermCard hcard ![1, 1] + monTermCard hcard ![3, 3]

/-- Pivot exponent tuples for the $6$ basis relations of $\mathcal{I}(4, 2)$. -/
def pivotExpF4_2 : Fin 6 → Fin 2 → ℕ
  | ⟨0, _⟩ => ![2, 2]
  | ⟨1, _⟩ => ![2, 3]
  | ⟨2, _⟩ => ![2, 1]
  | ⟨3, _⟩ => ![3, 1]
  | ⟨4, _⟩ => ![3, 2]
  | ⟨5, _⟩ => ![3, 3]

/-- The defining polynomial $X^2 + X + 1 \in \mathbb{F}_2[X]$ used to construct $\mathbb{F}_4$
(Section 6, line 595). -/
noncomputable def f4Poly : Polynomial (ZMod 2) :=
  Polynomial.X ^ 2 + Polynomial.X + 1

/-- Concrete realization $\mathbb{F}_4 = \mathbb{F}_2[X] / (X^2 + X + 1)$ (Section 6, line 595). -/
abbrev F4 := AdjoinRoot f4Poly

/-- The $7$-term algebraic relation $R_{5,5} \in \mathcal{I}(5, 5)$ (Section 6, lines 616–617):
$4 E_4^2 E_5 + E_4^4 E_5 + 3 E_3 E_4 E_5^2 + 4 E_3 E_4^3 E_5^2 + 3 E_3 E_4^4 E_5^2 +
4 E_3^2 E_4 E_5^3 + E_3^2 E_4^4 E_5^3$. -/
noncomputable def relF5_5 : RestrictedMvPolynomial (ZMod 5) 5 :=
  (4 : ZMod 5) • monTerm (ZMod 5) ![0, 0, 0, 2, 1] + monTerm (ZMod 5) ![0, 0, 0, 4, 1] +
  (3 : ZMod 5) • monTerm (ZMod 5) ![0, 0, 1, 1, 2] +
  (4 : ZMod 5) • monTerm (ZMod 5) ![0, 0, 1, 3, 2] +
  (3 : ZMod 5) • monTerm (ZMod 5) ![0, 0, 1, 4, 2] +
  (4 : ZMod 5) • monTerm (ZMod 5) ![0, 0, 2, 1, 3] + monTerm (ZMod 5) ![0, 0, 2, 4, 3]

/-- Computable Horner evaluator for $R_{5,5}$ on $(a_0, \dots, a_4) \in \mathbb{F}_5^5$. -/
def evalR55 (a₀ a₁ a₂ a₃ a₄ : ZMod 5) : ZMod 5 :=
  let e3 :=
    a₀ * a₁ * a₂ + a₀ * a₁ * a₃ + a₀ * a₁ * a₄ + a₀ * a₂ * a₃ + a₀ * a₂ * a₄ +
    a₀ * a₃ * a₄ + a₁ * a₂ * a₃ + a₁ * a₂ * a₄ + a₁ * a₃ * a₄ + a₂ * a₃ * a₄
  let e4 :=
    a₀ * a₁ * a₂ * a₃ + a₀ * a₁ * a₂ * a₄ + a₀ * a₁ * a₃ * a₄ +
    a₀ * a₂ * a₃ * a₄ + a₁ * a₂ * a₃ * a₄
  let e5 := a₀ * a₁ * a₂ * a₃ * a₄
  e4 * e5 * (4 * e4 + e4 * e4 * e4 + e3 * e5 * (3 + e4 * e4 * (4 + 3 * e4)) +
    e3 * e3 * e5 * e5 * (4 + e4 * e4 * e4))

/-- The $16$-term algebraic relation $R_{7,4} \in \mathcal{I}(7, 4)$ (Section 6, lines 628–631). -/
noncomputable def relF7_4 : RestrictedMvPolynomial (ZMod 7) 4 :=
  monTerm (ZMod 7) ![0, 0, 0, 1] + (6 : ZMod 7) • monTerm (ZMod 7) ![0, 0, 0, 4] +
  (6 : ZMod 7) • monTerm (ZMod 7) ![0, 0, 6, 1] + monTerm (ZMod 7) ![0, 0, 6, 4] +
  (5 : ZMod 7) • monTerm (ZMod 7) ![0, 1, 0, 2] + (2 : ZMod 7) • monTerm (ZMod 7) ![0, 1, 0, 5] +
  (5 : ZMod 7) • monTerm (ZMod 7) ![0, 1, 2, 2] + (2 : ZMod 7) • monTerm (ZMod 7) ![0, 1, 2, 5] +
  (5 : ZMod 7) • monTerm (ZMod 7) ![0, 1, 4, 2] + (2 : ZMod 7) • monTerm (ZMod 7) ![0, 1, 4, 5] +
  (6 : ZMod 7) • monTerm (ZMod 7) ![0, 2, 0, 3] + monTerm (ZMod 7) ![0, 2, 0, 6] +
  (6 : ZMod 7) • monTerm (ZMod 7) ![0, 2, 2, 3] + monTerm (ZMod 7) ![0, 2, 2, 6] +
  (6 : ZMod 7) • monTerm (ZMod 7) ![0, 2, 4, 3] + monTerm (ZMod 7) ![0, 2, 4, 6]

/-- Computable factored Horner evaluator for $R_{7,4}$ on $(a_0, \dots, a_3) \in \mathbb{F}_7^4$. -/
def evalR74 (a₀ a₁ a₂ a₃ : ZMod 7) : ZMod 7 :=
  let e2 := a₀ * a₁ + a₀ * a₂ + a₀ * a₃ + a₁ * a₂ + a₁ * a₃ + a₂ * a₃
  let e3 := a₀ * a₁ * a₂ + a₀ * a₁ * a₃ + a₀ * a₂ * a₃ + a₁ * a₂ * a₃
  let e4 := a₀ * a₁ * a₂ * a₃
  let e3sq := e3 * e3
  let e3fourth := e3sq * e3sq
  let e3sixth := e3fourth * e3sq
  let S := 1 + e3sq + e3fourth
  let e4cubed := e4 * e4 * e4
  e4 * (1 + 6 * e3sixth + e4cubed * (6 + e3sixth) +
    e2 * e4 * S * (5 + 2 * e4cubed) +
    e2 * e2 * e4 * e4 * S * (6 + e4cubed))

end

public section

open scoped Papers.arxiv_2309_13804

/-! ### Section 6, Example 2: $\mathbb{F}_3[x_1, x_2, x_3]$ ($q = 3, n = 3$, lines 566–589) -/

theorem wm_zmod3_3 : wm (ZMod 3) 3 = 10 := by decide
theorem card_mon_zmod3_3 : Fintype.card (Mon (ZMod 3) 3) = 27 := by decide

theorem finrank_algebraicRelationSubmodule_zmod3_3 :
    Module.finrank (ZMod 3) (algebraicRelationSubmodule (ZMod 3) 3) = 17 := by
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_zmod3_3, ZMod.card]
  decide

theorem basisF3_3_eval_esymmTuple (i : Fin 17) (a : Fin 3 → ZMod 3) :
    eval (esymmTuple a) (basisF3_3 i).1 = 0 := by
  fin_cases i <;>
    (simp only [basisF3_3, eval_coe_add, eval_coe_smul, eval_monTerm_three,
      esymmTuple_three_0, esymmTuple_three_1, esymmTuple_three_2]
     generalize a 0 = a₀, a 1 = a₁, a 2 = a₂; revert a₀ a₁ a₂; decide)

theorem basisF3_3_mem (i : Fin 17) : basisF3_3 i ∈ algebraicRelationSubmodule (ZMod 3) 3 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact basisF3_3_eval_esymmTuple i

theorem linearIndependent_basisF3_3 : LinearIndependent (ZMod 3) basisF3_3 := by
  refine linearIndependent_of_monBasis_repr basisF3_3 pivotMonF3_3 ?_
  intro i j
  fin_cases j <;>
    (simp only [basisF3_3, pivotMonF3_3,
      monBasis_repr_add, monBasis_repr_smul, monBasis_repr_monTerm]
     revert i; decide)

/-- The $17$ relations `basisF3_3` form an $\mathbb{F}_3$-basis of $\mathcal{I}(3, 3)$
(Section 6, lines 566–589). -/
noncomputable def basis_F3_3 :
    Module.Basis (Fin 17) (ZMod 3) (algebraicRelationSubmodule (ZMod 3) 3) :=
  basisOfLinearIndependentAlgebraicRelationSubmodule basisF3_3 basisF3_3_mem
    linearIndependent_basisF3_3 finrank_algebraicRelationSubmodule_zmod3_3

theorem span_basisF3_3_eq_top :
    Submodule.span (ZMod 3) (Set.range basisF3_3) = algebraicRelationSubmodule (ZMod 3) 3 :=
  span_eq_algebraicRelationSubmodule_of_linearIndependent basisF3_3 basisF3_3_mem
    linearIndependent_basisF3_3 finrank_algebraicRelationSubmodule_zmod3_3

/-! ### Section 6, Example 3: $\mathbb{F}_4[x_1, x_2]$ ($q = 4, n = 2$, lines 595–606) -/

private theorem pow_four_eq_self_of_card_four [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) (x : Fq) : x ^ 4 = x := by
  simpa [hcard] using pow_card_eq_self x

private theorem two_eq_zero_of_card_four [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) : (2 : Fq) = 0 := by
  have h := pow_four_eq_self_of_card_four hcard (-1 : Fq)
  linear_combination h

/-- Any finite field of cardinality $4$ has characteristic $2$ (Section 6, line 595). -/
theorem charP_two_of_card_four [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) : CharP Fq 2 := by
  refine ⟨fun n ↦ ?_⟩
  have htwo : (2 : Fq) = 0 := two_eq_zero_of_card_four hcard
  have hdiv : (n : Fq) = ((n % 2 : ℕ) : Fq) := by
    conv_lhs => rw [← Nat.div_add_mod n 2]
    push_cast [htwo]
    ring
  rw [hdiv]
  rcases Nat.mod_two_eq_zero_or_one n with hm | hm
  · rw [hm, Nat.cast_zero]
    exact ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero hm, fun _ ↦ rfl⟩
  · rw [hm, Nat.cast_one]
    exact ⟨fun h1 ↦ False.elim (one_ne_zero h1), fun hd ↦ by omega⟩

theorem wm_card_four_2 [Fintype Fq] [LinearOrder Fq]
    (hcard : Fintype.card Fq = 4) : wm Fq 2 = 10 := by
  rw [wm_eq_choose, hcard]
  decide

theorem finrank_algebraicRelationSubmodule_card_four [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) :
    Module.finrank Fq (algebraicRelationSubmodule Fq 2) = 6 := by
  rw [finrank_algebraicRelationSubmodule_eq_sub_choose, hcard]
  decide

theorem basisF4_2_eval_esymmTuple [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) (i : Fin 6) (a : Fin 2 → Fq) :
    eval (esymmTuple a) (basisF4_2 hcard i).1 = 0 := by
  have h0 := pow_four_eq_self_of_card_four hcard (a 0)
  have h1 := pow_four_eq_self_of_card_four hcard (a 1)
  have hchar := two_eq_zero_of_card_four hcard
  fin_cases i <;>
    simp only [basisF4_2, eval_coe_add, eval_monTermCard_two, esymmTuple_two_0, esymmTuple_two_1]
  · linear_combination (a 1) ^ 2 * h0 + (a 0) ^ 2 * h1 +
      ((a 0) ^ 2 * a 1 + a 0 * (a 1) ^ 2 + (a 0) ^ 3 * (a 1) ^ 3) * hchar
  · linear_combination a 0 * (a 1) ^ 3 * h0 + (a 0) ^ 3 * a 1 * h1 +
      ((a 0) ^ 3 * (a 1) ^ 2 + (a 0) ^ 2 * (a 1) ^ 3 + (a 0) ^ 4 * (a 1) ^ 4) * hchar
  · linear_combination (a 1) ^ 3 * h0 + (a 0) ^ 3 * h1 +
      ((a 0) ^ 3 * a 1 + a 0 * (a 1) ^ 3 + (a 0) ^ 2 * (a 1) ^ 2) * hchar
  · linear_combination a 1 * h0 + a 0 * h1 +
      (a 0 * a 1 + 2 * (a 0) ^ 3 * (a 1) ^ 2 + 2 * (a 0) ^ 2 * (a 1) ^ 3) * hchar
  · linear_combination a 0 * (a 1) ^ 2 * h0 + (a 0) ^ 2 * a 1 * h1 +
      ((a 0) ^ 2 * (a 1) ^ 2 + 2 * (a 0) ^ 4 * (a 1) ^ 3 + 2 * (a 0) ^ 3 * (a 1) ^ 4) * hchar
  · linear_combination (1 + (a 0) ^ 2 * a 1 + a 0 * (a 1) ^ 2) * (a 1) ^ 2 * h0 +
      (1 + (a 0) ^ 2 * a 1 + a 0 * (a 1) ^ 2) * (a 0) ^ 2 * h1 +
      ((1 + (a 0) ^ 2 * a 1 + a 0 * (a 1) ^ 2) *
        ((a 0) ^ 2 * a 1 + a 0 * (a 1) ^ 2 + (a 0) ^ 3 * (a 1) ^ 3) -
        (a 0 + a 1) ^ 2 * (a 0) ^ 2 * (a 1) ^ 2) * hchar

theorem basisF4_2_mem [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) (i : Fin 6) :
    basisF4_2 hcard i ∈ algebraicRelationSubmodule Fq 2 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact basisF4_2_eval_esymmTuple hcard i

theorem linearIndependent_basisF4_2 [CommRing Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) : LinearIndependent Fq (basisF4_2 hcard) := by
  have hbound : ∀ (i : Fin 6) (k : Fin 2), pivotExpF4_2 i k < 4 := by decide
  refine linearIndependent_of_monBasis_repr (basisF4_2 hcard)
    (fun i ↦ mkMon Fq (pivotExpF4_2 i) (fun k ↦ hcard ▸ hbound i k)) ?_
  intro i j
  fin_cases i <;> fin_cases j <;> simp [basisF4_2, pivotExpF4_2]

/-- The $6$ relations `basisF4_2` form an $\mathbb{F}_4$-basis of $\mathcal{I}(4, 2)$ over any
finite field of cardinality $4$ (Section 6, lines 595–606). -/
noncomputable def basis_F4_2 [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) :
    Module.Basis (Fin 6) Fq (algebraicRelationSubmodule Fq 2) :=
  basisOfLinearIndependentAlgebraicRelationSubmodule (basisF4_2 hcard) (basisF4_2_mem hcard)
    (linearIndependent_basisF4_2 hcard) (finrank_algebraicRelationSubmodule_card_four hcard)

theorem span_basisF4_2_eq_top [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) :
    Submodule.span Fq (Set.range (basisF4_2 hcard)) = algebraicRelationSubmodule Fq 2 :=
  span_eq_algebraicRelationSubmodule_of_linearIndependent (basisF4_2 hcard) (basisF4_2_mem hcard)
    (linearIndependent_basisF4_2 hcard) (finrank_algebraicRelationSubmodule_card_four hcard)

private theorem mkMon_eq_self [Fintype Fq] {n : ℕ} (m : Mon Fq n) :
    mkMon Fq m.1 m.2 = m := by
  apply Subtype.ext
  ext i
  exact mkMon_apply m.1 m.2 i

theorem basisF4_2_coeffs_zero_or_one [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) (i : Fin 6) (m : Mon Fq 2) :
    (monBasis Fq 2).repr (basisF4_2 hcard i) m = 0 ∨
      (monBasis Fq 2).repr (basisF4_2 hcard i) m = 1 := by
  have hm : m = mkMon Fq m.1 m.2 := (mkMon_eq_self m).symm
  rw [hm]
  fin_cases i <;>
    (simp only [basisF4_2, monBasis_repr_add, monBasis_repr_monTermCard]
     split_ifs with h1 h2
     · exact False.elim (by rw [← h1] at h2; revert h2; decide)
     · right; exact add_zero 1
     · right; exact zero_add 1
     · left; exact add_zero 0)

/-- All coefficients of the $6$ basis relations of $\mathcal{I}(4, 2)$ lie in the prime field
$\mathbb{F}_2$ (Section 6, line 597). -/
theorem basisF4_2_coeffs_mem_primeField [Field Fq] [Fintype Fq]
    (hcard : Fintype.card Fq = 4) (i : Fin 6) (m : Mon Fq 2) :
    let : CharP Fq 2 := charP_two_of_card_four hcard
    let : Algebra (ZMod 2) Fq := ZMod.algebra Fq 2
    (monBasis Fq 2).repr (basisF4_2 hcard i) m ∈ Set.range (algebraMap (ZMod 2) Fq) := by
  let : CharP Fq 2 := charP_two_of_card_four hcard
  let : Algebra (ZMod 2) Fq := ZMod.algebra Fq 2
  rcases basisF4_2_coeffs_zero_or_one hcard i m with hc | hc
  · exact ⟨0, by rw [map_zero, hc]⟩
  · exact ⟨1, by rw [map_one, hc]⟩

theorem f4Poly_natDegree : f4Poly.natDegree = 2 := by
  have hlt : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree <
      (Polynomial.X ^ 2 : Polynomial (ZMod 2)).natDegree := by
    have h1 : (Polynomial.X + 1 : Polynomial (ZMod 2)).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans (max_le Polynomial.natDegree_X_le (by simp))
    simp only [Polynomial.natDegree_X_pow]
    omega
  rw [f4Poly, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt,
    Polynomial.natDegree_X_pow]

theorem f4Poly_ne_zero : f4Poly ≠ 0 := by
  intro h
  have hd := congr_arg Polynomial.natDegree h
  rw [f4Poly_natDegree, Polynomial.natDegree_zero] at hd
  omega

theorem f4Poly_irreducible : Irreducible f4Poly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [f4Poly_natDegree]; decide
  · intro x hx
    rw [Polynomial.IsRoot.def, f4Poly] at hx
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at hx
    revert x hx; decide

scoped instance instFactIrreducibleF4Poly : Fact (Irreducible f4Poly) := ⟨f4Poly_irreducible⟩

/-- Explicit finite-type structure on `F4 = AdjoinRoot (X^2 + X + 1)` transported from its
$2$-dimensional $\mathbb{F}_2$-power basis. -/
noncomputable scoped instance instFintypeF4 : Fintype F4 :=
  Fintype.ofEquiv (Fin f4Poly.natDegree → ZMod 2)
    (AdjoinRoot.powerBasis f4Poly_ne_zero).basis.equivFun.toEquiv.symm

theorem card_f4 : Fintype.card F4 = 4 := by
  rw [show Fintype.card F4 = Fintype.card (Fin f4Poly.natDegree → ZMod 2) from
      Fintype.ofEquiv_card _,
    Fintype.card_fun, Fintype.card_fin, f4Poly_natDegree, ZMod.card]
  decide

/-- Basis of $\mathcal{I}(4, 2)$ over the explicit field $\mathbb{F}_4 = \mathbb{F}_2[X] /
(X^2 + X + 1)$ (Section 6, lines 595–606). -/
noncomputable def basis_f4_2 :
    Module.Basis (Fin 6) F4 (algebraicRelationSubmodule F4 2) :=
  basis_F4_2 card_f4

theorem span_basis_f4_2_eq_top :
    Submodule.span F4 (Set.range (basisF4_2 card_f4)) = algebraicRelationSubmodule F4 2 :=
  span_basisF4_2_eq_top card_f4

theorem f4_basis_coeffs_mem_primeField (i : Fin 6) (m : Mon F4 2) :
    (monBasis F4 2).repr (basisF4_2 card_f4 i) m ∈ Set.range (algebraMap (ZMod 2) F4) := by
  rcases basisF4_2_coeffs_zero_or_one card_f4 i m with hc | hc
  · exact ⟨0, by rw [map_zero, hc]⟩
  · exact ⟨1, by rw [map_one, hc]⟩

/-! ### Section 6, Example 4: $\mathbb{F}_5[x_1, \dots, x_5]$ ($q = 5, n = 5$, lines 612–618) -/

theorem wm_zmod5_5 : wm (ZMod 5) 5 = 126 := by
  rw [wm_eq_choose, ZMod.card]
  decide

theorem card_mon_zmod5_5 : Fintype.card (Mon (ZMod 5) 5) = 3125 := by simp

theorem finrank_algebraicRelationSubmodule_zmod5_5 :
    Module.finrank (ZMod 5) (algebraicRelationSubmodule (ZMod 5) 5) = 2999 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_zmod5_5, ZMod.card]
  decide

private theorem evalR55_eq_poly (e0 e1 e3 e4 e5 : ZMod 5) :
    4 * (e0 ^ 0 * e1 ^ 0 * e3 ^ 0 * e4 ^ 2 * e5 ^ 1) +
      e0 ^ 0 * e1 ^ 0 * e3 ^ 0 * e4 ^ 4 * e5 ^ 1 +
      3 * (e0 ^ 0 * e1 ^ 0 * e3 ^ 1 * e4 ^ 1 * e5 ^ 2) +
      4 * (e0 ^ 0 * e1 ^ 0 * e3 ^ 1 * e4 ^ 3 * e5 ^ 2) +
      3 * (e0 ^ 0 * e1 ^ 0 * e3 ^ 1 * e4 ^ 4 * e5 ^ 2) +
      4 * (e0 ^ 0 * e1 ^ 0 * e3 ^ 2 * e4 ^ 1 * e5 ^ 3) +
      e0 ^ 0 * e1 ^ 0 * e3 ^ 2 * e4 ^ 4 * e5 ^ 3 =
    e4 * e5 * (4 * e4 + e4 * e4 * e4 + e3 * e5 * (3 + e4 * e4 * (4 + 3 * e4)) +
      e3 * e3 * e5 * e5 * (4 + e4 * e4 * e4)) := by
  ring

private theorem evalR55_eq_zero_of_le :
    ∀ a₀ a₁ a₂ a₃ a₄ : ZMod 5,
      a₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ → a₃ ≤ a₄ → evalR55 a₀ a₁ a₂ a₃ a₄ = 0 := by
  decide

theorem relF5_5_eval_esymmTuple (a : Fin 5 → ZMod 5) :
    eval (esymmTuple a) relF5_5.1 = 0 := by
  rw [← esymmTuple_comp_perm a (Tuple.sort a)]
  let b := a ∘ Tuple.sort a
  have hb : Monotone b := Tuple.monotone_sort a
  have heq : eval (esymmTuple b) relF5_5.1 = evalR55 (b 0) (b 1) (b 2) (b 3) (b 4) := by
    simp only [relF5_5, eval_coe_add, eval_coe_smul, eval_monTerm_five]
    rw [evalR55_eq_poly, esymmTuple_five_2, esymmTuple_five_3, esymmTuple_five_4]
    rfl
  rw [heq]
  exact evalR55_eq_zero_of_le (b 0) (b 1) (b 2) (b 3) (b 4)
    (hb (by decide)) (hb (by decide)) (hb (by decide)) (hb (by decide))

theorem relF5_5_mem : relF5_5 ∈ algebraicRelationSubmodule (ZMod 5) 5 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact relF5_5_eval_esymmTuple

theorem relF5_5_ne_zero : relF5_5 ≠ 0 := by
  intro h
  have h1 : (monBasis (ZMod 5) 5).repr relF5_5 (mkMon (ZMod 5) ![0, 0, 2, 4, 3]) = 1 := by
    simp only [relF5_5, monBasis_repr_add, monBasis_repr_smul, monBasis_repr_monTerm]
    decide
  rw [h, map_zero, Finsupp.zero_apply] at h1
  revert h1; decide

/-! ### Section 6, Example 5: $\mathbb{F}_7[x_1, \dots, x_4]$ ($q = 7, n = 4$, lines 624–631) -/

theorem wm_zmod7_4 : wm (ZMod 7) 4 = 210 := by
  rw [wm_eq_choose, ZMod.card]
  decide

theorem card_mon_zmod7_4 : Fintype.card (Mon (ZMod 7) 4) = 2401 := by simp

theorem finrank_algebraicRelationSubmodule_zmod7_4 :
    Module.finrank (ZMod 7) (algebraicRelationSubmodule (ZMod 7) 4) = 2191 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_zmod7_4, ZMod.card]
  decide

private theorem evalR74_eq_poly (e0 e2 e3 e4 : ZMod 7) :
    e0 ^ 0 * e2 ^ 0 * e3 ^ 0 * e4 ^ 1 + 6 * (e0 ^ 0 * e2 ^ 0 * e3 ^ 0 * e4 ^ 4) +
      6 * (e0 ^ 0 * e2 ^ 0 * e3 ^ 6 * e4 ^ 1) + e0 ^ 0 * e2 ^ 0 * e3 ^ 6 * e4 ^ 4 +
      5 * (e0 ^ 0 * e2 ^ 1 * e3 ^ 0 * e4 ^ 2) + 2 * (e0 ^ 0 * e2 ^ 1 * e3 ^ 0 * e4 ^ 5) +
      5 * (e0 ^ 0 * e2 ^ 1 * e3 ^ 2 * e4 ^ 2) + 2 * (e0 ^ 0 * e2 ^ 1 * e3 ^ 2 * e4 ^ 5) +
      5 * (e0 ^ 0 * e2 ^ 1 * e3 ^ 4 * e4 ^ 2) + 2 * (e0 ^ 0 * e2 ^ 1 * e3 ^ 4 * e4 ^ 5) +
      6 * (e0 ^ 0 * e2 ^ 2 * e3 ^ 0 * e4 ^ 3) + e0 ^ 0 * e2 ^ 2 * e3 ^ 0 * e4 ^ 6 +
      6 * (e0 ^ 0 * e2 ^ 2 * e3 ^ 2 * e4 ^ 3) + e0 ^ 0 * e2 ^ 2 * e3 ^ 2 * e4 ^ 6 +
      6 * (e0 ^ 0 * e2 ^ 2 * e3 ^ 4 * e4 ^ 3) + e0 ^ 0 * e2 ^ 2 * e3 ^ 4 * e4 ^ 6 =
    let e3sq := e3 * e3
    let e3fourth := e3sq * e3sq
    let e3sixth := e3fourth * e3sq
    let S := 1 + e3sq + e3fourth
    let e4cubed := e4 * e4 * e4
    e4 * (1 + 6 * e3sixth + e4cubed * (6 + e3sixth) +
      e2 * e4 * S * (5 + 2 * e4cubed) +
      e2 * e2 * e4 * e4 * S * (6 + e4cubed)) := by
  ring

private theorem evalR74_eq_zero_of_le :
    ∀ a₀ a₁ a₂ a₃ : ZMod 7,
      a₀ ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ a₃ → evalR74 a₀ a₁ a₂ a₃ = 0 := by
  decide

theorem relF7_4_eval_esymmTuple (a : Fin 4 → ZMod 7) :
    eval (esymmTuple a) relF7_4.1 = 0 := by
  rw [← esymmTuple_comp_perm a (Tuple.sort a)]
  let b := a ∘ Tuple.sort a
  have hb : Monotone b := Tuple.monotone_sort a
  have heq : eval (esymmTuple b) relF7_4.1 = evalR74 (b 0) (b 1) (b 2) (b 3) := by
    simp only [relF7_4, eval_coe_add, eval_coe_smul, eval_monTerm_four]
    rw [evalR74_eq_poly, esymmTuple_four_1, esymmTuple_four_2, esymmTuple_four_3]
    rfl
  rw [heq]
  exact evalR74_eq_zero_of_le (b 0) (b 1) (b 2) (b 3)
    (hb (by decide)) (hb (by decide)) (hb (by decide))

theorem relF7_4_mem : relF7_4 ∈ algebraicRelationSubmodule (ZMod 7) 4 := by
  rw [mem_algebraicRelationSubmodule_iff_forall_eval]; exact relF7_4_eval_esymmTuple

theorem relF7_4_ne_zero : relF7_4 ≠ 0 := by
  intro h
  have h1 : (monBasis (ZMod 7) 4).repr relF7_4 (mkMon (ZMod 7) ![0, 2, 4, 6]) = 1 := by
    simp only [relF7_4, monBasis_repr_add, monBasis_repr_smul, monBasis_repr_monTerm]
    decide
  rw [h, map_zero, Finsupp.zero_apply] at h1
  revert h1; decide

end

end Papers.arxiv_2309_13804
