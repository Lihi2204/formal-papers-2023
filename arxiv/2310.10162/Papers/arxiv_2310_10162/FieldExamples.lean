module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandr Polujan, Enes Pasalic, Sadmir
   Kudin, Fengrong Zhang, "Bent functions satisfying the dual bent condition and permutations
   with the $(\mathcal{A}_m)$ property", arXiv:2310.10162, https://arxiv.org/abs/2310.10162.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_10162.InversionAndErrata
public import Papers.arxiv_2310_10162.PartialSpread

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Finite-Field Witnesses: Examples 2 and 3 ($\mathbb{F}_{2^4}$ and $\mathbb{F}_{2^3}$)

Concrete finite-field witnesses, parameter checks, Example 3 ANF match, and Theorem 1.2
joint-satisfiability verification from Sections 1.2, 3, and 4 of `arXiv:2310.10162v1`,
inside `namespace Papers.arxiv_2310_10162` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_10162.example34_gf16_repaired`,
  `Papers.arxiv_2310_10162.example34_gf16_printed_fails_dualBent`:
  Example 2 ($\mathbb{F}_{2^4}$).
- `Papers.arxiv_2310_10162.example45_gf8`,
  `Papers.arxiv_2310_10162.example45_gf8_printed_coeffs_fail_dualBent`:
  Example 3 ($\mathbb{F}_{2^3}$), including $f \notin \mathcal{M}^{\#}$ and
  $f \notin \mathcal{PS}^{\#}$.
- `Papers.arxiv_2310_10162.ex45PrintedANF`, `Papers.arxiv_2310_10162.ex45PrintedANF_def`,
  `Papers.arxiv_2310_10162.example45_gf8_anf_matches_printed`: Example 3 ANF match
  (and $\notin \mathcal{M}^{\#}, \notin \mathcal{PS}^{\#}$).
- `Papers.arxiv_2310_10162.theorem14_joint_satisfiability_example45_gf8`: Theorem 1.2 witness.

## Source correspondence

`final_v3_dual-bent_CCDS-BFA_submission.tex` (`arXiv:2310.10162v1`):
- Section 3, Example 2: `example34_gf16_repaired`, `example34_gf16_printed_fails_dualBent`.
- Section 4.2, Example 3 and Eq. (4.7): `example45_gf8`,
  `example45_gf8_printed_coeffs_fail_dualBent`, `ex45PrintedANF`,
  `example45_gf8_anf_matches_printed` (see `README.md` `## Formalization Notes`).
- Section 1.2, Theorem 1.2: `theorem14_joint_satisfiability_example45_gf8`.
-/

public section

namespace Papers.arxiv_2310_10162

open BooleanFunction Finset

private lemma charTwo_add_eq_zero_iff {R : Type*} [CommRing R] [CharP R 2] {x y : R} :
    x + y = 0 → x = y := fun h ↦ by
  have h1 := congrArg (· + y) h
  rw [zero_add, add_assoc, CharTwo.add_self_eq_zero, add_zero] at h1
  exact h1

/-! ### 1. Example 2 on $\mathbb{F}_{2^4}$ -/

section GF16Witnesses

/-- Intended-domain witness on $\mathbb{F}_{2^4}$ ($a^4 + a + 1 = 0$, $d = 14$,
$\alpha_1 = a, \alpha_2 = a^2, \alpha_3 = a^4, \alpha_4 = a^8$, $h_1 = 0$,
$h_2(y) = \mathrm{Tr}(y)$, $h_3(y) = \mathrm{Tr}(a y)$, $h_4(y) = \mathrm{Tr}(a^8 y) + 1$):
all hypotheses of `not_mem_mmCompletedClass_concat4_maioranaMcFarlandField` hold and the resulting
10-variable function $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4$ is bent and
outside $\mathcal{M}^{\#}$. -/
theorem example34_gf16_repaired :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
      (B : Module.Basis (Fin 4) (ZMod 2) F)
      (a : F) (_ : a ^ 4 + a + 1 = 0)
      (π₁ π₂ π₃ : Equiv.Perm F),
      Fintype.card F = 2 ^ 4 ∧
      (∀ y, π₁ y = a * y ^ 14) ∧
      (∀ y, π₂ y = a ^ 2 * y ^ 14) ∧
      (∀ y, π₃ y = a ^ 4 * y ^ 14) ∧
      let h₁ : F → ZMod 2 := fun _ ↦ 0
      let h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F y
      let h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y)
      let s : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a ^ 5 * y) + 1
      let f₁ := maioranaMcFarlandField B π₁ h₁
      let f₂ := maioranaMcFarlandField B π₂ h₂
      let f₃ := maioranaMcFarlandField B π₃ h₃
      let f₄ := fun z ↦ f₁ z + f₂ z + f₃ z + s (B.equivFun.symm ((equalBlockEquiv 4).symm z).2)
      IsBentZMod2 (n := 2 * 5) (concat4 f₁ f₂ f₃ f₄) ∧
        concat4 f₁ f₂ f₃ f₄ ∉ mmCompletedClass 5 := by
  have hfin : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  let B : Module.Basis (Fin 4) (ZMod 2) (GaloisField 2 4) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 4) (GaloisField.finrank 2 (by decide))
  have hchar2 : CharP (GaloisField 2 4) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 4)).injective 2
  have h2F : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero _ 2
  obtain ⟨a, ha_eq, ha0, ha3, _, ha15⟩ := exists_prim_gf16
  have ha1 : a ≠ 1 := fun h ↦ ha3 (by rw [h, one_pow])
  have ha4_val : a ^ 4 = a + 1 := charTwo_add_eq_zero_iff (by rwa [← add_assoc])
  have ha8_val : a ^ 8 = a ^ 2 + 1 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, ha4_val, add_pow_char _ _ 2, one_pow]
  have hsum_alpha : a + a ^ 2 + a ^ 4 = a ^ 8 := by
    rw [ha4_val, ha8_val]; linear_combination a * h2F
  have ha5_val : a ^ 5 = a ^ 2 + a := by rw [pow_succ, ha4_val]; ring
  have hsum_h4 : (1 : GaloisField 2 4) + a + a ^ 8 = a ^ 5 := by
    rw [ha8_val, ha5_val]; linear_combination h2F
  have hdual_coeff : a ^ 2 + a ^ 5 + a ^ 16 = 0 := by
    rw [ha5_val, show a ^ 16 = a by rw [pow_succ, ha15, one_mul]]
    linear_combination (a ^ 2 + a) * h2F
  have hdsq : (14 : ℕ) ^ 2 % (2 ^ 4 - 1) = 1 := by decide
  have hpow15 : ∀ c : GaloisField 2 4, c ≠ 0 → c ^ (14 + 1) = 1 := fun c hc ↦ by
    have := FiniteField.pow_card_sub_one_eq_one c hc; rwa [hcard] at this
  have hα₁ : a ≠ 0 := ha0
  have hα₂ : a ^ 2 ≠ 0 := pow_ne_zero 2 ha0
  have hα₃ : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
  have hα₄ : a + a ^ 2 + a ^ 4 ≠ 0 := by rw [hsum_alpha]; exact pow_ne_zero 8 ha0
  let π₁ := monomialInvolution hcard hdsq hα₁ (hpow15 _ hα₁)
  let π₂ := monomialInvolution hcard hdsq hα₂ (hpow15 _ hα₂)
  let π₃ := monomialInvolution hcard hdsq hα₃ (hpow15 _ hα₃)
  have hAm := hasAmProperty_monomialInvolution hcard hdsq hα₁ hα₂ hα₃ hα₄
    (hpow15 _ hα₁) (hpow15 _ hα₂) (hpow15 _ hα₃) (hpow15 _ hα₄)
  have hpi4_apply : ∀ y, hAm.pi4.symm y = a ^ 8 * y ^ 14 := fun y ↦ by
    rw [hAm.pi4_symm_apply]
    simp only [monomialInvolution_symm, monomialInvolution_apply, ← hsum_alpha]; ring
  have h12 : a ≠ a ^ 2 := fun h ↦ ha1 (mul_left_cancel₀ ha0 (by rw [mul_one, ← sq]; exact h.symm))
  have h13 : a ≠ a ^ 4 := fun h ↦ ha3 (mul_left_cancel₀ ha0 (by
    rw [mul_one, show a * a ^ 3 = a ^ 4 by ring]; exact h.symm))
  have h23 : a ^ 2 ≠ a ^ 4 := fun h ↦ ha1 (by
    have hsq1 : a ^ 2 = 1 :=
      mul_left_cancel₀ hα₂ (by rw [mul_one, show a ^ 2 * a ^ 2 = a ^ 4 by ring]; exact h.symm)
    have h15 : a ^ 15 = (a ^ 2) ^ 7 * a := by ring
    rw [ha15, hsq1, one_pow, one_mul] at h15; exact h15.symm)
  have h12_ne : a + a ^ 2 ≠ 0 := fun h0 ↦ h12 (charTwo_add_eq_zero_iff h0)
  have h12_eq : (fun y : GaloisField 2 4 ↦ π₁ y + π₂ y) = fun y ↦ (a + a ^ 2) * y ^ 14 := by
    ext y; simp only [π₁, π₂, monomialInvolution_apply]; ring
  have hP1_12 : HasPropertyP1 (fun y ↦ π₁ y + π₂ y) := by
    rw [h12_eq, hasPropertyP1_iff]
    have hP1_inv := hasPropertyP1_inv_pow (m := 4) (by decide) hcard
    rw [hasPropertyP1_iff] at hP1_inv
    intro v w hv hw hvw; obtain ⟨y, hy⟩ := hP1_inv v w hv hw hvw
    refine ⟨y, ?_⟩
    rw [show secondDeriv v w (fun z : GaloisField 2 4 ↦ (a + a ^ 2) * z ^ 14) y =
      (a + a ^ 2) * secondDeriv v w (fun z : GaloisField 2 4 ↦ z ^ 14) y by
      simp only [secondDeriv_apply]; ring]
    exact mul_ne_zero h12_ne hy
  have hNoLS_12 : HasNoComponentLinearStructureField (fun y ↦ π₁ y + π₂ y) := by
    rw [h12_eq, hasNoComponentLinearStructureField_iff]
    intro c hc; rw [hasNoNonzeroLinearStructures_iff]; intro α hα0 hLS
    have hnz : ∃ x : GaloisField 2 4,
        Algebra.trace (ZMod 2) (GaloisField 2 4) (c * (a + a ^ 2) * x ^ 14) ≠ 0 := by
      obtain ⟨y, hy⟩ := trace_zmod2_nondegenerate (mul_ne_zero hc h12_ne)
      have hinv := inv_pow_eq_inv hcard (by decide)
      exact ⟨y ^ 14, by rwa [show (y ^ 14) ^ 14 = y by
        rw [show (14 : ℕ) = 2 ^ 4 - 2 by decide, hinv, hinv, inv_inv]]⟩
    have hwt14 : 3 ≤ (14 : ℕ).popcount := by
      rw [show (14 : ℕ) = 2 * (2 ^ 3 - 1) by decide,
        Nat.popcount_two_mul, Nat.popcount_two_pow_sub_one]
    apply BooleanFunction.trace_monomial_no_nonzero_linearStructure_of_popcount_ge_three
      hcard (by decide) (by decide) hwt14 hnz hα0
    rw [isConstDerivDir_iff] at hLS; rcases hLS with ⟨e, he⟩
    exact ⟨e, fun x ↦ by simpa only [firstDeriv_apply, mul_assoc] using he x⟩
  let h₁ : GaloisField 2 4 → ZMod 2 := fun _ ↦ 0
  let h₂ : GaloisField 2 4 → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) y
  let h₃ : GaloisField 2 4 → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) (a * y)
  let s : GaloisField 2 4 → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) (a ^ 5 * y) + 1
  have h4_eq : ∀ y, (h₁ + h₂ + h₃ + s) y =
      Algebra.trace (ZMod 2) (GaloisField 2 4) (a ^ 8 * y) + 1 := fun y ↦ by
    simp only [h₁, h₂, h₃, s, Pi.add_apply, zero_add]
    have hre : ∀ p q r : ZMod 2, p + q + (r + 1) = (p + q + r) + 1 := fun _ _ _ ↦ by ring
    rw [hre, ← map_add, ← map_add]; congr 2
    rw [show y + a * y + a ^ 5 * y = (1 + a + a ^ 5) * y by ring, ← hsum_h4]
    linear_combination ((1 + a) * y) * h2F
  have hcond : ∀ y, h₁ (π₁.symm y) + h₂ (π₂.symm y) + h₃ (π₃.symm y) +
      (h₁ + h₂ + h₃ + s) (hAm.pi4.symm y) = 1 := fun y ↦ by
    rw [h4_eq, hpi4_apply]; dsimp only [π₂, π₃]
    simp only [h₁, h₂, h₃, monomialInvolution_symm, monomialInvolution_apply, zero_add]
    have hre : ∀ p q r : ZMod 2, p + q + (r + 1) = (p + q + r) + 1 := fun _ _ _ ↦ by ring
    rw [hre, ← map_add, ← map_add,
      show a ^ 2 * y ^ 14 + a * (a ^ 4 * y ^ 14) + a ^ 8 * (a ^ 8 * y ^ 14) =
        (a ^ 2 + a ^ 5 + a ^ 16) * y ^ 14 by ring, hdual_coeff, zero_mul, map_zero, zero_add]
  refine ⟨GaloisField 2 4, inferInstance, hfin, inferInstance, B, a, ha_eq, π₁, π₂, π₃,
    hcard, fun y ↦ monomialInvolution_apply hcard hdsq hα₁ (hpow15 _ hα₁) y,
    fun y ↦ monomialInvolution_apply hcard hdsq hα₂ (hpow15 _ hα₂) y,
    fun y ↦ monomialInvolution_apply hcard hdsq hα₃ (hpow15 _ hα₃) y,
    not_mem_mmCompletedClass_concat4_maioranaMcFarlandField (by decide) B hAm
      (fun h ↦ h13 (by have := congrFun h 1; simpa [π₁, π₃, monomialInvolution_apply] using this))
      (fun h ↦ h23 (by have := congrFun h 1; simpa [π₂, π₃, monomialInvolution_apply] using this))
      hP1_12 hNoLS_12 h₁ h₂ h₃ s hcond⟩

/-- Verification that over $\mathbb{F}_{2^4}$ ($a^4 + a + 1 = 0$), the printed coefficient
$a^{13}$ in $h_4(y) = \mathrm{Tr}(a^{13} y) + 1$ violates the dual bent condition at $y = 1$. -/
theorem example34_gf16_printed_fails_dualBent :
    ∀ a : GaloisField 2 4, a ^ 4 + a + 1 = 0 →
      let π₁ : GaloisField 2 4 → GaloisField 2 4 := fun y ↦ a * y ^ 14
      let π₂ : GaloisField 2 4 → GaloisField 2 4 := fun y ↦ a ^ 2 * y ^ 14
      let π₃ : GaloisField 2 4 → GaloisField 2 4 := fun y ↦ a ^ 4 * y ^ 14
      let π₄ : GaloisField 2 4 → GaloisField 2 4 := fun y ↦ a ^ 8 * y ^ 14
      let h₁ : GaloisField 2 4 → ZMod 2 := fun _ ↦ 0
      let h₂ : GaloisField 2 4 → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) y
      let h₃ : GaloisField 2 4 → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) (a * y)
      let h₄ : GaloisField 2 4 → ZMod 2 :=
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 4) (a ^ 13 * y) + 1
      h₁ (π₁ 1) + h₂ (π₂ 1) + h₃ (π₃ 1) + h₄ (π₄ 1) ≠ 1 := by
  intro a ha_eq; dsimp only
  have : Fintype (GaloisField 2 4) := Fintype.ofFinite (GaloisField 2 4)
  have hcard : Fintype.card (GaloisField 2 4) = 2 ^ 4 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 4 (by decide)
  have hchar2 : CharP (GaloisField 2 4) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 4)).injective 2
  have h2F : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero _ 2
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha_eq
  have ha15 : a ^ 15 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a ha0; rwa [hcard] at this
  have ha4 : a ^ 4 = a + 1 := charTwo_add_eq_zero_iff (by rwa [← add_assoc])
  have ha6 : a ^ 6 = a ^ 3 + a ^ 2 := by rw [show (6 : ℕ) = 2 + 4 by rfl, pow_add, ha4]; ring
  have ha8 : a ^ 8 = a ^ 2 + 1 := by
    rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, ha4, add_pow_char _ _ 2, one_pow]
  have ha9 : a ^ 9 = a ^ 3 + a := by rw [pow_succ, ha8]; ring
  have ha12 : a ^ 12 = a ^ 3 + a ^ 2 + a + 1 := by
    rw [show (12 : ℕ) = 4 + 8 by rfl, pow_add, ha4, ha8]; ring
  have hsum_val : a ^ 2 * (1 : GaloisField 2 4) ^ 14 + a * (a ^ 4 * 1 ^ 14) +
      a ^ 13 * (a ^ 8 * 1 ^ 14) = a ^ 3 + a ^ 2 + a := by
    rw [one_pow, mul_one, mul_one, mul_one, show a * a ^ 4 = a ^ 5 by ring,
      show a ^ 13 * a ^ 8 = a ^ 6 by
        calc a ^ 13 * a ^ 8 = a ^ 15 * a ^ 6 := by ring
          _ = a ^ 6 := by rw [ha15, one_mul],
      ha6, pow_succ a 4, ha4]
    linear_combination a ^ 2 * h2F
  have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 4) (a ^ 3 + a ^ 2 + a) = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 4)).injective
    rw [trace_eq_sum_frob hcard, map_one, Fin.sum_univ_four]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    rw [show ((3 : Fin 4) : ℕ) = 3 by rfl,
      show (a ^ 3 + a ^ 2 + a) ^ 2 = a ^ 6 + a ^ 4 + a ^ 2 by
        rw [add_pow_char _ _ 2, add_pow_char _ _ 2, ← pow_mul, ← pow_mul],
      show (a ^ 3 + a ^ 2 + a) ^ (2 ^ 2) = a ^ 12 + a ^ 8 + a ^ 4 by
        rw [add_pow_char_pow _ _ 2 2, add_pow_char_pow _ _ 2 2, ← pow_mul, ← pow_mul,
          show (3 * 2 ^ 2 : ℕ) = 12 by decide, show (2 * 2 ^ 2 : ℕ) = 8 by decide,
          show (2 ^ 2 : ℕ) = 4 by decide],
      show (a ^ 3 + a ^ 2 + a) ^ (2 ^ 3) = a ^ 9 + a + a ^ 8 by
        rw [add_pow_char_pow _ _ 2 3, add_pow_char_pow _ _ 2 3, ← pow_mul, ← pow_mul,
          show (3 * 2 ^ 3 : ℕ) = 24 by decide, show (2 * 2 ^ 3 : ℕ) = 16 by decide,
          show (2 ^ 3 : ℕ) = 8 by decide,
          show a ^ 24 = a ^ 9 by rw [show (24 : ℕ) = 15 + 9 by rfl, pow_add, ha15, one_mul],
          show a ^ 16 = a by rw [pow_succ, ha15, one_mul]],
      ha4, ha6, ha8, ha9, ha12]
    linear_combination (2 * a ^ 3 + 3 * a ^ 2 + 3 * a + 2) * h2F
  intro hEq; rw [zero_add] at hEq
  have hre : ∀ p q r : ZMod 2, p + q + (r + 1) = (p + q + r) + 1 := fun _ _ _ ↦ by ring
  rw [hre, ← map_add, ← map_add, hsum_val, htr1] at hEq
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hEq

end GF16Witnesses

/-! ### 2. Example 3 on $\mathbb{F}_{2^3}$, ANF Match, and Theorem 1.2 Witness -/

section GF8Witness

private lemma poly_gf8_dvd :
    ((Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)) *
      (Polynomial.X ^ 5 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X)) =
      Polynomial.X ^ 8 - Polynomial.X := by
  have hchar : (2 : Polynomial (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
  linear_combination
    (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
      Polynomial.X ^ 2 + Polynomial.X) * hchar

private lemma exists_prim_gf8 :
    ∃ a : GaloisField 2 3, a ^ 3 + a + 1 = 0 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ^ 7 = 1 := by
  have hchar2 : CharP (GaloisField 2 3) 2 :=
    charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 3)).injective 2
  have hpdeg : (Polynomial.X ^ 3 + Polynomial.X + 1 : Polynomial (ZMod 2)).degree ≠ 0 := fun h0 ↦ by
    have hc3 := congrArg (fun Q : Polynomial (ZMod 2) ↦ Q.coeff 3)
      (Polynomial.eq_C_of_degree_eq_zero h0)
    simp [Polynomial.coeff_X] at hc3
  obtain ⟨a, ha⟩ := exists_root_of_dvd_X_pow_sub_X (m := 3) (by decide) _ _ hpdeg poly_gf8_dvd
  have ha_eq : a ^ 3 + a + 1 = 0 := by simpa using ha
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha_eq
  have ha1 : a ≠ 1 := by
    rintro rfl; rw [one_pow, CharTwo.add_self_eq_zero, zero_add] at ha_eq
    exact one_ne_zero ha_eq
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 2 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)
  exact ⟨a, ha_eq, ha0, ha1, by
    have := FiniteField.pow_card_sub_one_eq_one a ha0; rwa [hcard] at this⟩

private lemma gf8_card {inst : Fintype (GaloisField 2 3)} :
    @Fintype.card (GaloisField 2 3) inst = 2 ^ 3 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)

private lemma gf8_char2 : CharP (GaloisField 2 3) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (GaloisField 2 3)).injective 2

private lemma gf8_powers {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ 3) {a : F} (ha_eq : a ^ 3 + a + 1 = 0) (ha0 : a ≠ 0) :
    a ^ 3 = a + 1 ∧ a ^ 4 = a ^ 2 + a ∧ a ^ 5 = a ^ 2 + a + 1 ∧
      a ^ 6 = a ^ 2 + 1 ∧ a ^ 7 = 1 := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have ha3 : a ^ 3 = a + 1 := charTwo_add_eq_zero_iff (by rwa [← add_assoc])
  have ha4 : a ^ 4 = a ^ 2 + a := by rw [pow_succ, ha3]; ring
  have ha5 : a ^ 5 = a ^ 2 + a + 1 := by
    rw [pow_succ, ha4, add_mul, ← pow_succ, ← sq, ha3]; ring
  have ha6 : a ^ 6 = a ^ 2 + 1 := by
    rw [show (6 : ℕ) = 3 * 2 by rfl, pow_mul, ha3, add_pow_char _ _ 2, one_pow]
  have ha7 : a ^ 7 = 1 := by
    have := FiniteField.pow_card_sub_one_eq_one a ha0; rwa [hcard] at this
  exact ⟨ha3, ha4, ha5, ha6, ha7⟩

private lemma gf8_setup_ne {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (hcard : Fintype.card F = 2 ^ 3) {a : F} (ha_eq : a ^ 3 + a + 1 = 0)
    (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    a + a ^ 4 + a ^ 6 = 1 ∧ a ≠ a ^ 4 ∧ a ≠ a ^ 6 ∧ a ^ 4 ≠ a ^ 6 := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero _ 2
  obtain ⟨_, ha4, _, ha6, ha7⟩ := gf8_powers hcard ha_eq ha0
  have ha_pow_ne1 : ∀ n : ℕ, 1 ≤ n → n ≤ 6 → a ^ n ≠ 1 := by
    intro n hn1 hn6 h1; interval_cases n
    · exact ha1 (pow_one a ▸ h1)
    · rw [show a ^ 7 = (a ^ 2) ^ 3 * a by ring, h1, one_pow, one_mul] at ha7; exact ha1 ha7
    · rw [show a ^ 7 = (a ^ 3) ^ 2 * a by ring, h1, one_pow, one_mul] at ha7; exact ha1 ha7
    · have h8 : a ^ 8 = (a ^ 4) ^ 2 := by ring
      rw [pow_succ, ha7, one_mul, h1, one_pow] at h8; exact ha1 h8
    · have h15 : a ^ 15 = (a ^ 5) ^ 3 := by ring
      rw [show a ^ 15 = (a ^ 7) ^ 2 * a by ring, ha7, one_pow, one_mul, h1, one_pow] at h15
      exact ha1 h15
    · rw [show a ^ 7 = a ^ 6 * a by ring, h1, one_mul] at ha7; exact ha1 ha7
  exact ⟨by rw [ha4, ha6]; linear_combination (a ^ 2 + a) * h2F,
    fun h ↦ ha_pow_ne1 3 (by omega) (by omega)
      (mul_left_cancel₀ ha0 (by rw [mul_one, show a * a ^ 3 = a ^ 4 by ring]; exact h.symm)),
    fun h ↦ ha_pow_ne1 5 (by omega) (by omega)
      (mul_left_cancel₀ ha0 (by rw [mul_one, show a * a ^ 5 = a ^ 6 by ring]; exact h.symm)),
    fun h ↦ ha_pow_ne1 2 (by omega) (by omega)
      (mul_left_cancel₀ (pow_ne_zero 4 ha0)
        (by rw [mul_one, show a ^ 4 * a ^ 2 = a ^ 6 by ring]; exact h.symm))⟩

private lemma gf8_trace_lin {a : GaloisField 2 3} (ha_eq : a ^ 3 + a + 1 = 0)
    (ha0 : a ≠ 0) (c₀ c₁ c₂ : ZMod 2) :
    Algebra.trace (ZMod 2) (GaloisField 2 3)
      (c₀ • (1 : GaloisField 2 3) + c₁ • a + c₂ • a ^ 2) = c₀ := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hchar2 : CharP (GaloisField 2 3) 2 := gf8_char2
  have h2F : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
  obtain ⟨_, ha4, _, _, ha7⟩ := gf8_powers gf8_card ha_eq ha0
  have ht1 : Algebra.trace (ZMod 2) (GaloisField 2 3) 1 = 1 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 3)).injective
    rw [trace_eq_sum_frob gf8_card, map_one, Fin.sum_univ_three]
    simp only [one_pow, CharTwo.add_self_eq_zero, zero_add]
  have hta : Algebra.trace (ZMod 2) (GaloisField 2 3) a = 0 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 3)).injective
    rw [trace_eq_sum_frob gf8_card, map_zero, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one]
    rw [show (2 : ℕ) ^ 2 = 4 by rfl, ha4]; linear_combination (a ^ 2 + a) * h2F
  have hta2 : Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 2) = 0 := by
    apply (algebraMap (ZMod 2) (GaloisField 2 3)).injective
    rw [trace_eq_sum_frob gf8_card, map_zero, Fin.sum_univ_three]
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, ← pow_mul]
    rw [show (2 * 2 ^ 2 : ℕ) = 8 by rfl, show a ^ 8 = a by rw [pow_succ, ha7, one_mul], ha4]
    linear_combination (a ^ 2 + a) * h2F
  simp only [map_add, LinearMap.map_smul, ht1, hta, hta2, smul_eq_mul, mul_one, mul_zero,
    add_zero]

private lemma gf8_example45_setup {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    {a : F} (ha_eq : a ^ 3 + a + 1 = 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    (hcard : Fintype.card F = 2 ^ 3) (B : Module.Basis (Fin 3) (ZMod 2) F) :
    have hdsq : (6 : ℕ) ^ 2 % (2 ^ 3 - 1) = 1 := by decide
    have hpow7 : ∀ c : F, c ≠ 0 → c ^ (6 + 1) = 1 := fun c hc ↦ by
      have := FiniteField.pow_card_sub_one_eq_one c hc; rwa [hcard] at this
    have hα₁ : a ≠ 0 := ha0
    have hα₂ : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
    have hα₃ : a ^ 6 ≠ 0 := pow_ne_zero 6 ha0
    have hα₄ : a + a ^ 4 + a ^ 6 ≠ 0 := by
      rw [(gf8_setup_ne hcard ha_eq ha0 ha1).1]; exact one_ne_zero
    let π₁ := monomialInvolution hcard hdsq hα₁ (hpow7 _ hα₁)
    let π₂ := monomialInvolution hcard hdsq hα₂ (hpow7 _ hα₂)
    let π₃ := monomialInvolution hcard hdsq hα₃ (hpow7 _ hα₃)
    let π₄ := monomialInvolution hcard hdsq hα₄ (hpow7 _ hα₄)
    let h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3)
    let h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3)
    let h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a ^ 3 * y ^ 3)
    let h₄ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3) + 1
    let f := concat4 (maioranaMcFarlandField B π₁ h₁) (maioranaMcFarlandField B π₂ h₂)
      (maioranaMcFarlandField B π₃ h₃) (maioranaMcFarlandField B π₄ h₄)
    IsBentZMod2 (n := 2 * 4) f ∧ f ∉ mmCompletedClass 4 := by
  obtain ⟨_, _, _, _, ha7⟩ := gf8_powers hcard ha_eq ha0
  obtain ⟨hsum_α, h12, h13, h23⟩ := gf8_setup_ne hcard ha_eq ha0 ha1
  have hdsq : (6 : ℕ) ^ 2 % (2 ^ 3 - 1) = 1 := by decide
  have hpow7 : ∀ c : F, c ≠ 0 → c ^ (6 + 1) = 1 := fun c hc ↦ by
    have := FiniteField.pow_card_sub_one_eq_one c hc; rwa [hcard] at this
  have hα₂ : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
  have hα₃ : a ^ 6 ≠ 0 := pow_ne_zero 6 ha0
  have hα₄ : a + a ^ 4 + a ^ 6 ≠ 0 := by rw [hsum_α]; exact one_ne_zero
  have hP1 : HasPropertyP1 (fun y : F ↦ a * y ^ 6) :=
    (hasStrongPropertyP1_scale (hasStrongPropertyP1_inv_pow (by decide) ⟨1, rfl⟩ hcard)
      ha0).hasPropertyP1
  have hwt6 : 1 < (6 : ℕ).popcount := by
    rw [show (6 : ℕ) = 2 * (2 ^ 2 - 1) by decide,
      Nat.popcount_two_mul, Nat.popcount_two_pow_sub_one]; decide
  have hmain := not_mem_mmCompletedClass_concat4_monomialInvolution (m := 3) (by decide) B hcard
    (d := 6) (by decide) (by decide) hdsq hwt6 ha0 hα₂ hα₃ hα₄ h12 h13 h23
    (hpow7 _ ha0) (hpow7 _ hα₂) (hpow7 _ hα₃) (hpow7 _ hα₄) hP1 (Equiv.refl (Fin 4)) 3
  dsimp only at hmain
  have hβ₁ : a ^ 4 / a ^ 3 = a := by rw [div_eq_iff (pow_ne_zero 3 ha0)]; ring
  have hβ₂ : a ^ 6 / (a ^ 4) ^ 3 = a := by
    rw [div_eq_iff (pow_ne_zero 3 hα₂)]
    calc a ^ 6 = a ^ 6 * a ^ 7 := by rw [ha7, mul_one]
      _ = a * (a ^ 4) ^ 3 := by ring
  have hβ₃ : (a + a ^ 4 + a ^ 6) / (a ^ 6) ^ 3 = a ^ 3 := by
    rw [hsum_α, div_eq_iff (pow_ne_zero 3 hα₃)]
    calc (1 : F) = (a ^ 7) ^ 3 := by rw [ha7, one_pow]
      _ = a ^ 3 * (a ^ 6) ^ 3 := by ring
  have hβ₄ : a / (a + a ^ 4 + a ^ 6) ^ 3 = a := by rw [hsum_α, one_pow, div_one]
  simpa only [Equiv.refl_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    hβ₁, hβ₂, hβ₃, hβ₄] using hmain

/-- Verification that the printed display coefficients $(\beta_1, \beta_2, \beta_3, \beta_4) =
(a^3, a^2, a, 1)$ over $\mathbb{F}_{2^3}$ ($a^3 + a + 1 = 0$) fail the dual bent condition at
$y = a^5$. -/
theorem example45_gf8_printed_coeffs_fail_dualBent :
    ∀ a : GaloisField 2 3, a ^ 3 + a + 1 = 0 →
      let π₁ : GaloisField 2 3 → GaloisField 2 3 := fun y ↦ a * y ^ 6
      let π₂ : GaloisField 2 3 → GaloisField 2 3 := fun y ↦ a ^ 4 * y ^ 6
      let π₃ : GaloisField 2 3 → GaloisField 2 3 := fun y ↦ a ^ 6 * y ^ 6
      let π₄ : GaloisField 2 3 → GaloisField 2 3 := fun y ↦ y ^ 6
      let h₁ : GaloisField 2 3 → ZMod 2 :=
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 3 * y ^ 3)
      let h₂ : GaloisField 2 3 → ZMod 2 :=
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 2 * y ^ 3)
      let h₃ : GaloisField 2 3 → ZMod 2 :=
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3)
      let h₄ : GaloisField 2 3 → ZMod 2 :=
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (y ^ 3) + 1
      h₁ (π₁ (a ^ 5)) + h₂ (π₂ (a ^ 5)) + h₃ (π₃ (a ^ 5)) + h₄ (π₄ (a ^ 5)) ≠ 1 := by
  intro a ha_eq; dsimp only
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hchar2 : CharP (GaloisField 2 3) 2 := gf8_char2
  have h2F : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha_eq
  obtain ⟨ha3, _, _, _, ha7⟩ := gf8_powers gf8_card ha_eq ha0
  have harg :
      a ^ 3 * (a * (a ^ 5) ^ 6) ^ 3 + a ^ 2 * (a ^ 4 * (a ^ 5) ^ 6) ^ 3 +
        a * (a ^ 6 * (a ^ 5) ^ 6) ^ 3 + ((a ^ 5) ^ 6) ^ 3 = 1 := by
    rw [show a ^ 3 * (a * (a ^ 5) ^ 6) ^ 3 = a ^ 5 by
        rw [show a ^ 3 * (a * (a ^ 5) ^ 6) ^ 3 = (a ^ 7) ^ 13 * a ^ 5 by ring, ha7, one_pow,
          one_mul],
      show a ^ 2 * (a ^ 4 * (a ^ 5) ^ 6) ^ 3 = a ^ 6 by
        rw [show a ^ 2 * (a ^ 4 * (a ^ 5) ^ 6) ^ 3 = (a ^ 7) ^ 14 * a ^ 6 by ring, ha7, one_pow,
          one_mul],
      show a * (a ^ 6 * (a ^ 5) ^ 6) ^ 3 = a ^ 4 by
        rw [show a * (a ^ 6 * (a ^ 5) ^ 6) ^ 3 = (a ^ 7) ^ 15 * a ^ 4 by ring, ha7, one_pow,
          one_mul],
      show ((a ^ 5) ^ 6) ^ 3 = a ^ 6 by
        rw [show ((a ^ 5) ^ 6) ^ 3 = (a ^ 7) ^ 12 * a ^ 6 by ring, ha7, one_pow, one_mul],
      show a ^ 5 + a ^ 6 + a ^ 4 + a ^ 6 = a ^ 5 + a ^ 4 by linear_combination a ^ 6 * h2F]
    calc a ^ 5 + a ^ 4 = a ^ 4 * (a + 1) := by ring
      _ = a ^ 4 * a ^ 3 := by rw [ha3]
      _ = a ^ 7 := by ring
      _ = 1 := ha7
  have htr1 : Algebra.trace (ZMod 2) (GaloisField 2 3) 1 = 1 := by
    simpa using gf8_trace_lin ha_eq ha0 1 0 0
  intro hEq
  have hre : ∀ p₁ p₂ p₃ p₄ : ZMod 2, p₁ + p₂ + p₃ + (p₄ + 1) = (p₁ + p₂ + p₃ + p₄) + 1 :=
    fun _ _ _ _ ↦ by ring
  rw [hre, ← map_add, ← map_add, ← map_add, harg, htr1] at hEq
  exact (by decide : (1 : ZMod 2) + 1 ≠ 1) hEq

/-! ### 3. Printed Example 3 ANF Verification -/

/-- Explicit 40-monomial algebraic normal form of the 8-variable bent function in Example 3
(converting 1-indexed $z_1, \dots, z_8$ to 0-indexed `z 0, ..., z 7`). -/
def ex45PrintedANF (z : Fin 8 → ZMod 2) : ZMod 2 :=
  z 1 * z 3 + z 0 * z 4 + z 3 * z 4 + z 2 * z 3 * z 4 + z 5 + z 0 * z 5 + z 2 * z 5 +
  z 0 * z 3 * z 5 + z 1 * z 3 * z 5 + z 1 * z 4 * z 5 + z 3 * z 6 + z 0 * z 3 * z 6 +
  z 1 * z 3 * z 6 + z 2 * z 3 * z 6 + z 4 * z 6 + z 1 * z 4 * z 6 + z 2 * z 4 * z 6 +
  z 0 * z 3 * z 4 * z 6 + z 2 * z 3 * z 4 * z 6 + z 5 * z 6 + z 0 * z 5 * z 6 +
  z 1 * z 5 * z 6 + z 0 * z 3 * z 5 * z 6 + z 4 * z 5 * z 6 + z 0 * z 4 * z 5 * z 6 +
  z 1 * z 4 * z 5 * z 6 + z 2 * z 4 * z 5 * z 6 + z 2 * z 3 * z 7 + z 1 * z 4 * z 7 +
  z 0 * z 3 * z 4 * z 7 + z 1 * z 3 * z 4 * z 7 + z 0 * z 5 * z 7 + z 1 * z 3 * z 5 * z 7 +
  z 2 * z 3 * z 5 * z 7 + z 2 * z 4 * z 5 * z 7 + z 6 * z 7 + z 3 * z 6 * z 7 +
  z 4 * z 6 * z 7 + z 5 * z 6 * z 7 + z 4 * z 5 * z 6 * z 7

/-- Definitional unfolding of `ex45PrintedANF`. -/
lemma ex45PrintedANF_def (z : Fin 8 → ZMod 2) :
    ex45PrintedANF z =
      z 1 * z 3 + z 0 * z 4 + z 3 * z 4 + z 2 * z 3 * z 4 + z 5 + z 0 * z 5 + z 2 * z 5 +
      z 0 * z 3 * z 5 + z 1 * z 3 * z 5 + z 1 * z 4 * z 5 + z 3 * z 6 + z 0 * z 3 * z 6 +
      z 1 * z 3 * z 6 + z 2 * z 3 * z 6 + z 4 * z 6 + z 1 * z 4 * z 6 + z 2 * z 4 * z 6 +
      z 0 * z 3 * z 4 * z 6 + z 2 * z 3 * z 4 * z 6 + z 5 * z 6 + z 0 * z 5 * z 6 +
      z 1 * z 5 * z 6 + z 0 * z 3 * z 5 * z 6 + z 4 * z 5 * z 6 + z 0 * z 4 * z 5 * z 6 +
      z 1 * z 4 * z 5 * z 6 + z 2 * z 4 * z 5 * z 6 + z 2 * z 3 * z 7 + z 1 * z 4 * z 7 +
      z 0 * z 3 * z 4 * z 7 + z 1 * z 3 * z 4 * z 7 + z 0 * z 5 * z 7 + z 1 * z 3 * z 5 * z 7 +
      z 2 * z 3 * z 5 * z 7 + z 2 * z 4 * z 5 * z 7 + z 6 * z 7 + z 3 * z 6 * z 7 +
      z 4 * z 6 * z 7 + z 5 * z 6 * z 7 + z 4 * z 5 * z 6 * z 7 := by rfl

private lemma gf8_mul_basis {a : GaloisField 2 3} (ha_eq : a ^ 3 + a + 1 = 0)
    (ha0 : a ≠ 0) (w₀ w₁ w₂ : ZMod 2) :
    a * (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2) =
        w₂ • 1 + (w₀ + w₂) • a + w₁ • a ^ 2 ∧
      a ^ 2 * (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2) =
        w₁ • 1 + (w₁ + w₂) • a + (w₀ + w₂) • a ^ 2 := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  obtain ⟨ha3, ha4, _, _, _⟩ := gf8_powers gf8_card ha_eq ha0
  refine ⟨?_, ?_⟩
  · calc a * (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2)
        = w₀ • a + w₁ • a ^ 2 + w₂ • a ^ 3 := by simp only [Algebra.smul_def]; ring
      _ = w₀ • a + w₁ • a ^ 2 + w₂ • (a + 1) := by rw [ha3]
      _ = w₂ • 1 + (w₀ + w₂) • a + w₁ • a ^ 2 := by simp only [Algebra.smul_def, map_add]; ring
  · calc a ^ 2 * (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2)
        = w₀ • a ^ 2 + w₁ • a ^ 3 + w₂ • a ^ 4 := by simp only [Algebra.smul_def]; ring
      _ = w₀ • a ^ 2 + w₁ • (a + 1) + w₂ • (a ^ 2 + a) := by rw [ha3, ha4]
      _ = w₁ • 1 + (w₁ + w₂) • a + (w₀ + w₂) • a ^ 2 := by
          simp only [Algebra.smul_def, map_add]; ring

private lemma gf8_dual_dot {a : GaloisField 2 3} (ha_eq : a ^ 3 + a + 1 = 0)
    (ha0 : a ≠ 0) (x₀ x₁ x₂ w₀ w₁ w₂ : ZMod 2) :
    Algebra.trace (ZMod 2) (GaloisField 2 3)
      ((x₀ • (1 : GaloisField 2 3) + x₁ • a ^ 2 + x₂ • a) *
        (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2)) =
      x₀ * w₀ + x₁ * w₁ + x₂ * w₂ := by
  obtain ⟨haw, ha2w⟩ := gf8_mul_basis ha_eq ha0 w₀ w₁ w₂
  rw [add_mul, add_mul, map_add, map_add, smul_mul_assoc, smul_mul_assoc, smul_mul_assoc,
    one_mul, ha2w, haw, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
    smul_eq_mul, smul_eq_mul, smul_eq_mul,
    gf8_trace_lin ha_eq ha0, gf8_trace_lin ha_eq ha0, gf8_trace_lin ha_eq ha0]

private lemma gf8_y_pow3_pow6 {a : GaloisField 2 3} (ha_eq : a ^ 3 + a + 1 = 0) (ha0 : a ≠ 0)
    (y₀ y₁ y₂ : ZMod 2) :
    (y₀ • (1 : GaloisField 2 3) + y₁ • a + y₂ • a ^ 2) ^ 3 =
        (y₀ + y₁ + y₂ + y₁ * y₂) • 1 + (y₀ * y₁ + y₀ * y₂ + y₁) • a +
          (y₀ * y₁ + y₂) • a ^ 2 ∧
      (y₀ • (1 : GaloisField 2 3) + y₁ • a + y₂ • a ^ 2) ^ 6 =
        (y₀ + y₁ + y₂ + y₁ * y₂) • 1 + (y₀ * y₁ + y₂) • a +
          (y₀ * y₂ + y₁ + y₂) • a ^ 2 := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hchar2 : CharP (GaloisField 2 3) 2 := gf8_char2
  have h2F : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
  obtain ⟨ha3, ha4, _, _, _⟩ := gf8_powers gf8_card ha_eq ha0
  have hzsq : ∀ t : ZMod 2, t ^ 2 = t := by decide
  let c₀ : GaloisField 2 3 := algebraMap (ZMod 2) (GaloisField 2 3) y₀
  let c₁ : GaloisField 2 3 := algebraMap (ZMod 2) (GaloisField 2 3) y₁
  let c₂ : GaloisField 2 3 := algebraMap (ZMod 2) (GaloisField 2 3) y₂
  have hc0 : c₀ ^ 2 = c₀ := by dsimp [c₀]; rw [← map_pow, hzsq]
  have hc1 : c₁ ^ 2 = c₁ := by dsimp [c₁]; rw [← map_pow, hzsq]
  have hc2 : c₂ ^ 2 = c₂ := by dsimp [c₂]; rw [← map_pow, hzsq]
  have hp3 : (y₀ • (1 : GaloisField 2 3) + y₁ • a + y₂ • a ^ 2) ^ 3 =
      (y₀ + y₁ + y₂ + y₁ * y₂) • 1 + (y₀ * y₁ + y₀ * y₂ + y₁) • a +
        (y₀ * y₁ + y₂) • a ^ 2 := by
    have hy2 : (c₀ + c₁ * a + c₂ * a ^ 2) ^ 2 = c₀ + c₂ * a + (c₁ + c₂) * a ^ 2 := by
      rw [add_pow_char _ _ 2, add_pow_char _ _ 2, mul_pow, mul_pow, hc0, hc1, hc2,
        show (a ^ 2) ^ 2 = a ^ 4 by ring, ha4]; ring
    simp only [Algebra.smul_def, mul_one, map_add, map_mul]
    change (c₀ + c₁ * a + c₂ * a ^ 2) ^ 3 = _
    rw [show (c₀ + c₁ * a + c₂ * a ^ 2) ^ 3 =
        (c₀ + c₁ * a + c₂ * a ^ 2) * (c₀ + c₁ * a + c₂ * a ^ 2) ^ 2 by ring, hy2,
      show (c₀ + c₁ * a + c₂ * a ^ 2) * (c₀ + c₂ * a + (c₁ + c₂) * a ^ 2) =
        c₀ ^ 2 + (c₀ * c₂ + c₁ * c₀) * a + (c₀ * (c₁ + c₂) + c₁ * c₂ + c₂ * c₀) * a ^ 2 +
          (c₁ ^ 2 + c₁ * c₂ + c₂ ^ 2) * a ^ 3 + (c₁ * c₂ + c₂ ^ 2) * a ^ 4 by ring,
      hc0, hc1, hc2, ha3, ha4]
    linear_combination ((c₁ * c₂ + c₂) * a + (c₀ * c₂ + c₁ * c₂) * a ^ 2) * h2F
  refine ⟨hp3, ?_⟩
  rw [show (y₀ • (1 : GaloisField 2 3) + y₁ • a + y₂ • a ^ 2) ^ 6 =
      ((y₀ • (1 : GaloisField 2 3) + y₁ • a + y₂ • a ^ 2) ^ 3) ^ 2 by ring,
    hp3, add_pow_char _ _ 2, add_pow_char _ _ 2]
  simp only [Algebra.smul_def, mul_one, mul_pow, ← map_pow, hzsq]
  rw [show (a ^ 2) ^ 2 = a ^ 4 by ring, ha4]
  simp only [map_add, map_mul]
  linear_combination (c₀ * c₁ * a ^ 2) * h2F

private lemma gf8_example45_by_ea {a : GaloisField 2 3}
    (ha_eq : a ^ 3 + a + 1 = 0) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    ∃ (Bx By : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3)),
      By 0 = 1 ∧ By 1 = a ∧ By 2 = a ^ 2 ∧
      Bx 0 = 1 ∧ Bx 1 = a ^ 2 ∧ Bx 2 = a ∧
      (∀ i j : Fin 3,
        Algebra.trace (ZMod 2) (GaloisField 2 3) (Bx i * By j) =
          if i = j then 1 else 0) ∧
      (let f₁' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
      let f₂' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (a ^ 4 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
      let f₃' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (a ^ 6 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a ^ 3 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
      let f₄' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (1 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          (Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3) + 1)
      ∀ z : Fin 8 → ZMod 2, concat4 f₁' f₂' f₃' f₄' z = ex45PrintedANF z) ∧
      ∃ (π₁ π₂ π₃ π₄ : Equiv.Perm (GaloisField 2 3)),
        (∀ y, π₁ y = a * y ^ 6) ∧ (∀ y, π₂ y = a ^ 4 * y ^ 6) ∧
        (∀ y, π₃ y = a ^ 6 * y ^ 6) ∧ (∀ y, π₄ y = 1 * y ^ 6) ∧
        let h₁ : GaloisField 2 3 → ZMod 2 :=
          fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3)
        let h₂ : GaloisField 2 3 → ZMod 2 :=
          fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3)
        let h₃ : GaloisField 2 3 → ZMod 2 :=
          fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 3 * y ^ 3)
        let h₄ : GaloisField 2 3 → ZMod 2 :=
          fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3) + 1
        let fBy := concat4 (maioranaMcFarlandField By π₁ h₁) (maioranaMcFarlandField By π₂ h₂)
          (maioranaMcFarlandField By π₃ h₃) (maioranaMcFarlandField By π₄ h₄)
        IsEAEquivalent fBy ex45PrintedANF ∧
          IsBentZMod2 (n := 2 * 4) fBy ∧ fBy ∉ mmCompletedClass 4 := by
  have : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hchar2 : CharP (GaloisField 2 3) 2 := gf8_char2
  have h2F : (2 : GaloisField 2 3) = 0 := CharP.cast_eq_zero _ 2
  have h2z : (2 : ZMod 2) = 0 := rfl
  obtain ⟨ha3, ha4, ha5, ha6, _⟩ := gf8_powers gf8_card ha_eq ha0
  let vBy : Fin 3 → GaloisField 2 3 := ![1, a, a ^ 2]
  let vBx : Fin 3 → GaloisField 2 3 := ![1, a ^ 2, a]
  have hv_dual : ∀ i j : Fin 3,
      Algebra.trace (ZMod 2) (GaloisField 2 3) (vBx i * vBy j) =
        if i = j then 1 else 0 := fun i j ↦ by
    have hf3 : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2 := by decide
    rcases hf3 i with rfl | rfl | rfl <;> rcases hf3 j with rfl | rfl | rfl <;>
      simp only [vBx, vBy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · simpa using gf8_dual_dot ha_eq ha0 1 0 0 1 0 0
    · simpa using gf8_dual_dot ha_eq ha0 1 0 0 0 1 0
    · simpa using gf8_dual_dot ha_eq ha0 1 0 0 0 0 1
    · simpa using gf8_dual_dot ha_eq ha0 0 1 0 1 0 0
    · simpa using gf8_dual_dot ha_eq ha0 0 1 0 0 1 0
    · simpa using gf8_dual_dot ha_eq ha0 0 1 0 0 0 1
    · simpa using gf8_dual_dot ha_eq ha0 0 0 1 1 0 0
    · simpa using gf8_dual_dot ha_eq ha0 0 0 1 0 1 0
    · simpa using gf8_dual_dot ha_eq ha0 0 0 1 0 0 1
  have hli : LinearIndependent (ZMod 2) vBy := by
    rw [Fintype.linearIndependent_iff]; intro g hg i
    have htr := congrArg (fun x ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (vBx i * x)) hg
    rw [mul_zero, map_zero, Finset.mul_sum, map_sum] at htr
    have hsum : (∑ j : Fin 3,
        Algebra.trace (ZMod 2) (GaloisField 2 3) (vBx i * g j • vBy j)) = g i := by
      calc (∑ j : Fin 3, Algebra.trace (ZMod 2) (GaloisField 2 3) (vBx i * g j • vBy j))
          = ∑ j : Fin 3, g j * Algebra.trace (ZMod 2) (GaloisField 2 3) (vBx i * vBy j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul]
        _ = ∑ j : Fin 3, if i = j then g j else 0 := Finset.sum_congr rfl fun j _ ↦ by
              rw [hv_dual i j]; split_ifs <;> simp
        _ = g i := by simp
    exact hsum ▸ htr
  have htop : Submodule.span (ZMod 2) (Set.range vBy) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [finrank_span_eq_card hli, Fintype.card_fin, GaloisField.finrank 2 (by decide)]
  let By : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) := Module.Basis.mk hli htop.ge
  let Bx : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    By.reindex (Equiv.swap (1 : Fin 3) 2)
  have hBy_eq : ∀ i : Fin 3, By i = vBy i := fun i ↦ Module.Basis.mk_apply hli htop.ge i
  have hBx_eq : ∀ i : Fin 3, Bx i = vBx i := fun i ↦ by
    dsimp only [Bx]; rw [Module.Basis.reindex_apply, hBy_eq]; fin_cases i <;> rfl
  have hBx_symm : ∀ u : Fin 3 → ZMod 2,
      Bx.equivFun.symm u = u 0 • 1 + u 1 • a ^ 2 + u 2 • a := fun u ↦ by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, hBx_eq, hBx_eq, hBx_eq]
    simp only [vBx, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
  have hBy_symm : ∀ u : Fin 3 → ZMod 2,
      By.equivFun.symm u = u 0 • 1 + u 1 • a + u 2 • a ^ 2 := fun u ↦ by
    rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, hBy_eq, hBy_eq, hBy_eq]
    simp only [vBy, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, add_assoc]
  let f₁' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
    Algebra.trace (ZMod 2) (GaloisField 2 3)
      (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
        (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
      Algebra.trace (ZMod 2) (GaloisField 2 3)
        (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
  let f₂' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
    Algebra.trace (ZMod 2) (GaloisField 2 3)
      (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
        (a ^ 4 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
      Algebra.trace (ZMod 2) (GaloisField 2 3)
        (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
  let f₃' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
    Algebra.trace (ZMod 2) (GaloisField 2 3)
      (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
        (a ^ 6 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
      Algebra.trace (ZMod 2) (GaloisField 2 3)
        (a ^ 3 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
  let f₄' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
    Algebra.trace (ZMod 2) (GaloisField 2 3)
      (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
        (1 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
      (Algebra.trace (ZMod 2) (GaloisField 2 3)
        (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3) + 1)
  have hmatch : ∀ z : Fin 8 → ZMod 2, concat4 f₁' f₂' f₃' f₄' z = ex45PrintedANF z := fun z ↦ by
    rw [concat4_def, ex45PrintedANF_def]; dsimp only
    set p := splitLastTwo 6 z
    set xv := Bx.equivFun.symm ((equalBlockEquiv 3).symm p.1).1
    set yv := By.equivFun.symm ((equalBlockEquiv 3).symm p.1).2
    have hxv : xv = z 0 • (1 : GaloisField 2 3) + z 1 • a ^ 2 + z 2 • a := by
      dsimp only [xv]; rw [hBx_symm]; rfl
    have hyv : yv = z 3 • (1 : GaloisField 2 3) + z 4 • a + z 5 • a ^ 2 := by
      dsimp only [yv]; rw [hBy_symm]; rfl
    obtain ⟨hy3, hy6⟩ := gf8_y_pow3_pow6 ha_eq ha0 (z 3) (z 4) (z 5)
    rw [← hyv] at hy3 hy6
    have hmul_a5 : ∀ w₀ w₁ w₂ : ZMod 2,
        a ^ 5 * (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2) =
          (w₀ + w₁ + w₂) • 1 + w₀ • a + (w₀ + w₁) • a ^ 2 := fun w₀ w₁ w₂ ↦ by
      obtain ⟨h1, h2⟩ := gf8_mul_basis ha_eq ha0 w₀ w₁ w₂
      calc a ^ 5 * (w₀ • (1 : GaloisField 2 3) + w₁ • a + w₂ • a ^ 2)
          = (w₀ • 1 + w₁ • a + w₂ • a ^ 2) + a * (w₀ • 1 + w₁ • a + w₂ • a ^ 2) +
              a ^ 2 * (w₀ • 1 + w₁ • a + w₂ • a ^ 2) := by rw [ha5]; ring
        _ = (w₀ + w₁ + w₂) • 1 + w₀ • a + (w₀ + w₁) • a ^ 2 := by
            rw [h1, h2]
            simp only [Algebra.smul_def, mul_one, map_add]
            linear_combination
              (algebraMap (ZMod 2) (GaloisField 2 3) w₁ * a +
                algebraMap (ZMod 2) (GaloisField 2 3) w₂ * (a + a ^ 2)) * h2F
    have hq02 : (z 3 + z 4 + z 5 + z 4 * z 5) + (z 3 * z 5 + z 4 + z 5) =
        z 3 + z 3 * z 5 + z 4 * z 5 := by linear_combination (z 4 + z 5) * h2z
    have hq12 : (z 3 * z 4 + z 5) + (z 3 * z 5 + z 4 + z 5) =
        z 3 * z 4 + z 3 * z 5 + z 4 := by linear_combination z 5 * h2z
    have hq012 : (z 3 + z 4 + z 5 + z 4 * z 5) + (z 3 * z 4 + z 5) + (z 3 * z 5 + z 4 + z 5) =
        z 3 + z 5 + z 3 * z 4 + z 3 * z 5 + z 4 * z 5 := by
      linear_combination (z 4 + z 5) * h2z
    have hq01 : (z 3 + z 4 + z 5 + z 4 * z 5) + (z 3 * z 4 + z 5) =
        z 3 + z 4 + z 3 * z 4 + z 4 * z 5 := by linear_combination z 5 * h2z
    have hf1_eq : f₁' p.1 =
        z 1 * z 3 + z 0 * z 4 + z 3 * z 4 + z 2 * z 3 * z 4 + z 5 + z 0 * z 5 + z 2 * z 5 +
        z 0 * z 3 * z 5 + z 1 * z 3 * z 5 + z 1 * z 4 * z 5 := by
      change Algebra.trace (ZMod 2) (GaloisField 2 3) (xv * (a * yv ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3) (a * yv ^ 3) = _
      rw [hy6, hy3, (gf8_mul_basis ha_eq ha0 _ _ _).1, (gf8_mul_basis ha_eq ha0 _ _ _).1,
        hxv, gf8_dual_dot ha_eq ha0, gf8_trace_lin ha_eq ha0, hq02]; ring
    have hf12_eq : f₁' p.1 + f₂' p.1 =
        z 2 * z 3 + z 1 * z 4 + z 0 * z 3 * z 4 + z 1 * z 3 * z 4 + z 0 * z 5 +
        z 1 * z 3 * z 5 + z 2 * z 3 * z 5 + z 2 * z 4 * z 5 := by
      have ha14 : a + a ^ 4 = a ^ 2 := by rw [ha4]; linear_combination a * h2F
      have hsum : f₁' p.1 + f₂' p.1 =
          Algebra.trace (ZMod 2) (GaloisField 2 3) (xv * (a ^ 2 * yv ^ 6)) := by
        dsimp only [f₁', f₂']
        have hre : ∀ p₁ p₂ q : ZMod 2, (p₁ + q) + (p₂ + q) = p₁ + p₂ + (q + q) :=
          fun _ _ _ ↦ by ring
        rw [hre, CharTwo.add_self_eq_zero, add_zero, ← map_add,
          show xv * (a * yv ^ 6) + xv * (a ^ 4 * yv ^ 6) =
            xv * ((a + a ^ 4) * yv ^ 6) by ring, ha14]
      rw [hsum, hy6, (gf8_mul_basis ha_eq ha0 _ _ _).2, hxv, gf8_dual_dot ha_eq ha0,
        hq12, hq02]; ring
    have hf13_eq : f₁' p.1 + f₃' p.1 =
        z 3 + z 0 * z 3 + z 1 * z 3 + z 2 * z 3 + z 4 + z 1 * z 4 + z 2 * z 4 +
        z 0 * z 3 * z 4 + z 2 * z 3 * z 4 + z 5 + z 0 * z 5 + z 1 * z 5 +
        z 0 * z 3 * z 5 + z 4 * z 5 + z 0 * z 4 * z 5 + z 1 * z 4 * z 5 +
        z 2 * z 4 * z 5 := by
      have hsum : f₁' p.1 + f₃' p.1 =
          Algebra.trace (ZMod 2) (GaloisField 2 3) (xv * (a ^ 5 * yv ^ 6)) +
            Algebra.trace (ZMod 2) (GaloisField 2 3) (yv ^ 3) := by
        dsimp only [f₁', f₃']
        have hre : ∀ p₁ q₁ p₂ q₂ : ZMod 2, (p₁ + q₁) + (p₂ + q₂) = (p₁ + p₂) + (q₁ + q₂) :=
          fun _ _ _ _ ↦ by ring
        rw [hre, ← map_add, ← map_add,
          show xv * (a * yv ^ 6) + xv * (a ^ 6 * yv ^ 6) =
            xv * ((a + a ^ 6) * yv ^ 6) by ring,
          show a * yv ^ 3 + a ^ 3 * yv ^ 3 = (a + a ^ 3) * yv ^ 3 by ring,
          show a + a ^ 6 = a ^ 5 by rw [ha6, ha5]; ring,
          show a + a ^ 3 = 1 by rw [ha3]; linear_combination a * h2F, one_mul]
      rw [hsum, hy6, hy3, hmul_a5, hxv, gf8_dual_dot ha_eq ha0, gf8_trace_lin ha_eq ha0,
        hq012, hq01]; ring
    have hfsum_eq : f₁' p.1 + f₂' p.1 + f₃' p.1 + f₄' p.1 =
        1 + z 3 + z 4 + z 5 + z 4 * z 5 := by
      have hα_sum : a + a ^ 4 + a ^ 6 + 1 = 0 := by
        rw [ha4, ha6]; linear_combination (a ^ 2 + a + 1) * h2F
      have hfac2 : a ^ 3 * yv ^ 3 + a * yv ^ 3 = yv ^ 3 := by
        rw [ha3]; linear_combination (a * yv ^ 3) * h2F
      have hsum : f₁' p.1 + f₂' p.1 + f₃' p.1 + f₄' p.1 =
          Algebra.trace (ZMod 2) (GaloisField 2 3) (yv ^ 3) + 1 := by
        dsimp only [f₁', f₂', f₃', f₄']
        have hre : ∀ p₁ p₂ p₃ p₄ q₁ q₃ : ZMod 2,
            (p₁ + q₁) + (p₂ + q₁) + (p₃ + q₃) + (p₄ + (q₁ + 1)) =
              (p₁ + p₂ + p₃ + p₄) + (q₁ + q₁) + (q₃ + q₁) + 1 := fun _ _ _ _ _ _ ↦ by ring
        rw [hre, CharTwo.add_self_eq_zero, add_zero, ← map_add, ← map_add, ← map_add,
          show xv * (a * yv ^ 6) + xv * (a ^ 4 * yv ^ 6) +
              xv * (a ^ 6 * yv ^ 6) + xv * (1 * yv ^ 6) =
            xv * ((a + a ^ 4 + a ^ 6 + 1) * yv ^ 6) by ring,
          hα_sum, zero_mul, mul_zero, map_zero, zero_add, ← map_add, hfac2]
      rw [hsum, hy3, gf8_trace_lin ha_eq ha0]; ring
    change f₁' p.1 + p.2.1 * (f₁' p.1 + f₃' p.1) + p.2.2 * (f₁' p.1 + f₂' p.1) +
        p.2.1 * p.2.2 * (f₁' p.1 + f₂' p.1 + f₃' p.1 + f₄' p.1) = _
    have hp6 : p.2.1 = z 6 := rfl
    have hp7 : p.2.2 = z 7 := rfl
    rw [hfsum_eq, hf13_eq, hf12_eq, hf1_eq, hp6, hp7]; ring
  refine ⟨Bx, By, ?_, ?_, ?_, ?_, ?_, ?_,
    fun i j ↦ by rw [hBx_eq, hBy_eq]; exact hv_dual i j, hmatch, ?_⟩
  · rw [hBy_eq]; rfl
  · rw [hBy_eq]; rfl
  · rw [hBy_eq]; rfl
  · rw [hBx_eq]; rfl
  · rw [hBx_eq]; rfl
  · rw [hBx_eq]; rfl
  · have hdsq : (6 : ℕ) ^ 2 % (2 ^ 3 - 1) = 1 := by decide
    have hpow7 : ∀ c : GaloisField 2 3, c ≠ 0 → c ^ (6 + 1) = 1 := fun c hc ↦ by
      have := FiniteField.pow_card_sub_one_eq_one c hc; rwa [gf8_card] at this
    have hα₂ : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
    have hα₃ : a ^ 6 ≠ 0 := pow_ne_zero 6 ha0
    have hα₄ : a + a ^ 4 + a ^ 6 ≠ 0 := by
      rw [(gf8_setup_ne gf8_card ha_eq ha0 ha1).1]; exact one_ne_zero
    let π₁ := monomialInvolution gf8_card hdsq ha0 (hpow7 _ ha0)
    let π₂ := monomialInvolution gf8_card hdsq hα₂ (hpow7 _ hα₂)
    let π₃ := monomialInvolution gf8_card hdsq hα₃ (hpow7 _ hα₃)
    let π₄ := monomialInvolution gf8_card hdsq hα₄ (hpow7 _ hα₄)
    let fBy : (Fin 8 → ZMod 2) → ZMod 2 := concat4
      (maioranaMcFarlandField By π₁
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3))
      (maioranaMcFarlandField By π₂
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3))
      (maioranaMcFarlandField By π₃
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 3 * y ^ 3))
      (maioranaMcFarlandField By π₄
        fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3) + 1)
    have hBy_res : IsBentZMod2 (n := 2 * 4) fBy ∧ fBy ∉ mmCompletedClass 4 :=
      gf8_example45_setup ha_eq ha0 ha1 gf8_card By
    let S₃ : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
      LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) (Equiv.swap (1 : Fin 3) 2)
    have hS₃_symm : ∀ u : Fin 3 → ZMod 2,
        Bx.equivFun.symm u = By.equivFun.symm (S₃ u) := fun u ↦ by
      rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
      calc (∑ i : Fin 3, u i • Bx i)
          = ∑ i : Fin 3, u i • By ((Equiv.swap (1 : Fin 3) 2) i) :=
              Finset.sum_congr rfl fun i _ ↦ by
                dsimp only [Bx]; rw [Module.Basis.reindex_apply]; rfl
        _ = ∑ j : Fin 3, S₃ u j • By j := by
              rw [← Equiv.sum_comp (Equiv.swap (1 : Fin 3) 2).symm]
              exact Finset.sum_congr rfl fun j _ ↦ by simp [S₃, LinearEquiv.funCongrLeft_apply]
    let L₆ : (Fin 6 → ZMod 2) ≃ₗ[ZMod 2] (Fin 6 → ZMod 2) :=
      { toFun := fun u ↦
          equalBlockEquiv 3 (S₃ ((equalBlockEquiv 3).symm u).1, ((equalBlockEquiv 3).symm u).2)
        map_add' := fun u v ↦ by
          rw [map_add, Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, map_add]
        map_smul' := fun c u ↦ by
          rw [map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, ← Prod.smul_mk, map_smul]; rfl
        invFun := fun u ↦
          equalBlockEquiv 3
            (S₃.symm ((equalBlockEquiv 3).symm u).1, ((equalBlockEquiv 3).symm u).2)
        left_inv := fun u ↦ by
          simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]
        right_inv := fun u ↦ by
          simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta] }
    let L₈ : (Fin 8 → ZMod 2) ≃ₗ[ZMod 2] (Fin 8 → ZMod 2) :=
      { toFun := fun z ↦ (splitLastTwo 6).symm (L₆ (splitLastTwo 6 z).1, (splitLastTwo 6 z).2)
        map_add' := fun u v ↦ by
          rw [map_add, Prod.fst_add, Prod.snd_add, map_add, ← Prod.mk_add_mk, map_add]
        map_smul' := fun c u ↦ by
          rw [map_smul, Prod.smul_fst, Prod.smul_snd, map_smul, ← Prod.smul_mk, map_smul]; rfl
        invFun := fun z ↦
          (splitLastTwo 6).symm (L₆.symm (splitLastTwo 6 z).1, (splitLastTwo 6 z).2)
        left_inv := fun z ↦ by
          simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta]
        right_inv := fun z ↦ by
          simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply, Prod.mk.eta] }
    have hf_pull : ∀ (π : Equiv.Perm (GaloisField 2 3)) (h : GaloisField 2 3 → ZMod 2)
        (u : Fin 6 → ZMod 2),
        Algebra.trace (ZMod 2) (GaloisField 2 3)
            (Bx.equivFun.symm ((equalBlockEquiv 3).symm u).1 *
              π (By.equivFun.symm ((equalBlockEquiv 3).symm u).2)) +
            h (By.equivFun.symm ((equalBlockEquiv 3).symm u).2) =
          maioranaMcFarlandField By π h (L₆ u) := fun π h u ↦ by
      have hL6 : (equalBlockEquiv 3).symm (L₆ u) =
          (S₃ ((equalBlockEquiv 3).symm u).1, ((equalBlockEquiv 3).symm u).2) :=
        (equalBlockEquiv 3).symm_apply_apply _
      rw [maioranaMcFarlandField_def, hL6, hS₃_symm]
    have hEA : IsEAEquivalent fBy ex45PrintedANF := by
      rw [isEAEquivalent_iff]
      refine ⟨L₈, 0, 0, 0, fun z ↦ ?_⟩
      dsimp only [fBy]
      rw [← hmatch z]
      simp only [add_zero, zero_dotProduct]
      rw [concat4_def, concat4_def]
      dsimp only
      have hL8 : splitLastTwo 6 (L₈ z) = (L₆ (splitLastTwo 6 z).1, (splitLastTwo 6 z).2) :=
        (splitLastTwo 6).apply_symm_apply _
      rw [hL8]
      have h1 := hf_pull π₁
        (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3))
        (splitLastTwo 6 z).1
      have h2 := hf_pull π₂
        (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3))
        (splitLastTwo 6 z).1
      have h3 := hf_pull π₃
        (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 3 * y ^ 3))
        (splitLastTwo 6 z).1
      have h4 := hf_pull π₄
        (fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3) + 1)
        (splitLastTwo 6 z).1
      simp only [π₁, π₂, π₃, π₄, monomialInvolution_apply] at h1 h2 h3 h4
      conv_lhs at h4 => rw [(gf8_setup_ne gf8_card ha_eq ha0 ha1).1]
      change f₁' (splitLastTwo 6 z).1 + (splitLastTwo 6 z).2.1 *
          (f₁' (splitLastTwo 6 z).1 + f₃' (splitLastTwo 6 z).1) +
        (splitLastTwo 6 z).2.2 * (f₁' (splitLastTwo 6 z).1 + f₂' (splitLastTwo 6 z).1) +
        (splitLastTwo 6 z).2.1 * (splitLastTwo 6 z).2.2 *
          (f₁' (splitLastTwo 6 z).1 + f₂' (splitLastTwo 6 z).1 +
            f₃' (splitLastTwo 6 z).1 + f₄' (splitLastTwo 6 z).1) = _
      dsimp only [f₁', f₂', f₃', f₄']; rw [h1, h2, h3, h4]
    exact ⟨π₁, π₂, π₃, π₄,
      fun y ↦ monomialInvolution_apply gf8_card hdsq ha0 (hpow7 _ ha0) y,
      fun y ↦ monomialInvolution_apply gf8_card hdsq hα₂ (hpow7 _ hα₂) y,
      fun y ↦ monomialInvolution_apply gf8_card hdsq hα₃ (hpow7 _ hα₃) y,
      fun y ↦ by rw [monomialInvolution_apply, (gf8_setup_ne gf8_card ha_eq ha0 ha1).1],
      hEA, hBy_res.1, hBy_res.2⟩

/-- Over $\mathbb{F}_{2^3}$ ($a^3 + a + 1 = 0$) with polynomial basis $B_y = (1, a, a^2)$ and
trace-dual basis $B_x = (1, a^2, a)$, the 4-concatenation of Example 3 (with Proposition 4's
repaired coefficients $(a, a, a^3, a)$) equals `ex45PrintedANF` pointwise, and `ex45PrintedANF`
is bent and outside both $\mathcal{M}^{\#}$ and $\mathcal{PS}^{\#}$. -/
theorem example45_gf8_anf_matches_printed :
    (∃ (a : GaloisField 2 3) (Bx By : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3)),
      a ^ 3 + a + 1 = 0 ∧
      By 0 = 1 ∧ By 1 = a ∧ By 2 = a ^ 2 ∧
      Bx 0 = 1 ∧ Bx 1 = a ^ 2 ∧ Bx 2 = a ∧
      (∀ i j : Fin 3,
        Algebra.trace (ZMod 2) (GaloisField 2 3) (Bx i * By j) =
          if i = j then 1 else 0) ∧
      let f₁' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
      let f₂' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (a ^ 4 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
      let f₃' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (a ^ 6 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a ^ 3 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3)
      let f₄' : (Fin 6 → ZMod 2) → ZMod 2 := fun z ↦
        Algebra.trace (ZMod 2) (GaloisField 2 3)
          (Bx.equivFun.symm ((equalBlockEquiv 3).symm z).1 *
            (1 * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 6)) +
          (Algebra.trace (ZMod 2) (GaloisField 2 3)
            (a * (By.equivFun.symm ((equalBlockEquiv 3).symm z).2) ^ 3) + 1)
      ∀ z : Fin 8 → ZMod 2, concat4 f₁' f₂' f₃' f₄' z = ex45PrintedANF z) ∧
    IsBentZMod2 (n := 2 * 4) ex45PrintedANF ∧
    ex45PrintedANF ∉ mmCompletedClass 4 ∧
    ex45PrintedANF ∉ psCompletedClass 4 := by
  obtain ⟨a, ha_eq, ha0, ha1, _⟩ := exists_prim_gf8
  obtain ⟨Bx, By, hBy0, hBy1, hBy2, hBx0, hBx1, hBx2, hdual, hmatch,
    _, _, _, _, _, _, _, _, hEA, hbent, hnotMM⟩ := gf8_example45_by_ea ha_eq ha0 ha1
  have hEA_anf : IsEAEquivalent ex45PrintedANF ex45ANF := by
    rw [isEAEquivalent_iff]
    refine ⟨LinearEquiv.refl _ _, 0, 0, 0, fun z ↦ ?_⟩
    rw [ex45PrintedANF_def, ex45ANF_def]
    simp only [LinearEquiv.refl_apply, add_zero, zero_dotProduct]
  refine ⟨⟨a, Bx, By, ha_eq, hBy0, hBy1, hBy2, hBx0, hBx1, hBx2, hdual, hmatch⟩,
    hEA.isBentZMod2_iff.mp hbent, ?_, not_mem_psCompletedClass_of_eq_ex45ANF hEA_anf⟩
  intro hMM
  apply hnotMM
  rw [mmCompletedClass_def] at hMM ⊢
  rw [← eaClosure_idem (mmClass 4)]
  exact mem_eaClosure_iff.mpr ⟨ex45PrintedANF, hMM, hEA.symm⟩

/-- Intended-domain witness on $\mathbb{F}_{2^3}$ ($a^3 + a + 1 = 0$, $d = 6$,
$\alpha_1 = a, \alpha_2 = a^4, \alpha_3 = a^6, \alpha_4 = 1$, $k = 3$, $\sigma = \mathrm{id}$):
the resulting 8-variable function $f = f_1 \mathbin{\|} f_2 \mathbin{\|} f_3 \mathbin{\|} f_4
\in \mathcal{B}_8$ is bent and outside both $\mathcal{M}^{\#}$ and $\mathcal{PS}^{\#}$ (with the
exact coefficients $\beta_1 = \alpha_2 / \alpha_1^3 = a$, $\beta_2 = \alpha_3 / \alpha_2^3 = a$,
$\beta_3 = \alpha_4 / \alpha_3^3 = a^3$, $\beta_4 = \alpha_1 / \alpha_4^3 = a$). -/
theorem example45_gf8 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
      (B : Module.Basis (Fin 3) (ZMod 2) F)
      (a : F) (_ : a ^ 3 + a + 1 = 0)
      (π₁ π₂ π₃ π₄ : Equiv.Perm F),
      Fintype.card F = 2 ^ 3 ∧
      (∀ y, π₁ y = a * y ^ 6) ∧ (∀ y, π₂ y = a ^ 4 * y ^ 6) ∧
      (∀ y, π₃ y = a ^ 6 * y ^ 6) ∧ (∀ y, π₄ y = 1 * y ^ 6) ∧
      let h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3)
      let h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3)
      let h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a ^ 3 * y ^ 3)
      let h₄ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3) + 1
      let f := concat4 (maioranaMcFarlandField B π₁ h₁) (maioranaMcFarlandField B π₂ h₂)
        (maioranaMcFarlandField B π₃ h₃) (maioranaMcFarlandField B π₄ h₄)
      IsBentZMod2 (n := 2 * 4) f ∧ f ∉ mmCompletedClass 4 ∧ f ∉ psCompletedClass 4 := by
  have hfin : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  obtain ⟨a, ha_eq, ha0, ha1, _⟩ := exists_prim_gf8
  obtain ⟨_, By, _, _, _, _, _, _, _, _,
    π₁, π₂, π₃, π₄, hpi1, hpi2, hpi3, hpi4, hEA, hbent, hnotMM⟩ :=
    gf8_example45_by_ea ha_eq ha0 ha1
  have hEA_anf : IsEAEquivalent ex45PrintedANF ex45ANF := by
    rw [isEAEquivalent_iff]
    refine ⟨LinearEquiv.refl _ _, 0, 0, 0, fun z ↦ ?_⟩
    rw [ex45PrintedANF_def, ex45ANF_def]
    simp only [LinearEquiv.refl_apply, add_zero, zero_dotProduct]
  exact ⟨GaloisField 2 3, inferInstance, hfin, inferInstance, By, a, ha_eq,
    π₁, π₂, π₃, π₄, gf8_card, hpi1, hpi2, hpi3, hpi4,
    hbent, hnotMM, not_mem_psCompletedClass_of_eq_ex45ANF (hEA.trans hEA_anf)⟩

/-! ### 4. Joint Satisfiability of Theorem 1.2 on Example 3 -/

private lemma gf8_quad_pow_add {F : Type*} [Field F] [CharP F 2] (y w : F) :
    (y + w) ^ 6 = y ^ 6 + w ^ 6 + y ^ 4 * w ^ 2 + y ^ 2 * w ^ 4 := by
  calc (y + w) ^ 6 = (y + w) ^ 2 * (y + w) ^ 4 := by ring
    _ = (y ^ 2 + w ^ 2) * (y ^ 4 + w ^ 4) := by
          rw [add_pow_char y w 2, show (4 : ℕ) = 2 ^ 2 by rfl, add_pow_char_pow y w 2 2]
    _ = y ^ 6 + w ^ 6 + y ^ 4 * w ^ 2 + y ^ 2 * w ^ 4 := by ring

private lemma gf8_cross_deriv_ne_zero {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F]
    (B : Module.Basis (Fin 3) (ZMod 2) F) (hcard : Fintype.card F = 2 ^ 3)
    {a : F} (ha0 : a ≠ 0) (ha1 : a ≠ 1)
    {α₁ α₂ : F} (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (h12 : α₁ ≠ α₂)
    (hdsq : (6 : ℕ) ^ 2 % (2 ^ 3 - 1) = 1) (hα₁d : α₁ ^ (6 + 1) = 1) (hα₂d : α₂ ^ (6 + 1) = 1)
    (g₁ g₂ : F → ZMod 2) (u v : Fin 6 → ZMod 2) (hu0 : u ≠ 0) :
    ∃ z : Fin 6 → ZMod 2,
      firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq hα₁ hα₁d) g₁) z +
      firstDeriv u (maioranaMcFarlandField B (monomialInvolution hcard hdsq hα₂ hα₂d) g₂)
        (z + v) ≠ 0 := by
  have hchar2 : CharP F 2 := charP_of_injective_algebraMap (algebraMap (ZMod 2) F).injective 2
  have h2z : (2 : ZMod 2) = 0 := rfl
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero _ 2
  have hne_add : ∀ {p q : F}, p ≠ q → p + q ≠ 0 := fun hpq h0 ↦ hpq (charTwo_add_eq_zero_iff h0)
  let Tr := Algebra.trace (ZMod 2) F
  let mm := fun (c : F) (hc : c ≠ 0) (hcd : c ^ (6 + 1) = 1) (g : F → ZMod 2) ↦
    maioranaMcFarlandField B (monomialInvolution hcard hdsq hc hcd) g
  set u₁ : F := B.equivFun.symm ((equalBlockEquiv 3).symm u).1
  set u₂ : F := B.equivFun.symm ((equalBlockEquiv 3).symm u).2
  set v₁ : F := B.equivFun.symm ((equalBlockEquiv 3).symm v).1
  set v₂ : F := B.equivFun.symm ((equalBlockEquiv 3).symm v).2
  by_cases hu₂ : u₂ = 0
  · have hu₁ : u₁ ≠ 0 := fun h1 ↦ hu0 ((equalBlockEquiv 3).symm.injective (by
      rw [map_zero]; exact Prod.ext
        (by have := congrArg B.equivFun h1; rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
        (by have := congrArg B.equivFun hu₂; rwa [LinearEquiv.apply_symm_apply, map_zero] at this)))
    by_contra! hall0
    have heval_zero : ∀ y : F, Tr (u₁ * α₁ * y ^ 6) + Tr (u₁ * α₂ * (y + v₂) ^ 6) = 0 := fun y ↦ by
      have h0 := hall0 (equalBlockEquiv 3 (0, B.equivFun y))
      simp only [firstDeriv_apply, maioranaMcFarlandField_def, monomialInvolution_apply,
        map_add, LinearEquiv.symm_apply_apply, Prod.fst_add, Prod.snd_add, zero_add] at h0
      have hu₂_zero : ((equalBlockEquiv 3).symm u).2 = 0 := by
        have := congrArg B.equivFun hu₂; rwa [LinearEquiv.apply_symm_apply, map_zero] at this
      simp only [hu₂_zero, add_zero, zero_mul, map_zero, zero_add] at h0
      have h1 :
          (Tr (u₁ * (α₁ * y ^ 6)) + g₁ y + g₁ y) +
          (Tr ((v₁ + u₁) * (α₂ * (y + v₂) ^ 6)) + g₂ (y + v₂) +
            (Tr (v₁ * (α₂ * (y + v₂) ^ 6)) + g₂ (y + v₂))) = 0 := by
        simpa only [Tr, u₁, v₁, v₂, map_add, LinearEquiv.symm_apply_apply] using h0
      rw [add_mul, map_add] at h1
      simpa only [Tr, mul_assoc] using (show _ = (0 : ZMod 2) by
        linear_combination h1 - (g₁ y + g₂ (y + v₂) + Tr (v₁ * (α₂ * (y + v₂) ^ 6))) * h2z)
    set δ : F := u₁ * (α₁ + α₂)
    have hδ : δ ≠ 0 := mul_ne_zero hu₁ (hne_add h12)
    have hδ7 : δ ^ 7 = 1 := by
      have := FiniteField.pow_card_sub_one_eq_one δ hδ; rwa [hcard] at this
    set β : F := δ ^ 6
    have hβ0 : β ≠ 0 := pow_ne_zero 6 hδ
    have hβ6 : β ^ 6 = δ := by
      calc β ^ 6 = (δ ^ 7) ^ 5 * δ := by dsimp only [β]; ring
        _ = δ := by rw [hδ7, one_pow, one_mul]
    have haff : ∀ y : F, Tr (δ * y ^ 6) = Tr (u₁ * α₂ * v₂ ^ 6) +
        Tr (u₁ * α₂ * (y ^ 4 * v₂ ^ 2 + y ^ 2 * v₂ ^ 4)) := fun y ↦ by
      have h0 := heval_zero y; rw [gf8_quad_pow_add y v₂] at h0
      rw [← map_add, show u₁ * α₁ * y ^ 6 +
            u₁ * α₂ * (y ^ 6 + v₂ ^ 6 + y ^ 4 * v₂ ^ 2 + y ^ 2 * v₂ ^ 4) =
          δ * y ^ 6 + (u₁ * α₂ * v₂ ^ 6 + u₁ * α₂ * (y ^ 4 * v₂ ^ 2 + y ^ 2 * v₂ ^ 4)) by
        dsimp only [δ]; ring, map_add, map_add] at h0
      linear_combination h0 -
        (Tr (u₁ * α₂ * v₂ ^ 6) + Tr (u₁ * α₂ * (y ^ 4 * v₂ ^ 2 + y ^ 2 * v₂ ^ 4))) * h2z
    have hLS : IsConstDerivDir
        (fun y : F ↦ Tr (β ^ (2 ^ 1 * (2 ^ 1 + 1)) * y ^ (2 ^ 1 * (2 ^ 1 + 1)))) (β⁻¹ * a) := by
      rw [isConstDerivDir_iff]
      refine ⟨Tr (u₁ * α₂ * ((β⁻¹ * a) ^ 4 * v₂ ^ 2 + (β⁻¹ * a) ^ 2 * v₂ ^ 4)), fun y ↦ ?_⟩
      rw [firstDeriv_apply]; change Tr (β ^ 6 * (y + β⁻¹ * a) ^ 6) + Tr (β ^ 6 * y ^ 6) = _
      rw [hβ6, haff (y + β⁻¹ * a), haff y,
        show (y + β⁻¹ * a) ^ 4 = y ^ 4 + (β⁻¹ * a) ^ 4 by
          rw [show (4 : ℕ) = 2 ^ 2 by rfl, add_pow_char_pow], add_pow_char y (β⁻¹ * a) 2]
      have hlin :
          Tr (u₁ * α₂ * ((y ^ 4 + (β⁻¹ * a) ^ 4) * v₂ ^ 2 + (y ^ 2 + (β⁻¹ * a) ^ 2) * v₂ ^ 4)) =
            Tr (u₁ * α₂ * (y ^ 4 * v₂ ^ 2 + y ^ 2 * v₂ ^ 4)) +
            Tr (u₁ * α₂ * ((β⁻¹ * a) ^ 4 * v₂ ^ 2 + (β⁻¹ * a) ^ 2 * v₂ ^ 4)) := by
        rw [← map_add]; congr 1; ring
      linear_combination hlin +
        (Tr (u₁ * α₂ * v₂ ^ 6) + Tr (u₁ * α₂ * (y ^ 4 * v₂ ^ 2 + y ^ 2 * v₂ ^ 4))) * h2z
    have hmul := (Papers.arxiv_2310_10162.trace_monomial_quad_linearSpace_eq_mul_subfield
      hcard (i := 1) (j := 1) (by decide) hβ0 (β⁻¹ * a)).mp hLS
    exact ha1 (mul_left_cancel₀ ha0 (by
      rw [← sq, show a ^ 2 = a by simpa [← mul_assoc, mul_inv_cancel₀ hβ0] using hmul, mul_one]))
  · have hex_w : ∃ w : F, w ≠ 0 ∧ w ≠ u₂ := by
      classical
      have hcard_lt : ({(0 : F), u₂} : Finset F).card < (Finset.univ : Finset F).card := by
        calc ({(0 : F), u₂} : Finset F).card ≤ 2 := Finset.card_le_two
          _ < 2 ^ 3 := by norm_num
          _ = (Finset.univ : Finset F).card := by rw [Finset.card_univ, hcard]
      obtain ⟨w, _, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw; exact ⟨w, hw.1, hw.2⟩
    rcases hex_w with ⟨w, hw0, hwu⟩
    have hbil_ne : (α₁ + α₂) * (w ^ 4 * u₂ ^ 2 + w ^ 2 * u₂ ^ 4) ≠ 0 := by
      refine mul_ne_zero (hne_add h12) ?_
      rw [show w ^ 4 * u₂ ^ 2 + w ^ 2 * u₂ ^ 4 = (w * u₂ * (w + u₂)) ^ 2 by
        rw [mul_pow, mul_pow, add_pow_char w u₂ 2]; ring]
      exact pow_ne_zero 2 (mul_ne_zero (mul_ne_zero hw0 hu₂) (hne_add hwu))
    obtain ⟨x, hx⟩ := trace_zmod2_nondegenerate hbil_ne
    let Ffun : F → F → ZMod 2 := fun x' y' ↦
      firstDeriv u (mm α₁ hα₁ hα₁d g₁) (equalBlockEquiv 3 (B.equivFun x', B.equivFun y')) +
      firstDeriv u (mm α₂ hα₂ hα₂d g₂) (equalBlockEquiv 3 (B.equivFun x', B.equivFun y') + v)
    have hdiff_x : ∀ (c : F) (g : F → ZMod 2) (hc : c ≠ 0) (hcd : c ^ (6 + 1) = 1) (x₀ y₀ : F),
        firstDeriv u (mm c hc hcd g) (equalBlockEquiv 3 (B.equivFun (x₀ + x), B.equivFun y₀)) +
        firstDeriv u (mm c hc hcd g) (equalBlockEquiv 3 (B.equivFun x₀, B.equivFun y₀)) =
          Tr (x * (c * (u₂ ^ 6 + y₀ ^ 4 * u₂ ^ 2 + y₀ ^ 2 * u₂ ^ 4))) := by
      intro c g hc hcd x₀ y₀
      simp only [mm, firstDeriv_apply, maioranaMcFarlandField_def, monomialInvolution_apply,
        map_add, LinearEquiv.symm_apply_apply, Prod.fst_add, Prod.snd_add]
      have htr := congrArg Tr (show
          (x₀ + x + u₁) * (c * (y₀ + u₂) ^ 6) + (x₀ + x) * (c * y₀ ^ 6) +
            ((x₀ + u₁) * (c * (y₀ + u₂) ^ 6) + x₀ * (c * y₀ ^ 6)) =
          x * (c * (u₂ ^ 6 + y₀ ^ 4 * u₂ ^ 2 + y₀ ^ 2 * u₂ ^ 4)) by
        rw [gf8_quad_pow_add y₀ u₂]
        linear_combination ((x₀ + u₁) * (c * (y₀ ^ 6 + u₂ ^ 6 +
          y₀ ^ 4 * u₂ ^ 2 + y₀ ^ 2 * u₂ ^ 4)) + (x₀ + x) * (c * y₀ ^ 6)) * h2F)
      simp only [map_add] at htr
      change (Tr ((x₀ + x + u₁) * (c * (y₀ + u₂) ^ 6)) + g (y₀ + u₂) +
          (Tr ((x₀ + x) * (c * y₀ ^ 6)) + g y₀)) +
        (Tr ((x₀ + u₁) * (c * (y₀ + u₂) ^ 6)) + g (y₀ + u₂) +
          (Tr (x₀ * (c * y₀ ^ 6)) + g y₀)) = _
      linear_combination htr + (g (y₀ + u₂) + g y₀) * h2z
    have hF_diff : ∀ y' : F, Ffun x y' + Ffun 0 y' =
        Tr (x * (α₁ * (u₂ ^ 6 + y' ^ 4 * u₂ ^ 2 + y' ^ 2 * u₂ ^ 4) +
          α₂ * (u₂ ^ 6 + (y' + v₂) ^ 4 * u₂ ^ 2 + (y' + v₂) ^ 2 * u₂ ^ 4))) := fun y' ↦ by
      have h1 := hdiff_x α₁ g₁ hα₁ hα₁d 0 y'
      have h2 := hdiff_x α₂ g₂ hα₂ hα₂d v₁ (y' + v₂)
      have hv_add : ∀ x' : F, equalBlockEquiv 3 (B.equivFun x', B.equivFun y') + v =
          equalBlockEquiv 3 (B.equivFun (v₁ + x'), B.equivFun (y' + v₂)) := fun x' ↦ by
        apply (equalBlockEquiv 3).symm.injective
        simp only [map_add, LinearEquiv.symm_apply_apply]
        exact Prod.ext
          (by simp only [Prod.fst_add, v₁, LinearEquiv.apply_symm_apply, add_comm])
          (by simp only [Prod.snd_add, v₂, LinearEquiv.apply_symm_apply])
      dsimp only [Ffun]; rw [hv_add x, hv_add 0, add_zero v₁]
      have hre : ∀ p₁ p₂ q₁ q₂ : ZMod 2, (p₁ + p₂) + (q₁ + q₂) = (p₁ + q₁) + (p₂ + q₂) :=
        fun _ _ _ _ ↦ by ring
      rw [hre]; rw [zero_add x] at h1; rw [h1, h2, ← map_add, ← mul_add]
    have h4sum : (Ffun x w + Ffun 0 w) + (Ffun x 0 + Ffun 0 0) ≠ 0 := by
      rw [hF_diff w, hF_diff 0, ← map_add,
        show (w + v₂) ^ 4 = w ^ 4 + v₂ ^ 4 by rw [show (4 : ℕ) = 2 ^ 2 by rfl, add_pow_char_pow],
        add_pow_char w v₂ 2, zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 2 ≠ 0),
        zero_add, zero_mul, zero_mul, add_zero, add_zero]
      rwa [show x * (α₁ * (u₂ ^ 6 + w ^ 4 * u₂ ^ 2 + w ^ 2 * u₂ ^ 4) +
            α₂ * (u₂ ^ 6 + (w ^ 4 + v₂ ^ 4) * u₂ ^ 2 + (w ^ 2 + v₂ ^ 2) * u₂ ^ 4)) +
          x * (α₁ * u₂ ^ 6 + α₂ * (u₂ ^ 6 + v₂ ^ 4 * u₂ ^ 2 + v₂ ^ 2 * u₂ ^ 4)) =
          (α₁ + α₂) * (w ^ 4 * u₂ ^ 2 + w ^ 2 * u₂ ^ 4) * x by
        linear_combination (x * (α₁ * u₂ ^ 6 + α₂ * (u₂ ^ 6 +
          v₂ ^ 4 * u₂ ^ 2 + v₂ ^ 2 * u₂ ^ 4))) * h2F]
    by_contra! hall0; apply h4sum; dsimp only [Ffun, mm]; simp only [hall0, add_zero]

/-- Explicit joint-satisfiability witness verifying that every hypothesis of Theorem 1.2
(`not_mem_mmCompletedClass_concat4_of_sharing_subspace`) holds simultaneously on Example 3's four
functions $f_1, f_2, f_3, f_4$ over $\mathbb{F}_{2^3}$. -/
theorem theorem14_joint_satisfiability_example45_gf8 :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra (ZMod 2) F)
      (B : Module.Basis (Fin 3) (ZMod 2) F)
      (a : F) (_ : a ^ 3 + a + 1 = 0)
      (π₁ π₂ π₃ π₄ : Equiv.Perm F),
      Fintype.card F = 2 ^ 3 ∧
      (∀ y, π₁ y = a * y ^ 6) ∧ (∀ y, π₂ y = a ^ 4 * y ^ 6) ∧
      (∀ y, π₃ y = a ^ 6 * y ^ 6) ∧ (∀ y, π₄ y = 1 * y ^ 6) ∧
      let h₁ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3)
      let h₂ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3)
      let h₃ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a ^ 3 * y ^ 3)
      let h₄ : F → ZMod 2 := fun y ↦ Algebra.trace (ZMod 2) F (a * y ^ 3) + 1
      let f₁ := maioranaMcFarlandField B π₁ h₁
      let f₂ := maioranaMcFarlandField B π₂ h₂
      let f₃ := maioranaMcFarlandField B π₃ h₃
      let f₄ := maioranaMcFarlandField B π₄ h₄
      (f₁ ∈ mmCompletedClass 3 ∧ f₂ ∈ mmCompletedClass 3 ∧
        f₃ ∈ mmCompletedClass 3 ∧ f₄ ∈ mmCompletedClass 3 ∧
        ∃! U : Submodule (ZMod 2) (Fin 6 → ZMod 2),
          Module.finrank (ZMod 2) U = 3 ∧
            IsMSubspace f₁ U ∧ IsMSubspace f₂ U ∧ IsMSubspace f₃ U ∧ IsMSubspace f₄ U) ∧
      IsBentZMod2 (n := 2 * 4) (concat4 f₁ f₂ f₃ f₄) ∧
      (∀ (V : Submodule (ZMod 2) (Fin 6 → ZMod 2)),
        Module.finrank (ZMod 2) V = 3 - 1 →
        IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
        ∀ v : Fin 6 → ZMod 2,
          (∃ u₁ ∈ V, (∃ x, firstDeriv u₁ f₁ x + firstDeriv u₁ f₂ (x + v) ≠ 0) ∨
            (∃ x, firstDeriv u₁ f₃ x + firstDeriv u₁ f₄ (x + v) ≠ 0)) ∧
          (∃ u₂ ∈ V, (∃ x, firstDeriv u₂ f₁ x + firstDeriv u₂ f₃ (x + v) ≠ 0) ∨
            (∃ x, firstDeriv u₂ f₂ x + firstDeriv u₂ f₄ (x + v) ≠ 0)) ∧
          (∃ u₃ ∈ V, (∃ x, firstDeriv u₃ f₂ x + firstDeriv u₃ f₃ (x + v) ≠ 0) ∨
            (∃ x, firstDeriv u₃ f₁ x + firstDeriv u₃ f₄ (x + v) ≠ 0))) := by
  have hfin : Fintype (GaloisField 2 3) := Fintype.ofFinite (GaloisField 2 3)
  have hcard : Fintype.card (GaloisField 2 3) = 2 ^ 3 := by
    rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 3 (by decide)
  let B : Module.Basis (Fin 3) (ZMod 2) (GaloisField 2 3) :=
    Module.finBasisOfFinrankEq (ZMod 2) (GaloisField 2 3) (GaloisField.finrank 2 (by decide))
  obtain ⟨a, ha_eq, ha0, ha1, _⟩ := exists_prim_gf8
  obtain ⟨hsum_α, h12, h13, h23⟩ := gf8_setup_ne hcard ha_eq ha0 ha1
  have hdsq : (6 : ℕ) ^ 2 % (2 ^ 3 - 1) = 1 := by decide
  have hpow7 : ∀ c : GaloisField 2 3, c ≠ 0 → c ^ (6 + 1) = 1 := fun c hc ↦ by
    have := FiniteField.pow_card_sub_one_eq_one c hc; rwa [hcard] at this
  have hα₂ : a ^ 4 ≠ 0 := pow_ne_zero 4 ha0
  have hα₃ : a ^ 6 ≠ 0 := pow_ne_zero 6 ha0
  have hα₄ : a + a ^ 4 + a ^ 6 ≠ 0 := by rw [hsum_α]; exact one_ne_zero
  let π₁ := monomialInvolution hcard hdsq ha0 (hpow7 _ ha0)
  let π₂ := monomialInvolution hcard hdsq hα₂ (hpow7 _ hα₂)
  let π₃ := monomialInvolution hcard hdsq hα₃ (hpow7 _ hα₃)
  let π₄ := monomialInvolution hcard hdsq hα₄ (hpow7 _ hα₄)
  let h₁ : GaloisField 2 3 → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3)
  let h₂ : GaloisField 2 3 → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3)
  let h₃ : GaloisField 2 3 → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a ^ 3 * y ^ 3)
  let h₄ : GaloisField 2 3 → ZMod 2 :=
    fun y ↦ Algebra.trace (ZMod 2) (GaloisField 2 3) (a * y ^ 3) + 1
  have hmField : ∀ (π : Equiv.Perm (GaloisField 2 3)) (h : GaloisField 2 3 → ZMod 2),
      maioranaMcFarlandField B π h =
        equalMMForm (fieldPermToVecPerm B π) (fun y ↦ h (B.equivFun.symm y)) := by
    intro π h; rw [maioranaMcFarlandField_eq_equalMMForm]
    congr 1; funext y; exact (fieldPermToVecPerm_apply B π y).symm
  have hInMM : ∀ (π : Equiv.Perm (GaloisField 2 3)) (h : GaloisField 2 3 → ZMod 2),
      maioranaMcFarlandField B π h ∈ mmCompletedClass 3 := fun π h ↦ by
    rw [mmCompletedClass_def]
    exact subset_eaClosure (mmClass 3) (maioranaMcFarlandField_mem_mmClass B π h)
  let U₀ : Submodule (ZMod 2) (Fin 6 → ZMod 2) := canonicalEqualMSubspace 3
  have hU₀_dim : Module.finrank (ZMod 2) U₀ = 3 := finrank_canonicalEqualMSubspace 3
  have hU₀_M : ∀ (π : Equiv.Perm (GaloisField 2 3)) (h : GaloisField 2 3 → ZMod 2),
      IsMSubspace (maioranaMcFarlandField B π h) U₀ := fun π h ↦ by
    rw [hmField]; exact isMSubspace_canonicalEqualMSubspace_equalMMForm _ _
  have hP1_f1 : HasPropertyP1 (fieldPermToVecPerm B π₁) := by
    have hP1 := (hasStrongPropertyP1_scale (hasStrongPropertyP1_inv_pow (by decide) ⟨1, rfl⟩ hcard)
      ha0).hasPropertyP1
    rw [hasPropertyP1_iff] at hP1 ⊢
    intro v w hv hw hvw
    have hv' : B.equivFun.symm v ≠ 0 := fun h0 ↦ hv (by
      have := congrArg B.equivFun h0; rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
    have hw' : B.equivFun.symm w ≠ 0 := fun h0 ↦ hw (by
      have := congrArg B.equivFun h0; rwa [LinearEquiv.apply_symm_apply, map_zero] at this)
    obtain ⟨y, hy⟩ := hP1 (B.equivFun.symm v) (B.equivFun.symm w) hv' hw'
      (fun h0 ↦ hvw (B.equivFun.symm.injective h0))
    refine ⟨B.equivFun y, fun h0 ↦ hy ?_⟩
    apply (traceDualLinearEquiv B).injective
    rw [map_zero]
    simp only [secondDeriv_apply, fieldPermToVecPerm_apply, ← map_add,
      LinearEquiv.symm_apply_apply] at h0
    dsimp only [π₁] at h0
    simp only [monomialInvolution_apply, map_add, LinearEquiv.symm_apply_apply] at h0
    simp only [secondDeriv_apply, show (2 ^ (2 * 1 + 1) - 2 : ℕ) = 6 by decide, map_add]
    exact h0
  have hsetup := gf8_example45_setup ha_eq ha0 ha1 hcard B
  dsimp only at hsetup
  refine ⟨GaloisField 2 3, inferInstance, hfin, inferInstance, B, a, ha_eq, π₁, π₂, π₃, π₄,
    hcard, fun y ↦ monomialInvolution_apply hcard hdsq ha0 (hpow7 _ ha0) y,
    fun y ↦ monomialInvolution_apply hcard hdsq hα₂ (hpow7 _ hα₂) y,
    fun y ↦ monomialInvolution_apply hcard hdsq hα₃ (hpow7 _ hα₃) y,
    fun y ↦ by rw [monomialInvolution_apply, hsum_α],
    ⟨hInMM π₁ h₁, hInMM π₂ h₂, hInMM π₃ h₃, hInMM π₄ h₄, U₀,
      ⟨hU₀_dim, hU₀_M π₁ h₁, hU₀_M π₂ h₂, hU₀_M π₃ h₃, hU₀_M π₄ h₄⟩, ?_⟩,
    hsetup.1, ?_⟩
  · rintro U ⟨hUdim, hUM1, _, _, _⟩
    rw [hmField] at hUM1
    exact eq_canonicalMSubspace_of_hasPropertyP1 (by decide) _ hP1_f1 _ hUdim hUM1
  · intro V hVdim _ _ _ _ v
    have hV_pos : 0 < Module.finrank (ZMod 2) V := by omega
    obtain ⟨u, hu_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp hV_pos
    have hu0 : (u : Fin 6 → ZMod 2) ≠ 0 := fun h0 ↦ hu_ne (Subtype.ext h0)
    refine ⟨⟨u.1, u.2, Or.inl (gf8_cross_deriv_ne_zero B hcard ha0 ha1 ha0 hα₂ h12 hdsq
        (hpow7 _ ha0) (hpow7 _ hα₂) h₁ h₂ u.1 v hu0)⟩,
      ⟨u.1, u.2, Or.inl (gf8_cross_deriv_ne_zero B hcard ha0 ha1 ha0 hα₃ h13 hdsq
        (hpow7 _ ha0) (hpow7 _ hα₃) h₁ h₃ u.1 v hu0)⟩,
      ⟨u.1, u.2, Or.inl (gf8_cross_deriv_ne_zero B hcard ha0 ha1 hα₂ hα₃ h23 hdsq
        (hpow7 _ hα₂) (hpow7 _ hα₃) h₂ h₃ u.1 v hu0)⟩⟩

end GF8Witness

end Papers.arxiv_2310_10162
