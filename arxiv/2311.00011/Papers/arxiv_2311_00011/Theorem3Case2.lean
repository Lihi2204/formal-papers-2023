/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Goutam Haldar, "Characterization of entire
   solutions of systems of quadratic trinomial difference and partial differential difference
   equations in $\mathbb{C}^n$", arXiv:2311.00011, https://arxiv.org/abs/2311.00011. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Basic
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2311_00011.Basic
public import Papers.arxiv_2311_00011.Theorem3Case1
public import TauCeti.Analysis.Complex.PartialDeriv

import PaperLib.Analysis.SeveralComplexVariables.FiniteOrder.Borel
import PaperLib.Analysis.SeveralComplexVariables.HurwitzZeroFree
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Basic.Complex.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.MvPolynomial.Deriv

/-!
# Case 2 (`p₂ - p₁` Non-Constant) for Theorem 3 of `arXiv:2311.00011`

This module proves `pderiv0_nonzero_case2`, covering Subcase 2.1 ($p_2 + p_1 = \eta \in \mathbb{C}$,
which forces `Even k` and yields Branch (ii)) and Subcases 2.2.1–2.2.4 (ruled out via 6-term
Borel exponential independence) for Theorem `\ref{t3}` (`\eqref{e1.6}`).
-/

@[expose] public section

open Filter Function Metric Set Topology

namespace Papers.arxiv_2311_00011

/-- Subcase 2 of Theorem `\ref{t3}` when $\partial_{z_0} p_1 \neq 0$,
$\partial_{z_0} p_2 \neq 0$, and $p_2 - p_1$ is non-constant: yields either the `Even k`
branch (ii) (when $p_2 + p_1 = \eta \in \mathbb{C}$) or a contradiction via 6-term Borel
exponential independence. -/
theorem pderiv0_nonzero_case2 {k : ℕ} (hk : 1 ≤ k) (c : Fin 2 → ℂ) {w : ℂ}
    (hw1 : w ^ 2 ≠ 1) {f g : (Fin 2 → ℂ) → ℂ}
    (hf_diff : Differentiable ℂ f) (hg_diff : Differentiable ℂ g)
    (p₁ p₂ : MvPolynomial (Fin 2) ℂ)
    (hp₁0 : MvPolynomial.pderiv 0 p₁ ≠ 0) (hp₂0 : MvPolynomial.pderiv 0 p₂ ≠ 0)
    (h1 : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] f z =
      (trinomialA1 w * Complex.exp (MvPolynomial.eval z p₁) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₁)) / Complex.sqrt 2)
    (h2 : ∀ z : Fin 2 → ℂ, g (z + c) - g z =
      (trinomialA2 w * Complex.exp (MvPolynomial.eval z p₁) +
        trinomialA1 w * Complex.exp (-MvPolynomial.eval z p₁)) / Complex.sqrt 2)
    (h3 : ∀ z : Fin 2 → ℂ, (TauCeti.partialDeriv 0)^[k] g z =
      (trinomialA1 w * Complex.exp (MvPolynomial.eval z p₂) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₂)) / Complex.sqrt 2)
    (h4 : ∀ z : Fin 2 → ℂ, f (z + c) - f z =
      (trinomialA2 w * Complex.exp (MvPolynomial.eval z p₂) +
        trinomialA1 w * Complex.exp (-MvPolynomial.eval z p₂)) / Complex.sqrt 2)
    (hsub_not : ¬ ∃ η : ℂ, p₂ - p₁ = MvPolynomial.C η) :
    (∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ) (P_f P_g : (Fin 2 → ℂ) → ℂ),
      α ≠ 0 ∧
      (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
      (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
      Differentiable ℂ P_f ∧
      Differentiable ℂ P_g ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] P_f z = 0) ∧
      (∀ z, (TauCeti.partialDeriv 0)^[k] P_g z = 0) ∧
      (∀ z, P_f (z + c) = P_f z) ∧
      (∀ z, P_g (z + c) = P_g z) ∧
      Complex.exp (α * c 0 + β * c 1) =
        (trinomialA2 w * Complex.exp η) /
          ((-1 : ℂ) ^ k * trinomialA1 w * α ^ k + trinomialA2 w * Complex.exp η) ∧
      Complex.exp (2 * η) = 1 ∧
      α ^ k = -(((-1 : ℂ) ^ k * trinomialA1 w ^ 2 + trinomialA2 w ^ 2) /
        ((-1 : ℂ) ^ k * trinomialA1 w * trinomialA2 w * Complex.exp η)) ∧
      (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k) + P_f z) ∧
      (∀ z, g z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η) +
        (-1 : ℂ) ^ k * trinomialA2 w *
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ + η))) /
        (Complex.sqrt 2 * α ^ k) + P_g z)) ∨
    (Even k ∧
      ∃ (α β γ η : ℂ) (Φ₁ : Polynomial ℂ) (P_f P_g : (Fin 2 → ℂ) → ℂ),
        α ≠ 0 ∧
        (∀ z₂, Φ₁.eval (z₂ + c 1) = Φ₁.eval z₂) ∧
        (c 1 ≠ 0 → Φ₁.natDegree ≤ 1) ∧
        Differentiable ℂ P_f ∧
        Differentiable ℂ P_g ∧
        (∀ z, (TauCeti.partialDeriv 0)^[k] P_f z = 0) ∧
        (∀ z, (TauCeti.partialDeriv 0)^[k] P_g z = 0) ∧
        (∀ z, P_f (z + c) = P_f z) ∧
        (∀ z, P_g (z + c) = P_g z) ∧
        Complex.exp (α * c 0 + β * c 1) = 1 + Complex.exp (-η) * α ^ k ∧
        Complex.exp (2 * η) = 1 ∧
        α ^ k = -2 * Complex.exp η ∧
        (∀ z, f z = (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ))) /
          (Complex.sqrt 2 * α ^ k) + P_f z) ∧
        (∀ z, g z = (trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ) + η) +
          trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + Φ₁.eval (z 1) + γ - η)) /
          (Complex.sqrt 2 * α ^ k) + P_g z)) := by
  classical
  have hA1 := trinomialA1_ne_zero hw1
  have hA2 := trinomialA2_ne_zero hw1
  have hsq2 : Complex.sqrt 2 ^ 2 = 2 := Complex.sq_sqrt 2
  have h2ne : Complex.sqrt 2 ≠ 0 := by
    intro h0; rw [h0, zero_pow two_ne_zero] at hsq2; norm_num at hsq2
  let H₁ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep p₂)^[k] 1
  let H₂ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep (-p₂))^[k] 1
  let H₃ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep p₁)^[k] 1
  let H₄ : MvPolynomial (Fin 2) ℂ := (mvExpPolyDerivStep (-p₁))^[k] 1
  have hH₁_ne : H₁ ≠ 0 := fun h0 ↦
    hp₂0 (pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₂ hk h0)
  have hH₃_ne : H₃ ≠ 0 := fun h0 ↦
    hp₁0 (pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₁ hk h0)
  have hp₁_nc : ∀ a : ℂ, p₁ ≠ MvPolynomial.C a := by
    rintro a rfl; exact hp₁0 MvPolynomial.pderiv_C
  have hp₂_nc : ∀ a : ℂ, p₂ ≠ MvPolynomial.C a := by
    rintro a rfl; exact hp₂0 MvPolynomial.pderiv_C
  have hfc_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ f (u + c)) :=
    hf_diff.comp (differentiable_id.add_const c)
  have hgc_diff : Differentiable ℂ (fun u : Fin 2 → ℂ ↦ g (u + c)) :=
    hg_diff.comp (differentiable_id.add_const c)
  have hE1 : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) p₁) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) p₁) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z p₁) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₁) -
        trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp (MvPolynomial.eval z p₂) -
        trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-MvPolynomial.eval z p₂) = 0 := by
    intro z
    have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ f (u + c) - f u) z =
        (TauCeti.partialDeriv 0)^[k] f (z + c) - (TauCeti.partialDeriv 0)^[k] f z := by
      rw [iterate_partialDeriv0_sub hfc_diff hf_diff k z,
        iterate_partialDeriv0_comp_add hf_diff c k z]
    have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ f (u + c) - f u) z =
        (trinomialA2 w * MvPolynomial.eval z H₁ * Complex.exp (MvPolynomial.eval z p₂) +
          trinomialA1 w * MvPolynomial.eval z H₂ * Complex.exp (-MvPolynomial.eval z p₂)) /
          Complex.sqrt 2 := by
      have hfn : (fun u ↦ f (u + c) - f u) =
          (fun u ↦ (trinomialA2 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u p₂)) +
          (fun u ↦ (trinomialA1 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u (-p₂))) := by
        ext u; rw [h4 u]; simp only [Pi.add_apply, map_neg]; ring
      rw [hfn,
        TauCeti.iterate_partialDeriv_add
          ((MvPolynomial.differentiable_eval p₂).cexp.const_mul _)
          ((MvPolynomial.differentiable_eval (-p₂)).cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_eval_finTwo p₂ k z,
        iterate_partialDeriv_cexp_eval_finTwo (-p₂) k z]
      simp only [H₁, H₂, map_neg]
      ring
    rw [h1 (z + c), h1 z] at hlhs
    have hcomb := hlhs.symm.trans hrhs
    have hmul := congrArg (· * Complex.sqrt 2) hcomb
    field_simp [h2ne] at hmul
    linear_combination hmul
  have hE2 : ∀ z : Fin 2 → ℂ,
      trinomialA1 w * Complex.exp (MvPolynomial.eval (z + c) p₂) +
        trinomialA2 w * Complex.exp (-MvPolynomial.eval (z + c) p₂) -
        trinomialA1 w * Complex.exp (MvPolynomial.eval z p₂) -
        trinomialA2 w * Complex.exp (-MvPolynomial.eval z p₂) -
        trinomialA2 w * MvPolynomial.eval z H₃ * Complex.exp (MvPolynomial.eval z p₁) -
        trinomialA1 w * MvPolynomial.eval z H₄ * Complex.exp (-MvPolynomial.eval z p₁) = 0 := by
    intro z
    have hlhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ g (u + c) - g u) z =
        (TauCeti.partialDeriv 0)^[k] g (z + c) - (TauCeti.partialDeriv 0)^[k] g z := by
      rw [iterate_partialDeriv0_sub hgc_diff hg_diff k z,
        iterate_partialDeriv0_comp_add hg_diff c k z]
    have hrhs : (TauCeti.partialDeriv 0)^[k] (fun u ↦ g (u + c) - g u) z =
        (trinomialA2 w * MvPolynomial.eval z H₃ * Complex.exp (MvPolynomial.eval z p₁) +
          trinomialA1 w * MvPolynomial.eval z H₄ * Complex.exp (-MvPolynomial.eval z p₁)) /
          Complex.sqrt 2 := by
      have hfn : (fun u ↦ g (u + c) - g u) =
          (fun u ↦ (trinomialA2 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u p₁)) +
          (fun u ↦ (trinomialA1 w / Complex.sqrt 2) *
            Complex.exp (MvPolynomial.eval u (-p₁))) := by
        ext u; rw [h2 u]; simp only [Pi.add_apply, map_neg]; ring
      rw [hfn,
        TauCeti.iterate_partialDeriv_add
          ((MvPolynomial.differentiable_eval p₁).cexp.const_mul _)
          ((MvPolynomial.differentiable_eval (-p₁)).cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_eval_finTwo p₁ k z,
        iterate_partialDeriv_cexp_eval_finTwo (-p₁) k z]
      simp only [H₃, H₄, map_neg]
      ring
    rw [h3 (z + c), h3 z] at hlhs
    have hcomb := hlhs.symm.trans hrhs
    have hmul := congrArg (· * Complex.sqrt 2) hcomb
    field_simp [h2ne] at hmul
    linear_combination hmul
  let p₁c : MvPolynomial (Fin 2) ℂ := translateMvPolynomial p₁ c
  let p₂c : MvPolynomial (Fin 2) ℂ := translateMvPolynomial p₂ c
  have hp₁c_nc : ∀ a : ℂ, p₁c ≠ MvPolynomial.C a := by
    intro a ha; apply hp₁_nc a; refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval (z - c)) ha
    simp only [p₁c, eval_translateMvPolynomial, sub_add_cancel, MvPolynomial.eval_C] at hz
    rwa [MvPolynomial.eval_C]
  have hp₂c_nc : ∀ a : ℂ, p₂c ≠ MvPolynomial.C a := by
    intro a ha; apply hp₂_nc a; refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval (z - c)) ha
    simp only [p₂c, eval_translateMvPolynomial, sub_add_cancel, MvPolynomial.eval_C] at hz
    rwa [MvPolynomial.eval_C]
  have hp₁_add_nc : ∀ a : ℂ, p₁c + p₁ ≠ MvPolynomial.C a := by
    intro a ha; apply hp₁_nc (a / 2)
    have hadd : ∀ z : Fin 2 → ℂ,
        MvPolynomial.eval (z + ((1 : ℕ) : ℂ) • c) p₁ + MvPolynomial.eval z p₁ = a := by
      intro z; have hz := congrArg (MvPolynomial.eval z) ha
      simp only [p₁c, map_add, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz
      rwa [Nat.cast_one, one_smul]
    obtain ⟨b, hb⟩ := MvPolynomial.eq_C_of_shift_add_eq_const p₁ c le_rfl hadd
    have h0 := hadd 0
    rw [zero_add, Nat.cast_one, one_smul, hb, MvPolynomial.eval_C, MvPolynomial.eval_C] at h0
    have hba : b = a / 2 := by linear_combination (1 / 2 : ℂ) * h0
    rwa [hba] at hb
  let coeff1 : Fin 6 → MvPolynomial (Fin 2) ℂ :=
    ![MvPolynomial.C (trinomialA1 w), MvPolynomial.C (trinomialA2 w),
      MvPolynomial.C (-trinomialA1 w), MvPolynomial.C (-trinomialA2 w),
      MvPolynomial.C (-trinomialA2 w) * H₁, MvPolynomial.C (-trinomialA1 w) * H₂]
  let expn1 : Fin 6 → MvPolynomial (Fin 2) ℂ := ![p₁c, -p₁c, p₁, -p₁, p₂, -p₂]
  have hsum1 : ∀ z : Fin 2 → ℂ,
      ∑ i : Fin 6, MvPolynomial.eval z (coeff1 i) *
        Complex.exp (MvPolynomial.eval z (expn1 i)) = 0 := by
    intro z
    simp only [Fin.sum_univ_six, coeff1, expn1, p₁c, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, MvPolynomial.eval_C, map_mul, map_neg, eval_translateMvPolynomial]
    linear_combination hE1 z
  have hex_match : (∃ η : ℂ, p₂ - p₁ = MvPolynomial.C η) ∨
      (∃ η : ℂ, p₂ + p₁ = MvPolynomial.C η) ∨
      (∃ η : ℂ, p₂ - p₁c = MvPolynomial.C η) ∨
      (∃ η : ℂ, p₂ + p₁c = MvPolynomial.C η) := by
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h53, h54, h51, h52⟩
    have hiso4 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 4 →
        ∀ a : ℂ, expn1 j - expn1 4 ≠ MvPolynomial.C a := by
      intro j _ hj a ha
      fin_cases j
      · have ha' : p₁c - p₂ = MvPolynomial.C a := ha
        exact h51 (-a) (by
          calc p₂ - p₁c = -(p₁c - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : -p₁c - p₂ = MvPolynomial.C a := ha
        exact h52 (-a) (by
          calc p₂ + p₁c = -(-p₁c - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : p₁ - p₂ = MvPolynomial.C a := ha
        exact h53 (-a) (by
          calc p₂ - p₁ = -(p₁ - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · have ha' : -p₁ - p₂ = MvPolynomial.C a := ha
        exact h54 (-a) (by
          calc p₂ + p₁ = -(-p₁ - p₂) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp)
      · exact hj rfl
      · have ha' : -p₂ - p₂ = MvPolynomial.C a := ha
        apply hp₂_nc (-a / 2)
        refine MvPolynomial.funext fun z ↦ ?_
        have hz := congrArg (MvPolynomial.eval z) ha'
        simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
        rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
    have hc4 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
      Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 4) hiso4
    simp only [coeff1, Matrix.cons_val] at hc4
    have h00 := congrArg (MvPolynomial.eval 0) hc4
    simp only [map_mul, MvPolynomial.eval_C, map_zero, mul_eq_zero, neg_eq_zero] at h00
    rcases h00 with h0 | h0
    · exact hA2 h0
    · apply hH₁_ne
      apply MvPolynomial.funext; intro z
      have hz := congrArg (MvPolynomial.eval z) hc4
      simp only [map_mul, MvPolynomial.eval_C, map_zero, mul_eq_zero, neg_eq_zero] at hz
      rcases hz with hA | hHz
      · exact absurd hA hA2
      · exact hHz
  have hnc_two : ∀ (Q : MvPolynomial (Fin 2) ℂ), (∀ a : ℂ, Q ≠ MvPolynomial.C a) →
      ∀ a : ℂ, -Q - Q ≠ MvPolynomial.C a := by
    intro Q hQ a ha
    apply hQ (-a / 2)
    refine MvPolynomial.funext fun z ↦ ?_
    have hz := congrArg (MvPolynomial.eval z) ha
    simp only [map_sub, map_neg, MvPolynomial.eval_C] at hz
    rw [MvPolynomial.eval_C]; linear_combination -(1 / 2 : ℂ) * hz
  have hnc_two' : ∀ (Q : MvPolynomial (Fin 2) ℂ), (∀ a : ℂ, Q ≠ MvPolynomial.C a) →
      ∀ a : ℂ, Q - -Q ≠ MvPolynomial.C a := by
    intro Q hQ a ha
    exact hnc_two Q hQ (-a) (by
      have : -Q - Q = -(Q - -Q) := by ring
      rw [this, ha, map_neg])
  by_cases hadd_case : ∃ η : ℂ, p₂ + p₁ = MvPolynomial.C η
  · -- Subcase 2: `p₂ + p₁ = C η`
    rcases hadd_case with ⟨η, hp₂_add⟩
    have hp₂_eq : p₂ = -p₁ + MvPolynomial.C η := by linear_combination hp₂_add
    have hshift_p₁ : ∃ lam : ℂ, p₁c - p₁ = MvPolynomial.C lam := by
      by_contra hnc_shift
      push Not at hnc_shift
      have hiso0 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 0 →
          ∀ a : ℂ, expn1 j - expn1 0 ≠ MvPolynomial.C a := by
        intro j _ hj a ha
        fin_cases j
        · exact hj rfl
        · exact hnc_two p₁c hp₁c_nc a ha
        · have ha' : p₁ - p₁c = MvPolynomial.C a := ha
          exact hnc_shift (-a) (by
            calc p₁c - p₁ = -(p₁ - p₁c) := by ring
              _ = -MvPolynomial.C a := by rw [ha']
              _ = MvPolynomial.C (-a) := by simp)
        · have ha' : -p₁ - p₁c = MvPolynomial.C a := ha
          exact hp₁_add_nc (-a) (by
            calc p₁c + p₁ = -(-p₁ - p₁c) := by ring
              _ = -MvPolynomial.C a := by rw [ha']
              _ = MvPolynomial.C (-a) := by simp)
        · have ha' : p₂ - p₁c = MvPolynomial.C a := ha
          exact hp₁_add_nc (η - a) (by
            calc p₁c + p₁ = MvPolynomial.C η - (p₂ - p₁c) := by rw [hp₂_eq]; ring
              _ = MvPolynomial.C η - MvPolynomial.C a := by rw [ha']
              _ = MvPolynomial.C (η - a) := by simp)
        · have ha' : -p₂ - p₁c = MvPolynomial.C a := ha
          exact hnc_shift (-η - a) (by
            calc p₁c - p₁ = MvPolynomial.C (-η) - (-p₂ - p₁c) := by rw [hp₂_eq, map_neg]; ring
              _ = MvPolynomial.C (-η) - MvPolynomial.C a := by rw [ha']
              _ = MvPolynomial.C (-η - a) := by simp)
      have hc0 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
        Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 0) hiso0
      have h00 := congrArg (MvPolynomial.eval 0) hc0
      simp only [coeff1, Matrix.cons_val_zero, MvPolynomial.eval_C, map_zero] at h00
      exact hA1 h00
    obtain ⟨lam, hlam⟩ := hshift_p₁
    have hfilt0 : (Finset.univ : Finset (Fin 6)).filter
        (fun i ↦ ∃ a : ℂ, expn1 i - expn1 0 = MvPolynomial.C a) = {0, 2, 5} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha⟩
        fin_cases j
        · exact Or.inl rfl
        · exact absurd ha (hnc_two p₁c hp₁c_nc a)
        · exact Or.inr (Or.inl rfl)
        · have ha' : -p₁ - p₁c = MvPolynomial.C a := ha
          exfalso; apply hp₁_add_nc (-a)
          calc p₁c + p₁ = -(-p₁ - p₁c) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
        · have ha' : p₂ - p₁c = MvPolynomial.C a := ha
          exfalso; apply hp₁_add_nc (η - a)
          calc p₁c + p₁ = MvPolynomial.C η - (p₂ - p₁c) := by rw [hp₂_eq]; ring
            _ = MvPolynomial.C η - MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (η - a) := by simp
        · exact Or.inr (Or.inr rfl)
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨-lam, by
            have : expn1 2 - expn1 0 = -(p₁c - p₁) := by
              simp only [expn1, Matrix.cons_val_zero, Matrix.cons_val]; ring
            rw [this, hlam, map_neg]⟩
        · exact ⟨-η - lam, by
            have : expn1 5 - expn1 0 = MvPolynomial.C (-η) - (p₁c - p₁) := by
              simp only [expn1, Matrix.cons_val_zero, Matrix.cons_val, hp₂_eq, map_neg]; ring
            rw [this, hlam, map_sub]⟩
    have hgrp0 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
      Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 0)
    simp_rw [hfilt0] at hgrp0
    have hfilt1 : (Finset.univ : Finset (Fin 6)).filter
        (fun i ↦ ∃ a : ℂ, expn1 i - expn1 1 = MvPolynomial.C a) = {1, 3, 4} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨a, ha⟩
        fin_cases j
        · exact absurd ha (hnc_two' p₁c hp₁c_nc a)
        · exact Or.inl rfl
        · have ha' : p₁ - (-p₁c) = MvPolynomial.C a := ha
          exfalso; apply hp₁_add_nc a
          calc p₁c + p₁ = p₁ - (-p₁c) := by ring
            _ = MvPolynomial.C a := ha'
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · have ha' : -p₂ - (-p₁c) = MvPolynomial.C a := ha
          exfalso; apply hp₁_add_nc (a + η)
          calc p₁c + p₁ = (-p₂ - (-p₁c)) + MvPolynomial.C η := by rw [hp₂_eq]; ring
            _ = MvPolynomial.C a + MvPolynomial.C η := by rw [ha']
            _ = MvPolynomial.C (a + η) := by simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨lam, by
            have : expn1 3 - expn1 1 = p₁c - p₁ := by
              simp only [expn1, Matrix.cons_val_one, Matrix.cons_val]; ring
            rw [this, hlam]⟩
        · exact ⟨lam + η, by
            have : expn1 4 - expn1 1 = (p₁c - p₁) + MvPolynomial.C η := by
              simp only [expn1, Matrix.cons_val_one, Matrix.cons_val, hp₂_eq]; ring
            rw [this, hlam, map_add]⟩
    have hgrp1 := MvPolynomial.sum_mul_cexp_const_diff_eq_zero
      Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 1)
    simp_rw [hfilt1] at hgrp1
    have hlam_eval :
        ∀ z : Fin 2 → ℂ, MvPolynomial.eval (z + c) p₁ - MvPolynomial.eval z p₁ = lam := by
      intro z
      have hz := congrArg (MvPolynomial.eval z) hlam
      simp only [p₁c, map_sub, eval_translateMvPolynomial, MvPolynomial.eval_C] at hz
      exact hz
    have hH₂_const : ∀ z : Fin 2 → ℂ,
        Complex.exp lam = 1 + Complex.exp (-η) * MvPolynomial.eval z H₂ := by
      intro z
      have hz := hgrp0 z
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hz
      simp only [coeff1, expn1, p₁c, Matrix.cons_val_zero, Matrix.cons_val,
        MvPolynomial.eval_C, map_mul, map_neg,
        eval_translateMvPolynomial, hp₂_eq, map_add, sub_self, Complex.exp_zero, mul_one] at hz
      have hd1 : MvPolynomial.eval z p₁ - MvPolynomial.eval (z + c) p₁ = -lam := by
        linear_combination -hlam_eval z
      have hd2 : -(-MvPolynomial.eval z p₁ + η) - MvPolynomial.eval (z + c) p₁ = -lam - η := by
        linear_combination -hlam_eval z
      rw [hd1, hd2, Complex.exp_sub, Complex.exp_neg, div_eq_mul_inv] at hz
      have hmul := congrArg (· * Complex.exp lam) hz
      have h1l := inv_mul_cancel₀ (Complex.exp_ne_zero lam)
      have hprod :
          (Complex.exp lam)⁻¹ * ((Complex.exp η)⁻¹ * Complex.exp lam) = Complex.exp (-η) := by
        rw [Complex.exp_neg η]
        linear_combination (Complex.exp η)⁻¹ * h1l
      simp only [add_mul, mul_assoc, h1l, mul_one] at hmul
      rw [hprod] at hmul
      have hA1_mul : trinomialA1 w *
          (Complex.exp lam - (1 + Complex.exp (-η) * MvPolynomial.eval z H₂)) = 0 := by
        linear_combination hmul
      rcases mul_eq_zero.mp hA1_mul with h0 | h0
      · exact absurd h0 hA1
      · linear_combination h0
    have hH₁_const : ∀ z : Fin 2 → ℂ,
        Complex.exp (-lam) = 1 + Complex.exp η * MvPolynomial.eval z H₁ := by
      intro z
      have hz := hgrp1 z
      rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide)] at hz
      simp only [coeff1, expn1, p₁c, Matrix.cons_val_one, Matrix.cons_val,
        MvPolynomial.eval_C, map_mul, map_neg, eval_translateMvPolynomial,
        hp₂_eq, map_add, sub_self, Complex.exp_zero, mul_one] at hz
      have hd1 : -MvPolynomial.eval z p₁ - -MvPolynomial.eval (z + c) p₁ = lam := by
        linear_combination hlam_eval z
      have hd2 : (-MvPolynomial.eval z p₁ + η) - -MvPolynomial.eval (z + c) p₁ = lam + η := by
        linear_combination hlam_eval z
      rw [hd1, hd2, Complex.exp_add lam η] at hz
      have hmul := congrArg (· * Complex.exp (-lam)) hz
      have hinv : Complex.exp lam * Complex.exp (-lam) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hprod2 : Complex.exp lam * (Complex.exp η * Complex.exp (-lam)) = Complex.exp η := by
        linear_combination Complex.exp η * hinv
      simp only [add_mul, mul_assoc, hinv, mul_one] at hmul
      rw [hprod2] at hmul
      have hA2_mul : trinomialA2 w *
          (Complex.exp (-lam) - (1 + Complex.exp η * MvPolynomial.eval z H₁)) = 0 := by
        linear_combination hmul
      rcases mul_eq_zero.mp hA2_mul with h0 | h0
      · exact absurd h0 hA2
      · linear_combination h0
    have hH₃_eq_H₂ : H₃ = H₂ := by
      have hstep_eq : ∀ j : ℕ, (mvExpPolyDerivStep p₁)^[j] 1 =
          (mvExpPolyDerivStep (-p₂))^[j] 1 := by
        intro j; induction j with
        | zero => rfl
        | succ j ih =>
          rw [iterate_succ_apply', iterate_succ_apply', ih]
          have hp₁_neg_p₂ : -p₂ = p₁ - MvPolynomial.C η := by rw [hp₂_eq]; ring
          simp only [mvExpPolyDerivStep_def, hp₁_neg_p₂, map_sub, MvPolynomial.pderiv_C, sub_zero]
      exact hstep_eq k
    let C₃ : ℂ := (Complex.exp lam - 1) * Complex.exp η
    have hH₃_val : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z H₃ = C₃ := fun z ↦ by
      rw [hH₃_eq_H₂]
      have hmul : Complex.exp (-η) * MvPolynomial.eval z H₂ = Complex.exp lam - 1 := by
        linear_combination -hH₂_const z
      calc MvPolynomial.eval z H₂
          = (Complex.exp η * Complex.exp (-η)) * MvPolynomial.eval z H₂ := by
              rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
        _ = Complex.exp η * (Complex.exp (-η) * MvPolynomial.eval z H₂) := by ring
        _ = (Complex.exp lam - 1) * Complex.exp η := by rw [hmul]; ring
    have hpd_p₁ : ∀ z : Fin 2 → ℂ,
        (TauCeti.partialDeriv 0)^[k] (fun u ↦ Complex.exp (MvPolynomial.eval u p₁)) z =
          C₃ * Complex.exp (MvPolynomial.eval z p₁) := fun z ↦ by
      rw [iterate_partialDeriv_cexp_eval_finTwo p₁ k z, hH₃_val z]
    obtain ⟨α, β, Φ₁, hαk, hΦ₁_per, hΦ₁_lin, hp₁_form⟩ :=
      MvPolynomial.eq_affine_add_periodic_finTwo_of_iterate_partialDeriv_cexp_and_shift
        hk le_rfl p₁ C₃ c lam (by simpa using hpd_p₁) (by simpa using hlam_eval)
    let γ : ℂ := Φ₁.eval 0
    let Φ₁₀ : Polynomial ℂ := Φ₁ - Polynomial.C γ
    have hp₁_form' : ∀ z : Fin 2 → ℂ,
        MvPolynomial.eval z p₁ = α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ := fun z ↦ by
      rw [hp₁_form z]; simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C]; ring
    have hα_ne : α ≠ 0 := by
      intro hα0; apply hp₁0
      apply pderiv0_eq_zero_of_iterate_mvExpPolyDerivStep_eq_zero p₁ hk
      apply MvPolynomial.funext; intro z
      rw [hH₃_val z, ← hαk, hα0, zero_pow (by omega : k ≠ 0), map_zero]
    have hH₁_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z H₁ = (-α) ^ k := by
      intro z
      have h1 := iterate_partialDeriv_cexp_eval_finTwo p₂ k z
      have hfn : (fun u ↦ Complex.exp (MvPolynomial.eval u p₂)) =
          fun u ↦ Complex.exp (-(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ - η))) := by
        ext u; congr 1
        simp only [hp₂_eq, map_add, map_neg, MvPolynomial.eval_C, hp₁_form' u]; ring
      rw [hfn, iterate_partialDeriv_cexp_neg_affine_finTwo α β (γ - η) Φ₁₀ k z] at h1
      have hexp_eq : Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ - η))) =
          Complex.exp (MvPolynomial.eval z p₂) := by
        congr 1; simp only [hp₂_eq, map_add, map_neg, MvPolynomial.eval_C, hp₁_form' z]; ring
      rw [hexp_eq] at h1
      exact (mul_right_cancel₀ (Complex.exp_ne_zero _) h1).symm
    have hH₂_eval : ∀ z : Fin 2 → ℂ, MvPolynomial.eval z H₂ = α ^ k := by
      rw [← hH₃_eq_H₂]; intro z; rw [hH₃_val z, hαk]
    have hrel_lam : Complex.exp lam = 1 + Complex.exp (-η) * α ^ k := by
      have hz := hH₂_const 0; rwa [hH₂_eval 0] at hz
    have hrel_nlam : Complex.exp (-lam) = 1 + Complex.exp η * (-α) ^ k := by
      have hz := hH₁_const 0; rwa [hH₁_eval 0] at hz
    have hH₃_all : ∀ z, MvPolynomial.eval z H₃ = α ^ k := fun z ↦ by rw [hH₃_val z, hαk]
    have hH₄_all : ∀ z, MvPolynomial.eval z H₄ = (-α) ^ k := by
      have hstep_eq : H₄ = H₁ := by
        have : ∀ j : ℕ, (mvExpPolyDerivStep (-p₁))^[j] 1 =
            (mvExpPolyDerivStep p₂)^[j] 1 := by
          intro j; induction j with
          | zero => rfl
          | succ j ih =>
            rw [iterate_succ_apply', iterate_succ_apply', ih]
            simp only [mvExpPolyDerivStep_def, hp₂_eq, map_add, MvPolynomial.pderiv_C, add_zero]
        exact this k
      rw [hstep_eq]; exact hH₁_eval
    -- From `hE2` at `0` and `![1/α, 0]`, deduce `exp (-lam) = 1 + exp (-η) * (-α)^k`
    have hrel_nlam2 : Complex.exp (-lam) = 1 + Complex.exp (-η) * (-α) ^ k := by
      have hE2_eval : ∀ z : Fin 2 → ℂ,
          (trinomialA1 w * Complex.exp η * (Complex.exp (-lam) - 1) -
            trinomialA1 w * (-α) ^ k) * Complex.exp (-MvPolynomial.eval z p₁) +
          (trinomialA2 w * Complex.exp (-η) * (Complex.exp lam - 1) -
            trinomialA2 w * α ^ k) * Complex.exp (MvPolynomial.eval z p₁) = 0 := by
        intro z
        have hz := hE2 z
        have hp₂z : MvPolynomial.eval z p₂ = -MvPolynomial.eval z p₁ + η := by simp [hp₂_eq]
        have hp₂zc : MvPolynomial.eval (z + c) p₂ = -MvPolynomial.eval z p₁ + η - lam := by
          simp only [hp₂_eq, map_add, map_neg, MvPolynomial.eval_C]
          linear_combination -hlam_eval z
        rw [hp₂zc, hp₂z, hH₃_all z, hH₄_all z] at hz
        have he1 : Complex.exp (-MvPolynomial.eval z p₁ + η - lam) =
            Complex.exp (-MvPolynomial.eval z p₁) * Complex.exp η * Complex.exp (-lam) := by
          rw [show -MvPolynomial.eval z p₁ + η - lam =
            -MvPolynomial.eval z p₁ + η + -lam by ring, Complex.exp_add, Complex.exp_add]
        have he2 : Complex.exp (-(-MvPolynomial.eval z p₁ + η - lam)) =
            Complex.exp (MvPolynomial.eval z p₁) * Complex.exp (-η) * Complex.exp lam := by
          rw [show -(-MvPolynomial.eval z p₁ + η - lam) =
            MvPolynomial.eval z p₁ + -η + lam by ring, Complex.exp_add, Complex.exp_add]
        have he3 : Complex.exp (-MvPolynomial.eval z p₁ + η) =
            Complex.exp (-MvPolynomial.eval z p₁) * Complex.exp η := Complex.exp_add _ _
        have he4 : Complex.exp (-(-MvPolynomial.eval z p₁ + η)) =
            Complex.exp (MvPolynomial.eval z p₁) * Complex.exp (-η) := by
          rw [show -(-MvPolynomial.eval z p₁ + η) = MvPolynomial.eval z p₁ + -η by ring,
            Complex.exp_add]
        rw [he1, he2, he3, he4] at hz
        linear_combination hz
      have h0 := hE2_eval 0
      have h1 := hE2_eval ![1 / α, 0]
      have hp₁_1 : MvPolynomial.eval ![1 / α, 0] p₁ = MvPolynomial.eval 0 p₁ + 1 := by
        rw [hp₁_form' ![1 / α, 0], hp₁_form' 0]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, mul_zero]
        linear_combination mul_one_div_cancel hα_ne
      rw [hp₁_1, Complex.exp_add, neg_add, Complex.exp_add] at h1
      set C₁ : ℂ := trinomialA1 w * Complex.exp η * (Complex.exp (-lam) - 1) -
        trinomialA1 w * (-α) ^ k
      set C₂ : ℂ := trinomialA2 w * Complex.exp (-η) * (Complex.exp lam - 1) -
        trinomialA2 w * α ^ k
      have hC1_zero : C₁ = 0 := by
        have hcomb : C₁ * Complex.exp (-MvPolynomial.eval 0 p₁) *
            (Complex.exp (-1) - Complex.exp 1) = 0 := by
          calc C₁ * Complex.exp (-MvPolynomial.eval 0 p₁) * (Complex.exp (-1) - Complex.exp 1)
              = (C₁ * (Complex.exp (-MvPolynomial.eval 0 p₁) * Complex.exp (-1)) +
                  C₂ * (Complex.exp (MvPolynomial.eval 0 p₁) * Complex.exp 1)) -
                (C₁ * Complex.exp (-MvPolynomial.eval 0 p₁) +
                  C₂ * Complex.exp (MvPolynomial.eval 0 p₁)) * Complex.exp 1 := by ring
            _ = 0 - 0 * Complex.exp 1 := by rw [h1, h0]
            _ = 0 := by ring
        rcases mul_eq_zero.mp hcomb with hC | hdiff_e
        · exact (mul_eq_zero.mp hC).resolve_right (Complex.exp_ne_zero _)
        · exfalso
          have he12 : Complex.exp (2 : ℂ) = 1 := by
            have h1m1 : Complex.exp (1 : ℂ) = Complex.exp (-1 : ℂ) := by
              linear_combination -hdiff_e
            calc Complex.exp (2 : ℂ) = Complex.exp (1 + 1 : ℂ) := by norm_num
              _ = Complex.exp (1 : ℂ) * Complex.exp (1 : ℂ) := Complex.exp_add 1 1
              _ = Complex.exp (-1 : ℂ) * Complex.exp (1 : ℂ) := by rw [h1m1]
              _ = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          have hreal : Real.exp 2 = 1 := by
            have h2c : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
            have := congrArg Complex.re he12
            rwa [h2c, ← Complex.ofReal_exp, Complex.ofReal_re] at this
          have hgt : (1 : ℝ) < Real.exp 2 := Real.one_lt_exp_iff.mpr (by norm_num)
          linarith
      dsimp only [C₁] at hC1_zero
      have hA1_mul : trinomialA1 w *
          (Complex.exp η * (Complex.exp (-lam) - 1) - (-α) ^ k) = 0 := by
        linear_combination hC1_zero
      rcases mul_eq_zero.mp hA1_mul with h0 | h0
      · exact absurd h0 hA1
      · calc Complex.exp (-lam)
            = (Complex.exp (-η) * Complex.exp η) * Complex.exp (-lam) := by
                rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
          _ = Complex.exp (-η) * (Complex.exp η * (Complex.exp (-lam) - 1)) +
                Complex.exp (-η) * Complex.exp η := by ring
          _ = Complex.exp (-η) * (-α) ^ k + 1 := by
                have hsub_eq : Complex.exp η * (Complex.exp (-lam) - 1) = (-α) ^ k := by
                  linear_combination h0
                rw [hsub_eq, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
          _ = 1 + Complex.exp (-η) * (-α) ^ k := by ring
    have heη_inv : Complex.exp (-η) = Complex.exp η := by
      have he_eq : Complex.exp η * (-α) ^ k = Complex.exp (-η) * (-α) ^ k := by
        linear_combination hrel_nlam.symm.trans hrel_nlam2
      have hneg_ne : (-α) ^ k ≠ 0 := pow_ne_zero k (neg_ne_zero.mpr hα_ne)
      exact (mul_right_cancel₀ hneg_ne he_eq).symm
    have hexp_2η : Complex.exp (2 * η) = 1 := by
      calc Complex.exp (2 * η) = Complex.exp (η + η) := by rw [two_mul]
        _ = Complex.exp η * Complex.exp η := Complex.exp_add η η
        _ = Complex.exp η * Complex.exp (-η) := by rw [heη_inv]
        _ = Complex.exp (η + -η) := (Complex.exp_add η (-η)).symm
        _ = 1 := by rw [add_neg_cancel, Complex.exp_zero]
    have hsqη : Complex.exp η ^ 2 = 1 := by
      rw [sq, ← Complex.exp_add, ← two_mul, hexp_2η]
    have hneg_pow : (-α) ^ k = (-1 : ℂ) ^ k * α ^ k := by rw [neg_eq_neg_one_mul, mul_pow]
    have hprod_lam : Complex.exp lam * Complex.exp (-lam) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [heη_inv] at hrel_lam
    rw [hneg_pow] at hrel_nlam
    have hprod_eq :
        (1 + Complex.exp η * α ^ k) * (1 + Complex.exp η * ((-1 : ℂ) ^ k * α ^ k)) = 1 := by
      rw [← hrel_lam, ← hrel_nlam, hprod_lam]
    have hquad : α ^ k * ((1 + (-1 : ℂ) ^ k) * Complex.exp η + (-1 : ℂ) ^ k * α ^ k) = 0 := by
      calc α ^ k * ((1 + (-1 : ℂ) ^ k) * Complex.exp η + (-1 : ℂ) ^ k * α ^ k)
          = (1 + (-1 : ℂ) ^ k) * Complex.exp η * α ^ k +
              (-1 : ℂ) ^ k * α ^ (2 * k) * (Complex.exp η ^ 2) := by
              rw [hsqη, pow_mul', sq (α ^ k)]; ring
        _ = (1 + Complex.exp η * α ^ k) * (1 + Complex.exp η * ((-1 : ℂ) ^ k * α ^ k)) - 1 := by
              rw [pow_mul', sq (α ^ k)]; ring
        _ = 0 := by rw [hprod_eq, sub_self]
    have hfac : (1 + (-1 : ℂ) ^ k) * Complex.exp η + (-1 : ℂ) ^ k * α ^ k = 0 :=
      (mul_eq_zero.mp hquad).resolve_left (pow_ne_zero k hα_ne)
    have hk_even : Even k := by
      rcases Nat.even_or_odd k with hev | hodd
      · exact hev
      · exfalso; rw [hodd.neg_one_pow] at hfac
        exact pow_ne_zero k hα_ne (by linear_combination -hfac)
    have hαk_eq : α ^ k = -2 * Complex.exp η := by
      rw [hk_even.neg_one_pow] at hfac; linear_combination hfac
    have hlam_c : α * c 0 + β * c 1 = lam := by
      have hz := hlam_eval 0
      rw [hp₁_form' (0 + c), hp₁_form' 0, zero_add] at hz
      simp only [Pi.zero_apply, mul_zero, zero_add] at hz
      have hΦ0 : Φ₁₀.eval (c 1) = Φ₁₀.eval 0 := by
        have := hΦ₁_per 0
        simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C, zero_add] at this ⊢
        linear_combination this
      rw [hΦ0] at hz; linear_combination hz
    let f₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      (trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) +
        trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ))) /
        (Complex.sqrt 2 * α ^ k)
    let g₀ : (Fin 2 → ℂ) → ℂ := fun z ↦
      (trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η) +
        trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ - η)) /
        (Complex.sqrt 2 * α ^ k)
    let P_f : (Fin 2 → ℂ) → ℂ := fun z ↦ f z - f₀ z
    let P_g : (Fin 2 → ℂ) → ℂ := fun z ↦ g z - g₀ z
    have hL_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
        α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) := by
      have hz0 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 0) := differentiable_apply 0
      have hz1 : Differentiable ℂ (fun z : Fin 2 → ℂ ↦ z 1) := differentiable_apply 1
      exact (((hz0.const_mul α).add (hz1.const_mul β)).add
        (Φ₁₀.differentiable.comp hz1)).add (differentiable_const γ)
    have hf₀_diff : Differentiable ℂ f₀ := by
      have hnum : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
          trinomialA1 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) +
          trinomialA2 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ))) :=
        (hL_diff.cexp.const_mul _).add (hL_diff.neg.cexp.const_mul _)
      simp only [f₀, div_eq_mul_inv]; exact hnum.mul_const _
    have hg₀_diff : Differentiable ℂ g₀ := by
      have hnum : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
          trinomialA1 w * Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η) +
          trinomialA2 w * Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ - η)) :=
        ((hL_diff.neg.add_const η).cexp.const_mul _).add
          ((hL_diff.sub_const η).cexp.const_mul _)
      simp only [g₀, div_eq_mul_inv]; exact hnum.mul_const _
    have hden_k : Complex.sqrt 2 * α ^ k ≠ 0 := mul_ne_zero h2ne (pow_ne_zero k hα_ne)
    have hpdf₀ : ∀ z : Fin 2 → ℂ,
        (TauCeti.partialDeriv 0)^[k] f₀ z = (TauCeti.partialDeriv 0)^[k] f z := by
      intro z
      have hf₀_sum : f₀ =
          (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ)) +
          (fun u ↦ (trinomialA2 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (-(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ))) := by
        ext u; dsimp only [f₀, Pi.add_apply]; ring
      have hL_neg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
          -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ)) := hL_diff.neg
      rw [hf₀_sum,
        TauCeti.iterate_partialDeriv_add (hL_diff.cexp.const_mul _)
          (hL_neg_diff.cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_affine_finTwo α β γ Φ₁₀ k z,
        iterate_partialDeriv_cexp_neg_affine_finTwo α β γ Φ₁₀ k z,
        h1 z, hp₁_form' z, hneg_pow, hk_even.neg_one_pow]
      field_simp [hden_k]
    have hpdg₀ : ∀ z : Fin 2 → ℂ,
        (TauCeti.partialDeriv 0)^[k] g₀ z = (TauCeti.partialDeriv 0)^[k] g z := by
      intro z
      have hg₀_sum : g₀ =
          (fun u ↦ (trinomialA1 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (-(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ - η)))) +
          (fun u ↦ (trinomialA2 w / (Complex.sqrt 2 * α ^ k)) *
            Complex.exp (α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ - η))) := by
        ext u; dsimp only [g₀, Pi.add_apply]
        have h1e : -(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ) + η =
            -(α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ - η)) := by ring
        have h2e : α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + γ - η =
            α * u 0 + β * u 1 + Φ₁₀.eval (u 1) + (γ - η) := by ring
        rw [h1e, h2e]; ring
      have hLγη_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
          α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ - η)) := by
        convert hL_diff.sub_const η using 2 with z; ring
      have hLγη_neg_diff : Differentiable ℂ (fun z : Fin 2 → ℂ ↦
          -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ - η))) := hLγη_diff.neg
      rw [hg₀_sum,
        TauCeti.iterate_partialDeriv_add (hLγη_neg_diff.cexp.const_mul _)
          (hLγη_diff.cexp.const_mul _) 0 k,
        Pi.add_apply, TauCeti.iterate_partialDeriv_const_mul _ 0 k,
        TauCeti.iterate_partialDeriv_const_mul _ 0 k]
      dsimp only
      rw [iterate_partialDeriv_cexp_neg_affine_finTwo α β (γ - η) Φ₁₀ k z,
        iterate_partialDeriv_cexp_affine_finTwo α β (γ - η) Φ₁₀ k z,
        h3 z]
      have hp₂_z : MvPolynomial.eval z p₂ = -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + (γ - η)) := by
        simp only [hp₂_eq, map_add, map_neg, MvPolynomial.eval_C, hp₁_form' z]; ring
      rw [hp₂_z, neg_neg, hneg_pow, hk_even.neg_one_pow]
      field_simp [hden_k]
    have hΦz : ∀ z : Fin 2 → ℂ, Φ₁₀.eval (z 1 + c 1) = Φ₁₀.eval (z 1) := by
      intro z; have := hΦ₁_per (z 1)
      simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C] at this ⊢
      linear_combination this
    have helam_m1 : Complex.exp lam = -1 := by
      rw [hrel_lam, hαk_eq]
      have : Complex.exp η * Complex.exp η = 1 := by rw [← sq, hsqη]
      linear_combination (-2 : ℂ) * this
    have henlam_m1 : Complex.exp (-lam) = -1 := by rw [Complex.exp_neg, helam_m1]; norm_num
    have hshift_f₀ : ∀ z : Fin 2 → ℂ, f₀ (z + c) - f₀ z = f (z + c) - f z := by
      intro z
      have hLz : α * (z 0 + c 0) + β * (z 1 + c 1) + Φ₁₀.eval (z 1 + c 1) + γ =
          (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + lam := by
        rw [hΦz z]; linear_combination hlam_c
      have hp₂_z : MvPolynomial.eval z p₂ = -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η := by
        simp only [hp₂_eq, map_add, map_neg, MvPolynomial.eval_C, hp₁_form' z]
      rw [h4 z, hp₂_z]
      dsimp only [f₀]
      simp only [Pi.add_apply, hLz]
      rw [Complex.exp_add _ lam,
        show -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ + lam) =
          -(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + -lam by ring,
        Complex.exp_add _ (-lam), helam_m1, henlam_m1, hαk_eq]
      have he1 : Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η) =
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ)) * Complex.exp η :=
        Complex.exp_add _ _
      have he2 : Complex.exp (-(-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η)) =
          Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) * Complex.exp (-η) := by
        rw [show -(-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η) =
          (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + -η by ring, Complex.exp_add]
      rw [he1, he2, heη_inv]
      have hden2 : Complex.sqrt 2 * (-2 * Complex.exp η) ≠ 0 := by rw [← hαk_eq]; exact hden_k
      field_simp [hden2]; rw [hsqη]; ring
    have hshift_g₀ : ∀ z : Fin 2 → ℂ, g₀ (z + c) - g₀ z = g (z + c) - g z := by
      intro z
      have hLz1 : -(α * (z 0 + c 0) + β * (z 1 + c 1) + Φ₁₀.eval (z 1 + c 1) + γ) + η =
          (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η) + (-lam) := by
        rw [hΦz z]; linear_combination -hlam_c
      have hLz2 : α * (z 0 + c 0) + β * (z 1 + c 1) + Φ₁₀.eval (z 1 + c 1) + γ - η =
          (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ - η) + lam := by
        rw [hΦz z]; linear_combination hlam_c
      rw [h2 z, hp₁_form' z]
      dsimp only [g₀]
      simp only [Pi.add_apply, hLz1, hLz2]
      rw [Complex.exp_add _ (-lam), Complex.exp_add _ lam, helam_m1, henlam_m1, hαk_eq]
      have he1 : Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) + η) =
          Complex.exp (-(α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ)) * Complex.exp η :=
        Complex.exp_add _ _
      have he2 : Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ - η) =
          Complex.exp (α * z 0 + β * z 1 + Φ₁₀.eval (z 1) + γ) * Complex.exp (-η) := by
        rw [sub_eq_add_neg, Complex.exp_add]
      rw [he1, he2, heη_inv]
      have hden2 : Complex.sqrt 2 * (-2 * Complex.exp η) ≠ 0 := by rw [← hαk_eq]; exact hden_k
      field_simp [hden2]; ring
    right
    refine ⟨hk_even, α, β, γ, η, Φ₁₀, P_f, P_g, hα_ne, fun z₂ ↦ hΦz ![0, z₂], ?_,
      hf_diff.sub hf₀_diff, hg_diff.sub hg₀_diff, ?_, ?_, ?_, ?_, ?_, hexp_2η, hαk_eq,
      fun z ↦ by simp [P_f, f₀], fun z ↦ by simp [P_g, g₀]⟩
    · intro hc1
      have hc := hΦ₁_lin hc1
      have hΦ0_eq : Φ₁₀ = 0 := by
        apply Polynomial.funext; intro w₂
        simp only [Φ₁₀, γ, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_zero, hc w₂,
          sub_self]
      simp [hΦ0_eq]
    · intro z; rw [iterate_partialDeriv0_sub hf_diff hf₀_diff k z, hpdf₀ z, sub_self]
    · intro z; rw [iterate_partialDeriv0_sub hg_diff hg₀_diff k z, hpdg₀ z, sub_self]
    · intro z; dsimp only [P_f]; linear_combination -(hshift_f₀ z)
    · intro z; dsimp only [P_g]; linear_combination -(hshift_g₀ z)
    · rw [hlam_c, heη_inv]; exact hrel_lam
  · -- Subcases 3 & 4: `p₂ - p₁c = C η` or `p₂ + p₁c = C η`; here index `2` (`p₁`) is isolated
    exfalso
    rcases hex_match with h1' | h2' | ⟨η, hp₂_p₁c⟩ | ⟨η, hp₂_add_p₁c⟩
    · exact hsub_not h1'
    · exact hadd_case h2'
    · have hiso2 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 2 →
          ∀ a : ℂ, expn1 j - expn1 2 ≠ MvPolynomial.C a := by
        intro j _ hj a ha
        fin_cases j
        · have ha' : p₁c - p₁ = MvPolynomial.C a := ha
          apply hsub_not ⟨a + η, ?_⟩
          calc p₂ - p₁ = (p₂ - p₁c) + (p₁c - p₁) := by ring
            _ = MvPolynomial.C η + MvPolynomial.C a := by rw [hp₂_p₁c, ha']
            _ = MvPolynomial.C (a + η) := by simp; ring
        · have ha' : -p₁c - p₁ = MvPolynomial.C a := ha
          apply hp₁_add_nc (-a)
          calc p₁c + p₁ = -(-p₁c - p₁) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
        · exact hj rfl
        · exact hnc_two p₁ hp₁_nc a ha
        · exact hsub_not ⟨a, ha⟩
        · have ha' : -p₂ - p₁ = MvPolynomial.C a := ha
          apply hp₁_add_nc (-η - a)
          calc p₁c + p₁ = -(-p₂ - p₁) - (p₂ - p₁c) := by ring
            _ = -MvPolynomial.C a - MvPolynomial.C η := by rw [ha', hp₂_p₁c]
            _ = MvPolynomial.C (-η - a) := by simp; ring
      have hc2 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
        Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 2) hiso2
      have h00 := congrArg (MvPolynomial.eval 0) hc2
      simp only [coeff1, Matrix.cons_val, MvPolynomial.eval_C, map_zero, neg_eq_zero] at h00
      exact hA1 h00
    · have hiso2 : ∀ j ∈ (Finset.univ : Finset (Fin 6)), j ≠ 2 →
          ∀ a : ℂ, expn1 j - expn1 2 ≠ MvPolynomial.C a := by
        intro j _ hj a ha
        fin_cases j
        · have ha' : p₁c - p₁ = MvPolynomial.C a := ha
          apply hadd_case ⟨η - a, ?_⟩
          calc p₂ + p₁ = (p₂ + p₁c) - (p₁c - p₁) := by ring
            _ = MvPolynomial.C η - MvPolynomial.C a := by rw [hp₂_add_p₁c, ha']
            _ = MvPolynomial.C (η - a) := by simp
        · have ha' : -p₁c - p₁ = MvPolynomial.C a := ha
          apply hp₁_add_nc (-a)
          calc p₁c + p₁ = -(-p₁c - p₁) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
        · exact hj rfl
        · exact hnc_two p₁ hp₁_nc a ha
        · exact hsub_not ⟨a, ha⟩
        · have ha' : -p₂ - p₁ = MvPolynomial.C a := ha
          apply hadd_case ⟨-a, ?_⟩
          calc p₂ + p₁ = -(-p₂ - p₁) := by ring
            _ = -MvPolynomial.C a := by rw [ha']
            _ = MvPolynomial.C (-a) := by simp
      have hc2 := MvPolynomial.coeff_eq_zero_of_sum_mul_cexp_eq_zero_of_isolated
        Finset.univ coeff1 expn1 hsum1 (Finset.mem_univ 2) hiso2
      have h00 := congrArg (MvPolynomial.eval 0) hc2
      simp only [coeff1, Matrix.cons_val, MvPolynomial.eval_C, map_zero, neg_eq_zero] at h00
      exact hA1 h00


end Papers.arxiv_2311_00011
