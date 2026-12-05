module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. G. Kupriyanov, M. A. Kurkov, P. Vitale,
   "Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics", arXiv:2304.04857 (v2),
   https://arxiv.org/abs/2304.04857, DOI: https://doi.org/10.1007/JHEP11(2023)200. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04857.PreFieldStrength

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of the Covariant-Derivative Commutator Identities

This module proves Eqs. (2.5) and (2.6) (lines 320–329) of V. G. Kupriyanov,
M. A. Kurkov, and P. Vitale, *Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics*
(`arXiv:2304.04857v2`) directly from the master equations (1.12), pointwise
invertibility $\rho^{-1}\rho = \mathbb{1}$, differentiability of $(\gamma, \rho)$, and $C^2$
regularity of $A$ and $\psi$, and applies them unconditionally to `universalDomain sc`.

## Main declarations

* `Papers.«arxiv-2304.04857».generalCovDerivCommutatorIdentityAt_of_masterEquations`,
  `Papers.«arxiv-2304.04857».generalCovDerivCommutatorIdentityOn_of_masterEquations`, and
  `Papers.«arxiv-2304.04857».generalCovDerivCommutatorIdentity_of_masterEquations`: Pointwise,
  domain-restricted, and global proofs of Eq. (2.5) directly from master equations.
* `Papers.«arxiv-2304.04857».covDerivCommutatorIdentityAt_of_masterEquations`,
  `Papers.«arxiv-2304.04857».covDerivCommutatorIdentityOn_of_masterEquations`, and
  `Papers.«arxiv-2304.04857».covDerivCommutatorIdentity_of_masterEquations`: Proofs of Eq.
  (2.6) via master equations and Proposition 2.1.
* `Papers.«arxiv-2304.04857».covDerivCommutatorIdentityOn_universal`: Unconditional proof of
  Eq. (2.6) on `universalDomain sc`.

## Source correspondence

* Section 2, Eqs. (2.5)–(2.6) (lines 320–329): all main theorems.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section CovDerivCommutatorProofs

variable {d : ℕ}

private lemma sum_comm_23_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma preCovDeriv_commutator_sub_bracket (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiffAt ℝ 2 ψ x) (m n : Fin d) :
    preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x -
      preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x -
      liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x =
    (∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
      (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
        γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
        partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
    (∑ r : Fin d, ∑ j : Fin d,
      (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
        partialDeriv j (fun A' ↦ γ A' r m) (A x) *
          liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) * partialDeriv r ψ x) +
    (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
      (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
        γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) * partialDeriv q ψ x) -
    (∑ l : Fin d, ∑ j : Fin d,
      (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
        partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
        liePoissonBracket sc (fun y ↦ A y j) ψ x) := by
  have expand_one :
      ∀ a' b' : Fin d,
        preCovDeriv sc γ A a' (preCovDeriv sc γ A b' ψ) x =
          (∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
            γ (A x) l a' * partialDeriv j (fun A' ↦ γ A' r b') (A x) *
              partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
          (∑ l : Fin d, ∑ r : Fin d,
            γ (A x) l a' * γ (A x) r b' * partialDeriv l (partialDeriv r ψ) x) +
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) l a' * sc.f p q l * partialDeriv p (fun y ↦ A y b') x * partialDeriv q ψ x) +
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) l a' * liePoissonBivector sc x p q *
              partialDeriv l (partialDeriv p (fun y ↦ A y b')) x * partialDeriv q ψ x) +
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) l a' * liePoissonBivector sc x p q *
              partialDeriv p (fun y ↦ A y b') x * partialDeriv l (partialDeriv q ψ) x) +
          (∑ r : Fin d, ∑ j : Fin d,
            partialDeriv j (fun A' ↦ γ A' r b') (A x) *
              liePoissonBracket sc (fun y ↦ A y a') (fun y ↦ A y j) x * partialDeriv r ψ x) +
          (∑ r : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) r b' * liePoissonBivector sc x p q *
              partialDeriv p (fun y ↦ A y a') x * partialDeriv q (partialDeriv r ψ) x) +
          liePoissonBracket sc (fun y ↦ A y a') (liePoissonBracket sc (fun y ↦ A y b') ψ) x := by
    intro a' b'
    rw [preCovDeriv_def]
    simp_rw [partialDeriv_preCovDeriv sc γ A x hγ hA hψ b']
    rw [liePoissonBracket_preCovDeriv sc γ A x hγ hA hψ a' b']
    have hpd_sum :
        (∑ l : Fin d, γ (A x) l a' *
          ((∑ r : Fin d, ∑ j : Fin d,
              partialDeriv j (fun A' ↦ γ A' r b') (A x) *
                partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
            (∑ r : Fin d, γ (A x) r b' * partialDeriv l (partialDeriv r ψ) x) +
            (∑ p : Fin d, ∑ q : Fin d,
              sc.f p q l * partialDeriv p (fun y ↦ A y b') x * partialDeriv q ψ x) +
            (∑ p : Fin d, ∑ q : Fin d,
              liePoissonBivector sc x p q *
                (partialDeriv l (partialDeriv p (fun y ↦ A y b')) x * partialDeriv q ψ x +
                  partialDeriv p (fun y ↦ A y b') x * partialDeriv l (partialDeriv q ψ) x)))) =
        (∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
          γ (A x) l a' * partialDeriv j (fun A' ↦ γ A' r b') (A x) *
            partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
        (∑ l : Fin d, ∑ r : Fin d,
          γ (A x) l a' * γ (A x) r b' * partialDeriv l (partialDeriv r ψ) x) +
        (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          γ (A x) l a' * sc.f p q l * partialDeriv p (fun y ↦ A y b') x * partialDeriv q ψ x) +
        (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          γ (A x) l a' * liePoissonBivector sc x p q *
            partialDeriv l (partialDeriv p (fun y ↦ A y b')) x * partialDeriv q ψ x) +
        (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          γ (A x) l a' * liePoissonBivector sc x p q *
            partialDeriv p (fun y ↦ A y b') x * partialDeriv l (partialDeriv q ψ) x) := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have ha1 :
          (∑ l : Fin d, γ (A x) l a' * ∑ r : Fin d, ∑ j : Fin d,
            partialDeriv j (fun A' ↦ γ A' r b') (A x) *
              partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) =
          ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
            γ (A x) l a' * partialDeriv j (fun A' ↦ γ A' r b') (A x) *
              partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun j _ ↦ by ring
      have ha2 :
          (∑ l : Fin d, γ (A x) l a' *
            ∑ r : Fin d, γ (A x) r b' * partialDeriv l (partialDeriv r ψ) x) =
          ∑ l : Fin d, ∑ r : Fin d,
            γ (A x) l a' * γ (A x) r b' * partialDeriv l (partialDeriv r ψ) x := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
      have ha3 :
          (∑ l : Fin d, γ (A x) l a' * ∑ p : Fin d, ∑ q : Fin d,
            sc.f p q l * partialDeriv p (fun y ↦ A y b') x * partialDeriv q ψ x) =
          ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) l a' * sc.f p q l * partialDeriv p (fun y ↦ A y b') x * partialDeriv q ψ x := by
        simp_rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
          Finset.sum_congr rfl fun q _ ↦ by ring
      have ha4 :
          (∑ l : Fin d, γ (A x) l a' *
            ((∑ p : Fin d, ∑ q : Fin d,
                liePoissonBivector sc x p q *
                  (partialDeriv l (partialDeriv p (fun y ↦ A y b')) x * partialDeriv q ψ x)) +
              (∑ p : Fin d, ∑ q : Fin d,
                liePoissonBivector sc x p q *
                  (partialDeriv p (fun y ↦ A y b') x * partialDeriv l (partialDeriv q ψ) x)))) =
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) l a' * liePoissonBivector sc x p q *
              partialDeriv l (partialDeriv p (fun y ↦ A y b')) x * partialDeriv q ψ x) +
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            γ (A x) l a' * liePoissonBivector sc x p q *
              partialDeriv p (fun y ↦ A y b') x * partialDeriv l (partialDeriv q ψ) x) := by
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun p _ ↦
          Finset.sum_congr rfl fun q _ ↦ by ring
      rw [ha1, ha2, ha3, ha4]
      ring
    rw [hpd_sum]
    ring
  rw [expand_one m n, expand_one n m, liePoissonBracket_preFieldStrength_left sc γ A x hγ hA ψ m n]
  have hjac :
      liePoissonBracket sc (fun y ↦ A y m) (liePoissonBracket sc (fun y ↦ A y n) ψ) x -
        liePoissonBracket sc (fun y ↦ A y n) (liePoissonBracket sc (fun y ↦ A y m) ψ) x -
        liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) ψ x = 0 := by
    have hj := liePoissonBracket_jacobiAt sc (hA m) (hA n) hψ
    have hs1 :
        liePoissonBracket sc (fun y ↦ A y n) (liePoissonBracket sc ψ (fun y ↦ A y m)) x =
          -liePoissonBracket sc (fun y ↦ A y n) (liePoissonBracket sc (fun y ↦ A y m) ψ) x := by
      have hneg :
          liePoissonBracket sc ψ (fun y ↦ A y m) =
            fun y ↦ -liePoissonBracket sc (fun z ↦ A z m) ψ y := by
        ext y; exact liePoissonBracket_skew sc ψ (fun z ↦ A z m) y
      rw [hneg, liePoissonBracket_neg_right]
    have hs2 :
        liePoissonBracket sc ψ (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) x =
          -liePoissonBracket sc (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) ψ x :=
      liePoissonBracket_skew sc ψ (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) x
    linarith
  have hd2psi :
      (∑ l : Fin d, ∑ r : Fin d,
        γ (A x) l m * γ (A x) r n * partialDeriv l (partialDeriv r ψ) x) -
      (∑ l : Fin d, ∑ r : Fin d,
        γ (A x) l n * γ (A x) r m * partialDeriv l (partialDeriv r ψ) x) = 0 := by
    nth_rw 2 [Finset.sum_comm]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Dynamics.partialDeriv_comm hψ l r]
    ring
  have hcross :
      ∀ a' b' : Fin d,
        (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          γ (A x) l a' * liePoissonBivector sc x p q *
            partialDeriv p (fun y ↦ A y b') x * partialDeriv l (partialDeriv q ψ) x) =
        (∑ r : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          γ (A x) r a' * liePoissonBivector sc x p q *
            partialDeriv p (fun y ↦ A y b') x * partialDeriv q (partialDeriv r ψ) x) := by
    intro a' b'
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun p _ ↦
      Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Dynamics.partialDeriv_comm hψ r q]
  rw [hcross m n, hcross n m]
  have hA1 :
      (∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
        γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) -
      (∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
        γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x) *
          partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) =
      ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
        (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
          γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
          partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x := by
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have hA2 :
      (∑ r : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' r n) (A x) *
          liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x * partialDeriv r ψ x) -
      (∑ r : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' r m) (A x) *
          liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x * partialDeriv r ψ x) =
      ∑ r : Fin d, ∑ j : Fin d,
        (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
            liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
          partialDeriv j (fun A' ↦ γ A' r m) (A x) *
            liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) * partialDeriv r ψ x := by
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have hA3 :
      (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x * partialDeriv q ψ x) -
      (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x * partialDeriv q ψ x) =
      ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
        (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
          γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) * partialDeriv q ψ x := by
    simp only [← Finset.sum_sub_distrib, sub_mul]
  have hA4 :
      (∑ l : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' l m) (A x) *
          liePoissonBracket sc (fun y ↦ A y j) ψ x * partialDeriv l (fun y ↦ A y n) x) -
      (∑ l : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' l n) (A x) *
          liePoissonBracket sc (fun y ↦ A y j) ψ x * partialDeriv l (fun y ↦ A y m) x) =
      ∑ l : Fin d, ∑ j : Fin d,
        (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
          partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
          liePoissonBracket sc (fun y ↦ A y j) ψ x := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

private lemma commutator_lhs_expand (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ContDiffAt ℝ 2 ψ x) (a b : Fin d) :
    covDerivCommutator sc γ ρ A a b ψ x =
      (∑ n : Fin d,
        (covDeriv sc γ ρ A a (fun y ↦ ρ (A y) n b) x -
          covDeriv sc γ ρ A b (fun y ↦ ρ (A y) n a) x) *
          preCovDeriv sc γ A n ψ x) +
      (∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * ρ (A x) n b *
          (preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x -
            preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x)) := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hρA : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) r s) x :=
    fun r s ↦ (hρ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hD_diff : ∀ n : Fin d, DifferentiableAt ℝ (preCovDeriv sc γ A n ψ) x :=
    fun n ↦ differentiableAt_preCovDeriv sc γ A x hγ hA hψ n
  have hDD :
      ∀ u v : Fin d,
        covDeriv sc γ ρ A u (covDeriv sc γ ρ A v ψ) x =
          (∑ n : Fin d,
            covDeriv sc γ ρ A u (fun y ↦ ρ (A y) n v) x * preCovDeriv sc γ A n ψ x) +
          (∑ m : Fin d, ∑ n : Fin d,
            ρ (A x) m u * ρ (A x) n v * preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x) := by
    intro u v
    have hfn :
        covDeriv sc γ ρ A v ψ =
          fun y ↦ ∑ n : Fin d, ρ (A y) n v * preCovDeriv sc γ A n ψ y := by
      ext y; exact covDeriv_eq_sum_preCovDeriv sc γ ρ A v ψ y
    rw [hfn, covDeriv_sum Finset.univ sc γ ρ A u _ x
      (fun n _ ↦ (hρA n v).fun_mul (hD_diff n))]
    have hsec :
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m u * ρ (A x) n v * preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x) =
        ∑ n : Fin d, ρ (A x) n v * covDeriv sc γ ρ A u (preCovDeriv sc γ A n ψ) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [covDeriv_eq_sum_preCovDeriv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [covDeriv_mul sc γ ρ A u (hρA n v) (hD_diff n)]
  rw [covDerivCommutator_def, hDD a b, hDD b a]
  have hswap :
      (∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m b * ρ (A x) n a * preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x) =
      ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * ρ (A x) n b * preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hswap]
  have hlin1 :
      (∑ n : Fin d, covDeriv sc γ ρ A a (fun y ↦ ρ (A y) n b) x * preCovDeriv sc γ A n ψ x) -
        (∑ n : Fin d,
          covDeriv sc γ ρ A b (fun y ↦ ρ (A y) n a) x * preCovDeriv sc γ A n ψ x) =
        ∑ n : Fin d,
          (covDeriv sc γ ρ A a (fun y ↦ ρ (A y) n b) x -
            covDeriv sc γ ρ A b (fun y ↦ ρ (A y) n a) x) *
            preCovDeriv sc γ A n ψ x := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hlin2 :
      (∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * ρ (A x) n b * preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x) -
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b * preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x) =
        ∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            (preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x -
              preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  linarith

private lemma liePoissonBracket_covFieldStrength_expand (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (a b : Fin d) :
    liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x =
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        (ρ (A x) m a * partialDeriv n (fun A' ↦ ρ A' j b) (A x) -
          ρ (A x) m b * partialDeriv n (fun A' ↦ ρ A' j a) (A x)) *
          preFieldStrength sc γ A x m j * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
      (∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * ρ (A x) n b *
          liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x) := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hρA : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) r s) x :=
    fun r s ↦ (hρ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hPre_diff : ∀ m n : Fin d, DifferentiableAt ℝ (fun y ↦ preFieldStrength sc γ A y m n) x :=
    fun m n ↦ differentiableAt_preFieldStrength sc γ A x hγ hA m n
  have hFpb :
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x =
        (∑ m : Fin d, ∑ n : Fin d,
          (liePoissonBracket sc (fun y ↦ ρ (A y) m a) ψ x * ρ (A x) n b +
            ρ (A x) m a * liePoissonBracket sc (fun y ↦ ρ (A y) n b) ψ x) *
            preFieldStrength sc γ A x m n) +
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x) := by
    have hfn :
        (fun y ↦ covFieldStrength sc γ ρ A y a b) =
          fun y ↦ ∑ m : Fin d, ∑ n : Fin d,
            ρ (A y) m a * ρ (A y) n b * preFieldStrength sc γ A y m n := by
      ext y; exact covFieldStrength_eq_sum_preFieldStrength sc γ ρ A y a b
    rw [hfn, liePoissonBracket_finset_sum_left Finset.univ sc _ ψ
      (fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        ((hρA m a).fun_mul (hρA n b)).fun_mul (hPre_diff m n)), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [liePoissonBracket_finset_sum_left Finset.univ sc _ ψ
      (fun n _ ↦ ((hρA m a).fun_mul (hρA n b)).fun_mul (hPre_diff m n)),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [liePoissonBracket_mul_left sc ψ ((hρA m a).fun_mul (hρA n b)) (hPre_diff m n),
      liePoissonBracket_mul_left sc ψ (hρA m a) (hρA n b)]
  have hcomp :
      ∀ u v : Fin d,
        liePoissonBracket sc (fun y ↦ ρ (A y) u v) ψ x =
          ∑ n : Fin d, partialDeriv n (fun A' ↦ ρ A' u v) (A x) *
            liePoissonBracket sc (fun y ↦ A y n) ψ x :=
    fun u v ↦ liePoissonBracket_comp_left sc (fun A' ↦ ρ A' u v) A ψ x (hρ u v) hA_diff
  have hs1 :
      (∑ m : Fin d, ∑ n : Fin d,
        liePoissonBracket sc (fun y ↦ ρ (A y) m a) ψ x * ρ (A x) n b *
          preFieldStrength sc γ A x m n) =
      -(∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * partialDeriv n (fun A' ↦ ρ A' j a) (A x) *
          preFieldStrength sc γ A x m j * liePoissonBracket sc (fun y ↦ A y n) ψ x) := by
    simp_rw [hcomp]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [preFieldStrength_skew sc γ A x j m, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hs2 :
      (∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * liePoissonBracket sc (fun y ↦ ρ (A y) n b) ψ x *
          preFieldStrength sc γ A x m n) =
      ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * partialDeriv n (fun A' ↦ ρ A' j b) (A x) *
          preFieldStrength sc γ A x m j * liePoissonBracket sc (fun y ↦ A y n) ψ x := by
    simp_rw [hcomp]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hFpb]
  congr 1
  simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hs1, hs2, neg_add_eq_sub, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ by ring

private lemma commutator_diff_D1_B (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x) (u v : Fin d) :
    (∑ n : Fin d, covDeriv sc γ ρ A u (fun y ↦ ρ (A y) n v) x * preCovDeriv sc γ A n ψ x) -
      (∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x u d' * bianchiTensorB ρ ρInv (A x) v d' e *
          covDeriv sc γ ρ A e ψ x) =
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m u * preFieldStrength sc γ A x m j *
        partialDeriv n (fun A' ↦ ρ A' j v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
    (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
        partialDeriv j (fun A' ↦ ρ A' n v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m u *
        ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
          liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) *
        partialDeriv n (fun A' ↦ ρ A' j v) (A x) *
        (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) +
    (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
        (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
          partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
        (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
  have hBsum :
      (∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x u d' * bianchiTensorB ρ ρInv (A x) v d' e *
          covDeriv sc γ ρ A e ψ x) =
      ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m u * preFieldStrength sc γ A x m j *
          (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
            partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
          preCovDeriv sc γ A n ψ x := by
    simp_rw [covFieldStrength_eq_sum_preFieldStrength sc γ ρ A x u, covDeriv_eq_sum_preCovDeriv]
    have hexp :
        (∑ d' : Fin d, ∑ e : Fin d,
          (∑ m : Fin d, ∑ j : Fin d,
            ρ (A x) m u * ρ (A x) j d' * preFieldStrength sc γ A x m j) *
            bianchiTensorB ρ ρInv (A x) v d' e *
            (∑ n : Fin d, ρ (A x) n e * preCovDeriv sc γ A n ψ x)) =
        ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m u * preFieldStrength sc γ A x m j *
            (∑ d' : Fin d, ∑ e : Fin d,
              bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) n e) *
            preCovDeriv sc γ A n ψ x := by
      have hrhs :
          ∀ m j n : Fin d,
            ρ (A x) m u * preFieldStrength sc γ A x m j *
                (∑ d' : Fin d, ∑ e : Fin d,
                  bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) n e) *
                preCovDeriv sc γ A n ψ x =
              ∑ d' : Fin d, ∑ e : Fin d,
                ρ (A x) m u * preFieldStrength sc γ A x m j *
                  (bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) n e) *
                  preCovDeriv sc γ A n ψ x := by
        intro m j n
        simp only [Finset.mul_sum, Finset.sum_mul]
      have hlhs :
          ∀ d' e : Fin d,
            (∑ m : Fin d, ∑ j : Fin d,
                ρ (A x) m u * ρ (A x) j d' * preFieldStrength sc γ A x m j) *
              bianchiTensorB ρ ρInv (A x) v d' e *
              (∑ n : Fin d, ρ (A x) n e * preCovDeriv sc γ A n ψ x) =
            ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
              ρ (A x) m u * preFieldStrength sc γ A x m j *
                (bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) n e) *
                preCovDeriv sc γ A n ψ x := by
        intro d' e
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      simp_rw [hrhs, hlhs]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
    rw [hexp]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ ?_
    rw [bianchiTensorB_contract_rho ρ ρInv (A x) h_inv v j n]
  have hDrho_expand :
      (∑ n : Fin d, covDeriv sc γ ρ A u (fun y ↦ ρ (A y) n v) x * preCovDeriv sc γ A n ψ x) =
      ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m u * preCovDeriv sc γ A m (fun y ↦ A y j) x *
          partialDeriv j (fun A' ↦ ρ A' n v) (A x) * preCovDeriv sc γ A n ψ x := by
    have heq :
        ∀ n : Fin d,
          covDeriv sc γ ρ A u (fun y ↦ ρ (A y) n v) x =
            ∑ m : Fin d, ∑ j : Fin d,
              ρ (A x) m u * preCovDeriv sc γ A m (fun y ↦ A y j) x *
                partialDeriv j (fun A' ↦ ρ A' n v) (A x) := by
      intro n
      rw [covDeriv_eq_sum_preCovDeriv]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [preCovDeriv_comp_field sc γ A x (fun A' ↦ ρ A' n v) (hρ n v) hA m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [heq, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hDrho_expand, hBsum, ← Finset.sum_sub_distrib]
  have hsplit_inner :
      ∀ m j n : Fin d,
        ρ (A x) m u * preCovDeriv sc γ A m (fun y ↦ A y j) x *
            partialDeriv j (fun A' ↦ ρ A' n v) (A x) * preCovDeriv sc γ A n ψ x -
          ρ (A x) m u * preFieldStrength sc γ A x m j *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) * preCovDeriv sc γ A n ψ x =
        ρ (A x) m u * preFieldStrength sc γ A x m j *
            partialDeriv n (fun A' ↦ ρ A' j v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x +
          (∑ l : Fin d, ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
            partialDeriv j (fun A' ↦ ρ A' n v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
          ρ (A x) m u *
            ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
              liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) *
            partialDeriv n (fun A' ↦ ρ A' j v) (A x) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x) +
          (∑ l : Fin d, ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
    intro m j n
    have hAux :
        preCovDeriv sc γ A m (fun y ↦ A y j) x =
          (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
            liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x :=
      preCovDeriv_def sc γ A m (fun y ↦ A y j) x
    have hPre :
        preFieldStrength sc γ A x m j =
          ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
            liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) -
            (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y m) x) := by
      simp only [preFieldStrength_def]; ring
    have hOp : preCovDeriv sc γ A n ψ x =
        (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x) +
          liePoissonBracket sc (fun y ↦ A y n) ψ x :=
      preCovDeriv_def sc γ A n ψ x
    have ht2 :
        (∑ l : Fin d, ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          partialDeriv j (fun A' ↦ ρ A' n v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) =
        ρ (A x) m u * (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y m) x) *
          (partialDeriv j (fun A' ↦ ρ A' n v) (A x) *
            liePoissonBracket sc (fun y ↦ A y n) ψ x) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have ht4 :
        (∑ l : Fin d, ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
            partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) =
        ρ (A x) m u * (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y m) x) *
          ((partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
            partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hOp, hAux, hPre, ht2, ht4]
    ring
  have hsum1 :
      (∑ m : Fin d, ∑ j : Fin d,
        ((∑ n : Fin d, ρ (A x) m u * preCovDeriv sc γ A m (fun y ↦ A y j) x *
            partialDeriv j (fun A' ↦ ρ A' n v) (A x) * preCovDeriv sc γ A n ψ x) -
          (∑ n : Fin d, ρ (A x) m u * preFieldStrength sc γ A x m j *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) * preCovDeriv sc γ A n ψ x))) =
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m u * preFieldStrength sc γ A x m j *
          partialDeriv n (fun A' ↦ ρ A' j v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
      (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          partialDeriv j (fun A' ↦ ρ A' n v) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m u *
          ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
            liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) *
          partialDeriv n (fun A' ↦ ρ A' j v) (A x) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) +
      (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
            partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
    simp_rw [← Finset.sum_sub_distrib, hsplit_inner, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
        exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      exact Finset.sum_comm
  have hgoal :
      (∑ m : Fin d,
        ((∑ j : Fin d, ∑ n : Fin d, ρ (A x) m u * preCovDeriv sc γ A m (fun y ↦ A y j) x *
            partialDeriv j (fun A' ↦ ρ A' n v) (A x) * preCovDeriv sc γ A n ψ x) -
          (∑ j : Fin d, ∑ n : Fin d, ρ (A x) m u * preFieldStrength sc γ A x m j *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) * preCovDeriv sc γ A n ψ x))) =
      ∑ m : Fin d, ∑ j : Fin d,
        ((∑ n : Fin d, ρ (A x) m u * preCovDeriv sc γ A m (fun y ↦ A y j) x *
            partialDeriv j (fun A' ↦ ρ A' n v) (A x) * preCovDeriv sc γ A n ψ x) -
          (∑ n : Fin d, ρ (A x) m u * preFieldStrength sc γ A x m j *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) * preCovDeriv sc γ A n ψ x)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
  rw [hgoal, hsum1]

private lemma commutator_bracket_psi_cancel (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hAx : A x ∈ U) (h2 : SecondMasterEquationOn U γ ρ) (a b : Fin d) :
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m a * preFieldStrength sc γ A x m j *
        partialDeriv n (fun A' ↦ ρ A' j b) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) -
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m b * preFieldStrength sc γ A x m j *
        partialDeriv n (fun A' ↦ ρ A' j a) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) +
    ((∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          partialDeriv j (fun A' ↦ ρ A' n b) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) -
      (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          partialDeriv j (fun A' ↦ ρ A' n a) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x)) -
    (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
      ∑ l : Fin d, ∑ j : Fin d,
        (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
          partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
          liePoissonBracket sc (fun y ↦ A y j) ψ x) -
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      (ρ (A x) m a * partialDeriv n (fun A' ↦ ρ A' j b) (A x) -
        ρ (A x) m b * partialDeriv n (fun A' ↦ ρ A' j a) (A x)) *
        preFieldStrength sc γ A x m j * liePoissonBracket sc (fun y ↦ A y n) ψ x) = 0 := by
  have hSecond :
      ∀ u r j : Fin d,
        ∑ m : Fin d, ρ (A x) m u * partialDeriv j (fun A' ↦ γ A' r m) (A x) =
          -∑ p : Fin d, γ (A x) r p * partialDeriv p (fun A' ↦ ρ A' j u) (A x) := by
    intro u r j
    rw [secondMasterEquationOn_iff] at h2
    have h := h2 (A x) hAx u j r
    have hadd :
        (∑ p : Fin d, γ (A x) r p * partialDeriv p (fun A' ↦ ρ A' j u) (A x)) +
          (∑ m : Fin d, ρ (A x) m u * partialDeriv j (fun A' ↦ γ A' r m) (A x)) = 0 := by
      simpa only [Finset.sum_add_distrib] using h
    linarith
  have hpre_cancel :
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * preFieldStrength sc γ A x m j *
          partialDeriv n (fun A' ↦ ρ A' j b) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) -
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * preFieldStrength sc γ A x m j *
          partialDeriv n (fun A' ↦ ρ A' j a) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) =
      ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        (ρ (A x) m a * partialDeriv n (fun A' ↦ ρ A' j b) (A x) -
          ρ (A x) m b * partialDeriv n (fun A' ↦ ρ A' j a) (A x)) *
          preFieldStrength sc γ A x m j * liePoissonBracket sc (fun y ↦ A y n) ψ x := by
    simp only [← Finset.sum_sub_distrib, sub_mul]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ by ring
  have hA4_apply :
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ j : Fin d,
          (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
            partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
            liePoissonBracket sc (fun y ↦ A y j) ψ x) =
      (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          partialDeriv j (fun A' ↦ ρ A' n b) (A x) * liePoissonBracket sc (fun y ↦ A y n) ψ x) -
      (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          partialDeriv j (fun A' ↦ ρ A' n a) (A x) *
          liePoissonBracket sc (fun y ↦ A y n) ψ x) := by
    have hperm :
        (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
          ∑ l : Fin d, ∑ j : Fin d,
            (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
              partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
              liePoissonBracket sc (fun y ↦ A y j) ψ x) =
        ∑ l : Fin d, ∑ j : Fin d,
          ((∑ n : Fin d, ρ (A x) n b * partialDeriv l (fun y ↦ A y n) x *
              (∑ m : Fin d, ρ (A x) m a * partialDeriv j (fun A' ↦ γ A' l m) (A x)) *
              liePoissonBracket sc (fun y ↦ A y j) ψ x) -
            (∑ m : Fin d, ρ (A x) m a * partialDeriv l (fun y ↦ A y m) x *
              (∑ n : Fin d, ρ (A x) n b * partialDeriv j (fun A' ↦ γ A' l n) (A x)) *
              liePoissonBracket sc (fun y ↦ A y j) ψ x)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hperm]
    simp only [hSecond a, hSecond b, mul_neg, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 :
        (∑ l : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ p : Fin d,
          ρ (A x) m a * partialDeriv l (fun y ↦ A y m) x *
            (γ (A x) l p * partialDeriv p (fun A' ↦ ρ A' j b) (A x)) *
            liePoissonBracket sc (fun y ↦ A y j) ψ x) =
        ∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m a * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
            partialDeriv j (fun A' ↦ ρ A' n b) (A x) *
            liePoissonBracket sc (fun y ↦ A y n) ψ x := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hs2 :
        (∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d, ∑ p : Fin d,
          ρ (A x) n b * partialDeriv l (fun y ↦ A y n) x *
            (γ (A x) l p * partialDeriv p (fun A' ↦ ρ A' j a) (A x)) *
            liePoissonBracket sc (fun y ↦ A y j) ψ x) =
        ∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m b * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
            partialDeriv j (fun A' ↦ ρ A' n a) (A x) *
            liePoissonBracket sc (fun y ↦ A y n) ψ x := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hs1, hs2]
    ring
  linarith

private lemma commutator_dpsi_cancel (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hAx : A x ∈ U) (h1 : FirstMasterEquationOn sc U γ) (h2 : SecondMasterEquationOn U γ ρ)
    (a b : Fin d) :
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m a * ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
        liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) *
        partialDeriv n (fun A' ↦ ρ A' j b) (A x) *
        (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) -
    (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
      ρ (A x) m b * ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
        liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) *
        partialDeriv n (fun A' ↦ ρ A' j a) (A x) *
        (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) +
    ((∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          (partialDeriv j (fun A' ↦ ρ A' n b) (A x) -
            partialDeriv n (fun A' ↦ ρ A' j b) (A x)) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) -
      (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
          (partialDeriv j (fun A' ↦ ρ A' n a) (A x) -
            partialDeriv n (fun A' ↦ ρ A' j a) (A x)) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x))) +
    ((∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
          (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
            γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
            partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ r : Fin d, ∑ j : Fin d,
          (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
              liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
            partialDeriv j (fun A' ↦ γ A' r m) (A x) *
              liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) * partialDeriv r ψ x) +
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
            γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) *
            partialDeriv q ψ x)) = 0 := by
  have hSecond :
      ∀ u r j : Fin d,
        ∑ m : Fin d, ρ (A x) m u * partialDeriv j (fun A' ↦ γ A' r m) (A x) =
          -∑ p : Fin d, γ (A x) r p * partialDeriv p (fun A' ↦ ρ A' j u) (A x) := by
    intro u r j
    rw [secondMasterEquationOn_iff] at h2
    have h := h2 (A x) hAx u j r
    have hadd :
        (∑ p : Fin d, γ (A x) r p * partialDeriv p (fun A' ↦ ρ A' j u) (A x)) +
          (∑ m : Fin d, ρ (A x) m u * partialDeriv j (fun A' ↦ γ A' r m) (A x)) = 0 := by
      simpa only [Finset.sum_add_distrib] using h
    linarith
  have hA1 :
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
          (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
            γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
            partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) =
      -(∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) *
          partialDeriv n (fun A' ↦ ρ A' j b) (A x) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) +
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) *
          partialDeriv n (fun A' ↦ ρ A' j a) (A x) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
    have hperm :
        (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
          ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
            (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
              γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
              partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) =
        ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
          ((∑ m : Fin d, ρ (A x) m a * γ (A x) l m * partialDeriv l (fun y ↦ A y j) x *
              (∑ n : Fin d, ρ (A x) n b * partialDeriv j (fun A' ↦ γ A' r n) (A x)) *
              partialDeriv r ψ x) -
            (∑ n : Fin d, ρ (A x) n b * γ (A x) l n * partialDeriv l (fun y ↦ A y j) x *
              (∑ m : Fin d, ρ (A x) m a * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
              partialDeriv r ψ x)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hperm]
    simp only [hSecond b, hSecond a, mul_neg, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have hre :
        ∀ u v : Fin d,
          (∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ p : Fin d,
            ρ (A x) m u * γ (A x) l m * partialDeriv l (fun y ↦ A y j) x *
              (γ (A x) r p * partialDeriv p (fun A' ↦ ρ A' j v) (A x)) * partialDeriv r ψ x) =
          ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d, ∑ r : Fin d, ∑ l : Fin d,
            ρ (A x) m u * (γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) *
              partialDeriv n (fun A' ↦ ρ A' j v) (A x) * (γ (A x) r n * partialDeriv r ψ x) := by
      intro u v
      conv_lhs => arg 2; ext l; arg 2; ext r; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hre a b, hre b a]
  have hA2 :
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ r : Fin d, ∑ j : Fin d,
          (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
              liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
            partialDeriv j (fun A' ↦ γ A' r m) (A x) *
              liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) * partialDeriv r ψ x) =
      -(∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m a * liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x *
          partialDeriv n (fun A' ↦ ρ A' j b) (A x) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) +
      (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
        ρ (A x) m b * liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x *
          partialDeriv n (fun A' ↦ ρ A' j a) (A x) *
          (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
    have hperm :
        (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
          ∑ r : Fin d, ∑ j : Fin d,
            (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
                liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
              partialDeriv j (fun A' ↦ γ A' r m) (A x) *
                liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) * partialDeriv r ψ x) =
        ∑ r : Fin d, ∑ j : Fin d,
          ((∑ m : Fin d, ρ (A x) m a * liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x *
              (∑ n : Fin d, ρ (A x) n b * partialDeriv j (fun A' ↦ γ A' r n) (A x)) *
              partialDeriv r ψ x) -
            (∑ n : Fin d, ρ (A x) n b * liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x *
              (∑ m : Fin d, ρ (A x) m a * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
              partialDeriv r ψ x)) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hperm]
    simp only [hSecond b, hSecond a, mul_neg, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add, Finset.sum_mul, Finset.mul_sum, Finset.sum_add_distrib]
    have hre :
        ∀ u v : Fin d,
          (∑ r : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ p : Fin d,
            ρ (A x) m u * liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x *
              (γ (A x) r p * partialDeriv p (fun A' ↦ ρ A' j v) (A x)) * partialDeriv r ψ x) =
          ∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d, ∑ r : Fin d,
            ρ (A x) m u * liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x *
              partialDeriv n (fun A' ↦ ρ A' j v) (A x) * (γ (A x) r n * partialDeriv r ψ x) := by
      intro u v
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring
    rw [hre a b, hre b a]
  have hF_master :
      ∀ u v : Fin d,
        (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) =
        ∑ m : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ n : Fin d, ∑ p : Fin d,
          ρ (A x) m u * partialDeriv l (fun y ↦ A y m) x * partialDeriv r ψ x *
            ρ (A x) n v * γ (A x) p n * sc.f l r p := by
    intro u v
    have hfactor :
        (∑ m : Fin d, ∑ l : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m u * γ (A x) l j * partialDeriv l (fun y ↦ A y m) x *
            (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
              partialDeriv n (fun A' ↦ ρ A' j v) (A x)) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) =
        ∑ m : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          ρ (A x) m u * partialDeriv l (fun y ↦ A y m) x * partialDeriv r ψ x *
            (∑ j : Fin d, ∑ n : Fin d,
              γ (A x) l j * γ (A x) r n *
                (partialDeriv j (fun A' ↦ ρ A' n v) (A x) -
                  partialDeriv n (fun A' ↦ ρ A' j v) (A x))) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    rw [hfactor]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun r _ ↦ ?_
    rw [master_deriv_rho_antisymm_gamma_gamma sc γ ρ (A x) hAx h1 h2 v l r, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ by ring
  have hA3_cancel :
      (∑ m : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ n : Fin d, ∑ p : Fin d,
        ρ (A x) m a * partialDeriv l (fun y ↦ A y m) x * partialDeriv r ψ x *
          ρ (A x) n b * γ (A x) p n * sc.f l r p) -
      (∑ m : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ n : Fin d, ∑ p : Fin d,
        ρ (A x) m b * partialDeriv l (fun y ↦ A y m) x * partialDeriv r ψ x *
          ρ (A x) n a * γ (A x) p n * sc.f l r p) +
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
            γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) *
            partialDeriv q ψ x) = 0 := by
    have hsub12 :
        (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
          ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
              γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) *
              partialDeriv q ψ x) =
        (∑ m : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ n : Fin d, ∑ p : Fin d,
          ρ (A x) m b * partialDeriv l (fun y ↦ A y m) x * partialDeriv r ψ x *
            ρ (A x) n a * γ (A x) p n * sc.f l r p) -
        (∑ m : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ n : Fin d, ∑ p : Fin d,
          ρ (A x) m a * partialDeriv l (fun y ↦ A y m) x * partialDeriv r ψ x *
            ρ (A x) n b * γ (A x) p n * sc.f l r p) := by
      have hmn : ∀ m n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
              (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
                γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) *
                partialDeriv q ψ x) =
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            ρ (A x) m a * ρ (A x) n b *
              (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x *
                partialDeriv q ψ x)) -
          (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
            ρ (A x) m a * ρ (A x) n b *
              (γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x *
                partialDeriv q ψ x)) := by
        intro m n
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      simp_rw [hmn, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m' _ ↦ ?_
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ ↦
          Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun p' _ ↦ by ring
      · refine Finset.sum_congr rfl fun m' _ ↦ ?_
        conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l' _ ↦ ?_
        conv_lhs => arg 2; ext n; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r' _ ↦
          Finset.sum_congr rfl fun n' _ ↦ Finset.sum_congr rfl fun p' _ ↦ by ring
    linarith
  have hpre_split :
      ∀ u v : Fin d,
        (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m u * ((∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) +
            liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x) *
            partialDeriv n (fun A' ↦ ρ A' j v) (A x) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) =
        (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m u * (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun y ↦ A y j) x) *
            partialDeriv n (fun A' ↦ ρ A' j v) (A x) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) +
        (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          ρ (A x) m u * liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x *
            partialDeriv n (fun A' ↦ ρ A' j v) (A x) *
            (∑ r : Fin d, γ (A x) r n * partialDeriv r ψ x)) := by
    intro u v
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun n _ ↦ by ring
  rw [hA1, hA2, hF_master a b, hF_master b a, hpre_split a b, hpre_split b a]
  linarith

/-- Pointwise form of Eq. (2.5) (lines 322–323): if $(\gamma, \rho)$ solves both master
equations (1.12) at $A(x) \in U$, $\rho^{-1}(A(x))\rho(A(x)) = \mathbb{1}$,
$\gamma, \rho$ are differentiable at $A(x)$, and $A, \psi$ are $C^2$ at $x$, then
$[\mathcal{D}_a, \mathcal{D}_b]\psi(x) = \{\mathcal{F}_{ab}, \psi\}(x) +
\mathcal{F}_{ad}\mathcal{B}_b{}^{de}(A(x))\mathcal{D}_e \psi(x) -
\mathcal{F}_{bd}\mathcal{B}_a{}^{de}(A(x))\mathcal{D}_e \psi(x)$. -/
theorem generalCovDerivCommutatorIdentityAt_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ContDiffAt ℝ 2 ψ x) (a b : Fin d) :
    covDerivCommutator sc γ ρ A a b ψ x =
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' *
            bianchiTensorB ρ ρInv (A x) b d' e *
            covDeriv sc γ ρ A e ψ x) -
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x b d' *
            bianchiTensorB ρ ρInv (A x) a d' e *
            covDeriv sc γ ρ A e ψ x) := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hLHS := commutator_lhs_expand sc γ ρ A ψ x hγ hρ hA hψ a b
  have hFpb := liePoissonBracket_covFieldStrength_expand sc γ ρ A ψ x hγ hρ hA a b
  have hDiffab := commutator_diff_D1_B sc γ ρ ρInv A ψ x h_inv hρ hA_diff a b
  have hDiffba := commutator_diff_D1_B sc γ ρ ρInv A ψ x h_inv hρ hA_diff b a
  have hbp := commutator_bracket_psi_cancel sc γ ρ A ψ x hAx h2 a b
  have hdp := commutator_dpsi_cancel sc γ ρ A ψ x hAx h1 h2 a b
  have hstep1 :
      covDerivCommutator sc γ ρ A a b ψ x -
        (liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x a d' * bianchiTensorB ρ ρInv (A x) b d' e *
              covDeriv sc γ ρ A e ψ x) -
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x b d' * bianchiTensorB ρ ρInv (A x) a d' e *
              covDeriv sc γ ρ A e ψ x)) =
      ((∑ n : Fin d, covDeriv sc γ ρ A a (fun y ↦ ρ (A y) n b) x * preCovDeriv sc γ A n ψ x) -
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x a d' * bianchiTensorB ρ ρInv (A x) b d' e *
              covDeriv sc γ ρ A e ψ x)) -
        ((∑ n : Fin d, covDeriv sc γ ρ A b (fun y ↦ ρ (A y) n a) x * preCovDeriv sc γ A n ψ x) -
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x b d' * bianchiTensorB ρ ρInv (A x) a d' e *
              covDeriv sc γ ρ A e ψ x)) +
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            (preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x -
              preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x -
              liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x)) -
        (∑ m : Fin d, ∑ j : Fin d, ∑ n : Fin d,
          (ρ (A x) m a * partialDeriv n (fun A' ↦ ρ A' j b) (A x) -
            ρ (A x) m b * partialDeriv n (fun A' ↦ ρ A' j a) (A x)) *
            preFieldStrength sc γ A x m j * liePoissonBracket sc (fun y ↦ A y n) ψ x) := by
    rw [hLHS, hFpb]
    have h1a :
        (∑ n : Fin d,
          (covDeriv sc γ ρ A a (fun y ↦ ρ (A y) n b) x -
            covDeriv sc γ ρ A b (fun y ↦ ρ (A y) n a) x) *
            preCovDeriv sc γ A n ψ x) =
        (∑ n : Fin d, covDeriv sc γ ρ A a (fun y ↦ ρ (A y) n b) x * preCovDeriv sc γ A n ψ x) -
        (∑ n : Fin d, covDeriv sc γ ρ A b (fun y ↦ ρ (A y) n a) x *
          preCovDeriv sc γ A n ψ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have h1b :
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            (preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x -
              preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x -
              liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x)) =
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            (preCovDeriv sc γ A m (preCovDeriv sc γ A n ψ) x -
              preCovDeriv sc γ A n (preCovDeriv sc γ A m ψ) x)) -
        (∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) m a * ρ (A x) n b *
            liePoissonBracket sc (fun y ↦ preFieldStrength sc γ A y m n) ψ x) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    linarith
  rw [hDiffab, hDiffba] at hstep1
  simp_rw [preCovDeriv_commutator_sub_bracket sc γ A x hγ hA hψ] at hstep1
  have hmul_comm :
      (∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) m a * ρ (A x) n b *
          ((∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
              (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
                γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
                partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
            (∑ r : Fin d, ∑ j : Fin d,
              (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
                  liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
                partialDeriv j (fun A' ↦ γ A' r m) (A x) *
                  liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) *
                partialDeriv r ψ x) +
            (∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
              (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
                γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) *
                partialDeriv q ψ x) -
            (∑ l : Fin d, ∑ j : Fin d,
              (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
                partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
                liePoissonBracket sc (fun y ↦ A y j) ψ x))) =
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ r : Fin d, ∑ j : Fin d,
          (γ (A x) l m * partialDeriv j (fun A' ↦ γ A' r n) (A x) -
            γ (A x) l n * partialDeriv j (fun A' ↦ γ A' r m) (A x)) *
            partialDeriv l (fun y ↦ A y j) x * partialDeriv r ψ x) +
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ r : Fin d, ∑ j : Fin d,
          (partialDeriv j (fun A' ↦ γ A' r n) (A x) *
              liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y j) x -
            partialDeriv j (fun A' ↦ γ A' r m) (A x) *
              liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y j) x) * partialDeriv r ψ x) +
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ p : Fin d, ∑ q : Fin d,
          (γ (A x) l m * sc.f p q l * partialDeriv p (fun y ↦ A y n) x -
            γ (A x) l n * sc.f p q l * partialDeriv p (fun y ↦ A y m) x) *
            partialDeriv q ψ x) -
      (∑ m : Fin d, ∑ n : Fin d, ρ (A x) m a * ρ (A x) n b *
        ∑ l : Fin d, ∑ j : Fin d,
          (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
            partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
            liePoissonBracket sc (fun y ↦ A y j) ψ x) := by
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hmul_comm] at hstep1
  linarith

/-- Domain-restricted version of Eq. (2.5) (lines 322–323). -/
theorem generalCovDerivCommutatorIdentityOn_of_masterEquations (sc : LieStructureConstants d)
    {U Ω : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hAU : ∀ x ∈ Ω, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ x ∈ Ω, ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ x ∈ Ω, ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ∀ x ∈ Ω, ContDiffAt ℝ 2 ψ x) :
    GeneralCovDerivCommutatorIdentityOn sc Ω γ ρ ρInv A ψ := by
  rw [generalCovDerivCommutatorIdentityOn_iff]
  intro x hx a b
  exact generalCovDerivCommutatorIdentityAt_of_masterEquations sc γ ρ ρInv A ψ x
    (hAU x hx) h1 h2 (h_inv x hx) (hγ (A x) (hAU x hx)) (hρ (A x) (hAU x hx))
    (hA x hx) (hψ x hx) a b

/-- Global version of Eq. (2.5) (lines 322–323). -/
theorem generalCovDerivCommutatorIdentity_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hAU : ∀ x : Fin d → ℝ, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ B ∈ U, ρInv B * ρ B = 1)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ A y i))
    (hψ : ContDiff ℝ 2 ψ) :
    GeneralCovDerivCommutatorIdentity sc γ ρ ρInv A ψ := by
  rw [← generalCovDerivCommutatorIdentityOn_univ_iff]
  exact generalCovDerivCommutatorIdentityOn_of_masterEquations sc γ ρ ρInv A ψ
    (fun x _ ↦ hAU x) h1 h2 (fun x _ ↦ h_inv (A x) (hAU x)) hγ hρ
    (fun x _ i ↦ (hA i).contDiffAt) (fun x _ ↦ hψ.contDiffAt)

/-- Pointwise form of Eq. (2.6) (lines 327–328), derived directly from the master
equations (1.12) and Proposition 2.1 ($\mathcal{B}_b{}^{de}(A(x)) = f^{de}_b$). -/
theorem covDerivCommutatorIdentityAt_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hB : ∀ b d' e : Fin d, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ContDiffAt ℝ 2 ψ x) (a b : Fin d) :
    covDerivCommutator sc γ ρ A a b ψ x =
      liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b) ψ x +
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x a d' * sc.f d' e b * covDeriv sc γ ρ A e ψ x) -
        (∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x b d' * sc.f d' e a * covDeriv sc γ ρ A e ψ x) := by
  have hgen := generalCovDerivCommutatorIdentityAt_of_masterEquations sc γ ρ ρInv A ψ x
    hAx h1 h2 h_inv hγ hρ hA hψ a b
  simpa only [hB] using hgen

/-- Domain-restricted version of Eq. (2.6) (lines 327–328). -/
theorem covDerivCommutatorIdentityOn_of_masterEquations (sc : LieStructureConstants d)
    {U Ω : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hAU : ∀ x ∈ Ω, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ x ∈ Ω, ρInv (A x) * ρ (A x) = 1)
    (hB : ∀ x ∈ Ω, ∀ b d' e, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ x ∈ Ω, ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ∀ x ∈ Ω, ContDiffAt ℝ 2 ψ x) :
    CovDerivCommutatorIdentityOn sc Ω γ ρ A ψ :=
  covDeriv_commutatorOn_of_prop1 sc Ω γ ρ ρInv A ψ hB
    (generalCovDerivCommutatorIdentityOn_of_masterEquations sc γ ρ ρInv A ψ
      hAU h1 h2 h_inv hγ hρ hA hψ)

/-- Global version of Eq. (2.6) (lines 327–328). -/
theorem covDerivCommutatorIdentity_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hAU : ∀ x : Fin d → ℝ, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ B ∈ U, ρInv B * ρ B = 1)
    (hB : ∀ B ∈ U, ∀ b d' e, bianchiTensorB ρ ρInv B b d' e = sc.f d' e b)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ A y i))
    (hψ : ContDiff ℝ 2 ψ) :
    CovDerivCommutatorIdentity sc γ ρ A ψ := by
  rw [← covDerivCommutatorIdentityOn_univ_iff]
  exact covDerivCommutatorIdentityOn_of_masterEquations sc γ ρ ρInv A ψ
    (fun x _ ↦ hAU x) h1 h2 (fun x _ ↦ h_inv (A x) (hAU x)) (fun x _ ↦ hB (A x) (hAU x))
    hγ hρ (fun x _ i ↦ (hA i).contDiffAt) (fun x _ ↦ hψ.contDiffAt)

/-- Eq. (2.6) (lines 327–328) holds unconditionally for the concrete universal Poisson
gauge model on the convergence domain $\{x \in \Omega \mid A(x) \in \mathrm{universalDomain}(sc)\}$.
-/
theorem covDerivCommutatorIdentityOn_universal (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (A : (Fin d → ℝ) → (Fin d → ℝ)) (ψ : (Fin d → ℝ) → ℝ)
    (hAU : ∀ x ∈ Ω, A x ∈ universalDomain sc)
    (hA : ∀ x ∈ Ω, ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (hψ : ∀ x ∈ Ω, ContDiffAt ℝ 2 ψ x) :
    CovDerivCommutatorIdentityOn sc Ω (universalGamma sc) (universalRho sc) A ψ :=
  covDerivCommutatorIdentityOn_of_masterEquations sc (universalGamma sc) (universalRho sc)
    (universalRhoInv sc (universalGamma sc)) A ψ hAU
    (firstMasterEquationOn_universal sc) (secondMasterEquationOn_universal sc)
    (fun x hx ↦ universalRhoInv_mul_universalRho sc (hAU x hx))
    (fun x hx ↦ universal_bianchiTensorB_eq_structureConstants sc (hAU x hx))
    (fun _ hB ↦ differentiableAt_universalGamma sc hB)
    (fun B _ ↦ differentiableAt_universalRho sc B) hA hψ

end CovDerivCommutatorProofs

end Papers.arxiv_2304_04857
