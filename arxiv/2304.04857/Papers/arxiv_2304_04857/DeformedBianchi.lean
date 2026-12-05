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
# Proof of the Deformed Bianchi Identities

This module proves Eq. (2.1) (line 291) and the manifestly gauge-covariant deformed
Bianchi identity Eq. (2.4) (line 318) of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`) directly
from the master equations (1.12), pointwise invertibility
$\rho^{-1}\rho = \mathbb{1}$, differentiability of $(\gamma, \rho)$, and $C^2$ regularity of $A$,
and applies them unconditionally to `universalDomain sc`.

## Main declarations

* `Papers.«arxiv-2304.04857».generalDeformedBianchiIdentityAt_of_masterEquations`,
  `Papers.«arxiv-2304.04857».generalDeformedBianchiIdentityOn_of_masterEquations`, and
  `Papers.«arxiv-2304.04857».generalDeformedBianchiIdentity_of_masterEquations`: Pointwise,
  domain-restricted, and global proofs of Eq. (2.1) directly from master equations.
* `Papers.«arxiv-2304.04857».covariantDeformedBianchiIdentityAt_of_masterEquations`,
  `Papers.«arxiv-2304.04857».covariantDeformedBianchiIdentityOn_of_masterEquations`, and
  `Papers.«arxiv-2304.04857».covariantDeformedBianchiIdentity_of_masterEquations`: Proofs of
  Eq. (2.4) via master equations and Proposition 2.1.
* `Papers.«arxiv-2304.04857».covariantDeformedBianchiIdentityOn_universal`: Unconditional proof of
  Eq. (2.4) on `universalDomain sc`.

## Source correspondence

* Section 2, Eq. (2.1) (line 291) and Eq. (2.4) (line 318): all main theorems.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section DeformedBianchiProofs

variable {d : ℕ}

private lemma sum_comm_23_bianchi {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma preCovDeriv_preFieldStrength_expand (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (k m n : Fin d) :
    preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x =
      (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        γ (A x) p k *
          (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
            partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
          partialDeriv p (fun y ↦ A y j) x) +
      (∑ l : Fin d, ∑ j : Fin d,
        (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
          partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
          liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x) +
      (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        γ (A x) p k * sc.f r s p * partialDeriv r (fun y ↦ A y m) x *
          partialDeriv s (fun y ↦ A y n) x) +
      (∑ p : Fin d, ∑ l : Fin d,
        γ (A x) p k *
          (γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x -
            γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x)) +
      ((∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p k * liePoissonBivector sc x r s *
            (partialDeriv p (partialDeriv r (fun y ↦ A y m)) x * partialDeriv s (fun y ↦ A y n) x +
              partialDeriv r (fun y ↦ A y m) x *
                partialDeriv p (partialDeriv s (fun y ↦ A y n)) x)) +
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l m * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y k) x * partialDeriv s (partialDeriv l (fun y ↦ A y n)) x) -
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l n * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y k) x * partialDeriv s (partialDeriv l (fun y ↦ A y m)) x)) +
      liePoissonBracket sc (fun y ↦ A y k)
        (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) x := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hγA : ∀ l q : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) l q) x :=
    fun l q ↦ (hγ l q).comp x (differentiableAt_pi.mpr hA_diff)
  have hdA : ∀ l q : Fin d, DifferentiableAt ℝ (partialDeriv l (fun y ↦ A y q)) x :=
    fun l q ↦ Dynamics.differentiableAt_partialDeriv (hA q) l
  have hSmn :
      DifferentiableAt ℝ (fun y ↦ ∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) x :=
    DifferentiableAt.fun_sum fun l _ ↦ (hγA l m).fun_mul (hdA l n)
  have hSnm :
      DifferentiableAt ℝ (fun y ↦ ∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y) x :=
    DifferentiableAt.fun_sum fun l _ ↦ (hγA l n).fun_mul (hdA l m)
  have hpb_diff : DifferentiableAt ℝ (liePoissonBracket sc (fun z ↦ A z m) (fun z ↦ A z n)) x :=
    differentiableAt_liePoissonBracket sc (hA m) (hA n)
  have hpd_term :
      ∀ p a' b' : Fin d,
        partialDeriv p (fun y ↦ ∑ l : Fin d, γ (A y) l a' * partialDeriv l (fun z ↦ A z b') y) x =
        (∑ l : Fin d, ∑ j : Fin d,
          partialDeriv j (fun A' ↦ γ A' l a') (A x) * partialDeriv p (fun y ↦ A y j) x *
            partialDeriv l (fun y ↦ A y b') x) +
        (∑ l : Fin d, γ (A x) l a' * partialDeriv p (partialDeriv l (fun y ↦ A y b')) x) := by
    intro p a' b'
    rw [Dynamics.partialDeriv_finset_sum Finset.univ p
      (fun l _ ↦ (hγA l a').fun_mul (hdA l b')), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hc := Dynamics.partialDeriv_comp_vec (hγ l a') (differentiableAt_pi.mpr hA_diff) p
    change partialDeriv p (fun y ↦ γ (A y) l a') x = _ at hc
    rw [Dynamics.partialDeriv_mul p (hγA l a') (hdA l b'), hc, Finset.sum_mul]
  have hpb_term :
      ∀ a' b' : Fin d,
        liePoissonBracket sc (fun y ↦ A y k)
          (fun y ↦ ∑ l : Fin d, γ (A y) l a' * partialDeriv l (fun z ↦ A z b') y) x =
        (∑ l : Fin d, ∑ j : Fin d,
          partialDeriv j (fun A' ↦ γ A' l a') (A x) *
            liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x *
            partialDeriv l (fun y ↦ A y b') x) +
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l a' * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y k) x *
            partialDeriv s (partialDeriv l (fun y ↦ A y b')) x) := by
    intro a' b'
    rw [liePoissonBracket_finset_sum_right Finset.univ sc (fun y ↦ A y k) _
      (fun l _ ↦ (hγA l a').fun_mul (hdA l b')), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [liePoissonBracket_mul_right sc (fun y ↦ A y k) (hγA l a') (hdA l b'),
      liePoissonBracket_comp_right sc (fun y ↦ A y k) (fun A' ↦ γ A' l a') A x (hγ l a') hA_diff,
      Finset.sum_mul]
    congr 1
    rw [liePoissonBracket_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [liePoissonBivector_apply]
    ring
  have hpd_pre :
      ∀ p : Fin d,
        partialDeriv p (fun y ↦ preFieldStrength sc γ A y m n) x =
        ((∑ l : Fin d, ∑ j : Fin d,
            partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv p (fun y ↦ A y j) x *
              partialDeriv l (fun y ↦ A y n) x) -
          (∑ l : Fin d, ∑ j : Fin d,
            partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv p (fun y ↦ A y j) x *
              partialDeriv l (fun y ↦ A y m) x)) +
        ((∑ l : Fin d, γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x) -
          (∑ l : Fin d, γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x)) +
        (∑ r : Fin d, ∑ s : Fin d,
          sc.f r s p * partialDeriv r (fun y ↦ A y m) x * partialDeriv s (fun y ↦ A y n) x) +
        (∑ r : Fin d, ∑ s : Fin d,
          liePoissonBivector sc x r s *
            (partialDeriv p (partialDeriv r (fun y ↦ A y m)) x * partialDeriv s (fun y ↦ A y n) x +
              partialDeriv r (fun y ↦ A y m) x *
                partialDeriv p (partialDeriv s (fun y ↦ A y n)) x)) := by
    intro p
    have hfn :
        (fun y ↦ preFieldStrength sc γ A y m n) =
          fun y ↦ ((∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) -
            (∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y)) +
            liePoissonBracket sc (fun z ↦ A z m) (fun z ↦ A z n) y := by
      ext y; exact preFieldStrength_def sc γ A y m n
    rw [hfn, Dynamics.partialDeriv_add p (hSmn.fun_sub hSnm) hpb_diff,
      Dynamics.partialDeriv_sub p hSmn hSnm, hpd_term p m n, hpd_term p n m,
      partialDeriv_liePoissonBracket sc (hA m) (hA n) p]
    ring
  have hpb_pre :
      liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ preFieldStrength sc γ A y m n) x =
      ((∑ l : Fin d, ∑ j : Fin d,
          partialDeriv j (fun A' ↦ γ A' l m) (A x) *
            liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x *
            partialDeriv l (fun y ↦ A y n) x) -
        (∑ l : Fin d, ∑ j : Fin d,
          partialDeriv j (fun A' ↦ γ A' l n) (A x) *
            liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x *
            partialDeriv l (fun y ↦ A y m) x)) +
      (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        γ (A x) l m * liePoissonBivector sc x r s *
          partialDeriv r (fun y ↦ A y k) x * partialDeriv s (partialDeriv l (fun y ↦ A y n)) x) -
      (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        γ (A x) l n * liePoissonBivector sc x r s *
          partialDeriv r (fun y ↦ A y k) x * partialDeriv s (partialDeriv l (fun y ↦ A y m)) x) +
      liePoissonBracket sc (fun y ↦ A y k)
        (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) x := by
    have hsub_pb :
        liePoissonBracket sc (fun y ↦ A y k)
          (fun y ↦ (∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) -
            (∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y)) x =
        liePoissonBracket sc (fun y ↦ A y k)
          (fun y ↦ ∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) x -
        liePoissonBracket sc (fun y ↦ A y k)
          (fun y ↦ ∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y) x := by
      have hrew :
          (fun y ↦ (∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) -
            (∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y)) =
          fun y ↦ (∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) +
            (-(∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y)) := by
        ext y; ring
      rw [hrew, liePoissonBracket_add_right sc (fun y ↦ A y k) hSmn hSnm.fun_neg,
        liePoissonBracket_neg_right]
      ring
    have hfn :
        (fun y ↦ preFieldStrength sc γ A y m n) =
          fun y ↦ ((∑ l : Fin d, γ (A y) l m * partialDeriv l (fun z ↦ A z n) y) -
            (∑ l : Fin d, γ (A y) l n * partialDeriv l (fun z ↦ A z m) y)) +
            liePoissonBracket sc (fun z ↦ A z m) (fun z ↦ A z n) y := by
      ext y; exact preFieldStrength_def sc γ A y m n
    rw [hfn, liePoissonBracket_add_right sc (fun y ↦ A y k) (hSmn.fun_sub hSnm) hpb_diff,
      hsub_pb, hpb_term m n, hpb_term n m]
    ring
  rw [preCovDeriv_def]
  simp_rw [hpd_pre]
  rw [hpb_pre]
  have hpd_sum :
      (∑ p : Fin d, γ (A x) p k *
        (((∑ l : Fin d, ∑ j : Fin d,
              partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv p (fun y ↦ A y j) x *
                partialDeriv l (fun y ↦ A y n) x) -
            (∑ l : Fin d, ∑ j : Fin d,
              partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv p (fun y ↦ A y j) x *
                partialDeriv l (fun y ↦ A y m) x)) +
          ((∑ l : Fin d, γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x) -
            (∑ l : Fin d, γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x)) +
          (∑ r : Fin d, ∑ s : Fin d,
            sc.f r s p * partialDeriv r (fun y ↦ A y m) x * partialDeriv s (fun y ↦ A y n) x) +
          (∑ r : Fin d, ∑ s : Fin d,
            liePoissonBivector sc x r s *
              (partialDeriv p (partialDeriv r (fun y ↦ A y m)) x *
                  partialDeriv s (fun y ↦ A y n) x +
                partialDeriv r (fun y ↦ A y m) x *
                  partialDeriv p (partialDeriv s (fun y ↦ A y n)) x)))) =
      (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        γ (A x) p k *
          (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
            partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
          partialDeriv p (fun y ↦ A y j) x) +
      (∑ p : Fin d, ∑ l : Fin d,
        γ (A x) p k *
          (γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x -
            γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x)) +
      (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        γ (A x) p k * sc.f r s p * partialDeriv r (fun y ↦ A y m) x *
          partialDeriv s (fun y ↦ A y n) x) +
      (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
        γ (A x) p k * liePoissonBivector sc x r s *
          (partialDeriv p (partialDeriv r (fun y ↦ A y m)) x * partialDeriv s (fun y ↦ A y n) x +
            partialDeriv r (fun y ↦ A y m) x *
              partialDeriv p (partialDeriv s (fun y ↦ A y n)) x)) := by
    conv_lhs =>
      simp only [Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha :
        ((∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            γ (A x) p k * (partialDeriv j (fun A' ↦ γ A' l m) (A x) *
              partialDeriv p (fun y ↦ A y j) x * partialDeriv l (fun y ↦ A y n) x)) -
          (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            γ (A x) p k * (partialDeriv j (fun A' ↦ γ A' l n) (A x) *
              partialDeriv p (fun y ↦ A y j) x * partialDeriv l (fun y ↦ A y m) x))) =
        ∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          γ (A x) p k *
            (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
              partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
            partialDeriv p (fun y ↦ A y j) x := by
      simp only [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    have hb :
        ((∑ p : Fin d, ∑ l : Fin d,
            γ (A x) p k * (γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x)) -
          (∑ p : Fin d, ∑ l : Fin d,
            γ (A x) p k * (γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x))) =
        ∑ p : Fin d, ∑ l : Fin d,
          γ (A x) p k *
            (γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x -
              γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x) := by
      simp only [← Finset.sum_sub_distrib, mul_sub]
    have hc :
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p k * (sc.f r s p * partialDeriv r (fun y ↦ A y m) x *
            partialDeriv s (fun y ↦ A y n) x)) =
        ∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p k * sc.f r s p * partialDeriv r (fun y ↦ A y m) x *
            partialDeriv s (fun y ↦ A y n) x :=
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    have hd :
        ((∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
            γ (A x) p k * (liePoissonBivector sc x r s *
              (partialDeriv p (partialDeriv r (fun y ↦ A y m)) x *
                partialDeriv s (fun y ↦ A y n) x))) +
          (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
            γ (A x) p k * (liePoissonBivector sc x r s *
              (partialDeriv r (fun y ↦ A y m) x *
                partialDeriv p (partialDeriv s (fun y ↦ A y n)) x)))) =
        ∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p k * liePoissonBivector sc x r s *
            (partialDeriv p (partialDeriv r (fun y ↦ A y m)) x * partialDeriv s (fun y ↦ A y n) x +
              partialDeriv r (fun y ↦ A y m) x *
                partialDeriv p (partialDeriv s (fun y ↦ A y n)) x) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    linarith
  have hf2 :
      (∑ l : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' l m) (A x) *
          liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x *
          partialDeriv l (fun y ↦ A y n) x) -
      (∑ l : Fin d, ∑ j : Fin d,
        partialDeriv j (fun A' ↦ γ A' l n) (A x) *
          liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x *
          partialDeriv l (fun y ↦ A y m) x) =
      ∑ l : Fin d, ∑ j : Fin d,
        (partialDeriv j (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y n) x -
          partialDeriv j (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun y ↦ A y m) x) *
          liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y j) x := by
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hpd_sum]
  linarith

private noncomputable def bianchiPreRest (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (k' m' n' : Fin d) : ℝ :=
  (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
    γ (A x) p k' *
      (partialDeriv j (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y n') x -
        partialDeriv j (fun A' ↦ γ A' l n') (A x) * partialDeriv l (fun y ↦ A y m') x) *
      partialDeriv p (fun y ↦ A y j) x) +
  (∑ l : Fin d, ∑ j : Fin d,
    (partialDeriv j (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y n') x -
      partialDeriv j (fun A' ↦ γ A' l n') (A x) * partialDeriv l (fun y ↦ A y m') x) *
      liePoissonBracket sc (fun y ↦ A y k') (fun y ↦ A y j) x) +
  (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
    γ (A x) p k' * sc.f r s p * partialDeriv r (fun y ↦ A y m') x *
      partialDeriv s (fun y ↦ A y n') x)

private lemma preCovDeriv_preFieldStrength_cyclic (sc : LieStructureConstants d)
    (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (k m n : Fin d) :
    preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x +
      preCovDeriv sc γ A m (fun y ↦ preFieldStrength sc γ A y n k) x +
      preCovDeriv sc γ A n (fun y ↦ preFieldStrength sc γ A y k m) x =
      bianchiPreRest sc γ A x k m n + bianchiPreRest sc γ A x m n k +
        bianchiPreRest sc γ A x n k m := by
  dsimp only [bianchiPreRest]
  rw [preCovDeriv_preFieldStrength_expand sc γ A x hγ hA k m n,
    preCovDeriv_preFieldStrength_expand sc γ A x hγ hA m n k,
    preCovDeriv_preFieldStrength_expand sc γ A x hγ hA n k m]
  have hjac :
      liePoissonBracket sc (fun y ↦ A y k)
          (liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ A y n)) x +
        liePoissonBracket sc (fun y ↦ A y m)
          (liePoissonBracket sc (fun y ↦ A y n) (fun y ↦ A y k)) x +
        liePoissonBracket sc (fun y ↦ A y n)
          (liePoissonBracket sc (fun y ↦ A y k) (fun y ↦ A y m)) x = 0 :=
    liePoissonBracket_jacobiAt sc (hA k) (hA m) (hA n)
  have hB1 :
      (∑ p : Fin d, ∑ l : Fin d, γ (A x) p k *
        (γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x -
          γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x)) +
      (∑ p : Fin d, ∑ l : Fin d, γ (A x) p m *
        (γ (A x) l n * partialDeriv p (partialDeriv l (fun y ↦ A y k)) x -
          γ (A x) l k * partialDeriv p (partialDeriv l (fun y ↦ A y n)) x)) +
      (∑ p : Fin d, ∑ l : Fin d, γ (A x) p n *
        (γ (A x) l k * partialDeriv p (partialDeriv l (fun y ↦ A y m)) x -
          γ (A x) l m * partialDeriv p (partialDeriv l (fun y ↦ A y k)) x)) = 0 := by
    have hpair :
        ∀ a₁ a₂ a₃ : Fin d,
          (∑ p : Fin d, ∑ l : Fin d,
            γ (A x) p a₁ * (γ (A x) l a₂ * partialDeriv p (partialDeriv l (fun y ↦ A y a₃)) x)) -
          (∑ p : Fin d, ∑ l : Fin d,
            γ (A x) p a₂ *
              (γ (A x) l a₁ * partialDeriv p (partialDeriv l (fun y ↦ A y a₃)) x)) = 0 := by
      intro a₁ a₂ a₃
      nth_rw 2 [Finset.sum_comm]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [Dynamics.partialDeriv_comm (hA a₃) p l]
      ring
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    have hp1 := hpair k m n
    have hp2 := hpair m n k
    have hp3 := hpair n k m
    linarith
  have hB2_slice :
      ∀ a₁ a₂ a₃ : Fin d,
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p a₁ * liePoissonBivector sc x r s *
            (partialDeriv p (partialDeriv r (fun y ↦ A y a₂)) x *
                partialDeriv s (fun y ↦ A y a₃) x +
              partialDeriv r (fun y ↦ A y a₂) x *
                partialDeriv p (partialDeriv s (fun y ↦ A y a₃)) x)) -
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l a₁ * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y a₂) x *
            partialDeriv s (partialDeriv l (fun y ↦ A y a₃)) x) +
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l a₁ * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y a₃) x *
            partialDeriv s (partialDeriv l (fun y ↦ A y a₂)) x) = 0 := by
    intro a₁ a₂ a₃
    have hsplit :
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p a₁ * liePoissonBivector sc x r s *
            (partialDeriv p (partialDeriv r (fun y ↦ A y a₂)) x *
                partialDeriv s (fun y ↦ A y a₃) x +
              partialDeriv r (fun y ↦ A y a₂) x *
                partialDeriv p (partialDeriv s (fun y ↦ A y a₃)) x)) =
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p a₁ * liePoissonBivector sc x r s *
            partialDeriv p (partialDeriv r (fun y ↦ A y a₂)) x *
              partialDeriv s (fun y ↦ A y a₃) x) +
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p a₁ * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y a₂) x *
            partialDeriv p (partialDeriv s (fun y ↦ A y a₃)) x) := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun r _ ↦
        Finset.sum_congr rfl fun s _ ↦ by ring
    have hc1 :
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p a₁ * liePoissonBivector sc x r s *
            partialDeriv p (partialDeriv r (fun y ↦ A y a₂)) x *
              partialDeriv s (fun y ↦ A y a₃) x) +
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l a₁ * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y a₃) x *
            partialDeriv s (partialDeriv l (fun y ↦ A y a₂)) x) = 0 := by
      rw [sum_comm_23_bianchi, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [liePoissonBivector_skew sc x s r, Dynamics.partialDeriv_comm (hA a₂) l s]
      ring
    have hc2 :
        (∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p a₁ * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y a₂) x *
            partialDeriv p (partialDeriv s (fun y ↦ A y a₃)) x) -
        (∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d,
          γ (A x) l a₁ * liePoissonBivector sc x r s *
            partialDeriv r (fun y ↦ A y a₂) x *
            partialDeriv s (partialDeriv l (fun y ↦ A y a₃)) x) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [Dynamics.partialDeriv_comm (hA a₃) l s]
      ring
    linarith
  have hs_k := hB2_slice k m n
  have hs_m := hB2_slice m n k
  have hs_n := hB2_slice n k m
  linarith

private lemma covDeriv_covFieldStrength_expand (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (u v w : Fin d) :
    covDeriv sc γ ρ A u (fun y ↦ covFieldStrength sc γ ρ A y v w) x =
      (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u * ρ (A x) n w * partialDeriv j (fun A' ↦ ρ A' m v) (A x) *
          preCovDeriv sc γ A k (fun y ↦ A y j) x * preFieldStrength sc γ A x m n) -
      (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u * ρ (A x) n v * partialDeriv j (fun A' ↦ ρ A' m w) (A x) *
          preCovDeriv sc γ A k (fun y ↦ A y j) x * preFieldStrength sc γ A x m n) +
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u * ρ (A x) m v * ρ (A x) n w *
          preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) := by
  have hA_diff : ∀ i : Fin d, DifferentiableAt ℝ (fun y ↦ A y i) x :=
    fun i ↦ (hA i).differentiableAt (by norm_num)
  have hρA : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) r s) x :=
    fun r s ↦ (hρ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hPre_diff : ∀ m n : Fin d, DifferentiableAt ℝ (fun y ↦ preFieldStrength sc γ A y m n) x :=
    fun m n ↦ differentiableAt_preFieldStrength sc γ A x hγ hA m n
  have hD_F :
      covDeriv sc γ ρ A u (fun y ↦ covFieldStrength sc γ ρ A y v w) x =
        (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) k u * preCovDeriv sc γ A k (fun y ↦ A y j) x *
            (partialDeriv j (fun A' ↦ ρ A' m v) (A x) * ρ (A x) n w +
              ρ (A x) m v * partialDeriv j (fun A' ↦ ρ A' n w) (A x)) *
            preFieldStrength sc γ A x m n) +
        (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) k u * ρ (A x) m v * ρ (A x) n w *
            preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) := by
    have hfn :
        (fun y ↦ covFieldStrength sc γ ρ A y v w) =
          fun y ↦ ∑ m : Fin d, ∑ n : Fin d,
            ρ (A y) m v * ρ (A y) n w * preFieldStrength sc γ A y m n := by
      ext y; exact covFieldStrength_eq_sum_preFieldStrength sc γ ρ A y v w
    rw [hfn, covDeriv_sum Finset.univ sc γ ρ A u _ x
      (fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
        ((hρA m v).fun_mul (hρA n w)).fun_mul (hPre_diff m n))]
    have hrow :
        ∀ m : Fin d,
          covDeriv sc γ ρ A u
            (fun y ↦ ∑ n : Fin d, ρ (A y) m v * ρ (A y) n w * preFieldStrength sc γ A y m n) x =
          (∑ k : Fin d, ∑ j : Fin d, ∑ n : Fin d,
            ρ (A x) k u * preCovDeriv sc γ A k (fun y ↦ A y j) x *
              (partialDeriv j (fun A' ↦ ρ A' m v) (A x) * ρ (A x) n w +
                ρ (A x) m v * partialDeriv j (fun A' ↦ ρ A' n w) (A x)) *
              preFieldStrength sc γ A x m n) +
          (∑ k : Fin d, ∑ n : Fin d,
            ρ (A x) k u * ρ (A x) m v * ρ (A x) n w *
              preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) := by
      intro m
      rw [covDeriv_sum Finset.univ sc γ ρ A u _ x
        (fun n _ ↦ ((hρA m v).fun_mul (hρA n w)).fun_mul (hPre_diff m n)),
        ← Finset.sum_add_distrib]
      have hterm :
          ∀ n : Fin d,
            covDeriv sc γ ρ A u
                (fun y ↦ ρ (A y) m v * ρ (A y) n w * preFieldStrength sc γ A y m n) x =
              (∑ k : Fin d, ∑ j : Fin d,
                ρ (A x) k u * preCovDeriv sc γ A k (fun y ↦ A y j) x *
                  (partialDeriv j (fun A' ↦ ρ A' m v) (A x) * ρ (A x) n w +
                    ρ (A x) m v * partialDeriv j (fun A' ↦ ρ A' n w) (A x)) *
                  preFieldStrength sc γ A x m n) +
              (∑ k : Fin d,
                ρ (A x) k u * ρ (A x) m v * ρ (A x) n w *
                  preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) := by
        intro n
        rw [covDeriv_mul sc γ ρ A u ((hρA m v).fun_mul (hρA n w)) (hPre_diff m n),
          covDeriv_mul sc γ ρ A u (hρA m v) (hρA n w)]
        have hDρ :
            ∀ s' t' : Fin d,
              covDeriv sc γ ρ A u (fun y ↦ ρ (A y) s' t') x =
                ∑ k : Fin d, ∑ j : Fin d,
                  ρ (A x) k u * preCovDeriv sc γ A k (fun y ↦ A y j) x *
                    partialDeriv j (fun A' ↦ ρ A' s' t') (A x) := by
          intro s' t'
          rw [covDeriv_eq_sum_preCovDeriv]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [preCovDeriv_comp_field sc γ A x (fun A' ↦ ρ A' s' t') (hρ s' t') hA_diff k,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [hDρ m v, hDρ n w, covDeriv_eq_sum_preCovDeriv]
        simp only [add_mul, Finset.sum_mul, Finset.mul_sum]
        congr 1
        · rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        · refine Finset.sum_congr rfl fun k _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
      · exact Finset.sum_comm
    simp_rw [hrow, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
    · exact Finset.sum_comm
  rw [hD_F]
  congr 1
  simp only [mul_add, add_mul, Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [preFieldStrength_skew sc γ A x n m]
    ring

private lemma bianchi_covFieldStrength_expand (sc : LieStructureConstants d)
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (h_inv : ρInv (A x) * ρ (A x) = 1) (u v w : Fin d) :
    (∑ d' : Fin d, ∑ e : Fin d,
      covFieldStrength sc γ ρ A x u d' * bianchiTensorB ρ ρInv (A x) v d' e *
        covFieldStrength sc γ ρ A x e w) =
    (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      ρ (A x) k u * ρ (A x) n w * partialDeriv j (fun A' ↦ ρ A' m v) (A x) *
        preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n) -
    (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      ρ (A x) k u * ρ (A x) n w * partialDeriv m (fun A' ↦ ρ A' j v) (A x) *
        preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n) := by
  simp_rw [covFieldStrength_eq_sum_preFieldStrength sc γ ρ A x u,
    covFieldStrength_eq_sum_preFieldStrength sc γ ρ A x _ w]
  have hexp :
      (∑ d' : Fin d, ∑ e : Fin d,
        (∑ k : Fin d, ∑ j : Fin d, ρ (A x) k u * ρ (A x) j d' * preFieldStrength sc γ A x k j) *
          bianchiTensorB ρ ρInv (A x) v d' e *
          (∑ m : Fin d, ∑ n : Fin d,
            ρ (A x) m e * ρ (A x) n w * preFieldStrength sc γ A x m n)) =
      ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u * ρ (A x) n w *
          (∑ d' : Fin d, ∑ e : Fin d,
            bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) m e) *
          preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n := by
    have hrhs :
        ∀ k j m n : Fin d,
          ρ (A x) k u * ρ (A x) n w *
              (∑ d' : Fin d, ∑ e : Fin d,
                bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) m e) *
              preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n =
            ∑ d' : Fin d, ∑ e : Fin d,
              ρ (A x) k u * ρ (A x) n w *
                (bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) m e) *
                preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n := by
      intro k j m n
      simp only [Finset.mul_sum, Finset.sum_mul]
    have hlhs :
        ∀ d' e : Fin d,
          (∑ k : Fin d, ∑ j : Fin d,
              ρ (A x) k u * ρ (A x) j d' * preFieldStrength sc γ A x k j) *
            bianchiTensorB ρ ρInv (A x) v d' e *
            (∑ m : Fin d, ∑ n : Fin d,
              ρ (A x) m e * ρ (A x) n w * preFieldStrength sc γ A x m n) =
          ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
            ρ (A x) k u * ρ (A x) n w *
              (bianchiTensorB ρ ρInv (A x) v d' e * ρ (A x) j d' * ρ (A x) m e) *
              preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n := by
      intro d' e
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    simp_rw [hrhs, hlhs]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    conv_lhs => arg 2; ext e; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm]
  rw [hexp]
  simp_rw [bianchiTensorB_contract_rho ρ ρInv (A x) h_inv v]
  simp_rw [mul_sub, sub_mul, Finset.sum_sub_distrib]

private lemma cyclic_rho_cancel_preFieldStrength (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (u v w : Fin d) :
    let f1 := fun u' v' w' : Fin d ↦
      ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u' * ρ (A x) n w' * partialDeriv j (fun A' ↦ ρ A' m v') (A x) *
          preCovDeriv sc γ A k (fun y ↦ A y j) x * preFieldStrength sc γ A x m n
    let f2 := fun u' v' w' : Fin d ↦
      ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u' * ρ (A x) n w' * partialDeriv j (fun A' ↦ ρ A' m v') (A x) *
          preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n
    let f3 := fun u' v' w' : Fin d ↦
      ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k u' * ρ (A x) n w' * partialDeriv m (fun A' ↦ ρ A' j v') (A x) *
          preFieldStrength sc γ A x k j * preFieldStrength sc γ A x m n
    ((f1 u v w - f1 u w v) - (f2 u v w - f3 u v w)) +
    ((f1 v w u - f1 v u w) - (f2 v w u - f3 v w u)) +
    ((f1 w u v - f1 w v u) - (f2 w u v - f3 w u v)) =
    (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      (ρ (A x) k u * ρ (A x) n w * partialDeriv j (fun A' ↦ ρ A' m v) (A x) -
        ρ (A x) k v * ρ (A x) n w * partialDeriv j (fun A' ↦ ρ A' m u) (A x)) *
        (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
        preFieldStrength sc γ A x m n) +
    (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      (ρ (A x) k v * ρ (A x) n u * partialDeriv j (fun A' ↦ ρ A' m w) (A x) -
        ρ (A x) k w * ρ (A x) n u * partialDeriv j (fun A' ↦ ρ A' m v) (A x)) *
        (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
        preFieldStrength sc γ A x m n) +
    (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      (ρ (A x) k w * ρ (A x) n v * partialDeriv j (fun A' ↦ ρ A' m u) (A x) -
        ρ (A x) k u * ρ (A x) n v * partialDeriv j (fun A' ↦ ρ A' m w) (A x)) *
        (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
        preFieldStrength sc γ A x m n) := by
  intro f1 f2 f3
  have hf3_eq : ∀ u' v' w' : Fin d,
      f3 u' v' w' = f1 w' v' u' -
        (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) k w' * ρ (A x) n u' * partialDeriv j (fun A' ↦ ρ A' m v') (A x) *
            (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
            preFieldStrength sc γ A x m n) := by
    intro u' v' w'
    have hswap_pre :
        f3 u' v' w' =
        ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) k w' * ρ (A x) n u' * partialDeriv j (fun A' ↦ ρ A' m v') (A x) *
            preFieldStrength sc γ A x m n * preFieldStrength sc γ A x k j := by
      dsimp only [f3]
      conv_lhs => arg 2; ext k; arg 2; ext j; rw [Finset.sum_comm]
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j' _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m' _ ↦ Finset.sum_congr rfl fun n' _ ↦ by
        rw [preFieldStrength_skew sc γ A x n' m', preFieldStrength_skew sc γ A x j' k']
        ring
    rw [hswap_pre]
    dsimp only [f1]
    simp only [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    have hPre_Aux :
        preFieldStrength sc γ A x k j =
          preCovDeriv sc γ A k (fun y ↦ A y j) x -
            (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) := by
      simp only [preFieldStrength_def, preCovDeriv_def]; ring
    rw [hPre_Aux]
    ring
  have hdiff : ∀ u' v' w' : Fin d,
      f1 u' v' w' - f2 u' v' w' =
        ∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          ρ (A x) k u' * ρ (A x) n w' * partialDeriv j (fun A' ↦ ρ A' m v') (A x) *
            (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
            preFieldStrength sc γ A x m n := by
    intro u' v' w'
    dsimp only [f1, f2]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hAux :
        preCovDeriv sc γ A k (fun y ↦ A y j) x - preFieldStrength sc γ A x k j =
          ∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x := by
      simp only [preCovDeriv_def, preFieldStrength_def]; ring
    rw [← hAux]
    ring
  rw [hf3_eq u v w, hf3_eq v w u, hf3_eq w u v]
  have h1 := hdiff u v w
  have h2 := hdiff v w u
  have h3 := hdiff w u v
  simp only [sub_mul, Finset.sum_sub_distrib]
  linarith

private lemma cyclic_rho_secondMaster_rewrite (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U) (h2 : SecondMasterEquationOn U γ ρ) (a' b' c' : Fin d) :
    (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      (ρ (A x) k a' * ρ (A x) n c' * partialDeriv j (fun A' ↦ ρ A' m b') (A x) -
        ρ (A x) k b' * ρ (A x) n c' * partialDeriv j (fun A' ↦ ρ A' m a') (A x)) *
        (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
        preFieldStrength sc γ A x m n) =
    ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
        ∑ p : Fin d, ∑ l : Fin d,
          (partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x -
            partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x) *
            preFieldStrength sc γ A x p n := by
  have hSecond :
      ∀ v l m : Fin d,
        ∑ j : Fin d, γ (A x) l j * partialDeriv j (fun A' ↦ ρ A' m v) (A x) =
          -∑ q : Fin d, ρ (A x) q v * partialDeriv m (fun A' ↦ γ A' l q) (A x) := by
    intro v l m
    rw [secondMasterEquationOn_iff] at h2
    have h := h2 (A x) hAx v m l
    have hadd :
        (∑ j : Fin d, γ (A x) l j * partialDeriv j (fun A' ↦ ρ A' m v) (A x)) +
          (∑ q : Fin d, ρ (A x) q v * partialDeriv m (fun A' ↦ γ A' l q) (A x)) = 0 := by
      simpa only [Finset.sum_add_distrib] using h
    linarith
  have hsplit :
      (∑ k : Fin d, ∑ j : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        (ρ (A x) k a' * ρ (A x) n c' * partialDeriv j (fun A' ↦ ρ A' m b') (A x) -
          ρ (A x) k b' * ρ (A x) n c' * partialDeriv j (fun A' ↦ ρ A' m a') (A x)) *
          (∑ l : Fin d, γ (A x) l j * partialDeriv l (fun y ↦ A y k) x) *
          preFieldStrength sc γ A x m n) =
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        ρ (A x) k a' * ρ (A x) n c' * partialDeriv l (fun y ↦ A y k) x *
          (∑ j : Fin d, γ (A x) l j * partialDeriv j (fun A' ↦ ρ A' m b') (A x)) *
          preFieldStrength sc γ A x m n) -
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        ρ (A x) k b' * ρ (A x) n c' * partialDeriv l (fun y ↦ A y k) x *
          (∑ j : Fin d, γ (A x) l j * partialDeriv j (fun A' ↦ ρ A' m a') (A x)) *
          preFieldStrength sc γ A x m n) := by
    simp_rw [sub_mul, Finset.sum_sub_distrib]
    congr 1 <;>
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  conv_lhs =>
    simp only [hSecond b', hSecond a', mul_neg, neg_mul, Finset.sum_neg_distrib,
      sub_neg_eq_add, Finset.sum_mul, Finset.mul_sum]
  have hT1 :
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d, ∑ q : Fin d,
        ρ (A x) k a' * ρ (A x) n c' * partialDeriv l (fun y ↦ A y k) x *
          (ρ (A x) q b' * partialDeriv m (fun A' ↦ γ A' l q) (A x)) *
          preFieldStrength sc γ A x m n) =
      ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ p : Fin d, ∑ l : Fin d,
        ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
          partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x *
          preFieldStrength sc γ A x p n := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    conv_lhs => arg 2; ext m; arg 2; ext n; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hT2 :
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d, ∑ q : Fin d,
        ρ (A x) k b' * ρ (A x) n c' * partialDeriv l (fun y ↦ A y k) x *
          (ρ (A x) q a' * partialDeriv m (fun A' ↦ γ A' l q) (A x)) *
          preFieldStrength sc γ A x m n) =
      ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ p : Fin d, ∑ l : Fin d,
        ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
          partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x *
          preFieldStrength sc γ A x p n := by
    conv_lhs => arg 2; ext k; arg 2; ext m; arg 2; ext n; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; arg 2; ext m; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hT1, hT2]
  have hrhs :
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
          ∑ p : Fin d, ∑ l : Fin d,
            (partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x -
              partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x) *
              preFieldStrength sc γ A x p n) =
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ p : Fin d, ∑ l : Fin d,
        ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
          partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x *
          preFieldStrength sc γ A x p n) -
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ p : Fin d, ∑ l : Fin d,
        ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
          partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x *
          preFieldStrength sc γ A x p n) := by
    have hinner : ∀ k m n : Fin d,
        ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
          (∑ p : Fin d, ∑ l : Fin d,
            (partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x -
              partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x) *
              preFieldStrength sc γ A x p n) =
        (∑ p : Fin d, ∑ l : Fin d,
          ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
            partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x *
            preFieldStrength sc γ A x p n) -
        (∑ p : Fin d, ∑ l : Fin d,
          ρ (A x) k a' * ρ (A x) m b' * ρ (A x) n c' *
            partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x *
            preFieldStrength sc γ A x p n) := by
      intro k m n
      simp_rw [sub_mul, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun p _ ↦
        Finset.sum_congr rfl fun l _ ↦ by ring
    simp_rw [hinner, Finset.sum_sub_distrib]
  rw [hrhs]
  ring

private lemma sum_rho_cyclic_shift_1 (ρM : Matrix (Fin d) (Fin d) ℝ)
    (a b c : Fin d) (G : Fin d → Fin d → Fin d → ℝ) :
    (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ρM k b * ρM m c * ρM n a * G k m n) =
      ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ρM k a * ρM m b * ρM n c * G m n k := by
  conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun k _ ↦
    Finset.sum_congr rfl fun m _ ↦ by ring

private lemma sum_rho_cyclic_shift_2 (ρM : Matrix (Fin d) (Fin d) ℝ)
    (a b c : Fin d) (G : Fin d → Fin d → Fin d → ℝ) :
    (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ρM k c * ρM m a * ρM n b * G k m n) =
      ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ρM k a * ρM m b * ρM n c * G n k m := by
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring

private lemma cyclic_pre_cancel_pointwise (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (γ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U) (h1 : FirstMasterEquationOn sc U γ) (k m n : Fin d) :
    let T := fun k' m' n' : Fin d ↦
      ∑ p : Fin d, ∑ l : Fin d,
        (partialDeriv p (fun A' ↦ γ A' l k') (A x) * partialDeriv l (fun y ↦ A y m') x -
          partialDeriv p (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y k') x) *
          preFieldStrength sc γ A x p n'
    T k m n + T m n k + T n k m +
      (bianchiPreRest sc γ A x k m n + bianchiPreRest sc γ A x m n k +
        bianchiPreRest sc γ A x n k m) = 0 := by
  dsimp only [bianchiPreRest]
  let T1 : Fin d → Fin d → Fin d → ℝ := fun k' m' n' ↦
    ∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
      (partialDeriv p (fun A' ↦ γ A' l k') (A x) * partialDeriv l (fun y ↦ A y m') x -
        partialDeriv p (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y k') x) *
        (γ (A x) j p * partialDeriv j (fun y ↦ A y n') x)
  let T2 : Fin d → Fin d → Fin d → ℝ := fun k' m' n' ↦
    ∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
      (partialDeriv p (fun A' ↦ γ A' l k') (A x) * partialDeriv l (fun y ↦ A y m') x -
        partialDeriv p (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y k') x) *
        (γ (A x) j n' * partialDeriv j (fun y ↦ A y p) x)
  let T3 : Fin d → Fin d → Fin d → ℝ := fun k' m' n' ↦
    ∑ p : Fin d, ∑ l : Fin d,
      (partialDeriv p (fun A' ↦ γ A' l k') (A x) * partialDeriv l (fun y ↦ A y m') x -
        partialDeriv p (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y k') x) *
        liePoissonBracket sc (fun y ↦ A y p) (fun y ↦ A y n') x
  let A1 : Fin d → Fin d → Fin d → ℝ := fun k' m' n' ↦
    ∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
      γ (A x) p k' *
        (partialDeriv j (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y n') x -
          partialDeriv j (fun A' ↦ γ A' l n') (A x) * partialDeriv l (fun y ↦ A y m') x) *
        partialDeriv p (fun y ↦ A y j) x
  let A2 : Fin d → Fin d → Fin d → ℝ := fun k' m' n' ↦
    ∑ l : Fin d, ∑ j : Fin d,
      (partialDeriv j (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y n') x -
        partialDeriv j (fun A' ↦ γ A' l n') (A x) * partialDeriv l (fun y ↦ A y m') x) *
        liePoissonBracket sc (fun y ↦ A y k') (fun y ↦ A y j) x
  let A3 : Fin d → Fin d → Fin d → ℝ := fun k' m' n' ↦
    ∑ p : Fin d, ∑ r : Fin d, ∑ s : Fin d,
      γ (A x) p k' * sc.f r s p * partialDeriv r (fun y ↦ A y m') x *
        partialDeriv s (fun y ↦ A y n') x
  have hT_split : ∀ k' m' n' : Fin d,
      (∑ p : Fin d, ∑ l : Fin d,
        (partialDeriv p (fun A' ↦ γ A' l k') (A x) * partialDeriv l (fun y ↦ A y m') x -
          partialDeriv p (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y k') x) *
          preFieldStrength sc γ A x p n') =
        T1 k' m' n' - T2 k' m' n' + T3 k' m' n' := by
    intro k' m' n'
    simp only [T1, T2, T3, preFieldStrength_def]
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
  have hT2_eq : ∀ k' m' n' : Fin d, T2 k' m' n' = A1 n' k' m' := by
    intro k' m' n'
    dsimp only [T2, A1]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring
  have hT3_eq : ∀ k' m' n' : Fin d, T3 k' m' n' = -A2 n' k' m' := by
    intro k' m' n'
    dsimp only [T3, A2]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [liePoissonBracket_skew sc (fun y ↦ A y j) (fun y ↦ A y n') x]
    ring
  have hT1_pair : ∀ u v w : Fin d,
      (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        partialDeriv p (fun A' ↦ γ A' l u) (A x) * partialDeriv l (fun y ↦ A y v) x *
          γ (A x) j p * partialDeriv j (fun y ↦ A y w) x) -
      (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
        partialDeriv p (fun A' ↦ γ A' l u) (A x) * partialDeriv l (fun y ↦ A y w) x *
          γ (A x) j p * partialDeriv j (fun y ↦ A y v) x) =
      -A3 u v w := by
    intro u v w
    have hswap :
        (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          partialDeriv p (fun A' ↦ γ A' l u) (A x) * partialDeriv l (fun y ↦ A y w) x *
            γ (A x) j p * partialDeriv j (fun y ↦ A y v) x) =
        ∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
          γ (A x) l p * partialDeriv p (fun A' ↦ γ A' j u) (A x) *
            partialDeriv l (fun y ↦ A y v) x * partialDeriv j (fun y ↦ A y w) x := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    have hmerge :
        (∑ p : Fin d,
          ((∑ l : Fin d, ∑ j : Fin d,
              partialDeriv p (fun A' ↦ γ A' l u) (A x) * partialDeriv l (fun y ↦ A y v) x *
                γ (A x) j p * partialDeriv j (fun y ↦ A y w) x) -
            (∑ l : Fin d, ∑ j : Fin d,
              γ (A x) l p * partialDeriv p (fun A' ↦ γ A' j u) (A x) *
                partialDeriv l (fun y ↦ A y v) x * partialDeriv j (fun y ↦ A y w) x))) =
        ∑ l : Fin d, ∑ j : Fin d,
          (∑ p : Fin d,
            (γ (A x) j p * partialDeriv p (fun A' ↦ γ A' l u) (A x) -
              γ (A x) l p * partialDeriv p (fun A' ↦ γ A' j u) (A x))) *
            partialDeriv l (fun y ↦ A y v) x * partialDeriv j (fun y ↦ A y w) x := by
      simp_rw [← Finset.sum_sub_distrib]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    rw [hmerge]
    rw [firstMasterEquationOn_iff] at h1
    dsimp only [A3]
    rw [← Finset.sum_neg_distrib]
    have hterm :
        (∑ l : Fin d, ∑ j : Fin d,
          (∑ p : Fin d, γ (A x) p u * sc.f j l p) *
            partialDeriv l (fun y ↦ A y v) x * partialDeriv j (fun y ↦ A y w) x) =
        ∑ p : Fin d, -(∑ r : Fin d, ∑ s : Fin d,
          γ (A x) p u * sc.f r s p * partialDeriv r (fun y ↦ A y v) x *
            partialDeriv s (fun y ↦ A y w) x) := by
      simp_rw [Finset.sum_mul]
      conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [sc.skew s r p]
      ring
    simp_rw [h1 (A x) hAx]
    exact hterm
  have hT1_cyc :
      T1 k m n + T1 m n k + T1 n k m = -(A3 k m n + A3 m n k + A3 n k m) := by
    have hsplit_one : ∀ k' m' n' : Fin d,
        T1 k' m' n' =
          (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            partialDeriv p (fun A' ↦ γ A' l k') (A x) * partialDeriv l (fun y ↦ A y m') x *
              γ (A x) j p * partialDeriv j (fun y ↦ A y n') x) -
          (∑ p : Fin d, ∑ l : Fin d, ∑ j : Fin d,
            partialDeriv p (fun A' ↦ γ A' l m') (A x) * partialDeriv l (fun y ↦ A y k') x *
              γ (A x) j p * partialDeriv j (fun y ↦ A y n') x) := by
      intro k' m' n'
      dsimp only [T1]
      simp only [sub_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦
        Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit_one k m n, hsplit_one m n k, hsplit_one n k m]
    have hp_k := hT1_pair k m n
    have hp_m := hT1_pair m n k
    have hp_n := hT1_pair n k m
    linarith
  rw [hT_split k m n, hT_split m n k, hT_split n k m,
    hT2_eq k m n, hT2_eq m n k, hT2_eq n k m,
    hT3_eq k m n, hT3_eq m n k, hT3_eq n k m]
  change (T1 k m n - A1 n k m + -A2 n k m) +
      (T1 m n k - A1 k m n + -A2 k m n) +
      (T1 n k m - A1 m n k + -A2 m n k) +
      ((A1 k m n + A2 k m n + A3 k m n) +
        (A1 m n k + A2 m n k + A3 m n k) +
        (A1 n k m + A2 n k m + A3 n k m)) = 0
  linarith

/-- Pointwise form of Eq. (2.1) (line 291): if $(\gamma, \rho)$ solves both master
equations (1.12) at $A(x) \in U$, $\rho^{-1}(A(x))\rho(A(x)) = \mathbb{1}$,
$\gamma, \rho$ are differentiable at $A(x)$, and $A$ is $C^2$ at $x$, then
$\mathcal{D}_a \mathcal{F}_{bc} - \mathcal{F}_{ad}\mathcal{B}_b{}^{de}(A)\mathcal{F}_{ec} +
\mathrm{cycl}(abc) = 0$. -/
theorem generalDeformedBianchiIdentityAt_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (a b c : Fin d) :
    generalBianchiTerm sc γ ρ ρInv A x a b c +
      generalBianchiTerm sc γ ρ ρInv A x b c a +
      generalBianchiTerm sc γ ρ ρInv A x c a b = 0 := by
  have hDF_abc := covDeriv_covFieldStrength_expand sc γ ρ A x hγ hρ hA a b c
  have hDF_bca := covDeriv_covFieldStrength_expand sc γ ρ A x hγ hρ hA b c a
  have hDF_cab := covDeriv_covFieldStrength_expand sc γ ρ A x hγ hρ hA c a b
  have hBF_abc := bianchi_covFieldStrength_expand sc γ ρ ρInv A x h_inv a b c
  have hBF_bca := bianchi_covFieldStrength_expand sc γ ρ ρInv A x h_inv b c a
  have hBF_cab := bianchi_covFieldStrength_expand sc γ ρ ρInv A x h_inv c a b
  have hCyc_rho := cyclic_rho_cancel_preFieldStrength sc γ ρ A x a b c
  have hSm_abc := cyclic_rho_secondMaster_rewrite sc γ ρ A x hAx h2 a b c
  have hSm_bca := cyclic_rho_secondMaster_rewrite sc γ ρ A x hAx h2 b c a
  have hSm_cab := cyclic_rho_secondMaster_rewrite sc γ ρ A x hAx h2 c a b
  let T : Fin d → Fin d → Fin d → ℝ := fun k m n ↦
    ∑ p : Fin d, ∑ l : Fin d,
      (partialDeriv p (fun A' ↦ γ A' l k) (A x) * partialDeriv l (fun y ↦ A y m) x -
        partialDeriv p (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun y ↦ A y k) x) *
        preFieldStrength sc γ A x p n
  have hShift_T1 := sum_rho_cyclic_shift_1 (ρ (A x)) a b c T
  have hShift_T2 := sum_rho_cyclic_shift_2 (ρ (A x)) a b c T
  have hShift_D1 := sum_rho_cyclic_shift_1 (ρ (A x)) a b c
    fun k m n ↦ preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x
  have hShift_D2 := sum_rho_cyclic_shift_2 (ρ (A x)) a b c
    fun k m n ↦ preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x
  have hcomb :
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k a * ρ (A x) m b * ρ (A x) n c * (T k m n + T m n k + T n k m)) +
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k a * ρ (A x) m b * ρ (A x) n c *
          (preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x +
            preCovDeriv sc γ A m (fun y ↦ preFieldStrength sc γ A y n k) x +
            preCovDeriv sc γ A n (fun y ↦ preFieldStrength sc γ A y k m) x)) = 0 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [preCovDeriv_preFieldStrength_cyclic sc γ A x hγ hA k m n, ← mul_add]
    rw [cyclic_pre_cancel_pointwise sc γ A x hAx h1 k m n, mul_zero]
  have hadd_D :
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k a * ρ (A x) m b * ρ (A x) n c *
          preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) +
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k b * ρ (A x) m c * ρ (A x) n a *
          preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) +
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k c * ρ (A x) m a * ρ (A x) n b *
          preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x) =
      ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k a * ρ (A x) m b * ρ (A x) n c *
          (preCovDeriv sc γ A k (fun y ↦ preFieldStrength sc γ A y m n) x +
            preCovDeriv sc γ A m (fun y ↦ preFieldStrength sc γ A y n k) x +
            preCovDeriv sc γ A n (fun y ↦ preFieldStrength sc γ A y k m) x) := by
    rw [hShift_D1, hShift_D2]
    simp_rw [← Finset.sum_add_distrib, mul_add]
  have hadd_T :
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ρ (A x) k a * ρ (A x) m b * ρ (A x) n c * T k m n) +
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d, ρ (A x) k b * ρ (A x) m c * ρ (A x) n a * T k m n) +
      (∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k c * ρ (A x) m a * ρ (A x) n b * T k m n) =
      ∑ k : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        ρ (A x) k a * ρ (A x) m b * ρ (A x) n c * (T k m n + T m n k + T n k m) := by
    rw [hShift_T1, hShift_T2]
    simp_rw [← Finset.sum_add_distrib, mul_add]
  rw [generalBianchiTerm_def, generalBianchiTerm_def, generalBianchiTerm_def,
    hDF_abc, hDF_bca, hDF_cab, hBF_abc, hBF_bca, hBF_cab]
  linarith

/-- Domain-restricted version of Eq. (2.1) (line 291). -/
theorem generalDeformedBianchiIdentityOn_of_masterEquations (sc : LieStructureConstants d)
    {U Ω : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hAU : ∀ x ∈ Ω, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ x ∈ Ω, ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ x ∈ Ω, ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) :
    GeneralDeformedBianchiIdentityOn sc Ω γ ρ ρInv A := by
  rw [generalDeformedBianchiIdentityOn_iff]
  intro x hx a b c
  exact generalDeformedBianchiIdentityAt_of_masterEquations sc γ ρ ρInv A x
    (hAU x hx) h1 h2 (h_inv x hx) (hγ (A x) (hAU x hx)) (hρ (A x) (hAU x hx))
    (hA x hx) a b c

/-- Global version of Eq. (2.1) (line 291). -/
theorem generalDeformedBianchiIdentity_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hAU : ∀ x : Fin d → ℝ, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ B ∈ U, ρInv B * ρ B = 1)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ A y i)) :
    GeneralDeformedBianchiIdentity sc γ ρ ρInv A := by
  rw [← generalDeformedBianchiIdentityOn_univ_iff]
  exact generalDeformedBianchiIdentityOn_of_masterEquations sc γ ρ ρInv A
    (fun x _ ↦ hAU x) h1 h2 (fun x _ ↦ h_inv (A x) (hAU x)) hγ hρ
    (fun x _ i ↦ (hA i).contDiffAt)

/-- Pointwise form of Eq. (2.4) (line 318), derived directly from the master equations
(1.12) and Proposition 2.1 ($\mathcal{B}_b{}^{de}(A(x)) = f^{de}_b$). -/
theorem covariantDeformedBianchiIdentityAt_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hB : ∀ b d' e : Fin d, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) (a b c : Fin d) :
    covariantBianchiTerm sc γ ρ A x a b c +
      covariantBianchiTerm sc γ ρ A x b c a +
      covariantBianchiTerm sc γ ρ A x c a b = 0 := by
  have hgen := generalDeformedBianchiIdentityAt_of_masterEquations sc γ ρ ρInv A x
    hAx h1 h2 h_inv hγ hρ hA a b c
  have hterm :
      ∀ p q r : Fin d,
        covariantBianchiTerm sc γ ρ A x p q r =
          generalBianchiTerm sc γ ρ ρInv A x p q r := by
    intro p q r
    rw [covariantBianchiTerm_def, generalBianchiTerm_def]
    simp_rw [hB]
  rw [hterm a b c, hterm b c a, hterm c a b]
  exact hgen

/-- Domain-restricted version of Eq. (2.4) (line 318). -/
theorem covariantDeformedBianchiIdentityOn_of_masterEquations (sc : LieStructureConstants d)
    {U Ω : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hAU : ∀ x ∈ Ω, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ x ∈ Ω, ρInv (A x) * ρ (A x) = 1)
    (hB : ∀ x ∈ Ω, ∀ b d' e, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ x ∈ Ω, ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) :
    CovariantDeformedBianchiIdentityOn sc Ω γ ρ A :=
  covariantBianchiIdentityOn_of_prop1 sc Ω γ ρ ρInv A hB
    (generalDeformedBianchiIdentityOn_of_masterEquations sc γ ρ ρInv A
      hAU h1 h2 h_inv hγ hρ hA)

/-- Global version of Eq. (2.4) (line 318). -/
theorem covariantDeformedBianchiIdentity_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hAU : ∀ x : Fin d → ℝ, A x ∈ U)
    (h1 : FirstMasterEquationOn sc U γ)
    (h2 : SecondMasterEquationOn U γ ρ)
    (h_inv : ∀ B ∈ U, ρInv B * ρ B = 1)
    (hB : ∀ B ∈ U, ∀ b d' e, bianchiTensorB ρ ρInv B b d' e = sc.f d' e b)
    (hγ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) B)
    (hρ : ∀ B ∈ U, ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) B)
    (hA : ∀ i : Fin d, ContDiff ℝ 2 (fun y ↦ A y i)) :
    CovariantDeformedBianchiIdentity sc γ ρ A := by
  rw [← covariantDeformedBianchiIdentityOn_univ_iff]
  exact covariantDeformedBianchiIdentityOn_of_masterEquations sc γ ρ ρInv A
    (fun x _ ↦ hAU x) h1 h2 (fun x _ ↦ h_inv (A x) (hAU x)) (fun x _ ↦ hB (A x) (hAU x))
    hγ hρ (fun x _ i ↦ (hA i).contDiffAt)

/-- Eq. (2.4) (line 318) holds unconditionally for the concrete universal Poisson gauge model on
the convergence domain $\{x \in \Omega \mid A(x) \in \mathrm{universalDomain}(sc)\}$. -/
theorem covariantDeformedBianchiIdentityOn_universal (sc : LieStructureConstants d)
    (Ω : Set (Fin d → ℝ)) (A : (Fin d → ℝ) → (Fin d → ℝ))
    (hAU : ∀ x ∈ Ω, A x ∈ universalDomain sc)
    (hA : ∀ x ∈ Ω, ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) :
    CovariantDeformedBianchiIdentityOn sc Ω (universalGamma sc) (universalRho sc) A :=
  covariantDeformedBianchiIdentityOn_of_masterEquations sc (universalGamma sc) (universalRho sc)
    (universalRhoInv sc (universalGamma sc)) A hAU
    (firstMasterEquationOn_universal sc) (secondMasterEquationOn_universal sc)
    (fun x hx ↦ universalRhoInv_mul_universalRho sc (hAU x hx))
    (fun x hx ↦ universal_bianchiTensorB_eq_structureConstants sc (hAU x hx))
    (fun _ hB ↦ differentiableAt_universalGamma sc hB)
    (fun B _ ↦ differentiableAt_universalRho sc B) hA

end DeformedBianchiProofs

end Papers.arxiv_2304_04857
