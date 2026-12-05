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

public import Papers.arxiv_2304_04857.EulerLagrangeJet

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivative Identities for the Euler-Lagrange Gauge Derivation

This module establishes the two technical derivative identities underlying Proposition 2.2 and
Eq. (2.12) of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`):
the potential derivative $\frac{\partial L_g}{\partial A_a}$ of the jet-space gauge Lagrangian,
and the divergence $\sum_l \partial_l K^c_l$ of the covariant-derivative operator coefficients via
Appendix B identities (2.18) and (2.19).

## Main declarations

* `Papers.«arxiv-2304.04857».partialDeriv_gaugeLagrangianJet_q`: Exact expansion of
  $\frac{\partial L_g}{\partial q_a}(x, A(x), \partial A(x))$ using the second master equation
  (1.12).
* `Papers.«arxiv-2304.04857».sum_partialDeriv_covDerivCoeff`: Divergence identity
  $\sum_l \partial_l K^c_l = -\frac{1}{2} f^{rt}_c \mathcal{F}_{rt}$ derived from
  $\partial_a \Theta^{ab} = 0$, Eq. (2.18), and Eq. (2.19).

## Source correspondence

* Section 2.1.1, Eqs. (2.8), (2.12), (2.18), (2.19), and
  Proposition 2.2 (lines 349–407): `partialDeriv_gaugeLagrangianJet_q`,
  `sum_partialDeriv_covDerivCoeff`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section EulerLagrangeIntermediateDerivs

variable {d : ℕ}

private lemma sum_swap_12_34_d {ι : Type*} [Fintype ι] (g : ι → ι → ι → ι → ℝ) :
    (∑ a' : ι, ∑ b' : ι, ∑ c : ι, ∑ d' : ι, g a' b' c d') =
      ∑ c : ι, ∑ d' : ι, ∑ a' : ι, ∑ b' : ι, g a' b' c d' := by
  calc
    (∑ a' : ι, ∑ b' : ι, ∑ c : ι, ∑ d' : ι, g a' b' c d')
      = ∑ a' : ι, ∑ c : ι, ∑ b' : ι, ∑ d' : ι, g a' b' c d' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι, ∑ a' : ι, ∑ b' : ι, ∑ d' : ι, g a' b' c d' := Finset.sum_comm
    _ = ∑ c : ι, ∑ a' : ι, ∑ d' : ι, ∑ b' : ι, g a' b' c d' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c : ι, ∑ d' : ι, ∑ a' : ι, ∑ b' : ι, g a' b' c d' :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

private lemma sum_skew_symm_eq_zero {ι : Type*} [Fintype ι] (P S : ι → ι → ℝ)
    (hP : ∀ i j, P i j = -P j i) (hS : ∀ i j, S i j = S j i) :
    (∑ i : ι, ∑ j : ι, P i j * S i j) = 0 := by
  have hneg :
      (∑ i : ι, ∑ j : ι, P i j * S i j) =
        -(∑ i : ι, ∑ j : ι, P i j * S i j) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hP j i, hS j i]
    ring
  linarith

private lemma partialDeriv_gaugeLagrangianJet_q_part3 (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) {U : Set (Fin d → ℝ)}
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (hAx : A x ∈ U)
    (h2 : SecondMasterEquationOn U γ ρ) (a : Fin d) :
    (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      covFieldStrengthUp sc η γ ρ A x c d' *
        (ρ (A x) m c * ρ (A x) n d' *
          ∑ l : Fin d,
            (partialDeriv a (fun A' ↦ γ A' l m) (A x) * partialDeriv l (fun z ↦ A z n) x -
              partialDeriv a (fun A' ↦ γ A' l n) (A x) * partialDeriv l (fun z ↦ A z m) x))) =
    2 * ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
      covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
        γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
        partialDeriv l (fun z ↦ A z n) x := by
  let v : Fin d → Fin d → ℝ := fun r c ↦ partialDeriv r (fun z ↦ A z c) x
  have hsplit :
      ∀ c d' m n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          (ρ (A x) m c * ρ (A x) n d' *
            ∑ l : Fin d,
              (partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n -
                partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m)) =
        (∑ l : Fin d, covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) m c * ρ (A x) n d' *
            partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n) -
          (∑ l : Fin d, covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) m c * ρ (A x) n d' *
            partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m) := by
    intro c d' m n
    simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    refine congrArg₂ (· - ·)
      (Finset.sum_congr rfl fun l _ ↦ by ring)
      (Finset.sum_congr rfl fun l _ ↦ by ring)
  change
    (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
      covFieldStrengthUp sc η γ ρ A x c d' *
        (ρ (A x) m c * ρ (A x) n d' *
          ∑ l : Fin d,
            (partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n -
              partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m))) = _
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hflip :
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) m c * ρ (A x) n d' *
          partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m) =
      -(∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) m c * ρ (A x) n d' *
          partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [covFieldStrengthUp_skew sc η γ ρ A x d' c]
    ring
  rw [hflip, sub_neg_eq_add, ← two_mul]
  refine congrArg ((2 : ℝ) * ·) ?_
  rw [secondMasterEquationOn_iff] at h2
  have hsm_all :
      ∀ d' l : Fin d,
        (∑ m : Fin d, ρ (A x) m d' * partialDeriv a (fun A' ↦ γ A' l m) (A x)) =
        -∑ m : Fin d, γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) := by
    intro d' l
    have hsm := h2 (A x) hAx d' a l
    rw [Finset.sum_add_distrib] at hsm
    linarith
  have hreord :
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) m c * ρ (A x) n d' *
          partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n) =
      -(∑ c : Fin d, ∑ d' : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c * v l n *
          ∑ m : Fin d, ρ (A x) m d' * partialDeriv a (fun A' ↦ γ A' l m) (A x)) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [covFieldStrengthUp_skew sc η γ ρ A x d' c]
    ring
  rw [hreord]
  simp_rw [hsm_all, mul_neg, Finset.sum_neg_distrib, neg_neg]
  refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
  simp_rw [Finset.mul_sum]
  have hswap_lm :
      (∑ n : Fin d, ∑ l : Fin d, ∑ m : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c * v l n *
          (γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x))) =
      ∑ n : Fin d, ∑ m : Fin d, ∑ l : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c * v l n *
          (γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x)) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap_lm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦
    Finset.sum_congr rfl fun l _ ↦ by dsimp only [v]; ring

/-- Exact expansion of the potential derivative $\frac{\partial L_g}{\partial q_a}$ of the
first-order jet-space gauge Lagrangian (2.7) using the second master equation. -/
lemma partialDeriv_gaugeLagrangianJet_q (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    {U : Set (Fin d → ℝ)}
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h2 : SecondMasterEquationOn U γ ρ)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (a : Fin d) :
    partialDeriv a
      (fun q' ↦ gaugeLagrangianJet sc η γ ρ x q' (fun r c ↦ partialDeriv r (fun z ↦ A z c) x))
      (A x) =
    -(∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
          partialDeriv a (fun A' ↦ ρ A' m d') (A x) * preFieldStrength sc γ A x n m) -
      ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
          γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
          partialDeriv l (fun z ↦ A z n) x := by
  let v : Fin d → Fin d → ℝ := fun r c ↦ partialDeriv r (fun z ↦ A z c) x
  have hP_diff :
      ∀ m n : Fin d, DifferentiableAt ℝ (fun q' ↦ preFieldStrengthJet sc γ x q' v m n) (A x) := by
    intro m n
    simp only [preFieldStrengthJet_def]
    refine ((DifferentiableAt.fun_sum fun l _ ↦ (hγ l m).mul_const _).sub
      (DifferentiableAt.fun_sum fun l _ ↦ (hγ l n).mul_const _)).add (differentiableAt_const _)
  have hF_diff :
      ∀ c d' : Fin d,
        DifferentiableAt ℝ (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) := by
    intro c d'
    simp only [covFieldStrengthJet_def]
    exact DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
      ((hρ m c).mul (hρ n d')).mul (hP_diff m n)
  have hP_deriv :
      ∀ m n : Fin d,
        partialDeriv a (fun q' ↦ preFieldStrengthJet sc γ x q' v m n) (A x) =
          ∑ l : Fin d,
            (partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n -
              partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m) := by
    intro m n
    have hPfn :
        (fun q' ↦ preFieldStrengthJet sc γ x q' v m n) =
          fun q' ↦ ((∑ l : Fin d, γ q' l m * v l n) - (∑ l : Fin d, γ q' l n * v l m)) +
            (∑ i : Fin d, ∑ j : Fin d, liePoissonBivector sc x i j * v i m * v j n) := by
      ext q'; exact preFieldStrengthJet_def sc γ x q' v m n
    rw [hPfn, Dynamics.partialDeriv_add a
      (f := fun q' ↦ (∑ l : Fin d, γ q' l m * v l n) - (∑ l : Fin d, γ q' l n * v l m))
      (g := fun _ ↦ ∑ i : Fin d, ∑ j : Fin d, liePoissonBivector sc x i j * v i m * v j n)
      ((DifferentiableAt.fun_sum fun l _ ↦ (hγ l m).mul_const _).sub
        (DifferentiableAt.fun_sum fun l _ ↦ (hγ l n).mul_const _))
      (differentiableAt_const _),
      Dynamics.partialDeriv_const, add_zero,
      Dynamics.partialDeriv_sub a
        (f := fun q' ↦ ∑ l : Fin d, γ q' l m * v l n)
        (g := fun q' ↦ ∑ l : Fin d, γ q' l n * v l m)
        (DifferentiableAt.fun_sum fun l _ ↦ (hγ l m).mul_const _)
        (DifferentiableAt.fun_sum fun l _ ↦ (hγ l n).mul_const _),
      Dynamics.partialDeriv_finset_sum Finset.univ a (f := fun l q' ↦ γ q' l m * v l n)
        (fun l _ ↦ (hγ l m).mul_const _),
      Dynamics.partialDeriv_finset_sum Finset.univ a (f := fun l q' ↦ γ q' l n * v l m)
        (fun l _ ↦ (hγ l n).mul_const _),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Dynamics.partialDeriv_mul a (f := fun q' ↦ γ q' l m) (g := fun _ ↦ v l n)
        (hγ l m) (differentiableAt_const _),
      Dynamics.partialDeriv_mul a (f := fun q' ↦ γ q' l n) (g := fun _ ↦ v l m)
        (hγ l n) (differentiableAt_const _),
      Dynamics.partialDeriv_const, Dynamics.partialDeriv_const]
    ring
  have hL_step :
      partialDeriv a (fun q' ↦ gaugeLagrangianJet sc η γ ρ x q' v) (A x) =
        -(1 / 2 : ℝ) * ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' *
            partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) := by
    have hLfn :
        (fun q' ↦ gaugeLagrangianJet sc η γ ρ x q' v) =
          fun q' ↦ -(1 / 4 : ℝ) * ∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
            covFieldStrengthJet sc γ ρ x q' v a' b' *
              covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d' := by
      ext q'; exact gaugeLagrangianJet_def sc η γ ρ x q' v
    rw [hLfn, Dynamics.partialDeriv_const_mul]
    have hsum_d :
        ∀ a' b' c d' : Fin d,
          DifferentiableAt ℝ
            (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v a' b' *
              covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d') (A x) :=
      fun a' b' c d' ↦ (((hF_diff a' b').mul (hF_diff c d')).mul_const _).mul_const _
    rw [Dynamics.partialDeriv_finset_sum Finset.univ a
      (f := fun a' q' ↦ ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
        covFieldStrengthJet sc γ ρ x q' v a' b' *
          covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d')
      (fun a' _ ↦ DifferentiableAt.fun_sum fun b' _ ↦ DifferentiableAt.fun_sum fun c _ ↦
        DifferentiableAt.fun_sum fun d' _ ↦ hsum_d a' b' c d')]
    have hrow :
        ∀ a' : Fin d,
          partialDeriv a (fun q' ↦ ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
            covFieldStrengthJet sc γ ρ x q' v a' b' *
              covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d') (A x) =
          ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
            (partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v a' b') (A x) *
                covFieldStrength sc γ ρ A x c d' * η c a' * η b' d' +
              covFieldStrength sc γ ρ A x a' b' *
                partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) *
                η c a' * η b' d') := by
      intro a'
      rw [Dynamics.partialDeriv_finset_sum Finset.univ a
        (f := fun b' q' ↦ ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthJet sc γ ρ x q' v a' b' *
            covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d')
        (fun b' _ ↦ DifferentiableAt.fun_sum fun c _ ↦
          DifferentiableAt.fun_sum fun d' _ ↦ hsum_d a' b' c d')]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [Dynamics.partialDeriv_finset_sum Finset.univ a
        (f := fun c q' ↦ ∑ d' : Fin d,
          covFieldStrengthJet sc γ ρ x q' v a' b' *
            covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d')
        (fun c _ ↦ DifferentiableAt.fun_sum fun d' _ ↦ hsum_d a' b' c d')]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Dynamics.partialDeriv_finset_sum Finset.univ a
        (f := fun d' q' ↦
          covFieldStrengthJet sc γ ρ x q' v a' b' *
            covFieldStrengthJet sc γ ρ x q' v c d' * η c a' * η b' d')
        (fun d' _ ↦ hsum_d a' b' c d')]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [Dynamics.partialDeriv_mul a
          (f := fun q' ↦ covFieldStrengthJet sc γ ρ x q' v a' b' *
            covFieldStrengthJet sc γ ρ x q' v c d' * η c a')
          (g := fun _ ↦ η b' d')
          (((hF_diff a' b').mul (hF_diff c d')).mul_const _) (differentiableAt_const _),
        Dynamics.partialDeriv_const, mul_zero, add_zero,
        Dynamics.partialDeriv_mul a
          (f := fun q' ↦ covFieldStrengthJet sc γ ρ x q' v a' b' *
            covFieldStrengthJet sc γ ρ x q' v c d')
          (g := fun _ ↦ η c a')
          ((hF_diff a' b').mul (hF_diff c d')) (differentiableAt_const _),
        Dynamics.partialDeriv_const, mul_zero, add_zero,
        Dynamics.partialDeriv_mul a
          (f := fun q' ↦ covFieldStrengthJet sc γ ρ x q' v a' b')
          (g := fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d')
          (hF_diff a' b') (hF_diff c d'),
        covFieldStrengthJet_eval, covFieldStrengthJet_eval]
      ring
    simp_rw [hrow, Finset.sum_add_distrib]
    have h1 :
        (∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v a' b') (A x) *
            covFieldStrength sc γ ρ A x c d' * η c a' * η b' d') =
        ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' *
            partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) := by
      refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [covFieldStrengthUp_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [hη c a']
      ring
    have h2 :
        (∑ a' : Fin d, ∑ b' : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrength sc γ ρ A x a' b' *
            partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) *
            η c a' * η b' d') =
        ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' *
            partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) := by
      rw [sum_swap_12_34_d (fun a' b' c d' ↦
        covFieldStrength sc γ ρ A x a' b' *
          partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) *
          η c a' * η b' d')]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [covFieldStrengthUp_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a' _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b' _ ↦ ?_
      rw [hη d' b']
      ring
    rw [h1, h2]
    ring
  rw [hL_step]
  have hF_deriv :
      ∀ c d' : Fin d,
        partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x) =
        ∑ m : Fin d, ∑ n : Fin d,
          (partialDeriv a (fun A' ↦ ρ A' m c) (A x) * ρ (A x) n d' *
              preFieldStrength sc γ A x m n +
            ρ (A x) m c * partialDeriv a (fun A' ↦ ρ A' n d') (A x) *
              preFieldStrength sc γ A x m n +
            ρ (A x) m c * ρ (A x) n d' *
              ∑ l : Fin d,
                (partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n -
                  partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m)) := by
    intro c d'
    have hFfn :
        (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') =
          fun q' ↦ ∑ m : Fin d, ∑ n : Fin d,
            ρ q' m c * ρ q' n d' * preFieldStrengthJet sc γ x q' v m n := by
      ext q'; exact covFieldStrengthJet_def sc γ ρ x q' v c d'
    rw [hFfn, Dynamics.partialDeriv_finset_sum Finset.univ a
      (f := fun m q' ↦ ∑ n : Fin d, ρ q' m c * ρ q' n d' * preFieldStrengthJet sc γ x q' v m n)
      (fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦ ((hρ m c).mul (hρ n d')).mul (hP_diff m n))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Dynamics.partialDeriv_finset_sum Finset.univ a
      (f := fun n q' ↦ ρ q' m c * ρ q' n d' * preFieldStrengthJet sc γ x q' v m n)
      (fun n _ ↦ ((hρ m c).mul (hρ n d')).mul (hP_diff m n))]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [Dynamics.partialDeriv_mul a
        (f := fun q' ↦ ρ q' m c * ρ q' n d')
        (g := fun q' ↦ preFieldStrengthJet sc γ x q' v m n)
        ((hρ m c).mul (hρ n d')) (hP_diff m n),
      Dynamics.partialDeriv_mul a
        (f := fun q' ↦ ρ q' m c) (g := fun q' ↦ ρ q' n d') (hρ m c) (hρ n d'),
      hP_deriv m n]
    have hP_eval : preFieldStrengthJet sc γ x (A x) v m n = preFieldStrength sc γ A x m n := by
      rw [preFieldStrengthJet_def, preFieldStrength_def, liePoissonBracket_apply]
      simp only [liePoissonBivector_apply, v]
    rw [hP_eval]
    ring
  have hsum3 :
      (∑ c : Fin d, ∑ d' : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          partialDeriv a (fun q' ↦ covFieldStrengthJet sc γ ρ x q' v c d') (A x)) =
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          (partialDeriv a (fun A' ↦ ρ A' m c) (A x) * ρ (A x) n d' *
            preFieldStrength sc γ A x m n)) +
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          (ρ (A x) m c * partialDeriv a (fun A' ↦ ρ A' n d') (A x) *
            preFieldStrength sc γ A x m n)) +
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          (ρ (A x) m c * ρ (A x) n d' *
            ∑ l : Fin d,
              (partialDeriv a (fun A' ↦ γ A' l m) (A x) * v l n -
                partialDeriv a (fun A' ↦ γ A' l n) (A x) * v l m))) := by
    simp_rw [hF_deriv, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    simp only [Finset.mul_sum, mul_assoc]
  have hpart1 :
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          (partialDeriv a (fun A' ↦ ρ A' m c) (A x) * ρ (A x) n d' *
            preFieldStrength sc γ A x m n)) =
      ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
          partialDeriv a (fun A' ↦ ρ A' m d') (A x) * preFieldStrength sc γ A x n m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦
      Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    rw [covFieldStrengthUp_skew sc η γ ρ A x d' c, preFieldStrength_skew sc γ A x m n]
    ring
  have hpart2 :
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          (ρ (A x) m c * partialDeriv a (fun A' ↦ ρ A' n d') (A x) *
            preFieldStrength sc γ A x m n)) =
      ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
          partialDeriv a (fun A' ↦ ρ A' m d') (A x) * preFieldStrength sc γ A x n m := by
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
  have hpart3 := partialDeriv_gaugeLagrangianJet_q_part3 sc η γ ρ A x hAx h2 a
  rw [hsum3, hpart1, hpart2, hpart3]
  ring

/-- Divergence identity $\sum_l \partial_l K^c_l(x) = -\frac{1}{2} f^{rt}_c \mathcal{F}_{rt}(x)$
combining $\partial_a \Theta^{ab} = 0$, Eq. (2.18), and Eq. (2.19). -/
lemma sum_partialDeriv_covDerivCoeff (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h_div : IsBivectorDivergenceFree (liePoissonBivector sc))
    (h2 : SecondMasterEquationOn U γ ρ)
    (hB : ∀ b l q : Fin d, bianchiTensorB ρ ρInv (A x) b l q = sc.f l q b)
    (h_inv_mul : ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x)
    (c : Fin d) :
    (∑ l : Fin d, partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x) =
      -(1 / 2 : ℝ) * ∑ r : Fin d, ∑ t : Fin d, sc.f r t c * covFieldStrength sc γ ρ A x r t := by
  have hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x :=
    fun s ↦ (hA s).differentiableAt (by norm_num)
  have hρA_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) r s) x :=
    fun r s ↦ (hρ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hγA_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r s) x :=
    fun r s ↦ (hγ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hdA_diff : ∀ i m : Fin d, DifferentiableAt ℝ (partialDeriv i (fun z ↦ A z m)) x :=
    fun i m ↦ Dynamics.differentiableAt_partialDeriv (hA m) i
  have hsplit :
      ∀ l : Fin d,
        (fun y ↦ covDerivCoeff sc γ ρ A y l c) =
        fun y ↦ (∑ m : Fin d, γ (A y) l m * ρ (A y) m c) +
          ∑ m : Fin d, ∑ i : Fin d,
            ρ (A y) m c * liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y := by
    intro l; ext y
    rw [covDerivCoeff_def]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun m _ ↦ ?_
    · ring
    · refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h1_diff : ∀ l : Fin d,
      DifferentiableAt ℝ (fun y ↦ ∑ m : Fin d, γ (A y) l m * ρ (A y) m c) x :=
    fun l ↦ DifferentiableAt.fun_sum fun m _ ↦ (hγA_diff l m).mul (hρA_diff m c)
  have h2_diff : ∀ l : Fin d,
      DifferentiableAt ℝ (fun y ↦ ∑ m : Fin d, ∑ i : Fin d,
        ρ (A y) m c * liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y) x :=
    fun l ↦ DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun i _ ↦
      ((hρA_diff m c).mul (differentiableAt_liePoissonBivector sc i l x)).mul (hdA_diff i m)
  have hderiv_each :
      ∀ l : Fin d,
        partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x =
        partialDeriv l (fun y ↦ ∑ m : Fin d, γ (A y) l m * ρ (A y) m c) x +
          ∑ m : Fin d, ∑ i : Fin d,
            (partialDeriv l (fun y ↦ ρ (A y) m c) x * liePoissonBivector sc x i l *
                partialDeriv i (fun z ↦ A z m) x +
              ρ (A x) m c * partialDeriv l (fun y ↦ liePoissonBivector sc y i l) x *
                partialDeriv i (fun z ↦ A z m) x +
              ρ (A x) m c * liePoissonBivector sc x i l *
                partialDeriv l (partialDeriv i (fun z ↦ A z m)) x) := by
    intro l
    rw [hsplit l, Dynamics.partialDeriv_add l
      (f := fun y ↦ ∑ m : Fin d, γ (A y) l m * ρ (A y) m c)
      (g := fun y ↦ ∑ m : Fin d, ∑ i : Fin d,
        ρ (A y) m c * liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y)
      (h1_diff l) (h2_diff l)]
    congr 1
    rw [Dynamics.partialDeriv_finset_sum Finset.univ l
      (f := fun m y ↦ ∑ i : Fin d,
        ρ (A y) m c * liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y)
      (fun m _ ↦ DifferentiableAt.fun_sum fun i _ ↦
        ((hρA_diff m c).mul (differentiableAt_liePoissonBivector sc i l x)).mul (hdA_diff i m))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Dynamics.partialDeriv_finset_sum Finset.univ l
      (f := fun i y ↦
        ρ (A y) m c * liePoissonBivector sc y i l * partialDeriv i (fun z ↦ A z m) y)
      (fun i _ ↦
        ((hρA_diff m c).mul (differentiableAt_liePoissonBivector sc i l x)).mul (hdA_diff i m))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Dynamics.partialDeriv_mul l
        (f := fun y ↦ ρ (A y) m c * liePoissonBivector sc y i l)
        (g := fun y ↦ partialDeriv i (fun z ↦ A z m) y)
        ((hρA_diff m c).mul (differentiableAt_liePoissonBivector sc i l x)) (hdA_diff i m),
      Dynamics.partialDeriv_mul l
        (f := fun y ↦ ρ (A y) m c) (g := fun y ↦ liePoissonBivector sc y i l)
        (hρA_diff m c) (differentiableAt_liePoissonBivector sc i l x)]
    ring
  simp_rw [hderiv_each, Finset.sum_add_distrib]
  have hdiv_zero :
      (∑ l : Fin d, ∑ m : Fin d, ∑ i : Fin d,
        ρ (A x) m c * partialDeriv l (fun y ↦ liePoissonBivector sc y i l) x *
          partialDeriv i (fun z ↦ A z m) x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hfactor :
        (∑ l : Fin d, ρ (A x) m c * partialDeriv l (fun y ↦ liePoissonBivector sc y i l) x *
          partialDeriv i (fun z ↦ A z m) x) =
        -(ρ (A x) m c * partialDeriv i (fun z ↦ A z m) x) *
          ∑ l : Fin d, partialDeriv l (fun y ↦ liePoissonBivector sc y l i) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hskew_fun :
          (fun y ↦ liePoissonBivector sc y i l) = fun y ↦ -liePoissonBivector sc y l i := by
        ext y; exact liePoissonBivector_skew sc y i l
      rw [hskew_fun, Dynamics.partialDeriv_neg]
      ring
    rw [isBivectorDivergenceFree_iff] at h_div
    rw [hfactor, h_div x i, mul_zero]
  have hcomm_zero :
      (∑ l : Fin d, ∑ m : Fin d, ∑ i : Fin d,
        ρ (A x) m c * liePoissonBivector sc x i l *
          partialDeriv l (partialDeriv i (fun z ↦ A z m)) x) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hfac :
        (∑ l : Fin d, ∑ i : Fin d,
          ρ (A x) m c * liePoissonBivector sc x i l *
            partialDeriv l (partialDeriv i (fun z ↦ A z m)) x) =
        ρ (A x) m c *
          ∑ l : Fin d, ∑ i : Fin d,
            liePoissonBivector sc x i l * partialDeriv l (partialDeriv i (fun z ↦ A z m)) x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfac, sum_skew_symm_eq_zero
      (fun l i ↦ liePoissonBivector sc x i l)
      (fun l i ↦ partialDeriv l (partialDeriv i (fun z ↦ A z m)) x)
      (fun l i ↦ liePoissonBivector_skew sc x i l)
      (fun l i ↦ Dynamics.partialDeriv_comm (hA m) l i),
      mul_zero]
  have hpc1_sum :
      (∑ l : Fin d, ∑ m : Fin d, ∑ i : Fin d,
        partialDeriv l (fun y ↦ ρ (A y) m c) x * liePoissonBivector sc x i l *
          partialDeriv i (fun z ↦ A z m) x) =
      ∑ m : Fin d, liePoissonBracket sc (fun y ↦ A y m) (fun y ↦ ρ (A y) m c) x := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [liePoissonBracket_def, noncanonicalBracket_eq_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hdiv_zero, hcomm_zero, add_zero, add_zero, hpc1_sum,
    appendixB_poissonBracket_rho sc ρ ρInv A x hB h_inv_mul hρ hA_diff c,
    appendixB_div_gamma_rho_of_masterEquations sc γ ρ ρInv A x hAx h2 hB h_inv_mul hγ hρ hA_diff c]
  have hcombine :
      (-(1 / 2 : ℝ) * ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d, ∑ p : Fin d,
        sc.f r t c * ρ (A x) q r * ρ (A x) l t *
          (γ (A x) p q * partialDeriv p (fun y ↦ A y l) x -
            γ (A x) p l * partialDeriv p (fun y ↦ A y q) x)) +
      (-(1 / 2 : ℝ) * ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d,
        sc.f r t c * ρ (A x) q r * ρ (A x) l t *
          liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x) =
      -(1 / 2 : ℝ) * ∑ r : Fin d, ∑ t : Fin d, sc.f r t c * covFieldStrength sc γ ρ A x r t := by
    rw [← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [covFieldStrength_def, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  exact hcombine

end EulerLagrangeIntermediateDerivs

end Papers.arxiv_2304_04857
