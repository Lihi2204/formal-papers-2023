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

public import Papers.arxiv_2304_04857.EulerLagrangeDerivs

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Derivation of Eq. (2.12) and Proposition 2.2

This module completes the non-tautological Euler-Lagrange variational derivation from Section 2.1.1
of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`),
proving $\mathcal{E}_{EL}^a = \rho^a_b(A) \mathcal{E}_C^b$ (Eq. (2.12)) and deducing the
equivalence $\mathcal{E}_{EL}^a = 0 \iff \mathcal{E}_C^a = 0$ (Proposition 2.2)
together with its unconditional specialization on `universalDomain sc`.

## Main declarations

* `Papers.«arxiv-2304.04857».eulerLagrangeEOM_eq_covEOM`: Eq. (2.12), proving
  $\mathcal{E}_{EL}^a(x) = \rho^a_b(A(x)) \mathcal{E}_C^b(x)$ for admissible Lagrangian models.
* `Papers.«arxiv-2304.04857».eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero`: Proposition 2.2
 , proving $\mathcal{E}_{EL}^a = 0 \iff \mathcal{E}_C^a = 0$.
* `Papers.«arxiv-2304.04857».eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero_universal`:
  Unconditional specialization of Proposition 2.2 to the universal Poisson gauge model on
  `universalDomain sc`.

## Source correspondence

* Section 2.1.1, Proposition 2.2 & Eq. (2.12) (lines 358–374):
  `eulerLagrangeEOM_eq_covEOM`, `eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero`,
  `eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero_universal`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section EulerLagrangeDerivation

variable {d : ℕ}

private lemma sum_reorder_cdmneb_bcde_nm {ι : Type*} [Fintype ι] (g : ι → ι → ι → ι → ι → ι → ℝ) :
    (∑ c : ι, ∑ d' : ι, ∑ m : ι, ∑ n : ι, ∑ e : ι, ∑ b : ι, g c d' m n e b) =
      ∑ b : ι, ∑ c : ι, ∑ d' : ι, ∑ e : ι, ∑ n : ι, ∑ m : ι, g c d' m n e b := by
  have step_b :
      ∀ c d' m n : ι,
        (∑ e : ι, ∑ b : ι, g c d' m n e b) = ∑ b : ι, ∑ e : ι, g c d' m n e b :=
    fun _ _ _ _ ↦ Finset.sum_comm
  simp_rw [step_b]
  have step_nb :
      ∀ c d' m : ι,
        (∑ n : ι, ∑ b : ι, ∑ e : ι, g c d' m n e b) =
          ∑ b : ι, ∑ e : ι, ∑ n : ι, g c d' m n e b := by
    intro c d' m
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
  simp_rw [step_nb]
  have step_mb :
      ∀ c d' : ι,
        (∑ m : ι, ∑ b : ι, ∑ e : ι, ∑ n : ι, g c d' m n e b) =
          ∑ b : ι, ∑ e : ι, ∑ n : ι, ∑ m : ι, g c d' m n e b := by
    intro c d'
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_comm
  simp_rw [step_mb]
  have step_db :
      ∀ c : ι,
        (∑ d' : ι, ∑ b : ι, ∑ e : ι, ∑ n : ι, ∑ m : ι, g c d' m n e b) =
          ∑ b : ι, ∑ d' : ι, ∑ e : ι, ∑ n : ι, ∑ m : ι, g c d' m n e b :=
    fun _ ↦ Finset.sum_comm
  simp_rw [step_db]
  rw [Finset.sum_comm]

/-- Eq. (2.12) (line 372) for admissible Lagrangian gauge theories
($\partial_a \Theta^{ab} = 0$): the Euler-Lagrange variational derivative
$\mathcal{E}_{EL}^a = \frac{\delta S_g}{\delta A_a}$ equals $\rho^a_b(A(x)) \mathcal{E}_C^b(x)$
whenever $(\gamma, \rho)$ solves the second master equation,
$\mathcal{B}_b{}^{lq}(A(x)) = f^{lq}_b$, and $\rho^{-1}(A(x))\rho(A(x)) = \mathbb{1}$. -/
theorem eulerLagrangeEOM_eq_covEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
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
    (a : Fin d) :
    eulerLagrangeEOM sc η γ ρ A x a = ∑ b : Fin d, ρ (A x) a b * covEOM sc η γ ρ A x b := by
  have hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x :=
    fun s ↦ (hA s).differentiableAt (by norm_num)
  have hρA_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ ρ (A y) r s) x :=
    fun r s ↦ (hρ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hγA_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun y ↦ γ (A y) r s) x :=
    fun r s ↦ (hγ r s).comp x (differentiableAt_pi.mpr hA_diff)
  have hdA_diff : ∀ i m : Fin d, DifferentiableAt ℝ (partialDeriv i (fun z ↦ A z m)) x :=
    fun i m ↦ Dynamics.differentiableAt_partialDeriv (hA m) i
  have hF_diff : ∀ e f : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y e f) x := by
    intro e f
    simp only [covFieldStrength_def, liePoissonBracket_apply]
    refine DifferentiableAt.fun_sum fun m _ ↦ DifferentiableAt.fun_sum fun n _ ↦
      ((hρA_diff m e).fun_mul (hρA_diff n f)).fun_mul ?_
    refine ((DifferentiableAt.fun_sum fun l _ ↦ (hγA_diff l m).fun_mul (hdA_diff l n)).fun_sub
      (DifferentiableAt.fun_sum fun l _ ↦ (hγA_diff l n).fun_mul (hdA_diff l m))).fun_add
      (DifferentiableAt.fun_sum fun r _ ↦ DifferentiableAt.fun_sum fun s _ ↦ ?_)
    exact ((DifferentiableAt.fun_sum fun c _ ↦
      (differentiableAt_const (sc.f r s c)).fun_mul (differentiableAt_coord c x)).fun_mul
        (hdA_diff r m)).fun_mul (hdA_diff s n)
  have hFUp_diff : ∀ c d' : Fin d,
      DifferentiableAt ℝ (fun y ↦ covFieldStrengthUp sc η γ ρ A y c d') x := by
    intro c d'
    simp only [covFieldStrengthUp_def]
    exact DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun f _ ↦
      ((differentiableAt_const _).mul (hF_diff e f))
  have hK_diff : ∀ l c : Fin d, DifferentiableAt ℝ (fun y ↦ covDerivCoeff sc γ ρ A y l c) x := by
    intro l c
    simp only [covDerivCoeff_def]
    exact DifferentiableAt.fun_sum fun m _ ↦ (hρA_diff m c).mul
      ((hγA_diff l m).add (DifferentiableAt.fun_sum fun i _ ↦
        (differentiableAt_liePoissonBivector sc i l x).mul (hdA_diff i m)))
  have hmom_fun :
      ∀ l : Fin d,
        (fun y ↦ fderiv ℝ (fun v' ↦ gaugeLagrangianJet sc η γ ρ y (A y) v')
          (fun r c ↦ partialDeriv r (fun z ↦ A z c) y)
          (Pi.single l (Pi.single a (1 : ℝ)))) =
        fun y ↦ -∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d' * covDerivCoeff sc γ ρ A y l c := by
    intro l; ext y
    exact fderiv_gaugeLagrangianJet_single sc η hη γ ρ A y l a
  have hdiv_mom :
      -(∑ l : Fin d, partialDeriv l (fun y ↦
          fderiv ℝ (fun v' ↦ gaugeLagrangianJet sc η γ ρ y (A y) v')
            (fun r c ↦ partialDeriv r (fun z ↦ A z c) y)
            (Pi.single l (Pi.single a (1 : ℝ)))) x) =
      (∑ d' : Fin d, ρ (A x) a d' *
          ∑ c : Fin d, covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c d') x) +
        (∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) a d' *
            ∑ l : Fin d, partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x) +
        (∑ l : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' *
            partialDeriv l (fun y ↦ ρ (A y) a d') x * covDerivCoeff sc γ ρ A x l c) := by
    simp_rw [hmom_fun, Dynamics.partialDeriv_neg, Finset.sum_neg_distrib, neg_neg]
    have hprod :
        ∀ l : Fin d,
          partialDeriv l (fun y ↦ ∑ c : Fin d, ∑ d' : Fin d,
            covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d' *
              covDerivCoeff sc γ ρ A y l c) x =
          ∑ c : Fin d, ∑ d' : Fin d,
            (partialDeriv l (fun y ↦ covFieldStrengthUp sc η γ ρ A y c d') x * ρ (A x) a d' *
                covDerivCoeff sc γ ρ A x l c +
              covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) a d' *
                partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x +
              covFieldStrengthUp sc η γ ρ A x c d' *
                partialDeriv l (fun y ↦ ρ (A y) a d') x * covDerivCoeff sc γ ρ A x l c) := by
      intro l
      rw [Dynamics.partialDeriv_finset_sum Finset.univ l
        (f := fun c y ↦ ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d' * covDerivCoeff sc γ ρ A y l c)
        (fun c _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
          ((hFUp_diff c d').mul (hρA_diff a d')).mul (hK_diff l c))]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Dynamics.partialDeriv_finset_sum Finset.univ l
        (f := fun d' y ↦
          covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d' * covDerivCoeff sc γ ρ A y l c)
        (fun d' _ ↦ ((hFUp_diff c d').mul (hρA_diff a d')).mul (hK_diff l c))]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [Dynamics.partialDeriv_mul l
          (f := fun y ↦ covFieldStrengthUp sc η γ ρ A y c d' * ρ (A y) a d')
          (g := fun y ↦ covDerivCoeff sc γ ρ A y l c)
          ((hFUp_diff c d').mul (hρA_diff a d')) (hK_diff l c),
        Dynamics.partialDeriv_mul l
          (f := fun y ↦ covFieldStrengthUp sc η γ ρ A y c d')
          (g := fun y ↦ ρ (A y) a d')
          (hFUp_diff c d') (hρA_diff a d')]
      ring
    simp_rw [hprod, Finset.sum_add_distrib]
    have hs1 :
        (∑ l : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          partialDeriv l (fun y ↦ covFieldStrengthUp sc η γ ρ A y c d') x * ρ (A x) a d' *
            covDerivCoeff sc γ ρ A x l c) =
        ∑ d' : Fin d, ρ (A x) a d' *
          ∑ c : Fin d, covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c d') x := by
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [covDeriv_eq_sum_covDerivCoeff, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    have hs2 :
        (∑ l : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) a d' *
            partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x) =
        ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) a d' *
            ∑ l : Fin d, partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d' _ ↦ by rw [Finset.mul_sum]
    rw [hs1, hs2]
  have hsum2_eq :
      (∑ c : Fin d, ∑ d' : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) a d' *
          ∑ l : Fin d, partialDeriv l (fun y ↦ covDerivCoeff sc γ ρ A y l c) x) =
      ∑ b : Fin d, ρ (A x) a b *
        ((1 / 2 : ℝ) * ∑ c : Fin d, ∑ r : Fin d, ∑ t : Fin d,
          covFieldStrength sc γ ρ A x r t * sc.f r t c * covFieldStrengthUp sc η γ ρ A x b c) := by
    simp_rw [sum_partialDeriv_covDerivCoeff sc γ ρ ρInv A x hAx h_div h2 hB h_inv_mul hγ hρ hA]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun r _ ↦
      Finset.sum_congr rfl fun t _ ↦ ?_
    rw [covFieldStrengthUp_skew sc η γ ρ A x c b]
    ring
  have hsum3_chain :
      (∑ l : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
        covFieldStrengthUp sc η γ ρ A x c d' *
          partialDeriv l (fun y ↦ ρ (A y) a d') x * covDerivCoeff sc γ ρ A x l c) =
      (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
            γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
            partialDeriv l (fun z ↦ A z n) x) +
        (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
            partialDeriv m (fun A' ↦ ρ A' a d') (A x) * preFieldStrength sc γ A x n m) := by
    have hcomp :
        ∀ l d' : Fin d,
          partialDeriv l (fun y ↦ ρ (A y) a d') x =
            ∑ m : Fin d, partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
              partialDeriv l (fun z ↦ A z m) x :=
      fun l d' ↦ Dynamics.partialDeriv_comp_vec (hρ a d') (differentiableAt_pi.mpr hA_diff) l
    simp_rw [hcomp, covDerivCoeff_def]
    have hsplit :
        ∀ c d' : Fin d,
          (∑ l : Fin d,
            covFieldStrengthUp sc η γ ρ A x c d' *
              (∑ m : Fin d, partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                partialDeriv l (fun z ↦ A z m) x) *
              ∑ n : Fin d, ρ (A x) n c *
                (γ (A x) l n +
                  ∑ i : Fin d, liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) =
          (∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
              covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
                γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                partialDeriv l (fun z ↦ A z n) x) +
            (∑ m : Fin d, ∑ n : Fin d,
              covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
                partialDeriv m (fun A' ↦ ρ A' a d') (A x) * preFieldStrength sc γ A x n m) := by
      intro c d'
      have hterm :
          ∀ m n : Fin d,
            covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
              partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
              (preFieldStrength sc γ A x n m +
                ∑ l : Fin d, γ (A x) l m * partialDeriv l (fun z ↦ A z n) x) =
            covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
              partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
              (∑ l : Fin d, partialDeriv l (fun z ↦ A z m) x *
                (γ (A x) l n +
                  ∑ i : Fin d,
                    liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) := by
        intro m n
        congr 1
        rw [preFieldStrength_def, liePoissonBracket_apply]
        simp_rw [← liePoissonBivector_apply]
        have hpb :
            (∑ i : Fin d, ∑ l : Fin d,
              liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x *
                partialDeriv l (fun z ↦ A z m) x) =
            ∑ l : Fin d, partialDeriv l (fun z ↦ A z m) x *
              ∑ i : Fin d, liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hpb, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        have hsum_eq :
            (∑ l : Fin d,
              (γ (A x) l n * partialDeriv l (fun z ↦ A z m) x -
                γ (A x) l m * partialDeriv l (fun z ↦ A z n) x +
                partialDeriv l (fun z ↦ A z m) x *
                  ∑ i : Fin d, liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) +
              (∑ l : Fin d, γ (A x) l m * partialDeriv l (fun z ↦ A z n) x) =
            ∑ l : Fin d, partialDeriv l (fun z ↦ A z m) x *
              (γ (A x) l n +
                ∑ i : Fin d, liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
        exact hsum_eq
      have hrhs :
          (∑ l : Fin d,
            covFieldStrengthUp sc η γ ρ A x c d' *
              (∑ m : Fin d, partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                partialDeriv l (fun z ↦ A z m) x) *
              ∑ n : Fin d, ρ (A x) n c *
                (γ (A x) l n +
                  ∑ i : Fin d, liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) =
          ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
            covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
              partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
              (partialDeriv l (fun z ↦ A z m) x *
                (γ (A x) l n +
                  ∑ i : Fin d,
                    liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) := by
        have hl :
            ∀ l : Fin d,
              covFieldStrengthUp sc η γ ρ A x c d' *
                (∑ m : Fin d, partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                  partialDeriv l (fun z ↦ A z m) x) *
                ∑ n : Fin d, ρ (A x) n c *
                  (γ (A x) l n +
                    ∑ i : Fin d,
                      liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x) =
              ∑ m : Fin d, ∑ n : Fin d,
                covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
                  partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                  (partialDeriv l (fun z ↦ A z m) x *
                    (γ (A x) l n +
                      ∑ i : Fin d,
                        liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) := by
          intro l
          have hm_pull :
              ∀ n : Fin d,
                (covFieldStrengthUp sc η γ ρ A x c d' *
                    ∑ m : Fin d, partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                      partialDeriv l (fun z ↦ A z m) x) *
                  (ρ (A x) n c * (γ (A x) l n +
                    ∑ i : Fin d,
                      liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) =
                ∑ m : Fin d,
                  covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
                    partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                    (partialDeriv l (fun z ↦ A z m) x * (γ (A x) l n +
                      ∑ i : Fin d,
                        liePoissonBivector sc x i l * partialDeriv i (fun z ↦ A z n) x)) := by
            intro n
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun m _ ↦ by ring
          rw [Finset.mul_sum]
          simp_rw [hm_pull]
          exact Finset.sum_comm
        simp_rw [hl]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_comm
      rw [hrhs]
      simp_rw [← Finset.mul_sum, ← hterm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_add, Finset.mul_sum, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    simp_rw [hsplit, Finset.sum_add_distrib]
  have hsum3_plus_q :
      partialDeriv a
          (fun q' ↦ gaugeLagrangianJet sc η γ ρ x q' (fun r c ↦ partialDeriv r (fun z ↦ A z c) x))
          (A x) +
        (∑ l : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' *
            partialDeriv l (fun y ↦ ρ (A y) a d') x * covDerivCoeff sc γ ρ A x l c) =
      ∑ b : Fin d, ρ (A x) a b *
        (-(∑ c : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x d' e * sc.f b e c *
            covFieldStrengthUp sc η γ ρ A x d' c)) := by
    rw [partialDeriv_gaugeLagrangianJet_q sc η hη γ ρ A x hAx h2 hγ hρ a, hsum3_chain]
    have hdiff_cancel :
        (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
            partialDeriv m (fun A' ↦ ρ A' a d') (A x) * preFieldStrength sc γ A x n m) -
        (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
            partialDeriv a (fun A' ↦ ρ A' m d') (A x) * preFieldStrength sc γ A x n m) =
        ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
            (partialDeriv m (fun A' ↦ ρ A' a d') (A x) -
              partialDeriv a (fun A' ↦ ρ A' m d') (A x)) *
            preFieldStrength sc γ A x n m := by
      simp_rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦
        Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ by ring
    have hcalc :
        -(∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
            covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
              partialDeriv a (fun A' ↦ ρ A' m d') (A x) * preFieldStrength sc γ A x n m) -
          (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
            covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
              γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
              partialDeriv l (fun z ↦ A z n) x) +
          ((∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ l : Fin d,
              covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
                γ (A x) l m * partialDeriv m (fun A' ↦ ρ A' a d') (A x) *
                partialDeriv l (fun z ↦ A z n) x) +
            ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
              covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
                partialDeriv m (fun A' ↦ ρ A' a d') (A x) * preFieldStrength sc γ A x n m) =
        ∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
            (partialDeriv m (fun A' ↦ ρ A' a d') (A x) -
              partialDeriv a (fun A' ↦ ρ A' m d') (A x)) *
            preFieldStrength sc γ A x n m := by
      linarith [hdiff_cancel]
    rw [hcalc]
    have hB2_apply :
        ∀ c d' m n : Fin d,
          covFieldStrengthUp sc η γ ρ A x c d' * ρ (A x) n c *
              (partialDeriv m (fun A' ↦ ρ A' a d') (A x) -
                partialDeriv a (fun A' ↦ ρ A' m d') (A x)) *
              preFieldStrength sc γ A x n m =
            ∑ e : Fin d, ∑ b : Fin d,
              ρ (A x) a b *
                (covFieldStrengthUp sc η γ ρ A x c d' *
                  (ρ (A x) n c * ρ (A x) m e * preFieldStrength sc γ A x n m) *
                  sc.f e b d') := by
      intro c d' m n
      rw [appendixB_deriv_rho_antisymm sc ρ ρInv (A x) hB h_inv_mul d' m a]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    simp_rw [hB2_apply]
    have hcollapse :
        (∑ c : Fin d, ∑ d' : Fin d, ∑ m : Fin d, ∑ n : Fin d, ∑ e : Fin d, ∑ b : Fin d,
          ρ (A x) a b *
            (covFieldStrengthUp sc η γ ρ A x c d' *
              (ρ (A x) n c * ρ (A x) m e * preFieldStrength sc γ A x n m) *
              sc.f e b d')) =
        ∑ b : Fin d, ρ (A x) a b *
          ∑ c : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x c e * sc.f e b d' *
              covFieldStrengthUp sc η γ ρ A x c d' := by
      rw [sum_reorder_cdmneb_bcde_nm (fun c d' m n e b ↦
        ρ (A x) a b *
          (covFieldStrengthUp sc η γ ρ A x c d' *
            (ρ (A x) n c * ρ (A x) m e * preFieldStrength sc γ A x n m) *
            sc.f e b d'))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp_rw [← Finset.mul_sum]
      refine congrArg (ρ (A x) a b * ·) ?_
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦
        Finset.sum_congr rfl fun e _ ↦ ?_
      rw [covFieldStrength_def]
      simp_rw [preFieldStrength_def, liePoissonBracket_apply, ← liePoissonBivector_apply,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hcollapse]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    congr 1
    conv_rhs => rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [sc.skew e b d']
    ring
  rw [eulerLagrangeEOM_def, eulerLagrangeOperator_def, sub_eq_add_neg, hdiv_mom]
  have hcov_sum :
      (∑ b : Fin d, ρ (A x) a b * covEOM sc η γ ρ A x b) =
      (∑ d' : Fin d, ρ (A x) a d' *
        ∑ c : Fin d, covDeriv sc γ ρ A c (fun y ↦ covFieldStrengthUp sc η γ ρ A y c d') x) +
      (∑ b : Fin d, ρ (A x) a b *
        ((1 / 2 : ℝ) * ∑ c : Fin d, ∑ r : Fin d, ∑ t : Fin d,
          covFieldStrength sc γ ρ A x r t * sc.f r t c *
            covFieldStrengthUp sc η γ ρ A x b c)) +
      (∑ b : Fin d, ρ (A x) a b *
        (-(∑ c : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength sc γ ρ A x d' e * sc.f b e c *
            covFieldStrengthUp sc η γ ρ A x d' c))) := by
    simp_rw [covEOM_def, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hcov_sum, ← hsum2_eq, ← hsum3_plus_q]
  ring

/-- Proposition 2.2 (lines 358–374): when $(\gamma, \rho)$ solves the second master
equation with $\mathcal{B}_b{}^{lq}(A(x)) = f^{lq}_b$ and $\rho(A(x))$ invertible, and the
Poisson bivector satisfies $\partial_a \Theta^{ab} = 0$, the Euler-Lagrange variational equations
$\mathcal{E}_{EL}^a = 0$ are equivalent to the manifestly gauge-covariant equations of motion
$\mathcal{E}_C^a = 0$. -/
theorem eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h_div : IsBivectorDivergenceFree (liePoissonBivector sc))
    (h2 : SecondMasterEquationOn U γ ρ)
    (hB : ∀ b l q : Fin d, bianchiTensorB ρ ρInv (A x) b l q = sc.f l q b)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) :
    (∀ a : Fin d, eulerLagrangeEOM sc η γ ρ A x a = 0) ↔
      (∀ b : Fin d, covEOM sc η γ ρ A x b = 0) := by
  have hCE0 : ∀ a : Fin d,
      eulerLagrangeEOM sc η γ ρ A x a = ∑ b : Fin d, ρ (A x) a b * covEOM sc η γ ρ A x b :=
    fun a ↦ eulerLagrangeEOM_eq_covEOM sc η hη γ ρ ρInv A x hAx h_div h2 hB h_inv hγ hρ hA a
  simp_rw [hCE0]
  constructor
  · intro hEL b
    have hmul :
        ∑ a : Fin d, ρInv (A x) b a * ∑ c : Fin d, ρ (A x) a c * covEOM sc η γ ρ A x c = 0 := by
      simp [hEL]
    have h_inv_entry :
        ∀ c : Fin d,
          (∑ a : Fin d, ρInv (A x) b a * ρ (A x) a c) = if b = c then 1 else 0 := by
      intro c
      simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun h_inv b) c
    have hrew :
        (∑ a : Fin d, ρInv (A x) b a * ∑ c : Fin d, ρ (A x) a c * covEOM sc η γ ρ A x c) =
          covEOM sc η γ ρ A x b := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 :
          (∑ c : Fin d, ∑ a : Fin d,
            ρInv (A x) b a * (ρ (A x) a c * covEOM sc η γ ρ A x c)) =
          ∑ c : Fin d,
            (∑ a : Fin d, ρInv (A x) b a * ρ (A x) a c) * covEOM sc η γ ρ A x c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ by ring
      have h2' :
          (∑ c : Fin d,
            (∑ a : Fin d, ρInv (A x) b a * ρ (A x) a c) * covEOM sc η γ ρ A x c) =
          ∑ c : Fin d, (if b = c then (1 : ℝ) else 0) * covEOM sc η γ ρ A x c := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [h_inv_entry c]
      rw [h1, h2']
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linarith
  · intro hC a
    simp [hC]

/-- Unconditional Proposition 2.2 for the universal Poisson gauge model on
`universalDomain sc` whenever the Lie algebra is admissible (`IsAdmissibleLieStructure sc`) and
the metric $\eta$ is symmetric. -/
theorem eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero_universal {sc : LieStructureConstants d}
    (h_adm : IsAdmissibleLieStructure sc)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ p q : Fin d, η p q = η q p)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ universalDomain sc)
    (hA : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x) :
    (∀ a : Fin d, eulerLagrangeEOM sc η (universalGamma sc) (universalRho sc) A x a = 0) ↔
      (∀ b : Fin d, covEOM sc η (universalGamma sc) (universalRho sc) A x b = 0) :=
  eulerLagrangeEOM_eq_zero_iff_covEOM_eq_zero sc η hη
    (universalGamma sc) (universalRho sc) (universalRhoInv sc (universalGamma sc)) A x hAx
    ((isBivectorDivergenceFree_liePoisson_iff sc).mpr h_adm)
    (secondMasterEquationOn_universal sc)
    (universal_bianchiTensorB_eq_structureConstants sc hAx)
    (universalRhoInv_mul_universalRho sc hAx)
    (differentiableAt_universalGamma sc hAx)
    (differentiableAt_universalRho sc (A x)) hA

end EulerLagrangeDerivation

end Papers.arxiv_2304_04857
