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

public import Papers.arxiv_2304_04857.Prop1AndAppendixA

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic

/-!
# Appendix B Differential Identities for the Noether Transformation

This module formalizes Appendix B of V. G. Kupriyanov, M. A. Kurkov, and
P. Vitale, *Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics*
(`arXiv:2304.04857v2`), establishing the two key matrix-divergence identities (2.18)
and (2.19) used in Proposition 2.2 and Proposition 2.3.

## Main declarations

* `Papers.«arxiv-2304.04857».appendixB_deriv_rho_antisymm`: Appendix B, Eq. (B.2), rewriting
  $\mathcal{B}_b{}^{lq}(A) = f^{lq}_b$ as
  $\partial_A^s \rho^r_b - \partial_A^r \rho^s_b = f^{lq}_b \rho^s_l \rho^r_q$.
* `Papers.«arxiv-2304.04857».appendixB_poissonBracket_rho` and
  `Papers.«arxiv-2304.04857».universal_appendixB_poissonBracket_rho`: Eq. (2.18),
  $\{A_a, \rho^a_b\} = -\frac{1}{2} f^{rt}_b \rho^q_r \rho^l_t \{A_q, A_l\}$.
* `Papers.«arxiv-2304.04857».appendixB_div_gamma_rho_of_masterEquations`,
  `Papers.«arxiv-2304.04857».appendixB_div_gamma_rho_of_universalOn`, and
  `Papers.«arxiv-2304.04857».universal_appendixB_div_gamma_rho`: Two independent proofs of Eq.
  (2.19), $\partial_l(\gamma^l_a \rho^a_b) =
  -\frac{1}{2} f^{rt}_b \rho^q_r \rho^l_t (\gamma^p_q \partial_p A_l - \gamma^p_l \partial_p A_q)$,
  first directly from the second master equation and Eq. (B.2), and second following Appendix B
  via $\gamma \rho = \mathbb{1} + \mathrm{i}\hat{A}\rho$ and adjoint equivariance
  (`IsAdjointEquivariantMatrixOn`).

## Source correspondence

* Section 2.1.1, Eqs. (2.18)–(2.19) (lines 405–406) & Appendix B
 , Eqs. (B.1)–(2.19) (lines 887–954):
  `appendixB_deriv_rho_antisymm`, `appendixB_poissonBracket_rho`,
  `appendixB_div_gamma_rho_of_masterEquations`, `appendixB_div_gamma_rho_of_universalOn`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section AppendixBIdentities

variable {d : ℕ}

private lemma sum_rhoInv_rho_collapse (ρM ρInvM : Matrix (Fin d) (Fin d) ℝ)
    (h_inv : ρInvM * ρM = 1) (D : Fin d → Fin d → ℝ) (s r : Fin d) :
    (∑ l : Fin d, ∑ q : Fin d,
      (∑ j : Fin d, ∑ m : Fin d, ρInvM l j * D j m * ρInvM q m) * ρM s l * ρM r q) =
      D s r := by
  have hcomm : ρM * ρInvM = 1 := mul_eq_one_comm.mpr h_inv
  have hdelta : ∀ s' j : Fin d, (∑ l : Fin d, ρM s' l * ρInvM l j) = if s' = j then 1 else 0 := by
    intro s' j
    simpa [Matrix.mul_apply, Matrix.one_apply] using congr_fun (congr_fun hcomm s') j
  have hq : ∀ l : Fin d,
      (∑ q : Fin d,
        (∑ j : Fin d, ∑ m : Fin d, ρInvM l j * D j m * ρInvM q m) * ρM s l * ρM r q) =
      ∑ j : Fin d, ρM s l * ρInvM l j * D j r := by
    intro l
    have hq1 :
        (∑ q : Fin d,
          (∑ j : Fin d, ∑ m : Fin d, ρInvM l j * D j m * ρInvM q m) * ρM s l * ρM r q) =
        ∑ j : Fin d, ∑ m : Fin d,
          (ρM s l * ρInvM l j * D j m) * (∑ q : Fin d, ρM r q * ρInvM q m) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hq1]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp [hdelta r]
  simp_rw [hq]
  rw [Finset.sum_comm]
  have hl :
      (∑ j : Fin d, ∑ l : Fin d, ρM s l * ρInvM l j * D j r) =
      ∑ j : Fin d, (∑ l : Fin d, ρM s l * ρInvM l j) * D j r := by
    refine Finset.sum_congr rfl fun j _ ↦ by rw [← Finset.sum_mul]
  rw [hl]
  simp [hdelta s, ite_mul]

/-- Appendix B, Eq. (B.2) (line 909): the identity $\mathcal{B}_b{}^{lq}(A) = f^{lq}_b$ can be
rewritten as $\partial_A^s \rho^r_b - \partial_A^r \rho^s_b = f^{lq}_b \rho^s_l \rho^r_q$. -/
theorem appendixB_deriv_rho_antisymm (sc : LieStructureConstants d)
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (A : Fin d → ℝ)
    (hB : ∀ b l q : Fin d, bianchiTensorB ρ ρInv A b l q = sc.f l q b)
    (h_inv_mul : ρInv A * ρ A = 1)
    (b s r : Fin d) :
    partialDeriv s (fun A' ↦ ρ A' r b) A - partialDeriv r (fun A' ↦ ρ A' s b) A =
      ∑ l : Fin d, ∑ q : Fin d, sc.f l q b * ρ A s l * ρ A r q := by
  have hrew :
      (∑ l : Fin d, ∑ q : Fin d, sc.f l q b * ρ A s l * ρ A r q) =
      ∑ l : Fin d, ∑ q : Fin d,
        (∑ j : Fin d, ∑ m : Fin d,
          ρInv A l j *
            (partialDeriv j (fun A' ↦ ρ A' m b) A -
              partialDeriv m (fun A' ↦ ρ A' j b) A) *
            ρInv A q m) *
          ρ A s l * ρ A r q := by
    refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← hB b l q, bianchiTensorB_def]
  rw [hrew]
  exact (sum_rhoInv_rho_collapse (ρ A) (ρInv A) h_inv_mul
    (fun j m ↦ partialDeriv j (fun A' ↦ ρ A' m b) A -
      partialDeriv m (fun A' ↦ ρ A' j b) A) s r).symm

/-- Appendix B, Eq. (2.18) (line 405 and lines 889–900):
$\{A_a, \rho^a_b\} = -\frac{1}{2} f^{rt}_b (\rho^q_r \rho^l_t \{A_q, A_l\})$ whenever
$\mathcal{B}_b{}^{rt}(A) = f^{rt}_b$ and $\rho^{-1}(A)\rho(A) = \mathbb{1}$. -/
theorem appendixB_poissonBracket_rho (sc : LieStructureConstants d)
    (ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hB : ∀ b r t : Fin d, bianchiTensorB ρ ρInv (A x) b r t = sc.f r t b)
    (h_inv_mul : ρInv (A x) * ρ (A x) = 1)
    (hρ_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' a b) (A x))
    (hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x)
    (b : Fin d) :
    (∑ a : Fin d,
        liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x) =
      -(1 / 2 : ℝ) *
        ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d,
          sc.f r t b * ρ (A x) q r * ρ (A x) l t *
            liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x := by
  have hchain :
      ∀ a : Fin d,
        liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ ρ (A y) a b) x =
          ∑ s : Fin d,
            partialDeriv s (fun A' ↦ ρ A' a b) (A x) *
              liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x :=
    fun a ↦ liePoissonBracket_comp_right sc
      (fun y ↦ A y a) (fun A' ↦ ρ A' a b) A x (hρ_diff a b) hA_diff
  simp_rw [hchain]
  have hskew_half :
      (∑ a : Fin d, ∑ s : Fin d,
        partialDeriv s (fun A' ↦ ρ A' a b) (A x) *
          liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x) =
      (1 / 2 : ℝ) *
        ∑ q : Fin d, ∑ l : Fin d,
          (partialDeriv l (fun A' ↦ ρ A' q b) (A x) -
            partialDeriv q (fun A' ↦ ρ A' l b) (A x)) *
            liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x := by
    have hswap :
        (∑ a : Fin d, ∑ s : Fin d,
          partialDeriv a (fun A' ↦ ρ A' s b) (A x) *
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x) =
        -(∑ a : Fin d, ∑ s : Fin d,
          partialDeriv s (fun A' ↦ ρ A' a b) (A x) *
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [liePoissonBracket_skew sc (fun y ↦ A y s) (fun y ↦ A y a) x]
      ring
    have hsub :
        (∑ a : Fin d, ∑ s : Fin d,
          (partialDeriv s (fun A' ↦ ρ A' a b) (A x) -
            partialDeriv a (fun A' ↦ ρ A' s b) (A x)) *
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x) =
        (∑ a : Fin d, ∑ s : Fin d,
          partialDeriv s (fun A' ↦ ρ A' a b) (A x) *
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x) -
        (∑ a : Fin d, ∑ s : Fin d,
          partialDeriv a (fun A' ↦ ρ A' s b) (A x) *
            liePoissonBracket sc (fun y ↦ A y a) (fun y ↦ A y s) x) := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    linarith
  rw [hskew_half]
  have hsub_rho :
      (∑ q : Fin d, ∑ l : Fin d,
        (partialDeriv l (fun A' ↦ ρ A' q b) (A x) -
          partialDeriv q (fun A' ↦ ρ A' l b) (A x)) *
          liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x) =
      -(∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d,
        sc.f r t b * ρ (A x) q r * ρ (A x) l t *
          liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x) := by
    have h1 :
        (∑ q : Fin d, ∑ l : Fin d,
          (partialDeriv l (fun A' ↦ ρ A' q b) (A x) -
            partialDeriv q (fun A' ↦ ρ A' l b) (A x)) *
            liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x) =
        -(∑ q : Fin d, ∑ l : Fin d,
          (∑ r : Fin d, ∑ t : Fin d, sc.f r t b * ρ (A x) q r * ρ (A x) l t) *
            liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      have hanti := appendixB_deriv_rho_antisymm sc ρ ρInv (A x) hB h_inv_mul b q l
      have hneg :
          partialDeriv l (fun A' ↦ ρ A' q b) (A x) -
            partialDeriv q (fun A' ↦ ρ A' l b) (A x) =
          -(∑ r : Fin d, ∑ t : Fin d, sc.f r t b * ρ (A x) q r * ρ (A x) l t) := by
        linarith
      rw [hneg]
      ring
    rw [h1]
    congr 1
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_lhs =>
      arg 2; ext l
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    conv_lhs =>
      arg 2; ext l
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_comm
  rw [hsub_rho]
  ring

/-- Eq. (2.18) holds unconditionally on `universalDomain sc`
($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$) for the universal Poisson gauge model. -/
theorem universal_appendixB_poissonBracket_rho (sc : LieStructureConstants d)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ universalDomain sc)
    (hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x)
    (b : Fin d) :
    (∑ a : Fin d,
        liePoissonBracket sc (fun y ↦ A y a)
          (fun y ↦ universalRho sc (A y) a b) x) =
      -(1 / 2 : ℝ) *
        ∑ r : Fin d, ∑ t : Fin d, ∑ q : Fin d, ∑ l : Fin d,
          sc.f r t b * universalRho sc (A x) q r * universalRho sc (A x) l t *
            liePoissonBracket sc (fun y ↦ A y q) (fun y ↦ A y l) x :=
  appendixB_poissonBracket_rho sc (universalRho sc)
    (universalRhoInv sc (universalGamma sc)) A x
    (universal_bianchiTensorB_eq_structureConstants sc hAx)
    (universalRhoInv_mul_universalRho sc hAx)
    (differentiableAt_universalRho sc (A x)) hA_diff b

private lemma appendixB_symm_rhs (sc : LieStructureConstants d)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (b : Fin d) :
    (∑ p : Fin d, ∑ s : Fin d,
      (-∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
        sc.f q l b * γ (A x) p r * ρ (A x) r q * ρ (A x) s l) *
      partialDeriv p (fun y ↦ A y s) x) =
    -(1 / 2 : ℝ) *
      ∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x -
            γ (A x) p s * partialDeriv p (fun y ↦ A y r) x) := by
  have h1 :
      (∑ p : Fin d, ∑ s : Fin d,
        (-∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          sc.f q l b * γ (A x) p r * ρ (A x) r q * ρ (A x) s l) *
        partialDeriv p (fun y ↦ A y s) x) =
      -∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x) := by
    have hpull :
        ∀ p s : Fin d,
          (-∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
            sc.f q l b * γ (A x) p r * ρ (A x) r q * ρ (A x) s l) *
          partialDeriv p (fun y ↦ A y s) x =
          -∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
            sc.f q l b * ρ (A x) r q * ρ (A x) s l *
              (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x) := by
      intro p s
      rw [neg_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hpull, Finset.sum_neg_distrib]
    congr 1
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    conv_lhs =>
      arg 2; ext s
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    conv_lhs =>
      arg 2; ext s
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    conv_lhs =>
      arg 2; ext s
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  have h2 :
      (∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p s * partialDeriv p (fun y ↦ A y r) x)) =
      -(∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x)) := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [sc.skew l q b]
    ring
  have hsub :
      (∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x -
            γ (A x) p s * partialDeriv p (fun y ↦ A y r) x)) =
      (∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x)) -
      (∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
        sc.f q l b * ρ (A x) r q * ρ (A x) s l *
          (γ (A x) p s * partialDeriv p (fun y ↦ A y r) x)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- Direct proof of Eq. (2.19) (line 406) for any solution $(\gamma, \rho, \rho^{-1})$
of the second master equation (1.12) and Proposition 2.1
($\mathcal{B}_b{}^{lq}(A(x)) = f^{lq}_b$):
$\partial_l (\gamma^l_a \rho^a_b) = -\frac{1}{2} f^{rt}_b \rho^q_r \rho^l_t
(\gamma^p_q \partial_p A_l - \gamma^p_l \partial_p A_q)$. -/
theorem appendixB_div_gamma_rho_of_masterEquations (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (h2 : SecondMasterEquationOn U γ ρ)
    (hB : ∀ b l q : Fin d, bianchiTensorB ρ ρInv (A x) b l q = sc.f l q b)
    (h_inv_mul : ρInv (A x) * ρ (A x) = 1)
    (hγ_diff : ∀ l q : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' l q) (A x))
    (hρ_diff : ∀ q b : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' q b) (A x))
    (hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x)
    (b : Fin d) :
    (∑ p : Fin d,
        partialDeriv p (fun y ↦ ∑ q : Fin d, γ (A y) p q * ρ (A y) q b) x) =
      -(1 / 2 : ℝ) *
        ∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
          sc.f q l b * ρ (A x) r q * ρ (A x) s l *
            (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x -
              γ (A x) p s * partialDeriv p (fun y ↦ A y r) x) := by
  have hchain :
      ∀ p : Fin d,
        partialDeriv p (fun y ↦ ∑ q : Fin d, γ (A y) p q * ρ (A y) q b) x =
          ∑ s : Fin d,
            (∑ q : Fin d,
              (partialDeriv s (fun A' ↦ γ A' p q) (A x) * ρ (A x) q b +
                γ (A x) p q * partialDeriv s (fun A' ↦ ρ A' q b) (A x))) *
            partialDeriv p (fun y ↦ A y s) x := by
    intro p
    let G : (Fin d → ℝ) → ℝ := fun A' ↦ ∑ q : Fin d, γ A' p q * ρ A' q b
    have hsum_diff :
        ∀ q ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ (fun A' ↦ γ A' p q * ρ A' q b) (A x) :=
      fun q _ ↦ (hγ_diff p q).mul (hρ_diff q b)
    have hG_diff : DifferentiableAt ℝ G (A x) := DifferentiableAt.fun_sum hsum_diff
    rw [show (fun y ↦ ∑ q : Fin d, γ (A y) p q * ρ (A y) q b) = G ∘ A from rfl]
    rw [Dynamics.partialDeriv_comp_vec hG_diff (differentiableAt_pi.mpr hA_diff) p]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    dsimp only [G]
    rw [Dynamics.partialDeriv_finset_sum Finset.univ s hsum_diff]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    exact Dynamics.partialDeriv_mul s (hγ_diff p q) (hρ_diff q b)
  rw [secondMasterEquationOn_iff] at h2
  have hinner :
      ∀ p s : Fin d,
        (∑ q : Fin d,
          (partialDeriv s (fun A' ↦ γ A' p q) (A x) * ρ (A x) q b +
            γ (A x) p q * partialDeriv s (fun A' ↦ ρ A' q b) (A x))) =
        -∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          sc.f q l b * γ (A x) p r * ρ (A x) r q * ρ (A x) s l := by
    intro p s
    have hsm := h2 (A x) hAx b s p
    have hswap_sm :
        (∑ q : Fin d, partialDeriv s (fun A' ↦ γ A' p q) (A x) * ρ (A x) q b) =
        -∑ q : Fin d, γ (A x) p q * partialDeriv q (fun A' ↦ ρ A' s b) (A x) := by
      have hsplit :
          (∑ q : Fin d,
            (γ (A x) p q * partialDeriv q (fun A' ↦ ρ A' s b) (A x) +
              ρ (A x) q b * partialDeriv s (fun A' ↦ γ A' p q) (A x))) =
          (∑ q : Fin d, γ (A x) p q * partialDeriv q (fun A' ↦ ρ A' s b) (A x)) +
            ∑ q : Fin d, partialDeriv s (fun A' ↦ γ A' p q) (A x) * ρ (A x) q b := by
        rw [Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun q _ ↦ mul_comm _ _
      linarith
    rw [Finset.sum_add_distrib, hswap_sm, ← neg_eq_iff_eq_neg]
    calc
      -((-(∑ q : Fin d, γ (A x) p q * partialDeriv q (fun A' ↦ ρ A' s b) (A x))) +
          ∑ q : Fin d, γ (A x) p q * partialDeriv s (fun A' ↦ ρ A' q b) (A x))
        = ∑ q : Fin d, γ (A x) p q *
            (partialDeriv q (fun A' ↦ ρ A' s b) (A x) -
              partialDeriv s (fun A' ↦ ρ A' q b) (A x)) := by
            rw [neg_add, neg_neg, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ ↦ by ring
      _ = ∑ q : Fin d, γ (A x) p q *
            ∑ r : Fin d, ∑ l : Fin d, sc.f r l b * ρ (A x) q r * ρ (A x) s l := by
            refine Finset.sum_congr rfl fun q _ ↦ ?_
            rw [appendixB_deriv_rho_antisymm sc ρ ρInv (A x) hB h_inv_mul b q s]
      _ = ∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
            sc.f q l b * γ (A x) p r * ρ (A x) r q * ρ (A x) s l := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
  simp_rw [hchain, hinner]
  exact appendixB_symm_rhs sc γ ρ A x b

/-- Appendix B, Eq. (2.19) (line 406 and lines 905–943): derivation using
$\gamma\rho = \mathbb{1} + \mathrm{i}\hat{A}\rho$ (`universal_gamma_mul_rho`) and the adjoint
equivariance identity (`IsAdjointEquivariantMatrixOn`) on an open domain $U \ni A(x)$. -/
theorem appendixB_div_gamma_rho_of_universalOn (sc : LieStructureConstants d)
    {U : Set (Fin d → ℝ)} (hU : IsOpen U)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (hB : ∀ b l q : Fin d,
      bianchiTensorB ρ (universalRhoInv sc γ) (A x) b l q = sc.f l q b)
    (h_inv_mul_on : ∀ B ∈ U, universalRhoInv sc γ B * ρ B = 1)
    (h_adj_rho : IsAdjointEquivariantMatrixOn sc U ρ)
    (hρ_diff : ∀ q b : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' q b) (A x))
    (hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x)
    (b : Fin d) :
    (∑ p : Fin d,
        partialDeriv p (fun y ↦ ∑ q : Fin d, γ (A y) p q * ρ (A y) q b) x) =
      -(1 / 2 : ℝ) *
        ∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
          sc.f q l b * ρ (A x) r q * ρ (A x) s l *
            (γ (A x) p r * partialDeriv p (fun y ↦ A y s) x -
              γ (A x) p s * partialDeriv p (fun y ↦ A y r) x) := by
  have h_inv_mul : universalRhoInv sc γ (A x) * ρ (A x) = 1 := h_inv_mul_on (A x) hAx
  have hA_cont : ContinuousAt A x := (differentiableAt_pi.mpr hA_diff).continuousAt
  have h_near : ∀ᶠ y in nhds x, A y ∈ U := hA_cont.preimage_mem_nhds (hU.mem_nhds hAx)
  have h_eq_near :
      ∀ p : Fin d,
        (fun y ↦ ∑ q : Fin d, γ (A y) p q * ρ (A y) q b) =ᶠ[nhds x]
          fun y ↦ (1 : Matrix (Fin d) (Fin d) ℝ) p b +
            ∑ q : Fin d, adjMatrix sc (A y) p q * ρ (A y) q b := by
    intro p
    filter_upwards [h_near] with y hy
    have hmat := universal_gamma_mul_rho sc γ ρ (A y) (h_inv_mul_on (A y) hy)
    have hentry := congr_fun (congr_fun hmat p) b
    simpa [Matrix.mul_apply, Matrix.add_apply] using hentry
  have h_lhs_step :
      (∑ p : Fin d,
        partialDeriv p (fun y ↦ ∑ q : Fin d, γ (A y) p q * ρ (A y) q b) x) =
      ∑ p : Fin d, ∑ s : Fin d,
        (∑ q : Fin d,
          (sc.f s p q * ρ (A x) q b +
            adjMatrix sc (A x) p q * partialDeriv s (fun A' ↦ ρ A' q b) (A x))) *
        partialDeriv p (fun y ↦ A y s) x := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Dynamics.partialDeriv_congr_eventuallyEq p (h_eq_near p)]
    let G : (Fin d → ℝ) → ℝ :=
      fun A' ↦ (1 : Matrix (Fin d) (Fin d) ℝ) p b +
        ∑ q : Fin d, adjMatrix sc A' p q * ρ A' q b
    have hsum_diff :
        ∀ q ∈ (Finset.univ : Finset (Fin d)),
          DifferentiableAt ℝ (fun A' ↦ adjMatrix sc A' p q * ρ A' q b) (A x) :=
      fun q _ ↦ (differentiableAt_adjMatrix sc (A x) p q).mul (hρ_diff q b)
    have hG_diff : DifferentiableAt ℝ G (A x) :=
      (differentiableAt_const _).add (DifferentiableAt.fun_sum hsum_diff)
    rw [show (fun y ↦ (1 : Matrix (Fin d) (Fin d) ℝ) p b +
        ∑ q : Fin d, adjMatrix sc (A y) p q * ρ (A y) q b) = G ∘ A from rfl]
    rw [Dynamics.partialDeriv_comp_vec hG_diff (differentiableAt_pi.mpr hA_diff) p]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    congr 1
    dsimp only [G]
    rw [Dynamics.partialDeriv_add s (differentiableAt_const _) (DifferentiableAt.fun_sum hsum_diff),
      Dynamics.partialDeriv_const, zero_add,
      Dynamics.partialDeriv_finset_sum Finset.univ s hsum_diff]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Dynamics.partialDeriv_mul s (differentiableAt_adjMatrix sc (A x) p q) (hρ_diff q b),
      partialDeriv_adjMatrix]
  rw [h_lhs_step]
  rw [isAdjointEquivariantMatrixOn_iff] at h_adj_rho
  have hstep3 :
      ∀ p s : Fin d,
        (∑ q : Fin d,
          (sc.f s p q * ρ (A x) q b +
            adjMatrix sc (A x) p q * partialDeriv s (fun A' ↦ ρ A' q b) (A x))) =
        -∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d,
          sc.f q l b * γ (A x) p r * ρ (A x) r q * ρ (A x) s l := by
    intro p s
    have hB2 :
        ∀ r : Fin d,
          partialDeriv s (fun A' ↦ ρ A' r b) (A x) =
            partialDeriv r (fun A' ↦ ρ A' s b) (A x) +
              ∑ q : Fin d, ∑ l : Fin d, sc.f q l b * ρ (A x) s q * ρ (A x) r l := by
      intro r
      have h := appendixB_deriv_rho_antisymm sc ρ (universalRhoInv sc γ) (A x) hB h_inv_mul b s r
      linarith
    simp_rw [hB2]
    have hadj_rho := h_adj_rho (A x) hAx p s b
    have hsplit :
        (∑ q : Fin d,
          (sc.f s p q * ρ (A x) q b +
            adjMatrix sc (A x) p q *
              (partialDeriv q (fun A' ↦ ρ A' s b) (A x) +
                ∑ q' : Fin d, ∑ l : Fin d,
                  sc.f q' l b * ρ (A x) s q' * ρ (A x) q l))) =
        (∑ q : Fin d, sc.f s p q * ρ (A x) q b) +
          (∑ q : Fin d, adjMatrix sc (A x) p q * partialDeriv q (fun A' ↦ ρ A' s b) (A x)) +
          (∑ q : Fin d, ∑ q' : Fin d, ∑ l : Fin d,
            adjMatrix sc (A x) p q * sc.f q' l b * ρ (A x) s q' * ρ (A x) q l) := by
      simp_rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
      ring_nf
    rw [hsplit, hadj_rho]
    have hcancel :
        (∑ q : Fin d, sc.f s p q * ρ (A x) q b) +
          (∑ j : Fin d, (ρ (A x) s j * sc.f j p b + ρ (A x) j b * sc.f p s j)) =
        -∑ q : Fin d, ∑ l : Fin d,
          sc.f q l b * (if p = q then (1 : ℝ) else 0) * ρ (A x) s l := by
      rw [Finset.sum_add_distrib]
      have h1 :
          (∑ q : Fin d, sc.f s p q * ρ (A x) q b) +
            (∑ j : Fin d, ρ (A x) j b * sc.f p s j) = 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [sc.skew s p j]
        ring
      have h2 :
          (∑ j : Fin d, ρ (A x) s j * sc.f j p b) =
            -∑ q : Fin d, ∑ l : Fin d,
              sc.f q l b * (if p = q then (1 : ℝ) else 0) * ρ (A x) s l := by
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        have hite :
            (∑ q : Fin d, sc.f q l b * (if p = q then (1 : ℝ) else 0) * ρ (A x) s l) =
              sc.f p l b * ρ (A x) s l := by
          simp [ite_mul]
        rw [hite, sc.skew p l b]
        ring
      linarith
    have hcomb :
        (∑ q : Fin d, sc.f s p q * ρ (A x) q b) +
          (∑ j : Fin d, (ρ (A x) s j * sc.f j p b + ρ (A x) j b * sc.f p s j)) +
          (∑ q : Fin d, ∑ q' : Fin d, ∑ l : Fin d,
            adjMatrix sc (A x) p q * sc.f q' l b * ρ (A x) s q' * ρ (A x) q l) =
        -∑ q : Fin d, ∑ l : Fin d,
          sc.f q l b *
            ((if p = q then (1 : ℝ) else 0) +
              ∑ r : Fin d, adjMatrix sc (A x) p r * ρ (A x) r q) *
            ρ (A x) s l := by
      rw [hcancel]
      have hreord :
          (∑ q : Fin d, ∑ q' : Fin d, ∑ l : Fin d,
            adjMatrix sc (A x) p q * sc.f q' l b * ρ (A x) s q' * ρ (A x) q l) =
          -∑ q : Fin d, ∑ l : Fin d,
            sc.f q l b * (∑ r : Fin d, adjMatrix sc (A x) p r * ρ (A x) r q) *
              ρ (A x) s l := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        conv_lhs =>
          arg 2; ext q'
          rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [sc.skew l q b]
        ring
      rw [hreord]
      simp_rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hcomb]
    have hmat := universal_gamma_mul_rho sc γ ρ (A x) h_inv_mul
    congr 1
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hentry := congr_fun (congr_fun hmat p) q
    have hgam :
        (if p = q then (1 : ℝ) else 0) +
          ∑ r : Fin d, adjMatrix sc (A x) p r * ρ (A x) r q =
        ∑ r : Fin d, γ (A x) p r * ρ (A x) r q := by
      simpa [Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply] using hentry.symm
    rw [hgam]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ by ring
  simp_rw [hstep3]
  exact appendixB_symm_rhs sc γ ρ A x b

/-- Eq. (2.19) holds unconditionally on `universalDomain sc`
($\|\mathrm{i}\hat{A}\|_\infty < 2\pi$) for the concrete universal Poisson gauge model. -/
theorem universal_appendixB_div_gamma_rho (sc : LieStructureConstants d)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ universalDomain sc)
    (hA_diff : ∀ s : Fin d, DifferentiableAt ℝ (fun y ↦ A y s) x)
    (b : Fin d) :
    (∑ p : Fin d,
        partialDeriv p (fun y ↦ ∑ q : Fin d,
          universalGamma sc (A y) p q * universalRho sc (A y) q b) x) =
      -(1 / 2 : ℝ) *
        ∑ q : Fin d, ∑ l : Fin d, ∑ r : Fin d, ∑ s : Fin d, ∑ p : Fin d,
          sc.f q l b * universalRho sc (A x) r q * universalRho sc (A x) s l *
            (universalGamma sc (A x) p r * partialDeriv p (fun y ↦ A y s) x -
              universalGamma sc (A x) p s * partialDeriv p (fun y ↦ A y r) x) :=
  appendixB_div_gamma_rho_of_universalOn sc (isOpen_universalDomain_set sc)
    (universalGamma sc) (universalRho sc) A x hAx
    (universal_bianchiTensorB_eq_structureConstants sc hAx)
    (fun _ hB ↦ universalRhoInv_mul_universalRho sc hB)
    ((isAdjointEquivariantMatrix_universalRho sc).on (universalDomain sc))
    (differentiableAt_universalRho sc (A x)) hA_diff b

end AppendixBIdentities

end Papers.arxiv_2304_04857
