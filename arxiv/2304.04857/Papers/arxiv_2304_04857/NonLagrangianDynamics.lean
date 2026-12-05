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

public import Papers.arxiv_2304_04857.CovDerivCommutator
public import Papers.arxiv_2304_04857.NoetherAndAppendixB

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Lagrangian Dynamics, Natural Equations Obstruction, and Generalised Equations of Motion

This module formalizes Section 2.2, Eq. (2.36), and Section
2.3 of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».classicalFieldStrengthUp` and
  `Papers.«arxiv-2304.04857».maxwellEOM`: The raised classical field strength $F^{ab}$ and
  dynamical Maxwell equations $\mathcal{E}_{\mathrm{Maxwell}}^a = \partial_b F^{ba}$
  (Eq. (2.26)).
* `Papers.«arxiv-2304.04857».maxwell_noether_identity`: Unconditional classical Maxwell Noether
  identity $\partial_a \mathcal{E}_{\mathrm{Maxwell}}^a = 0$ for every $C^3$ gauge potential
  (Eq. (2.36)).
* `Papers.«arxiv-2304.04857».naturalEOM`: The natural equations of motion
  $\mathcal{E}_N^a = \mathcal{D}_b \mathcal{F}^{ba}$ (Eq. (2.27)).
* `Papers.«arxiv-2304.04857».naturalEOM_onShell_commutator`,
  `Papers.«arxiv-2304.04857».naturalEOM_onShell_constraint`,
  `Papers.«arxiv-2304.04857».naturalEOMClassicalConstraint`, and
  `Papers.«arxiv-2304.04857».maxwell_solution_violates_naturalEOMClassicalConstraint`: The on-shell
  commutator relation $[\mathcal{D}_a, \mathcal{D}_b]\mathcal{F}^{ab} = 0$ (Eq. (2.28)),
  the deformed constraint $\mathcal{F}_{ad} f^{de}_b \mathcal{D}_e \mathcal{F}^{ab} = 0$
  (Eq. (2.29)), the nonlinear classical limit constraint
  $F_{ad} \hat{f}^{de}_b \partial_e F^{ab} = 0$ (Eq. (2.32)), and an explicit smooth
  solution of the classical Maxwell equations violating Eq. (2.32).
* `Papers.«arxiv-2304.04857».genEOM` and
  `Papers.«arxiv-2304.04857».GeneralisedNoetherIdentity`: The two-parameter family of generalised
  equations of motion $\mathcal{E}_G^a$ (Eq. (2.37)) and generalised Noether identity
  (Eq. (2.38)).

## Source correspondence

* Section 2.2, Eq. (2.26) (line 454): `classicalFieldStrengthUp`, `maxwellEOM`
* Section 2.2.1, Eq. (2.27) (line 460): `naturalEOM`
* Section 2.2.1, Eqs. (2.28)–(2.32) (lines 467–491):
  `naturalEOM_onShell_commutator`, `naturalEOM_onShell_constraint`,
  `naturalEOMClassicalConstraint`, `naturalEOM_classical_limit_constraint`,
  `maxwell_solution_violates_naturalEOMClassicalConstraint`
* Section 2.2.2, Eq. (2.36) (line 525): `maxwell_noether_identity`, `covEOM_zero_id`
* Section 2.3, Eqs. (2.37)–(2.38) (lines 547–554):
  `genEOM`, `GeneralisedNoetherIdentity`, `genEOM_zero_params`, `genEOM_zero_id`,
  `genEOM_eq_covEOM_of_admissible`, `generalisedNoetherIdentity_iff_of_admissible`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section ClassicalMaxwellAndNaturalEOM

variable {d : ℕ}

private lemma sum_comm_23 {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℝ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ a : α, ∑ c : γ, ∑ b : β, f a b c :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm

/-- The index-raised classical field strength
$F^{ab}(x) = \eta^{ac} \eta^{bd} F_{cd}(x)$ (Eq. (2.26), line 454). -/
noncomputable def classicalFieldStrengthUp (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) : ℝ :=
  ∑ c : Fin d, ∑ d' : Fin d,
    η a c * η b d' * classicalFieldStrength A x c d'

lemma classicalFieldStrengthUp_def (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    classicalFieldStrengthUp η A x a b =
      ∑ c : Fin d, ∑ d' : Fin d,
        η a c * η b d' * classicalFieldStrength A x c d' := by
  rw [classicalFieldStrengthUp]

theorem classicalFieldStrengthUp_skew (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a b : Fin d) :
    classicalFieldStrengthUp η A x a b = -classicalFieldStrengthUp η A x b a := by
  rw [classicalFieldStrengthUp_def, classicalFieldStrengthUp_def, ← Finset.sum_neg_distrib,
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun d' _ ↦ ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [classicalFieldStrength_skew A x d' c]
  ring

@[simp]
theorem classicalFieldStrengthUp_self (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    classicalFieldStrengthUp η A x a a = 0 := by
  have h := classicalFieldStrengthUp_skew η A x a a
  linarith

/-- If $A$ is $C^{n+1}$ at $x$, then the classical field strength $F_{ab}$ is $C^n$ at $x$. -/
theorem contDiffAt_classicalFieldStrength (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (n : WithTop ℕ∞) (hA : ∀ i : Fin d, ContDiffAt ℝ (n + 1) (fun y ↦ A y i) x)
    (a b : Fin d) :
    ContDiffAt ℝ n (fun y ↦ classicalFieldStrength A y a b) x := by
  have hfun :
      (fun y ↦ classicalFieldStrength A y a b) =
        fun y ↦ partialDeriv a (fun z ↦ A z b) y - partialDeriv b (fun z ↦ A z a) y := by
    ext y
    exact classicalFieldStrength_def A y a b
  rw [hfun]
  exact (contDiffAt_partialDeriv (hA b) a).sub (contDiffAt_partialDeriv (hA a) b)

/-- If $A$ is $C^{n+1}$ at $x$, then the raised classical field strength $F^{ab}$ is $C^n$ at
$x$. -/
theorem contDiffAt_classicalFieldStrengthUp (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (n : WithTop ℕ∞)
    (hA : ∀ i : Fin d, ContDiffAt ℝ (n + 1) (fun y ↦ A y i) x) (a b : Fin d) :
    ContDiffAt ℝ n (fun y ↦ classicalFieldStrengthUp η A y a b) x := by
  have hfun :
      (fun y ↦ classicalFieldStrengthUp η A y a b) =
        fun y ↦ ∑ c : Fin d, ∑ d' : Fin d,
          η a c * η b d' * classicalFieldStrength A y c d' := by
    ext y
    exact classicalFieldStrengthUp_def η A y a b
  rw [hfun]
  exact ContDiffAt.sum fun c _ ↦ ContDiffAt.sum fun d' _ ↦
    contDiffAt_const.mul (contDiffAt_classicalFieldStrength A x n hA c d')

/-- The classical Maxwell equations of motion operator
$\mathcal{E}_{\mathrm{Maxwell}}^a(x) := \partial_b F^{ba}(x)$
(Eq. (2.26), line 454). -/
noncomputable def maxwellEOM (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ b : Fin d, partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b a) x

lemma maxwellEOM_def (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    maxwellEOM η A x a =
      ∑ b : Fin d, partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b a) x := by
  rw [maxwellEOM]

/-- The commutative Maxwell Noether identity
$\partial_a \mathcal{E}_{\mathrm{Maxwell}}^a = 0$ (Eq. (2.36), line 525), proved
unconditionally for every $C^3$ gauge potential $A$. -/
theorem maxwell_noether_identity (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    ∑ a : Fin d, partialDeriv a (fun y ↦ maxwellEOM η A y a) x = 0 := by
  have hFUp_c2 :
      ∀ b c : Fin d, ContDiffAt ℝ 2 (fun y ↦ classicalFieldStrengthUp η A y b c) x :=
    fun b c ↦ contDiffAt_classicalFieldStrengthUp η A x 2
      (fun i ↦ by simpa [show (2 : WithTop ℕ∞) + 1 = 3 from by norm_num] using hA i) b c
  have hF_diff :
      ∀ b c : Fin d,
        DifferentiableAt ℝ (partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b c)) x :=
    fun b c ↦ Dynamics.differentiableAt_partialDeriv (hFUp_c2 b c) b
  have hF_comm :
      ∀ a b : Fin d,
        partialDeriv a (partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b a)) x =
          partialDeriv b (partialDeriv a (fun y ↦ classicalFieldStrengthUp η A y b a)) x :=
    fun a b ↦ Dynamics.partialDeriv_comm (hFUp_c2 b a) a b
  have hsum :
      (∑ a : Fin d, partialDeriv a (fun y ↦ maxwellEOM η A y a) x) =
        ∑ a : Fin d, ∑ b : Fin d,
          partialDeriv a (partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b a)) x := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrew :
        (fun y ↦ maxwellEOM η A y a) =
          fun y ↦ ∑ b : Fin d,
            partialDeriv b (fun z ↦ classicalFieldStrengthUp η A z b a) y := by
      ext y; exact maxwellEOM_def η A y a
    rw [hrew]
    exact Dynamics.partialDeriv_finset_sum Finset.univ a (fun b _ ↦ hF_diff b a)
  rw [hsum]
  have hswap :
      (∑ a : Fin d, ∑ b : Fin d,
        partialDeriv a (partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b a)) x) =
      -(∑ a : Fin d, ∑ b : Fin d,
        partialDeriv a (partialDeriv b (fun y ↦ classicalFieldStrengthUp η A y b a)) x) := by
    nth_rw 1 [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hF_comm a b]
    have hfun :
        (fun y ↦ classicalFieldStrengthUp η A y b a) =
          fun y ↦ -classicalFieldStrengthUp η A y a b := by
      ext y
      exact classicalFieldStrengthUp_skew η A y b a
    have h1 :
        partialDeriv a (fun y ↦ -classicalFieldStrengthUp η A y a b) =
          fun y ↦ -partialDeriv a (fun z ↦ classicalFieldStrengthUp η A z a b) y := by
      ext y
      exact Dynamics.partialDeriv_neg a (fun z ↦ classicalFieldStrengthUp η A z a b) y
    rw [hfun, h1, Dynamics.partialDeriv_neg]
  linarith

/-- The natural equations of motion operator
$\mathcal{E}_N^a(x) := \mathcal{D}_b \mathcal{F}^{ba}(x)$
(Eq. (2.27), line 460). -/
noncomputable def naturalEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  ∑ b : Fin d, covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a) x

lemma naturalEOM_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    naturalEOM sc η γ ρ A x a =
      ∑ b : Fin d, covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a) x := by
  rw [naturalEOM]

/-- In the commutative limit ($f^{ab}_c = 0$, $\gamma = \mathbb{1}$, $\rho = \mathbb{1}$), the
natural equations of motion $\mathcal{E}_N^a$ reduce to the classical Maxwell equations
$\mathcal{E}_{\mathrm{Maxwell}}^a$. -/
@[simp]
theorem naturalEOM_zero_id (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    naturalEOM (LieStructureConstants.zero d) η
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) A x a =
      maxwellEOM η A x a := by
  rw [naturalEOM_def, maxwellEOM_def]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfun :
      (fun y ↦ covFieldStrengthUp (LieStructureConstants.zero d) η
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
        (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) A y b a) =
      (fun y ↦ classicalFieldStrengthUp η A y b a) := by
    ext y
    rw [covFieldStrengthUp_def, classicalFieldStrengthUp_def]
    simp
  rw [hfun, covDeriv_zero_id]

/-- Contracting $\mathcal{E}_N^a = \mathcal{D}_b \mathcal{F}^{ba}$ with $\mathcal{D}_a$ gives
$\mathcal{D}_a \mathcal{E}_N^a = -\frac{1}{2} [\mathcal{D}_a, \mathcal{D}_b]\mathcal{F}^{ab}$. -/
theorem covDeriv_naturalEOM_eq_neg_half_commutator (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hDF_diff : ∀ a b : Fin d,
      DifferentiableAt ℝ
        (covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a)) x) :
    (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ naturalEOM sc η γ ρ A y a) x) =
      -(1 / 2 : ℝ) *
        ∑ a : Fin d, ∑ b : Fin d,
          covDerivCommutator sc γ ρ A a b
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x := by
  have hsum :
      (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ naturalEOM sc η γ ρ A y a) x) =
        ∑ a : Fin d, ∑ b : Fin d,
          covDeriv sc γ ρ A a
            (covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a)) x := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hrew :
        (fun y ↦ naturalEOM sc η γ ρ A y a) =
          fun y ↦ ∑ b : Fin d,
            covDeriv sc γ ρ A b (fun z ↦ covFieldStrengthUp sc η γ ρ A z b a) y := by
      ext y; exact naturalEOM_def sc η γ ρ A y a
    rw [hrew]
    exact covDeriv_sum Finset.univ sc γ ρ A a
      (fun b y ↦ covDeriv sc γ ρ A b (fun z ↦ covFieldStrengthUp sc η γ ρ A z b a) y) x
      (fun b _ ↦ hDF_diff a b)
  rw [hsum]
  simp_rw [covDerivCommutator_def]
  have h1 :
      (∑ a : Fin d, ∑ b : Fin d,
        covDeriv sc γ ρ A a
          (covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a)) x) =
      -(∑ a : Fin d, ∑ b : Fin d,
        covDeriv sc γ ρ A a
          (covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b)) x) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hfun :
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a) =
          fun y ↦ (-1 : ℝ) * covFieldStrengthUp sc η γ ρ A y a b := by
      ext y; rw [covFieldStrengthUp_skew]; ring
    have hD1 :
        covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a) =
          fun y ↦ (-1 : ℝ) *
            covDeriv sc γ ρ A b (fun z ↦ covFieldStrengthUp sc η γ ρ A z a b) y := by
      ext y; rw [hfun, covDeriv_const_mul]
    rw [hD1, covDeriv_const_mul]
    ring
  have h2 :
      (∑ a : Fin d, ∑ b : Fin d,
        covDeriv sc γ ρ A b
          (covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b)) x) =
      -(∑ a : Fin d, ∑ b : Fin d,
        covDeriv sc γ ρ A a
          (covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b)) x) := by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hfun :
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) =
          fun y ↦ (-1 : ℝ) * covFieldStrengthUp sc η γ ρ A y b a := by
      ext y; rw [covFieldStrengthUp_skew]; ring
    have hD1 :
        covDeriv sc γ ρ A a (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) =
          fun y ↦ (-1 : ℝ) *
            covDeriv sc γ ρ A a (fun z ↦ covFieldStrengthUp sc η γ ρ A z b a) y := by
      ext y; rw [hfun, covDeriv_const_mul]
    rw [hD1, covDeriv_const_mul]
    ring
  simp_rw [Finset.sum_sub_distrib]
  linarith

/-- Eq. (2.28) (line 467): on shell ($\mathcal{D}_a \mathcal{E}_N^a = 0$), the natural
equations of motion require $[\mathcal{D}_a, \mathcal{D}_b]\mathcal{F}^{ab} = 0$. -/
theorem naturalEOM_onShell_commutator (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x)
    (h_onShell : ∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ naturalEOM sc η γ ρ A y a) x = 0) :
    ∑ a : Fin d, ∑ b : Fin d,
      covDerivCommutator sc γ ρ A a b
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x = 0 := by
  have hDF_diff :
      ∀ a b : Fin d,
        DifferentiableAt ℝ
          (covDeriv sc γ ρ A b (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a)) x :=
    fun a b ↦ differentiableAt_covDeriv_covFieldStrengthUp sc η γ ρ A x hγ hρ hA b a
  have h := covDeriv_naturalEOM_eq_neg_half_commutator sc η γ ρ A x hDF_diff
  linarith

/-- For a symmetric metric $\eta^{ab} = \eta^{ba}$, the contracted Poisson bracket
$\sum_{a,b} \{\mathcal{F}_{ab}, \mathcal{F}^{ab}\}$ vanishes identically by skew-symmetry of the
Poisson bracket and symmetry of $\eta^{ac}\eta^{bd}$ under $(a,b) \leftrightarrow (c,d)$. -/
theorem sum_liePoissonBracket_covFieldStrength_up_eq_zero (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hF_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x) :
    ∑ a : Fin d, ∑ b : Fin d,
      liePoissonBracket sc
        (fun y ↦ covFieldStrength sc γ ρ A y a b)
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x = 0 := by
  have hexpand :
      (∑ a : Fin d, ∑ b : Fin d,
        liePoissonBracket sc
          (fun y ↦ covFieldStrength sc γ ρ A y a b)
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
        η a c * η b d' *
          liePoissonBracket sc
            (fun y ↦ covFieldStrength sc γ ρ A y a b)
            (fun y ↦ covFieldStrength sc γ ρ A y c d') x := by
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hfun_up :
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) =
          fun y ↦ ∑ c : Fin d, ∑ d' : Fin d,
            η a c * η b d' * covFieldStrength sc γ ρ A y c d' := by
      ext y; exact covFieldStrengthUp_def sc η γ ρ A y a b
    have hderiv :
        ∀ j : Fin d,
          partialDeriv j (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x =
            ∑ c : Fin d, ∑ d' : Fin d,
              η a c * η b d' * partialDeriv j (fun y ↦ covFieldStrength sc γ ρ A y c d') x := by
      intro j
      rw [hfun_up, Dynamics.partialDeriv_finset_sum Finset.univ j]
      · refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Dynamics.partialDeriv_finset_sum Finset.univ j]
        · refine Finset.sum_congr rfl fun d' _ ↦ ?_
          exact Dynamics.partialDeriv_const_mul j _ _ x
        · intro d' _; exact (differentiableAt_const _).mul (hF_diff c d')
      · intro c _
        exact DifferentiableAt.fun_sum fun d' _ ↦ (differentiableAt_const _).mul (hF_diff c d')
    simp_rw [liePoissonBracket_apply, hderiv, Finset.mul_sum]
    rw [sum_comm_23, Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sum_comm_23, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d' _ ↦ ?_
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexpand]
  have hneg :
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
        η a c * η b d' *
          liePoissonBracket sc
            (fun y ↦ covFieldStrength sc γ ρ A y a b)
            (fun y ↦ covFieldStrength sc γ ρ A y c d') x) =
      -(∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, ∑ d' : Fin d,
        η a c * η b d' *
          liePoissonBracket sc
            (fun y ↦ covFieldStrength sc γ ρ A y a b)
            (fun y ↦ covFieldStrength sc γ ρ A y c d') x) := by
    change
      (∑ c : Fin d, ∑ d' : Fin d, ∑ a : Fin d, ∑ b : Fin d,
        η c a * η d' b *
          liePoissonBracket sc
            (fun y ↦ covFieldStrength sc γ ρ A y c d')
            (fun y ↦ covFieldStrength sc γ ρ A y a b) x) = _
    simp_rw [← Finset.sum_neg_distrib]
    rw [sum_comm_23, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm_23, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d' _ ↦ ?_
    rw [hη c a, hη d' b,
      liePoissonBracket_skew sc
        (fun y ↦ covFieldStrength sc γ ρ A y c d')
        (fun y ↦ covFieldStrength sc γ ρ A y a b) x]
    ring
  linarith

/-- Contracting the covariant-derivative commutator identity (2.6) on $\mathcal{F}^{ab}$
yields $[\mathcal{D}_a, \mathcal{D}_b]\mathcal{F}^{ab} =
2 \mathcal{F}_{ad} f^{de}_b \mathcal{D}_e \mathcal{F}^{ab}$
(used to derive Eq. (2.29) on line 474 and Eq. (D.2) on line 990). -/
theorem sum_covDerivCommutator_covFieldStrengthUp (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hF_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x)
    (hComm : ∀ a b : Fin d,
      covDerivCommutator sc γ ρ A a b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x =
        liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b)
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x +
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
              covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
          (∑ d' : Fin d, ∑ e : Fin d,
            covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
              covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x)) :
    (∑ a : Fin d, ∑ b : Fin d,
        covDerivCommutator sc γ ρ A a b
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
      2 * ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
          covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x := by
  have h1 :
      (∑ a : Fin d, ∑ b : Fin d,
        covDerivCommutator sc γ ρ A a b
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
      (∑ a : Fin d, ∑ b : Fin d,
        liePoissonBracket sc
          (fun y ↦ covFieldStrength sc γ ρ A y a b)
          (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) +
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
          covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
          covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) := by
    simp_rw [hComm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, sum_liePoissonBracket_covFieldStrength_up_eq_zero sc η hη γ ρ A x hF_diff, zero_add]
  have hswap :
      (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
          covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) =
      -(∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
          covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    have hfun :
        (fun y ↦ covFieldStrengthUp sc η γ ρ A y b a) =
          fun y ↦ (-1 : ℝ) * covFieldStrengthUp sc η γ ρ A y a b := by
      ext y; rw [covFieldStrengthUp_skew]; ring
    rw [hfun, covDeriv_const_mul]
    ring
  linarith

/-- Eq. (2.29) (line 474): unconditionally for any $(\gamma, \rho, \rho^{-1})$ solving the
master equations on $U \ni A(x)$ with $\mathcal{B}_b{}^{de}(A(x)) = f^{de}_b$, any on-shell
solution of the natural equations of motion ($\mathcal{D}_a \mathcal{E}_N^a = 0$) must satisfy the
additional constraint $\mathcal{F}_{ad} f^{de}_b \mathcal{D}_e \mathcal{F}^{ab} = 0$. -/
theorem naturalEOM_onShell_constraint (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ) (hη : ∀ a b : Fin d, η a b = η b a)
    {U : Set (Fin d → ℝ)}
    (γ ρ ρInv : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (hAx : A x ∈ U)
    (hM : MasterEquationsOn sc U γ ρ)
    (hB : ∀ b d' e : Fin d, bianchiTensorB ρ ρInv (A x) b d' e = sc.f d' e b)
    (h_inv : ρInv (A x) * ρ (A x) = 1)
    (hγ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ γ A' r s) (A x))
    (hρ : ∀ r s : Fin d, ContDiffAt ℝ 2 (fun A' ↦ ρ A' r s) (A x))
    (hA : ∀ i : Fin d, ContDiffAt ℝ 3 (fun y ↦ A y i) x)
    (h_onShell : ∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ naturalEOM sc η γ ρ A y a) x = 0) :
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
      covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
        covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x = 0 := by
  have h1 := naturalEOM_onShell_commutator sc η γ ρ A x hγ hρ hA h_onShell
  have hγ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ γ A' r s) (A x) :=
    fun r s ↦ (hγ r s).differentiableAt (by simp)
  have hρ_diff : ∀ r s : Fin d, DifferentiableAt ℝ (fun A' ↦ ρ A' r s) (A x) :=
    fun r s ↦ (hρ r s).differentiableAt (by simp)
  have hA_c2 : ∀ i : Fin d, ContDiffAt ℝ 2 (fun y ↦ A y i) x :=
    fun i ↦ (hA i).of_le (by norm_num)
  have hF_diff : ∀ a b : Fin d, DifferentiableAt ℝ (fun y ↦ covFieldStrength sc γ ρ A y a b) x :=
    fun a b ↦ differentiableAt_covFieldStrength sc γ ρ A x hγ_diff hρ_diff hA_c2 a b
  have hComm :
      ∀ a b : Fin d,
        covDerivCommutator sc γ ρ A a b (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x =
          liePoissonBracket sc (fun y ↦ covFieldStrength sc γ ρ A y a b)
            (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x +
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x a d' * sc.f d' e b *
                covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) -
            (∑ d' : Fin d, ∑ e : Fin d,
              covFieldStrength sc γ ρ A x b d' * sc.f d' e a *
                covDeriv sc γ ρ A e (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x) := by
    intro a b
    have hFUp_c2 : ContDiffAt ℝ 2 (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x :=
      contDiffAt_covFieldStrengthUp sc η γ ρ A x 2 hγ hρ
        (fun i ↦ by simpa [show (2 : WithTop ℕ∞) + 1 = 3 from by norm_num] using hA i) a b
    exact covDerivCommutatorIdentityAt_of_masterEquations sc γ ρ ρInv A
      (fun y ↦ covFieldStrengthUp sc η γ ρ A y a b) x hAx hM.first hM.second h_inv hB
      hγ_diff hρ_diff hA_c2 hFUp_c2 a b
  have h2 := sum_covDerivCommutator_covFieldStrengthUp sc η hη γ ρ A x hF_diff hComm
  linarith

/-- The nonlinear classical constraint $F_{ad} \hat{f}^{de}_b \partial_e F^{ab} = 0$
arising in the commutative limit $\lambda \to 0$ of the natural equations of motion
(Eq. (2.32), line 489). -/
noncomputable def naturalEOMClassicalConstraint (sc_hat : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
    classicalFieldStrength A x a d' * sc_hat.f d' e b *
      partialDeriv e (fun y ↦ classicalFieldStrengthUp η A y a b) x

lemma naturalEOMClassicalConstraint_def (sc_hat : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    naturalEOMClassicalConstraint sc_hat η A x =
      ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        classicalFieldStrength A x a d' * sc_hat.f d' e b *
          partialDeriv e (fun y ↦ classicalFieldStrengthUp η A y a b) x := by
  rw [naturalEOMClassicalConstraint]

private lemma tendsto_finset_sum' {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (F : Filter ℝ) (g : ι → ℝ)
    (hf : ∀ i ∈ s, Filter.Tendsto (f i) F (nhds (g i))) :
    Filter.Tendsto (fun x ↦ ∑ i ∈ s, f i x) F (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact tendsto_const_nhds
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Passing to the limit $\lambda \to 0$ in Eq. (2.29) with rescaled structure constants
$f^{ab}_c = \lambda \hat{f}^{ab}_c$ under the on-shell convergence (2.31) yields the
nonlinear constraint $F_{ad} \hat{f}^{de}_b \partial_e F^{ab} = 0$ (Eq. (2.32),
lines 476–490). -/
theorem naturalEOM_classical_limit_constraint (sc_hat : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : ℝ → (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (A₀ : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ)
    (h_bug1 : ∀ lam ≠ (0 : ℝ),
      ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a d' *
          (sc_hat.smul lam).f d' e b *
          covDeriv (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) e
            (fun y ↦ covFieldStrengthUp (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) y a b) x = 0)
    (hlim_F : ∀ a d' : Fin d,
      Filter.Tendsto
        (fun lam ↦ covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a d')
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (classicalFieldStrength A₀ x a d')))
    (hlim_DF : ∀ a b e : Fin d,
      Filter.Tendsto
        (fun lam ↦ covDeriv (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) e
          (fun y ↦ covFieldStrengthUp (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) y a b) x)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (partialDeriv e (fun y ↦ classicalFieldStrengthUp η A₀ y a b) x))) :
    naturalEOMClassicalConstraint sc_hat η A₀ x = 0 := by
  let S : ℝ → ℝ := fun lam ↦
    ∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
      covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a d' *
        sc_hat.f d' e b *
        covDeriv (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) e
          (fun y ↦ covFieldStrengthUp (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) y a b) x
  have hS_zero : ∀ lam ≠ (0 : ℝ), S lam = 0 := by
    intro lam hlam
    have h := h_bug1 lam hlam
    have hfactor :
        (∑ a : Fin d, ∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
          covFieldStrength (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) x a d' *
            (sc_hat.smul lam).f d' e b *
            covDeriv (sc_hat.smul lam) (γ lam) (ρ lam) (A lam) e
              (fun y ↦ covFieldStrengthUp (sc_hat.smul lam) η (γ lam) (ρ lam) (A lam) y a b) x) =
        lam * S lam := by
      dsimp only [S]
      simp only [LieStructureConstants.smul_f]
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      refine Finset.sum_congr rfl fun d' _ ↦ Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hfactor] at h
    exact (mul_eq_zero.mp h).resolve_left hlam
  have hS_lim :
      Filter.Tendsto S (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (naturalEOMClassicalConstraint sc_hat η A₀ x)) := by
    dsimp only [S]
    rw [naturalEOMClassicalConstraint_def]
    refine tendsto_finset_sum' Finset.univ _ _ _ fun a _ ↦ ?_
    refine tendsto_finset_sum' Finset.univ _ _ _ fun b _ ↦ ?_
    refine tendsto_finset_sum' Finset.univ _ _ _ fun d' _ ↦ ?_
    refine tendsto_finset_sum' Finset.univ _ _ _ fun e _ ↦ ?_
    exact ((hlim_F a d').mul_const (sc_hat.f d' e b)).mul (hlim_DF a b e)
  have hS_zero_lim :
      Filter.Tendsto S (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hS_zero lam hlam).symm
  exact tendsto_nhds_unique hS_lim hS_zero_lim

private def unitKappaSC : LieStructureConstants 4 where
  f a b c :=
    (if a = 0 then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0) -
      (if b = 0 then (1 : ℝ) else 0) * (if a = c then (1 : ℝ) else 0)
  skew _ _ _ := by ring
  jacobi j k a i := by
    rw [Fin.sum_univ_four]
    by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> by_cases ha : a = 0 <;>
      simp [hj, hk, ha, eq_comm]

private def maxwellCounterA (y : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  if a = 1 then (y 0) ^ 2 + (y 3) ^ 2 else 0

private lemma partialDeriv_maxwellCounterA_one (i : Fin 4) (y : Fin 4 → ℝ) :
    partialDeriv i (fun z ↦ maxwellCounterA z 1) y =
      if i = 0 then 2 * y 0 else if i = 3 then 2 * y 3 else 0 := by
  have hfun : (fun z : Fin 4 → ℝ ↦ maxwellCounterA z 1) = fun z ↦ z 0 * z 0 + z 3 * z 3 := by
    ext z; simp [maxwellCounterA]; ring
  have hd0 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 0) y := differentiableAt_coord 0 y
  have hd3 : DifferentiableAt ℝ (fun z : Fin 4 → ℝ ↦ z 3) y := differentiableAt_coord 3 y
  rw [hfun, Dynamics.partialDeriv_add i (hd0.fun_mul hd0) (hd3.fun_mul hd3),
    Dynamics.partialDeriv_mul i hd0 hd0, Dynamics.partialDeriv_mul i hd3 hd3,
    partialDeriv_coord, partialDeriv_coord]
  by_cases hi0 : i = 0
  · subst hi0; simp; ring
  · by_cases hi3 : i = 3
    · subst hi3; simp [Ne.symm hi0]; ring
    · simp [hi0, hi3, Ne.symm hi0, Ne.symm hi3]

private lemma partialDeriv_maxwellCounterA_ne_one {a : Fin 4} (ha : a ≠ 1) (j : Fin 4)
    (y : Fin 4 → ℝ) :
    partialDeriv j (fun z ↦ maxwellCounterA z a) y = 0 := by
  have hfun : (fun z ↦ maxwellCounterA z a) = fun _ ↦ (0 : ℝ) := by
    ext z; simp [maxwellCounterA, ha]
  rw [hfun]
  exact Dynamics.partialDeriv_const j 0 y

private lemma partialDeriv_maxwellCounterA (j c : Fin 4) (y : Fin 4 → ℝ) :
    partialDeriv j (fun z ↦ maxwellCounterA z c) y =
      if c = 1 then (if j = 0 then 2 * y 0 else if j = 3 then 2 * y 3 else 0) else 0 := by
  by_cases hc : c = 1
  · subst hc; simp only [↓reduceIte]; exact partialDeriv_maxwellCounterA_one j y
  · simp only [hc, ↓reduceIte]; exact partialDeriv_maxwellCounterA_ne_one hc j y

private lemma classicalFieldStrength_maxwellCounterA (y : Fin 4 → ℝ) (a b : Fin 4) :
    classicalFieldStrength maxwellCounterA y a b =
      if a = 0 ∧ b = 1 then 2 * y 0
      else if a = 1 ∧ b = 0 then -(2 * y 0)
      else if a = 1 ∧ b = 3 then -(2 * y 3)
      else if a = 3 ∧ b = 1 then 2 * y 3
      else 0 := by
  rw [classicalFieldStrength_def, partialDeriv_maxwellCounterA a b y,
    partialDeriv_maxwellCounterA b a y]
  fin_cases a <;> fin_cases b <;> simp

private lemma classicalFieldStrengthUp_maxwellCounterA (y : Fin 4 → ℝ) (a b : Fin 4) :
    classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA y a b =
      if a = 0 ∧ b = 1 then -(2 * y 0)
      else if a = 1 ∧ b = 0 then 2 * y 0
      else if a = 1 ∧ b = 3 then -(2 * y 3)
      else if a = 3 ∧ b = 1 then 2 * y 3
      else 0 := by
  rw [classicalFieldStrengthUp_def,
    Fintype.sum_eq_single a (fun c hc ↦ by simp [minkowskiMetric4_offDiag hc.symm]),
    Fintype.sum_eq_single b (fun d' hd' ↦ by simp [minkowskiMetric4_offDiag hd'.symm]),
    classicalFieldStrength_maxwellCounterA]
  fin_cases a <;> fin_cases b <;> simp [minkowskiMetric4_diag]

private lemma partialDeriv_classicalFieldStrengthUp_maxwellCounterA (a b e : Fin 4)
    (y : Fin 4 → ℝ) :
    partialDeriv e
        (fun z ↦ classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA z a b) y =
      if a = 0 ∧ b = 1 ∧ e = 0 then -2
      else if a = 1 ∧ b = 0 ∧ e = 0 then 2
      else if a = 1 ∧ b = 3 ∧ e = 3 then -2
      else if a = 3 ∧ b = 1 ∧ e = 3 then 2
      else 0 := by
  by_cases h01 : a = 0 ∧ b = 1
  · rcases h01 with ⟨rfl, rfl⟩
    have hfun :
        (fun z ↦ classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA z 0 1) =
          fun z ↦ (-2 : ℝ) * z 0 := by
      ext z; rw [classicalFieldStrengthUp_maxwellCounterA]; simp
    rw [hfun, partialDeriv_linear_coord]; simp
  · by_cases h10 : a = 1 ∧ b = 0
    · rcases h10 with ⟨rfl, rfl⟩
      have hfun :
          (fun z ↦ classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA z 1 0) =
            fun z ↦ (2 : ℝ) * z 0 := by
        ext z; rw [classicalFieldStrengthUp_maxwellCounterA]; simp
      rw [hfun, partialDeriv_linear_coord]; simp
    · by_cases h13 : a = 1 ∧ b = 3
      · rcases h13 with ⟨rfl, rfl⟩
        have hfun :
            (fun z ↦ classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA z 1 3) =
              fun z ↦ (-2 : ℝ) * z 3 := by
          ext z; rw [classicalFieldStrengthUp_maxwellCounterA]; simp
        rw [hfun, partialDeriv_linear_coord]; simp
      · by_cases h31 : a = 3 ∧ b = 1
        · rcases h31 with ⟨rfl, rfl⟩
          have hfun :
              (fun z ↦ classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA z 3 1) =
                fun z ↦ (2 : ℝ) * z 3 := by
            ext z; rw [classicalFieldStrengthUp_maxwellCounterA]; simp
          rw [hfun, partialDeriv_linear_coord]; simp
        · have hfun :
              (fun z ↦ classicalFieldStrengthUp minkowskiMetric4 maxwellCounterA z a b) =
                fun _ ↦ (0 : ℝ) := by
            ext z; rw [classicalFieldStrengthUp_maxwellCounterA]; simp [h01, h10, h13, h31]
          rw [hfun, Dynamics.partialDeriv_const]
          simp [← and_assoc, h01, h10, h13, h31]

/-- Explicit Maxwell-equation counterexample to Eq. (2.32) (Section 2.2.1, line 489):
the $C^\infty$ potential $A(x) = (0, (x^0)^2 + (x^3)^2, 0, 0)$ satisfies the classical vacuum
Maxwell equations $\mathcal{E}_{\mathrm{Maxwell}}^a(x) = 0$ everywhere, yet for the unit
4D $\kappa$-Minkowski structure constants $\hat{f}^{ab}_c = \delta^a_0 \delta^b_c -
\delta^b_0 \delta^a_c$ it violates $F_{ad}\hat{f}^{de}_b \partial_e F^{ab} = 0$ at
$x = (1, 0, 0, 0)$ (evaluating to $8 \neq 0$). -/
theorem maxwell_solution_violates_naturalEOMClassicalConstraint :
    ∃ (sc_hat : LieStructureConstants 4) (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ),
      (∀ (y : Fin 4 → ℝ) (i : Fin 4), ContDiffAt ℝ ⊤ (fun z ↦ A z i) y) ∧
      (∀ (y : Fin 4 → ℝ) (a : Fin 4), maxwellEOM minkowskiMetric4 A y a = 0) ∧
      naturalEOMClassicalConstraint sc_hat minkowskiMetric4 A x ≠ 0 := by
  let x : Fin 4 → ℝ := ![1, 0, 0, 0]
  refine ⟨unitKappaSC, maxwellCounterA, x, ?_, ?_, ?_⟩
  · intro y i
    have h0 : ContDiffAt ℝ ⊤ (fun z : Fin 4 → ℝ ↦ z 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff.contDiffAt
    have h3 : ContDiffAt ℝ ⊤ (fun z : Fin 4 → ℝ ↦ z 3) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 3).contDiff.contDiffAt
    by_cases hi : i = 1
    · have hfn : (fun z ↦ maxwellCounterA z i) = fun z ↦ z 0 ^ 2 + z 3 ^ 2 := by
        ext z; simp [maxwellCounterA, hi]
      rw [hfn]; exact (h0.pow 2).add (h3.pow 2)
    · have hfn : (fun z ↦ maxwellCounterA z i) = fun _ ↦ (0 : ℝ) := by
        ext z; simp [maxwellCounterA, hi]
      rw [hfn]; exact contDiffAt_const
  · intro y a
    rw [maxwellEOM_def]
    simp_rw [partialDeriv_classicalFieldStrengthUp_maxwellCounterA]
    rw [Fin.sum_univ_four]
    fin_cases a <;> simp
  · rw [naturalEOMClassicalConstraint_def]
    simp_rw [classicalFieldStrength_maxwellCounterA,
      partialDeriv_classicalFieldStrengthUp_maxwellCounterA]
    have h0 :
        (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
          (if (0 : Fin 4) = 0 ∧ d' = 1 then 2 * x 0
           else if (0 : Fin 4) = 1 ∧ d' = 0 then -(2 * x 0)
           else if (0 : Fin 4) = 1 ∧ d' = 3 then -(2 * x 3)
           else if (0 : Fin 4) = 3 ∧ d' = 1 then 2 * x 3
           else 0) * unitKappaSC.f d' e b *
          (if (0 : Fin 4) = 0 ∧ b = 1 ∧ e = 0 then -2
           else if (0 : Fin 4) = 1 ∧ b = 0 ∧ e = 0 then 2
           else if (0 : Fin 4) = 1 ∧ b = 3 ∧ e = 3 then -2
           else if (0 : Fin 4) = 3 ∧ b = 1 ∧ e = 3 then 2
           else 0)) = 4 := by
      rw [Fintype.sum_eq_single (1 : Fin 4)]
      · rw [Fintype.sum_eq_single (1 : Fin 4)]
        · rw [Fintype.sum_eq_single (0 : Fin 4)]
          · simp [x, unitKappaSC]; norm_num
          · intro e he; simp [he]
        · intro d' hd'; simp [hd']
      · intro b hb; simp [hb]
    have h1 :
        (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
          (if (1 : Fin 4) = 0 ∧ d' = 1 then 2 * x 0
           else if (1 : Fin 4) = 1 ∧ d' = 0 then -(2 * x 0)
           else if (1 : Fin 4) = 1 ∧ d' = 3 then -(2 * x 3)
           else if (1 : Fin 4) = 3 ∧ d' = 1 then 2 * x 3
           else 0) * unitKappaSC.f d' e b *
          (if (1 : Fin 4) = 0 ∧ b = 1 ∧ e = 0 then -2
           else if (1 : Fin 4) = 1 ∧ b = 0 ∧ e = 0 then 2
           else if (1 : Fin 4) = 1 ∧ b = 3 ∧ e = 3 then -2
           else if (1 : Fin 4) = 3 ∧ b = 1 ∧ e = 3 then 2
           else 0)) = 4 := by
      have h1_b :
          ∀ b : Fin 4,
            (∑ d' : Fin 4, ∑ e : Fin 4,
              (if (1 : Fin 4) = 0 ∧ d' = 1 then 2 * x 0
               else if (1 : Fin 4) = 1 ∧ d' = 0 then -(2 * x 0)
               else if (1 : Fin 4) = 1 ∧ d' = 3 then -(2 * x 3)
               else if (1 : Fin 4) = 3 ∧ d' = 1 then 2 * x 3
               else 0) * unitKappaSC.f d' e b *
              (if (1 : Fin 4) = 0 ∧ b = 1 ∧ e = 0 then -2
               else if (1 : Fin 4) = 1 ∧ b = 0 ∧ e = 0 then 2
               else if (1 : Fin 4) = 1 ∧ b = 3 ∧ e = 3 then -2
               else if (1 : Fin 4) = 3 ∧ b = 1 ∧ e = 3 then 2
               else 0)) =
            if b = 3 then 4 else 0 := by
        intro b
        rw [Fintype.sum_eq_single (0 : Fin 4)]
        · rw [Fin.sum_univ_four]
          (fin_cases b <;> simp [x, unitKappaSC]); norm_num
        · intro d' hd'; simp [x, hd']
      refine (Finset.sum_congr rfl fun b _ ↦ h1_b b).trans ?_
      rw [Fin.sum_univ_four]
      simp
    have h2 :
        (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
          (if (2 : Fin 4) = 0 ∧ d' = 1 then 2 * x 0
           else if (2 : Fin 4) = 1 ∧ d' = 0 then -(2 * x 0)
           else if (2 : Fin 4) = 1 ∧ d' = 3 then -(2 * x 3)
           else if (2 : Fin 4) = 3 ∧ d' = 1 then 2 * x 3
           else 0) * unitKappaSC.f d' e b *
          (if (2 : Fin 4) = 0 ∧ b = 1 ∧ e = 0 then -2
           else if (2 : Fin 4) = 1 ∧ b = 0 ∧ e = 0 then 2
           else if (2 : Fin 4) = 1 ∧ b = 3 ∧ e = 3 then -2
           else if (2 : Fin 4) = 3 ∧ b = 1 ∧ e = 3 then 2
           else 0)) = 0 := by
      simp
    have h3 :
        (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
          (if (3 : Fin 4) = 0 ∧ d' = 1 then 2 * x 0
           else if (3 : Fin 4) = 1 ∧ d' = 0 then -(2 * x 0)
           else if (3 : Fin 4) = 1 ∧ d' = 3 then -(2 * x 3)
           else if (3 : Fin 4) = 3 ∧ d' = 1 then 2 * x 3
           else 0) * unitKappaSC.f d' e b *
          (if (3 : Fin 4) = 0 ∧ b = 1 ∧ e = 0 then -2
           else if (3 : Fin 4) = 1 ∧ b = 0 ∧ e = 0 then 2
           else if (3 : Fin 4) = 1 ∧ b = 3 ∧ e = 3 then -2
           else if (3 : Fin 4) = 3 ∧ b = 1 ∧ e = 3 then 2
           else 0)) = 0 := by
      simp [x]
    rw [Fin.sum_univ_four, h0, h1, h2, h3]
    norm_num

end ClassicalMaxwellAndNaturalEOM

section GeneralisedEquationsOfMotion

variable {d : ℕ}

/-- The two-parameter family of generalised equations of motion
$\mathcal{E}_G^a := \mathcal{E}_C^a + \alpha f^{ba}_b \mathcal{F}_{ed}\mathcal{F}^{ed} +
\beta f^{be}_b \mathcal{F}_{ed}\mathcal{F}^{da}$ ($\alpha, \beta \in \mathbb{R}$,
Eq. (2.37), line 547). -/
noncomputable def genEOM (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β : ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) : ℝ :=
  covEOM sc η γ ρ A x a +
    α * (∑ b : Fin d, sc.f b a b) *
      (∑ e : Fin d, ∑ d' : Fin d,
        covFieldStrength sc γ ρ A x e d' * covFieldStrengthUp sc η γ ρ A x e d') +
    β *
      (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        sc.f b e b * covFieldStrength sc γ ρ A x e d' *
          covFieldStrengthUp sc η γ ρ A x d' a)

lemma genEOM_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β : ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    genEOM sc η γ ρ α β A x a =
      covEOM sc η γ ρ A x a +
        α * (∑ b : Fin d, sc.f b a b) *
          (∑ e : Fin d, ∑ d' : Fin d,
            covFieldStrength sc γ ρ A x e d' * covFieldStrengthUp sc η γ ρ A x e d') +
        β *
          (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
            sc.f b e b * covFieldStrength sc γ ρ A x e d' *
              covFieldStrengthUp sc η γ ρ A x d' a) := by
  rw [genEOM]

/-- The generalised Noether identity (Eq. (2.38), line 552):
$\mathcal{D}_a \mathcal{E}_G^a = \left(\frac{1}{2} f^{ab}_c \mathcal{F}_{ab} +
\omega f^{ab}_a \mathcal{F}_{bc}\right) \mathcal{E}_G^c$. -/
def GeneralisedNoetherIdentity (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β ω : ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  ∀ x : Fin d → ℝ,
    (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ genEOM sc η γ ρ α β A y a) x) =
      ∑ c : Fin d,
        ((1 / 2 : ℝ) *
            (∑ a : Fin d, ∑ b : Fin d, sc.f a b c * covFieldStrength sc γ ρ A x a b) +
          ω *
            (∑ a : Fin d, ∑ b : Fin d, sc.f a b a * covFieldStrength sc γ ρ A x b c)) *
          genEOM sc η γ ρ α β A x c

lemma GeneralisedNoetherIdentity_def (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β ω : ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralisedNoetherIdentity sc η γ ρ α β ω A =
      (∀ x : Fin d → ℝ,
        (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ genEOM sc η γ ρ α β A y a) x) =
          ∑ c : Fin d,
            ((1 / 2 : ℝ) *
                (∑ a : Fin d, ∑ b : Fin d, sc.f a b c * covFieldStrength sc γ ρ A x a b) +
              ω *
                (∑ a : Fin d, ∑ b : Fin d, sc.f a b a * covFieldStrength sc γ ρ A x b c)) *
              genEOM sc η γ ρ α β A x c) := by
  rw [GeneralisedNoetherIdentity]

@[simp]
lemma GeneralisedNoetherIdentity_iff (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β ω : ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralisedNoetherIdentity sc η γ ρ α β ω A ↔
      ∀ x : Fin d → ℝ,
        (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ genEOM sc η γ ρ α β A y a) x) =
          ∑ c : Fin d,
            ((1 / 2 : ℝ) *
                (∑ a : Fin d, ∑ b : Fin d, sc.f a b c * covFieldStrength sc γ ρ A x a b) +
              ω *
                (∑ a : Fin d, ∑ b : Fin d, sc.f a b a * covFieldStrength sc γ ρ A x b c)) *
              genEOM sc η γ ρ α β A x c := by
  rw [GeneralisedNoetherIdentity_def]

/-- At $\alpha = 0$ and $\beta = 0$, the generalised equations of motion $\mathcal{E}_G^a$ reduce
to the covariant equations of motion $\mathcal{E}_C^a$. -/
@[simp]
theorem genEOM_zero_params (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    genEOM sc η γ ρ 0 0 A x a = covEOM sc η γ ρ A x a := by
  simp [genEOM_def]

/-- In the commutative limit ($f^{ab}_c = 0$, $\gamma = \mathbb{1}$, $\rho = \mathbb{1}$), the
covariant equations of motion $\mathcal{E}_C^a$ reduce to the classical Maxwell equations
$\mathcal{E}_{\mathrm{Maxwell}}^a$ (Section 2.2.2, line 527). -/
@[simp]
theorem covEOM_zero_id (η : Matrix (Fin d) (Fin d) ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    covEOM (LieStructureConstants.zero d) η
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) A x a =
      maxwellEOM η A x a := by
  rw [covEOM_def]
  simp only [LieStructureConstants.zero_f, mul_zero, zero_mul, Finset.sum_const_zero,
    add_zero, sub_zero]
  rw [← naturalEOM_def, naturalEOM_zero_id]

/-- In the commutative limit ($f^{ab}_c = 0$, $\gamma = \mathbb{1}$, $\rho = \mathbb{1}$), the
generalised equations of motion $\mathcal{E}_G^a$ reduce to the classical Maxwell equations
$\mathcal{E}_{\mathrm{Maxwell}}^a$ for all $\alpha, \beta \in \mathbb{R}$ (Section 2.3, bullet 1,
line 538). -/
@[simp]
theorem genEOM_zero_id (η : Matrix (Fin d) (Fin d) ℝ) (α β : ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    genEOM (LieStructureConstants.zero d) η
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ))
      (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) α β A x a =
      maxwellEOM η A x a := by
  simp [genEOM_def]

/-- When the admissibility compatibility condition $f^{ab}_a = 0$ (`IsAdmissibleLieStructure sc`)
is fulfilled, the new $\alpha$ and $\beta$ terms in $\mathcal{E}_G^a$ vanish identically and
$\mathcal{E}_G^a = \mathcal{E}_C^a$ (Section 2.3, bullet 2 and lines 550–554). -/
theorem genEOM_eq_covEOM_of_admissible {sc : LieStructureConstants d}
    (h_adm : IsAdmissibleLieStructure sc)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β : ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) (a : Fin d) :
    genEOM sc η γ ρ α β A x a = covEOM sc η γ ρ A x a := by
  rw [genEOM_def]
  rw [isAdmissibleLieStructure_iff] at h_adm
  have h1 : (∑ b : Fin d, sc.f b a b) = 0 := h_adm a
  have h2 :
      (∑ b : Fin d, ∑ d' : Fin d, ∑ e : Fin d,
        sc.f b e b * covFieldStrength sc γ ρ A x e d' *
          covFieldStrengthUp sc η γ ρ A x d' a) = 0 := by
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_eq_zero fun d' _ ↦ ?_
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
    refine Finset.sum_eq_zero fun e _ ↦ ?_
    have hsum :
        (∑ b : Fin d,
          sc.f b e b * covFieldStrength sc γ ρ A x e d' *
            covFieldStrengthUp sc η γ ρ A x d' a) =
        (∑ b : Fin d, sc.f b e b) *
          (covFieldStrength sc γ ρ A x e d' * covFieldStrengthUp sc η γ ρ A x d' a) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum, h_adm e, zero_mul]
  rw [h1, h2]
  ring

/-- When an admissible Lagrangian formulation is available (`IsAdmissibleLieStructure sc`),
the $\omega$-dependent term in Eq. (2.38) vanishes identically and
`GeneralisedNoetherIdentity` reduces to the covariant Noether identity (2.34)
(lines 550–554). -/
theorem generalisedNoetherIdentity_iff_of_admissible {sc : LieStructureConstants d}
    (h_adm : IsAdmissibleLieStructure sc)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (α β ω : ℝ) (A : (Fin d → ℝ) → (Fin d → ℝ)) :
    GeneralisedNoetherIdentity sc η γ ρ α β ω A ↔
      ∀ x : Fin d → ℝ,
        (∑ a : Fin d, covDeriv sc γ ρ A a (fun y ↦ covEOM sc η γ ρ A y a) x) =
          ∑ c : Fin d,
            (1 / 2 : ℝ) *
              (∑ a : Fin d, ∑ b : Fin d, sc.f a b c * covFieldStrength sc γ ρ A x a b) *
              covEOM sc η γ ρ A x c := by
  have hfun : ∀ a : Fin d,
      (fun y ↦ genEOM sc η γ ρ α β A y a) = fun y ↦ covEOM sc η γ ρ A y a :=
    fun a ↦ funext fun y ↦ genEOM_eq_covEOM_of_admissible h_adm η γ ρ α β A y a
  have hadm' := (isAdmissibleLieStructure_iff sc).mp h_adm
  have hω : ∀ (x : Fin d → ℝ) (c : Fin d),
      (∑ a : Fin d, ∑ b : Fin d, sc.f a b a * covFieldStrength sc γ ρ A x b c) = 0 := by
    intro x c
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← Finset.sum_mul, hadm' b, zero_mul]
  rw [GeneralisedNoetherIdentity_iff]
  simp_rw [hfun, genEOM_eq_covEOM_of_admissible h_adm, hω, mul_zero, add_zero]

end GeneralisedEquationsOfMotion

end Papers.arxiv_2304_04857
