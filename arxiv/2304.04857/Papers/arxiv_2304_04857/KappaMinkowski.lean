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

public import Papers.arxiv_2304_04857.CovariantNoetherAppendixD
public import Papers.arxiv_2304_04857.KappaMeasure

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Applications to $\kappa$-Minkowski Non-Commutativity and Generalised Equations of Motion

This module formalizes Section 3 and the direct generalised Noether identity
in Section 3.1 of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».kappaStructureConstants`,
  `Papers.«arxiv-2304.04857».kappaGamma`, `Papers.«arxiv-2304.04857».kappaRho`,
  `Papers.«arxiv-2304.04857».kappa_masterEquations`, and
  `Papers.«arxiv-2304.04857».kappa_bianchiTensorB_eq_structureConstants`:
  The 4D $\kappa$-Minkowski structure constants
  $f^{ab}_c = \lambda(\delta^a_0 \delta^b_c - \delta^b_0 \delta^a_c)$ (Eq. (3.1)), the
  novel simple realization $\gamma(A)$ and $\rho(A)$ (Eq. (3.2)), proof that they solve
  both master equations (1.12), and proof of Proposition 2.1
  ($\mathcal{B}_c{}^{ab}(A) = f^{ab}_c$).
* `Papers.«arxiv-2304.04857».kappaGamma_zero`,
  `Papers.«arxiv-2304.04857».kappaRho_zero`,
  `Papers.«arxiv-2304.04857».kappaGamma_commutativeMatrixLimit`, and
  `Papers.«arxiv-2304.04857».kappaRho_commutativeMatrixLimit`:
  Zero-parameter reductions $\gamma(0, A) = \rho(0, A) = \mathbb{1}$ and classical/commutative
  limits $\lim_{\lambda \to 0} \gamma_\lambda(A) = \mathbb{1}$ and
  $\lim_{\lambda \to 0} \rho_\lambda(A) = \mathbb{1}$ (Eq. (1.13)).
* `Papers.«arxiv-2304.04857».kappa_trace_fieldStrength_identity`,
  `Papers.«arxiv-2304.04857».kappaGenEOM`,
  `Papers.«arxiv-2304.04857».kappa_generalisedNoetherIdentity_iff`,
  `Papers.«arxiv-2304.04857».kappa_covDeriv_kappaGenEOM`,
  `Papers.«arxiv-2304.04857».kappa_generalisedNoetherIdentity`,
  `Papers.«arxiv-2304.04857».kappa_generalisedNoetherIdentity_neg_one_twelfth`, and
  `Papers.«arxiv-2304.04857».kappa_covDeriv_kappaGenEOM_neg_one_twelfth`:
  Section 3.1 trace identity $f^{ab}_a \mathcal{F}_{bc} = -\frac{3}{2} f^{ab}_c \mathcal{F}_{ab}$
  (Eq. (3.6)), the one-parameter family $\mathcal{E}_G^a$ at $\beta = 4\alpha$
  (Eq. (3.4)), the unconditional generalised Noether identity
  $\mathcal{D}_a \mathcal{E}_G^a = \frac{1}{2}(1+12\alpha)f^{ab}_c\mathcal{F}_{ab}\mathcal{E}_G^c$
  at $\omega = -4\alpha$ (Eq. (3.5)), and its exact divergence-free reduction
  $\mathcal{D}_a \mathcal{E}_G^a = 0$ at $\alpha = -1/12$ (Eq. (3.7)).

## Source correspondence

* Section 1, Eq. (1.13) (line 214) for `kappaGamma` and `kappaRho`:
  `kappaGamma_zero`, `kappaRho_zero`, `kappaGamma_commutativeMatrixLimit`,
  `kappaRho_commutativeMatrixLimit`
* Section 2.1.2 (lines 418–422): `not_isAdmissible_kappaStructureConstants`
* Section 3, Eqs. (3.1)–(3.2) (lines 562–583):
  `kappaStructureConstants`, `kappaGamma`, `kappaRho`, `kappa_masterEquations`,
  `kappa_bianchiTensorB_eq_structureConstants`
* Section 3.1, Eqs. (3.3)–(3.7) (lines 595–617):
  `kappa_trace_fieldStrength_identity`, `kappaGenEOM`, `kappa_generalisedNoetherIdentity_iff`,
  `kappa_covDeriv_kappaGenEOM`, `kappa_generalisedNoetherIdentity`,
  `kappa_generalisedNoetherIdentity_neg_one_twelfth`,
  `kappa_covDeriv_kappaGenEOM_neg_one_twelfth`
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section KappaMinkowskiModel

/-- The 4-dimensional $\kappa$-Minkowski Lie algebra structure constants
$f^{ab}_c = \lambda(\delta^a_0 \delta^b_c - \delta^b_0 \delta^a_c)$
(Eq. (3.1), line 562). -/
def kappaStructureConstants (lam : ℝ) : LieStructureConstants 4 where
  f a b c :=
    lam * ((if a = 0 then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0) -
      (if b = 0 then (1 : ℝ) else 0) * (if a = c then (1 : ℝ) else 0))
  skew a b c := by
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
  jacobi j k a i := by
    fin_cases j <;> fin_cases k <;> fin_cases a <;> fin_cases i <;> simp

@[simp]
lemma kappaStructureConstants_f (lam : ℝ) (a b c : Fin 4) :
    (kappaStructureConstants lam).f a b c =
      lam * ((if a = 0 then (1 : ℝ) else 0) * (if b = c then (1 : ℝ) else 0) -
        (if b = 0 then (1 : ℝ) else 0) * (if a = c then (1 : ℝ) else 0)) := by
  rw [kappaStructureConstants]

/-- The 4D $\kappa$-Minkowski Poisson bivector `kappaPoissonBivector lam x`
(Eq. (2.21)) coincides with the linear Lie-Poisson bivector of
`kappaStructureConstants lam`. -/
theorem kappaPoissonBivector_eq_liePoissonBivector (lam : ℝ) (x : Fin 4 → ℝ) :
    kappaPoissonBivector lam x = liePoissonBivector (kappaStructureConstants lam) x := by
  ext a b
  rw [kappaPoissonBivector_apply, liePoissonBivector_apply]
  fin_cases a <;> fin_cases b <;>
    simp [kappaStructureConstants_f]

/-- The structure-constant trace $f^{ab}_a$ for 4D $\kappa$-Minkowski non-commutativity equals
$-3\lambda \delta^b_0$. -/
theorem kappaStructureConstants_trace (lam : ℝ) (b : Fin 4) :
    (∑ a : Fin 4, (kappaStructureConstants lam).f a b a) =
      if b = 0 then -3 * lam else 0 := by
  fin_cases b <;>
    simp [kappaStructureConstants_f, Fin.sum_univ_four]
  ring

/-- For $\lambda \neq 0$, 4D $\kappa$-Minkowski non-commutativity violates the admissibility
condition $f^{ab}_a = 0$ (Section 2.1.2, lines 418–422). -/
theorem not_isAdmissible_kappaStructureConstants {lam : ℝ} (hlam : lam ≠ 0) :
    ¬ IsAdmissibleLieStructure (kappaStructureConstants lam) := by
  intro hadm
  rw [isAdmissibleLieStructure_iff] at hadm
  have h0 := hadm 0
  rw [kappaStructureConstants_trace] at h0
  simp only [↓reduceIte] at h0
  exact hlam (by linarith)

/-- The $\kappa$-Minkowski matrix $\gamma(A)$ in Eq. (3.2) (lines 566–582):
$\gamma^0_0 = 1$, $\gamma^0_i = -\lambda A_i$ ($i = 1, 2, 3$), and $\gamma^i_b = \delta^i_b$. -/
def kappaGamma (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, -lam * A 1, -lam * A 2, -lam * A 3],
    ![0, 1, 0, 0],
    ![0, 0, 1, 0],
    ![0, 0, 0, 1]]

lemma kappaGamma_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaGamma lam A =
      Matrix.of ![![1, -lam * A 1, -lam * A 2, -lam * A 3],
        ![0, 1, 0, 0],
        ![0, 0, 1, 0],
        ![0, 0, 0, 1]] := by
  rw [kappaGamma]

@[simp]
lemma kappaGamma_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaGamma lam A i j =
      ![![1, -lam * A 1, -lam * A 2, -lam * A 3],
        ![0, 1, 0, 0],
        ![0, 0, 1, 0],
        ![0, 0, 0, 1]] i j := by
  rw [kappaGamma_def, Matrix.of_apply]

/-- The novel $\kappa$-Minkowski matrix $\rho(A) = \mathrm{diag}(1, e^{\lambda A_0},
e^{\lambda A_0}, e^{\lambda A_0})$ in Eq. (3.2) (lines 566–582). -/
noncomputable def kappaRho (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![0, Real.exp (lam * A 0), 0, 0],
    ![0, 0, Real.exp (lam * A 0), 0],
    ![0, 0, 0, Real.exp (lam * A 0)]]

lemma kappaRho_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaRho lam A =
      Matrix.of ![![1, 0, 0, 0],
        ![0, Real.exp (lam * A 0), 0, 0],
        ![0, 0, Real.exp (lam * A 0), 0],
        ![0, 0, 0, Real.exp (lam * A 0)]] := by
  rw [kappaRho]

@[simp]
lemma kappaRho_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaRho lam A i j =
      ![![1, 0, 0, 0],
        ![0, Real.exp (lam * A 0), 0, 0],
        ![0, 0, Real.exp (lam * A 0), 0],
        ![0, 0, 0, Real.exp (lam * A 0)]] i j := by
  rw [kappaRho_def, Matrix.of_apply]

/-- The inverse matrix $\rho(A)^{-1} = \mathrm{diag}(1, e^{-\lambda A_0}, e^{-\lambda A_0},
e^{-\lambda A_0})$ of `kappaRho lam A`. -/
noncomputable def kappaRhoInv (lam : ℝ) (A : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, 0, 0],
    ![0, Real.exp (-(lam * A 0)), 0, 0],
    ![0, 0, Real.exp (-(lam * A 0)), 0],
    ![0, 0, 0, Real.exp (-(lam * A 0))]]

lemma kappaRhoInv_def (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaRhoInv lam A =
      Matrix.of ![![1, 0, 0, 0],
        ![0, Real.exp (-(lam * A 0)), 0, 0],
        ![0, 0, Real.exp (-(lam * A 0)), 0],
        ![0, 0, 0, Real.exp (-(lam * A 0))]] := by
  rw [kappaRhoInv]

@[simp]
lemma kappaRhoInv_apply (lam : ℝ) (A : Fin 4 → ℝ) (i j : Fin 4) :
    kappaRhoInv lam A i j =
      ![![1, 0, 0, 0],
        ![0, Real.exp (-(lam * A 0)), 0, 0],
        ![0, 0, Real.exp (-(lam * A 0)), 0],
        ![0, 0, 0, Real.exp (-(lam * A 0))]] i j := by
  rw [kappaRhoInv_def, Matrix.of_apply]

@[simp]
theorem kappaGamma_zero (A : Fin 4 → ℝ) :
    kappaGamma 0 A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaGamma_apply]

@[simp]
theorem kappaRho_zero (A : Fin 4 → ℝ) :
    kappaRho 0 A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kappaRho_apply]

/-- Classical/commutative limit of the $\kappa$-Minkowski matrix $\gamma(A)$ in Eq. (3.2)
(lines 566–582): $\lim_{\lambda \to 0} \gamma_\lambda(A) = \mathbb{1}$
(Eq. (1.13), line 214). -/
theorem kappaGamma_commutativeMatrixLimit :
    CommutativeMatrixLimit kappaGamma := by
  rw [commutativeMatrixLimit_iff]
  intro A i j
  have h0 : (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = kappaGamma 0 A i j := by
    rw [kappaGamma_zero]
  rw [h0]
  have hcont : Continuous (fun lam : ℝ ↦ kappaGamma lam A i j) := by
    have hfun :
        (fun lam : ℝ ↦ kappaGamma lam A i j) =
          if i = 0 then
            if j = 0 then fun _ ↦ (1 : ℝ) else fun lam ↦ -lam * A j
          else if i = j then fun _ ↦ (1 : ℝ) else fun _ ↦ 0 := by
      ext lam
      fin_cases i <;> fin_cases j <;> simp
    rw [hfun]
    split_ifs
    · exact continuous_const
    · exact (continuous_id' : Continuous (fun lam : ℝ ↦ lam)).neg.mul_const (A j)
    · exact continuous_const
    · exact continuous_const
  exact hcont.continuousAt.tendsto

/-- Classical/commutative limit of the $\kappa$-Minkowski matrix $\rho(A)$ in Eq. (3.2)
(lines 566–582): $\lim_{\lambda \to 0} \rho_\lambda(A) = \mathbb{1}$
(Eq. (1.13), line 214). -/
theorem kappaRho_commutativeMatrixLimit :
    CommutativeMatrixLimit kappaRho := by
  rw [commutativeMatrixLimit_iff]
  intro A i j
  have h0 : (1 : Matrix (Fin 4) (Fin 4) ℝ) i j = kappaRho 0 A i j := by
    rw [kappaRho_zero]
  rw [h0]
  have hcont : Continuous (fun lam : ℝ ↦ kappaRho lam A i j) := by
    have hfun :
        (fun lam : ℝ ↦ kappaRho lam A i j) =
          if i = j then
            if i = 0 then fun _ ↦ (1 : ℝ) else fun lam ↦ Real.exp (lam * A 0)
          else fun _ ↦ 0 := by
      ext lam
      fin_cases i <;> fin_cases j <;> simp
    rw [hfun]
    split_ifs
    · exact continuous_const
    · exact Real.continuous_exp.comp
        ((continuous_id' : Continuous (fun lam : ℝ ↦ lam)).mul_const (A 0))
    · exact continuous_const
  exact hcont.continuousAt.tendsto

theorem kappaRho_mul_kappaRhoInv (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaRho lam A * kappaRhoInv lam A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappaRho_apply, kappaRhoInv_apply, Matrix.mul_apply, Fin.sum_univ_four, ← Real.exp_add]

theorem kappaRhoInv_mul_kappaRho (lam : ℝ) (A : Fin 4 → ℝ) :
    kappaRhoInv lam A * kappaRho lam A = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kappaRho_apply, kappaRhoInv_apply, Matrix.mul_apply, Fin.sum_univ_four, ← Real.exp_add]

private lemma partialDeriv_exp_coord0 (lam : ℝ) (A : Fin 4 → ℝ) (i : Fin 4) :
    partialDeriv i (fun A' : Fin 4 → ℝ ↦ Real.exp (lam * A' 0)) A =
      if i = 0 then lam * Real.exp (lam * A 0) else 0 := by
  have hlin : DifferentiableAt ℝ (fun A' : Fin 4 → ℝ ↦ lam * A' 0) A :=
    (differentiableAt_const lam).fun_mul (differentiableAt_coord 0 A)
  have hcomp :=
    Dynamics.partialDeriv_comp_real (g := Real.exp) i
      Real.differentiable_exp.differentiableAt hlin
  change partialDeriv i (fun A' : Fin 4 → ℝ ↦ Real.exp (lam * A' 0)) A = _ at hcomp
  rw [hcomp, Real.deriv_exp, partialDeriv_linear_coord 0 lam A i]
  split_ifs <;> ring

private lemma kappaGamma_entry_fn (lam : ℝ) (a b : Fin 4) :
    (fun A' ↦ kappaGamma lam A' a b) =
      if a = 0 then
        if b = 0 then fun _ ↦ (1 : ℝ) else fun A' ↦ (-lam) * A' b
      else fun _ ↦ if a = b then (1 : ℝ) else 0 := by
  ext A'
  fin_cases a <;> fin_cases b <;> simp

private lemma kappaRho_entry_fn (lam : ℝ) (a b : Fin 4) :
    (fun A' ↦ kappaRho lam A' a b) =
      if a = b then
        if a = 0 then fun _ ↦ (1 : ℝ) else fun A' ↦ Real.exp (lam * A' 0)
      else fun _ ↦ 0 := by
  ext A'
  fin_cases a <;> fin_cases b <;> simp

private lemma partialDeriv_kappaGamma (lam : ℝ) (A : Fin 4 → ℝ) (i a b : Fin 4) :
    partialDeriv i (fun A' ↦ kappaGamma lam A' a b) A =
      if a = 0 ∧ b ≠ 0 ∧ i = b then -lam else 0 := by
  rw [kappaGamma_entry_fn]
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, and_false]
      exact Dynamics.partialDeriv_const i 1 A
    · simp only [↓reduceIte, hb, ne_eq, not_false_eq_true, true_and]
      exact partialDeriv_linear_coord b (-lam) A i
  · simp only [ha, ↓reduceIte, false_and]
    exact Dynamics.partialDeriv_const i _ A

private lemma partialDeriv_kappaRho (lam : ℝ) (A : Fin 4 → ℝ) (i a b : Fin 4) :
    partialDeriv i (fun A' ↦ kappaRho lam A' a b) A =
      if a ≠ 0 ∧ a = b ∧ i = 0 then lam * Real.exp (lam * A 0) else 0 := by
  rw [kappaRho_entry_fn]
  by_cases hab : a = b
  · subst hab
    by_cases ha : a = 0
    · subst ha
      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and]
      exact Dynamics.partialDeriv_const i 1 A
    · simp only [↓reduceIte, ha, ne_eq, not_false_eq_true, true_and]
      exact partialDeriv_exp_coord0 lam A i
  · simp only [hab, ↓reduceIte, and_false, false_and]
    exact Dynamics.partialDeriv_const i 0 A

/-- Every entry of `kappaGamma lam` is $C^n$-smooth at every point $A_0 \in \mathbb{R}^4$. -/
theorem contDiffAt_kappaGamma (lam : ℝ) (A₀ : Fin 4 → ℝ) (n : WithTop ℕ∞) (r s : Fin 4) :
    ContDiffAt ℝ n (fun A' ↦ kappaGamma lam A' r s) A₀ := by
  rw [kappaGamma_entry_fn]
  split_ifs
  · exact contDiffAt_const
  · exact contDiffAt_const.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) s).contDiff.contDiffAt.of_le
        le_top)
  · exact contDiffAt_const
  · exact contDiffAt_const

/-- Every entry of `kappaRho lam` is $C^n$-smooth at every point $A_0 \in \mathbb{R}^4$. -/
theorem contDiffAt_kappaRho (lam : ℝ) (A₀ : Fin 4 → ℝ) (n : WithTop ℕ∞) (r s : Fin 4) :
    ContDiffAt ℝ n (fun A' ↦ kappaRho lam A' r s) A₀ := by
  rw [kappaRho_entry_fn]
  split_ifs
  · exact contDiffAt_const
  · exact (Real.contDiff_exp.comp
      (contDiff_const.mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 0).contDiff)).contDiffAt.of_le
      le_top
  · exact contDiffAt_const

/-- The matrix $\gamma(A)$ in Eq. (3.2) satisfies the first master equation
(Eq. (1.12), lines 565–584). -/
theorem kappa_firstMasterEquation (lam : ℝ) :
    FirstMasterEquation (kappaStructureConstants lam) (kappaGamma lam) := by
  rw [firstMasterEquation_iff]
  intro A b d c
  simp_rw [partialDeriv_kappaGamma]
  fin_cases b <;> fin_cases d <;> fin_cases c <;>
    simp [kappaGamma_apply, kappaStructureConstants_f]

/-- The matrices $\gamma(A)$ and $\rho(A)$ in Eq. (3.2) satisfy the second master equation
(Eq. (1.12), lines 565–584). -/
theorem kappa_secondMasterEquation (lam : ℝ) :
    SecondMasterEquation (kappaGamma lam) (kappaRho lam) := by
  rw [secondMasterEquation_iff]
  intro A a i j
  simp_rw [partialDeriv_kappaRho, partialDeriv_kappaGamma]
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [kappaGamma_apply, kappaRho_apply, Fin.sum_univ_four] <;>
    ring

/-- The matrices $\gamma(A)$ and $\rho(A)$ in Eq. (3.2) solve both master equations
(1.12) for 4D $\kappa$-Minkowski non-commutativity (lines 565–584). -/
theorem kappa_masterEquations (lam : ℝ) :
    MasterEquations (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) :=
  (masterEquations_iff _ _ _).mpr
    ⟨kappa_firstMasterEquation lam, kappa_secondMasterEquation lam⟩

/-- Proposition 2.1 (Eq. (2.3)) holds for the novel $\kappa$-Minkowski
realization $\rho(A)$ in Eq. (3.2):
$\mathcal{B}_c{}^{ab}(A) = f^{ab}_c$. -/
theorem kappa_bianchiTensorB_eq_structureConstants (lam : ℝ) (A : Fin 4 → ℝ) (c a b : Fin 4) :
    bianchiTensorB (kappaRho lam) (kappaRhoInv lam) A c a b =
      (kappaStructureConstants lam).f a b c := by
  rw [bianchiTensorB_def]
  simp_rw [partialDeriv_kappaRho]
  have hexp : Real.exp (-(lam * A 0)) * Real.exp (lam * A 0) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp' : Real.exp (-(lam * A 0)) * (lam * Real.exp (lam * A 0)) = lam := by
    calc
      Real.exp (-(lam * A 0)) * (lam * Real.exp (lam * A 0)) =
          lam * (Real.exp (-(lam * A 0)) * Real.exp (lam * A 0)) := by ring
      _ = lam := by rw [hexp, mul_one]
  have hexp'' : lam * Real.exp (lam * A 0) * Real.exp (-(lam * A 0)) = lam := by
    calc
      lam * Real.exp (lam * A 0) * Real.exp (-(lam * A 0)) =
          lam * (Real.exp (-(lam * A 0)) * Real.exp (lam * A 0)) := by ring
      _ = lam := by rw [hexp, mul_one]
  fin_cases c <;> fin_cases a <;> fin_cases b <;>
    simp [kappaRhoInv_apply, kappaStructureConstants_f, Fin.sum_univ_four, hexp', hexp'']

end KappaMinkowskiModel

section GeneralisedEOMAndNoetherIdentity

/-- Eq. (3.6) (line 611): for 4D $\kappa$-Minkowski non-commutativity and any skew-symmetric field
strength tensor $\mathcal{F}_{ab} = -\mathcal{F}_{ba}$,
$f^{ab}_a \mathcal{F}_{bc} = -\frac{3}{2} f^{ab}_c \mathcal{F}_{ab}$. -/
theorem kappa_trace_fieldStrength_identity (lam : ℝ)
    (F : Matrix (Fin 4) (Fin 4) ℝ) (hF : ∀ a b : Fin 4, F a b = -F b a) (c : Fin 4) :
    (∑ a : Fin 4, ∑ b : Fin 4, (kappaStructureConstants lam).f a b a * F b c) =
      -(3 / 2 : ℝ) *
        ∑ a : Fin 4, ∑ b : Fin 4, (kappaStructureConstants lam).f a b c * F a b := by
  have h00 : F 0 0 = 0 := by linarith [hF 0 0]
  have h10 : F 1 0 = -F 0 1 := hF 1 0
  have h20 : F 2 0 = -F 0 2 := hF 2 0
  have h30 : F 3 0 = -F 0 3 := hF 3 0
  fin_cases c <;>
    simp [kappaStructureConstants_f, Fin.sum_univ_four, h00, h10, h20, h30] <;>
    ring

/-- The one-parameter family of $\kappa$-Minkowski generalised equations of motion
$\mathcal{E}_G^a$ at $\beta = 4\alpha$ (Eq. (3.4), lines 599–603). -/
noncomputable def kappaGenEOM (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) (a : Fin 4) : ℝ :=
  genEOM (kappaStructureConstants lam) minkowskiMetric4 (kappaGamma lam) (kappaRho lam)
    α (4 * α) A x a

lemma kappaGenEOM_def (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) (a : Fin 4) :
    kappaGenEOM lam α A x a =
      genEOM (kappaStructureConstants lam) minkowskiMetric4 (kappaGamma lam) (kappaRho lam)
        α (4 * α) A x a := by
  rw [kappaGenEOM]

/-- Applying the trace identity (Eq. (3.6), line 611) at $\beta = 4\alpha$ and $\omega = -4\alpha$
simplifies the right-hand side of the generalised Noether identity (2.38) to
$\frac{1}{2}(1 + 12\alpha) f^{ab}_c \mathcal{F}_{ab} \mathcal{E}_G^c$ (Eq. (3.5), line 607). -/
theorem kappa_noether_rhs_simplify (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ) :
    (∑ c : Fin 4,
      ((1 / 2 : ℝ) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            (kappaStructureConstants lam).f a b c *
              covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
                A x a b) +
        (-4 * α) *
          (∑ a : Fin 4, ∑ b : Fin 4,
            (kappaStructureConstants lam).f a b a *
              covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
                A x b c)) *
        kappaGenEOM lam α A x c) =
    (1 / 2 : ℝ) * (1 + 12 * α) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (kappaStructureConstants lam).f a b c *
          covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x a b *
          kappaGenEOM lam α A x c := by
  let F : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of (covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x)
  have hF : ∀ a b : Fin 4, F a b = -F b a :=
    covFieldStrength_skew (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x
  have htrace :
      ∀ c : Fin 4,
        (∑ a : Fin 4, ∑ b : Fin 4,
          (kappaStructureConstants lam).f a b a *
            covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
              A x b c) =
        -(3 / 2 : ℝ) *
          ∑ a : Fin 4, ∑ b : Fin 4,
            (kappaStructureConstants lam).f a b c *
              covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
                A x a b :=
    fun c ↦ kappa_trace_fieldStrength_identity lam F hF c
  simp_rw [htrace]
  simp only [Fin.sum_univ_four]
  ring

/-- Equivalence between the generalised Noether identity (2.38) at
$\beta = 4\alpha, \omega = -4\alpha$ and Eq. (3.5) (line 607):
$\mathcal{D}_a \mathcal{E}_G^a =
\frac{1}{2}(1+12\alpha)f^{ab}_c \mathcal{F}_{ab}\mathcal{E}_G^c$. -/
theorem kappa_generalisedNoetherIdentity_iff (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    GeneralisedNoetherIdentity (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) α (4 * α) (-4 * α) A ↔
      ∀ x : Fin 4 → ℝ,
        (∑ a : Fin 4,
          covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a
            (fun y ↦ kappaGenEOM lam α A y a) x) =
        (1 / 2 : ℝ) * (1 + 12 * α) *
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
            (kappaStructureConstants lam).f a b c *
              covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam)
                A x a b *
              kappaGenEOM lam α A x c := by
  rw [GeneralisedNoetherIdentity_iff]
  refine forall_congr' fun x ↦ ?_
  have hrhs := kappa_noether_rhs_simplify lam α A x
  simp_rw [← kappaGenEOM_def]
  rw [hrhs]

/-- Eq. (3.7) (line 616): at the special parameter value $\alpha = -1/12$ (with $\beta = -1/3$,
$\omega = 1/3$), the factor $1 + 12\alpha$ vanishes and the $\kappa$-Minkowski generalised Noether
identity reduces to exact covariant conservation $\mathcal{D}_a \mathcal{E}_G^a = 0$. -/
theorem kappa_generalisedNoetherIdentity_neg_one_twelfth (lam : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) :
    GeneralisedNoetherIdentity (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) (-(1 / 12 : ℝ)) (4 * (-(1 / 12 : ℝ)))
        (-4 * (-(1 / 12 : ℝ))) A ↔
      ∀ x : Fin 4 → ℝ,
        (∑ a : Fin 4,
          covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a
            (fun y ↦ kappaGenEOM lam (-(1 / 12 : ℝ)) A y a) x) = 0 := by
  rw [kappa_generalisedNoetherIdentity_iff]
  refine forall_congr' fun x ↦ ?_
  have hzero : (1 / 2 : ℝ) * (1 + 12 * (-(1 / 12 : ℝ))) = 0 := by ring
  rw [hzero, zero_mul]

lemma kappa_covFieldStrengthUp_apply (lam : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (y : Fin 4 → ℝ) (a b : Fin 4) :
    covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
        (kappaGamma lam) (kappaRho lam) A y a b =
      minkowskiMetric4 a a * minkowskiMetric4 b b *
        covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A y a b := by
  rw [covFieldStrengthUp_def,
    Fintype.sum_eq_single a (fun c hc ↦ by simp [minkowskiMetric4_offDiag hc.symm]),
    Fintype.sum_eq_single b (fun d' hd' ↦ by simp [minkowskiMetric4_offDiag hd'.symm])]

private lemma kappa_covDeriv_kappaGenEOM_of_facts (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hProp4 :
      (∑ a : Fin 4,
        covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a
          (fun y ↦ covEOM (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) A y a) x) =
      (1 / 2 : ℝ) *
        ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
          (kappaStructureConstants lam).f a b c *
            covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
              (kappaRho lam) A x a b *
            covEOM (kappaStructureConstants lam) minkowskiMetric4
              (kappaGamma lam) (kappaRho lam) A x c)
    (hBianchi :
      ∀ a b c : Fin 4,
        covariantBianchiTerm (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A x a b c +
          covariantBianchiTerm (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A x b c a +
          covariantBianchiTerm (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A x c a b = 0)
    (hF_diff : ∀ a b : Fin 4,
      DifferentiableAt ℝ
        (fun y ↦ covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
          (kappaRho lam) A y a b) x)
    (hDFUp_diff : ∀ c a : Fin 4,
      DifferentiableAt ℝ
        (covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A c
          (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) A y c a)) x) :
    (∑ a : Fin 4,
      covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a
        (fun y ↦ kappaGenEOM lam α A y a) x) =
    (1 / 2 : ℝ) * (1 + 12 * α) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (kappaStructureConstants lam).f a b c *
          covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x a b *
          kappaGenEOM lam α A x c := by
  let sc := kappaStructureConstants lam
  let γ := kappaGamma lam
  let ρ := kappaRho lam
  have hFUp_diff :
      ∀ a b : Fin 4,
        DifferentiableAt ℝ (fun y ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ A y a b) x := by
    intro a b
    have hfun :
        (fun y ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ A y a b) =
        fun y ↦ (minkowskiMetric4 a a * minkowskiMetric4 b b) *
          covFieldStrength sc γ ρ A y a b := by
      ext y; exact kappa_covFieldStrengthUp_apply lam A y a b
    rw [hfun]
    exact (differentiableAt_const _).fun_mul (hF_diff a b)
  have hEC_diff :
      ∀ a : Fin 4, DifferentiableAt ℝ (fun y ↦ covEOM sc minkowskiMetric4 γ ρ A y a) x := by
    intro a
    have hfun :
        (fun y ↦ covEOM sc minkowskiMetric4 γ ρ A y a) =
        fun y ↦
          (∑ c : Fin 4,
              covDeriv sc γ ρ A c (fun z ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ A z c a) y) +
            (1 / 2 : ℝ) *
              (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
                covFieldStrength sc γ ρ A y d' e * sc.f d' e b *
                  covFieldStrengthUp sc minkowskiMetric4 γ ρ A y a b) -
            (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
              covFieldStrength sc γ ρ A y d' e * sc.f a e b *
                covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' b) := by
      ext y; exact covEOM_def sc minkowskiMetric4 γ ρ A y a
    rw [hfun]
    refine ((DifferentiableAt.fun_sum fun c _ ↦ hDFUp_diff c a).fun_add ?_).fun_sub ?_
    · refine (differentiableAt_const (1 / 2 : ℝ)).fun_mul
        (DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
          DifferentiableAt.fun_sum fun e _ ↦ ?_)
      exact ((hF_diff d' e).fun_mul (differentiableAt_const _)).fun_mul (hFUp_diff a b)
    · refine DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
        DifferentiableAt.fun_sum fun e _ ↦ ?_
      exact ((hF_diff d' e).fun_mul (differentiableAt_const _)).fun_mul (hFUp_diff d' b)
  have hT1_diff :
      DifferentiableAt ℝ
        (fun y ↦ ∑ e : Fin 4, ∑ d' : Fin 4,
          covFieldStrength sc γ ρ A y e d' *
            covFieldStrengthUp sc minkowskiMetric4 γ ρ A y e d') x :=
    DifferentiableAt.fun_sum fun e _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
      (hF_diff e d').fun_mul (hFUp_diff e d')
  have hT2_diff :
      ∀ a : Fin 4,
        DifferentiableAt ℝ
          (fun y ↦ ∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
            sc.f b e b * covFieldStrength sc γ ρ A y e d' *
              covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' a) x :=
    fun a ↦ DifferentiableAt.fun_sum fun b _ ↦ DifferentiableAt.fun_sum fun d' _ ↦
      DifferentiableAt.fun_sum fun e _ ↦
        ((differentiableAt_const _).fun_mul (hF_diff e d')).fun_mul (hFUp_diff d' a)
  have hEach :
      ∀ a : Fin 4,
        covDeriv sc γ ρ A a (fun y ↦ kappaGenEOM lam α A y a) x =
        covDeriv sc γ ρ A a (fun y ↦ covEOM sc minkowskiMetric4 γ ρ A y a) x +
          α * (∑ b : Fin 4, sc.f b a b) *
            (∑ e : Fin 4, ∑ d' : Fin 4,
              (covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y e d') x *
                  covFieldStrengthUp sc minkowskiMetric4 γ ρ A x e d' +
                covFieldStrength sc γ ρ A x e d' *
                  covDeriv sc γ ρ A a
                    (fun y ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ A y e d') x)) +
          (4 * α) *
            (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
              sc.f b e b *
                (covDeriv sc γ ρ A a (fun y ↦ covFieldStrength sc γ ρ A y e d') x *
                    covFieldStrengthUp sc minkowskiMetric4 γ ρ A x d' a +
                  covFieldStrength sc γ ρ A x e d' *
                    covDeriv sc γ ρ A a
                      (fun y ↦ covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' a) x)) := by
    intro a
    have hfun :
        (fun y ↦ kappaGenEOM lam α A y a) =
        fun y ↦
          covEOM sc minkowskiMetric4 γ ρ A y a +
            (α * ∑ b : Fin 4, sc.f b a b) *
              (∑ e : Fin 4, ∑ d' : Fin 4,
                covFieldStrength sc γ ρ A y e d' *
                  covFieldStrengthUp sc minkowskiMetric4 γ ρ A y e d') +
            (4 * α) *
              (∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
                sc.f b e b * covFieldStrength sc γ ρ A y e d' *
                  covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' a) := by
      ext y; rw [kappaGenEOM_def, genEOM_def]
    rw [hfun]
    have hT1_c_diff :
        DifferentiableAt ℝ
          (fun y ↦ (α * ∑ b : Fin 4, sc.f b a b) *
            ∑ e : Fin 4, ∑ d' : Fin 4,
              covFieldStrength sc γ ρ A y e d' *
                covFieldStrengthUp sc minkowskiMetric4 γ ρ A y e d') x :=
      (differentiableAt_const _).fun_mul hT1_diff
    have hT2_c_diff :
        DifferentiableAt ℝ
          (fun y ↦ (4 * α) *
            ∑ b : Fin 4, ∑ d' : Fin 4, ∑ e : Fin 4,
              sc.f b e b * covFieldStrength sc γ ρ A y e d' *
                covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' a) x :=
      (differentiableAt_const _).fun_mul (hT2_diff a)
    rw [covDeriv_add sc γ ρ A a ((hEC_diff a).fun_add hT1_c_diff) hT2_c_diff,
      covDeriv_add sc γ ρ A a (hEC_diff a) hT1_c_diff,
      covDeriv_const_mul, covDeriv_const_mul]
    congr 2
    · congr 1
      rw [covDeriv_sum Finset.univ sc γ ρ A a]
      · refine Finset.sum_congr rfl fun e _ ↦ ?_
        rw [covDeriv_sum Finset.univ sc γ ρ A a]
        · refine Finset.sum_congr rfl fun d' _ ↦
            covDeriv_mul sc γ ρ A a (hF_diff e d') (hFUp_diff e d')
        · intro d' _; exact (hF_diff e d').fun_mul (hFUp_diff e d')
      · intro e _; exact DifferentiableAt.fun_sum fun d' _ ↦ (hF_diff e d').fun_mul (hFUp_diff e d')
    · rw [covDeriv_sum Finset.univ sc γ ρ A a]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [covDeriv_sum Finset.univ sc γ ρ A a]
        · refine Finset.sum_congr rfl fun d' _ ↦ ?_
          rw [covDeriv_sum Finset.univ sc γ ρ A a]
          · refine Finset.sum_congr rfl fun e _ ↦ ?_
            have hassoc :
                (fun y ↦ sc.f b e b * covFieldStrength sc γ ρ A y e d' *
                  covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' a) =
                fun y ↦ sc.f b e b *
                  (covFieldStrength sc γ ρ A y e d' *
                    covFieldStrengthUp sc minkowskiMetric4 γ ρ A y d' a) := by
              ext y; ring
            rw [hassoc, covDeriv_const_mul,
              covDeriv_mul sc γ ρ A a (hF_diff e d') (hFUp_diff d' a)]
          · intro e _
            exact ((differentiableAt_const _).fun_mul (hF_diff e d')).fun_mul (hFUp_diff d' a)
        · intro d' _
          exact DifferentiableAt.fun_sum fun e _ ↦
            ((differentiableAt_const _).fun_mul (hF_diff e d')).fun_mul (hFUp_diff d' a)
      · intro b _
        exact DifferentiableAt.fun_sum fun d' _ ↦ DifferentiableAt.fun_sum fun e _ ↦
          ((differentiableAt_const _).fun_mul (hF_diff e d')).fun_mul (hFUp_diff d' a)
  change (∑ a : Fin 4, covDeriv sc γ ρ A a (fun y ↦ kappaGenEOM lam α A y a) x) =
    (1 / 2 : ℝ) * (1 + 12 * α) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        sc.f a b c * covFieldStrength sc γ ρ A x a b * kappaGenEOM lam α A x c
  simp_rw [hEach, Finset.sum_add_distrib]
  rw [hProp4]
  have hDFUp_apply :
      ∀ c a b : Fin 4,
        covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A c
          (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) A y a b) x =
          minkowskiMetric4 a a * minkowskiMetric4 b b *
            covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A c
              (fun y ↦ covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
                (kappaRho lam) A y a b) x := by
    intro c a b
    have hfun :
        (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
          (kappaGamma lam) (kappaRho lam) A y a b) =
        fun y ↦ (minkowskiMetric4 a a * minkowskiMetric4 b b) *
          covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A y a b := by
      ext y; exact kappa_covFieldStrengthUp_apply lam A y a b
    rw [hfun, covDeriv_const_mul, mul_assoc]
  let F : Fin 4 → Fin 4 → ℝ := covFieldStrength sc γ ρ A x
  let DF : Fin 4 → Fin 4 → Fin 4 → ℝ :=
    fun c a b ↦ covDeriv sc γ ρ A c (fun y ↦ covFieldStrength sc γ ρ A y a b) x
  have hF_skew : ∀ a b : Fin 4, F b a = -F a b :=
    fun a b ↦ covFieldStrength_skew sc γ ρ A x b a
  have hDF_skew : ∀ c a b : Fin 4, DF c b a = -DF c a b := by
    intro c a b
    dsimp only [DF]
    have hfun :
        (fun y ↦ covFieldStrength sc γ ρ A y b a) =
        fun y ↦ (-1 : ℝ) * covFieldStrength sc γ ρ A y a b := by
      ext y; rw [covFieldStrength_skew]; ring
    rw [hfun, covDeriv_const_mul]
    ring
  have hB12 : DF 0 1 2 = -DF 1 2 0 - DF 2 0 1 +
      (∑ c : Fin 4, ∑ p : Fin 4, F 0 c * sc.f c p 1 * F p 2) +
      (∑ c : Fin 4, ∑ p : Fin 4, F 1 c * sc.f c p 2 * F p 0) +
      (∑ c : Fin 4, ∑ p : Fin 4, F 2 c * sc.f c p 0 * F p 1) := by
    have h := hBianchi 0 1 2
    rw [covariantBianchiTerm_def, covariantBianchiTerm_def, covariantBianchiTerm_def] at h
    dsimp only [F, DF]
    linarith
  have hB13 : DF 0 1 3 = -DF 1 3 0 - DF 3 0 1 +
      (∑ c : Fin 4, ∑ p : Fin 4, F 0 c * sc.f c p 1 * F p 3) +
      (∑ c : Fin 4, ∑ p : Fin 4, F 1 c * sc.f c p 3 * F p 0) +
      (∑ c : Fin 4, ∑ p : Fin 4, F 3 c * sc.f c p 0 * F p 1) := by
    have h := hBianchi 0 1 3
    rw [covariantBianchiTerm_def, covariantBianchiTerm_def, covariantBianchiTerm_def] at h
    dsimp only [F, DF]
    linarith
  have hB23 : DF 0 2 3 = -DF 2 3 0 - DF 3 0 2 +
      (∑ c : Fin 4, ∑ p : Fin 4, F 0 c * sc.f c p 2 * F p 3) +
      (∑ c : Fin 4, ∑ p : Fin 4, F 2 c * sc.f c p 3 * F p 0) +
      (∑ c : Fin 4, ∑ p : Fin 4, F 3 c * sc.f c p 0 * F p 2) := by
    have h := hBianchi 0 2 3
    rw [covariantBianchiTerm_def, covariantBianchiTerm_def, covariantBianchiTerm_def] at h
    dsimp only [F, DF]
    linarith
  have hOuter :
      ∀ g : Fin 4 → ℝ,
        (∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, sc.f a b c * F a b * g c) =
          2 * lam * (F 0 1 * g 1 + F 0 2 * g 2 + F 0 3 * g 3) := by
    intro g
    simp [sc, kappaStructureConstants_f, Fin.sum_univ_four,
      hF_skew 0 1, hF_skew 0 2, hF_skew 0 3]
    ring
  rw [hOuter (fun c ↦ covEOM sc minkowskiMetric4 γ ρ A x c),
    hOuter (fun c ↦ kappaGenEOM lam α A x c)]
  dsimp only [sc, γ, ρ] at hProp4 hB12 hB13 hB23 ⊢
  simp_rw [kappaGenEOM_def, genEOM_def, covEOM_def, hDFUp_apply, kappa_covFieldStrengthUp_apply]
  dsimp only [F, DF, sc, γ, ρ] at hF_skew hDF_skew hB12 hB13 hB23 ⊢
  simp [kappaStructureConstants_f, minkowskiMetric4_diag, Fin.sum_univ_four,
    hF_skew 0 1, hF_skew 0 2, hF_skew 0 3, hF_skew 1 2, hF_skew 1 3, hF_skew 2 3,
    hDF_skew _ 0 1, hDF_skew _ 0 2, hDF_skew _ 0 3,
    hDF_skew _ 1 2, hDF_skew _ 1 3, hDF_skew _ 2 3,
    hB12, hB13, hB23]
  ring

/-- Unconditional proof of the $\kappa$-Minkowski generalised Noether identity (Section 3.1,
Eqs. (3.3)–(3.5), lines 595–608): for any $C^3$ gauge potential $A$, when $\beta = 4\alpha$ and
$\omega = -4\alpha$, the one-parameter family $\mathcal{E}_G^a$ in Eq. (3.4) satisfies
$\mathcal{D}_a \mathcal{E}_G^a =
\frac{1}{2}(1 + 12\alpha) f^{ab}_c \mathcal{F}_{ab} \mathcal{E}_G^c$. -/
theorem kappa_covDeriv_kappaGenEOM (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hA : ∀ i : Fin 4, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    (∑ a : Fin 4,
      covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a
        (fun y ↦ kappaGenEOM lam α A y a) x) =
    (1 / 2 : ℝ) * (1 + 12 * α) *
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4,
        (kappaStructureConstants lam).f a b c *
          covFieldStrength (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A x a b *
          kappaGenEOM lam α A x c := by
  have hγ_c2 : ∀ r s : Fin 4, ContDiffAt ℝ 2 (fun A' ↦ kappaGamma lam A' r s) (A x) :=
    fun r s ↦ contDiffAt_kappaGamma lam (A x) 2 r s
  have hρ_c2 : ∀ r s : Fin 4, ContDiffAt ℝ 2 (fun A' ↦ kappaRho lam A' r s) (A x) :=
    fun r s ↦ contDiffAt_kappaRho lam (A x) 2 r s
  have hγ_diff : ∀ r s : Fin 4, DifferentiableAt ℝ (fun A' ↦ kappaGamma lam A' r s) (A x) :=
    fun r s ↦ (hγ_c2 r s).differentiableAt (by simp)
  have hρ_diff : ∀ r s : Fin 4, DifferentiableAt ℝ (fun A' ↦ kappaRho lam A' r s) (A x) :=
    fun r s ↦ (hρ_c2 r s).differentiableAt (by simp)
  have hA_c2 : ∀ i : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y i) x :=
    fun i ↦ (hA i).of_le (by norm_num)
  have hM := (kappa_masterEquations lam).on Set.univ
  have hProp4 :=
    covDeriv_covEOM_eq_half_f_F_covEOM (kappaStructureConstants lam) minkowskiMetric4
      minkowskiMetric4_symm (kappaGamma lam) (kappaRho lam) (kappaRhoInv lam) A x
      (Set.mem_univ _) hM (kappa_bianchiTensorB_eq_structureConstants lam (A x))
      (kappaRhoInv_mul_kappaRho lam (A x)) hγ_c2 hρ_c2 hA
  have hBianchi :
      ∀ a b c : Fin 4,
        covariantBianchiTerm (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A x a b c +
          covariantBianchiTerm (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A x b c a +
          covariantBianchiTerm (kappaStructureConstants lam) (kappaGamma lam)
            (kappaRho lam) A x c a b = 0 :=
    fun a b c ↦ covariantDeformedBianchiIdentityAt_of_masterEquations (kappaStructureConstants lam)
      (kappaGamma lam) (kappaRho lam) (kappaRhoInv lam) A x (Set.mem_univ _)
      hM.first hM.second (kappaRhoInv_mul_kappaRho lam (A x))
      (kappa_bianchiTensorB_eq_structureConstants lam (A x)) hγ_diff hρ_diff hA_c2 a b c
  have hF_diff : ∀ a b : Fin 4,
      DifferentiableAt ℝ
        (fun y ↦ covFieldStrength (kappaStructureConstants lam) (kappaGamma lam)
          (kappaRho lam) A y a b) x :=
    fun a b ↦ differentiableAt_covFieldStrength (kappaStructureConstants lam)
      (kappaGamma lam) (kappaRho lam) A x hγ_diff hρ_diff hA_c2 a b
  have hDFUp_diff : ∀ c a : Fin 4,
      DifferentiableAt ℝ
        (covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A c
          (fun y ↦ covFieldStrengthUp (kappaStructureConstants lam) minkowskiMetric4
            (kappaGamma lam) (kappaRho lam) A y c a)) x :=
    fun c a ↦ differentiableAt_covDeriv_covFieldStrengthUp (kappaStructureConstants lam)
      minkowskiMetric4 (kappaGamma lam) (kappaRho lam) A x hγ_c2 hρ_c2 hA c a
  exact kappa_covDeriv_kappaGenEOM_of_facts lam α A x hProp4 hBianchi hF_diff hDFUp_diff

/-- Every $C^3$ gauge potential $A$ satisfies `GeneralisedNoetherIdentity` in 4D $\kappa$-Minkowski
electrodynamics when $\beta = 4\alpha$ and $\omega = -4\alpha$ (backward direction of Eq. (3.3),
line 597). -/
theorem kappa_generalisedNoetherIdentity (lam α : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ))
    (hA : ∀ x : Fin 4 → ℝ, ∀ i : Fin 4, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    GeneralisedNoetherIdentity (kappaStructureConstants lam) minkowskiMetric4
      (kappaGamma lam) (kappaRho lam) α (4 * α) (-4 * α) A :=
  (kappa_generalisedNoetherIdentity_iff lam α A).mpr fun x ↦
    kappa_covDeriv_kappaGenEOM lam α A x (hA x)

/-- Corollary (Eq. (3.7), line 616): at $\alpha = -1/12$, the $\kappa$-Minkowski equations of
motion satisfy $\mathcal{D}_a \mathcal{E}_G^a = 0$ unconditionally for every $C^3$ potential $A$. -/
theorem kappa_covDeriv_kappaGenEOM_neg_one_twelfth (lam : ℝ)
    (A : (Fin 4 → ℝ) → (Fin 4 → ℝ)) (x : Fin 4 → ℝ)
    (hA : ∀ i : Fin 4, ContDiffAt ℝ 3 (fun y ↦ A y i) x) :
    (∑ a : Fin 4,
      covDeriv (kappaStructureConstants lam) (kappaGamma lam) (kappaRho lam) A a
        (fun y ↦ kappaGenEOM lam (-(1 / 12 : ℝ)) A y a) x) = 0 := by
  rw [kappa_covDeriv_kappaGenEOM lam (-(1 / 12 : ℝ)) A x hA]
  ring

end GeneralisedEOMAndNoetherIdentity

end Papers.arxiv_2304_04857
