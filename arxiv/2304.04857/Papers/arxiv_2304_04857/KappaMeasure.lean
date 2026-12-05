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

public import Papers.arxiv_2304_04857.LagrangianDynamics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# $\kappa$-Minkowski Integration Measure Compatibility and Appendix C Scaling Obstruction

This module formalizes Section 2.1.2 (Eqs. (2.21)–(2.25),
lines 420–444) and Appendix C (Eqs. (C.1)–(C.2), lines 956–973)
of V. G. Kupriyanov, M. A. Kurkov, and P. Vitale,
*Lie-Poisson gauge theories and $\kappa$-Minkowski electrodynamics* (`arXiv:2304.04857v2`).

## Main declarations

* `Papers.«arxiv-2304.04857».kappaPoissonBivector`: The $d$-dimensional $\kappa$-Minkowski
  Poisson bivector $\Theta^{ab}(x) = \lambda(\delta^a_0 x^b - \delta^b_0 x^a)$
  (Eq. (2.21)).
* `Papers.«arxiv-2304.04857».weightedGaugeLagrangianDensity`,
  `Papers.«arxiv-2304.04857».IsCompatibleMeasureOn`, and
  `Papers.«arxiv-2304.04857».IsCompatibleMeasure`: The measure-weighted Lagrangian density and the
  compatibility PDE $\partial_a(\mu(x)\Theta^{ab}(x)) = 0$ (Eq. (2.23)).
* `Papers.«arxiv-2304.04857».kappaMeasureFamily`,
  `Papers.«arxiv-2304.04857».kappaMeasureFamily_isCompatibleMeasureOn`,
  `Papers.«arxiv-2304.04857».kappaMeasureFamily_rescale`,
  `Papers.«arxiv-2304.04857».kappaMeasureFamily_limit_rescale`, and
  `Papers.«arxiv-2304.04857».no_kappaMeasureFamily_commutative_limit`: Verification that the
  general solution family
  $\mu(x,\lambda) = \frac{1}{(x^{i_1})^{d-1}} F_\lambda(\dots)$ solves
  $\partial_a(\mu\Theta^{ab}) = 0$ on $\{x \mid x^{i_1} \neq 0\}$ together with the Appendix C
  proof that for $d \geq 2$ no choice of $F_\lambda$ admits the commutative limit
  $\lim_{\lambda \to 0} \mu(x, \lambda) = 1$, even restricted to $\{x \mid x^{i_1} \neq 0\}$.

## Source correspondence

* Section 2.1.2, Eqs. (2.21)–(2.25) (lines 420–444):
  `kappaPoissonBivector`, `weightedGaugeLagrangianDensity`, `IsCompatibleMeasureOn`,
  `IsCompatibleMeasure`, `kappaMeasureFamily`, `kappaMeasureFamily_isCompatibleMeasureOn`
* Appendix C, Eqs. (C.1)–(C.2) (lines 956–973):
  `kappaMeasureFamily_rescale`, `kappaMeasureFamily_limit_rescale`,
  `no_kappaMeasureFamily_commutative_limit`
-/

public section

namespace Papers.arxiv_2304_04857

open Dynamics (partialDeriv)
open scoped BigOperators Matrix

section NonAdmissibleModelsAndAppendixC

/-- The $d$-dimensional $\kappa$-Minkowski Poisson bivector
$\Theta^{ab}(x) = \lambda (\delta^a_0 x^b - \delta^b_0 x^a)$
(Eq. (2.21), line 420). -/
def kappaPoissonBivector {d : ℕ} [NeZero d] (lam : ℝ) (x : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦
    lam * ((if a = 0 then (1 : ℝ) else 0) * x b -
      (if b = 0 then (1 : ℝ) else 0) * x a)

lemma kappaPoissonBivector_def {d : ℕ} [NeZero d] (lam : ℝ) (x : Fin d → ℝ) :
    kappaPoissonBivector lam x =
      Matrix.of fun a b ↦
        lam * ((if a = 0 then (1 : ℝ) else 0) * x b -
          (if b = 0 then (1 : ℝ) else 0) * x a) := by
  rw [kappaPoissonBivector]

@[simp]
lemma kappaPoissonBivector_apply {d : ℕ} [NeZero d] (lam : ℝ) (x : Fin d → ℝ) (a b : Fin d) :
    kappaPoissonBivector lam x a b =
      lam * ((if a = 0 then (1 : ℝ) else 0) * x b -
        (if b = 0 then (1 : ℝ) else 0) * x a) := by
  rw [kappaPoissonBivector_def, Matrix.of_apply]

/-- The measure-weighted classical Lagrangian density
$\mu(x) \left(-\frac{1}{4}\mathcal{F}_{ab}\mathcal{F}_{cd}\eta^{ca}\eta^{bd}\right)$
(Section 2.1.2, line 425). -/
noncomputable def weightedGaugeLagrangianDensity {d : ℕ} (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (μ : (Fin d → ℝ) → ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) : ℝ :=
  μ x * gaugeLagrangianDensity sc η γ ρ A x

lemma weightedGaugeLagrangianDensity_def {d : ℕ} (sc : LieStructureConstants d)
    (η : Matrix (Fin d) (Fin d) ℝ)
    (γ ρ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (μ : (Fin d → ℝ) → ℝ)
    (A : (Fin d → ℝ) → (Fin d → ℝ)) (x : Fin d → ℝ) :
    weightedGaugeLagrangianDensity sc η γ ρ μ A x =
      μ x * gaugeLagrangianDensity sc η γ ρ A x := by
  rw [weightedGaugeLagrangianDensity]

/-- The measure compatibility condition $\partial_a (\mu(x) \Theta^{ab}(x)) = 0$ on a domain
$\Omega \subseteq \mathbb{R}^d$ (Eq. (2.23), line 429). -/
def IsCompatibleMeasureOn {d : ℕ} (Ω : Set (Fin d → ℝ))
    (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (μ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ (b : Fin d),
    ∑ a : Fin d, partialDeriv a (fun y ↦ μ y * Θ y a b) x = 0

lemma isCompatibleMeasureOn_def {d : ℕ} (Ω : Set (Fin d → ℝ))
    (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (μ : (Fin d → ℝ) → ℝ) :
    IsCompatibleMeasureOn Ω Θ μ =
      (∀ x ∈ Ω, ∀ (b : Fin d),
        ∑ a : Fin d, partialDeriv a (fun y ↦ μ y * Θ y a b) x = 0) := by
  rw [IsCompatibleMeasureOn]

@[simp]
lemma isCompatibleMeasureOn_iff {d : ℕ} (Ω : Set (Fin d → ℝ))
    (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ) (μ : (Fin d → ℝ) → ℝ) :
    IsCompatibleMeasureOn Ω Θ μ ↔
      ∀ x ∈ Ω, ∀ (b : Fin d),
        ∑ a : Fin d, partialDeriv a (fun y ↦ μ y * Θ y a b) x = 0 := by
  rw [isCompatibleMeasureOn_def]

/-- The global measure compatibility condition $\partial_a (\mu(x) \Theta^{ab}(x)) = 0$
(Eq. (2.23), line 429). -/
def IsCompatibleMeasure {d : ℕ} (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (μ : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (x : Fin d → ℝ) (b : Fin d),
    ∑ a : Fin d, partialDeriv a (fun y ↦ μ y * Θ y a b) x = 0

lemma isCompatibleMeasure_def {d : ℕ} (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (μ : (Fin d → ℝ) → ℝ) :
    IsCompatibleMeasure Θ μ =
      (∀ (x : Fin d → ℝ) (b : Fin d),
        ∑ a : Fin d, partialDeriv a (fun y ↦ μ y * Θ y a b) x = 0) := by
  rw [IsCompatibleMeasure]

@[simp]
lemma isCompatibleMeasure_iff {d : ℕ} (Θ : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (μ : (Fin d → ℝ) → ℝ) :
    IsCompatibleMeasure Θ μ ↔
      ∀ (x : Fin d → ℝ) (b : Fin d),
        ∑ a : Fin d, partialDeriv a (fun y ↦ μ y * Θ y a b) x = 0 := by
  rw [isCompatibleMeasure_def]

/-- The general solution family $\mu(x, \lambda) = \frac{1}{(x^1)^{d-1}}
F_\lambda\left(\frac{x^2}{x^1}, \dots, \frac{x^{d-1}}{x^1}\right)$ of the measure compatibility
equation (2.23) for $\kappa$-Minkowski non-commutativity
(Eq. (2.24), lines 433–437). Notice $F_\lambda$ is independent of coordinate $0$
($x^0$). -/
noncomputable def kappaMeasureFamily {d : ℕ} [NeZero d] (i₁ : Fin d)
    (F : ℝ → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (lam : ℝ) : ℝ :=
  (1 / (x i₁) ^ (d - 1)) * F lam (fun i ↦ if i = 0 then 0 else x i / x i₁)

lemma kappaMeasureFamily_def {d : ℕ} [NeZero d] (i₁ : Fin d)
    (F : ℝ → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (lam : ℝ) :
    kappaMeasureFamily i₁ F x lam =
      (1 / (x i₁) ^ (d - 1)) * F lam (fun i ↦ if i = 0 then 0 else x i / x i₁) := by
  rw [kappaMeasureFamily]

private lemma partialDeriv_eq_zero_of_const_line {d : ℕ} {g : (Fin d → ℝ) → ℝ}
    {x : Fin d → ℝ} {i : Fin d} (hg : DifferentiableAt ℝ g x)
    (hconst : ∀ t : ℝ, g (fun j ↦ x j + if j = i then t else 0) = g x) :
    partialDeriv i g x = 0 := by
  let φ : ℝ → Fin d → ℝ := fun t j ↦ x j + if j = i then t else 0
  have hpath : HasDerivAt φ (Pi.single i (1 : ℝ)) 0 := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = i
    · subst hj
      simpa [φ] using (hasDerivAt_id (0 : ℝ)).const_add (x j)
    · simpa [φ, hj] using hasDerivAt_const (0 : ℝ) (x j)
  have hφ0 : φ 0 = x := by
    ext j; simp [φ]
  have hcomp := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hg.hasFDerivAt hpath hφ0.symm).deriv
  have hfn : (fun t : ℝ ↦ g (φ t)) = fun _ ↦ g x := funext hconst
  change deriv (g ∘ φ) 0 = fderiv ℝ g x (Pi.single i (1 : ℝ)) at hcomp
  change deriv (fun t : ℝ ↦ g (φ t)) 0 = fderiv ℝ g x (Pi.single i (1 : ℝ)) at hcomp
  rw [hfn, deriv_const] at hcomp
  rw [Dynamics.partialDeriv_apply]
  exact hcomp.symm

/-- Section 2.1.2, Eq. (2.24) (lines 432–438): for any $i_1 \neq 0$ and differentiable
$F_\lambda$, `kappaMeasureFamily i₁ F` satisfies the measure compatibility equation
$\partial_a (\mu(x, \lambda)\Theta^{ab}(x)) = 0$ on the non-singular domain
$\{x \mid x^{i_1} \neq 0\}$. -/
theorem kappaMeasureFamily_isCompatibleMeasureOn {d : ℕ} [NeZero d] {i₁ : Fin d} (hi₁ : i₁ ≠ 0)
    (F : ℝ → (Fin d → ℝ) → ℝ) (lam : ℝ)
    (hF : ∀ x : Fin d → ℝ, x i₁ ≠ 0 →
      DifferentiableAt ℝ (F lam) (fun i ↦ if i = 0 then 0 else x i / x i₁)) :
    IsCompatibleMeasureOn {x : Fin d → ℝ | x i₁ ≠ 0}
      (kappaPoissonBivector lam) (fun x ↦ kappaMeasureFamily i₁ F x lam) := by
  rw [isCompatibleMeasureOn_iff]
  intro x hx b
  change x i₁ ≠ 0 at hx
  have hd_ge : 2 ≤ d := by
    by_contra hlt
    have hle : d ≤ 1 := by omega
    exact hi₁ (Fin.ext (by omega))
  let w : (Fin d → ℝ) → Fin d → ℝ := fun y i ↦ if i = 0 then 0 else y i / y i₁
  have hw_diff : ∀ k : Fin d, DifferentiableAt ℝ (fun y ↦ w y k) x := by
    intro k
    by_cases hk : k = 0
    · simp only [w, hk, ↓reduceIte]; exact differentiableAt_const 0
    · simp only [w, hk, ↓reduceIte]
      have hfn : (fun y : Fin d → ℝ ↦ y k / y i₁) = fun y ↦ y k * (y i₁)⁻¹ := by
        ext y; exact div_eq_mul_inv _ _
      rw [hfn]
      exact DifferentiableAt.mul (differentiableAt_coord k x)
        (DifferentiableAt.inv (differentiableAt_coord i₁ x) hx)
  have hpow_diff : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ (y i₁) ^ (d - 1)) x :=
    DifferentiableAt.pow (differentiableAt_coord i₁ x) (d - 1)
  have hinv_diff : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) x := by
    have hfn :
        (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) = fun y ↦ ((y i₁) ^ (d - 1))⁻¹ := by
      ext y; exact one_div _
    rw [hfn]
    exact DifferentiableAt.inv hpow_diff (pow_ne_zero _ hx)
  have hF_comp_diff : DifferentiableAt ℝ (fun y ↦ F lam (w y)) x :=
    (hF x hx).comp x (differentiableAt_pi.mpr hw_diff)
  have hμ_diff : DifferentiableAt ℝ (fun y ↦ kappaMeasureFamily i₁ F y lam) x := by
    have hfn :
        (fun y ↦ kappaMeasureFamily i₁ F y lam) =
          fun y ↦ (1 / (y i₁) ^ (d - 1)) * F lam (w y) := by
      ext y; exact kappaMeasureFamily_def i₁ F y lam
    rw [hfn]
    exact DifferentiableAt.mul hinv_diff hF_comp_diff
  by_cases hb : b = 0
  · subst hb
    have hterm0 :
        partialDeriv 0 (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y 0 0) x =
          0 := by
      have hfn :
          (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y 0 0) = 0 := by
        ext y; simp [kappaPoissonBivector_apply]
      rw [hfn]
      exact Dynamics.partialDeriv_const 0 0 x
    have hpow_deriv :
        ∀ a : Fin d,
          partialDeriv a (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) x =
            if a = i₁ then -(((d - 1 : ℕ) : ℝ) * (x i₁) ^ (d - 1 - 1)) / ((x i₁) ^ (d - 1)) ^ 2
            else 0 := by
      intro a
      rw [Dynamics.partialDeriv_div a (differentiableAt_const 1) hpow_diff (pow_ne_zero _ hx),
        Dynamics.partialDeriv_const, zero_mul, zero_sub, one_mul]
      have hp :
          HasDerivAt (fun u : ℝ ↦ u ^ (d - 1))
            (((d - 1 : ℕ) : ℝ) * (x i₁) ^ (d - 1 - 1)) (x i₁) :=
        hasDerivAt_pow (d - 1) (x i₁)
      have hcomp := Dynamics.partialDeriv_comp_real a hp.differentiableAt
        (differentiableAt_coord i₁ x)
      change partialDeriv a (fun y : Fin d → ℝ ↦ (y i₁) ^ (d - 1)) x = _ at hcomp
      rw [hcomp, hp.deriv, partialDeriv_coord]
      by_cases ha : a = i₁
      · subst ha; simp
      · have ha' : i₁ ≠ a := Ne.symm ha
        simp [ha, ha']
    have hw_deriv :
        ∀ a k : Fin d,
          partialDeriv a (fun y ↦ w y k) x =
            if k = 0 then 0
            else ((if k = a then (1 : ℝ) else 0) * x i₁ -
              x k * (if i₁ = a then (1 : ℝ) else 0)) / (x i₁) ^ 2 := by
      intro a k
      by_cases hk : k = 0
      · simp only [w, hk, ↓reduceIte]
        exact Dynamics.partialDeriv_const a 0 x
      · simp only [w, hk, ↓reduceIte]
        rw [Dynamics.partialDeriv_div a (differentiableAt_coord k x)
            (differentiableAt_coord i₁ x) hx,
          partialDeriv_coord, partialDeriv_coord]
    have hF_deriv :
        ∀ a : Fin d,
          partialDeriv a (fun y ↦ F lam (w y)) x =
            ∑ k : Fin d, partialDeriv k (F lam) (w x) * partialDeriv a (fun y ↦ w y k) x :=
      fun a ↦ Dynamics.partialDeriv_comp_vec (hF x hx) (differentiableAt_pi.mpr hw_diff) a
    have hterm_nz :
        ∀ a : Fin d, a ≠ 0 →
          partialDeriv a
              (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y a 0) x =
          (partialDeriv a (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) x * F lam (w x) +
              (1 / (x i₁) ^ (d - 1)) * partialDeriv a (fun y ↦ F lam (w y)) x) * (-lam * x a) +
            ((1 / (x i₁) ^ (d - 1)) * F lam (w x)) * (-lam) := by
      intro a ha
      have hpb :
          (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y a 0) =
            fun y ↦ kappaMeasureFamily i₁ F y lam * (-lam * y a) := by
        ext y; simp [kappaPoissonBivector_apply, ha]
      have hlin_diff : DifferentiableAt ℝ (fun y : Fin d → ℝ ↦ -lam * y a) x :=
        DifferentiableAt.mul (differentiableAt_const (-lam)) (differentiableAt_coord a x)
      rw [hpb, Dynamics.partialDeriv_mul a hμ_diff hlin_diff]
      have hμ_deriv :
          partialDeriv a (fun y ↦ kappaMeasureFamily i₁ F y lam) x =
            partialDeriv a (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) x * F lam (w x) +
              (1 / (x i₁) ^ (d - 1)) * partialDeriv a (fun y ↦ F lam (w y)) x := by
        have hfn :
            (fun y ↦ kappaMeasureFamily i₁ F y lam) =
              fun y ↦ (1 / (y i₁) ^ (d - 1)) * F lam (w y) := by
          ext y; exact kappaMeasureFamily_def i₁ F y lam
        rw [hfn, Dynamics.partialDeriv_mul a hinv_diff hF_comp_diff]
      rw [hμ_deriv, partialDeriv_linear_coord a (-lam) x a]
      simp [kappaMeasureFamily_def, w]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin d)), hterm0, zero_add]
    have hsum_eq :
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          partialDeriv a
            (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y a 0) x) =
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          partialDeriv a (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) x *
            F lam (w x) * (-lam * x a)) +
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          (1 / (x i₁) ^ (d - 1)) * partialDeriv a (fun y ↦ F lam (w y)) x * (-lam * x a)) +
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          (1 / (x i₁) ^ (d - 1)) * F lam (w x) * (-lam)) := by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [hterm_nz a (Finset.ne_of_mem_erase ha)]
      ring
    rw [hsum_eq]
    have hp1 :
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          partialDeriv a (fun y : Fin d → ℝ ↦ 1 / (y i₁) ^ (d - 1)) x *
            F lam (w x) * (-lam * x a)) =
        -(((d - 1 : ℕ) : ℝ) * (1 / (x i₁) ^ (d - 1)) * F lam (w x) * (-lam)) := by
      have hi_mem : i₁ ∈ Finset.univ.erase (0 : Fin d) :=
        Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩
      rw [Finset.sum_eq_single i₁]
      · simp only [hpow_deriv i₁, ↓reduceIte]
        have hxpow : x i₁ * (x i₁) ^ (d - 1 - 1) = (x i₁) ^ (d - 1) := by
          have hd1 : 1 ≤ d - 1 := by omega
          conv_rhs => rw [← Nat.sub_add_cancel hd1, pow_succ']
        have hpow_ne : (x i₁) ^ (d - 1) ≠ 0 := pow_ne_zero _ hx
        calc
          -(((d - 1 : ℕ) : ℝ) * (x i₁) ^ (d - 1 - 1)) / ((x i₁) ^ (d - 1)) ^ 2 *
              F lam (w x) * (-lam * x i₁)
            = (((d - 1 : ℕ) : ℝ) * (x i₁ * (x i₁) ^ (d - 1 - 1))) / ((x i₁) ^ (d - 1)) ^ 2 *
                F lam (w x) * lam := by ring
          _ = (((d - 1 : ℕ) : ℝ) * (x i₁) ^ (d - 1)) / ((x i₁) ^ (d - 1)) ^ 2 *
                F lam (w x) * lam := by rw [hxpow]
          _ = -(((d - 1 : ℕ) : ℝ) * (1 / (x i₁) ^ (d - 1)) * F lam (w x) * (-lam)) := by
                field_simp [hpow_ne]
      · intro a _ hai
        simp only [hpow_deriv a, hai, ↓reduceIte]
        ring
      · intro hnot; exact (hnot hi_mem).elim
    have hp2 :
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          (1 / (x i₁) ^ (d - 1)) * partialDeriv a (fun y ↦ F lam (w y)) x * (-lam * x a)) = 0 := by
      simp_rw [hF_deriv, hw_deriv, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hk : k = 0
      · simp [hk]
      · have hk_mem : k ∈ Finset.univ.erase (0 : Fin d) :=
          Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩
        have hi_mem : i₁ ∈ Finset.univ.erase (0 : Fin d) :=
          Finset.mem_erase.mpr ⟨hi₁, Finset.mem_univ i₁⟩
        have hinner :
            (∑ a ∈ Finset.univ.erase (0 : Fin d),
              (1 / (x i₁) ^ (d - 1)) * (partialDeriv k (F lam) (w x) *
                (if k = 0 then 0
                else ((if k = a then (1 : ℝ) else 0) * x i₁ -
                  x k * (if i₁ = a then (1 : ℝ) else 0)) / (x i₁) ^ 2)) * (-lam * x a)) = 0 := by
          simp only [hk, ↓reduceIte]
          simp_rw [sub_div, mul_sub, sub_mul, Finset.sum_sub_distrib]
          have ha_k :
              (∑ a ∈ Finset.univ.erase (0 : Fin d),
                (1 / (x i₁) ^ (d - 1)) * (partialDeriv k (F lam) (w x) *
                  (((if k = a then (1 : ℝ) else 0) * x i₁) / (x i₁) ^ 2)) * (-lam * x a)) =
              (1 / (x i₁) ^ (d - 1)) * (partialDeriv k (F lam) (w x) *
                ((x k * x i₁) / (x i₁) ^ 2)) * (-lam) := by
            rw [Finset.sum_eq_single k]
            · simp only [↓reduceIte]; ring
            · intro a _ hak; simp only [hak.symm, ↓reduceIte]; ring
            · intro hnot; exact (hnot hk_mem).elim
          have ha_i :
              (∑ a ∈ Finset.univ.erase (0 : Fin d),
                (1 / (x i₁) ^ (d - 1)) * (partialDeriv k (F lam) (w x) *
                  ((x k * (if i₁ = a then (1 : ℝ) else 0)) / (x i₁) ^ 2)) * (-lam * x a)) =
              (1 / (x i₁) ^ (d - 1)) * (partialDeriv k (F lam) (w x) *
                ((x k * x i₁) / (x i₁) ^ 2)) * (-lam) := by
            rw [Finset.sum_eq_single i₁]
            · simp only [↓reduceIte]; ring
            · intro a _ hai; simp only [hai.symm, ↓reduceIte]; ring
            · intro hnot; exact (hnot hi_mem).elim
          linarith
        exact hinner
    have hp3 :
        (∑ a ∈ Finset.univ.erase (0 : Fin d),
          (1 / (x i₁) ^ (d - 1)) * F lam (w x) * (-lam)) =
        ((d - 1 : ℕ) : ℝ) * (1 / (x i₁) ^ (d - 1)) * F lam (w x) * (-lam) := by
      simp [Finset.card_erase_of_mem (Finset.mem_univ (0 : Fin d)), Fintype.card_fin]
      ring
    rw [hp1, hp2, hp3]
    ring
  · have hterm_zero :
        ∀ a : Fin d,
          partialDeriv a
            (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y a b) x = 0 := by
      intro a
      by_cases ha : a = 0
      · subst ha
        have hpb_fn : (fun y ↦ kappaPoissonBivector lam y 0 b) = fun y ↦ lam * y b := by
          ext y; simp [kappaPoissonBivector_apply, hb]
        have hpb_diff : DifferentiableAt ℝ (fun y ↦ kappaPoissonBivector lam y 0 b) x := by
          rw [hpb_fn]
          exact DifferentiableAt.mul (differentiableAt_const lam) (differentiableAt_coord b x)
        refine partialDeriv_eq_zero_of_const_line
          (DifferentiableAt.mul hμ_diff hpb_diff) fun t ↦ ?_
        have h_w :
            (fun i : Fin d ↦
              if i = 0 then (0 : ℝ)
              else (x i + if i = 0 then t else 0) / (x i₁ + if i₁ = 0 then t else 0)) =
            fun i : Fin d ↦ if i = 0 then 0 else x i / x i₁ := by
          ext i
          by_cases hi : i = 0
          · simp [hi]
          · simp [hi, hi₁]
        rw [kappaMeasureFamily_def, kappaMeasureFamily_def, h_w]
        simp only [kappaPoissonBivector_apply, hi₁, hb, ↓reduceIte, add_zero]; ring
      · have hzero_fn :
            (fun y ↦ kappaMeasureFamily i₁ F y lam * kappaPoissonBivector lam y a b) = 0 := by
          ext y
          simp [kappaPoissonBivector_apply, ha, hb]
        rw [hzero_fn]
        exact Dynamics.partialDeriv_const a 0 x
    exact Finset.sum_eq_zero fun a _ ↦ hterm_zero a

/-- Appendix C, Eq. (C.1) (line 962): under a coordinate rescaling $x \mapsto \Omega x$
with $\Omega \neq 0$, the general $\kappa$-Minkowski measure solution (2.24) rescales
homogeneously of degree $1 - d$:
$\mu(\Omega x, \lambda) = \Omega^{1-d} \mu(x, \lambda)$. -/
theorem kappaMeasureFamily_rescale {d : ℕ} [NeZero d] (i₁ : Fin d)
    (F : ℝ → (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) (lam Ω : ℝ) (hΩ : Ω ≠ 0) :
    kappaMeasureFamily i₁ F (fun i ↦ Ω * x i) lam =
      (1 / Ω ^ (d - 1)) * kappaMeasureFamily i₁ F x lam := by
  rw [kappaMeasureFamily_def, kappaMeasureFamily_def]
  have hratios :
      (fun i : Fin d ↦ if i = 0 then (0 : ℝ) else (Ω * x i) / (Ω * x i₁)) =
        fun i ↦ if i = 0 then 0 else x i / x i₁ := by
    ext i
    split_ifs
    · rfl
    · exact mul_div_mul_left (x i) (x i₁) hΩ
  rw [hratios, mul_pow]
  ring

/-- Appendix C, Eq. (C.2) (line 967): if the commutative limit
$\mu_0(x) = \lim_{\lambda \to 0} \mu(x, \lambda)$ exists, it inherits the scaling law
$\mu_0(\Omega x) = \Omega^{1-d} \mu_0(x)$ for all $\Omega \neq 0$. -/
theorem kappaMeasureFamily_limit_rescale {d : ℕ} [NeZero d] (i₁ : Fin d)
    (F : ℝ → (Fin d → ℝ) → ℝ) (μ₀ : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) (Ω : ℝ) (hΩ : Ω ≠ 0)
    (hlim_x : Filter.Tendsto (fun lam ↦ kappaMeasureFamily i₁ F x lam)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (μ₀ x)))
    (hlim_Ωx : Filter.Tendsto (fun lam ↦ kappaMeasureFamily i₁ F (fun i ↦ Ω * x i) lam)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds (μ₀ (fun i ↦ Ω * x i)))) :
    μ₀ (fun i ↦ Ω * x i) = (1 / Ω ^ (d - 1)) * μ₀ x := by
  have hfun :
      (fun lam ↦ kappaMeasureFamily i₁ F (fun i ↦ Ω * x i) lam) =
        fun lam ↦ (1 / Ω ^ (d - 1)) * kappaMeasureFamily i₁ F x lam := by
    ext lam
    exact kappaMeasureFamily_rescale i₁ F x lam Ω hΩ
  rw [hfun] at hlim_Ωx
  have hlim_mul :
      Filter.Tendsto (fun lam ↦ (1 / Ω ^ (d - 1)) * kappaMeasureFamily i₁ F x lam)
        (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ((1 / Ω ^ (d - 1)) * μ₀ x)) :=
    hlim_x.const_mul (1 / Ω ^ (d - 1))
  exact tendsto_nhds_unique hlim_Ωx hlim_mul

/-- Appendix C (lines 956–973): for $d \geq 2$, no choice of $F_\lambda$ in the
$\kappa$-Minkowski measure family (2.24) can satisfy the punctured commutative limit
condition $\lim_{\lambda \to 0, \lambda \neq 0} \mu(x, \lambda) = 1$ (Eq. (2.25)),
even when restricted to the non-singular domain $\{x \mid x^{i_1} \neq 0\}$. -/
theorem no_kappaMeasureFamily_commutative_limit {d : ℕ} [NeZero d] (hd : 2 ≤ d) (i₁ : Fin d)
    (F : ℝ → (Fin d → ℝ) → ℝ) :
    ¬ ∀ x ∈ {y : Fin d → ℝ | y i₁ ≠ 0},
        Filter.Tendsto (fun lam ↦ kappaMeasureFamily i₁ F x lam)
          (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
  intro hlim
  have hx1 : (fun _ : Fin d ↦ (1 : ℝ)) ∈ {y : Fin d → ℝ | y i₁ ≠ 0} := by simp
  have hx2 : (fun _ : Fin d ↦ (2 : ℝ) * 1) ∈ {y : Fin d → ℝ | y i₁ ≠ 0} := by simp
  have hscale :=
    kappaMeasureFamily_limit_rescale i₁ F (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ)) (2 : ℝ)
      (by norm_num) (hlim (fun _ ↦ 1) hx1) (hlim (fun _ ↦ 2 * 1) hx2)
  have hpow_gt : (1 : ℝ) < (2 : ℝ) ^ (d - 1) := by
    have hd1 : 1 ≤ d - 1 := Nat.le_sub_of_add_le hd
    calc
      (1 : ℝ) < (2 : ℝ) ^ (1 : ℕ) := by norm_num
      _ ≤ (2 : ℝ) ^ (d - 1) := pow_le_pow_right₀ (by norm_num) hd1
  have hpow_ne : (2 : ℝ) ^ (d - 1) ≠ 0 := by linarith
  have h1 : (2 : ℝ) ^ (d - 1) = 1 := by
    have hmul := congr_arg (fun z ↦ (2 : ℝ) ^ (d - 1) * z) hscale
    change (2 : ℝ) ^ (d - 1) * 1 = (2 : ℝ) ^ (d - 1) * (1 / (2 : ℝ) ^ (d - 1) * 1) at hmul
    rw [mul_one, ← mul_assoc, mul_one_div_cancel hpow_ne, one_mul] at hmul
    exact hmul
  linarith

end NonAdmissibleModelsAndAppendixC

end Papers.arxiv_2304_04857
