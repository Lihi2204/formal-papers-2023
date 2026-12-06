module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pascal R Karam, Bassam Bamieh, "Implicit
   Boundary Conditions in Partial Differential Equations Discretizations: Identifying Spurious
   Modes and Model Reduction", arXiv:2306.15802, https://arxiv.org/abs/2306.15802, DOI:
   https://doi.org/10.1016/j.jcp.2023.112743. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Basic
public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.Algebra.Module.Submodule.Range
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2306_15802.ModeQuality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Algebra.Order.Field

/-!
# PDE Benchmark Models, Analytical Spectra, and Generalized Eigenvalue Criterion

This module formalizes the three PDE benchmark systems, analytical spectral characterizations,
generalized eigenvalue subspace criterion, and initial conditions from Karam and Bamieh
(`arXiv:2306.15802`, Sections 3.1, 3.2.3, and 4):

1. **Canuto hyperbolic PDE system (Section 3.1)**:
   $$\partial_t \begin{bmatrix} \psi_1 \\ \psi_2 \end{bmatrix}
   = -\begin{bmatrix} \tfrac{1}{2}\partial_x & \partial_x \\
   \partial_x & \tfrac{1}{2}\partial_x \end{bmatrix}
   \begin{bmatrix} \psi_1 \\ \psi_2 \end{bmatrix}, \qquad \psi_1(t, \pm 1) = 0,$$
   its purely imaginary spectrum $\bar{\lambda}_k = i\frac{3\pi}{8}k$ ($k \in \mathbb{Z}$) with
   explicit eigenfunctions, and its block collocation discretization.
2. **Generalized eigenvalue problems and the Orr--Sommerfeld equation (Section 3.2.3)**:
   coincidence of $\mathrm{span}\{\mathrm{Re}(A\tilde{w}), \mathrm{Im}(A\tilde{w})\}$ and
   $\mathrm{span}\{\mathrm{Re}(E\tilde{w}), \mathrm{Im}(E\tilde{w})\}$ for nonzero generalized
   eigenpairs, compatibility with $\ker(C) = \mathrm{range}(M)$, and the $\mathbb{C}$-linear
   Orr--Sommerfeld operators for plane Poiseuille flow $\bar{u}(z) = 1 - z^2$.
3. **1D acoustic wave equation and initial profiles (Section 4)**:
   $$\partial_t \begin{bmatrix} p \\ u \end{bmatrix}
   = \begin{bmatrix} 0 & \partial_x \\ \partial_x & 0 \end{bmatrix}
   \begin{bmatrix} p \\ u \end{bmatrix}, \qquad p(\pm 1, t) = 0,$$
   its implicit boundary condition hierarchy $\partial_x^{2k} p(\pm 1, t) = 0$ and
   $\partial_x^{2k+1} u(\pm 1, t) = 0$, exact modes $\lambda_k = i\frac{k\pi}{2}$, and
   compactly supported / sinusoidal initial profiles.

## Main declarations

- `Papers.arxiv_2306_15802.canutoExactEigenvalue`, `IsCanutoEigenpair`,
  `canutoEigenfunc₁`, `canutoEigenfunc₂`, `canuto_isEigenvalue_iff`,
  `canutoDiscMatrix`, `canutoDiscBC`, `mem_ker_canutoDiscBC_iff`
- `Papers.arxiv_2306_15802.IsGenEigenpair`, `span_real_imag_eq_of_isGenEigenpair`,
  `poiseuilleBaseFlow`, `orrSommerfeldE`, `orrSommerfeldA`, `orrSommerfeldBC`,
  `orrSommerfeldBC_orrSommerfeldA_eq_smul`
- `Papers.arxiv_2306_15802.IsSmoothAcousticSolution`, `acoustic_implicit_dirichlet_bc`,
  `acousticExactEigenvalue`, `acousticEigenPressure`, `acousticEigenVelocity`,
  `acousticHardIC`, `acousticEasyIC`

## Source correspondence

Corresponds to `JCP_revision_final.tex`, Section 3.1 (lines
791--830), Section 3.2.3 (lines 1260--1328), and Section 4 (lines 1434--1470), under standard
Lean axioms.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15802

open Matrix

/-! ### Smoothness and mixed-partial helpers -/

section SmoothHelpers

private theorem hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x :=
  Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)

private theorem hasDerivAt_cexp_comp {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (f y)) (Complex.exp (f x) * f') x := by
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using (Complex.hasDerivAt_exp (f x)).scomp x hf

private abbrev acousticSpaceSet : Set ℝ := Set.Icc (-1 : ℝ) 1

private abbrev acousticTimeSet : Set ℝ := Set.Ici (0 : ℝ)

private abbrev acousticDomain : Set (ℝ × ℝ) := acousticSpaceSet ×ˢ acousticTimeSet

private theorem uniqueDiffOn_acousticSpace : UniqueDiffOn ℝ acousticSpaceSet :=
  uniqueDiffOn_Icc (by norm_num)

private theorem uniqueDiffOn_acousticTime : UniqueDiffOn ℝ acousticTimeSet :=
  uniqueDiffOn_Ici 0

private theorem uniqueDiffOn_acousticDomain : UniqueDiffOn ℝ acousticDomain :=
  UniqueDiffOn.prod uniqueDiffOn_acousticSpace uniqueDiffOn_acousticTime

private theorem mem_closure_interior_acousticDomain {p : ℝ × ℝ} (hp : p ∈ acousticDomain) :
    p ∈ closure (interior acousticDomain) := by
  have hcl : closure (interior acousticDomain) = acousticDomain := by
    simp only [acousticDomain, acousticSpaceSet, acousticTimeSet, interior_prod_eq, interior_Icc,
      interior_Ici, closure_prod_eq, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1), closure_Ioi]
  rwa [hcl]

private theorem derivWithin_first_eq_fderivWithin {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g acousticDomain) {x t : ℝ}
    (hx : x ∈ acousticSpaceSet) (ht : t ∈ acousticTimeSet) :
    derivWithin (fun y ↦ g (y, t)) acousticSpaceSet x =
      fderivWithin ℝ g acousticDomain (x, t) (1, 0) := by
  have hlin : HasFDerivWithinAt (fun y : ℝ ↦ (y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) acousticSpaceSet x :=
    (hasFDerivWithinAt_id x acousticSpaceSet).prodMk
      (hasFDerivWithinAt_const t x acousticSpaceSet)
  have hmaps : Set.MapsTo (fun y : ℝ ↦ (y, t)) acousticSpaceSet acousticDomain :=
    fun y hy ↦ ⟨hy, ht⟩
  have hg_fderiv : HasFDerivWithinAt g (fderivWithin ℝ g acousticDomain (x, t))
      acousticDomain (x, t) :=
    (hg.differentiableOn (by simp) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hcomp := hg_fderiv.comp x hlin hmaps
  exact hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticSpace x hx)

private theorem derivWithin_second_eq_fderivWithin {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g acousticDomain) {x t : ℝ}
    (hx : x ∈ acousticSpaceSet) (ht : t ∈ acousticTimeSet) :
    derivWithin (fun s ↦ g (x, s)) acousticTimeSet t =
      fderivWithin ℝ g acousticDomain (x, t) (0, 1) := by
  have hlin : HasFDerivWithinAt (fun s : ℝ ↦ (x, s))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) acousticTimeSet t :=
    (hasFDerivWithinAt_const x t acousticTimeSet).prodMk (hasFDerivWithinAt_id t acousticTimeSet)
  have hmaps : Set.MapsTo (fun s : ℝ ↦ (x, s)) acousticTimeSet acousticDomain :=
    fun s hs ↦ ⟨hx, hs⟩
  have hg_fderiv : HasFDerivWithinAt g (fderivWithin ℝ g acousticDomain (x, t))
      acousticDomain (x, t) :=
    (hg.differentiableOn (by simp) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hcomp := hg_fderiv.comp t hlin hmaps
  exact hcomp.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticTime t ht)

private theorem contDiffOn_derivWithin_first {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g acousticDomain) :
    ContDiffOn ℝ ⊤ (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ g (y, p.2)) acousticSpaceSet p.1)
      acousticDomain := by
  have hcongr : Set.EqOn
      (fun p : ℝ × ℝ ↦ derivWithin (fun y ↦ g (y, p.2)) acousticSpaceSet p.1)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘ fderivWithin ℝ g acousticDomain)
      acousticDomain := fun ⟨x, t⟩ ⟨hx, ht⟩ ↦ derivWithin_first_eq_fderivWithin hg hx ht
  exact ((ContinuousLinearMap.contDiff _).comp_contDiffOn
    (hg.fderivWithin uniqueDiffOn_acousticDomain le_top)).congr hcongr

private theorem derivWithin_swap {g : ℝ × ℝ → ℝ} (hg : ContDiffOn ℝ ⊤ g acousticDomain) {x t : ℝ}
    (hx : x ∈ acousticSpaceSet) (ht : t ∈ acousticTimeSet) :
    derivWithin (fun s ↦ derivWithin (fun y ↦ g (y, s)) acousticSpaceSet x) acousticTimeSet t =
      derivWithin (fun y ↦ derivWithin (fun s ↦ g (y, s)) acousticTimeSet t)
        acousticSpaceSet x := by
  have h1 : Set.EqOn (fun s ↦ derivWithin (fun y ↦ g (y, s)) acousticSpaceSet x)
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘
        (fun s ↦ fderivWithin ℝ g acousticDomain (x, s))) acousticTimeSet :=
    fun s hs ↦ derivWithin_first_eq_fderivWithin hg hx hs
  have h2 : Set.EqOn (fun y ↦ derivWithin (fun s ↦ g (y, s)) acousticTimeSet t)
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘
        (fun y ↦ fderivWithin ℝ g acousticDomain (y, t))) acousticSpaceSet :=
    fun y hy ↦ derivWithin_second_eq_fderivWithin hg hy ht
  have hf' : ContDiffOn ℝ ⊤ (fderivWithin ℝ g acousticDomain) acousticDomain :=
    hg.fderivWithin uniqueDiffOn_acousticDomain le_top
  have hlin1 : HasFDerivWithinAt (fun s : ℝ ↦ (x, s))
      ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) acousticTimeSet t :=
    (hasFDerivWithinAt_const x t acousticTimeSet).prodMk (hasFDerivWithinAt_id t acousticTimeSet)
  have hlin2 : HasFDerivWithinAt (fun y : ℝ ↦ (y, t))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) acousticSpaceSet x :=
    (hasFDerivWithinAt_id x acousticSpaceSet).prodMk
      (hasFDerivWithinAt_const t x acousticSpaceSet)
  have hf'_xt : HasFDerivWithinAt (fderivWithin ℝ g acousticDomain)
      (fderivWithin ℝ (fderivWithin ℝ g acousticDomain) acousticDomain (x, t))
      acousticDomain (x, t) :=
    (hf'.differentiableOn (by simp) (x, t) ⟨hx, ht⟩).hasFDerivWithinAt
  have hd1 : HasDerivWithinAt (fun s ↦ fderivWithin ℝ g acousticDomain (x, s))
      (fderivWithin ℝ (fderivWithin ℝ g acousticDomain) acousticDomain (x, t) (0, 1))
      acousticTimeSet t :=
    (hf'_xt.comp t hlin1 (fun _ hs ↦ Set.mk_mem_prod hx hs)).hasDerivWithinAt
  have hd2 : HasDerivWithinAt (fun y ↦ fderivWithin ℝ g acousticDomain (y, t))
      (fderivWithin ℝ (fderivWithin ℝ g acousticDomain) acousticDomain (x, t) (1, 0))
      acousticSpaceSet x :=
    (hf'_xt.comp x hlin2 (fun _ hy ↦ Set.mk_mem_prod hy ht)).hasDerivWithinAt
  rw [derivWithin_congr h1 (h1 ht), derivWithin_congr h2 (h2 hx)]
  have hc1 : HasDerivWithinAt
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))) ∘
        (fun s ↦ fderivWithin ℝ g acousticDomain (x, s)))
      (fderivWithin ℝ (fderivWithin ℝ g acousticDomain) acousticDomain (x, t) (0, 1) (1, 0))
      acousticTimeSet t :=
    (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt t hd1
  have hc2 : HasDerivWithinAt
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))) ∘
        (fun y ↦ fderivWithin ℝ g acousticDomain (y, t)))
      (fderivWithin ℝ (fderivWithin ℝ g acousticDomain) acousticDomain (x, t) (1, 0) (0, 1))
      acousticSpaceSet x :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt.comp_hasDerivWithinAt x hd2
  rw [hc1.derivWithin (uniqueDiffOn_acousticTime t ht),
    hc2.derivWithin (uniqueDiffOn_acousticSpace x hx)]
  have hsymm := (hg (x, t) ⟨hx, ht⟩).isSymmSndFDerivWithinAt (by simp) uniqueDiffOn_acousticDomain
    (mem_closure_interior_acousticDomain ⟨hx, ht⟩) ⟨hx, ht⟩
  exact hsymm.eq (0, 1) (1, 0)

private theorem derivWithin_iteratedDerivWithin_swap {g : ℝ × ℝ → ℝ}
    (hg : ContDiffOn ℝ ⊤ g acousticDomain) (m : ℕ) {x t : ℝ}
    (hx : x ∈ acousticSpaceSet) (ht : t ∈ acousticTimeSet) :
    derivWithin (fun s ↦ iteratedDerivWithin m (fun y ↦ g (y, s)) acousticSpaceSet x)
        acousticTimeSet t =
      iteratedDerivWithin m (fun y ↦ derivWithin (fun s ↦ g (y, s)) acousticTimeSet t)
        acousticSpaceSet x := by
  induction m generalizing g x with
  | zero => simp
  | succ m ih =>
    simp_rw [iteratedDerivWithin_succ']
    rw [ih (contDiffOn_derivWithin_first hg) hx]
    exact iteratedDerivWithin_congr (fun y hy ↦ derivWithin_swap hg hy ht) hx

private theorem iteratedDeriv_add_orders_complex (m n : ℕ) (f : ℝ → ℂ) :
    iteratedDeriv m (iteratedDeriv n f) = iteratedDeriv (m + n) f := by
  simp [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply]

private theorem iteratedDerivWithin_eq_zero_of_eqOn_Ici {f : ℝ → ℝ}
    (hzero : ∀ s : ℝ, 0 ≤ s → f s = 0) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    iteratedDerivWithin k f (Set.Ici 0) t = 0 := by
  have heq : Set.EqOn f 0 (Set.Ici 0) := fun s hs ↦ hzero s hs
  rw [iteratedDerivWithin_congr heq ht, iteratedDerivWithin_const_zero]

private theorem contDiff_iteratedDeriv_complex {φ : ℝ → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (m : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv m φ) := by
  refine contDiff_of_differentiable_iteratedDeriv (n := (⊤ : ℕ∞)) fun k _ ↦ ?_
  rw [iteratedDeriv_add_orders_complex k m φ]
  exact hφ.differentiable_iteratedDeriv (k + m)
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (k + m)))

end SmoothHelpers

/-! ### Section 3.1: Canuto Hyperbolic PDE System and Analytical Spectrum -/

section CanutoSystem

/-- Exact analytical eigenvalues $\bar{\lambda}_k = i\frac{3\pi}{8}k$ ($k \in \mathbb{Z}$) of the
Canuto hyperbolic PDE system on $[-1, 1]$. -/
@[expose] noncomputable def canutoExactEigenvalue (k : ℤ) : ℂ :=
  Complex.I * (3 * Real.pi / 8) * (k : ℂ)

/-- Definitional unfolding of `canutoExactEigenvalue`. -/
theorem canutoExactEigenvalue_def (k : ℤ) :
    canutoExactEigenvalue k = Complex.I * (3 * Real.pi / 8) * (k : ℂ) := rfl

/-- Evaluation of `canutoExactEigenvalue`. -/
@[simp, grind =]
theorem canutoExactEigenvalue_apply (k : ℤ) :
    canutoExactEigenvalue k = Complex.I * (3 * Real.pi / 8) * (k : ℂ) := rfl

/-- Spatial eigenvalue problem for the Canuto hyperbolic system on $[-1, 1]$ with homogeneous
Dirichlet boundary conditions $\varphi_1(\pm 1) = 0$. -/
def IsCanutoEigenpair (lam : ℂ) (φ₁ φ₂ : ℝ → ℂ) : Prop :=
  ContDiff ℝ 1 φ₁ ∧ ContDiff ℝ 1 φ₂ ∧
    (∃ x ∈ Set.Icc (-1 : ℝ) 1, φ₁ x ≠ 0 ∨ φ₂ x ≠ 0) ∧
    φ₁ 1 = 0 ∧ φ₁ (-1) = 0 ∧
    (∀ x : ℝ, -((1 / 2 : ℂ) * deriv φ₁ x + deriv φ₂ x) = lam * φ₁ x) ∧
    (∀ x : ℝ, -(deriv φ₁ x + (1 / 2 : ℂ) * deriv φ₂ x) = lam * φ₂ x)

/-- Definitional unfolding of `IsCanutoEigenpair`. -/
theorem isCanutoEigenpair_def (lam : ℂ) (φ₁ φ₂ : ℝ → ℂ) :
    IsCanutoEigenpair lam φ₁ φ₂ ↔
      ContDiff ℝ 1 φ₁ ∧ ContDiff ℝ 1 φ₂ ∧
        (∃ x ∈ Set.Icc (-1 : ℝ) 1, φ₁ x ≠ 0 ∨ φ₂ x ≠ 0) ∧
        φ₁ 1 = 0 ∧ φ₁ (-1) = 0 ∧
        (∀ x : ℝ, -((1 / 2 : ℂ) * deriv φ₁ x + deriv φ₂ x) = lam * φ₁ x) ∧
        (∀ x : ℝ, -(deriv φ₁ x + (1 / 2 : ℂ) * deriv φ₂ x) = lam * φ₂ x) := Iff.rfl

/-- Equivalence characterization of `IsCanutoEigenpair`. -/
@[simp, grind =]
theorem isCanutoEigenpair_iff (lam : ℂ) (φ₁ φ₂ : ℝ → ℂ) :
    IsCanutoEigenpair lam φ₁ φ₂ ↔
      ContDiff ℝ 1 φ₁ ∧ ContDiff ℝ 1 φ₂ ∧
        (∃ x ∈ Set.Icc (-1 : ℝ) 1, φ₁ x ≠ 0 ∨ φ₂ x ≠ 0) ∧
        φ₁ 1 = 0 ∧ φ₁ (-1) = 0 ∧
        (∀ x : ℝ, -((1 / 2 : ℂ) * deriv φ₁ x + deriv φ₂ x) = lam * φ₁ x) ∧
        (∀ x : ℝ, -(deriv φ₁ x + (1 / 2 : ℂ) * deriv φ₂ x) = lam * φ₂ x) := Iff.rfl

/-- First component $\varphi_{1,k}(x)$ of the $k$-th analytical Canuto eigenfunction. -/
noncomputable def canutoEigenfunc₁ (k : ℤ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.exp (-(2 * canutoExactEigenvalue k * (x : ℂ) / 3)) -
    Complex.exp (2 * canutoExactEigenvalue k * ((x : ℂ) + 4 / 3)))

/-- Second component $\varphi_{2,k}(x)$ of the $k$-th analytical Canuto eigenfunction. -/
noncomputable def canutoEigenfunc₂ (k : ℤ) (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (Complex.exp (-(2 * canutoExactEigenvalue k * (x : ℂ) / 3)) +
    Complex.exp (2 * canutoExactEigenvalue k * ((x : ℂ) + 4 / 3)))

/-- Smoothness of `canutoEigenfunc₁ k`. -/
theorem contDiff_canutoEigenfunc₁ (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (canutoEigenfunc₁ k) := by
  unfold canutoEigenfunc₁
  have hofReal : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x : ℂ)) :=
    (Complex.ofRealCLM.contDiff : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM)
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ
  exact contDiff_const.mul
    ((hexp.comp (((contDiff_const.mul hofReal).div_const _).neg)).sub
      (hexp.comp (contDiff_const.mul (hofReal.add contDiff_const))))

/-- Smoothness of `canutoEigenfunc₂ k`. -/
theorem contDiff_canutoEigenfunc₂ (k : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (canutoEigenfunc₂ k) := by
  unfold canutoEigenfunc₂
  have hofReal : ContDiff ℝ (⊤ : ℕ∞) (fun x : ℝ ↦ (x : ℂ)) :=
    (Complex.ofRealCLM.contDiff : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM)
  have hexp : ContDiff ℝ (⊤ : ℕ∞) Complex.exp :=
    (Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ
  exact contDiff_const.mul
    ((hexp.comp (((contDiff_const.mul hofReal).div_const _).neg)).add
      (hexp.comp (contDiff_const.mul (hofReal.add contDiff_const))))

/-- `canutoEigenfunc₁ k` vanishes at $x = -1$. -/
@[simp]
theorem canutoEigenfunc₁_neg_one (k : ℤ) : canutoEigenfunc₁ k (-1) = 0 := by
  unfold canutoEigenfunc₁
  have harg : -(2 * canutoExactEigenvalue k * ((-1 : ℝ) : ℂ) / 3) =
      2 * canutoExactEigenvalue k * (((-1 : ℝ) : ℂ) + 4 / 3) := by push_cast; ring
  rw [harg, sub_self, mul_zero]

/-- `canutoEigenfunc₁ k` vanishes at $x = 1$. -/
@[simp]
theorem canutoEigenfunc₁_one (k : ℤ) : canutoEigenfunc₁ k 1 = 0 := by
  unfold canutoEigenfunc₁
  have harg : 2 * canutoExactEigenvalue k * (((1 : ℝ) : ℂ) + 4 / 3) =
      -(2 * canutoExactEigenvalue k * ((1 : ℝ) : ℂ) / 3) +
        (k : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [canutoExactEigenvalue, Complex.ofReal_one]; ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, mul_zero]

private theorem hasDerivAt_canutoEigenfunc₁ (k : ℤ) (x : ℝ) :
    HasDerivAt (canutoEigenfunc₁ k)
      ((1 / 2 : ℂ) *
        (Complex.exp (-(2 * canutoExactEigenvalue k * (x : ℂ) / 3)) *
          (-(2 * canutoExactEigenvalue k / 3)) -
        Complex.exp (2 * canutoExactEigenvalue k * ((x : ℂ) + 4 / 3)) *
          (2 * canutoExactEigenvalue k))) x := by
  have hx := hasDerivAt_ofReal x
  have ha : HasDerivAt (fun y : ℝ ↦ -(2 * canutoExactEigenvalue k * (y : ℂ) / 3))
      (-(2 * canutoExactEigenvalue k / 3)) x := by
    convert ((hx.const_mul (2 * canutoExactEigenvalue k)).div_const 3).neg using 1; ring
  have hb : HasDerivAt (fun y : ℝ ↦ 2 * canutoExactEigenvalue k * ((y : ℂ) + 4 / 3))
      (2 * canutoExactEigenvalue k) x := by
    simpa using (hx.add_const ((4 : ℂ) / 3)).const_mul (2 * canutoExactEigenvalue k)
  exact ((hasDerivAt_cexp_comp ha).sub (hasDerivAt_cexp_comp hb)).const_mul (1 / 2 : ℂ)

private theorem hasDerivAt_canutoEigenfunc₂ (k : ℤ) (x : ℝ) :
    HasDerivAt (canutoEigenfunc₂ k)
      ((1 / 2 : ℂ) *
        (Complex.exp (-(2 * canutoExactEigenvalue k * (x : ℂ) / 3)) *
          (-(2 * canutoExactEigenvalue k / 3)) +
        Complex.exp (2 * canutoExactEigenvalue k * ((x : ℂ) + 4 / 3)) *
          (2 * canutoExactEigenvalue k))) x := by
  have hx := hasDerivAt_ofReal x
  have ha : HasDerivAt (fun y : ℝ ↦ -(2 * canutoExactEigenvalue k * (y : ℂ) / 3))
      (-(2 * canutoExactEigenvalue k / 3)) x := by
    convert ((hx.const_mul (2 * canutoExactEigenvalue k)).div_const 3).neg using 1; ring
  have hb : HasDerivAt (fun y : ℝ ↦ 2 * canutoExactEigenvalue k * ((y : ℂ) + 4 / 3))
      (2 * canutoExactEigenvalue k) x := by
    simpa using (hx.add_const ((4 : ℂ) / 3)).const_mul (2 * canutoExactEigenvalue k)
  exact ((hasDerivAt_cexp_comp ha).add (hasDerivAt_cexp_comp hb)).const_mul (1 / 2 : ℂ)

/-- For every $k \in \mathbb{Z}$, `(canutoEigenfunc₁ k, canutoEigenfunc₂ k)` is an eigenpair of
the Canuto hyperbolic system with eigenvalue `canutoExactEigenvalue k`. -/
theorem isCanutoEigenpair_canutoEigenfunc (k : ℤ) :
    IsCanutoEigenpair (canutoExactEigenvalue k) (canutoEigenfunc₁ k) (canutoEigenfunc₂ k) := by
  refine ⟨(contDiff_canutoEigenfunc₁ k).of_le (by simp),
    (contDiff_canutoEigenfunc₂ k).of_le (by simp), ?_, canutoEigenfunc₁_one k,
    canutoEigenfunc₁_neg_one k, ?_, ?_⟩
  · refine ⟨0, ⟨by norm_num, by norm_num⟩, ?_⟩
    by_contra hzero; push Not at hzero
    have hsum : canutoEigenfunc₁ k 0 + canutoEigenfunc₂ k 0 = 0 := by
      rw [hzero.1, hzero.2, add_zero]
    have hval : canutoEigenfunc₁ k 0 + canutoEigenfunc₂ k 0 = 1 := by
      simp only [canutoEigenfunc₁, canutoEigenfunc₂, Complex.ofReal_zero, mul_zero, zero_div,
        neg_zero, Complex.exp_zero]; ring
    rw [hval] at hsum; exact one_ne_zero hsum
  · intro x
    rw [(hasDerivAt_canutoEigenfunc₁ k x).deriv, (hasDerivAt_canutoEigenfunc₂ k x).deriv]
    simp only [canutoEigenfunc₁]; ring
  · intro x
    rw [(hasDerivAt_canutoEigenfunc₁ k x).deriv, (hasDerivAt_canutoEigenfunc₂ k x).deriv]
    simp only [canutoEigenfunc₂]; ring

private theorem canuto_characteristic_solutions {lam : ℂ} {φ₁ φ₂ : ℝ → ℂ}
    (h : IsCanutoEigenpair lam φ₁ φ₂) :
    ∃ c₁ c₂ : ℂ, ∀ x : ℝ,
      φ₁ x + φ₂ x = c₁ * Complex.exp (-(2 * lam * (x : ℂ) / 3)) ∧
      φ₁ x - φ₂ x = c₂ * Complex.exp (2 * lam * (x : ℂ)) := by
  obtain ⟨hφ₁, hφ₂, _, _, _, hpde₁, hpde₂⟩ := h
  have hd₁ : Differentiable ℝ φ₁ := hφ₁.differentiable (by simp)
  have hd₂ : Differentiable ℝ φ₂ := hφ₂.differentiable (by simp)
  have hexpR : Differentiable ℝ Complex.exp :=
    ((Complex.contDiff_exp : ContDiff ℂ (⊤ : ℕ∞) Complex.exp).restrict_scalars ℝ).differentiable
      (by simp)
  have hofR : Differentiable ℝ (fun x : ℝ ↦ (x : ℂ)) :=
    fun x ↦ (hasDerivAt_ofReal x).differentiableAt
  let g₁ : ℝ → ℂ := fun x ↦ (φ₁ x + φ₂ x) * Complex.exp (2 * lam * (x : ℂ) / 3)
  let g₂ : ℝ → ℂ := fun x ↦ (φ₁ x - φ₂ x) * Complex.exp (-(2 * lam * (x : ℂ)))
  have hg₁_const : ∀ x : ℝ, g₁ x = g₁ 0 := fun x ↦ is_const_of_deriv_eq_zero
    ((hd₁.add hd₂).mul (hexpR.comp ((hofR.const_mul (2 * lam)).div_const 3)))
    (fun y ↦ by
      dsimp only [Function.comp_def]
      have hy := hasDerivAt_ofReal y
      have harg : HasDerivAt (fun z : ℝ ↦ 2 * lam * (z : ℂ) / 3) (2 * lam / 3) y := by
        simpa [mul_div_assoc] using (hy.const_mul (2 * lam)).div_const 3
      rw [(((hd₁ y).hasDerivAt.add (hd₂ y).hasDerivAt).mul (hasDerivAt_cexp_comp harg)).deriv]
      have hsum : deriv φ₁ y + deriv φ₂ y = -(2 * lam / 3) * (φ₁ y + φ₂ y) := by
        have e1 := hpde₁ y; have e2 := hpde₂ y; linear_combination -(2 / 3 : ℂ) * (e1 + e2)
      rw [hsum]; simp only [Pi.add_apply]; ring) x 0
  have hg₂_const : ∀ x : ℝ, g₂ x = g₂ 0 := fun x ↦ is_const_of_deriv_eq_zero
    ((hd₁.sub hd₂).mul (hexpR.comp (hofR.const_mul (2 * lam)).neg))
    (fun y ↦ by
      dsimp only [Function.comp_def, Pi.neg_apply]
      have hy := hasDerivAt_ofReal y
      have harg : HasDerivAt (fun z : ℝ ↦ -(2 * lam * (z : ℂ))) (-(2 * lam)) y := by
        convert (hy.const_mul (2 * lam)).neg using 1; ring
      rw [(((hd₁ y).hasDerivAt.sub (hd₂ y).hasDerivAt).mul (hasDerivAt_cexp_comp harg)).deriv]
      have hdiff : deriv φ₁ y - deriv φ₂ y = 2 * lam * (φ₁ y - φ₂ y) := by
        have e1 := hpde₁ y; have e2 := hpde₂ y; linear_combination 2 * (e1 - e2)
      rw [hdiff]; simp only [Pi.sub_apply]; ring) x 0
  refine ⟨φ₁ 0 + φ₂ 0, φ₁ 0 - φ₂ 0, fun x ↦ ⟨?_, ?_⟩⟩
  · have h1 := hg₁_const x
    simp only [g₁, Complex.ofReal_zero, mul_zero, zero_div, Complex.exp_zero, mul_one] at h1
    calc φ₁ x + φ₂ x
        = ((φ₁ x + φ₂ x) * Complex.exp (2 * lam * (x : ℂ) / 3)) *
            Complex.exp (-(2 * lam * (x : ℂ) / 3)) := by
          rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
      _ = (φ₁ 0 + φ₂ 0) * Complex.exp (-(2 * lam * (x : ℂ) / 3)) := by rw [h1]
  · have h2 := hg₂_const x
    simp only [g₂, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at h2
    calc φ₁ x - φ₂ x
        = ((φ₁ x - φ₂ x) * Complex.exp (-(2 * lam * (x : ℂ)))) *
            Complex.exp (2 * lam * (x : ℂ)) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = (φ₁ 0 - φ₂ 0) * Complex.exp (2 * lam * (x : ℂ)) := by rw [h2]

/-- **Exact Spectral Theorem for the Canuto Hyperbolic System**: $\lambda \in \mathbb{C}$ is an
eigenvalue of the Canuto spatial operator with boundary conditions $\varphi_1(\pm 1) = 0$ if and
only if $\lambda = i\frac{3\pi}{8}k$ for some $k \in \mathbb{Z}$. -/
theorem canuto_isEigenvalue_iff (lam : ℂ) :
    (∃ φ₁ φ₂ : ℝ → ℂ, IsCanutoEigenpair lam φ₁ φ₂) ↔
      ∃ k : ℤ, lam = canutoExactEigenvalue k := by
  constructor
  · rintro ⟨φ₁, φ₂, h⟩
    obtain ⟨c₁, c₂, hsol⟩ := canuto_characteristic_solutions h
    obtain ⟨_, _, ⟨x₀, _, hne⟩, hbc1, hbcm1, _, _⟩ := h
    have hc_ne : c₁ ≠ 0 ∨ c₂ ≠ 0 := by
      by_contra hall; push Not at hall
      obtain ⟨hs1, hs2⟩ := hsol x₀
      rw [hall.1, zero_mul] at hs1; rw [hall.2, zero_mul] at hs2
      have hφ₁0 : φ₁ x₀ = 0 := by linear_combination (1 / 2 : ℂ) * (hs1 + hs2)
      have hφ₂0 : φ₂ x₀ = 0 := by linear_combination (1 / 2 : ℂ) * (hs1 - hs2)
      exact hne.elim (fun h1 ↦ h1 hφ₁0) (fun h2 ↦ h2 hφ₂0)
    have hm1 : c₁ * Complex.exp (2 * lam / 3) + c₂ * Complex.exp (-(2 * lam)) = 0 := by
      obtain ⟨hs1, hs2⟩ := hsol (-1)
      have hsum : 2 * φ₁ (-1) = (φ₁ (-1) + φ₂ (-1)) + (φ₁ (-1) - φ₂ (-1)) := by ring
      rw [hs1, hs2, hbcm1, mul_zero] at hsum
      have ha : -(2 * lam * ((-1 : ℝ) : ℂ) / 3) = 2 * lam / 3 := by push_cast; ring
      have hb : 2 * lam * ((-1 : ℝ) : ℂ) = -(2 * lam) := by push_cast; ring
      rw [ha, hb] at hsum; exact hsum.symm
    have hp1 : c₁ * Complex.exp (-(2 * lam / 3)) + c₂ * Complex.exp (2 * lam) = 0 := by
      obtain ⟨hs1, hs2⟩ := hsol 1
      have hsum : 2 * φ₁ 1 = (φ₁ 1 + φ₂ 1) + (φ₁ 1 - φ₂ 1) := by ring
      rw [hs1, hs2, hbc1, mul_zero] at hsum
      have ha : -(2 * lam * ((1 : ℝ) : ℂ) / 3) = -(2 * lam / 3) := by push_cast; ring
      have hb : 2 * lam * ((1 : ℝ) : ℂ) = 2 * lam := by push_cast; ring
      rw [ha, hb] at hsum; exact hsum.symm
    have hc₂_eq : c₂ = -c₁ * Complex.exp (8 * lam / 3) := by
      have hm1' := congr_arg (· * Complex.exp (2 * lam)) hm1
      simp only [zero_mul, add_mul, mul_assoc, ← Complex.exp_add] at hm1'
      have he1 : 2 * lam / 3 + 2 * lam = 8 * lam / 3 := by ring
      rw [he1, neg_add_cancel, Complex.exp_zero, mul_one] at hm1'; linear_combination hm1'
    have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ by
      rw [h0, neg_zero, zero_mul] at hc₂_eq
      exact hc_ne.elim (fun h1 ↦ h1 h0) (fun h2 ↦ h2 hc₂_eq)
    rw [hc₂_eq] at hp1
    have hfac : c₁ * Complex.exp (-(2 * lam / 3)) * (1 - Complex.exp (16 * lam / 3)) = 0 := by
      have hexp_split : Complex.exp (16 * lam / 3) =
          Complex.exp (2 * lam / 3) * (Complex.exp (8 * lam / 3) * Complex.exp (2 * lam)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
      calc c₁ * Complex.exp (-(2 * lam / 3)) * (1 - Complex.exp (16 * lam / 3))
          = c₁ * Complex.exp (-(2 * lam / 3)) -
              c₁ * (Complex.exp (-(2 * lam / 3)) * Complex.exp (2 * lam / 3)) *
                (Complex.exp (8 * lam / 3) * Complex.exp (2 * lam)) := by rw [hexp_split]; ring
        _ = c₁ * Complex.exp (-(2 * lam / 3)) +
              -c₁ * Complex.exp (8 * lam / 3) * Complex.exp (2 * lam) := by
            rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]; ring
        _ = 0 := hp1
    have hexp_one : Complex.exp (16 * lam / 3) = 1 := (sub_eq_zero.mp
      ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hc₁_ne (Complex.exp_ne_zero _)))).symm
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_one
    refine ⟨k, ?_⟩; unfold canutoExactEigenvalue; linear_combination (3 / 16 : ℂ) * hk
  · rintro ⟨k, rfl⟩
    exact ⟨canutoEigenfunc₁ k, canutoEigenfunc₂ k, isCanutoEigenpair_canutoEigenfunc k⟩

/-- Block collocation discretization matrix
$A = -\begin{bmatrix} \frac{1}{2}D_x & D_x \\ D_x & \frac{1}{2}D_x \end{bmatrix}$
for the Canuto hyperbolic system with $n$ grid points per field. -/
noncomputable def canutoDiscMatrix {n : ℕ} (Dx : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  Matrix.fromBlocks (-(1 / 2 : ℝ) • Dx) (-Dx) (-Dx) (-(1 / 2 : ℝ) • Dx)

/-- Boundary sampling matrix
$C = \begin{bmatrix} [0 \cdots 0\; 1] & 0 \\ [1\; 0 \cdots 0] & 0 \end{bmatrix}$
enforcing Dirichlet conditions on the first field $\psi_1$ at the two endpoints. -/
noncomputable def canutoDiscBC (n : ℕ) : Matrix (Fin 2) (Fin n ⊕ Fin n) ℝ :=
  Matrix.of fun i j ↦
    match j with
    | Sum.inl k =>
      if i.val = 0 then (if k.val + 1 = n then 1 else 0) else (if k.val = 0 then 1 else 0)
    | Sum.inr _ => 0

/-- Explicit kernel characterization of `canutoDiscBC n` for $n \ge 2$: a discrete state
$(z_1, z_2)$ lies in $\ker(C)$ if and only if $z_1$ vanishes at both boundary indices
$n - 1$ and $0$. -/
theorem mem_ker_canutoDiscBC_iff {n : ℕ} (hn : 2 ≤ n) (z : Fin n ⊕ Fin n → ℝ) :
    z ∈ LinearMap.ker (canutoDiscBC n).mulVecLin ↔
      z (Sum.inl ⟨n - 1, by omega⟩) = 0 ∧ z (Sum.inl ⟨0, by omega⟩) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hrow0 : (canutoDiscBC n *ᵥ z) 0 = z (Sum.inl ⟨n - 1, by omega⟩) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, canutoDiscBC, Matrix.of_apply,
      Fin.val_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
    · have hcond : (n - 1) + 1 = n := by omega
      simp [hcond]
    · intro k _ hk
      have hcond : k.val + 1 ≠ n := fun heq ↦ hk (Fin.ext (by dsimp only; omega))
      simp [hcond]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  have hrow1 : (canutoDiscBC n *ᵥ z) 1 = z (Sum.inl ⟨0, by omega⟩) := by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, canutoDiscBC, Matrix.of_apply,
      Fin.val_one, one_ne_zero, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp
    · intro k _ hk
      have hcond : k.val ≠ 0 := fun heq ↦ hk (Fin.ext heq)
      simp [hcond]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  exact ⟨fun hz ↦ ⟨hrow0 ▸ congr_fun hz 0, hrow1 ▸ congr_fun hz 1⟩,
    fun ⟨hz0, hz1⟩ ↦ by ext i; fin_cases i <;> simp [hrow0, hrow1, hz0, hz1]⟩

end CanutoSystem

/-! ### Section 3.2.3: Generalized Eigenvalue Criterion and Orr--Sommerfeld Equation -/

section GeneralizedEigenvaluesAndOrrSommerfeld

/-- Real part vector $\mathrm{Re}(u) \in \mathbb{R}^n$ of $u \in \mathbb{C}^n$. -/
def reVec {n : ℕ} (u : Fin n → ℂ) : Fin n → ℝ := fun i ↦ (u i).re

/-- Imaginary part vector $\mathrm{Im}(u) \in \mathbb{R}^n$ of $u \in \mathbb{C}^n$. -/
def imVec {n : ℕ} (u : Fin n → ℂ) : Fin n → ℝ := fun i ↦ (u i).im

/-- Generalized eigenpair $(\lambda, w)$ of a complex matrix pencil $(A, E)$:
$w \neq 0$ and $A w = \lambda E w$. -/
def IsGenEigenpair {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (w : Fin n → ℂ) : Prop :=
  w ≠ 0 ∧ A *ᵥ w = lam • (E *ᵥ w)

/-- Definitional unfolding of `IsGenEigenpair`. -/
theorem isGenEigenpair_def {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (w : Fin n → ℂ) :
    IsGenEigenpair A E lam w ↔ w ≠ 0 ∧ A *ᵥ w = lam • (E *ᵥ w) := Iff.rfl

/-- Equivalence characterization of `IsGenEigenpair`. -/
@[simp, grind =]
theorem isGenEigenpair_iff {n : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ) (lam : ℂ) (w : Fin n → ℂ) :
    IsGenEigenpair A E lam w ↔ w ≠ 0 ∧ A *ᵥ w = lam • (E *ᵥ w) := Iff.rfl

/-- Compressed generalized eigenpair $(\tilde{\lambda}, \tilde{v})$ of $(M_L A M, M_L E M)$. -/
def IsCompressedGenEigenpair {n r p : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin r) ℂ) (ML : Matrix (Fin p) (Fin n) ℂ)
    (lam : ℂ) (v : Fin r → ℂ) : Prop :=
  v ≠ 0 ∧ (ML * A * M) *ᵥ v = lam • ((ML * E * M) *ᵥ v)

/-- Definitional unfolding of `IsCompressedGenEigenpair`. -/
theorem isCompressedGenEigenpair_def {n r p : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin r) ℂ) (ML : Matrix (Fin p) (Fin n) ℂ)
    (lam : ℂ) (v : Fin r → ℂ) :
    IsCompressedGenEigenpair A E M ML lam v ↔
      v ≠ 0 ∧ (ML * A * M) *ᵥ v = lam • ((ML * E * M) *ᵥ v) :=
  Iff.rfl

/-- Equivalence characterization of `IsCompressedGenEigenpair`. -/
@[simp, grind =]
theorem isCompressedGenEigenpair_iff {n r p : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin r) ℂ) (ML : Matrix (Fin p) (Fin n) ℂ)
    (lam : ℂ) (v : Fin r → ℂ) :
    IsCompressedGenEigenpair A E M ML lam v ↔
      v ≠ 0 ∧ (ML * A * M) *ᵥ v = lam • ((ML * E * M) *ᵥ v) :=
  Iff.rfl

/-- If $(\lambda, v)$ is a compressed generalized eigenpair of $(M_L A M, M_L E M)$ with
$M_L M = I$ and the generalized defect $(A - \lambda E) M v$ lies in the column space of $M$,
then $(\lambda, M v)$ is an exact generalized eigenpair of $(A, E)$. -/
theorem isGenEigenpair_lift_of_mem_range {n r : ℕ} (A E : Matrix (Fin n) (Fin n) ℂ)
    (M : Matrix (Fin n) (Fin r) ℂ) (ML : Matrix (Fin r) (Fin n) ℂ)
    (hML : ML * M = 1) {lam : ℂ} {v : Fin r → ℂ}
    (hcomp : IsCompressedGenEigenpair A E M ML lam v)
    (hrange : ∃ u : Fin r → ℂ, A *ᵥ (M *ᵥ v) - lam • (E *ᵥ (M *ᵥ v)) = M *ᵥ u) :
    IsGenEigenpair A E lam (M *ᵥ v) := by
  have hM_inj : Function.Injective M.mulVec := by
    intro u₁ u₂ hu
    have hmul := congrArg (fun z ↦ ML *ᵥ z) hu
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hML, Matrix.one_mulVec,
      Matrix.one_mulVec] at hmul
  refine ⟨fun hw0 ↦ hcomp.1 (hM_inj (hw0.trans (Matrix.mulVec_zero _).symm)), ?_⟩
  rcases hrange with ⟨u, hu⟩
  have hMLu : ML *ᵥ (M *ᵥ u) = 0 := by
    rw [← hu, Matrix.mulVec_sub, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      hcomp.2, sub_self]
  have hu0 : u = 0 := by
    rwa [Matrix.mulVec_mulVec, hML, Matrix.one_mulVec] at hMLu
  rw [hu0, Matrix.mulVec_zero] at hu
  exact sub_eq_zero.mp hu

private theorem span_reVec_imVec_smul_le {n : ℕ} (c : ℂ) (y : Fin n → ℂ) :
    Submodule.span ℝ ({reVec (c • y), imVec (c • y)} : Set (Fin n → ℝ)) ≤
      Submodule.span ℝ ({reVec y, imVec y} : Set (Fin n → ℝ)) := by
  rw [Submodule.span_le]; intro u hu
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu
  have hre_mem : reVec y ∈ Submodule.span ℝ ({reVec y, imVec y} : Set (Fin n → ℝ)) :=
    Submodule.subset_span (Set.mem_insert _ _)
  have him_mem : imVec y ∈ Submodule.span ℝ ({reVec y, imVec y} : Set (Fin n → ℝ)) :=
    Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  rcases hu with rfl | rfl
  · have heq : reVec (c • y) = c.re • reVec y - c.im • imVec y := by
      ext i; simp [reVec, imVec, Complex.mul_re]
    rw [heq]
    exact Submodule.sub_mem _ (Submodule.smul_mem _ _ hre_mem) (Submodule.smul_mem _ _ him_mem)
  · have heq : imVec (c • y) = c.im • reVec y + c.re • imVec y := by
      ext i; simp [reVec, imVec, Complex.mul_im]; ring
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hre_mem) (Submodule.smul_mem _ _ him_mem)

/-- **Zero Grassmann Distance for Exact Generalized Eigenpairs**: if $w = M v$ satisfies
$A w = \lambda E w$ with $\lambda \neq 0$, then the real subspaces
$\mathrm{span}\{\mathrm{Re}(A w), \mathrm{Im}(A w)\}$ and
$\mathrm{span}\{\mathrm{Re}(E w), \mathrm{Im}(E w)\}$ coincide. -/
theorem span_real_imag_eq_of_isGenEigenpair {n r : ℕ}
    (A E : Matrix (Fin n) (Fin n) ℂ) (M : Matrix (Fin n) (Fin r) ℂ)
    (lam : ℂ) (hlam : lam ≠ 0) (v : Fin r → ℂ)
    (heig : A *ᵥ (M *ᵥ v) = lam • (E *ᵥ (M *ᵥ v))) :
    Submodule.span ℝ ({reVec (A *ᵥ (M *ᵥ v)), imVec (A *ᵥ (M *ᵥ v))} : Set (Fin n → ℝ)) =
      Submodule.span ℝ ({reVec (E *ᵥ (M *ᵥ v)), imVec (E *ᵥ (M *ᵥ v))} : Set (Fin n → ℝ)) := by
  let w := M *ᵥ v
  have hinv : E *ᵥ w = lam⁻¹ • (A *ᵥ w) := by
    rw [heig, smul_smul, inv_mul_cancel₀ hlam, one_smul]
  refine le_antisymm ?_ ?_
  · rw [heig]; exact span_reVec_imVec_smul_le lam (E *ᵥ w)
  · rw [hinv]; exact span_reVec_imVec_smul_le lam⁻¹ (A *ᵥ w)

/-- Compatibility of $w = M v$ with the algebraic constraint $C w = 0$ whenever
$\ker(C) = \mathrm{range}(M)$. -/
theorem complexifyMatrix_mulVec_eq_zero_of_ker_eq_range {n q r : ℕ}
    (C : Matrix (Fin q) (Fin n) ℝ) (M : Matrix (Fin n) (Fin r) ℝ)
    (hker : LinearMap.ker C.mulVecLin = LinearMap.range M.mulVecLin) (v : Fin r → ℂ) :
    complexifyMatrix C *ᵥ (complexifyMatrix M *ᵥ v) = 0 := by
  have hre : C *ᵥ (M *ᵥ reVec v) = 0 := by
    simpa [LinearMap.mem_ker] using (hker ▸ ⟨reVec v, rfl⟩ : M *ᵥ reVec v ∈ C.mulVecLin.ker)
  have him : C *ᵥ (M *ᵥ imVec v) = 0 := by
    simpa [LinearMap.mem_ker] using (hker ▸ ⟨imVec v, rfl⟩ : M *ᵥ imVec v ∈ C.mulVecLin.ker)
  ext i; apply Complex.ext
  · have hre_w : reVec (complexifyMatrix M *ᵥ v) = M *ᵥ reVec v := by
      ext j; simp [reVec, Matrix.mulVec, dotProduct]
    have hre_cw : ((complexifyMatrix C *ᵥ (complexifyMatrix M *ᵥ v)) i).re =
        (C *ᵥ reVec (complexifyMatrix M *ᵥ v)) i := by
      simp [reVec, Matrix.mulVec, dotProduct]
    rw [hre_cw, hre_w, hre]; rfl
  · have him_w : imVec (complexifyMatrix M *ᵥ v) = M *ᵥ imVec v := by
      ext j; simp [imVec, Matrix.mulVec, dotProduct]
    have him_cw : ((complexifyMatrix C *ᵥ (complexifyMatrix M *ᵥ v)) i).im =
        (C *ᵥ imVec (complexifyMatrix M *ᵥ v)) i := by
      simp [imVec, Matrix.mulVec, dotProduct]
    rw [him_cw, him_w, him]; rfl

/-- Laminar plane Poiseuille base velocity profile $\bar{u}(z) = 1 - z^2$ on $[-1, 1]$. -/
@[expose] def poiseuilleBaseFlow (z : ℝ) : ℝ := 1 - z ^ 2

/-- Definitional unfolding of `poiseuilleBaseFlow`. -/
theorem poiseuilleBaseFlow_def (z : ℝ) : poiseuilleBaseFlow z = 1 - z ^ 2 := rfl

/-- Evaluation of `poiseuilleBaseFlow`. -/
@[simp, grind =]
theorem poiseuilleBaseFlow_apply (z : ℝ) : poiseuilleBaseFlow z = 1 - z ^ 2 := rfl

/-- `poiseuilleBaseFlow` vanishes at the upper wall $z = 1$. -/
theorem poiseuilleBaseFlow_one : poiseuilleBaseFlow 1 = 0 := by simp [poiseuilleBaseFlow]

/-- `poiseuilleBaseFlow` vanishes at the lower wall $z = -1$. -/
theorem poiseuilleBaseFlow_neg_one : poiseuilleBaseFlow (-1) = 0 := by norm_num [poiseuilleBaseFlow]

/-- Second derivative of the plane Poiseuille base flow: $\bar{u}''(z) = -2$. -/
theorem iteratedDeriv_two_poiseuilleBaseFlow (z : ℝ) :
    iteratedDeriv 2 poiseuilleBaseFlow z = -2 := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hd1 : deriv poiseuilleBaseFlow = fun y : ℝ ↦ -2 * y := by
    ext y
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      convert (hasDerivAt_id y).mul (hasDerivAt_id y) using 1
      · ext t; simp [sq]
      · simp [two_mul]
    have h : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * y) y := by
      convert (hasDerivAt_const y (1 : ℝ)).sub hsq using 1; ring
    exact h.deriv
  rw [hd1]
  exact (by simpa using (hasDerivAt_id z).const_mul (-2 : ℝ) :
    HasDerivAt (fun y : ℝ ↦ -2 * y) (-2) z).deriv

/-- Left-hand-side spatial operator $\mathcal{E}\psi = \alpha R (\partial_z^2 - \alpha^2)\psi$
of the Orr--Sommerfeld equation for plane Poiseuille flow. -/
noncomputable def orrSommerfeldE (α R : ℝ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  ((α * R : ℝ) : ℂ) * (iteratedDeriv 2 ψ z - ((α ^ 2 : ℝ) : ℂ) * ψ z)

/-- Right-hand-side spatial operator
$\mathcal{A}\psi = (\partial_z^4 + (-2\alpha^2 - \alpha R i \bar{u}(z))\partial_z^2 +
(\alpha^4 + \alpha^3 R i \bar{u}(z) - 2 R \alpha i))\psi$
of the Orr--Sommerfeld equation for plane Poiseuille flow. -/
noncomputable def orrSommerfeldA (α R : ℝ) (ψ : ℝ → ℂ) (z : ℝ) : ℂ :=
  iteratedDeriv 4 ψ z +
    (((-2 * α ^ 2 : ℝ) : ℂ) - ((α * R : ℝ) : ℂ) * Complex.I * (poiseuilleBaseFlow z : ℂ)) *
      iteratedDeriv 2 ψ z +
    (((α ^ 4 : ℝ) : ℂ) + ((α ^ 3 * R : ℝ) : ℂ) * Complex.I * (poiseuilleBaseFlow z : ℂ) -
      ((2 * R * α : ℝ) : ℂ) * Complex.I) * ψ z

/-- Clamped wall boundary operator $\mathcal{C}\psi = (\psi(1), \psi(-1), \psi'(1), \psi'(-1))$
for the Orr--Sommerfeld equation on $[-1, 1]$. -/
noncomputable def orrSommerfeldBC (ψ : ℝ → ℂ) : ℂ × ℂ × ℂ × ℂ :=
  (ψ 1, ψ (-1), deriv ψ 1, deriv ψ (-1))

/-- The `ℂ`-submodule of smooth complex-valued functions $C^\infty(\mathbb{R}, \mathbb{C})$. -/
def smoothComplexFunctionSubmodule1D : Submodule ℂ (ℝ → ℂ) where
  carrier := {ψ | ContDiff ℝ (⊤ : ℕ∞) ψ}
  zero_mem' := show ContDiff ℝ (⊤ : ℕ∞) (0 : ℝ → ℂ) from contDiff_const
  add_mem' {f g} hf hg := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ f z + g z)
    exact (hf : ContDiff ℝ (⊤ : ℕ∞) f).add (hg : ContDiff ℝ (⊤ : ℕ∞) g)
  smul_mem' c f hf := by
    change ContDiff ℝ (⊤ : ℕ∞) (fun z ↦ c • f z)
    exact (hf : ContDiff ℝ (⊤ : ℕ∞) f).const_smul c

/-- Membership in `smoothComplexFunctionSubmodule1D` is `ContDiff ℝ (⊤ : ℕ∞)`. -/
@[simp, grind =]
theorem mem_smoothComplexFunctionSubmodule1D {ψ : ℝ → ℂ} :
    ψ ∈ smoothComplexFunctionSubmodule1D ↔ ContDiff ℝ (⊤ : ℕ∞) ψ := by
  change ContDiff ℝ (⊤ : ℕ∞) ψ ↔ ContDiff ℝ (⊤ : ℕ∞) ψ; rfl

private theorem contDiff_poiseuilleBaseFlow_complex :
    ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦ (poiseuilleBaseFlow z : ℂ)) :=
  (Complex.ofRealCLM.contDiff : ContDiff ℝ (⊤ : ℕ∞) Complex.ofRealCLM).comp
    (contDiff_const.sub (contDiff_id.pow 2))

private theorem contDiffAt_of_mem_smoothComplex (ψ : smoothComplexFunctionSubmodule1D)
    (n : ℕ) (z : ℝ) : ContDiffAt ℝ n ψ.1 z :=
  ((mem_smoothComplexFunctionSubmodule1D.mp ψ.2).of_le (by simp)).contDiffAt

/-- Smoothness of `orrSommerfeldE α R ψ` when $\psi \in C^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem contDiff_orrSommerfeldE (α R : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (orrSommerfeldE α R ψ) :=
  contDiff_const.mul ((contDiff_iteratedDeriv_complex hψ 2).sub (contDiff_const.mul hψ))

/-- Smoothness of `orrSommerfeldA α R ψ` when $\psi \in C^\infty(\mathbb{R}, \mathbb{C})$. -/
theorem contDiff_orrSommerfeldA (α R : ℝ) {ψ : ℝ → ℂ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) :
    ContDiff ℝ (⊤ : ℕ∞) (orrSommerfeldA α R ψ) := by
  have hu := contDiff_poiseuilleBaseFlow_complex
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦
      (((-2 * α ^ 2 : ℝ) : ℂ) - ((α * R : ℝ) : ℂ) * Complex.I * (poiseuilleBaseFlow z : ℂ))) :=
    contDiff_const.sub (contDiff_const.mul hu)
  have hc0 : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ ↦
      (((α ^ 4 : ℝ) : ℂ) + ((α ^ 3 * R : ℝ) : ℂ) * Complex.I * (poiseuilleBaseFlow z : ℂ) -
        ((2 * R * α : ℝ) : ℂ) * Complex.I)) :=
    (contDiff_const.add (contDiff_const.mul hu)).sub contDiff_const
  exact ((contDiff_iteratedDeriv_complex hψ 4).add
    (hc2.mul (contDiff_iteratedDeriv_complex hψ 2))).add (hc0.mul hψ)

/-- The Orr--Sommerfeld operator $\mathcal{E}$ as a $\mathbb{C}$-linear endomorphism of
$C^\infty(\mathbb{R}, \mathbb{C})$. -/
noncomputable def smoothOrrSommerfeldE (α R : ℝ) :
    smoothComplexFunctionSubmodule1D →ₗ[ℂ] smoothComplexFunctionSubmodule1D where
  toFun ψ := ⟨orrSommerfeldE α R ψ.1,
    mem_smoothComplexFunctionSubmodule1D.mpr
      (contDiff_orrSommerfeldE α R (mem_smoothComplexFunctionSubmodule1D.mp ψ.2))⟩
  map_add' ψ φ := by
    ext z
    simp only [orrSommerfeldE, Submodule.coe_add, Pi.add_apply,
      iteratedDeriv_add (contDiffAt_of_mem_smoothComplex ψ 2 z)
        (contDiffAt_of_mem_smoothComplex φ 2 z)]; ring
  map_smul' c ψ := by
    ext z
    simp only [orrSommerfeldE, Submodule.coe_smul, Pi.smul_apply,
      iteratedDeriv_const_smul (contDiffAt_of_mem_smoothComplex ψ 2 z) c,
      smul_eq_mul, RingHom.id_apply]; ring

/-- The Orr--Sommerfeld operator $\mathcal{A}$ as a $\mathbb{C}$-linear endomorphism of
$C^\infty(\mathbb{R}, \mathbb{C})$. -/
noncomputable def smoothOrrSommerfeldA (α R : ℝ) :
    smoothComplexFunctionSubmodule1D →ₗ[ℂ] smoothComplexFunctionSubmodule1D where
  toFun ψ := ⟨orrSommerfeldA α R ψ.1,
    mem_smoothComplexFunctionSubmodule1D.mpr
      (contDiff_orrSommerfeldA α R (mem_smoothComplexFunctionSubmodule1D.mp ψ.2))⟩
  map_add' ψ φ := by
    ext z
    simp only [orrSommerfeldA, Submodule.coe_add, Pi.add_apply,
      iteratedDeriv_add (contDiffAt_of_mem_smoothComplex ψ 2 z)
        (contDiffAt_of_mem_smoothComplex φ 2 z),
      iteratedDeriv_add (contDiffAt_of_mem_smoothComplex ψ 4 z)
        (contDiffAt_of_mem_smoothComplex φ 4 z)]; ring
  map_smul' c ψ := by
    ext z
    simp only [orrSommerfeldA, Submodule.coe_smul, Pi.smul_apply,
      iteratedDeriv_const_smul (contDiffAt_of_mem_smoothComplex ψ 2 z) c,
      iteratedDeriv_const_smul (contDiffAt_of_mem_smoothComplex ψ 4 z) c,
      smul_eq_mul, RingHom.id_apply]; ring

/-- The clamped boundary operator $\mathcal{C}\psi = (\psi(1), \psi(-1), \psi'(1), \psi'(-1))$
as a $\mathbb{C}$-linear map on $C^\infty(\mathbb{R}, \mathbb{C})$. -/
noncomputable def smoothOrrSommerfeldBC :
    smoothComplexFunctionSubmodule1D →ₗ[ℂ] ℂ × ℂ × ℂ × ℂ where
  toFun ψ := orrSommerfeldBC ψ.1
  map_add' ψ φ := by
    have hψ := (mem_smoothComplexFunctionSubmodule1D.mp ψ.2).differentiable (by simp)
    have hφ := (mem_smoothComplexFunctionSubmodule1D.mp φ.2).differentiable (by simp)
    simp only [orrSommerfeldBC, Submodule.coe_add, Pi.add_apply, deriv_add (hψ _) (hφ _),
      Prod.mk_add_mk]
  map_smul' c ψ := by
    have hψ := (mem_smoothComplexFunctionSubmodule1D.mp ψ.2).differentiable (by simp)
    simp only [orrSommerfeldBC, Submodule.coe_smul, Pi.smul_apply,
      deriv_const_smul c (hψ _), Prod.smul_mk, RingHom.id_apply]

/-- **First Implicit Compatibility Identity for Orr--Sommerfeld Eigenfunctions**: for any smooth
generalized eigenfunction $\mathcal{A}\psi = \lambda \mathcal{E}\psi$, applying the clamped
boundary operator yields
$\mathcal{C}(\mathcal{A}\psi) = \lambda \cdot \mathcal{C}(\mathcal{E}\psi)$. -/
theorem orrSommerfeldBC_orrSommerfeldA_eq_smul {α R : ℝ} {lam : ℂ} {ψ : ℝ → ℂ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ)
    (heig : ∀ z : ℝ, orrSommerfeldA α R ψ z = lam * orrSommerfeldE α R ψ z) :
    orrSommerfeldBC (orrSommerfeldA α R ψ) = lam • orrSommerfeldBC (orrSommerfeldE α R ψ) := by
  let ψs : smoothComplexFunctionSubmodule1D := ⟨ψ, mem_smoothComplexFunctionSubmodule1D.mpr hψ⟩
  have heq : smoothOrrSommerfeldA α R ψs = lam • smoothOrrSommerfeldE α R ψs :=
    Subtype.ext (funext fun z ↦ heig z)
  have hbc := congr_arg smoothOrrSommerfeldBC heq
  rw [map_smul] at hbc; exact hbc

end GeneralizedEigenvaluesAndOrrSommerfeld

/-! ### Section 4: 1D Acoustic Wave Equation and Initial Conditions -/

section AcousticWaveEquation

/-- A smooth solution $(p(x, t), u(x, t))$ of the 1D acoustic wave system
$\partial_t p = \partial_x u$, $\partial_t u = \partial_x p$ on the domain
$(x, t) \in [-1, 1] \times [0, \infty)$. -/
def IsSmoothAcousticSolution (p u : ℝ → ℝ → ℝ) : Prop :=
  ContDiffOn ℝ ⊤ (Function.uncurry p) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
    ContDiffOn ℝ ⊤ (Function.uncurry u) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ p x s) (Set.Ici 0) t =
        derivWithin (fun y ↦ u y t) (Set.Icc (-1) 1) x) ∧
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
      derivWithin (fun s ↦ u x s) (Set.Ici 0) t =
        derivWithin (fun y ↦ p y t) (Set.Icc (-1) 1) x)

/-- Definitional unfolding of `IsSmoothAcousticSolution`. -/
theorem isSmoothAcousticSolution_def (p u : ℝ → ℝ → ℝ) :
    IsSmoothAcousticSolution p u ↔
      ContDiffOn ℝ ⊤ (Function.uncurry p) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
        ContDiffOn ℝ ⊤ (Function.uncurry u) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun s ↦ p x s) (Set.Ici 0) t =
            derivWithin (fun y ↦ u y t) (Set.Icc (-1) 1) x) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun s ↦ u x s) (Set.Ici 0) t =
            derivWithin (fun y ↦ p y t) (Set.Icc (-1) 1) x) := Iff.rfl

/-- Equivalence characterization of `IsSmoothAcousticSolution`. -/
@[simp, grind =]
theorem isSmoothAcousticSolution_iff (p u : ℝ → ℝ → ℝ) :
    IsSmoothAcousticSolution p u ↔
      ContDiffOn ℝ ⊤ (Function.uncurry p) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
        ContDiffOn ℝ ⊤ (Function.uncurry u) (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Ici (0 : ℝ)) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun s ↦ p x s) (Set.Ici 0) t =
            derivWithin (fun y ↦ u y t) (Set.Icc (-1) 1) x) ∧
        (∀ x ∈ Set.Icc (-1 : ℝ) 1, ∀ t ∈ Set.Ici (0 : ℝ),
          derivWithin (fun s ↦ u x s) (Set.Ici 0) t =
            derivWithin (fun y ↦ p y t) (Set.Icc (-1) 1) x) := Iff.rfl

/-- Equivalence between higher time derivatives and higher spatial derivatives along smooth
solutions of the 1D acoustic wave equation on $[-1, 1] \times [0, \infty)$. -/
theorem acoustic_iterated_time_deriv_eq_spatial {p u : ℝ → ℝ → ℝ}
    (hsol : IsSmoothAcousticSolution p u) (k : ℕ)
    (x : ℝ) (hx : x ∈ Set.Icc (-1 : ℝ) 1) (t : ℝ) (ht : t ∈ Set.Ici (0 : ℝ)) :
    (iteratedDerivWithin (2 * k) (fun s ↦ p x s) (Set.Ici 0) t =
        iteratedDerivWithin (2 * k) (fun y ↦ p y t) (Set.Icc (-1) 1) x ∧
      iteratedDerivWithin (2 * k) (fun s ↦ u x s) (Set.Ici 0) t =
        iteratedDerivWithin (2 * k) (fun y ↦ u y t) (Set.Icc (-1) 1) x) ∧
    (iteratedDerivWithin (2 * k + 1) (fun s ↦ p x s) (Set.Ici 0) t =
        iteratedDerivWithin (2 * k + 1) (fun y ↦ u y t) (Set.Icc (-1) 1) x ∧
      iteratedDerivWithin (2 * k + 1) (fun s ↦ u x s) (Set.Ici 0) t =
        iteratedDerivWithin (2 * k + 1) (fun y ↦ p y t) (Set.Icc (-1) 1) x) := by
  induction k generalizing x t with
  | zero => simp [hsol.2.2.1 x hx t ht, hsol.2.2.2 x hx t ht]
  | succ k ih =>
    have heven : ∀ s ∈ Set.Ici (0 : ℝ),
        iteratedDerivWithin (2 * (k + 1)) (fun r ↦ p x r) (Set.Ici 0) s =
          iteratedDerivWithin (2 * (k + 1)) (fun y ↦ p y s) (Set.Icc (-1) 1) x ∧
        iteratedDerivWithin (2 * (k + 1)) (fun r ↦ u x r) (Set.Ici 0) s =
          iteratedDerivWithin (2 * (k + 1)) (fun y ↦ u y s) (Set.Icc (-1) 1) x := fun s hs ↦ by
      have hp1 : Set.EqOn (iteratedDerivWithin (2 * k + 1) (fun r ↦ p x r) (Set.Ici 0))
          (fun r ↦ iteratedDerivWithin (2 * k + 1) (fun y ↦ u y r) (Set.Icc (-1) 1) x)
          (Set.Ici 0) :=
        fun r hr ↦ (ih x hx r hr).2.1
      have hu1 : Set.EqOn (iteratedDerivWithin (2 * k + 1) (fun r ↦ u x r) (Set.Ici 0))
          (fun r ↦ iteratedDerivWithin (2 * k + 1) (fun y ↦ p y r) (Set.Icc (-1) 1) x)
          (Set.Ici 0) :=
        fun r hr ↦ (ih x hx r hr).2.2
      have hpde_u : Set.EqOn (fun y ↦ derivWithin (fun r ↦ u y r) (Set.Ici 0) s)
          (derivWithin (fun y ↦ p y s) (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
        fun y hy ↦ hsol.2.2.2 y hy s hs
      have hpde_p : Set.EqOn (fun y ↦ derivWithin (fun r ↦ p y r) (Set.Ici 0) s)
          (derivWithin (fun y ↦ u y s) (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
        fun y hy ↦ hsol.2.2.1 y hy s hs
      have hord : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hsw_u := derivWithin_iteratedDerivWithin_swap hsol.2.1 (2 * k + 1) hx hs
      have hsw_p := derivWithin_iteratedDerivWithin_swap hsol.1 (2 * k + 1) hx hs
      dsimp only [Function.uncurry] at hsw_u hsw_p
      refine ⟨?_, ?_⟩
      · rw [hord, iteratedDerivWithin_succ, derivWithin_congr hp1 (hp1 hs), hsw_u,
          iteratedDerivWithin_congr hpde_u hx, ← iteratedDerivWithin_succ']
      · rw [hord, iteratedDerivWithin_succ, derivWithin_congr hu1 (hu1 hs), hsw_p,
          iteratedDerivWithin_congr hpde_p hx, ← iteratedDerivWithin_succ']
    refine ⟨heven t ht, ?_, ?_⟩
    · have hp2 : Set.EqOn (iteratedDerivWithin (2 * (k + 1)) (fun r ↦ p x r) (Set.Ici 0))
          (fun r ↦ iteratedDerivWithin (2 * (k + 1)) (fun y ↦ p y r) (Set.Icc (-1) 1) x)
          (Set.Ici 0) :=
        fun r hr ↦ (heven r hr).1
      have hpde_p : Set.EqOn (fun y ↦ derivWithin (fun r ↦ p y r) (Set.Ici 0) t)
          (derivWithin (fun y ↦ u y t) (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
        fun y hy ↦ hsol.2.2.1 y hy t ht
      have hsw_p := derivWithin_iteratedDerivWithin_swap hsol.1 (2 * (k + 1)) hx ht
      dsimp only [Function.uncurry] at hsw_p
      rw [iteratedDerivWithin_succ, derivWithin_congr hp2 (hp2 ht), hsw_p,
        iteratedDerivWithin_congr hpde_p hx, ← iteratedDerivWithin_succ']
    · have hu2 : Set.EqOn (iteratedDerivWithin (2 * (k + 1)) (fun r ↦ u x r) (Set.Ici 0))
          (fun r ↦ iteratedDerivWithin (2 * (k + 1)) (fun y ↦ u y r) (Set.Icc (-1) 1) x)
          (Set.Ici 0) :=
        fun r hr ↦ (heven r hr).2
      have hpde_u : Set.EqOn (fun y ↦ derivWithin (fun r ↦ u y r) (Set.Ici 0) t)
          (derivWithin (fun y ↦ p y t) (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
        fun y hy ↦ hsol.2.2.2 y hy t ht
      have hsw_u := derivWithin_iteratedDerivWithin_swap hsol.2.1 (2 * (k + 1)) hx ht
      dsimp only [Function.uncurry] at hsw_u
      rw [iteratedDerivWithin_succ, derivWithin_congr hu2 (hu2 ht), hsw_u,
        iteratedDerivWithin_congr hpde_u hx, ← iteratedDerivWithin_succ']

/-- **Infinite Tower of Implicit Boundary Conditions for the 1D Acoustic Wave Equation**:
if $p(\pm 1, t) = 0$ for all $t \ge 0$ along a smooth acoustic solution $(p, u)$ on
$[-1, 1] \times [0, \infty)$, then $\partial_x^{2k} p(\pm 1, t) = 0$ and
$\partial_x^{2k+1} u(\pm 1, t) = 0$ for every $t \ge 0$ and $k \in \mathbb{N}$. -/
theorem acoustic_implicit_dirichlet_bc {p u : ℝ → ℝ → ℝ}
    (hsol : IsSmoothAcousticSolution p u)
    (hbc : ∀ t : ℝ, 0 ≤ t → p 1 t = 0 ∧ p (-1) t = 0)
    (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    iteratedDerivWithin (2 * k) (fun y ↦ p y t) (Set.Icc (-1) 1) 1 = 0 ∧
      iteratedDerivWithin (2 * k) (fun y ↦ p y t) (Set.Icc (-1) 1) (-1) = 0 ∧
      iteratedDerivWithin (2 * k + 1) (fun y ↦ u y t) (Set.Icc (-1) 1) 1 = 0 ∧
      iteratedDerivWithin (2 * k + 1) (fun y ↦ u y t) (Set.Icc (-1) 1) (-1) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← (acoustic_iterated_time_deriv_eq_spatial hsol k 1 (by norm_num) t ht).1.1]
    exact iteratedDerivWithin_eq_zero_of_eqOn_Ici (fun s hs ↦ (hbc s hs).1) (2 * k) ht
  · rw [← (acoustic_iterated_time_deriv_eq_spatial hsol k (-1) (by norm_num) t ht).1.1]
    exact iteratedDerivWithin_eq_zero_of_eqOn_Ici (fun s hs ↦ (hbc s hs).2) (2 * k) ht
  · rw [← (acoustic_iterated_time_deriv_eq_spatial hsol k 1 (by norm_num) t ht).2.1]
    exact iteratedDerivWithin_eq_zero_of_eqOn_Ici (fun s hs ↦ (hbc s hs).1) (2 * k + 1) ht
  · rw [← (acoustic_iterated_time_deriv_eq_spatial hsol k (-1) (by norm_num) t ht).2.1]
    exact iteratedDerivWithin_eq_zero_of_eqOn_Ici (fun s hs ↦ (hbc s hs).2) (2 * k + 1) ht

/-- Exact analytical eigenvalues $\lambda_k = i \frac{k\pi}{2}$ ($k \in \mathbb{Z}$) of the 1D
Dirichlet acoustic wave operator on $[-1, 1]$. -/
noncomputable def acousticExactEigenvalue (k : ℤ) : ℂ := Complex.I * ((k : ℂ) * Real.pi / 2)

/-- Pressure component $p_k(x) = \sin\left(\frac{k\pi(x+1)}{2}\right)$ of the $k$-th acoustic
eigenmode. -/
noncomputable def acousticEigenPressure (k : ℤ) (x : ℝ) : ℂ :=
  Complex.sin ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2)

/-- Velocity component $u_k(x) = -i\cos\left(\frac{k\pi(x+1)}{2}\right)$ of the $k$-th acoustic
eigenmode. -/
noncomputable def acousticEigenVelocity (k : ℤ) (x : ℝ) : ℂ :=
  -Complex.I * Complex.cos ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2)

/-- `acousticEigenPressure k` vanishes at $x = -1$. -/
@[simp]
theorem acousticEigenPressure_neg_one (k : ℤ) : acousticEigenPressure k (-1) = 0 := by
  simp [acousticEigenPressure]

/-- `acousticEigenPressure k` vanishes at $x = 1$. -/
@[simp]
theorem acousticEigenPressure_one (k : ℤ) : acousticEigenPressure k 1 = 0 := by
  unfold acousticEigenPressure
  have harg : (k : ℂ) * Real.pi * (((1 : ℝ) : ℂ) + 1) / 2 = (k : ℂ) * Real.pi := by
    push_cast; ring
  rw [harg]; exact Complex.sin_int_mul_pi k

/-- `acousticEigenVelocity k` satisfies $\partial_x u_k = \lambda_k p_k$. -/
theorem deriv_acousticEigenVelocity (k : ℤ) (x : ℝ) :
    deriv (acousticEigenVelocity k) x = acousticExactEigenvalue k * acousticEigenPressure k x := by
  have hx := hasDerivAt_ofReal x
  have harg : HasDerivAt (fun y : ℝ ↦ (k : ℂ) * Real.pi * ((y : ℂ) + 1) / 2)
      ((k : ℂ) * Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hx.add_const (1 : ℂ)).const_mul ((k : ℂ) * Real.pi)).div_const 2
  have hcos : HasDerivAt (fun y : ℝ ↦ Complex.cos ((k : ℂ) * Real.pi * ((y : ℂ) + 1) / 2))
      (-Complex.sin ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2) * ((k : ℂ) * Real.pi / 2)) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_cos _).scomp x harg
  unfold acousticEigenVelocity; rw [(hcos.const_mul (-Complex.I)).deriv]
  simp only [acousticExactEigenvalue, acousticEigenPressure]; ring

/-- `acousticEigenPressure k` satisfies $\partial_x p_k = \lambda_k u_k$. -/
theorem deriv_acousticEigenPressure (k : ℤ) (x : ℝ) :
    deriv (acousticEigenPressure k) x = acousticExactEigenvalue k * acousticEigenVelocity k x := by
  have hx := hasDerivAt_ofReal x
  have harg : HasDerivAt (fun y : ℝ ↦ (k : ℂ) * Real.pi * ((y : ℂ) + 1) / 2)
      ((k : ℂ) * Real.pi / 2) x := by
    simpa [mul_div_assoc] using ((hx.add_const (1 : ℂ)).const_mul ((k : ℂ) * Real.pi)).div_const 2
  have hp : HasDerivAt (fun y : ℝ ↦ Complex.sin ((k : ℂ) * Real.pi * ((y : ℂ) + 1) / 2))
      (Complex.cos ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2) * ((k : ℂ) * Real.pi / 2)) x := by
    simpa [Function.comp_def, smul_eq_mul, mul_comm] using
      (Complex.hasDerivAt_sin _).scomp x harg
  unfold acousticEigenPressure; rw [hp.deriv]
  simp only [acousticExactEigenvalue, acousticEigenVelocity]
  calc Complex.cos ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2) * ((k : ℂ) * Real.pi / 2)
      = (-(Complex.I * Complex.I)) *
          (Complex.cos ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2) * ((k : ℂ) * Real.pi / 2)) := by
        rw [Complex.I_mul_I, neg_neg, one_mul]
    _ = Complex.I * ((k : ℂ) * Real.pi / 2) *
          (-Complex.I * Complex.cos ((k : ℂ) * Real.pi * ((x : ℂ) + 1) / 2)) := by ring

/-- Joint non-vacuity witness: the standing wave
$p(x, t) = \cos(\frac{\pi t}{2})\sin(\frac{\pi(x+1)}{2})$,
$u(x, t) = \sin(\frac{\pi t}{2})\cos(\frac{\pi(x+1)}{2})$
is a smooth solution of the 1D acoustic wave equation satisfying $p(\pm 1, t) = 0$. -/
theorem isSmoothAcousticSolution_standingWave :
    IsSmoothAcousticSolution
      (fun x t ↦ Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * (x + 1) / 2))
      (fun x t ↦ Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * (x + 1) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Real.contDiff_cos.comp ((contDiff_const.mul contDiff_snd).div_const 2)).mul
      (Real.contDiff_sin.comp
        ((contDiff_const.mul (contDiff_fst.add contDiff_const)).div_const 2))).contDiffOn
  · exact ((Real.contDiff_sin.comp ((contDiff_const.mul contDiff_snd).div_const 2)).mul
      (Real.contDiff_cos.comp
        ((contDiff_const.mul (contDiff_fst.add contDiff_const)).div_const 2))).contDiffOn
  · intro x hx_mem t ht_mem; dsimp only
    have ht : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
    have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * (y + 1) / 2) (Real.pi / 2) x := by
      simpa [mul_div_assoc] using (((hasDerivAt_id x).add_const 1).const_mul Real.pi).div_const 2
    have hpt : HasDerivAt
        (fun s : ℝ ↦ Real.cos (Real.pi * s / 2) * Real.sin (Real.pi * (x + 1) / 2))
        (-Real.sin (Real.pi * t / 2) * (Real.pi / 2) * Real.sin (Real.pi * (x + 1) / 2)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos _).comp t ht).mul_const (Real.sin (Real.pi * (x + 1) / 2))
    have hux : HasDerivAt
        (fun y : ℝ ↦ Real.sin (Real.pi * t / 2) * Real.cos (Real.pi * (y + 1) / 2))
        (Real.sin (Real.pi * t / 2) * (-Real.sin (Real.pi * (x + 1) / 2) * (Real.pi / 2))) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos _).comp x hx).const_mul (Real.sin (Real.pi * t / 2))
    rw [hpt.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticTime t ht_mem),
      hux.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticSpace x hx_mem)]; ring
  · intro x hx_mem t ht_mem; dsimp only
    have ht : HasDerivAt (fun s : ℝ ↦ Real.pi * s / 2) (Real.pi / 2) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul Real.pi).div_const 2
    have hx : HasDerivAt (fun y : ℝ ↦ Real.pi * (y + 1) / 2) (Real.pi / 2) x := by
      simpa [mul_div_assoc] using (((hasDerivAt_id x).add_const 1).const_mul Real.pi).div_const 2
    have hut : HasDerivAt
        (fun s : ℝ ↦ Real.sin (Real.pi * s / 2) * Real.cos (Real.pi * (x + 1) / 2))
        (Real.cos (Real.pi * t / 2) * (Real.pi / 2) * Real.cos (Real.pi * (x + 1) / 2)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin _).comp t ht).mul_const (Real.cos (Real.pi * (x + 1) / 2))
    have hpx : HasDerivAt
        (fun y : ℝ ↦ Real.cos (Real.pi * t / 2) * Real.sin (Real.pi * (y + 1) / 2))
        (Real.cos (Real.pi * t / 2) * (Real.cos (Real.pi * (x + 1) / 2) * (Real.pi / 2))) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin _).comp x hx).const_mul (Real.cos (Real.pi * t / 2))
    rw [hut.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticTime t ht_mem),
      hpx.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticSpace x hx_mem)]; ring

/-- Compactly supported smooth bump initial pressure profile
$p(x, 0) = \exp\bigl(-1 / (1 - (x / 0.3)^4)\bigr)$ for $|x| < 0.3$ and $0$ otherwise. -/
noncomputable def acousticHardIC (x : ℝ) : ℝ :=
  if |x| < 3 / 10 then Real.exp (-1 / (1 - (x / (3 / 10)) ^ 4)) else 0

/-- Sinusoidal initial pressure profile $p(x, 0) = \sin(-\pi x + \pi)$. -/
noncomputable def acousticEasyIC (x : ℝ) : ℝ := Real.sin (-Real.pi * x + Real.pi)

/-- `acousticHardIC` satisfies the right Dirichlet boundary condition $p(1, 0) = 0$. -/
@[simp]
theorem acousticHardIC_one : acousticHardIC 1 = 0 := by
  unfold acousticHardIC; rw [ite_eq_right_iff]; intro h; norm_num at h

/-- `acousticHardIC` satisfies the left Dirichlet boundary condition $p(-1, 0) = 0$. -/
@[simp]
theorem acousticHardIC_neg_one : acousticHardIC (-1) = 0 := by
  unfold acousticHardIC; rw [ite_eq_right_iff]; intro h; norm_num at h

/-- `acousticEasyIC` satisfies the right Dirichlet boundary condition $p(1, 0) = 0$. -/
@[simp]
theorem acousticEasyIC_one : acousticEasyIC 1 = 0 := by
  unfold acousticEasyIC
  have harg : -Real.pi * 1 + Real.pi = 0 := by ring
  rw [harg, Real.sin_zero]

/-- `acousticEasyIC` satisfies the left Dirichlet boundary condition $p(-1, 0) = 0$. -/
@[simp]
theorem acousticEasyIC_neg_one : acousticEasyIC (-1) = 0 := by
  unfold acousticEasyIC
  have harg : -Real.pi * (-1) + Real.pi = 2 * Real.pi := by ring
  rw [harg, Real.sin_two_pi]

/-- Every $k$-th standing-wave mode
$p_k(x, t) = \cos(\frac{k\pi t}{2})\sin(\frac{k\pi(x+1)}{2})$,
$u_k(x, t) = \sin(\frac{k\pi t}{2})\cos(\frac{k\pi(x+1)}{2})$ ($k \in \mathbb{Z}$)
is a smooth solution of the 1D acoustic wave equation satisfying $p_k(\pm 1, t) = 0$. -/
theorem isSmoothAcousticSolution_mode (k : ℤ) :
    IsSmoothAcousticSolution
      (fun x t ↦ Real.cos ((k : ℝ) * Real.pi * t / 2) *
        Real.sin ((k : ℝ) * Real.pi * (x + 1) / 2))
      (fun x t ↦ Real.sin ((k : ℝ) * Real.pi * t / 2) *
        Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact ((Real.contDiff_cos.comp ((contDiff_const.mul contDiff_snd).div_const 2)).mul
      (Real.contDiff_sin.comp
        ((contDiff_const.mul (contDiff_fst.add contDiff_const)).div_const 2))).contDiffOn
  · exact ((Real.contDiff_sin.comp ((contDiff_const.mul contDiff_snd).div_const 2)).mul
      (Real.contDiff_cos.comp
        ((contDiff_const.mul (contDiff_fst.add contDiff_const)).div_const 2))).contDiffOn
  · intro x hx_mem t ht_mem; dsimp only
    have ht : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s / 2) ((k : ℝ) * Real.pi / 2) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)).div_const 2
    have hx : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * Real.pi * (y + 1) / 2)
        ((k : ℝ) * Real.pi / 2) x := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id x).add_const 1).const_mul ((k : ℝ) * Real.pi)).div_const 2
    have hpt : HasDerivAt
        (fun s : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * s / 2) *
          Real.sin ((k : ℝ) * Real.pi * (x + 1) / 2))
        (-Real.sin ((k : ℝ) * Real.pi * t / 2) * ((k : ℝ) * Real.pi / 2) *
          Real.sin ((k : ℝ) * Real.pi * (x + 1) / 2)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos _).comp t ht).mul_const (Real.sin ((k : ℝ) * Real.pi * (x + 1) / 2))
    have hux : HasDerivAt
        (fun y : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * t / 2) *
          Real.cos ((k : ℝ) * Real.pi * (y + 1) / 2))
        (Real.sin ((k : ℝ) * Real.pi * t / 2) *
          (-Real.sin ((k : ℝ) * Real.pi * (x + 1) / 2) * ((k : ℝ) * Real.pi / 2))) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_cos _).comp x hx).const_mul (Real.sin ((k : ℝ) * Real.pi * t / 2))
    rw [hpt.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticTime t ht_mem),
      hux.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticSpace x hx_mem)]; ring
  · intro x hx_mem t ht_mem; dsimp only
    have ht : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * Real.pi * s / 2) ((k : ℝ) * Real.pi / 2) t := by
      simpa [mul_div_assoc] using ((hasDerivAt_id t).const_mul ((k : ℝ) * Real.pi)).div_const 2
    have hx : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * Real.pi * (y + 1) / 2)
        ((k : ℝ) * Real.pi / 2) x := by
      simpa [mul_div_assoc] using
        (((hasDerivAt_id x).add_const 1).const_mul ((k : ℝ) * Real.pi)).div_const 2
    have hut : HasDerivAt
        (fun s : ℝ ↦ Real.sin ((k : ℝ) * Real.pi * s / 2) *
          Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2))
        (Real.cos ((k : ℝ) * Real.pi * t / 2) * ((k : ℝ) * Real.pi / 2) *
          Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2)) t := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin _).comp t ht).mul_const (Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2))
    have hpx : HasDerivAt
        (fun y : ℝ ↦ Real.cos ((k : ℝ) * Real.pi * t / 2) *
          Real.sin ((k : ℝ) * Real.pi * (y + 1) / 2))
        (Real.cos ((k : ℝ) * Real.pi * t / 2) *
          (Real.cos ((k : ℝ) * Real.pi * (x + 1) / 2) * ((k : ℝ) * Real.pi / 2))) x := by
      simpa [Function.comp_def] using
        ((Real.hasDerivAt_sin _).comp x hx).const_mul (Real.cos ((k : ℝ) * Real.pi * t / 2))
    rw [hut.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticTime t ht_mem),
      hpx.hasDerivWithinAt.derivWithin (uniqueDiffOn_acousticSpace x hx_mem)]; ring

/-- Modal truncation $A_r = V_r^L A_1 V_r$ of a compressed operator
$A_1 \in K^{m \times m}$ onto an $r$-dimensional subspace spanned by columns of $V_r$
(such as the $r$ modes with smallest Grassmann distance $\theta_l$). -/
@[expose] def modalTruncationOperator {K : Type*} [CommRing K] {m r : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) K) (Vr : Matrix (Fin m) (Fin r) K)
    (VrL : Matrix (Fin r) (Fin m) K) : Matrix (Fin r) (Fin r) K :=
  VrL * A₁ * Vr

/-- Definitional unfolding of `modalTruncationOperator`. -/
theorem modalTruncationOperator_def {K : Type*} [CommRing K] {m r : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) K) (Vr : Matrix (Fin m) (Fin r) K)
    (VrL : Matrix (Fin r) (Fin m) K) :
    modalTruncationOperator A₁ Vr VrL = VrL * A₁ * Vr :=
  rfl

/-- If $V_r^L V_r = I$ and column $j$ of $V_r$ is an eigenvector of $A_1$ with eigenvalue
$\lambda \in K$, then the $j$-th standard basis vector is an eigenvector of the truncated operator
$A_r = V_r^L A_1 V_r$ with the same eigenvalue $\lambda$. -/
theorem modalTruncationOperator_mulVec_eigenvector {K : Type*} [CommRing K] {m r : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) K) (Vr : Matrix (Fin m) (Fin r) K)
    (VrL : Matrix (Fin r) (Fin m) K) (hVrL : VrL * Vr = 1) (j : Fin r) (lam : K)
    (heig : A₁ *ᵥ (Vr *ᵥ Pi.single j 1) = lam • (Vr *ᵥ Pi.single j 1)) :
    modalTruncationOperator A₁ Vr VrL *ᵥ Pi.single j 1 = lam • Pi.single j 1 := by
  rw [modalTruncationOperator_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    heig, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hVrL, Matrix.one_mulVec]

/-- Complex-eigenvalue modal truncation for a real compressed operator
$A_1 \in \mathbb{R}^{m \times m}$ (such as the discretized 1D acoustic wave operator with purely
imaginary eigenvalues $\lambda \in \mathbb{C}$) and complex modal basis
$V_r \in \mathbb{C}^{m \times r}$ with left inverse $V_r^L \in \mathbb{C}^{r \times m}$. -/
theorem modalTruncationOperator_complexify_mulVec_eigenvector {m r : ℕ}
    (A₁ : Matrix (Fin m) (Fin m) ℝ) (Vr : Matrix (Fin m) (Fin r) ℂ)
    (VrL : Matrix (Fin r) (Fin m) ℂ) (hVrL : VrL * Vr = 1) (j : Fin r) (lam : ℂ)
    (heig : complexifyMatrix A₁ *ᵥ (Vr *ᵥ Pi.single j 1) = lam • (Vr *ᵥ Pi.single j 1)) :
    modalTruncationOperator (complexifyMatrix A₁) Vr VrL *ᵥ Pi.single j 1 =
      lam • Pi.single j 1 :=
  modalTruncationOperator_mulVec_eigenvector (complexifyMatrix A₁) Vr VrL hVrL j lam heig

end AcousticWaveEquation

end Papers.arxiv_2306_15802
