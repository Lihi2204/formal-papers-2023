module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sean P. Carney, Milica Dussinger, Bjorn
   Engquist, "On the nature of the boundary resonance error in numerical homogenization and its
   reduction", arXiv:2308.07563 (v1), https://arxiv.org/abs/2308.07563. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07563.FloquetMode

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Two-Dimensional Tubular Cell Problems & Energy Uniqueness (`arxiv-2308.07563`, §3.2)

This module formalizes the two-dimensional tubular domain $I_\delta = [-\delta/2, \delta/2] \times
[-1/2, 1/2]$, classical $C^2$ periodic elliptic cell problems, elliptic energy uniqueness, exact
integer-width vanishing $u_{n, j} \equiv 0$, and the corrector-difference boundary value problem
from Section 3.2 (`two_d_tube_error.tex`, lines 1--79):

1. `tubularDomain`, `IsTubularConductivity`, `partialX1`, `partialX2`, `partialCoord`, `divFlux2D`:
   tubular geometry, $1$-periodic $C^1$ coercive scalar conductivities, and divergence-form
   elliptic operators.
2. `IsTubularCellSolution`, `IsUnitCellPeriodicSolution`: classical $C^2$ periodic cell problems on
   $I_\delta$ (`\eqref{eq:phi_eta_j_problem}`) and on the unit cell $Y = [-1/2, 1/2]^2$
   (`\eqref{eq:cell_problem}`).
3. `tubularCellSolution_unique`: unconditional 2D elliptic energy uniqueness on $I_\delta$.
4. `tubularCellDiff`, `tubularCellDiff_eq_zero_of_nat`, `IsTubularDiffSolution`,
   `tubularCellDiff_solves_bvp`: exact vanishing $u_{n, j} \equiv 0$ at positive integer widths
   $\delta = n \in \mathbb{N}_+$ (`two_d_tube_error.tex`, line 64) and the boundary-value PDE
   `\eqref{eq:u_j_eqn_full}` satisfied by $u_{\delta, j} = \phi_{\delta, j} - \chi_j$.
-/

public section

open Set Function Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff

namespace Papers.arxiv_2308_07563

/-! ### Tubular domain, conductivities, and partial differential operators -/

/-- Two-dimensional tubular microscale domain $I_\delta = [-\delta/2, \delta/2] \times [-1/2, 1/2]$
(`two_d_tube_error.tex`, lines 7--31). -/
noncomputable def tubularDomain (δ : ℝ) : Set (ℝ × ℝ) :=
  Icc (-δ / 2) (δ / 2) ×ˢ Icc (-1 / 2) (1 / 2)

theorem tubularDomain_def (δ : ℝ) :
    tubularDomain δ = Icc (-δ / 2) (δ / 2) ×ˢ Icc (-1 / 2) (1 / 2) := by rfl

/-- Admissible 2D isotropic $1$-periodic $C^1$ coercive scalar conductivity $a(x_1, x_2)$
(`two_d_tube_error.tex`, lines 2--5). -/
def IsTubularConductivity (a : ℝ → ℝ → ℝ) (lam Lam : ℝ) : Prop :=
  0 < lam ∧
    lam ≤ Lam ∧
    ContDiff ℝ 1 (Function.uncurry a) ∧
    (∀ x₁ x₂, a (x₁ + 1) x₂ = a x₁ x₂) ∧
    (∀ x₁ x₂, a x₁ (x₂ + 1) = a x₁ x₂) ∧
    (∀ x₁ x₂, lam ≤ a x₁ x₂ ∧ a x₁ x₂ ≤ Lam)

theorem isTubularConductivity_def (a : ℝ → ℝ → ℝ) (lam Lam : ℝ) :
    IsTubularConductivity a lam Lam ↔
      0 < lam ∧
        lam ≤ Lam ∧
        ContDiff ℝ 1 (Function.uncurry a) ∧
        (∀ x₁ x₂, a (x₁ + 1) x₂ = a x₁ x₂) ∧
        (∀ x₁ x₂, a x₁ (x₂ + 1) = a x₁ x₂) ∧
        (∀ x₁ x₂, lam ≤ a x₁ x₂ ∧ a x₁ x₂ ≤ Lam) := by rfl

theorem IsTubularConductivity.pos {a : ℝ → ℝ → ℝ} {lam Lam : ℝ}
    (ha : IsTubularConductivity a lam Lam) (x₁ x₂ : ℝ) : 0 < a x₁ x₂ :=
  ha.1.trans_le (ha.2.2.2.2.2 x₁ x₂).1

/-- Partial derivative with respect to $x_1$. -/
noncomputable def partialX1 (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  deriv (fun s ↦ f s x₂) x₁

/-- Partial derivative with respect to $x_2$. -/
noncomputable def partialX2 (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  deriv (fun s ↦ f x₁ s) x₂

/-- Coordinate partial derivative $\partial_{x_j} f$ for $j \in \{0, 1\}$. -/
noncomputable def partialCoord (j : Fin 2) (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  if j = 0 then partialX1 f x₁ x₂ else partialX2 f x₁ x₂

theorem partialX1_def (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    partialX1 f x₁ x₂ = deriv (fun s ↦ f s x₂) x₁ := by rfl

theorem partialX2_def (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    partialX2 f x₁ x₂ = deriv (fun s ↦ f x₁ s) x₂ := by rfl

theorem partialCoord_def (j : Fin 2) (f : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    partialCoord j f x₁ x₂ = if j = 0 then partialX1 f x₁ x₂ else partialX2 f x₁ x₂ := by rfl

/-- Isotropic divergence-form elliptic operator
$\nabla \cdot (a \nabla \varphi) = \partial_{x_1}(a \partial_{x_1} \varphi) +
\partial_{x_2}(a \partial_{x_2} \varphi)$ (`two_d_tube_error.tex`). -/
noncomputable def divFlux2D (a φ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ s₁ s₂) x₁ x₂ +
    partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ s₁ s₂) x₁ x₂

theorem divFlux2D_def (a φ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    divFlux2D a φ x₁ x₂ =
      partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ s₁ s₂) x₁ x₂ +
        partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ s₁ s₂) x₁ x₂ := by rfl

/-! ### Smoothness and parametric integral helpers for `partialX1` and `partialX2` -/

theorem hasDerivAt_partialX1_fderiv {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ f s x₂) (fderiv ℝ (Function.uncurry f) (x₁, x₂) (1, 0)) x₁ := by
  have hslice : HasDerivAt (fun s : ℝ ↦ (s, x₂)) ((1 : ℝ), (0 : ℝ)) x₁ :=
    (hasDerivAt_id x₁).prodMk (hasDerivAt_const x₁ x₂)
  exact ((hf.differentiable hn (x₁, x₂)).hasFDerivAt).comp_hasDerivAt x₁ hslice

theorem hasDerivAt_partialX2_fderiv {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ f x₁ s) (fderiv ℝ (Function.uncurry f) (x₁, x₂) (0, 1)) x₂ := by
  have hslice : HasDerivAt (fun s : ℝ ↦ (x₁, s)) ((0 : ℝ), (1 : ℝ)) x₂ :=
    (hasDerivAt_const x₂ x₁).prodMk (hasDerivAt_id x₂)
  exact ((hf.differentiable hn (x₁, x₂)).hasFDerivAt).comp_hasDerivAt x₂ hslice

theorem partialX1_eq_fderiv {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (x₁ x₂ : ℝ) :
    partialX1 f x₁ x₂ = fderiv ℝ (Function.uncurry f) (x₁, x₂) (1, 0) :=
  (hasDerivAt_partialX1_fderiv hf hn x₁ x₂).deriv

theorem partialX2_eq_fderiv {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (x₁ x₂ : ℝ) :
    partialX2 f x₁ x₂ = fderiv ℝ (Function.uncurry f) (x₁, x₂) (0, 1) :=
  (hasDerivAt_partialX2_fderiv hf hn x₁ x₂).deriv

theorem hasDerivAt_partialX1 {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ f s x₂) (partialX1 f x₁ x₂) x₁ := by
  rw [partialX1_eq_fderiv hf hn x₁ x₂]
  exact hasDerivAt_partialX1_fderiv hf hn x₁ x₂

theorem hasDerivAt_partialX2 {f : ℝ → ℝ → ℝ} {n : ℕ∞ω}
    (hf : ContDiff ℝ n (Function.uncurry f)) (hn : n ≠ 0) (x₁ x₂ : ℝ) :
    HasDerivAt (fun s ↦ f x₁ s) (partialX2 f x₁ x₂) x₂ := by
  rw [partialX2_eq_fderiv hf hn x₁ x₂]
  exact hasDerivAt_partialX2_fderiv hf hn x₁ x₂

theorem continuous_uncurry_partialX1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialX1 f)) := by
  have heq : Function.uncurry (partialX1 f) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (Function.uncurry f) p) := by
    ext ⟨x₁, x₂⟩
    exact partialX1_eq_fderiv hf one_ne_zero x₁ x₂
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

theorem continuous_uncurry_partialX2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 1 (Function.uncurry f)) :
    Continuous (Function.uncurry (partialX2 f)) := by
  have heq : Function.uncurry (partialX2 f) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (Function.uncurry f) p) := by
    ext ⟨x₁, x₂⟩
    exact partialX2_eq_fderiv hf one_ne_zero x₁ x₂
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
    (hf.continuous_fderiv one_ne_zero)

theorem contDiff_one_uncurry_partialX1 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (partialX1 f)) := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry f) := hf
    exact (contDiff_succ_iff_fderiv.mp h2).2.2
  have heq : Function.uncurry (partialX1 f) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ)))
        (fderiv ℝ (Function.uncurry f) p) := by
    ext ⟨x₁, x₂⟩
    exact partialX1_eq_fderiv hf (by norm_num) x₁ x₂
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hf'

theorem contDiff_one_uncurry_partialX2 {f : ℝ → ℝ → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) :
    ContDiff ℝ 1 (Function.uncurry (partialX2 f)) := by
  have hf' : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry f)) := by
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) (Function.uncurry f) := hf
    exact (contDiff_succ_iff_fderiv.mp h2).2.2
  have heq : Function.uncurry (partialX2 f) =
      fun p : ℝ × ℝ ↦ (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ)))
        (fderiv ℝ (Function.uncurry f) p) := by
    ext ⟨x₁, x₂⟩
    exact partialX2_eq_fderiv hf (by norm_num) x₁ x₂
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).contDiff.comp hf'

/-- Leibniz differentiation under the $x_2$-fiber integral $\int_{-1/2}^{1/2} F(x_1, x_2)\,dx_2$
for any $C^1$ integrand $F$ on $\mathbb{R}^2$. -/
theorem hasDerivAt_tubular_x2_integral {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (x₀ : ℝ) :
    HasDerivAt (fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), F x₁ x₂)
      (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), partialX1 F x₀ x₂) x₀ := by
  let U : Set ℝ := Icc (x₀ - 1) (x₀ + 1)
  have hU_nhds : U ∈ 𝓝 x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hF_cont : Continuous (Function.uncurry F) := hF.continuous
  have hF'_cont : Continuous (Function.uncurry (partialX1 F)) := continuous_uncurry_partialX1 hF
  have hK : IsCompact (U ×ˢ uIcc (-1 / 2 : ℝ) (1 / 2)) := isCompact_Icc.prod isCompact_uIcc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hF'_cont.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ C) hU_nhds ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · exact Eventually.of_forall fun x₁ ↦
      (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  · exact (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact Eventually.of_forall fun x₂ hx₂ x₁ hx₁ ↦
      hC (x₁, x₂) ⟨hx₁, uIoc_subset_uIcc hx₂⟩
  · exact Eventually.of_forall fun x₂ _ x₁ _ ↦ hasDerivAt_partialX1 hF one_ne_zero x₁ x₂

/-! ### Classical tubular cell problems, energy uniqueness, and integer-cell vanishing -/

/-- Classical $C^2$ periodic cell problem on the tubular domain $I_\delta = [-\delta/2, \delta/2]
\times [-1/2, 1/2]$ (`two_d_tube_error.tex`, lines 54--60):
$-\nabla \cdot (a \nabla \phi_{\delta, j}) = \nabla \cdot (a e_j)$ on $I_\delta$, $1$-periodic in
$x_2$, periodic value and conormal flux across $x_1 = \mp \delta / 2$, and mean zero on $I_\delta$.
-/
def IsTubularCellSolution (a : ℝ → ℝ → ℝ) (δ : ℝ) (j : Fin 2) (φ : ℝ → ℝ → ℝ) : Prop :=
  0 < δ ∧
    ContDiff ℝ 2 (Function.uncurry φ) ∧
    (∀ x₁ x₂, φ x₁ (x₂ + 1) = φ x₁ x₂) ∧
    (∀ x₂, φ (-δ / 2) x₂ = φ (δ / 2) x₂) ∧
    (∀ x₂, a (-δ / 2) x₂ * (partialX1 φ (-δ / 2) x₂ + if j = 0 then 1 else 0) =
      a (δ / 2) x₂ * (partialX1 φ (δ / 2) x₂ + if j = 0 then 1 else 0)) ∧
    (∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ x₁ x₂) = 0 ∧
    (∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂, -divFlux2D a φ x₁ x₂ = partialCoord j a x₁ x₂)

theorem isTubularCellSolution_def (a : ℝ → ℝ → ℝ) (δ : ℝ) (j : Fin 2) (φ : ℝ → ℝ → ℝ) :
    IsTubularCellSolution a δ j φ ↔
      0 < δ ∧
        ContDiff ℝ 2 (Function.uncurry φ) ∧
        (∀ x₁ x₂, φ x₁ (x₂ + 1) = φ x₁ x₂) ∧
        (∀ x₂, φ (-δ / 2) x₂ = φ (δ / 2) x₂) ∧
        (∀ x₂, a (-δ / 2) x₂ * (partialX1 φ (-δ / 2) x₂ + if j = 0 then 1 else 0) =
          a (δ / 2) x₂ * (partialX1 φ (δ / 2) x₂ + if j = 0 then 1 else 0)) ∧
        (∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ x₁ x₂) = 0 ∧
        (∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂, -divFlux2D a φ x₁ x₂ = partialCoord j a x₁ x₂) := by
  rfl

/-- Periodic extension to $\mathbb{R}^2$ of the unit-cell corrector $\chi_j$ solving
`\eqref{eq:cell_problem}` (`two_d_tube_error.tex`, lines 44--46). -/
def IsUnitCellPeriodicSolution (a : ℝ → ℝ → ℝ) (j : Fin 2) (χ : ℝ → ℝ → ℝ) : Prop :=
  IsTubularCellSolution a 1 j χ ∧ (∀ x₁ x₂, χ (x₁ + 1) x₂ = χ x₁ x₂)

theorem isUnitCellPeriodicSolution_def (a : ℝ → ℝ → ℝ) (j : Fin 2) (χ : ℝ → ℝ → ℝ) :
    IsUnitCellPeriodicSolution a j χ ↔
      IsTubularCellSolution a 1 j χ ∧ (∀ x₁ x₂, χ (x₁ + 1) x₂ = χ x₁ x₂) := by rfl

/-- Elliptic energy uniqueness for the tubular periodic cell problem `\eqref{eq:phi_eta_j_problem}`:
any two $C^2$ solutions $\varphi_1, \varphi_2$ on $I_\delta$ coincide everywhere on $I_\delta$. -/
theorem tubularCellSolution_unique {a : ℝ → ℝ → ℝ} {lam Lam δ : ℝ} {j : Fin 2}
    (ha : IsTubularConductivity a lam Lam) {φ₁ φ₂ : ℝ → ℝ → ℝ}
    (h₁ : IsTubularCellSolution a δ j φ₁) (h₂ : IsTubularCellSolution a δ j φ₂) :
    ∀ p ∈ tubularDomain δ, φ₁ p.1 p.2 = φ₂ p.1 p.2 := by
  rcases ha with ⟨hlam0, _, ha_cd, _, ha_per2, habounds⟩
  rcases h₁ with ⟨hδ, hcd₁, hper2_₁, hbval₁, hbfl₁, hmean₁, hpde₁⟩
  rcases h₂ with ⟨_, hcd₂, hper2_₂, hbval₂, hbfl₂, hmean₂, hpde₂⟩
  let w : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ φ₁ x₁ x₂ - φ₂ x₁ x₂
  have hw_cd : ContDiff ℝ 2 (Function.uncurry w) := hcd₁.sub hcd₂
  have hw1_cd : ContDiff ℝ 1 (Function.uncurry (partialX1 w)) :=
    contDiff_one_uncurry_partialX1 hw_cd
  have hw2_cd : ContDiff ℝ 1 (Function.uncurry (partialX2 w)) :=
    contDiff_one_uncurry_partialX2 hw_cd
  have hp1_sub : ∀ x₁ x₂, partialX1 w x₁ x₂ = partialX1 φ₁ x₁ x₂ - partialX1 φ₂ x₁ x₂ :=
    fun x₁ x₂ ↦ ((hasDerivAt_partialX1 hcd₁ (by norm_num) x₁ x₂).sub
      (hasDerivAt_partialX1 hcd₂ (by norm_num) x₁ x₂)).deriv
  have hp2_sub : ∀ x₁ x₂, partialX2 w x₁ x₂ = partialX2 φ₁ x₁ x₂ - partialX2 φ₂ x₁ x₂ :=
    fun x₁ x₂ ↦ ((hasDerivAt_partialX2 hcd₁ (by norm_num) x₁ x₂).sub
      (hasDerivAt_partialX2 hcd₂ (by norm_num) x₁ x₂)).deriv
  let F₁ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ a x₁ x₂ * partialX1 w x₁ x₂
  let F₂ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ a x₁ x₂ * partialX2 w x₁ x₂
  have hF₁_cd : ContDiff ℝ 1 (Function.uncurry F₁) := ha_cd.mul hw1_cd
  have hF₂_cd : ContDiff ℝ 1 (Function.uncurry F₂) := ha_cd.mul hw2_cd
  have hdiv_w : ∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂,
      partialX1 F₁ x₁ x₂ + partialX2 F₂ x₁ x₂ = 0 := by
    intro x₁ hx₁ x₂
    have hF1_eq : partialX1 F₁ x₁ x₂ =
        partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ₁ s₁ s₂) x₁ x₂ -
          partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ₂ s₁ s₂) x₁ x₂ := by
      have hd1 := hasDerivAt_partialX1 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ₁ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX1 hcd₁)) one_ne_zero x₁ x₂
      have hd2 := hasDerivAt_partialX1 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ₂ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX1 hcd₂)) one_ne_zero x₁ x₂
      have hfn : (fun s ↦ a s x₂ * partialX1 φ₁ s x₂ - a s x₂ * partialX1 φ₂ s x₂) =
          fun s ↦ F₁ s x₂ := by
        ext s; dsimp [F₁]; rw [hp1_sub]; ring
      rw [partialX1_def]
      exact ((hd1.sub hd2).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun hfn.symm))).deriv
    have hF2_eq : partialX2 F₂ x₁ x₂ =
        partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ₁ s₁ s₂) x₁ x₂ -
          partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ₂ s₁ s₂) x₁ x₂ := by
      have hd1 := hasDerivAt_partialX2 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ₁ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX2 hcd₁)) one_ne_zero x₁ x₂
      have hd2 := hasDerivAt_partialX2 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ₂ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX2 hcd₂)) one_ne_zero x₁ x₂
      have hfn : (fun s ↦ a x₁ s * partialX2 φ₁ x₁ s - a x₁ s * partialX2 φ₂ x₁ s) =
          fun s ↦ F₂ x₁ s := by
        ext s; dsimp [F₂]; rw [hp2_sub]; ring
      rw [partialX2_def]
      exact ((hd1.sub hd2).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun hfn.symm))).deriv
    have hp1 := hpde₁ x₁ hx₁ x₂
    have hp2 := hpde₂ x₁ hx₁ x₂
    rw [divFlux2D_def] at hp1 hp2
    linarith
  let G₁ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ partialX1 (fun s₁ s₂ ↦ w s₁ s₂ * F₁ s₁ s₂) x₁ x₂
  let G₂ : ℝ → ℝ → ℝ := fun x₁ x₂ ↦ partialX2 (fun s₁ s₂ ↦ w s₁ s₂ * F₂ s₁ s₂) x₁ x₂
  have hwF₁_cd : ContDiff ℝ 1 (Function.uncurry (fun s₁ s₂ ↦ w s₁ s₂ * F₁ s₁ s₂)) :=
    (hw_cd.of_le one_le_two).mul hF₁_cd
  have hwF₂_cd : ContDiff ℝ 1 (Function.uncurry (fun s₁ s₂ ↦ w s₁ s₂ * F₂ s₁ s₂)) :=
    (hw_cd.of_le one_le_two).mul hF₂_cd
  have hG₁_cont : Continuous (Function.uncurry G₁) := continuous_uncurry_partialX1 hwF₁_cd
  have hG₂_cont : Continuous (Function.uncurry G₂) := continuous_uncurry_partialX2 hwF₂_cd
  have henergy_pt : ∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂,
      a x₁ x₂ * (partialX1 w x₁ x₂ ^ 2 + partialX2 w x₁ x₂ ^ 2) = G₁ x₁ x₂ + G₂ x₁ x₂ := by
    intro x₁ hx₁ x₂
    have hd1 : G₁ x₁ x₂ = partialX1 w x₁ x₂ * F₁ x₁ x₂ + w x₁ x₂ * partialX1 F₁ x₁ x₂ :=
      (hasDerivAt_partialX1 hwF₁_cd one_ne_zero x₁ x₂).unique
        (((hasDerivAt_partialX1 hw_cd (by norm_num) x₁ x₂).mul
          (hasDerivAt_partialX1 hF₁_cd one_ne_zero x₁ x₂)))
    have hd2 : G₂ x₁ x₂ = partialX2 w x₁ x₂ * F₂ x₁ x₂ + w x₁ x₂ * partialX2 F₂ x₁ x₂ :=
      (hasDerivAt_partialX2 hwF₂_cd one_ne_zero x₁ x₂).unique
        (((hasDerivAt_partialX2 hw_cd (by norm_num) x₁ x₂).mul
          (hasDerivAt_partialX2 hF₂_cd one_ne_zero x₁ x₂)))
    rw [hd1, hd2]
    dsimp only [F₁, F₂]
    linear_combination -w x₁ x₂ * hdiv_w x₁ hx₁ x₂
  have hint_G₂_zero : ∀ x₁ : ℝ, ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), G₂ x₁ x₂ = 0 := by
    intro x₁
    have hd : ∀ s ∈ uIcc (-1 / 2 : ℝ) (1 / 2),
        HasDerivAt (fun t ↦ w x₁ t * F₂ x₁ t) (G₂ x₁ s) s :=
      fun s _ ↦ hasDerivAt_partialX2 hwF₂_cd one_ne_zero x₁ s
    have hint : IntervalIntegrable (fun t ↦ G₂ x₁ t) volume (-1 / 2) (1 / 2) :=
      (hG₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable (-1 / 2) (1 / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    have hw_p : w x₁ (1 / 2) = w x₁ (-1 / 2) := by
      have h12 : (1 / 2 : ℝ) = -1 / 2 + 1 := by ring
      rw [h12]
      dsimp only [w]
      rw [hper2_₁, hper2_₂]
    have hdw_p : partialX2 w x₁ (1 / 2) = partialX2 w x₁ (-1 / 2) := by
      have hper_fn : Periodic (fun t ↦ w x₁ t) 1 := fun t ↦ by
        dsimp only [w]; rw [hper2_₁, hper2_₂]
      have hd_shift :
          HasDerivAt (fun t ↦ w x₁ (t + 1)) (partialX2 w x₁ (-1 / 2 + 1)) (-1 / 2) :=
        (hasDerivAt_partialX2 hw_cd (by norm_num) x₁ (-1 / 2 + 1)).comp_add_const (-1 / 2) 1
      have hfn_eq : (fun t ↦ w x₁ (t + 1)) = fun t ↦ w x₁ t := funext hper_fn
      rw [hfn_eq] at hd_shift
      have h12 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
      rw [h12] at hd_shift
      exact hd_shift.unique (hasDerivAt_partialX2 hw_cd (by norm_num) x₁ (-1 / 2))
    have ha_p : a x₁ (1 / 2) = a x₁ (-1 / 2) := by
      have h12 : (1 / 2 : ℝ) = -1 / 2 + 1 := by ring
      rw [h12, ha_per2]
    dsimp only [F₂]
    rw [hw_p, ha_p, hdw_p, sub_self]
  have hint_G₁_zero : ∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), G₁ x₁ x₂ = 0 := by
    have hswap : (∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), G₁ x₁ x₂) =
        ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), ∫ x₁ in (-δ / 2)..(δ / 2), G₁ x₁ x₂ := by
      refine MeasureTheory.intervalIntegral_intervalIntegral_swap ?_
      exact (hG₁_cont.continuousOn.integrableOn_compact
        (isCompact_uIcc.prod isCompact_uIcc)).mono_set
        (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
    rw [hswap]
    have hinner : ∀ x₂ : ℝ, ∫ x₁ in (-δ / 2)..(δ / 2), G₁ x₁ x₂ = 0 := by
      intro x₂
      have hd : ∀ s ∈ uIcc (-δ / 2) (δ / 2),
          HasDerivAt (fun t ↦ w t x₂ * F₁ t x₂) (G₁ s x₂) s :=
        fun s _ ↦ hasDerivAt_partialX1 hwF₁_cd one_ne_zero s x₂
      have hint : IntervalIntegrable (fun t ↦ G₁ t x₂) volume (-δ / 2) (δ / 2) :=
        (hG₁_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable (-δ / 2) (δ / 2)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
      have hw_b : w (-δ / 2) x₂ = w (δ / 2) x₂ := by
        dsimp only [w]; rw [hbval₁ x₂, hbval₂ x₂]
      have hF₁_b : F₁ (-δ / 2) x₂ = F₁ (δ / 2) x₂ := by
        dsimp only [F₁]
        rw [hp1_sub (-δ / 2) x₂, hp1_sub (δ / 2) x₂]
        linear_combination hbfl₁ x₂ - hbfl₂ x₂
      rw [hw_b, hF₁_b, sub_self]
    simp [hinner]
  let E_int : ℝ → ℝ → ℝ :=
    fun x₁ x₂ ↦ a x₁ x₂ * (partialX1 w x₁ x₂ ^ 2 + partialX2 w x₁ x₂ ^ 2)
  have hE_cont : Continuous (Function.uncurry E_int) :=
    ha_cd.continuous.mul ((hw1_cd.continuous.pow 2).add (hw2_cd.continuous.pow 2))
  have hE_nonneg : ∀ x₁ x₂, 0 ≤ E_int x₁ x₂ := fun x₁ x₂ ↦
    mul_nonneg (hlam0.le.trans (habounds x₁ x₂).1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hE_tot_zero :
      (∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), E_int x₁ x₂) = 0 := by
    have hcongr : ∀ x₁ ∈ uIcc (-δ / 2) (δ / 2),
        (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), E_int x₁ x₂) =
          ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), G₁ x₁ x₂ := by
      rw [uIcc_of_le (by linarith)]
      intro x₁ hx₁
      have hp := intervalIntegral.integral_congr (μ := volume) (a := (-1 / 2 : ℝ)) (b := 1 / 2)
        (fun x₂ _ ↦ henergy_pt x₁ hx₁ x₂)
      have hi1 : IntervalIntegrable (fun x₂ ↦ G₁ x₁ x₂) volume (-1 / 2) (1 / 2) :=
        (hG₁_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x₂ ↦ G₂ x₁ x₂) volume (-1 / 2) (1 / 2) :=
        (hG₂_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [hp, intervalIntegral.integral_add hi1 hi2, hint_G₂_zero x₁, add_zero]
    rw [intervalIntegral.integral_congr hcongr, hint_G₁_zero]
  have hE_pt_zero : ∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      E_int x₁ x₂ = 0 := by
    intro x₁₀ hx₁₀ x₂₀ hx₂₀
    by_contra hne
    have hpos_pt : 0 < E_int x₁₀ x₂₀ := lt_of_le_of_ne (hE_nonneg x₁₀ x₂₀) (Ne.symm hne)
    let J : ℝ → ℝ := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), E_int x₁ x₂
    have hJ_cont : Continuous J := by
      have hcd0 : ContDiff ℝ (0 : ℕ) (Function.uncurry E_int) := contDiff_zero.mpr hE_cont
      exact contDiff_zero.mp (hcd0.parametric_intervalIntegral)
    have hJ_nonneg : ∀ x₁, 0 ≤ J x₁ := fun x₁ ↦
      intervalIntegral.integral_nonneg (by norm_num) (fun x₂ _ ↦ hE_nonneg x₁ x₂)
    have hJ_pos : 0 < J x₁₀ :=
      intervalIntegral.integral_pos (by norm_num)
        (hE_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        (fun x₂ _ ↦ hE_nonneg x₁₀ x₂) ⟨x₂₀, hx₂₀, hpos_pt⟩
    have htot_pos : 0 < ∫ x₁ in (-δ / 2)..(δ / 2), J x₁ :=
      intervalIntegral.integral_pos (by linarith) hJ_cont.continuousOn
        (fun x₁ _ ↦ hJ_nonneg x₁) ⟨x₁₀, hx₁₀, hJ_pos⟩
    exact absurd hE_tot_zero htot_pos.ne'
  have hgrad_zero : ∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      partialX1 w x₁ x₂ = 0 ∧ partialX2 w x₁ x₂ = 0 := by
    intro x₁ hx₁ x₂ hx₂
    have h0 := hE_pt_zero x₁ hx₁ x₂ hx₂
    have ha_pos : 0 < a x₁ x₂ := hlam0.trans_le (habounds x₁ x₂).1
    have hsum0 : partialX1 w x₁ x₂ ^ 2 + partialX2 w x₁ x₂ ^ 2 = 0 :=
      (mul_eq_zero.mp h0).resolve_left ha_pos.ne'
    have hsq1 : partialX1 w x₁ x₂ ^ 2 = 0 := by
      nlinarith [sq_nonneg (partialX1 w x₁ x₂), sq_nonneg (partialX2 w x₁ x₂)]
    have hsq2 : partialX2 w x₁ x₂ ^ 2 = 0 := by
      nlinarith [sq_nonneg (partialX1 w x₁ x₂), sq_nonneg (partialX2 w x₁ x₂)]
    exact ⟨sq_eq_zero_iff.mp hsq1, sq_eq_zero_iff.mp hsq2⟩
  let c₀ := w (-δ / 2) (-1 / 2)
  have hw_const : ∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂ ∈ Icc (-1 / 2 : ℝ) (1 / 2),
      w x₁ x₂ = c₀ := by
    intro x₁ hx₁ x₂ hx₂
    have hx2_eq : w x₁ x₂ = w x₁ (-1 / 2) := by
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := (-1 / 2 : ℝ)) (b := 1 / 2)
        (f := fun s ↦ w x₁ s) (f' := fun s ↦ partialX2 w x₁ s) (C := 0)
        (fun s _ ↦ (hasDerivAt_partialX2 hw_cd (by norm_num) x₁ s).hasDerivWithinAt)
        (fun s hs ↦ by simp [(hgrad_zero x₁ hx₁ s (Ico_subset_Icc_self hs)).2]) x₂ hx₂
      rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hseg
      exact hseg
    have hx1_eq : w x₁ (-1 / 2) = c₀ := by
      have hseg := norm_image_sub_le_of_norm_deriv_le_segment' (a := -δ / 2) (b := δ / 2)
        (f := fun s ↦ w s (-1 / 2)) (f' := fun s ↦ partialX1 w s (-1 / 2)) (C := 0)
        (fun s _ ↦ (hasDerivAt_partialX1 hw_cd (by norm_num) s (-1 / 2)).hasDerivWithinAt)
        (fun s hs ↦ by
          simp [(hgrad_zero s (Ico_subset_Icc_self hs) (-1 / 2) ⟨le_rfl, by norm_num⟩).1]) x₁ hx₁
      rw [zero_mul, Real.norm_eq_abs, abs_nonpos_iff, sub_eq_zero] at hseg
      exact hseg
    exact hx2_eq.trans hx1_eq
  have hc₀_zero : c₀ = 0 := by
    have hmean_w : (∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), w x₁ x₂) = 0 := by
      have hcongr : ∀ x₁ ∈ uIcc (-δ / 2) (δ / 2),
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), w x₁ x₂) =
            (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ₁ x₁ x₂) -
              ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ₂ x₁ x₂ := fun x₁ _ ↦
        intervalIntegral.integral_sub
          ((hcd₁.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
          ((hcd₂.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      have hcd1_0 : ContDiff ℝ (0 : ℕ) (Function.uncurry φ₁) := contDiff_zero.mpr hcd₁.continuous
      have hcd2_0 : ContDiff ℝ (0 : ℕ) (Function.uncurry φ₂) := contDiff_zero.mpr hcd₂.continuous
      have hi1 : IntervalIntegrable (fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ₁ x₁ x₂)
          volume (-δ / 2) (δ / 2) :=
        (contDiff_zero.mp hcd1_0.parametric_intervalIntegral).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), φ₂ x₁ x₂)
          volume (-δ / 2) (δ / 2) :=
        (contDiff_zero.mp hcd2_0.parametric_intervalIntegral).intervalIntegrable _ _
      rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_sub hi1 hi2,
        hmean₁, hmean₂, sub_zero]
    have hconst_int : (∫ x₁ in (-δ / 2)..(δ / 2), ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), w x₁ x₂) =
        δ * c₀ := by
      have hc1 : ∀ x₁ ∈ uIcc (-δ / 2) (δ / 2),
          (∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), w x₁ x₂) = c₀ := by
        rw [uIcc_of_le (by linarith)]
        intro x₁ hx₁
        have hc2 : ∀ x₂ ∈ uIcc (-1 / 2 : ℝ) (1 / 2), w x₁ x₂ = c₀ := by
          rw [uIcc_of_le (by norm_num)]
          exact fun x₂ hx₂ ↦ hw_const x₁ hx₁ x₂ hx₂
        rw [intervalIntegral.integral_congr hc2, intervalIntegral.integral_const]
        norm_num
      rw [intervalIntegral.integral_congr hc1, intervalIntegral.integral_const, smul_eq_mul]
      ring
    rw [hconst_int] at hmean_w
    exact (mul_eq_zero.mp hmean_w).resolve_left hδ.ne'
  rintro ⟨x₁, x₂⟩ ⟨hx₁, hx₂⟩
  exact sub_eq_zero.mp ((hw_const x₁ hx₁ x₂ hx₂).trans hc₀_zero)

/-- Difference $u_{\delta, j} := \phi_{\delta, j} - \chi_j$ between the tubular and unit-cell
correctors (`two_d_tube_error.tex`, line 62). -/
def tubularCellDiff (φ χ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) : ℝ :=
  φ x₁ x₂ - χ x₁ x₂

theorem tubularCellDiff_def (φ χ : ℝ → ℝ → ℝ) (x₁ x₂ : ℝ) :
    tubularCellDiff φ χ x₁ x₂ = φ x₁ x₂ - χ x₁ x₂ := by rfl

theorem periodic_nat_shift {g : ℝ → ℝ} (hg : Periodic g 1) :
    ∀ (m : ℕ) (x : ℝ), g (x + m) = g x
  | 0, x => by simp
  | m + 1, x => by
      have h1 : x + ((m + 1 : ℕ) : ℝ) = (x + m) + 1 := by push_cast; ring
      rw [h1, hg (x + m), periodic_nat_shift hg m x]

theorem periodic_int_shift {g : ℝ → ℝ} (hg : Periodic g 1) (k : ℤ) (x : ℝ) :
    g (x + k) = g x := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have h1 : x + (((m : ℤ) + 1 : ℤ) : ℝ) = (x + (m : ℤ)) + 1 := by push_cast; ring
    rw [h1, hg, ih]
  | pred m ih =>
    have h1 : x + ((-(m : ℤ) - 1 : ℤ) : ℝ) + 1 = x + (-(m : ℤ) : ℤ) := by push_cast; ring
    have hp := hg (x + ((-(m : ℤ) - 1 : ℤ) : ℝ))
    rw [h1, ih] at hp
    exact hp.symm

private theorem unitCellPeriodicSolution_pde_all {a : ℝ → ℝ → ℝ} {lam Lam : ℝ} {j : Fin 2}
    (ha : IsTubularConductivity a lam Lam) {χ : ℝ → ℝ → ℝ}
    (hχ : IsUnitCellPeriodicSolution a j χ) (x₁ x₂ : ℝ) :
    -divFlux2D a χ x₁ x₂ = partialCoord j a x₁ x₂ := by
  rcases hχ with ⟨⟨_, hχ_cd, _, _, _, _, hχ_pde1⟩, hχ_per1⟩
  have ha_cd := ha.2.2.1
  have ha_per1 := ha.2.2.2.1
  have hχ_p1_per : ∀ s₁ s₂, partialX1 χ (s₁ + 1) s₂ = partialX1 χ s₁ s₂ := by
    intro s₁ s₂
    have hd := (hasDerivAt_partialX1 hχ_cd (by norm_num) (s₁ + 1) s₂).comp_add_const s₁ 1
    have hfn : (fun s ↦ χ (s + 1) s₂) = fun s ↦ χ s s₂ := funext fun s ↦ hχ_per1 s s₂
    rw [hfn] at hd
    exact hd.unique (hasDerivAt_partialX1 hχ_cd (by norm_num) s₁ s₂)
  let k : ℤ := ⌊x₁ + 1 / 2⌋
  let y₁ : ℝ := x₁ - k
  have hy₁_mem : y₁ ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
    have h1 := Int.floor_le (x₁ + 1 / 2)
    have h2 := Int.lt_floor_add_one (x₁ + 1 / 2)
    dsimp only [y₁, k]
    constructor <;> linarith
  have hx_eq : y₁ + k = x₁ := sub_add_cancel x₁ k
  have hp_a : ∀ s₁ s₂, a (s₁ + k) s₂ = a s₁ s₂ :=
    fun s₁ s₂ ↦ periodic_int_shift (g := fun s ↦ a s s₂) (fun s ↦ ha_per1 s s₂) k s₁
  have hp_χ : ∀ s₁ s₂, χ (s₁ + k) s₂ = χ s₁ s₂ :=
    fun s₁ s₂ ↦ periodic_int_shift (g := fun s ↦ χ s s₂) (fun s ↦ hχ_per1 s s₂) k s₁
  have hp_p1χ : ∀ s₁ s₂, partialX1 χ (s₁ + k) s₂ = partialX1 χ s₁ s₂ :=
    fun s₁ s₂ ↦ periodic_int_shift (g := fun s ↦ partialX1 χ s s₂)
      (fun s ↦ hχ_p1_per s s₂) k s₁
  have hp_p2χ : ∀ s₁ s₂, partialX2 χ (s₁ + k) s₂ = partialX2 χ s₁ s₂ := by
    intro s₁ s₂
    simp only [partialX2_def, hp_χ s₁]
  have hdiv_shift : divFlux2D a χ (y₁ + k) x₂ = divFlux2D a χ y₁ x₂ := by
    rw [divFlux2D_def, divFlux2D_def]
    have hF1 : partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 χ s₁ s₂) (y₁ + k) x₂ =
        partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 χ s₁ s₂) y₁ x₂ := by
      have hF1_cd : ContDiff ℝ 1 (Function.uncurry fun s₁ s₂ ↦ a s₁ s₂ * partialX1 χ s₁ s₂) :=
        ha_cd.mul (contDiff_one_uncurry_partialX1 hχ_cd)
      have hd := (hasDerivAt_partialX1 hF1_cd one_ne_zero (y₁ + k) x₂).comp_add_const y₁ k
      have hfn : (fun s ↦ a (s + k) x₂ * partialX1 χ (s + k) x₂) =
          fun s ↦ a s x₂ * partialX1 χ s x₂ := by
        ext s; rw [hp_a, hp_p1χ]
      rw [hfn] at hd
      exact hd.unique (hasDerivAt_partialX1 hF1_cd one_ne_zero y₁ x₂)
    have hF2 : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 χ s₁ s₂) (y₁ + k) x₂ =
        partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 χ s₁ s₂) y₁ x₂ := by
      rw [partialX2_def, partialX2_def]
      simp only [hp_a y₁, hp_p2χ y₁]
    rw [hF1, hF2]
  have hrhs_shift : partialCoord j a (y₁ + k) x₂ = partialCoord j a y₁ x₂ := by
    rw [partialCoord_def, partialCoord_def]
    split_ifs
    · have hd := (hasDerivAt_partialX1 ha_cd one_ne_zero (y₁ + k) x₂).comp_add_const y₁ k
      have hfn : (fun s ↦ a (s + k) x₂) = fun s ↦ a s x₂ := funext fun s ↦ hp_a s x₂
      rw [hfn] at hd
      exact hd.unique (hasDerivAt_partialX1 ha_cd one_ne_zero y₁ x₂)
    · simp only [partialX2_def, hp_a y₁]
  rw [← hx_eq, hdiv_shift, hrhs_shift]
  exact hχ_pde1 y₁ hy₁_mem x₂

/-- When $\delta = n \in \mathbb{N}_+$ is a positive integer, the unit-cell periodic corrector
$\chi_j$ solves the tubular cell problem on $I_n$, so $u_{n, j} \equiv 0$ on $I_n$
(`two_d_tube_error.tex`, line 64). -/
theorem tubularCellDiff_eq_zero_of_nat {a : ℝ → ℝ → ℝ} {lam Lam : ℝ} {j : Fin 2}
    (ha : IsTubularConductivity a lam Lam) {χ φ : ℝ → ℝ → ℝ}
    (hχ : IsUnitCellPeriodicSolution a j χ) {n : ℕ} (hn : 1 ≤ n)
    (hφ : IsTubularCellSolution a (n : ℝ) j φ) :
    ∀ p ∈ tubularDomain (n : ℝ), tubularCellDiff φ χ p.1 p.2 = 0 := by
  have hχ_pde_all := unitCellPeriodicSolution_pde_all ha hχ
  rcases hχ with ⟨⟨_, hχ_cd, hχ_per2, _, _, hχ_mean1, _⟩, hχ_per1⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have ha_per1 := ha.2.2.2.1
  have hχ_p1_per : ∀ x₁ x₂, partialX1 χ (x₁ + 1) x₂ = partialX1 χ x₁ x₂ := by
    intro x₁ x₂
    have hd := (hasDerivAt_partialX1 hχ_cd (by norm_num) (x₁ + 1) x₂).comp_add_const x₁ 1
    have hfn : (fun s ↦ χ (s + 1) x₂) = fun s ↦ χ s x₂ := funext fun s ↦ hχ_per1 s x₂
    rw [hfn] at hd
    exact hd.unique (hasDerivAt_partialX1 hχ_cd (by norm_num) x₁ x₂)
  have hχ_sol_n : IsTubularCellSolution a (n : ℝ) j χ := by
    have hshift_n : -(n : ℝ) / 2 + (n : ℝ) = (n : ℝ) / 2 := by ring
    refine ⟨hn_pos, hχ_cd, hχ_per2, ?_, ?_, ?_, fun x₁ _ x₂ ↦ hχ_pde_all x₁ x₂⟩
    · intro x₂
      rw [← hshift_n]
      exact (periodic_nat_shift (g := fun s ↦ χ s x₂) (fun s ↦ hχ_per1 s x₂) n (-(n : ℝ) / 2)).symm
    · intro x₂
      rw [← hshift_n]
      have ha_n := periodic_nat_shift (g := fun s ↦ a s x₂)
        (fun s ↦ ha_per1 s x₂) n (-(n : ℝ) / 2)
      have hχ_n := periodic_nat_shift (g := fun s ↦ partialX1 χ s x₂)
        (fun s ↦ hχ_p1_per s x₂) n (-(n : ℝ) / 2)
      rw [ha_n, hχ_n]
    · let J : ℝ → ℝ := fun x₁ ↦ ∫ x₂ in (-1 / 2 : ℝ)..(1 / 2), χ x₁ x₂
      have hJ_cont : Continuous J := by
        have hcd0 : ContDiff ℝ (0 : ℕ) (Function.uncurry χ) := contDiff_zero.mpr hχ_cd.continuous
        exact contDiff_zero.mp hcd0.parametric_intervalIntegral
      have hJ_per : Periodic J 1 := fun x₁ ↦ by
        dsimp only [J]; simp_rw [hχ_per1 x₁]
      have hJ_01 : ∫ x₁ in (0 : ℝ)..1, J x₁ = 0 := by
        have hp := hJ_per.intervalIntegral_add_eq (-1 / 2) 0
        have h1 : (-1 / 2 : ℝ) + 1 = 1 / 2 := by ring
        rw [h1, zero_add] at hp
        exact hp.symm.trans hχ_mean1
      have hJ_0n : ∀ m : ℕ, ∫ x₁ in (0 : ℝ)..(m : ℝ), J x₁ = 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hJ_cont.intervalIntegrable 0 m) (hJ_cont.intervalIntegrable m ((m + 1 : ℕ) : ℝ)), ih,
            zero_add]
          have hp := hJ_per.intervalIntegral_add_eq m 0
          have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
          rw [zero_add] at hp
          rw [hm1]
          exact hp.trans hJ_01
      have hJ_per_n : Periodic J (n : ℝ) := by simpa using hJ_per.nat_mul n
      have hp_n := hJ_per_n.intervalIntegral_add_eq (-(n : ℝ) / 2) 0
      rw [hshift_n, zero_add] at hp_n
      exact hp_n.trans (hJ_0n n)
  intro p hp
  rw [tubularCellDiff_def]
  exact sub_eq_zero.mpr (tubularCellSolution_unique ha hφ hχ_sol_n p hp)

/-- Elliptic boundary value problem `\eqref{eq:u_j_eqn_full}` satisfied by the difference
$u_{\delta, j} = \phi_{\delta, j} - \chi_j$ on $I_\delta$ (`two_d_tube_error.tex`, lines 68--73). -/
def IsTubularDiffSolution (a : ℝ → ℝ → ℝ) (δ : ℝ) (g h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) : Prop :=
  0 < δ ∧
    ContDiff ℝ 2 (Function.uncurry u) ∧
    (∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂) ∧
    (∀ x₂, u (-δ / 2) x₂ = g x₂) ∧
    (∀ x₂, u (δ / 2) x₂ = h x₂) ∧
    (∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂, -divFlux2D a u x₁ x₂ = 0)

theorem isTubularDiffSolution_def (a : ℝ → ℝ → ℝ) (δ : ℝ) (g h : ℝ → ℝ) (u : ℝ → ℝ → ℝ) :
    IsTubularDiffSolution a δ g h u ↔
      0 < δ ∧
        ContDiff ℝ 2 (Function.uncurry u) ∧
        (∀ x₁ x₂, u x₁ (x₂ + 1) = u x₁ x₂) ∧
        (∀ x₂, u (-δ / 2) x₂ = g x₂) ∧
        (∀ x₂, u (δ / 2) x₂ = h x₂) ∧
        (∀ x₁ ∈ Icc (-δ / 2) (δ / 2), ∀ x₂, -divFlux2D a u x₁ x₂ = 0) := by rfl

/-- The difference $u_{\delta, j} = \phi_{\delta, j} - \chi_j$ solves `\eqref{eq:u_j_eqn_full}`
on $I_\delta$ with boundary traces $g_{\delta, j}(x_2) = u_{\delta, j}(-\delta/2, x_2)$ and
$h_{\delta, j}(x_2) = u_{\delta, j}(\delta/2, x_2)$ (`two_d_tube_error.tex`, lines 67--75). -/
theorem tubularCellDiff_solves_bvp {a : ℝ → ℝ → ℝ} {lam Lam δ : ℝ} {j : Fin 2}
    (ha : IsTubularConductivity a lam Lam) {χ φ : ℝ → ℝ → ℝ}
    (hχ : IsUnitCellPeriodicSolution a j χ) (hφ : IsTubularCellSolution a δ j φ) :
    let u := tubularCellDiff φ χ
    IsTubularDiffSolution a δ (fun x₂ ↦ u (-δ / 2) x₂) (fun x₂ ↦ u (δ / 2) x₂) u := by
  intro u
  have hχ_pde_all := unitCellPeriodicSolution_pde_all ha hχ
  rcases hχ with ⟨⟨_, hχ_cd, hχ_per2, _, _, _, _⟩, _⟩
  rcases hφ with ⟨hδ, hφ_cd, hφ_per2, _, _, _, hφ_pde⟩
  have ha_cd := ha.2.2.1
  refine ⟨hδ, hφ_cd.sub hχ_cd, fun x₁ x₂ ↦ ?_, fun _ ↦ rfl, fun _ ↦ rfl, fun x₁ hx₁ x₂ ↦ ?_⟩
  · dsimp only [u]; rw [tubularCellDiff_def, tubularCellDiff_def, hφ_per2, hχ_per2]
  · have hp1_sub : ∀ s₁ s₂, partialX1 u s₁ s₂ = partialX1 φ s₁ s₂ - partialX1 χ s₁ s₂ :=
      fun s₁ s₂ ↦ ((hasDerivAt_partialX1 hφ_cd (by norm_num) s₁ s₂).sub
        (hasDerivAt_partialX1 hχ_cd (by norm_num) s₁ s₂)).deriv
    have hp2_sub : ∀ s₁ s₂, partialX2 u s₁ s₂ = partialX2 φ s₁ s₂ - partialX2 χ s₁ s₂ :=
      fun s₁ s₂ ↦ ((hasDerivAt_partialX2 hφ_cd (by norm_num) s₁ s₂).sub
        (hasDerivAt_partialX2 hχ_cd (by norm_num) s₁ s₂)).deriv
    have hF1 : partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 u s₁ s₂) x₁ x₂ =
        partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ s₁ s₂) x₁ x₂ -
          partialX1 (fun s₁ s₂ ↦ a s₁ s₂ * partialX1 χ s₁ s₂) x₁ x₂ := by
      have hd1 := hasDerivAt_partialX1 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX1 φ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX1 hφ_cd)) one_ne_zero x₁ x₂
      have hd2 := hasDerivAt_partialX1 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX1 χ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX1 hχ_cd)) one_ne_zero x₁ x₂
      have hfn : (fun s ↦ a s x₂ * partialX1 u s x₂) =
          fun s ↦ a s x₂ * partialX1 φ s x₂ - a s x₂ * partialX1 χ s x₂ := by
        ext s; rw [hp1_sub]; ring
      exact ((hd1.sub hd2).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun hfn))).deriv
    have hF2 : partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 u s₁ s₂) x₁ x₂ =
        partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ s₁ s₂) x₁ x₂ -
          partialX2 (fun s₁ s₂ ↦ a s₁ s₂ * partialX2 χ s₁ s₂) x₁ x₂ := by
      have hd1 := hasDerivAt_partialX2 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX2 φ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX2 hφ_cd)) one_ne_zero x₁ x₂
      have hd2 := hasDerivAt_partialX2 (f := fun s₁ s₂ ↦ a s₁ s₂ * partialX2 χ s₁ s₂)
        (ha_cd.mul (contDiff_one_uncurry_partialX2 hχ_cd)) one_ne_zero x₁ x₂
      have hfn : (fun s ↦ a x₁ s * partialX2 u x₁ s) =
          fun s ↦ a x₁ s * partialX2 φ x₁ s - a x₁ s * partialX2 χ x₁ s := by
        ext s; rw [hp2_sub]; ring
      exact ((hd1.sub hd2).congr_of_eventuallyEq
        (Eventually.of_forall (congrFun hfn))).deriv
    have eq1 := hφ_pde x₁ hx₁ x₂
    have eq2 := hχ_pde_all x₁ x₂
    rw [divFlux2D_def] at eq1 eq2 ⊢
    rw [hF1, hF2]
    linarith

end Papers.arxiv_2308_07563

end
