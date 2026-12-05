module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Lustri, Ines Aniceto, Daniel
   J. VandenHeuvel, Scott W. McCue, "Locating complex singularities of Burgers' equation using
   exponential asymptotics and transseries", arXiv:2307.10508, https://arxiv.org/abs/2307.10508,
   DOI: https://doi.org/10.1098/rspa.2023.0516. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Riccati
public import PaperLib.Analysis.PDE.ViscousBurgers

import Mathlib.Analysis.Complex.Convex

/-!
# Small-Time Formulation and Inner Riccati Reduction for Burgers' Equation (`arXiv:2307.10508`)

This module formalizes the small-time asymptotic formulation and inner similarity reduction of
Burgers' equation $\partial_t u + u \partial_x u = \mu \partial_{xx} u$ from Sections 2.1–2.2
and the Riccati first integral from Section 4.1 of Lustri, Aniceto, VandenHeuvel, and McCue,
*Locating complex singularities of Burgers' equation using exponential asymptotics and transseries*
(`arXiv:2307.10508`).

## Main declarations

* `Papers.arxiv_2307_10508.burgersResidualℂ`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_def`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_const`,
  `Papers.arxiv_2307_10508.IsClassicalBurgersℂOn`,
  `Papers.arxiv_2307_10508.isClassicalBurgersℂOn_def`,
  `Papers.arxiv_2307_10508.burgersIC`:
  complexified viscous Burgers PDE residual, classical solution predicate on
  $\Omega \times I \subseteq \mathbb{C} \times \mathbb{R}$, real-axis compatibility with
  `TauCeti.PDE.viscousBurgersResidual` and `TauCeti.PDE.IsClassicalViscousBurgersOn`, and the
  rational initial condition $u(x, 0) = (1 + x^2)^{-1}$ with its simple-pole residues at
  $x = \pm \mathrm{i}$.
* `Papers.arxiv_2307_10508.outerCoeff0`, `Papers.arxiv_2307_10508.outerCoeff1`,
  `Papers.arxiv_2307_10508.outerCoeff2`, `Papers.arxiv_2307_10508.uApprox2`: three-term
  small-time outer expansion $u_0(x) + t u_1(x) + t^2 u_2(x)$, exact PDE recursion equations on
  $\{x \in \mathbb{C} \mid 1 + x^2 \neq 0\}$, $\mathcal{O}(t^2)$ residual bound as $t \to 0$,
  and singular limits as $x \to \mathrm{i}$ and $x \to -\mathrm{i}$.
* `Papers.arxiv_2307_10508.innerXi`, `Papers.arxiv_2307_10508.outerFromInner`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_outerFromInner_eq`: inner similarity coordinates
  $\xi = (x - \mathrm{i})/\sqrt{t}$ and $u = \bar{U}(\xi, t)/\sqrt{t}$, and the exact
  transformed PDE identity.
* `Papers.arxiv_2307_10508.IsInnerODESolOn`,
  `Papers.arxiv_2307_10508.IsInnerRiccatiSolOn`,
  `Papers.arxiv_2307_10508.isInnerODESolOn_of_isInnerRiccatiSolOn`,
  `Papers.arxiv_2307_10508.isInnerRiccatiSolOn_of_isInnerODESolOn`: second-order inner
  similarity ODE, scalar Riccati first integral via `ODE.IsRiccatiSolOn`, bidirectional
  equivalence on open preconnected domains containing a negative imaginary ray under the far-field
  condition, three-term matching `Papers.arxiv_2307_10508.innerMatching3` as $t \to 0^+$, and
  concrete witnesses.

## Source correspondence

- ,  (Sections 1 & 2.1):
  `Papers.arxiv_2307_10508.burgersResidualℂ`,
  `Papers.arxiv_2307_10508.IsClassicalBurgersℂOn`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_ofReal_eq_viscousBurgersResidual`,
  `Papers.arxiv_2307_10508.isClassicalViscousBurgersOn_of_isClassicalBurgersℂOn`,
  `Papers.arxiv_2307_10508.burgersIC`,
  `Papers.arxiv_2307_10508.tendsto_sub_I_mul_burgersIC`,
  `Papers.arxiv_2307_10508.tendsto_add_I_mul_burgersIC`.
- ,  (Section 2.1, lines 189–206):
  `Papers.arxiv_2307_10508.outerCoeff0`, `Papers.arxiv_2307_10508.outerCoeff1`,
  `Papers.arxiv_2307_10508.outerCoeff2`, `Papers.arxiv_2307_10508.uApprox2`,
  `Papers.arxiv_2307_10508.outerCoeff1_eq`,
  `Papers.arxiv_2307_10508.two_mul_outerCoeff2_eq`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_uApprox2_eq`,
  `Papers.arxiv_2307_10508.isBigO_burgersResidualℂ_uApprox2`,
  `Papers.arxiv_2307_10508.tendsto_sub_I_mul_outerCoeff0`,
  `Papers.arxiv_2307_10508.tendsto_sub_I_pow_three_mul_outerCoeff1`,
  `Papers.arxiv_2307_10508.tendsto_sub_I_pow_five_mul_outerCoeff2`,
  `Papers.arxiv_2307_10508.tendsto_add_I_mul_outerCoeff0`,
  `Papers.arxiv_2307_10508.tendsto_add_I_pow_three_mul_outerCoeff1`,
  `Papers.arxiv_2307_10508.tendsto_add_I_pow_five_mul_outerCoeff2`.
- ,  (Section 2.2, lines 213–219):
  `Papers.arxiv_2307_10508.innerXi`, `Papers.arxiv_2307_10508.outerFromInner`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_outerFromInner_eq`,
  `Papers.arxiv_2307_10508.burgersResidualℂ_outerFromInner_eq_zero_iff`.
- , , ,
  (Sections 1, 2.2, & 4.1, lines 130–136, 220–225, 428–432):
  `Papers.arxiv_2307_10508.IsInnerODESolOn`,
  `Papers.arxiv_2307_10508.IsInnerRiccatiSolOn`,
  `Papers.arxiv_2307_10508.isInnerODESolOn_of_isInnerRiccatiSolOn`,
  `Papers.arxiv_2307_10508.isInnerRiccatiSolOn_of_isInnerODESolOn`,
  `Papers.arxiv_2307_10508.innerMatching3`,
  `Papers.arxiv_2307_10508.tendsto_sqrt_mul_uApprox2_nhdsGT`,
  `Papers.arxiv_2307_10508.tendsto_mul_innerMatching3_atTop`.

## Formalization Notes

Two typographical discrepancies in `main.tex` are noted and repaired:

1. **Equation `(9)` (, line 203)**: the leading singular coefficient of
   $u_2(x)$ as $x \to \mathrm{i}$ is printed as $1/4 - 5\mu/2 - 6\mathrm{i}\mu^2$, omitting the
   factor $\mathrm{i}$ on the first term; direct evaluation of $(x - \mathrm{i})^5 u_2(x)$ at
   $x = \mathrm{i}$ gives $\mathrm{i}/4 - 5\mu/2 - 6\mathrm{i}\mu^2$ (matching
    on line 222). See
   `Papers.arxiv_2307_10508.not_tendsto_sub_I_pow_five_mul_outerCoeff2_source_literal` and
   `Papers.arxiv_2307_10508.tendsto_sub_I_pow_five_mul_outerCoeff2`.
2. **Equation `(11)` (, line 218)**: the nonlinear advection term is printed
   as $U\,\partial_\xi\bar{U}$ rather than $\bar{U}\,\partial_\xi\bar{U}$; the exact change of
   variables $u = \bar{U}(\xi, t)/\sqrt{t}$ produces $\bar{U}\,\partial_\xi\bar{U}$
   (`Papers.arxiv_2307_10508.burgersResidualℂ_outerFromInner_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10508

open Filter Set Topology
open scoped Asymptotics

private lemma sq_add_one_eq_sub_mul_add (x : ℂ) :
    1 + x ^ 2 = (x - Complex.I) * (x + Complex.I) := by
  calc
    1 + x ^ 2 = x ^ 2 - (-1) := by ring
    _ = x ^ 2 - Complex.I ^ 2 := by rw [Complex.I_sq]
    _ = (x - Complex.I) * (x + Complex.I) := by ring

private lemma I_pow_three : Complex.I ^ 3 = -Complex.I := by
  rw [pow_succ, Complex.I_sq]; ring

private lemma I_pow_four : Complex.I ^ 4 = 1 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num

private lemma I_pow_five : Complex.I ^ 5 = Complex.I := by
  rw [pow_succ, I_pow_four]; ring

private lemma I_pow_six : Complex.I ^ 6 = -1 := by
  rw [pow_succ, I_pow_five, Complex.I_mul_I]

/-! ### 1. Complex Burgers PDE, real-axis compatibility, and initial condition -/

section BurgersPDE

/-- Pointwise residual $\partial_t u(x, t) + u(x, t)\,\partial_x u(x, t) -
\mu\,\partial_{xx} u(x, t)$ of the complexified viscous Burgers equation. -/
def burgersResidualℂ (μ : ℂ) (u : ℂ → ℝ → ℂ) (x : ℂ) (t : ℝ) : ℂ :=
  deriv (fun s : ℝ ↦ u x s) t + u x t * deriv (fun y : ℂ ↦ u y t) x -
    μ * deriv (deriv (fun y : ℂ ↦ u y t)) x

/-- Explicit defining formula for `Papers.arxiv_2307_10508.burgersResidualℂ`. -/
theorem burgersResidualℂ_def (μ : ℂ) (u : ℂ → ℝ → ℂ) :
    burgersResidualℂ μ u = fun x t ↦
      deriv (fun s : ℝ ↦ u x s) t + u x t * deriv (fun y : ℂ ↦ u y t) x -
        μ * deriv (deriv (fun y : ℂ ↦ u y t)) x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.burgersResidualℂ`. -/
@[simp, grind =]
theorem burgersResidualℂ_apply (μ : ℂ) (u : ℂ → ℝ → ℂ) (x : ℂ) (t : ℝ) :
    burgersResidualℂ μ u x t =
      deriv (fun s : ℝ ↦ u x s) t + u x t * deriv (fun y : ℂ ↦ u y t) x -
        μ * deriv (deriv (fun y : ℂ ↦ u y t)) x := by rfl

/-- Every constant space-time function has vanishing complex Burgers residual. -/
theorem burgersResidualℂ_const (μ c x : ℂ) (t : ℝ) :
    burgersResidualℂ μ (fun _ _ ↦ c) x t = 0 := by simp

/-- The complex Burgers residual vanishes at $(x, t)$ if and only if
$\partial_t u + u\,\partial_x u = \mu\,\partial_{xx} u$. -/
@[grind =]
theorem burgersResidualℂ_eq_zero_iff (μ : ℂ) (u : ℂ → ℝ → ℂ) (x : ℂ) (t : ℝ) :
    burgersResidualℂ μ u x t = 0 ↔
      deriv (fun s : ℝ ↦ u x s) t + u x t * deriv (fun y : ℂ ↦ u y t) x =
        μ * deriv (deriv (fun y : ℂ ↦ u y t)) x := by
  rw [burgersResidualℂ_apply, sub_eq_zero]

/-- A space-time function $u : \mathbb{C} \to \mathbb{R} \to \mathbb{C}$ is a classical solution
of the complexified viscous Burgers equation on $\Omega \times I$ if $y \mapsto u(y, t)$ and
$y \mapsto \partial_y u(y, t)$ are complex-differentiable and $s \mapsto u(x, s)$ is
real-differentiable at every $(x, t) \in \Omega \times I$, and the residual vanishes there. -/
def IsClassicalBurgersℂOn (μ : ℂ) (u : ℂ → ℝ → ℂ) (Ω : Set ℂ) (I : Set ℝ) : Prop :=
  ∀ x ∈ Ω, ∀ t ∈ I,
    DifferentiableAt ℂ (fun y ↦ u y t) x ∧
      DifferentiableAt ℂ (deriv (fun y ↦ u y t)) x ∧
      DifferentiableAt ℝ (fun s ↦ u x s) t ∧
      burgersResidualℂ μ u x t = 0

/-- Explicit defining formula for `Papers.arxiv_2307_10508.IsClassicalBurgersℂOn`. -/
theorem isClassicalBurgersℂOn_def (μ : ℂ) (u : ℂ → ℝ → ℂ) (Ω : Set ℂ) (I : Set ℝ) :
    IsClassicalBurgersℂOn μ u Ω I =
      (∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℂ (fun y ↦ u y t) x ∧
          DifferentiableAt ℂ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          burgersResidualℂ μ u x t = 0) := by rfl

/-- Characterization of `Papers.arxiv_2307_10508.IsClassicalBurgersℂOn`. -/
@[grind =]
theorem isClassicalBurgersℂOn_iff {μ : ℂ} {u : ℂ → ℝ → ℂ} {Ω : Set ℂ} {I : Set ℝ} :
    IsClassicalBurgersℂOn μ u Ω I ↔
      ∀ x ∈ Ω, ∀ t ∈ I,
        DifferentiableAt ℂ (fun y ↦ u y t) x ∧
          DifferentiableAt ℂ (deriv (fun y ↦ u y t)) x ∧
          DifferentiableAt ℝ (fun s ↦ u x s) t ∧
          burgersResidualℂ μ u x t = 0 := by rfl

/-- Space-time monotonicity of `Papers.arxiv_2307_10508.IsClassicalBurgersℂOn`. -/
theorem IsClassicalBurgersℂOn.mono {μ : ℂ} {u : ℂ → ℝ → ℂ} {Ω₁ Ω₂ : Set ℂ} {I₁ I₂ : Set ℝ}
    (hu : IsClassicalBurgersℂOn μ u Ω₂ I₂) (hΩ : Ω₁ ⊆ Ω₂) (hI : I₁ ⊆ I₂) :
    IsClassicalBurgersℂOn μ u Ω₁ I₁ :=
  fun x hx t ht ↦ hu x (hΩ hx) t (hI ht)

/-- Every constant function is a classical solution of the complex Burgers equation. -/
theorem isClassicalBurgersℂOn_const (μ c : ℂ) (Ω : Set ℂ) (J : Set ℝ) :
    IsClassicalBurgersℂOn μ (fun _ _ ↦ c) Ω J := by
  refine fun _ _ _ _ ↦ ⟨differentiableAt_const c, ?_, differentiableAt_const c, by simp⟩
  have h0 : deriv (fun _ : ℂ ↦ c) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ c
  rw [h0]
  exact differentiableAt_const 0

/-- Negative witness: the spatial coordinate profile $u(x, t) = x$ is not a classical complex
Burgers solution on any domain $\Omega \times J$ where $\Omega$ contains a nonzero point and $J$
is nonempty. -/
theorem not_isClassicalBurgersℂOn_id_space {μ : ℂ} {Ω : Set ℂ} {J : Set ℝ}
    {x₀ : ℂ} {t₀ : ℝ} (hx₀ : x₀ ∈ Ω) (hx₀_ne : x₀ ≠ 0) (ht₀ : t₀ ∈ J) :
    ¬ IsClassicalBurgersℂOn μ (fun x _ ↦ x) Ω J := by
  intro h
  have hres := (h x₀ hx₀ t₀ ht₀).2.2.2
  rw [burgersResidualℂ_apply, deriv_id''] at hres
  simp only [deriv_const, mul_zero, sub_zero, zero_add, mul_one] at hres
  exact hx₀_ne hres

private lemma deriv_ofReal_eq_of_differentiableAt {f : ℂ → ℂ} {g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableAt ℂ f (x : ℂ))
    (heq : ∀ᶠ y : ℝ in 𝓝 x, f (y : ℂ) = (g y : ℂ)) :
    DifferentiableAt ℝ g x ∧ deriv f (x : ℂ) = ((deriv g x : ℝ) : ℂ) := by
  have hd_re : HasDerivAt g (deriv f (x : ℂ)).re x := by
    refine hf.hasDerivAt.real_of_complex.congr_of_eventuallyEq ?_
    filter_upwards [heq] with y hy
    simp [hy]
  have hd_c : HasDerivAt (fun y : ℝ ↦ (g y : ℂ)) (deriv f (x : ℂ)) x :=
    hf.hasDerivAt.comp_ofReal.congr_of_eventuallyEq (heq.mono fun _ h ↦ h.symm)
  have huniq : deriv f (x : ℂ) = ((deriv f (x : ℂ)).re : ℂ) :=
    hd_c.unique hd_re.ofReal_comp
  exact ⟨hd_re.differentiableAt, by rw [hd_re.deriv]; exact huniq⟩

private lemma deriv_ofReal_time_eq {uℂ : ℂ → ℝ → ℂ} {uℝ : ℝ → ℝ → ℝ} {x t : ℝ}
    (heq : ∀ᶠ s : ℝ in 𝓝 t, uℂ (x : ℂ) s = (uℝ x s : ℂ)) :
    (DifferentiableAt ℝ (fun s : ℝ ↦ uℂ (x : ℂ) s) t ↔
      DifferentiableAt ℝ (fun s : ℝ ↦ uℝ x s) t) ∧
      deriv (fun s : ℝ ↦ uℂ (x : ℂ) s) t = ((deriv (fun s : ℝ ↦ uℝ x s) t : ℝ) : ℂ) := by
  have hiff : DifferentiableAt ℝ (fun s : ℝ ↦ uℂ (x : ℂ) s) t ↔
      DifferentiableAt ℝ (fun s : ℝ ↦ uℝ x s) t := by
    constructor
    · intro h
      refine (Complex.reCLM.differentiableAt.comp t h).congr_of_eventuallyEq ?_
      filter_upwards [heq] with s hs; simp [hs]
    · intro h
      exact (h.hasDerivAt.ofReal_comp.congr_of_eventuallyEq heq).differentiableAt
  refine ⟨hiff, ?_⟩
  by_cases hdt : DifferentiableAt ℝ (fun s : ℝ ↦ uℝ x s) t
  · have hd := (hdt.hasDerivAt.ofReal_comp.congr_of_eventuallyEq heq).deriv
    simpa using hd
  · have hdt' : ¬ DifferentiableAt ℝ (fun s : ℝ ↦ uℂ (x : ℂ) s) t := by rwa [hiff]
    rw [deriv_zero_of_not_differentiableAt hdt, deriv_zero_of_not_differentiableAt hdt',
      Complex.ofReal_zero]

/-- **Real-axis residual bridge**: when a complex field $u_{\mathbb{C}}$ agrees with a real field
$u_{\mathbb{R}}$ on real space-time near $(x, t)$ and is twice complex-differentiable in $x$
there, its complex Burgers residual with $\mu = \nu$ equals the real
`TauCeti.PDE.viscousBurgersResidual` embedded into $\mathbb{C}$. -/
theorem burgersResidualℂ_ofReal_eq_viscousBurgersResidual (ν : ℝ)
    (uℂ : ℂ → ℝ → ℂ) (uℝ : ℝ → ℝ → ℝ) (x t : ℝ)
    (heq_t : ∀ᶠ s : ℝ in 𝓝 t, uℂ (x : ℂ) s = (uℝ x s : ℂ))
    (heq_x : ∀ᶠ y : ℝ in 𝓝 x, uℂ (y : ℂ) t = (uℝ y t : ℂ))
    (hdiff_x : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ (fun z ↦ uℂ z t) (y : ℂ))
    (hdiff_xx : DifferentiableAt ℂ (deriv (fun z ↦ uℂ z t)) (x : ℂ)) :
    burgersResidualℂ (ν : ℂ) uℂ (x : ℂ) t =
      (TauCeti.PDE.viscousBurgersResidual ν uℝ x t : ℂ) := by
  have h1 := deriv_ofReal_eq_of_differentiableAt hdiff_x.self_of_nhds heq_x
  have heq_dx : ∀ᶠ y : ℝ in 𝓝 x,
      deriv (fun z ↦ uℂ z t) (y : ℂ) = ((deriv (fun z ↦ uℝ z t) y : ℝ) : ℂ) := by
    filter_upwards [hdiff_x, Eventually.eventually_nhds heq_x] with y hy_diff hy_eq
    exact (deriv_ofReal_eq_of_differentiableAt hy_diff hy_eq).2
  have h2 := deriv_ofReal_eq_of_differentiableAt hdiff_xx heq_dx
  have ht := (deriv_ofReal_time_eq heq_t).2
  have hpt : uℂ (x : ℂ) t = (uℝ x t : ℂ) := heq_x.self_of_nhds
  rw [burgersResidualℂ_apply, TauCeti.PDE.viscousBurgersResidual_apply, ht, h1.2, h2.2, hpt]
  push_cast
  ring

/-- **Real-axis classical solution bridge**: any classical solution $u_{\mathbb{C}}$ of the
complexified Burgers equation on an open domain $\Omega \times J$ with real viscosity $\nu > 0$
whose restriction to an open real spatial set $\Omega_{\mathbb{R}} \subseteq \Omega \cap \mathbb{R}$
is real-valued induces a `TauCeti.PDE.IsClassicalViscousBurgersOn` solution on
$\Omega_{\mathbb{R}} \times J$. -/
theorem isClassicalViscousBurgersOn_of_isClassicalBurgersℂOn {ν : ℝ} {uℂ : ℂ → ℝ → ℂ}
    {uℝ : ℝ → ℝ → ℝ} {Ω : Set ℂ} {Ωℝ J : Set ℝ}
    (hν : 0 < ν) (hΩ : IsOpen Ω) (hΩℝ : IsOpen Ωℝ) (hJ : IsOpen J)
    (hsub : ∀ x ∈ Ωℝ, (x : ℂ) ∈ Ω)
    (heq : ∀ x ∈ Ωℝ, ∀ t ∈ J, uℂ (x : ℂ) t = (uℝ x t : ℂ))
    (hu : IsClassicalBurgersℂOn (ν : ℂ) uℂ Ω J) :
    TauCeti.PDE.IsClassicalViscousBurgersOn ν uℝ Ωℝ J := by
  refine ⟨hν, fun x hx t ht ↦ ?_⟩
  have heq_t : ∀ᶠ s : ℝ in 𝓝 t, uℂ (x : ℂ) s = (uℝ x s : ℂ) :=
    Filter.mem_of_superset (hJ.mem_nhds ht) fun s hs ↦ heq x hx s hs
  have heq_x : ∀ᶠ y : ℝ in 𝓝 x, uℂ (y : ℂ) t = (uℝ y t : ℂ) :=
    Filter.mem_of_superset (hΩℝ.mem_nhds hx) fun y hy ↦ heq y hy t ht
  have hdiff_x : ∀ᶠ y : ℝ in 𝓝 x, DifferentiableAt ℂ (fun z ↦ uℂ z t) (y : ℂ) := by
    have hnhds : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ Ω :=
      Complex.continuous_ofReal.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hsub x hx))
    filter_upwards [hnhds] with y hy
    exact (hu (y : ℂ) hy t ht).1
  have hu_pt := hu (x : ℂ) (hsub x hx) t ht
  have h1 := deriv_ofReal_eq_of_differentiableAt hu_pt.1 heq_x
  have heq_dx : ∀ᶠ y : ℝ in 𝓝 x,
      deriv (fun z ↦ uℂ z t) (y : ℂ) = ((deriv (fun z ↦ uℝ z t) y : ℝ) : ℂ) := by
    filter_upwards [hdiff_x, Eventually.eventually_nhds heq_x] with y hy_diff hy_eq
    exact (deriv_ofReal_eq_of_differentiableAt hy_diff hy_eq).2
  have h2 := deriv_ofReal_eq_of_differentiableAt hu_pt.2.1 heq_dx
  have hdt := (deriv_ofReal_time_eq heq_t).1.mp hu_pt.2.2.1
  have hres_c : (TauCeti.PDE.viscousBurgersResidual ν uℝ x t : ℂ) = 0 := by
    rw [← burgersResidualℂ_ofReal_eq_viscousBurgersResidual ν uℂ uℝ x t heq_t heq_x hdiff_x
      hu_pt.2.1]
    exact hu_pt.2.2.2
  exact ⟨h1.1, h2.1, hdt, Complex.ofReal_eq_zero.mp hres_c⟩

/-- The rational initial condition $u(x, 0) = (1 + x^2)^{-1}$ on $\mathbb{C}$. -/
def burgersIC (x : ℂ) : ℂ := (1 + x ^ 2)⁻¹

/-- Explicit defining formula for `Papers.arxiv_2307_10508.burgersIC`. -/
theorem burgersIC_def : burgersIC = fun x : ℂ ↦ (1 + x ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.burgersIC`. -/
@[simp, grind =]
theorem burgersIC_apply (x : ℂ) : burgersIC x = (1 + x ^ 2)⁻¹ := by rfl

/-- On the real axis, `Papers.arxiv_2307_10508.burgersIC` equals the real function
$(1 + x^2)^{-1}$. -/
theorem burgersIC_ofReal (x : ℝ) : burgersIC (x : ℂ) = (((1 + x ^ 2)⁻¹ : ℝ) : ℂ) := by
  simp [burgersIC_apply]

/-- Simple-pole residue of `Papers.arxiv_2307_10508.burgersIC` at $x = \mathrm{i}$:
$(x - \mathrm{i}) u(x, 0) \to -\mathrm{i}/2$ as $x \to \mathrm{i}$. -/
theorem tendsto_sub_I_mul_burgersIC :
    Tendsto (fun x : ℂ ↦ (x - Complex.I) * burgersIC x) (𝓝[≠] Complex.I)
      (𝓝 (-Complex.I / 2)) := by
  have h2I : Complex.I + Complex.I ≠ 0 := by
    rw [show Complex.I + Complex.I = 2 * Complex.I by ring]
    exact mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hcont : ContinuousAt (fun x : ℂ ↦ (x + Complex.I)⁻¹) Complex.I :=
    (continuousAt_id.add continuousAt_const).inv₀ h2I
  have hval : (Complex.I + Complex.I)⁻¹ = -Complex.I / 2 := by
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; norm_num
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ Complex.I)
  have hsub : x - Complex.I ≠ 0 := sub_ne_zero.mpr hx
  rw [burgersIC_apply, sq_add_one_eq_sub_mul_add]
  field_simp [hsub]

/-- Simple-pole residue of `Papers.arxiv_2307_10508.burgersIC` at $x = -\mathrm{i}$:
$(x + \mathrm{i}) u(x, 0) \to \mathrm{i}/2$ as $x \to -\mathrm{i}$. -/
theorem tendsto_add_I_mul_burgersIC :
    Tendsto (fun x : ℂ ↦ (x + Complex.I) * burgersIC x) (𝓝[≠] (-Complex.I))
      (𝓝 (Complex.I / 2)) := by
  have h2I : -Complex.I - Complex.I ≠ 0 := by
    rw [show -Complex.I - Complex.I = -2 * Complex.I by ring]
    exact mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero
  have hcont : ContinuousAt (fun x : ℂ ↦ (x - Complex.I)⁻¹) (-Complex.I) :=
    (continuousAt_id.sub continuousAt_const).inv₀ h2I
  have hval : (-Complex.I - Complex.I)⁻¹ = Complex.I / 2 := by
    field_simp [Complex.I_ne_zero]
    rw [Complex.I_sq]; norm_num
  rw [← hval]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ -Complex.I)
  have hadd : x + Complex.I ≠ 0 := by intro h0; apply hx; linear_combination h0
  rw [burgersIC_apply, sq_add_one_eq_sub_mul_add]
  field_simp [hadd]

end BurgersPDE

/-! ### 2. Small-time outer expansion and singular behavior at `±i` -/

section OuterExpansion

/-- Zeroth-order coefficient $u_0(x) = 1 / (1 + x^2)$ of the small-time outer expansion. -/
def outerCoeff0 (x : ℂ) : ℂ := 1 / (1 + x ^ 2)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.outerCoeff0`. -/
theorem outerCoeff0_def : outerCoeff0 = fun x : ℂ ↦ 1 / (1 + x ^ 2) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.outerCoeff0`. -/
@[simp, grind =]
theorem outerCoeff0_apply (x : ℂ) : outerCoeff0 x = 1 / (1 + x ^ 2) := by rfl

/-- Identification of `Papers.arxiv_2307_10508.outerCoeff0` with
`Papers.arxiv_2307_10508.burgersIC`. -/
theorem outerCoeff0_eq_burgersIC (x : ℂ) : outerCoeff0 x = burgersIC x := by
  simp [outerCoeff0_apply, burgersIC_apply]

/-- First-order coefficient $u_1(x) = 2(-\mu + x + 3\mu x^2) / (1 + x^2)^3$ of the small-time
outer expansion. -/
def outerCoeff1 (μ x : ℂ) : ℂ :=
  2 * (-μ + x + 3 * μ * x ^ 2) / (1 + x ^ 2) ^ 3

/-- Explicit defining formula for `Papers.arxiv_2307_10508.outerCoeff1`. -/
theorem outerCoeff1_def (μ : ℂ) :
    outerCoeff1 μ = fun x : ℂ ↦ 2 * (-μ + x + 3 * μ * x ^ 2) / (1 + x ^ 2) ^ 3 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.outerCoeff1`. -/
@[simp, grind =]
theorem outerCoeff1_apply (μ x : ℂ) :
    outerCoeff1 μ x = 2 * (-μ + x + 3 * μ * x ^ 2) / (1 + x ^ 2) ^ 3 := by rfl

/-- Second-order coefficient
$u_2(x) = (60\mu^2 x^4 - 32\mu x + 48\mu x^3 - x^2(120\mu^2 - 7) + 12\mu^2 - 1) / (1 + x^2)^5$
of the small-time outer expansion. -/
def outerCoeff2 (μ x : ℂ) : ℂ :=
  (60 * μ ^ 2 * x ^ 4 - 32 * μ * x + 48 * μ * x ^ 3 - x ^ 2 * (120 * μ ^ 2 - 7) +
    12 * μ ^ 2 - 1) / (1 + x ^ 2) ^ 5

/-- Explicit defining formula for `Papers.arxiv_2307_10508.outerCoeff2`. -/
theorem outerCoeff2_def (μ : ℂ) :
    outerCoeff2 μ = fun x : ℂ ↦
      (60 * μ ^ 2 * x ^ 4 - 32 * μ * x + 48 * μ * x ^ 3 - x ^ 2 * (120 * μ ^ 2 - 7) +
        12 * μ ^ 2 - 1) / (1 + x ^ 2) ^ 5 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.outerCoeff2`. -/
@[simp, grind =]
theorem outerCoeff2_apply (μ x : ℂ) :
    outerCoeff2 μ x =
      (60 * μ ^ 2 * x ^ 4 - 32 * μ * x + 48 * μ * x ^ 3 - x ^ 2 * (120 * μ ^ 2 - 7) +
        12 * μ ^ 2 - 1) / (1 + x ^ 2) ^ 5 := by rfl

/-- Three-term small-time outer approximation $u_0(x) + t u_1(x) + t^2 u_2(x)$. -/
def uApprox2 (μ : ℂ) (x : ℂ) (t : ℝ) : ℂ :=
  outerCoeff0 x + (t : ℂ) * outerCoeff1 μ x + (t : ℂ) ^ 2 * outerCoeff2 μ x

/-- Explicit defining formula for `Papers.arxiv_2307_10508.uApprox2`. -/
theorem uApprox2_def (μ : ℂ) :
    uApprox2 μ = fun x (t : ℝ) ↦
      outerCoeff0 x + (t : ℂ) * outerCoeff1 μ x + (t : ℂ) ^ 2 * outerCoeff2 μ x := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.uApprox2`. -/
@[simp, grind =]
theorem uApprox2_apply (μ : ℂ) (x : ℂ) (t : ℝ) :
    uApprox2 μ x t =
      outerCoeff0 x + (t : ℂ) * outerCoeff1 μ x + (t : ℂ) ^ 2 * outerCoeff2 μ x := by rfl

/-- At $t = 0$, the three-term outer approximation agrees with
`Papers.arxiv_2307_10508.burgersIC`. -/
theorem uApprox2_zero (μ x : ℂ) : uApprox2 μ x 0 = burgersIC x := by
  simp [uApprox2_apply, outerCoeff0_apply]

private lemma eventually_one_add_sq_ne_zero {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    ∀ᶠ y : ℂ in 𝓝 x, 1 + y ^ 2 ≠ 0 :=
  ((continuous_const.add (continuous_pow 2)).continuousAt (x := x)).eventually_ne hx

private lemma hasDerivAt_one_add_sq_pow (k : ℕ) (x : ℂ) :
    HasDerivAt (fun y : ℂ ↦ (1 + y ^ 2) ^ k)
      ((k : ℂ) * (1 + x ^ 2) ^ (k - 1) * (2 * x)) x := by
  have h1 : HasDerivAt (fun y : ℂ ↦ 1 + y ^ 2) (2 * x) x := by
    simpa [one_mul] using ((hasDerivAt_pow 2 x).const_add 1).congr_deriv (by ring)
  exact (h1.fun_pow k).congr_deriv (by ring)

/-- First spatial derivative of `Papers.arxiv_2307_10508.outerCoeff0` away from $1 + x^2 = 0$. -/
theorem hasDerivAt_outerCoeff0 {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    HasDerivAt outerCoeff0 (-2 * x / (1 + x ^ 2) ^ 2) x := by
  have heq : outerCoeff0 = fun y : ℂ ↦ (1 : ℂ) / (1 + y ^ 2) ^ 1 := by
    ext y; simp [outerCoeff0_apply]
  rw [heq]
  refine ((hasDerivAt_const x (1 : ℂ)).fun_div (hasDerivAt_one_add_sq_pow 1 x)
    (pow_ne_zero 1 hx)).congr_deriv ?_
  field_simp [hx]; ring

/-- Second spatial derivative of `Papers.arxiv_2307_10508.outerCoeff0` away from $1 + x^2 = 0$. -/
theorem hasDerivAt_deriv_outerCoeff0 {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    HasDerivAt (deriv outerCoeff0) ((6 * x ^ 2 - 2) / (1 + x ^ 2) ^ 3) x := by
  have heq : deriv outerCoeff0 =ᶠ[𝓝 x] fun y : ℂ ↦ -2 * y / (1 + y ^ 2) ^ 2 := by
    filter_upwards [eventually_one_add_sq_ne_zero hx] with y hy
    exact (hasDerivAt_outerCoeff0 hy).deriv
  have hnum : HasDerivAt (fun y : ℂ ↦ -2 * y) (-2) x := by
    simpa using (hasDerivAt_id x).const_mul (-2 : ℂ)
  refine ((hnum.fun_div (hasDerivAt_one_add_sq_pow 2 x) (pow_ne_zero 2 hx)).congr_of_eventuallyEq
    heq).congr_deriv ?_
  field_simp [hx]; ring

/-- First spatial derivative of `Papers.arxiv_2307_10508.outerCoeff1` away from $1 + x^2 = 0$. -/
theorem hasDerivAt_outerCoeff1 (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    HasDerivAt (outerCoeff1 μ)
      ((-24 * μ * x ^ 3 - 10 * x ^ 2 + 24 * μ * x + 2) / (1 + x ^ 2) ^ 4) x := by
  rw [outerCoeff1_def]
  have hnum : HasDerivAt (fun y : ℂ ↦ 2 * (-μ + y + 3 * μ * y ^ 2)) (2 + 12 * μ * x) x := by
    have h2 : HasDerivAt (fun y : ℂ ↦ 3 * μ * y ^ 2) (6 * μ * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (3 * μ)).congr_deriv (by ring)
    have h1 := (((hasDerivAt_id x).const_add (-μ)).fun_add h2).const_mul (2 : ℂ)
    exact h1.congr_deriv (by ring)
  refine (hnum.fun_div (hasDerivAt_one_add_sq_pow 3 x) (pow_ne_zero 3 hx)).congr_deriv ?_
  field_simp [hx]; ring

/-- Second spatial derivative of `Papers.arxiv_2307_10508.outerCoeff1` away from $1 + x^2 = 0$. -/
theorem hasDerivAt_deriv_outerCoeff1 (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    HasDerivAt (deriv (outerCoeff1 μ))
      ((120 * μ * x ^ 4 + 60 * x ^ 3 - 240 * μ * x ^ 2 - 36 * x + 24 * μ) /
        (1 + x ^ 2) ^ 5) x := by
  have heq : deriv (outerCoeff1 μ) =ᶠ[𝓝 x]
      fun y : ℂ ↦ (-24 * μ * y ^ 3 - 10 * y ^ 2 + 24 * μ * y + 2) / (1 + y ^ 2) ^ 4 := by
    filter_upwards [eventually_one_add_sq_ne_zero hx] with y hy
    exact (hasDerivAt_outerCoeff1 μ hy).deriv
  have hnum : HasDerivAt (fun y : ℂ ↦ -24 * μ * y ^ 3 - 10 * y ^ 2 + 24 * μ * y + 2)
      (-72 * μ * x ^ 2 - 20 * x + 24 * μ) x := by
    have h3 : HasDerivAt (fun y : ℂ ↦ -24 * μ * y ^ 3) (-72 * μ * x ^ 2) x := by
      simpa using ((hasDerivAt_pow 3 x).const_mul (-24 * μ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun y : ℂ ↦ 10 * y ^ 2) (20 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).const_mul (10 : ℂ)).congr_deriv (by ring)
    have h1 : HasDerivAt (fun y : ℂ ↦ 24 * μ * y) (24 * μ) x := by
      simpa using (hasDerivAt_id x).const_mul (24 * μ)
    exact (((h3.fun_sub h2).fun_add h1).add_const 2).congr_deriv (by ring)
  refine ((hnum.fun_div (hasDerivAt_one_add_sq_pow 4 x) (pow_ne_zero 4 hx)).congr_of_eventuallyEq
    heq).congr_deriv ?_
  field_simp [hx]; ring

private lemma hasDerivAt_outerCoeff2_aux (μ x : ℂ) (hx : 1 + x ^ 2 ≠ 0) :
    HasDerivAt (outerCoeff2 μ)
      (((240 * μ ^ 2 * x ^ 3 - 32 * μ + 144 * μ * x ^ 2 - 2 * x * (120 * μ ^ 2 - 7)) *
          (1 + x ^ 2) -
        10 * x * (60 * μ ^ 2 * x ^ 4 - 32 * μ * x + 48 * μ * x ^ 3 -
          x ^ 2 * (120 * μ ^ 2 - 7) + 12 * μ ^ 2 - 1)) / (1 + x ^ 2) ^ 6) x := by
  rw [outerCoeff2_def]
  have h4 : HasDerivAt (fun y : ℂ ↦ 60 * μ ^ 2 * y ^ 4) (240 * μ ^ 2 * x ^ 3) x := by
    simpa using ((hasDerivAt_pow 4 x).const_mul (60 * μ ^ 2)).congr_deriv (by ring)
  have h1 : HasDerivAt (fun y : ℂ ↦ 32 * μ * y) (32 * μ) x := by
    simpa using (hasDerivAt_id x).const_mul (32 * μ)
  have h3 : HasDerivAt (fun y : ℂ ↦ 48 * μ * y ^ 3) (144 * μ * x ^ 2) x := by
    simpa using ((hasDerivAt_pow 3 x).const_mul (48 * μ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun y : ℂ ↦ y ^ 2 * (120 * μ ^ 2 - 7))
      (2 * x * (120 * μ ^ 2 - 7)) x := by
    simpa using ((hasDerivAt_pow 2 x).mul_const (120 * μ ^ 2 - 7)).congr_deriv (by ring)
  have hnum := ((((h4.fun_sub h1).fun_add h3).fun_sub h2).add_const (12 * μ ^ 2)).sub_const 1
  refine (hnum.fun_div (hasDerivAt_one_add_sq_pow 5 x) (pow_ne_zero 5 hx)).congr_deriv ?_
  field_simp [hx]; ring

private lemma differentiableAt_deriv_outerCoeff2 (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    DifferentiableAt ℂ (deriv (outerCoeff2 μ)) x := by
  have heq : deriv (outerCoeff2 μ) =ᶠ[𝓝 x] fun y : ℂ ↦
      ((240 * μ ^ 2 * y ^ 3 - 32 * μ + 144 * μ * y ^ 2 - 2 * y * (120 * μ ^ 2 - 7)) *
          (1 + y ^ 2) -
        10 * y * (60 * μ ^ 2 * y ^ 4 - 32 * μ * y + 48 * μ * y ^ 3 -
          y ^ 2 * (120 * μ ^ 2 - 7) + 12 * μ ^ 2 - 1)) / (1 + y ^ 2) ^ 6 := by
    filter_upwards [eventually_one_add_sq_ne_zero hx] with y hy
    exact (hasDerivAt_outerCoeff2_aux μ y hy).deriv
  refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
  have hden : (1 + x ^ 2) ^ 6 ≠ 0 := pow_ne_zero 6 hx
  fun_prop (disch := exact hden)

/-- Zeroth-order small-time PDE recursion equation $u_1 = \mu u_0'' - u_0 u_0'$ on
$\{x \in \mathbb{C} \mid 1 + x^2 \neq 0\}$. -/
theorem outerCoeff1_eq (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    outerCoeff1 μ x = μ * deriv (deriv outerCoeff0) x - outerCoeff0 x * deriv outerCoeff0 x := by
  rw [(hasDerivAt_outerCoeff0 hx).deriv, (hasDerivAt_deriv_outerCoeff0 hx).deriv,
    outerCoeff0_apply, outerCoeff1_apply]
  field_simp [hx]; ring

/-- First-order small-time PDE recursion equation $2 u_2 = \mu u_1'' - u_0 u_1' - u_1 u_0'$ on
$\{x \in \mathbb{C} \mid 1 + x^2 \neq 0\}$. -/
theorem two_mul_outerCoeff2_eq (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    2 * outerCoeff2 μ x =
      μ * deriv (deriv (outerCoeff1 μ)) x - outerCoeff0 x * deriv (outerCoeff1 μ) x -
        outerCoeff1 μ x * deriv outerCoeff0 x := by
  rw [(hasDerivAt_outerCoeff0 hx).deriv, (hasDerivAt_outerCoeff1 μ hx).deriv,
    (hasDerivAt_deriv_outerCoeff1 μ hx).deriv, outerCoeff0_apply, outerCoeff1_apply,
    outerCoeff2_apply]
  field_simp [hx]; ring

/-- Exact polynomial factorization in $t$ of the complex Burgers residual of the three-term outer
approximation `Papers.arxiv_2307_10508.uApprox2` at any $x$ with $1 + x^2 \neq 0$. -/
theorem burgersResidualℂ_uApprox2_eq (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) (t : ℝ) :
    burgersResidualℂ μ (uApprox2 μ) x t =
      (t : ℂ) ^ 2 *
        ((outerCoeff0 x * deriv (outerCoeff2 μ) x + outerCoeff1 μ x * deriv (outerCoeff1 μ) x +
            outerCoeff2 μ x * deriv outerCoeff0 x - μ * deriv (deriv (outerCoeff2 μ)) x) +
          (t : ℂ) * (outerCoeff1 μ x * deriv (outerCoeff2 μ) x +
            outerCoeff2 μ x * deriv (outerCoeff1 μ) x) +
          (t : ℂ) ^ 2 * (outerCoeff2 μ x * deriv (outerCoeff2 μ) x)) := by
  have ht_deriv : HasDerivAt (fun s : ℝ ↦ uApprox2 μ x s)
      (outerCoeff1 μ x + 2 * (t : ℂ) * outerCoeff2 μ x) t := by
    have hs : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := (hasDerivAt_id t).ofReal_comp
    have h1 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * outerCoeff1 μ x) (outerCoeff1 μ x) t := by
      simpa using hs.mul_const (outerCoeff1 μ x)
    have h2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2 * outerCoeff2 μ x)
        (2 * (t : ℂ) * outerCoeff2 μ x) t := by
      refine ((hs.fun_pow 2).mul_const (outerCoeff2 μ x)).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    exact (((hasDerivAt_const t (outerCoeff0 x)).fun_add h1).fun_add h2).congr_deriv (by ring)
  have hx_deriv : ∀ y : ℂ, 1 + y ^ 2 ≠ 0 →
      HasDerivAt (fun z : ℂ ↦ uApprox2 μ z t)
        (deriv outerCoeff0 y + (t : ℂ) * deriv (outerCoeff1 μ) y +
          (t : ℂ) ^ 2 * deriv (outerCoeff2 μ) y) y := by
    intro y hy
    have hd0 := hasDerivAt_outerCoeff0 hy
    have hd1 := (hasDerivAt_outerCoeff1 μ hy).const_mul (t : ℂ)
    have hd2 := (hasDerivAt_outerCoeff2_aux μ y hy).const_mul ((t : ℂ) ^ 2)
    refine ((hd0.fun_add hd1).fun_add hd2).congr_deriv ?_
    rw [hd0.deriv, (hasDerivAt_outerCoeff1 μ hy).deriv, (hasDerivAt_outerCoeff2_aux μ y hy).deriv]
  have hxx_deriv : HasDerivAt (deriv (fun z : ℂ ↦ uApprox2 μ z t))
      (deriv (deriv outerCoeff0) x + (t : ℂ) * deriv (deriv (outerCoeff1 μ)) x +
        (t : ℂ) ^ 2 * deriv (deriv (outerCoeff2 μ)) x) x := by
    have heq : deriv (fun z : ℂ ↦ uApprox2 μ z t) =ᶠ[𝓝 x] fun y : ℂ ↦
        deriv outerCoeff0 y + (t : ℂ) * deriv (outerCoeff1 μ) y +
          (t : ℂ) ^ 2 * deriv (outerCoeff2 μ) y := by
      filter_upwards [eventually_one_add_sq_ne_zero hx] with y hy
      exact (hx_deriv y hy).deriv
    have hdd0 := hasDerivAt_deriv_outerCoeff0 hx
    have hdd1 := (hasDerivAt_deriv_outerCoeff1 μ hx).const_mul (t : ℂ)
    have hdd2 := (differentiableAt_deriv_outerCoeff2 μ hx).hasDerivAt.const_mul ((t : ℂ) ^ 2)
    refine (((hdd0.fun_add hdd1).fun_add hdd2).congr_of_eventuallyEq heq).congr_deriv ?_
    rw [hdd0.deriv, (hasDerivAt_deriv_outerCoeff1 μ hx).deriv]
  rw [burgersResidualℂ_apply, ht_deriv.deriv, (hx_deriv x hx).deriv, hxx_deriv.deriv,
    uApprox2_apply]
  linear_combination outerCoeff1_eq μ hx + (t : ℂ) * two_mul_outerCoeff2_eq μ hx

/-- The three-term small-time outer approximation `Papers.arxiv_2307_10508.uApprox2` satisfies the
complex Burgers equation up to $\mathcal{O}(t^2)$ as $t \to 0$ at every $x \in \mathbb{C}$ with
$1 + x^2 \neq 0$. -/
theorem isBigO_burgersResidualℂ_uApprox2 (μ : ℂ) {x : ℂ} (hx : 1 + x ^ 2 ≠ 0) :
    (fun t : ℝ ↦ burgersResidualℂ μ (uApprox2 μ) x t) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
  let c₂ : ℂ := outerCoeff0 x * deriv (outerCoeff2 μ) x +
    outerCoeff1 μ x * deriv (outerCoeff1 μ) x + outerCoeff2 μ x * deriv outerCoeff0 x -
    μ * deriv (deriv (outerCoeff2 μ)) x
  let c₃ : ℂ := outerCoeff1 μ x * deriv (outerCoeff2 μ) x +
    outerCoeff2 μ x * deriv (outerCoeff1 μ) x
  let c₄ : ℂ := outerCoeff2 μ x * deriv (outerCoeff2 μ) x
  rw [Asymptotics.isBigO_iff]
  refine ⟨‖c₂‖ + ‖c₃‖ + ‖c₄‖, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
  rw [Metric.mem_ball, dist_zero_right] at ht
  have ht_le : ‖(t : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using ht.le
  rw [burgersResidualℂ_uApprox2_eq μ hx t]
  have hnorm_t2 : ‖(t : ℂ) ^ 2‖ = ‖t ^ 2‖ := by simp [norm_pow, Complex.norm_real]
  have hbound : ‖c₂ + (t : ℂ) * c₃ + (t : ℂ) ^ 2 * c₄‖ ≤ ‖c₂‖ + ‖c₃‖ + ‖c₄‖ := by
    calc
      ‖c₂ + (t : ℂ) * c₃ + (t : ℂ) ^ 2 * c₄‖
        ≤ ‖c₂ + (t : ℂ) * c₃‖ + ‖(t : ℂ) ^ 2 * c₄‖ := norm_add_le _ _
      _ ≤ (‖c₂‖ + ‖(t : ℂ) * c₃‖) + ‖(t : ℂ) ^ 2‖ * ‖c₄‖ := by
          gcongr
          · exact norm_add_le _ _
          · exact (norm_mul _ _).le
      _ ≤ ‖c₂‖ + 1 * ‖c₃‖ + 1 * ‖c₄‖ := by
          rw [norm_mul, norm_pow]
          gcongr
          exact pow_le_one₀ (norm_nonneg _) ht_le
      _ = ‖c₂‖ + ‖c₃‖ + ‖c₄‖ := by ring
  calc
    ‖(t : ℂ) ^ 2 * (c₂ + (t : ℂ) * c₃ + (t : ℂ) ^ 2 * c₄)‖
      = ‖(t : ℂ) ^ 2‖ * ‖c₂ + (t : ℂ) * c₃ + (t : ℂ) ^ 2 * c₄‖ := norm_mul _ _
    _ = ‖c₂ + (t : ℂ) * c₃ + (t : ℂ) ^ 2 * c₄‖ * ‖t ^ 2‖ := by rw [hnorm_t2, mul_comm]
    _ ≤ (‖c₂‖ + ‖c₃‖ + ‖c₄‖) * ‖t ^ 2‖ := by gcongr

private lemma tendsto_sub_I_pow_mul_div (k : ℕ) (P : ℂ → ℂ) (hP : Continuous P) (L : ℂ)
    (hL : P Complex.I / (2 * Complex.I) ^ k = L) :
    Tendsto (fun x : ℂ ↦ (x - Complex.I) ^ k * (P x / (1 + x ^ 2) ^ k))
      (𝓝[≠] Complex.I) (𝓝 L) := by
  have h2I : (2 * Complex.I) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hcont : ContinuousAt (fun x : ℂ ↦ P x / (x + Complex.I) ^ k) Complex.I :=
    hP.continuousAt.div ((continuousAt_id.add continuousAt_const).pow k)
      (by convert h2I using 2; ring)
  rw [← hL, show P Complex.I / (2 * Complex.I) ^ k = P Complex.I / (Complex.I + Complex.I) ^ k by
    congr 2; ring]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ Complex.I)
  have hsub : x - Complex.I ≠ 0 := sub_ne_zero.mpr hx
  rw [sq_add_one_eq_sub_mul_add, mul_pow]
  field_simp [hsub]

private lemma tendsto_add_I_pow_mul_div (k : ℕ) (P : ℂ → ℂ) (hP : Continuous P) (L : ℂ)
    (hL : P (-Complex.I) / (-2 * Complex.I) ^ k = L) :
    Tendsto (fun x : ℂ ↦ (x + Complex.I) ^ k * (P x / (1 + x ^ 2) ^ k))
      (𝓝[≠] (-Complex.I)) (𝓝 L) := by
  have h2I : (-2 * Complex.I) ^ k ≠ 0 :=
    pow_ne_zero k (mul_ne_zero (neg_ne_zero.mpr two_ne_zero) Complex.I_ne_zero)
  have hcont : ContinuousAt (fun x : ℂ ↦ P x / (x - Complex.I) ^ k) (-Complex.I) :=
    hP.continuousAt.div ((continuousAt_id.sub continuousAt_const).pow k)
      (by convert h2I using 2; ring)
  rw [← hL, show P (-Complex.I) / (-2 * Complex.I) ^ k =
      P (-Complex.I) / (-Complex.I - Complex.I) ^ k by congr 2; ring]
  refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : x ≠ -Complex.I)
  have hadd : x + Complex.I ≠ 0 := by intro h0; apply hx; linear_combination h0
  rw [sq_add_one_eq_sub_mul_add, mul_pow]
  field_simp [hadd]

/-- Leading singular behavior of `Papers.arxiv_2307_10508.outerCoeff0` at $x = \mathrm{i}$:
$(x - \mathrm{i}) u_0(x) \to -\mathrm{i}/2$. -/
theorem tendsto_sub_I_mul_outerCoeff0 :
    Tendsto (fun x : ℂ ↦ (x - Complex.I) * outerCoeff0 x) (𝓝[≠] Complex.I)
      (𝓝 (-Complex.I / 2)) := by
  have heq : (fun x : ℂ ↦ (x - Complex.I) * outerCoeff0 x) =
      fun x : ℂ ↦ (x - Complex.I) ^ 1 * (1 / (1 + x ^ 2) ^ 1) := by
    ext x; simp [outerCoeff0_apply]
  rw [heq]
  refine tendsto_sub_I_pow_mul_div 1 (fun _ ↦ 1) continuous_const (-Complex.I / 2) ?_
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]; norm_num

/-- Leading singular behavior of `Papers.arxiv_2307_10508.outerCoeff1` at $x = \mathrm{i}$:
$(x - \mathrm{i})^3 u_1(x) \to -1/4 - \mathrm{i}\mu$. -/
theorem tendsto_sub_I_pow_three_mul_outerCoeff1 (μ : ℂ) :
    Tendsto (fun x : ℂ ↦ (x - Complex.I) ^ 3 * outerCoeff1 μ x) (𝓝[≠] Complex.I)
      (𝓝 (-(1 / 4) - Complex.I * μ)) := by
  refine tendsto_sub_I_pow_mul_div 3 (fun x ↦ 2 * (-μ + x + 3 * μ * x ^ 2))
    (by fun_prop) (-(1 / 4) - Complex.I * μ) ?_
  field_simp [Complex.I_ne_zero]; ring_nf
  simp only [Complex.I_sq, I_pow_three, I_pow_four]; ring

/-- Leading singular behavior of `Papers.arxiv_2307_10508.outerCoeff2` at $x = \mathrm{i}$
(with restored $\mathrm{i}$ factor in the constant term):
$(x - \mathrm{i})^5 u_2(x) \to \mathrm{i}/4 - 5\mu/2 - 6\mathrm{i}\mu^2$. -/
theorem tendsto_sub_I_pow_five_mul_outerCoeff2 (μ : ℂ) :
    Tendsto (fun x : ℂ ↦ (x - Complex.I) ^ 5 * outerCoeff2 μ x) (𝓝[≠] Complex.I)
      (𝓝 (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2)) := by
  refine tendsto_sub_I_pow_mul_div 5
    (fun x ↦ 60 * μ ^ 2 * x ^ 4 - 32 * μ * x + 48 * μ * x ^ 3 - x ^ 2 * (120 * μ ^ 2 - 7) +
      12 * μ ^ 2 - 1)
    (by fun_prop) (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) ?_
  field_simp [Complex.I_ne_zero]; ring_nf
  simp only [Complex.I_sq, I_pow_three, I_pow_four, I_pow_five, I_pow_six]; ring

/-- Counterexample refuting the literal un-repaired limit `(1 / 4 - 5 * μ / 2 - 6 * I * μ ^ 2)`
omitting the factor $\mathrm{i}$ on $1/4$ for every $\mu \in \mathbb{C}$. -/
theorem not_tendsto_sub_I_pow_five_mul_outerCoeff2_source_literal (μ : ℂ) :
    ¬ Tendsto (fun x : ℂ ↦ (x - Complex.I) ^ 5 * outerCoeff2 μ x) (𝓝[≠] Complex.I)
      (𝓝 (1 / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2)) := by
  intro hlit
  have huniq := tendsto_nhds_unique (tendsto_sub_I_pow_five_mul_outerCoeff2 μ) hlit
  have hI : Complex.I = 1 := by linear_combination 4 * huniq
  have him := congrArg Complex.im hI
  norm_num at him

/-- Leading singular behavior of `Papers.arxiv_2307_10508.outerCoeff0` at $x = -\mathrm{i}$:
$(x + \mathrm{i}) u_0(x) \to \mathrm{i}/2$. -/
theorem tendsto_add_I_mul_outerCoeff0 :
    Tendsto (fun x : ℂ ↦ (x + Complex.I) * outerCoeff0 x) (𝓝[≠] (-Complex.I))
      (𝓝 (Complex.I / 2)) := by
  have heq : (fun x : ℂ ↦ (x + Complex.I) * outerCoeff0 x) =
      fun x : ℂ ↦ (x + Complex.I) ^ 1 * (1 / (1 + x ^ 2) ^ 1) := by
    ext x; simp [outerCoeff0_apply]
  rw [heq]
  refine tendsto_add_I_pow_mul_div 1 (fun _ ↦ 1) continuous_const (Complex.I / 2) ?_
  field_simp [Complex.I_ne_zero]
  rw [Complex.I_sq]

/-- Leading singular behavior of `Papers.arxiv_2307_10508.outerCoeff1` at $x = -\mathrm{i}$:
$(x + \mathrm{i})^3 u_1(x) \to -1/4 + \mathrm{i}\mu$. -/
theorem tendsto_add_I_pow_three_mul_outerCoeff1 (μ : ℂ) :
    Tendsto (fun x : ℂ ↦ (x + Complex.I) ^ 3 * outerCoeff1 μ x) (𝓝[≠] (-Complex.I))
      (𝓝 (-(1 / 4) + Complex.I * μ)) := by
  refine tendsto_add_I_pow_mul_div 3 (fun x ↦ 2 * (-μ + x + 3 * μ * x ^ 2))
    (by fun_prop) (-(1 / 4) + Complex.I * μ) ?_
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq, I_pow_three, I_pow_four]
  ring

/-- Leading singular behavior of `Papers.arxiv_2307_10508.outerCoeff2` at $x = -\mathrm{i}$:
$(x + \mathrm{i})^5 u_2(x) \to -\mathrm{i}/4 - 5\mu/2 + 6\mathrm{i}\mu^2$. -/
theorem tendsto_add_I_pow_five_mul_outerCoeff2 (μ : ℂ) :
    Tendsto (fun x : ℂ ↦ (x + Complex.I) ^ 5 * outerCoeff2 μ x) (𝓝[≠] (-Complex.I))
      (𝓝 (-(Complex.I / 4) - 5 * μ / 2 + 6 * Complex.I * μ ^ 2)) := by
  refine tendsto_add_I_pow_mul_div 5
    (fun x ↦ 60 * μ ^ 2 * x ^ 4 - 32 * μ * x + 48 * μ * x ^ 3 - x ^ 2 * (120 * μ ^ 2 - 7) +
      12 * μ ^ 2 - 1)
    (by fun_prop) (-(Complex.I / 4) - 5 * μ / 2 + 6 * Complex.I * μ ^ 2) ?_
  field_simp [Complex.I_ne_zero]
  ring_nf
  simp only [Complex.I_sq, I_pow_three, I_pow_four, I_pow_five, I_pow_six]
  ring

end OuterExpansion

/-! ### 3. Inner similarity variables, transformed PDE, ODE-Riccati equivalence, and matching -/

section InnerProblem

/-- Inner similarity coordinate $\xi = (x - \mathrm{i}) / \sqrt{t}$ near $x = \mathrm{i}$. -/
def innerXi (x : ℂ) (t : ℝ) : ℂ :=
  (x - Complex.I) / (Real.sqrt t : ℂ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.innerXi`. -/
theorem innerXi_def : innerXi = fun x t ↦ (x - Complex.I) / (Real.sqrt t : ℂ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.innerXi`. -/
@[simp, grind =]
theorem innerXi_apply (x : ℂ) (t : ℝ) :
    innerXi x t = (x - Complex.I) / (Real.sqrt t : ℂ) := by rfl

/-- Reconstruction $u(x, t) = \bar{U}(\xi, t) / \sqrt{t}$ from the inner similarity profile
$\bar{U}$. -/
def outerFromInner (Ubar : ℂ → ℝ → ℂ) (x : ℂ) (t : ℝ) : ℂ :=
  Ubar (innerXi x t) t / (Real.sqrt t : ℂ)

/-- Explicit defining formula for `Papers.arxiv_2307_10508.outerFromInner`. -/
theorem outerFromInner_def (Ubar : ℂ → ℝ → ℂ) :
    outerFromInner Ubar = fun x t ↦ Ubar (innerXi x t) t / (Real.sqrt t : ℂ) := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.outerFromInner`. -/
@[simp, grind =]
theorem outerFromInner_apply (Ubar : ℂ → ℝ → ℂ) (x : ℂ) (t : ℝ) :
    outerFromInner Ubar x t = Ubar (innerXi x t) t / (Real.sqrt t : ℂ) := by rfl

/-- Evaluating `Papers.arxiv_2307_10508.innerXi` at $x = \mathrm{i} + \sqrt{t}\,\xi$ recovers
$\xi$ for $t > 0$. -/
theorem innerXi_I_add_sqrt_mul {t : ℝ} (ht : 0 < t) (ξ : ℂ) :
    innerXi (Complex.I + (Real.sqrt t : ℂ) * ξ) t = ξ := by
  have hs : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [innerXi_apply]
  field_simp [hs]
  ring

/-- Evaluating $\sqrt{t}\,u(\mathrm{i} + \sqrt{t}\,\xi, t)$ for
$u = \mathrm{outerFromInner}\,\bar{U}$ recovers $\bar{U}(\xi, t)$ for $t > 0$. -/
theorem sqrt_mul_outerFromInner_I_add_sqrt_mul (Ubar : ℂ → ℝ → ℂ) {t : ℝ} (ht : 0 < t) (ξ : ℂ) :
    (Real.sqrt t : ℂ) * outerFromInner Ubar (Complex.I + (Real.sqrt t : ℂ) * ξ) t =
      Ubar ξ t := by
  have hs : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  rw [outerFromInner_apply, innerXi_I_add_sqrt_mul ht]
  field_simp [hs]

private lemma hasDerivAt_innerXi_space (x : ℂ) (t : ℝ) :
    HasDerivAt (fun z : ℂ ↦ innerXi z t) (Real.sqrt t : ℂ)⁻¹ x := by
  have heq : (fun z : ℂ ↦ innerXi z t) = fun z : ℂ ↦ (z - Complex.I) * (Real.sqrt t : ℂ)⁻¹ := by
    ext z; simp [innerXi_apply, div_eq_mul_inv]
  rw [heq]
  simpa using ((hasDerivAt_id x).sub_const Complex.I).mul_const (Real.sqrt t : ℂ)⁻¹

private lemma hasDerivAt_ofReal_sqrt_inv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ)⁻¹)
      (-((2 : ℂ) * (t : ℂ) * (Real.sqrt t : ℂ))⁻¹) t := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hsqrt : HasDerivAt (fun s : ℝ ↦ (Real.sqrt s : ℂ))
      (((1 / (2 * Real.sqrt t) : ℝ) : ℂ)) t :=
    (Real.hasDerivAt_sqrt ht.ne').ofReal_comp
  refine (hsqrt.inv hs_ne).congr_deriv ?_
  have hsq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [hs_ne, ht_ne]
  rw [← hsq]; ring

private lemma hasDerivAt_outerFromInner_space {Ubar : ℂ → ℝ → ℂ} {x : ℂ} {t : ℝ} (ht : 0 < t)
    (hU : DifferentiableAt ℂ (fun w ↦ Ubar w t) (innerXi x t)) :
    HasDerivAt (fun z ↦ outerFromInner Ubar z t)
      ((t : ℂ)⁻¹ * deriv (fun w ↦ Ubar w t) (innerXi x t)) x := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hsq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht.le]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  refine ((hU.hasDerivAt.comp x (hasDerivAt_innerXi_space x t)).div_const _).congr_deriv ?_
  field_simp [hs_ne, ht_ne]
  rw [← hsq]; ring

private lemma hasDerivAt_deriv_outerFromInner_space {Ubar : ℂ → ℝ → ℂ} {x : ℂ} {t : ℝ} (ht : 0 < t)
    (hU_z : ∀ᶠ z in 𝓝 (innerXi x t), DifferentiableAt ℂ (fun w ↦ Ubar w t) z)
    (hU_zz : DifferentiableAt ℂ (deriv (fun w ↦ Ubar w t)) (innerXi x t)) :
    HasDerivAt (deriv (fun z ↦ outerFromInner Ubar z t))
      (((t : ℂ) * (Real.sqrt t : ℂ))⁻¹ *
        deriv (deriv (fun w ↦ Ubar w t)) (innerXi x t)) x := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have heq : deriv (fun z ↦ outerFromInner Ubar z t) =ᶠ[𝓝 x]
      fun y ↦ (t : ℂ)⁻¹ * deriv (fun w ↦ Ubar w t) (innerXi y t) := by
    have hcont := (hasDerivAt_innerXi_space x t).continuousAt
    filter_upwards [hcont.preimage_mem_nhds hU_z] with y hy
    exact (hasDerivAt_outerFromInner_space ht hy).deriv
  have hd := (hU_zz.hasDerivAt.comp x (hasDerivAt_innerXi_space x t)).const_mul (t : ℂ)⁻¹
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  field_simp [hs_ne, ht_ne]

private lemma hasDerivAt_outerFromInner_time {Ubar : ℂ → ℝ → ℂ} {x : ℂ} {t : ℝ} (ht : 0 < t)
    (hU_joint : DifferentiableAt ℝ (Function.uncurry Ubar) (innerXi x t, t))
    (hU_z0 : DifferentiableAt ℂ (fun w ↦ Ubar w t) (innerXi x t)) :
    HasDerivAt (fun s : ℝ ↦ outerFromInner Ubar x s)
      (((t : ℂ) * (Real.sqrt t : ℂ))⁻¹ *
        ((t : ℂ) * deriv (fun s : ℝ ↦ Ubar (innerXi x t) s) t -
          (1 / 2 : ℂ) * Ubar (innerXi x t) t -
          (1 / 2 : ℂ) * innerXi x t * deriv (fun w ↦ Ubar w t) (innerXi x t))) t := by
  let ξ₀ : ℂ := innerXi x t
  let F : ℂ × ℝ → ℂ := Function.uncurry Ubar
  let L : ℂ × ℝ →L[ℝ] ℂ := fderiv ℝ F (ξ₀, t)
  have hF : HasFDerivAt F L (ξ₀, t) := hU_joint.hasFDerivAt
  have hL_fst : ∀ v : ℂ, L (v, 0) = v * deriv (fun w ↦ Ubar w t) ξ₀ := by
    intro v
    have hlin : HasFDerivAt (fun w : ℂ ↦ (w, t)) (ContinuousLinearMap.inl ℝ ℂ ℝ) ξ₀ :=
      ((hasFDerivAt_id (𝕜 := ℝ) ξ₀).prodMk (hasFDerivAt_const (𝕜 := ℝ) t ξ₀)).congr_fderiv
        (by ext <;> simp)
    have hcomp : HasFDerivAt (F ∘ fun w : ℂ ↦ (w, t))
        (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) ξ₀ := hF.comp ξ₀ hlin
    have hcomp' : HasFDerivAt (fun w : ℂ ↦ Ubar w t)
        (L.comp (ContinuousLinearMap.inl ℝ ℂ ℝ)) ξ₀ := hcomp
    have huniq := hcomp'.unique hU_z0.hasDerivAt.complexToReal_fderiv
    have hev := ContinuousLinearMap.ext_iff.mp huniq v
    change L (v, 0) = v * deriv (fun w ↦ Ubar w t) (innerXi x t) at *
    simpa [smul_eq_mul, mul_comm] using hev
  have hL_snd : L (0, 1) = deriv (fun s : ℝ ↦ Ubar ξ₀ s) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (ξ₀, s)) ((0 : ℂ), (1 : ℝ)) t :=
      (hasDerivAt_const t ξ₀).prodMk (hasDerivAt_id t)
    exact (hF.comp_hasDerivAt t hlin).deriv.symm
  have hL_eval : ∀ v : ℂ, ∀ w : ℝ,
      L (v, w) = v * deriv (fun z ↦ Ubar z t) ξ₀ +
        (w : ℂ) * deriv (fun s : ℝ ↦ Ubar ξ₀ s) t := by
    intro v w
    have hsplit : (v, w) = (v, (0 : ℝ)) + w • ((0 : ℂ), (1 : ℝ)) := by ext <;> simp
    rw [hsplit, map_add, map_smul, hL_fst, hL_snd, Complex.real_smul]
  have hxi_t : HasDerivAt (fun s : ℝ ↦ innerXi x s) (-(ξ₀ / (2 * (t : ℂ)))) t := by
    have heq : (fun s : ℝ ↦ innerXi x s) = fun s : ℝ ↦ (x - Complex.I) * (Real.sqrt s : ℂ)⁻¹ := by
      ext s; simp [innerXi_apply, div_eq_mul_inv]
    rw [heq]
    refine ((hasDerivAt_ofReal_sqrt_inv ht).const_mul (x - Complex.I)).congr_deriv ?_
    have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
    rw [show ξ₀ = (x - Complex.I) / (Real.sqrt t : ℂ) by rfl]
    field_simp [hs_ne, ht_ne]
  have hγ : HasDerivAt (fun s : ℝ ↦ (innerXi x s, s)) (-(ξ₀ / (2 * (t : ℂ))), (1 : ℝ)) t :=
    hxi_t.prodMk (hasDerivAt_id t)
  have hUbar_t : HasDerivAt (fun s : ℝ ↦ Ubar (innerXi x s) s)
      (-(ξ₀ / (2 * (t : ℂ))) * deriv (fun w ↦ Ubar w t) ξ₀ +
        deriv (fun s : ℝ ↦ Ubar ξ₀ s) t) t := by
    have hcomp := hF.comp_hasDerivAt_of_eq t hγ rfl
    exact hcomp.congr_deriv (by rw [hL_eval, Complex.ofReal_one, one_mul])
  have heq : (fun s : ℝ ↦ outerFromInner Ubar x s) =
      fun s : ℝ ↦ Ubar (innerXi x s) s * (Real.sqrt s : ℂ)⁻¹ := by
    ext s; simp [outerFromInner_apply, div_eq_mul_inv]
  rw [heq]
  refine (hUbar_t.mul (hasDerivAt_ofReal_sqrt_inv ht)).congr_deriv ?_
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  change (-(ξ₀ / (2 * (t : ℂ))) * deriv (fun w ↦ Ubar w t) ξ₀ +
        deriv (fun s : ℝ ↦ Ubar ξ₀ s) t) * (Real.sqrt t : ℂ)⁻¹ +
      Ubar ξ₀ t * -((2 : ℂ) * (t : ℂ) * (Real.sqrt t : ℂ))⁻¹ =
    ((t : ℂ) * (Real.sqrt t : ℂ))⁻¹ *
      ((t : ℂ) * deriv (fun s : ℝ ↦ Ubar ξ₀ s) t - (1 / 2 : ℂ) * Ubar ξ₀ t -
        (1 / 2 : ℂ) * ξ₀ * deriv (fun w ↦ Ubar w t) ξ₀)
  field_simp [hs_ne, ht_ne]; ring

/-- **Transformed inner similarity PDE identity**: under the change of variables
$\xi = (x - \mathrm{i})/\sqrt{t}$, $u = \bar{U}(\xi, t)/\sqrt{t}$ for $t > 0$,
$\partial_t u + u \partial_x u - \mu \partial_{xx} u = (t\sqrt{t})^{-1}\bigl(t \partial_t \bar{U}
- \tfrac{1}{2}\bar{U} - \tfrac{1}{2}\xi \partial_\xi \bar{U} + \bar{U} \partial_\xi \bar{U}
- \mu \partial_{\xi\xi}\bar{U}\bigr)$. -/
theorem burgersResidualℂ_outerFromInner_eq (μ : ℂ) (Ubar : ℂ → ℝ → ℂ) (x : ℂ) {t : ℝ}
    (ht : 0 < t)
    (hU_joint : DifferentiableAt ℝ (Function.uncurry Ubar) (innerXi x t, t))
    (hU_z : ∀ᶠ z in 𝓝 (innerXi x t), DifferentiableAt ℂ (fun w ↦ Ubar w t) z)
    (hU_zz : DifferentiableAt ℂ (deriv (fun w ↦ Ubar w t)) (innerXi x t)) :
    burgersResidualℂ μ (outerFromInner Ubar) x t =
      ((t : ℂ) * (Real.sqrt t : ℂ))⁻¹ *
        ((t : ℂ) * deriv (fun s : ℝ ↦ Ubar (innerXi x t) s) t -
          (1 / 2 : ℂ) * Ubar (innerXi x t) t -
          (1 / 2 : ℂ) * innerXi x t * deriv (fun w ↦ Ubar w t) (innerXi x t) +
          Ubar (innerXi x t) t * deriv (fun w ↦ Ubar w t) (innerXi x t) -
          μ * deriv (deriv (fun w ↦ Ubar w t)) (innerXi x t)) := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have ht_d := (hasDerivAt_outerFromInner_time ht hU_joint hU_z.self_of_nhds).deriv
  have hx_d := (hasDerivAt_outerFromInner_space ht hU_z.self_of_nhds).deriv
  have hxx_d := (hasDerivAt_deriv_outerFromInner_space ht hU_z hU_zz).deriv
  rw [burgersResidualℂ_apply, ht_d, hx_d, hxx_d, outerFromInner_apply]
  field_simp [hs_ne, ht_ne]

/-- Vanishing equivalence for the transformed inner similarity PDE at $t > 0$. -/
theorem burgersResidualℂ_outerFromInner_eq_zero_iff (μ : ℂ) (Ubar : ℂ → ℝ → ℂ) (x : ℂ) {t : ℝ}
    (ht : 0 < t)
    (hU_joint : DifferentiableAt ℝ (Function.uncurry Ubar) (innerXi x t, t))
    (hU_z : ∀ᶠ z in 𝓝 (innerXi x t), DifferentiableAt ℂ (fun w ↦ Ubar w t) z)
    (hU_zz : DifferentiableAt ℂ (deriv (fun w ↦ Ubar w t)) (innerXi x t)) :
    burgersResidualℂ μ (outerFromInner Ubar) x t = 0 ↔
      (t : ℂ) * deriv (fun s : ℝ ↦ Ubar (innerXi x t) s) t -
        (1 / 2 : ℂ) * Ubar (innerXi x t) t -
        (1 / 2 : ℂ) * innerXi x t * deriv (fun w ↦ Ubar w t) (innerXi x t) +
        Ubar (innerXi x t) t * deriv (fun w ↦ Ubar w t) (innerXi x t) =
        μ * deriv (deriv (fun w ↦ Ubar w t)) (innerXi x t) := by
  have hs_ne : (Real.sqrt t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  have hfac_ne : ((t : ℂ) * (Real.sqrt t : ℂ))⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero ht_ne hs_ne)
  rw [burgersResidualℂ_outerFromInner_eq μ Ubar x ht hU_joint hU_z hU_zz, mul_eq_zero,
    or_iff_right hfac_ne, sub_eq_zero]

/-- A complex function $U : \mathbb{C} \to \mathbb{C}$ solves the second-order inner similarity ODE
on $S \subseteq \mathbb{C}$ if $U$ and $U'$ are complex-differentiable at every $\xi \in S$ and
$-\tfrac{1}{2}U(\xi) - \tfrac{\xi}{2} U'(\xi) + U(\xi) U'(\xi) = \mu U''(\xi)$. -/
def IsInnerODESolOn (μ : ℂ) (U : ℂ → ℂ) (S : Set ℂ) : Prop :=
  ∀ ξ ∈ S,
    DifferentiableAt ℂ U ξ ∧
      DifferentiableAt ℂ (deriv U) ξ ∧
      -(1 / 2 : ℂ) * U ξ - ξ / 2 * deriv U ξ + U ξ * deriv U ξ = μ * deriv (deriv U) ξ

/-- Explicit defining formula for `Papers.arxiv_2307_10508.IsInnerODESolOn`. -/
theorem isInnerODESolOn_def (μ : ℂ) (U : ℂ → ℂ) (S : Set ℂ) :
    IsInnerODESolOn μ U S =
      (∀ ξ ∈ S,
        DifferentiableAt ℂ U ξ ∧
          DifferentiableAt ℂ (deriv U) ξ ∧
          -(1 / 2 : ℂ) * U ξ - ξ / 2 * deriv U ξ + U ξ * deriv U ξ = μ * deriv (deriv U) ξ) :=
  by rfl

/-- Characterization of `Papers.arxiv_2307_10508.IsInnerODESolOn`. -/
@[grind =]
theorem isInnerODESolOn_iff {μ : ℂ} {U : ℂ → ℂ} {S : Set ℂ} :
    IsInnerODESolOn μ U S ↔
      ∀ ξ ∈ S,
        DifferentiableAt ℂ U ξ ∧
          DifferentiableAt ℂ (deriv U) ξ ∧
          -(1 / 2 : ℂ) * U ξ - ξ / 2 * deriv U ξ + U ξ * deriv U ξ = μ * deriv (deriv U) ξ :=
  by rfl

/-- Subset monotonicity of `Papers.arxiv_2307_10508.IsInnerODESolOn`. -/
theorem IsInnerODESolOn.mono {μ : ℂ} {U : ℂ → ℂ} {S T : Set ℂ}
    (hU : IsInnerODESolOn μ U T) (hST : S ⊆ T) : IsInnerODESolOn μ U S :=
  fun ξ hξ ↦ hU ξ (hST hξ)

/-- Any solution $U$ of the second-order inner ODE on an open set $S$ lifts via
`Papers.arxiv_2307_10508.outerFromInner (fun ξ _ ↦ U ξ)` to a classical complex Burgers
solution on $\{(x, t) \in \Omega \times J \mid t > 0 \land \xi(x, t) \in S\}$. -/
theorem isClassicalBurgersℂOn_outerFromInner_of_isInnerODESolOn {μ : ℂ} {U : ℂ → ℂ}
    {S Ω : Set ℂ} {J : Set ℝ} (hS : IsOpen S) (hJ : ∀ t ∈ J, 0 < t)
    (hmap : ∀ x ∈ Ω, ∀ t ∈ J, innerXi x t ∈ S) (hU : IsInnerODESolOn μ U S) :
    IsClassicalBurgersℂOn μ (outerFromInner (fun ξ _ ↦ U ξ)) Ω J := by
  refine fun x hx t ht ↦ ?_
  have ht_pos : 0 < t := hJ t ht
  have hξ_mem : innerXi x t ∈ S := hmap x hx t ht
  have hU_z : ∀ᶠ z in 𝓝 (innerXi x t), DifferentiableAt ℂ U z :=
    Filter.mem_of_superset (hS.mem_nhds hξ_mem) fun z hz ↦ (hU z hz).1
  have hU_joint :
      DifferentiableAt ℝ (Function.uncurry (fun ξ (_ : ℝ) ↦ U ξ)) (innerXi x t, t) := by
    change DifferentiableAt ℝ (fun p : ℂ × ℝ ↦ U p.1) (innerXi x t, t)
    exact ((hU (innerXi x t) hξ_mem).1.real_of_complex).comp (innerXi x t, t) differentiableAt_fst
  have hU_zz : DifferentiableAt ℂ (deriv U) (innerXi x t) := (hU (innerXi x t) hξ_mem).2.1
  refine ⟨(hasDerivAt_outerFromInner_space ht_pos hU_z.self_of_nhds).differentiableAt,
    (hasDerivAt_deriv_outerFromInner_space ht_pos hU_z hU_zz).differentiableAt,
    (hasDerivAt_outerFromInner_time ht_pos hU_joint hU_z.self_of_nhds).differentiableAt, ?_⟩
  rw [burgersResidualℂ_outerFromInner_eq_zero_iff μ (fun ξ _ ↦ U ξ) x ht_pos hU_joint hU_z hU_zz]
  have hd0 : deriv (fun _ : ℝ ↦ U (innerXi x t)) t = 0 := deriv_const t (U (innerXi x t))
  rw [hd0, mul_zero, zero_sub]
  convert (hU (innerXi x t) hξ_mem).2.2 using 1
  ring

/-- A complex function $U : \mathbb{C} \to \mathbb{C}$ solves the integrated inner Riccati ODE on
$S \subseteq \mathbb{C}$ if $\mu \neq 0$ and
$U'(\xi) = -\mathrm{i}/(4\mu) - \frac{\xi}{2\mu} U(\xi) + \frac{1}{2\mu} U(\xi)^2$ within $S$
via `ODE.IsRiccatiSolOn`. -/
def IsInnerRiccatiSolOn (μ : ℂ) (U : ℂ → ℂ) (S : Set ℂ) : Prop :=
  μ ≠ 0 ∧
    ODE.IsRiccatiSolOn (fun _ ↦ -Complex.I / (4 * μ)) (fun ξ ↦ -ξ / (2 * μ))
      (fun _ ↦ 1 / (2 * μ)) U S

/-- Explicit defining formula for `Papers.arxiv_2307_10508.IsInnerRiccatiSolOn`. -/
theorem isInnerRiccatiSolOn_def (μ : ℂ) (U : ℂ → ℂ) (S : Set ℂ) :
    IsInnerRiccatiSolOn μ U S =
      (μ ≠ 0 ∧
        ODE.IsRiccatiSolOn (fun _ ↦ -Complex.I / (4 * μ)) (fun ξ ↦ -ξ / (2 * μ))
          (fun _ ↦ 1 / (2 * μ)) U S) := by rfl

/-- Characterization of `Papers.arxiv_2307_10508.IsInnerRiccatiSolOn`. -/
@[grind =]
theorem isInnerRiccatiSolOn_iff {μ : ℂ} {U : ℂ → ℂ} {S : Set ℂ} :
    IsInnerRiccatiSolOn μ U S ↔
      μ ≠ 0 ∧
        ODE.IsRiccatiSolOn (fun _ ↦ -Complex.I / (4 * μ)) (fun ξ ↦ -ξ / (2 * μ))
          (fun _ ↦ 1 / (2 * μ)) U S := by rfl

/-- Subset monotonicity of `Papers.arxiv_2307_10508.IsInnerRiccatiSolOn`. -/
theorem IsInnerRiccatiSolOn.mono {μ : ℂ} {U : ℂ → ℂ} {S T : Set ℂ}
    (hU : IsInnerRiccatiSolOn μ U T) (hST : S ⊆ T) : IsInnerRiccatiSolOn μ U S :=
  ⟨hU.1, hU.2.mono hST⟩

/-- **Riccati-to-ODE differentiation**: on any open set $\Omega \subseteq \mathbb{C}$ with
$\mu \neq 0$, every solution of `IsInnerRiccatiSolOn` is twice complex-differentiable and solves
`IsInnerODESolOn`. -/
theorem isInnerODESolOn_of_isInnerRiccatiSolOn {μ : ℂ} {U : ℂ → ℂ} {Ω : Set ℂ}
    (hΩ : IsOpen Ω) (hU : IsInnerRiccatiSolOn μ U Ω) :
    IsInnerODESolOn μ U Ω := by
  obtain ⟨hμ, hR⟩ := hU
  rw [ODE.isRiccatiSolOn_iff] at hR
  have hderiv : ∀ ξ ∈ Ω,
      HasDerivAt U
        (-Complex.I / (4 * μ) + -ξ / (2 * μ) * U ξ + 1 / (2 * μ) * U ξ ^ 2) ξ :=
    fun ξ hξ ↦ (hR ξ hξ).hasDerivAt (hΩ.mem_nhds hξ)
  intro ξ hξ
  have hUξ : DifferentiableAt ℂ U ξ := (hderiv ξ hξ).differentiableAt
  have heq : deriv U =ᶠ[𝓝 ξ] fun z : ℂ ↦
      -Complex.I / (4 * μ) + -z / (2 * μ) * U z + 1 / (2 * μ) * U z ^ 2 := by
    filter_upwards [hΩ.mem_nhds hξ] with z hz
    exact (hderiv z hz).deriv
  have h1 : HasDerivAt (fun z : ℂ ↦ -z / (2 * μ)) (-(1 / (2 * μ))) ξ := by
    simpa using ((hasDerivAt_id ξ).neg.div_const (2 * μ)).congr_deriv (by ring)
  have h2 : HasDerivAt (fun z : ℂ ↦ -z / (2 * μ) * U z)
      (-(1 / (2 * μ)) * U ξ + (-ξ / (2 * μ)) * deriv U ξ) ξ :=
    (h1.fun_mul hUξ.hasDerivAt).congr_deriv (by ring)
  have h3 : HasDerivAt (fun z : ℂ ↦ 1 / (2 * μ) * U z ^ 2)
      ((1 / (2 * μ)) * (2 * U ξ * deriv U ξ)) ξ := by
    simpa using ((hUξ.hasDerivAt.fun_pow 2).const_mul (1 / (2 * μ))).congr_deriv (by ring)
  have hdUξ : HasDerivAt (deriv U)
      (-(1 / (2 * μ)) * U ξ + (-ξ / (2 * μ)) * deriv U ξ +
        (1 / (2 * μ)) * (2 * U ξ * deriv U ξ)) ξ :=
    (((hasDerivAt_const ξ (-Complex.I / (4 * μ))).fun_add h2).fun_add h3).congr_of_eventuallyEq
      heq |>.congr_deriv (by ring)
  refine ⟨hUξ, hdUξ.differentiableAt, ?_⟩
  rw [hdUξ.deriv]
  field_simp [hμ]
  ring

private lemma tendsto_inv_neg_I_mul_atTop :
    Tendsto (fun y : ℝ ↦ (-Complex.I * (y : ℂ))⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : (fun y : ℝ ↦ ‖(-Complex.I * (y : ℂ))⁻¹‖) =ᶠ[atTop] fun y : ℝ ↦ y⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    rw [norm_inv, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  exact tendsto_inv_atTop_zero.congr' hnorm.symm

private lemma eq_zero_of_tendsto_of_tendsto_deriv {g : ℝ → ℂ} {L : ℂ} {R : ℝ}
    (hg_diff : ∀ y : ℝ, R ≤ y → DifferentiableAt ℝ g y)
    (hg_lim : Tendsto g atTop (𝓝 0))
    (hd_lim : Tendsto (deriv g) atTop (𝓝 L)) :
    L = 0 := by
  have hdiff_lim : Tendsto (fun y : ℝ ↦ g (y + 1) - g y) atTop (𝓝 0) := by
    simpa using (hg_lim.comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub hg_lim
  suffices h : ∀ ε : ℝ, 0 < ε → ‖L‖ ≤ ε from
    norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε ↦ by simpa using h ε hε)
  intro ε hε
  obtain ⟨Y₁, hY₁⟩ := Metric.tendsto_atTop.mp hd_lim (ε / 2) (half_pos hε)
  obtain ⟨Y₂, hY₂⟩ := Metric.tendsto_atTop.mp hdiff_lim (ε / 2) (half_pos hε)
  let Y : ℝ := max (max R Y₁) Y₂
  have hYR : R ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
  have hYY₁ : Y₁ ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
  have hYY₂ : Y₂ ≤ Y := le_max_right _ _
  have hmvt := (convex_Icc Y (Y + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u : ℝ ↦ g u - (u : ℂ) * L) (C := ε / 2)
    (fun s hs ↦ by
      have hs_R : R ≤ s := le_trans hYR hs.1
      have hds : HasDerivAt (fun u : ℝ ↦ g u - (u : ℂ) * L) (deriv g s - L) s := by
        simpa using (hg_diff s hs_R).hasDerivAt.fun_sub
          (((hasDerivAt_id s).ofReal_comp).mul_const L)
      exact hds.hasDerivWithinAt)
    (fun s hs ↦ by rw [← dist_eq_norm]; exact (hY₁ s (le_trans hYY₁ hs.1)).le)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, le_rfl⟩
  have hdiff_Y : ‖g (Y + 1) - g Y‖ ≤ ε / 2 := by
    simpa [dist_eq_norm] using (hY₂ Y hYY₂).le
  have halg : (g (Y + 1) - ((Y + 1 : ℝ) : ℂ) * L) - (g Y - (Y : ℂ) * L) =
      (g (Y + 1) - g Y) - L := by
    push_cast; ring
  rw [halg] at hmvt
  have hnorm_Y : ‖(Y + 1 : ℝ) - Y‖ ≤ 1 := by simp
  have hmvt' : ‖(g (Y + 1) - g Y) - L‖ ≤ ε / 2 := hmvt.trans (by nlinarith)
  calc
    ‖L‖ = ‖(g (Y + 1) - g Y) - ((g (Y + 1) - g Y) - L)‖ := by ring_nf
    _ ≤ ‖g (Y + 1) - g Y‖ + ‖(g (Y + 1) - g Y) - L‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hdiff_Y hmvt'
    _ = ε := add_halves ε

/-- **ODE-to-Riccati first integral**: on any open preconnected set
$\Omega \subseteq \mathbb{C}$ containing a negative imaginary ray $\{-\mathrm{i} y \mid R \le y\}$,
if $\mu \neq 0$ and $U$ solves the second-order inner ODE on $\Omega$ with
the far-field asymptotic $(-\mathrm{i}y) U(-\mathrm{i}y) \to -\mathrm{i}/2$ as $y \to +\infty$,
then $U$ solves the first-order Riccati equation `Papers.arxiv_2307_10508.IsInnerRiccatiSolOn`. -/
theorem isInnerRiccatiSolOn_of_isInnerODESolOn {μ : ℂ} {U : ℂ → ℂ} {Ω : Set ℂ}
    (hμ : μ ≠ 0) (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (R : ℝ)
    (hray : ∀ y : ℝ, R ≤ y → -Complex.I * (y : ℂ) ∈ Ω)
    (hfar : Tendsto (fun y : ℝ ↦ (-Complex.I * (y : ℂ)) * U (-Complex.I * (y : ℂ)))
      atTop (𝓝 (-Complex.I / 2)))
    (hU : IsInnerODESolOn μ U Ω) :
    IsInnerRiccatiSolOn μ U Ω := by
  let F : ℂ → ℂ := fun ξ ↦ μ * deriv U ξ + (1 / 2 : ℂ) * ξ * U ξ - (1 / 2 : ℂ) * U ξ ^ 2
  have hF_hasDeriv : ∀ ξ ∈ Ω, HasDerivAt F 0 ξ := by
    intro ξ hξ
    obtain ⟨hUξ, hdUξ, hEq⟩ := hU ξ hξ
    have h1 := hdUξ.hasDerivAt.const_mul μ
    have h2 : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z * U z)
        ((1 / 2 : ℂ) * U ξ + (1 / 2 : ℂ) * ξ * deriv U ξ) ξ := by
      have hl : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * z) (1 / 2 : ℂ) ξ := by
        simpa using (hasDerivAt_id ξ).const_mul (1 / 2 : ℂ)
      exact (hl.fun_mul hUξ.hasDerivAt).congr_deriv (by ring)
    have h3 : HasDerivAt (fun z : ℂ ↦ (1 / 2 : ℂ) * U z ^ 2) (U ξ * deriv U ξ) ξ := by
      simpa using ((hUξ.hasDerivAt.fun_pow 2).const_mul (1 / 2 : ℂ)).congr_deriv (by ring)
    refine ((h1.fun_add h2).fun_sub h3).congr_deriv ?_
    linear_combination -hEq
  have hF_diff : DifferentiableOn ℂ F Ω :=
    fun ξ hξ ↦ (hF_hasDeriv ξ hξ).differentiableAt.differentiableWithinAt
  have hF_deriv : Ω.EqOn (deriv F) 0 := fun ξ hξ ↦ (hF_hasDeriv ξ hξ).deriv
  obtain ⟨C, hC⟩ := hΩ.exists_is_const_of_deriv_eq_zero hΩc hF_diff hF_deriv
  let g : ℝ → ℂ := fun y ↦ U (-Complex.I * (y : ℂ))
  have hline : ∀ y : ℝ, HasDerivAt (fun s : ℝ ↦ -Complex.I * (s : ℂ)) (-Complex.I) y := fun y ↦ by
    simpa using ((hasDerivAt_id y).ofReal_comp).const_mul (-Complex.I)
  have hg_diff : ∀ y : ℝ, R ≤ y → DifferentiableAt ℝ g y := fun y hy ↦
    ((hU (-Complex.I * (y : ℂ)) (hray y hy)).1.hasDerivAt.comp y (hline y)).differentiableAt
  have hg_lim : Tendsto g atTop (𝓝 0) := by
    have hprod : (fun y : ℝ ↦ (-Complex.I * (y : ℂ))⁻¹ *
        ((-Complex.I * (y : ℂ)) * g y)) =ᶠ[atTop] g := by
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
      have hne : -Complex.I * (y : ℂ) ≠ 0 :=
        mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (by linarith))
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    simpa using (tendsto_inv_neg_I_mul_atTop.mul hfar).congr' hprod
  have hμI : μ * Complex.I ≠ 0 := mul_ne_zero hμ Complex.I_ne_zero
  have hd_eq : ∀ y : ℝ, R ≤ y →
      deriv g y =
        (C - (1 / 2 : ℂ) * ((-Complex.I * (y : ℂ)) * g y) + (1 / 2 : ℂ) * g y ^ 2) /
          (μ * Complex.I) := by
    intro y hy
    have hdg : deriv g y = deriv U (-Complex.I * (y : ℂ)) * (-Complex.I) :=
      ((hU (-Complex.I * (y : ℂ)) (hray y hy)).1.hasDerivAt.comp y (hline y)).deriv
    have hFy : F (-Complex.I * (y : ℂ)) = C := hC (-Complex.I * (y : ℂ)) (hray y hy)
    have hmul : deriv g y * (μ * Complex.I) =
        C - (1 / 2 : ℂ) * ((-Complex.I * (y : ℂ)) * g y) + (1 / 2 : ℂ) * g y ^ 2 := by
      rw [hdg]
      have hI2 : Complex.I * (-Complex.I) = 1 := by simp
      calc
        deriv U (-Complex.I * (y : ℂ)) * (-Complex.I) * (μ * Complex.I)
          = μ * deriv U (-Complex.I * (y : ℂ)) * (Complex.I * (-Complex.I)) := by ring
        _ = μ * deriv U (-Complex.I * (y : ℂ)) := by rw [hI2, mul_one]
        _ = C - (1 / 2 : ℂ) * ((-Complex.I * (y : ℂ)) * g y) + (1 / 2 : ℂ) * g y ^ 2 := by
            linear_combination hFy
    exact eq_div_of_mul_eq hμI hmul
  let L : ℂ := (C + Complex.I / 4) / (μ * Complex.I)
  have hd_lim : Tendsto (deriv g) atTop (𝓝 L) := by
    have hrhs : Tendsto (fun y : ℝ ↦
        (C - (1 / 2 : ℂ) * ((-Complex.I * (y : ℂ)) * g y) + (1 / 2 : ℂ) * g y ^ 2) /
          (μ * Complex.I)) atTop (𝓝 L) := by
      rw [show L = (C - (1 / 2 : ℂ) * (-Complex.I / 2) + (1 / 2 : ℂ) * (0 : ℂ) ^ 2) /
          (μ * Complex.I) by ring]
      exact ((tendsto_const_nhds.sub (tendsto_const_nhds.mul hfar)).add
        (tendsto_const_nhds.mul (hg_lim.pow 2))).div_const (μ * Complex.I)
    exact hrhs.congr' (by filter_upwards [eventually_ge_atTop R] with y hy; exact (hd_eq y hy).symm)
  have hL0 : L = 0 := eq_zero_of_tendsto_of_tendsto_deriv hg_diff hg_lim hd_lim
  have hC_val : C = -Complex.I / 4 := by
    have hnum0 : C + Complex.I / 4 = 0 := by
      have := congrArg (· * (μ * Complex.I)) hL0
      simpa [L, hμI] using this
    linear_combination hnum0
  refine ⟨hμ, ?_⟩
  rw [ODE.isRiccatiSolOn_iff]
  intro ξ hξ
  have hFξ : F ξ = -Complex.I / 4 := (hC ξ hξ).trans hC_val
  refine (hU ξ hξ).1.hasDerivAt.hasDerivWithinAt.congr_deriv ?_
  have hcalc : deriv U ξ = (-Complex.I / 4 - (1 / 2 : ℂ) * ξ * U ξ + (1 / 2 : ℂ) * U ξ ^ 2) / μ :=
    eq_div_of_mul_eq hμ (by linear_combination hFξ)
  rw [hcalc]
  field_simp [hμ]
  ring

/-- Three-term inner matching expression:
$-\mathrm{i}/(2\xi) + (-1/4 - \mathrm{i}\mu)/\xi^3 +
(\mathrm{i}/4 - 5\mu/2 - 6\mathrm{i}\mu^2)/\xi^5$. -/
def innerMatching3 (μ ξ : ℂ) : ℂ :=
  -Complex.I / (2 * ξ) + (-(1 / 4) - Complex.I * μ) / ξ ^ 3 +
    (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) / ξ ^ 5

/-- Explicit defining formula for `Papers.arxiv_2307_10508.innerMatching3`. -/
theorem innerMatching3_def (μ : ℂ) :
    innerMatching3 μ = fun ξ : ℂ ↦
      -Complex.I / (2 * ξ) + (-(1 / 4) - Complex.I * μ) / ξ ^ 3 +
        (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) / ξ ^ 5 := by rfl

/-- Pointwise evaluation of `Papers.arxiv_2307_10508.innerMatching3`. -/
@[simp, grind =]
theorem innerMatching3_apply (μ ξ : ℂ) :
    innerMatching3 μ ξ =
      -Complex.I / (2 * ξ) + (-(1 / 4) - Complex.I * μ) / ξ ^ 3 +
        (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) / ξ ^ 5 := by rfl

/-- **Three-term inner matching**: for every $\xi \neq 0$ and $\mu \in \mathbb{C}$,
rescaling the three-term outer approximation via
$\sqrt{t}\,u_{\mathrm{approx}}(\mathrm{i} + \sqrt{t}\,\xi, t)$ converges as $t \to 0^+$ to
`Papers.arxiv_2307_10508.innerMatching3`. -/
theorem tendsto_sqrt_mul_uApprox2_nhdsGT (μ : ℂ) {ξ : ℂ} (hξ : ξ ≠ 0) :
    Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ) * uApprox2 μ (Complex.I + (Real.sqrt t : ℂ) * ξ) t)
      (𝓝[>] 0) (𝓝 (innerMatching3 μ ξ)) := by
  let F : ℂ → ℂ := fun s ↦
    1 / (ξ * (2 * Complex.I + s * ξ)) +
      2 * (-μ + (Complex.I + s * ξ) + 3 * μ * (Complex.I + s * ξ) ^ 2) /
        (ξ ^ 3 * (2 * Complex.I + s * ξ) ^ 3) +
      (60 * μ ^ 2 * (Complex.I + s * ξ) ^ 4 - 32 * μ * (Complex.I + s * ξ) +
          48 * μ * (Complex.I + s * ξ) ^ 3 - (Complex.I + s * ξ) ^ 2 * (120 * μ ^ 2 - 7) +
          12 * μ ^ 2 - 1) /
        (ξ ^ 5 * (2 * Complex.I + s * ξ) ^ 5)
  have h2I : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  have hF_cont : ContinuousAt F 0 := by
    have hd1 : ξ * (2 * Complex.I + (0 : ℂ) * ξ) ≠ 0 := by simp [hξ, h2I]
    have hd3 : ξ ^ 3 * (2 * Complex.I + (0 : ℂ) * ξ) ^ 3 ≠ 0 := by simp [hξ, h2I]
    have hd5 : ξ ^ 5 * (2 * Complex.I + (0 : ℂ) * ξ) ^ 5 ≠ 0 := by simp [hξ, h2I]
    have hF1 : ContinuousAt (fun s : ℂ ↦ 1 / (ξ * (2 * Complex.I + s * ξ))) 0 :=
      continuousAt_const.div (by fun_prop) hd1
    have hF3 : ContinuousAt (fun s : ℂ ↦
        2 * (-μ + (Complex.I + s * ξ) + 3 * μ * (Complex.I + s * ξ) ^ 2) /
          (ξ ^ 3 * (2 * Complex.I + s * ξ) ^ 3)) 0 := by
      fun_prop (disch := exact hd3)
    have hF5 : ContinuousAt (fun s : ℂ ↦
        (60 * μ ^ 2 * (Complex.I + s * ξ) ^ 4 - 32 * μ * (Complex.I + s * ξ) +
            48 * μ * (Complex.I + s * ξ) ^ 3 - (Complex.I + s * ξ) ^ 2 * (120 * μ ^ 2 - 7) +
            12 * μ ^ 2 - 1) /
          (ξ ^ 5 * (2 * Complex.I + s * ξ) ^ 5)) 0 := by
      fun_prop (disch := exact hd5)
    exact (hF1.add hF3).add hF5
  have hF0 : F 0 = innerMatching3 μ ξ := by
    simp only [F, zero_mul, add_zero, innerMatching3_apply]
    have hξ5 : ξ ^ 5 ≠ 0 := pow_ne_zero 5 hξ
    field_simp [hξ5, h2I, Complex.I_ne_zero]
    ring_nf
    simp only [Complex.I_sq, I_pow_three, I_pow_four, I_pow_five, I_pow_six]
    ring
  have hsqrt_t : Tendsto (fun t : ℝ ↦ (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have hrc : ContinuousAt (fun t : ℝ ↦ (Real.sqrt t : ℂ)) 0 :=
      Complex.continuous_ofReal.continuousAt.comp Real.continuous_sqrt.continuousAt
    simpa using hrc.tendsto.mono_left nhdsWithin_le_nhds
  have hlimF : Tendsto (fun t : ℝ ↦ F (Real.sqrt t : ℂ)) (𝓝[>] 0) (𝓝 (innerMatching3 μ ξ)) :=
    hF0 ▸ hF_cont.tendsto.comp hsqrt_t
  refine hlimF.congr' ?_
  have hden_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * Complex.I + (Real.sqrt t : ℂ) * ξ ≠ 0 := by
    have h2I_t : Tendsto (fun t : ℝ ↦ 2 * Complex.I + (Real.sqrt t : ℂ) * ξ) (𝓝[>] 0)
        (𝓝 (2 * Complex.I)) := by
      simpa using tendsto_const_nhds.add (hsqrt_t.mul tendsto_const_nhds)
    exact h2I_t.eventually_ne h2I
  filter_upwards [self_mem_nhdsWithin, hden_ev] with t (ht : 0 < t) hden
  set s : ℂ := (Real.sqrt t : ℂ)
  have hs_ne : s ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr ht).ne'
  have hs2 : s ^ 2 = (t : ℂ) := by
    rw [sq, show s * s = ((Real.sqrt t * Real.sqrt t : ℝ) : ℂ) by push_cast; rfl,
      Real.mul_self_sqrt ht.le]
  have hfac : 1 + (Complex.I + s * ξ) ^ 2 = s * ξ * (2 * Complex.I + s * ξ) := by
    rw [sq_add_one_eq_sub_mul_add]; ring
  rw [uApprox2_apply, outerCoeff0_apply, outerCoeff1_apply, outerCoeff2_apply, ← hs2, hfac]
  simp only [F]
  field_simp [hs_ne, hξ, hden]

/-- The three-term inner matching expression `Papers.arxiv_2307_10508.innerMatching3`
satisfies $(-\mathrm{i} y) U(-\mathrm{i} y) \to -\mathrm{i}/2$ as $y \to +\infty$ along the
negative imaginary axis. -/
theorem tendsto_mul_innerMatching3_atTop (μ : ℂ) :
    Tendsto (fun y : ℝ ↦ (-Complex.I * (y : ℂ)) * innerMatching3 μ (-Complex.I * (y : ℂ)))
      atTop (𝓝 (-Complex.I / 2)) := by
  have halg : (fun y : ℝ ↦ -Complex.I / 2 +
      (-(1 / 4) - Complex.I * μ) * ((-Complex.I * (y : ℂ))⁻¹) ^ 2 +
      (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) *
        ((-Complex.I * (y : ℂ))⁻¹) ^ 4) =ᶠ[atTop]
      fun y : ℝ ↦ (-Complex.I * (y : ℂ)) * innerMatching3 μ (-Complex.I * (y : ℂ)) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    rw [innerMatching3_apply]
    field_simp [Complex.I_ne_zero, hy_ne]
    ring
  have hlim : Tendsto (fun y : ℝ ↦ -Complex.I / 2 +
      (-(1 / 4) - Complex.I * μ) * ((-Complex.I * (y : ℂ))⁻¹) ^ 2 +
      (Complex.I / 4 - 5 * μ / 2 - 6 * Complex.I * μ ^ 2) * ((-Complex.I * (y : ℂ))⁻¹) ^ 4)
      atTop (𝓝 (-Complex.I / 2)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_inv_neg_I_mul_atTop.pow 2))).add
      (tendsto_const_nhds.mul (tendsto_inv_neg_I_mul_atTop.pow 4))
  exact hlim.congr' halg

/-! ### 4. Concrete positive and negative witnesses for the inner ODE and Riccati equations -/

/-- Negative witness: the constant profile $U \equiv 1$ does not solve the second-order inner
similarity ODE on any nonempty set $S \subseteq \mathbb{C}$. -/
theorem not_isInnerODESolOn_const_one {μ : ℂ} {S : Set ℂ} {ξ₀ : ℂ} (hξ₀ : ξ₀ ∈ S) :
    ¬ IsInnerODESolOn μ (fun _ ↦ 1) S := by
  intro h
  have heq := (h ξ₀ hξ₀).2.2
  have hd0 : deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ 1
  rw [hd0] at heq
  simp only [deriv_const, mul_zero, sub_zero, add_zero, mul_one] at heq
  have hneg : -(1 / 2 : ℂ) ≠ 0 := by norm_num
  exact hneg heq

/-- Nontrivial exact witness for the inner Riccati equation: at $\mu = \mathrm{i}/4$, the simple
pole profile $U(\xi) = -\mathrm{i}/(2\xi)$ satisfies
`Papers.arxiv_2307_10508.IsInnerRiccatiSolOn` on the punctured complex plane
$\{\xi \in \mathbb{C} \mid \xi \neq 0\}$. -/
theorem isInnerRiccatiSolOn_neg_I_div_two :
    IsInnerRiccatiSolOn (Complex.I / 4) (fun ξ : ℂ ↦ -Complex.I / (2 * ξ)) {ξ : ℂ | ξ ≠ 0} := by
  have hμ : Complex.I / 4 ≠ 0 := div_ne_zero Complex.I_ne_zero (by norm_num)
  refine ⟨hμ, ?_⟩
  rw [ODE.isRiccatiSolOn_iff]
  intro ξ (hξ : ξ ≠ 0)
  have hd : HasDerivAt (fun z : ℂ ↦ -Complex.I / (2 * z)) (Complex.I / (2 * ξ ^ 2)) ξ := by
    have hden : HasDerivAt (fun z : ℂ ↦ 2 * z) 2 ξ := by
      simpa using (hasDerivAt_id ξ).const_mul (2 : ℂ)
    refine ((hasDerivAt_const ξ (-Complex.I)).fun_div hden
      (mul_ne_zero two_ne_zero hξ)).congr_deriv ?_
    field_simp [hξ]; ring
  refine hd.hasDerivWithinAt.congr_deriv ?_
  field_simp [hξ, Complex.I_ne_zero]
  ring

/-- Joint non-vacuity witness for the inner ODE-to-Riccati correspondence: at $\mu = \mathrm{i}/4$,
$U(\xi) = -\mathrm{i}/(2\xi)$ on $\{\xi \in \mathbb{C} \mid \xi \neq 0\}$ (open and preconnected)
satisfies `Papers.arxiv_2307_10508.IsInnerODESolOn`, contains the negative imaginary ray
$\{-\mathrm{i} y \mid 1 \le y\}$, and obeys $(-\mathrm{i} y) U(-\mathrm{i} y) \to -\mathrm{i}/2$. -/
theorem isInnerODESolOn_neg_I_div_two_witness :
    IsInnerODESolOn (Complex.I / 4) (fun ξ : ℂ ↦ -Complex.I / (2 * ξ)) {ξ : ℂ | ξ ≠ 0} ∧
      IsOpen {ξ : ℂ | ξ ≠ 0} ∧
      IsPreconnected {ξ : ℂ | ξ ≠ 0} ∧
      (∀ y : ℝ, 1 ≤ y → -Complex.I * (y : ℂ) ∈ {ξ : ℂ | ξ ≠ 0}) ∧
      Tendsto (fun y : ℝ ↦ (-Complex.I * (y : ℂ)) *
        (-Complex.I / (2 * (-Complex.I * (y : ℂ))))) atTop (𝓝 (-Complex.I / 2)) := by
  have hopen : IsOpen {ξ : ℂ | ξ ≠ 0} := isOpen_ne
  have hconn : IsPreconnected {ξ : ℂ | ξ ≠ 0} := by
    have hrange : Set.range (fun u : ℂˣ ↦ (u : ℂ)) = {ξ : ℂ | ξ ≠ 0} := by
      ext ξ
      simp only [Set.mem_range, Set.mem_ofPred_eq]
      exact ⟨fun ⟨u, hu⟩ ↦ hu ▸ u.ne_zero, fun hξ ↦ ⟨Units.mk0 ξ hξ, rfl⟩⟩
    rw [← hrange]
    exact (isPathConnected_range Units.continuous_val).isConnected.isPreconnected
  have hode := isInnerODESolOn_of_isInnerRiccatiSolOn hopen isInnerRiccatiSolOn_neg_I_div_two
  have hray : ∀ y : ℝ, 1 ≤ y → -Complex.I * (y : ℂ) ∈ {ξ : ℂ | ξ ≠ 0} := fun y hy ↦
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr (by linarith))
  have hfar : Tendsto (fun y : ℝ ↦ (-Complex.I * (y : ℂ)) *
      (-Complex.I / (2 * (-Complex.I * (y : ℂ))))) atTop (𝓝 (-Complex.I / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with y hy
    have hy_ne : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    field_simp [Complex.I_ne_zero, hy_ne]
  exact ⟨hode, hopen, hconn, hray, hfar⟩

end InnerProblem

end Papers.arxiv_2307_10508

end
