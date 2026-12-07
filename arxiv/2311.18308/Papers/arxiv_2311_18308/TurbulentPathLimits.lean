module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v1), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18308.BallSincSpectrum
public import Papers.arxiv_2311_18308.CylindricalSymplectic

import Mathlib.Topology.MetricSpace.Basic

/-!
# Turbulent Path Limits and Double-Limit Non-Existence for 3D Navier–Stokes Flows

Formalization of Section 4 (*Conclusion*) of Yongqian Han, *Symplectic Representation and Turbulent
Global Solutions of Incompressible Navier-Stokes Equations in $\mathbb{R}^3$*
(`arXiv:2311.18308v2`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2311_18308.reynoldsTimePath`, `turbulentDoubleFilter`, `turbulentPathFilter`,
  `tendsto_turbulentDoubleFilter_iff_eps_delta`, `neBot_turbulentPathFilter`,
  `turbulentPathFilter_eq_bot_of_nonpos`:
  hyperbolic viscosity–time path
  $\Gamma_\omega = \{(\nu, t) \in (0, \infty)^2 \mid t \nu = \omega\}$
  and joint high-Reynolds / long-time filter $(\nu, 1 / t) \to (0^+, 0^+)$.
* `Papers.arxiv_2311_18308.cyl2RLimitPotential`, `cyl2RLimitVelocity`,
  `tendsto_cyl2RNSFlow_along_path`, `not_exists_doubleLimit_of_ne_pathLimits`,
  `not_exists_doubleLimit_cyl2RNSFlow_of_ne_pathLimits`,
  `not_exists_doubleLimit_cyl2RNSFlow_gaussian`, `exists_doubleLimit_cyl2RNSFlow_const`:
  path-limit convergence into $\mathbb{X}_E^{2R}$, general distinct-path-limit non-existence of the
  double limit (with Gaussian witness), and constant-profile degeneracy counterexample for
  $\mathbb{X}_{NS}^{2R}$.
* `Papers.arxiv_2311_18308.tendsto_exp_beltrami_along_path`,
  `exists_doubleLimit_exp_beltrami_iff`:
  master path-limit convergence and sharp double-limit dichotomy ($\lambda = 0 \lor u_0(x) = 0$)
  for viscous Beltrami families $u_\nu(t, x) = e^{-\nu \lambda^2 t} u_0(x)$.
* `Papers.arxiv_2311_18308.tendsto_radialTurbulentFlow_along_path`,
  `tendsto_smoothRadialTurbulentFlow_along_path`,
  `tendsto_discTurbulentFlow_along_path`,
  `tendsto_annulusTurbulentFlow_along_path`,
  `not_exists_doubleLimit_radialTurbulentFlow`,
  `not_exists_doubleLimit_smoothRadialTurbulentFlow_zero`,
  `not_exists_doubleLimit_discTurbulentFlow`,
  `not_exists_doubleLimit_annulusTurbulentFlow`:
  path-limit theorems into $X_{e\lambda}$, $X^s_{e\lambda}$, $Y^e_{j\eta}$, $Z^e_{j\eta}$ and
  repaired double-limit non-existence theorems (paired with inhabited non-vacuity witnesses and
  degenerate $\lambda = 0$ / zero-mode counterexamples).
* `Papers.arxiv_2311_18308.omSeq`, `observation_mem_reynoldsTimePath`,
  `cyl2RNSFlow_at_observation_eq_pathLimit`, `exp_beltrami_at_observation_eq_pathLimit`:
  discrete long-time observation sequences $t_0 < t_1 < \cdots$ along $\Gamma_{\omega_n}$ with
  $\omega_n = t_n \nu$.

## Source correspondence

* Section 4 (`main.tex`, `arXiv:2311.18308v2`, lines 530–626):
  * Equation (4.1): `reynoldsTimePath`, `turbulentDoubleFilter`,
    `turbulentPathFilter`, `tendsto_turbulentDoubleFilter_iff_eps_delta`,
    `neBot_turbulentPathFilter`.
  * Equation (4.2): `cyl2RLimitPotential`, `cyl2RLimitPotential_eq_integral`,
    `cyl2RLimitVelocity`, `tendsto_cyl2RNSFlow_along_path`,
    `not_exists_doubleLimit_cyl2RNSFlow_of_ne_pathLimits`,
    `not_exists_doubleLimit_cyl2RNSFlow_gaussian`.
  * Equation (4.3): `radialTurbulentFlow`, `radialTurbulentLimit`,
    `tendsto_radialTurbulentFlow_along_path`, `not_exists_doubleLimit_radialTurbulentFlow`.
  * Path limits and double-limit non-existence for $\mathbb{X}^s_{NS}$, $\mathbb{Y}_{NS}$,
    $\mathbb{Z}_{NS}$ (lines 601–615): `tendsto_smoothRadialTurbulentFlow_along_path`,
    `not_exists_doubleLimit_smoothRadialTurbulentFlow_zero`,
    `tendsto_discTurbulentFlow_along_path`, `not_exists_doubleLimit_discTurbulentFlow`,
    `tendsto_annulusTurbulentFlow_along_path`, `not_exists_doubleLimit_annulusTurbulentFlow`.
  * Observation times $(\nu, t_n) \in \Gamma_{\omega_n}$ (lines 616–626): `omSeq`,
    `observation_mem_reynoldsTimePath`, `cyl2RNSFlow_at_observation_eq_pathLimit`,
    `exp_beltrami_at_observation_eq_pathLimit`.

## Formalization Notes

* Section 4 (`main.tex`, `arXiv:2311.18308v2`, lines 570–571,
  598–599, 613–614) states without excluding trivial parameters that the double limit
  $\lim_{(\nu, 1/t) \to (0, 0)} u_{ns}(t, x)$ does not exist for $u_{ns}$ in
  $\mathbb{X}_{NS}^{2R}$, $\mathbb{X}_{NS}$, $\mathbb{X}^s_{NS}$, $\mathbb{Y}_{NS}$, or
  $\mathbb{Z}_{NS}$. Because each fiber $X_{ns\lambda}$, $X^s_{ns\lambda}$, $Y^{ns}_{j\eta}$,
  $Z^{ns}_{j\eta}$ is a linear subspace (and $\lambda \in \mathbb{R}$ includes $\lambda = 0$), the
  zero flow ($\alpha = \beta = 0$), any $\lambda = 0$ mode, any nodal point $u_0(x) = 0$, and
  constant profiles in $\mathbb{X}_{NS}^{2R}$ are time- and viscosity-independent, so their double
  limits do exist (`exists_doubleLimit_cyl2RNSFlow_const`, `exists_doubleLimit_exp_beltrami_iff`).
  Excluding these degenerate cases ($\lambda \neq 0$ and $u_0(x) \neq 0$, or distinct path limits
  for $\mathbb{X}_{NS}^{2R}$ via `not_exists_doubleLimit_cyl2RNSFlow_of_ne_pathLimits`, realized by
  `cyl2RGaussianProfile`) restores non-existence of the double limit.
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18308

open Filter InnerProductSpace Laplacian MeasureTheory Metric PaperLib.Analysis.PDE Set TauCeti
  TauCeti.PDE TopologicalSpace
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Convolution Topology

/-! ### 1. Viscosity–Time Path $\Gamma_\omega$ and Joint Asymptotic Filter -/

/-- Hyperbolic viscosity–time path $\Gamma_\omega = \{(\nu, t) \in (0, \infty)^2 \mid t \nu =
\omega\}$ pairing small viscosity $\nu > 0$ with long observation time $t > 0$. -/
def reynoldsTimePath (om : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 * p.1 = om}

theorem reynoldsTimePath_def (om : ℝ) :
    reynoldsTimePath om = {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ p.2 * p.1 = om} := by rfl

@[simp, grind =]
theorem mem_reynoldsTimePath_iff {om : ℝ} {p : ℝ × ℝ} :
    p ∈ reynoldsTimePath om ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.2 * p.1 = om := by rfl

/-- Joint double-limit filter for $(\nu, 1 / t) \to (0, 0)$ in the physical regime $\nu > 0$,
$t > 0$: $\nu \to 0^+$ and $t \to +\infty$. -/
def turbulentDoubleFilter : Filter (ℝ × ℝ) :=
  𝓝[>] (0 : ℝ) ×ˢ atTop

theorem turbulentDoubleFilter_def :
    turbulentDoubleFilter = 𝓝[>] (0 : ℝ) ×ˢ atTop := by rfl

/-- Restricted path-limit filter along $\Gamma_\omega$ as $(\nu, 1 / t) \to (0, 0)$ with
$\nu > 0$, $t > 0$, and $t \nu = \omega$. -/
def turbulentPathFilter (om : ℝ) : Filter (ℝ × ℝ) :=
  turbulentDoubleFilter ⊓ 𝓟 (reynoldsTimePath om)

theorem turbulentPathFilter_def (om : ℝ) :
    turbulentPathFilter om = turbulentDoubleFilter ⊓ 𝓟 (reynoldsTimePath om) := by rfl

/-- Monotonicity: every path filter `turbulentPathFilter om` refines `turbulentDoubleFilter`. -/
theorem turbulentPathFilter_le_doubleFilter (om : ℝ) :
    turbulentPathFilter om ≤ turbulentDoubleFilter := by
  rw [turbulentPathFilter_def]
  exact inf_le_left

/-- Exact $(\nu, 1 / t) \to (0, 0)$ metric characterization of `turbulentDoubleFilter`:
`Tendsto F turbulentDoubleFilter (𝓝 L)` holds if and only if $F(\nu, t) \to L$ as
$\nu \to 0^+$ and $1 / t \to 0^+$ ($\nu > 0, t > 0$). -/
theorem tendsto_turbulentDoubleFilter_iff_eps_delta {E : Type*} [PseudoMetricSpace E]
    {F : ℝ × ℝ → E} {L : E} :
    Tendsto F turbulentDoubleFilter (𝓝 L) ↔
      ∀ ε > 0, ∃ δ > 0, ∀ ν > 0, ∀ t > 0, ν < δ → 1 / t < δ → dist (F (ν, t)) L < ε := by
  rw [turbulentDoubleFilter_def]
  constructor
  · intro hF ε hε
    have hmem : F ⁻¹' Metric.ball L ε ∈ 𝓝[>] (0 : ℝ) ×ˢ (atTop : Filter ℝ) :=
      hF (Metric.ball_mem_nhds L hε)
    obtain ⟨U, hU, V, hV, hsub⟩ := Filter.mem_prod_iff.mp hmem
    rw [mem_nhdsWithin_iff] at hU
    obtain ⟨δ₁, hδ₁, hUsub⟩ := hU
    obtain ⟨T, hTV⟩ := Filter.mem_atTop_sets.mp hV
    let T' : ℝ := max T 1
    have hT'pos : 0 < T' := lt_of_lt_of_le zero_lt_one (le_max_right T 1)
    refine ⟨min δ₁ (1 / T'), lt_min hδ₁ (div_pos zero_lt_one hT'pos),
      fun ν hν t ht hνδ htδ ↦ ?_⟩
    have hνU : ν ∈ U := hUsub ⟨by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hν]
      exact lt_of_lt_of_le hνδ (min_le_left _ _), hν⟩
    have ht_lt : 1 / t < 1 / T' := lt_of_lt_of_le htδ (min_le_right _ _)
    have hTt : T' < t := (one_div_lt_one_div ht hT'pos).mp ht_lt
    have htV : t ∈ V := hTV t ((le_max_left T 1).trans hTt.le)
    exact Metric.mem_ball.mp (hsub ⟨hνU, htV⟩)
  · intro hεδ
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hbound⟩ := hεδ ε hε
    refine Filter.mem_prod_iff.mpr ⟨Set.Ioi (0 : ℝ) ∩ Metric.ball (0 : ℝ) δ,
      inter_mem_nhdsWithin (Set.Ioi (0 : ℝ)) (Metric.ball_mem_nhds (0 : ℝ) hδ),
      Set.Ioi (1 / δ), Filter.Ioi_mem_atTop (1 / δ), ?_⟩
    rintro ⟨ν, t⟩ ⟨⟨hνpos, hνball⟩, htIoi⟩
    have hνlt : ν < δ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hνpos] at hνball
      exact hνball
    have htpos : 0 < t := (div_pos zero_lt_one hδ).trans htIoi
    have htinv : 1 / t < δ := (div_lt_iff₀ htpos).mpr (by
      have h1 := (div_lt_iff₀ hδ).mp htIoi
      linarith)
    exact Metric.mem_ball.mpr (hbound ν hνpos t htpos hνlt htinv)

/-- Explicit parameterization $t \mapsto (\omega / t, t)$ converges to `turbulentPathFilter om` as
$t \to +\infty$ for every $\omega > 0$. -/
theorem tendsto_curve_turbulentPathFilter {om : ℝ} (hom : 0 < om) :
    Tendsto (fun t : ℝ ↦ (om / t, t)) atTop (turbulentPathFilter om) := by
  rw [turbulentPathFilter_def, turbulentDoubleFilter_def, tendsto_inf, tendsto_principal]
  refine ⟨Tendsto.prodMk ?_ tendsto_id, ?_⟩
  · exact tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_id,
      (eventually_gt_atTop 0).mono fun t ht ↦ div_pos hom ht⟩
  · exact (eventually_gt_atTop 0).mono fun t ht ↦
      ⟨div_pos hom ht, ht, mul_div_cancel₀ om ht.ne'⟩

/-- For every $\omega > 0$, the path filter `turbulentPathFilter om` is nontrivial (`NeBot`), so
limits along $\Gamma_\omega$ are non-vacuous and unique. -/
theorem neBot_turbulentPathFilter {om : ℝ} (hom : 0 < om) :
    Filter.NeBot (turbulentPathFilter om) :=
  (tendsto_curve_turbulentPathFilter hom).neBot

/-- `turbulentDoubleFilter` is nontrivial (`NeBot`). -/
theorem neBot_turbulentDoubleFilter : Filter.NeBot turbulentDoubleFilter :=
  (neBot_turbulentPathFilter zero_lt_one).mono (turbulentPathFilter_le_doubleFilter 1)

/-- For $\omega \le 0$, the path $\Gamma_\omega$ is empty and `turbulentPathFilter om = ⊥`. -/
theorem turbulentPathFilter_eq_bot_of_nonpos {om : ℝ} (hom : om ≤ 0) :
    turbulentPathFilter om = ⊥ := by
  have hempty : reynoldsTimePath om = ∅ := by
    ext ⟨ν, t⟩
    simp only [mem_reynoldsTimePath_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hν ht heq
    linarith [mul_pos ht hν]
  rw [turbulentPathFilter_def, hempty, principal_empty, inf_bot_eq]

/-- General obstruction to a double limit: if $F : \mathbb{R} \times \mathbb{R} \to E$ has distinct
limits along $\Gamma_{\omega_1}$ and $\Gamma_{\omega_2}$ for some $\omega_1, \omega_2 > 0$, then
$\lim_{(\nu, 1/t) \to (0, 0)} F(\nu, t)$ does not exist in any T2 topological space $E$. -/
theorem not_exists_doubleLimit_of_ne_pathLimits {E : Type*} [TopologicalSpace E] [T2Space E]
    {F : ℝ × ℝ → E} {om₁ om₂ : ℝ} {L₁ L₂ : E}
    (hom₁ : 0 < om₁) (hom₂ : 0 < om₂)
    (h₁ : Tendsto F (turbulentPathFilter om₁) (𝓝 L₁))
    (h₂ : Tendsto F (turbulentPathFilter om₂) (𝓝 L₂))
    (hne : L₁ ≠ L₂) :
    ¬ ∃ L : E, Tendsto F turbulentDoubleFilter (𝓝 L) := by
  rintro ⟨L, hL⟩
  have hc₁ := tendsto_curve_turbulentPathFilter hom₁
  have hc₂ := tendsto_curve_turbulentPathFilter hom₂
  have hL₁ : L₁ = L := tendsto_nhds_unique (h₁.comp hc₁)
    ((hL.mono_left (turbulentPathFilter_le_doubleFilter om₁)).comp hc₁)
  have hL₂ : L₂ = L := tendsto_nhds_unique (h₂.comp hc₂)
    ((hL.mono_left (turbulentPathFilter_le_doubleFilter om₂)).comp hc₂)
  exact hne (hL₁.trans hL₂.symm)

/-! ### 2. Path Limit and Double-Limit Non-Existence for $\mathbb{X}_{NS}^{2R}$ -/

/-- Planar radial heat-convolved limit potential $\Phi_l(y) = (G_\omega \star \Phi(\|\cdot\|))(y)$
along $\Gamma_\omega$. -/
def cyl2RLimitPotential (om : ℝ) (Φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (TauCeti.heatKernel om ⋆ planarRadialLift Φ) y

theorem cyl2RLimitPotential_def (om : ℝ) (Φ : ℝ → ℝ) :
    cyl2RLimitPotential om Φ = TauCeti.heatKernel om ⋆ planarRadialLift Φ := by rfl

@[simp, grind =]
theorem cyl2RLimitPotential_apply (om : ℝ) (Φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cyl2RLimitPotential om Φ y = (TauCeti.heatKernel om ⋆ planarRadialLift Φ) y := by rfl

/-- Explicit Gaussian integral representation of the path-limit potential
$\Phi_l(y) = (4\pi\omega)^{-1} \int_{\mathbb{R}^2} \exp(-|z|^2 / (4\omega)) \Phi(|y - z|) \, dz$. -/
theorem cyl2RLimitPotential_eq_integral (om : ℝ) (Φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cyl2RLimitPotential om Φ y =
      (1 / (4 * Real.pi * om)) *
        ∫ z : EuclideanSpace ℝ (Fin 2), Real.exp (-‖z‖ ^ 2 / (4 * om)) * Φ ‖y - z‖ := by
  have heq := cyl2RHeatPotential_eq_of_mul_eq (ν := 1) (t := om) (om := om) Φ (mul_one om)
  have hint := cyl2RHeatPotential_eq_integral 1 om Φ y
  rw [heq, mul_one, ← cyl2RLimitPotential_def] at hint
  exact hint

/-- Path-limit steady Euler velocity field
$u_e = \{A \times \nabla\}\Phi_l + \{(A \times \nabla) \times \nabla\}\Psi_l$ for
$\mathbb{X}_{NS}^{2R}$ along $\Gamma_\omega$. -/
def cyl2RLimitVelocity (om a : ℝ) (Φ Ψ : ℝ → ℝ) : Vec3 → Vec3 :=
  cyl2RField a (cyl2RLimitPotential om Φ) (cyl2RLimitPotential om Ψ)

theorem cyl2RLimitVelocity_def (om a : ℝ) (Φ Ψ : ℝ → ℝ) :
    cyl2RLimitVelocity om a Φ Ψ =
      cyl2RField a (cyl2RLimitPotential om Φ) (cyl2RLimitPotential om Ψ) := by rfl

@[simp, grind =]
theorem cyl2RLimitVelocity_apply (om a : ℝ) (Φ Ψ : ℝ → ℝ) (x : Vec3) :
    cyl2RLimitVelocity om a Φ Ψ x =
      cyl2RField a (cyl2RLimitPotential om Φ) (cyl2RLimitPotential om Ψ) x := by rfl

/-- **Path-limit theorem for $\mathbb{X}_{NS}^{2R}$ along $\Gamma_\omega$:** for any $\omega > 0$,
axis amplitude $a \in \mathbb{R}$, and bounded measurable radial profiles $\Phi, \Psi$, the path
filter `turbulentPathFilter om` is nontrivial (`NeBot`) and the Navier–Stokes flow
$u_{ns}(\nu, t, x) \in \mathbb{X}_{NS}^{2R}$ converges along $\Gamma_\omega$ to
`cyl2RLimitVelocity om a Φ Ψ`, which belongs to $\mathbb{X}_E^{2R}$ and solves the global steady
Euler equations on $\mathbb{R}^3$. -/
theorem tendsto_cyl2RNSFlow_along_path {om : ℝ} (hom : 0 < om) (a : ℝ) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) (hΨ : IsBoundedMeasurableProfile Ψ) :
    Filter.NeBot (turbulentPathFilter om) ∧
      (∀ ν > 0, cyl2RNSFlow ν a Φ Ψ ∈ cyl2RNSClass ν a) ∧
      cyl2RLimitVelocity om a Φ Ψ ∈ cyl2REulerClass a ∧
      (∃ P : Vec3 → ℝ, IsSteadyEulerFlow (cyl2RLimitVelocity om a Φ Ψ) P) ∧
      ∀ x : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ cyl2RNSFlow p.1 a Φ Ψ (p.2, x))
          (turbulentPathFilter om) (𝓝 (cyl2RLimitVelocity om a Φ Ψ x)) := by
  have hmem_euler : cyl2RLimitVelocity om a Φ Ψ ∈ cyl2REulerClass a := by
    rw [cyl2RLimitVelocity_def, cyl2RLimitPotential_def, cyl2RLimitPotential_def]
    exact cyl2RField_heatKernel_mem_cyl2REulerClass hom a hΦ hΨ
  refine ⟨neBot_turbulentPathFilter hom,
    fun ν _ ↦ mem_cyl2RNSClass_iff.mpr ⟨Φ, Ψ, hΦ, hΨ, rfl⟩,
    hmem_euler, isSteadyEulerFlow_of_mem_cyl2REulerClass hmem_euler, fun x ↦ ?_⟩
  have hev : (fun p : ℝ × ℝ ↦ cyl2RNSFlow p.1 a Φ Ψ (p.2, x)) =ᶠ[turbulentPathFilter om]
      fun _ ↦ cyl2RLimitVelocity om a Φ Ψ x := by
    rw [turbulentPathFilter_def]
    refine Filter.mem_inf_of_right (Filter.mem_principal.mpr fun p hp ↦ ?_)
    rw [cyl2RLimitVelocity_apply, cyl2RLimitPotential_def, cyl2RLimitPotential_def]
    exact cyl2RNSFlow_eq_of_mul_eq a Φ Ψ hp.2.2 x
  exact tendsto_const_nhds.congr' hev.symm

/-- Degeneracy counterexample for $\mathbb{X}_{NS}^{2R}$: when $\Phi$ and $\Psi$ are constant
profiles ($c_1, c_2 \in \mathbb{R}$), the heat-convolved potentials are spatially constant, so
`cyl2RNSFlow ν a (fun _ ↦ c₁) (fun _ ↦ c₂) (t, x) = 0` for all $\nu, t > 0$ and the double limit
does exist (equal to $0$). -/
theorem exists_doubleLimit_cyl2RNSFlow_const (a c₁ c₂ : ℝ) (x : Vec3) :
    (∀ ν > 0, cyl2RNSFlow ν a (fun _ ↦ c₁) (fun _ ↦ c₂) ∈ cyl2RNSClass ν a) ∧
      ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ cyl2RNSFlow p.1 a (fun _ ↦ c₁) (fun _ ↦ c₂) (p.2, x))
          turbulentDoubleFilter (𝓝 L) := by
  refine ⟨fun ν _ ↦ mem_cyl2RNSClass_iff.mpr
    ⟨_, _, isBoundedMeasurableProfile_const c₁, isBoundedMeasurableProfile_const c₂, rfl⟩,
    0, ?_⟩
  have hconst_pot : ∀ (c ν t : ℝ), 0 < ν → 0 < t →
      cyl2RHeatPotential ν (fun _ ↦ c) t = fun _ ↦ c := fun c ν t hν ht ↦ by
    ext y
    have htν : 0 < t * ν := mul_pos ht hν
    have hint := TauCeti.integral_heatKernel (E := EuclideanSpace ℝ (Fin 2)) htν
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    have hpow : (4 * Real.pi * (t * ν)) ^ (-(2 : ℝ) / 2) = 1 / (4 * Real.pi * (t * ν)) := by
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, one_div]
    have hker : ∀ z : EuclideanSpace ℝ (Fin 2),
        (1 / (4 * Real.pi * (t * ν))) * Real.exp (-‖z‖ ^ 2 / (4 * (t * ν))) =
          TauCeti.heatKernel (t * ν) z := fun z ↦ by
      rw [TauCeti.heatKernel_apply, hfin, hpow]
    rw [cyl2RHeatPotential_eq_integral]
    simp_rw [mul_comm _ c, MeasureTheory.integral_const_mul]
    have hpull : (1 / (4 * Real.pi * (t * ν))) *
        (c * ∫ z : EuclideanSpace ℝ (Fin 2), Real.exp (-‖z‖ ^ 2 / (4 * (t * ν)))) =
        c * ∫ z : EuclideanSpace ℝ (Fin 2),
          (1 / (4 * Real.pi * (t * ν))) * Real.exp (-‖z‖ ^ 2 / (4 * (t * ν))) := by
      rw [MeasureTheory.integral_const_mul]; ring
    rw [hpull]
    simp_rw [hker]
    rw [hint, mul_one]
  have hev : (fun p : ℝ × ℝ ↦ cyl2RNSFlow p.1 a (fun _ ↦ c₁) (fun _ ↦ c₂) (p.2, x)) =ᶠ[
      turbulentDoubleFilter] fun _ ↦ (0 : Vec3) := by
    rw [turbulentDoubleFilter_def]
    refine Filter.Eventually.mono
      (Filter.prod_mem_prod (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)) (a := 0))
        (Filter.Ioi_mem_atTop (0 : ℝ))) ?_
    rintro ⟨ν, t⟩ ⟨hν, ht⟩
    dsimp only
    rw [cyl2RNSFlow_apply, hconst_pot c₁ ν t hν ht, hconst_pot c₂ ν t hν ht,
      cyl2RField_eq_coords a (differentiableAt_const c₁) (contDiffAt_const (c := c₂))]
    have hp1 : partialDeriv 1 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₁) (planarProj x) = 0 := by
      simp [partialDeriv_apply]
    have hp0 : partialDeriv 0 (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₁) (planarProj x) = 0 := by
      simp [partialDeriv_apply]
    have hlap : Δ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c₂) (planarProj x) = 0 := by simp
    rw [hp1, hp0, hlap]
    ext i; fin_cases i <;> simp
  exact tendsto_const_nhds.congr' hev.symm

/-- **General repaired double-limit non-existence for $\mathbb{X}_{NS}^{2R}$:**
for any bounded measurable radial profiles $\Phi, \Psi$, axis amplitude $a \in \mathbb{R}$, and
point $x \in \mathbb{R}^3$, if two positive path parameters $\omega_1, \omega_2 > 0$ yield
distinct path-limit velocities
`cyl2RLimitVelocity om₁ a Φ Ψ x ≠ cyl2RLimitVelocity om₂ a Φ Ψ x`, then the joint double limit of
`cyl2RNSFlow` as $(\nu, 1 / t) \to (0, 0)$ at $x$ does not exist. -/
theorem not_exists_doubleLimit_cyl2RNSFlow_of_ne_pathLimits {om₁ om₂ : ℝ}
    (hom₁ : 0 < om₁) (hom₂ : 0 < om₂) (a : ℝ) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) (hΨ : IsBoundedMeasurableProfile Ψ) {x : Vec3}
    (hne : cyl2RLimitVelocity om₁ a Φ Ψ x ≠ cyl2RLimitVelocity om₂ a Φ Ψ x) :
    (∀ ν > 0, cyl2RNSFlow ν a Φ Ψ ∈ cyl2RNSClass ν a) ∧
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ cyl2RNSFlow p.1 a Φ Ψ (p.2, x))
          turbulentDoubleFilter (𝓝 L) :=
  ⟨(tendsto_cyl2RNSFlow_along_path hom₁ a hΦ hΨ).2.1,
    not_exists_doubleLimit_of_ne_pathLimits hom₁ hom₂
      ((tendsto_cyl2RNSFlow_along_path hom₁ a hΦ hΨ).2.2.2.2 x)
      ((tendsto_cyl2RNSFlow_along_path hom₂ a hΦ hΨ).2.2.2.2 x) hne⟩

/-- **Non-existence of the double limit for $\mathbb{X}_{NS}^{2R}$ (Gaussian witness):**
for every nonzero axis $a \neq 0$, the smooth radial Gaussian flow
`cyl2RNSFlow ν a cyl2RGaussianProfile 0` belongs to $\mathbb{X}_{NS}^{2R}$, converges along every
path $\Gamma_\omega$ ($\omega > 0$) to an explicit steady Euler flow in $\mathbb{X}_E^{2R}$, and
has no double limit as $(\nu, 1 / t) \to (0, 0)$ at $x_0 = (1, 0, 0)$. -/
theorem not_exists_doubleLimit_cyl2RNSFlow_gaussian {a : ℝ} (ha : a ≠ 0) :
    let x₀ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
    (∀ ν > 0, cyl2RNSFlow ν a cyl2RGaussianProfile (fun _ ↦ 0) ∈ cyl2RNSClass ν a) ∧
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ cyl2RNSFlow p.1 a cyl2RGaussianProfile (fun _ ↦ 0) (p.2, x₀))
          turbulentDoubleFilter (𝓝 L) := by
  intro x₀
  have hΦ := isBoundedMeasurableProfile_cyl2RGaussianProfile
  have hΨ := isBoundedMeasurableProfile_const (0 : ℝ)
  refine not_exists_doubleLimit_cyl2RNSFlow_of_ne_pathLimits (om₁ := 1) (om₂ := 3) zero_lt_one
    (by norm_num) a hΦ hΨ fun heq ↦ ?_
  have hpot_zero : ∀ om : ℝ,
      cyl2RLimitPotential om (fun _ ↦ 0) = fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ) := fun om ↦ by
    ext y; rw [cyl2RLimitPotential_eq_integral]; simp
  have hpot_gauss : ∀ {om : ℝ}, 0 < om →
      cyl2RLimitPotential om cyl2RGaussianProfile =
        (TauCeti.heatKernel (om + 1) : EuclideanSpace ℝ (Fin 2) → ℝ) := fun {om} hom ↦ by
    rw [cyl2RLimitPotential_def]
    have h1 := cyl2RHeatPotential_eq_of_mul_eq (ν := 1) (t := om) (om := om)
      cyl2RGaussianProfile (mul_one om)
    have h2 := cyl2RHeatPotential_gaussianProfile (ν := 1) (t := om) (by linarith)
    rw [mul_one] at h2
    exact h1.symm.trans h2
  have hcoord1 : ∀ {om : ℝ}, 0 < om →
      cyl2RLimitVelocity om a cyl2RGaussianProfile (fun _ ↦ 0) x₀ 1 =
        -(a / (8 * Real.pi * (om + 1) ^ 2)) * Real.exp (-1 / (4 * (om + 1))) := fun {om} hom ↦ by
    have hτ : 0 < om + 1 := by linarith
    have hsm : ContDiff ℝ ∞ (TauCeti.heatKernel (om + 1) : EuclideanSpace ℝ (Fin 2) → ℝ) :=
      TauCeti.contDiff_heatKernel (om + 1)
    rw [cyl2RLimitVelocity_apply, hpot_gauss hom, hpot_zero om,
      cyl2RField_eq_coords a (hsm.differentiable (by simp) (planarProj x₀))
        (contDiffAt_const (c := (0 : ℝ)))]
    change a * partialDeriv 0 (TauCeti.heatKernel (om + 1)) (planarProj x₀) = _
    have hx₀_0 : planarProj x₀ 0 = 1 := by simp [x₀]
    have hx₀_norm : ‖planarProj x₀‖ ^ 2 = 1 := by rw [norm_planarProj_sq]; simp [x₀]
    have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
    have hpow : (4 * Real.pi * (om + 1)) ^ (-(2 : ℝ) / 2) = (4 * Real.pi * (om + 1))⁻¹ := by
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [partialDeriv_zero_heatKernel_2d hτ, hx₀_0, TauCeti.heatKernel_apply, hfin, hpow, hx₀_norm]
    field_simp [hτ.ne', Real.pi_ne_zero]
    ring
  have hc_eq : cyl2RLimitVelocity 1 a cyl2RGaussianProfile (fun _ ↦ 0) x₀ 1 =
      cyl2RLimitVelocity 3 a cyl2RGaussianProfile (fun _ ↦ 0) x₀ 1 :=
    congrArg (fun v : Vec3 ↦ v 1) heq
  rw [hcoord1 zero_lt_one, hcoord1 (by norm_num)] at hc_eq
  have hnum1 : -(a / (8 * Real.pi * (1 + 1 : ℝ) ^ 2)) = -(a / (32 * Real.pi)) := by ring
  have hnum3 : -(a / (8 * Real.pi * (3 + 1 : ℝ) ^ 2)) = -(a / (128 * Real.pi)) := by ring
  have hexp1 : (-1 : ℝ) / (4 * (1 + 1)) = -(1 / 16) + -(1 / 16) := by norm_num
  have hexp3 : (-1 : ℝ) / (4 * (3 + 1)) = -(1 / 16) := by norm_num
  rw [hnum1, hnum3, hexp1, hexp3, Real.exp_add] at hc_eq
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have he_ne : Real.exp (-(1 / 16 : ℝ)) ≠ 0 := Real.exp_ne_zero _
  field_simp [hpi, ha, he_ne] at hc_eq
  have hbound : (-(1 / 16) : ℝ) + 1 ≤ Real.exp (-(1 / 16 : ℝ)) :=
    Real.add_one_le_exp (-(1 / 16 : ℝ))
  linarith

/-! ### 3. Master Theorems for Exponential-Decay Beltrami Families -/

/-- **Master path-limit theorem for viscous Beltrami flows:** for any $\omega \in \mathbb{R}$,
$\lambda \in \mathbb{R}$, and spatial field $u_0 : \mathbb{R}^3 \to \mathbb{R}^3$, the viscous
evolution $u_\nu(t, x) = e^{-\nu \lambda^2 t} u_0(x)$ is constant along $\Gamma_\omega$ with value
$e^{-\omega \lambda^2} u_0(x)$, hence converges along `turbulentPathFilter om` to
$e^{-\omega \lambda^2} u_0(x)$, which stays inside any linear subspace $S$ containing $u_0$. -/
theorem tendsto_exp_beltrami_along_path (om lam : ℝ) (u₀ : Vec3 → Vec3) :
    (∀ p ∈ reynoldsTimePath om, ∀ x : Vec3,
      Real.exp (-p.1 * lam ^ 2 * p.2) • u₀ x = Real.exp (-om * lam ^ 2) • u₀ x) ∧
    (∀ (S : Submodule ℝ (Vec3 → Vec3)), u₀ ∈ S →
      (fun x ↦ Real.exp (-om * lam ^ 2) • u₀ x) ∈ S) ∧
    ∀ x : Vec3,
      Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * lam ^ 2 * p.2) • u₀ x)
        (turbulentPathFilter om) (𝓝 (Real.exp (-om * lam ^ 2) • u₀ x)) := by
  have hpath : ∀ p ∈ reynoldsTimePath om, ∀ x : Vec3,
      Real.exp (-p.1 * lam ^ 2 * p.2) • u₀ x = Real.exp (-om * lam ^ 2) • u₀ x := by
    intro p hp x
    have hmul : -p.1 * lam ^ 2 * p.2 = -(p.2 * p.1) * lam ^ 2 := by ring
    rw [hmul, hp.2.2, neg_mul]
  refine ⟨hpath, fun S hu₀ ↦ S.smul_mem (Real.exp (-om * lam ^ 2)) hu₀, fun x ↦ ?_⟩
  have hev : (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * lam ^ 2 * p.2) • u₀ x) =ᶠ[turbulentPathFilter om]
      fun _ ↦ Real.exp (-om * lam ^ 2) • u₀ x := by
    rw [turbulentPathFilter_def]
    exact Filter.mem_inf_of_right (Filter.mem_principal.mpr fun p hp ↦ hpath p hp x)
  exact tendsto_const_nhds.congr' hev.symm

/-- **Sharp double-limit dichotomy for viscous Beltrami flows:** for any $\lambda \in \mathbb{R}$,
$u_0 : \mathbb{R}^3 \to \mathbb{R}^3$, and $x \in \mathbb{R}^3$, the double limit
$\lim_{(\nu, 1/t) \to (0, 0)} e^{-\nu \lambda^2 t} u_0(x)$ exists if and only if $\lambda = 0$ or
$u_0(x) = 0$. -/
theorem exists_doubleLimit_exp_beltrami_iff (lam : ℝ) (u₀ : Vec3 → Vec3) (x : Vec3) :
    (∃ L : Vec3,
      Tendsto (fun p : ℝ × ℝ ↦ Real.exp (-p.1 * lam ^ 2 * p.2) • u₀ x)
        turbulentDoubleFilter (𝓝 L)) ↔
      lam = 0 ∨ u₀ x = 0 := by
  constructor
  · intro hL
    by_contra hnot
    push Not at hnot
    obtain ⟨hlam, hu₀⟩ := hnot
    have h1 := (tendsto_exp_beltrami_along_path 1 lam u₀).2.2 x
    have h2 := (tendsto_exp_beltrami_along_path 2 lam u₀).2.2 x
    refine not_exists_doubleLimit_of_ne_pathLimits zero_lt_one zero_lt_two h1 h2 (fun heq ↦ ?_) hL
    have hsub : (Real.exp (-1 * lam ^ 2) - Real.exp (-2 * lam ^ 2)) • u₀ x = 0 := by
      rw [sub_smul, heq, sub_self]
    rcases smul_eq_zero.mp hsub with hscalar | hvec
    · have hexp_eq : Real.exp (-1 * lam ^ 2) = Real.exp (-2 * lam ^ 2) := sub_eq_zero.mp hscalar
      have harg_eq : -1 * lam ^ 2 = -2 * lam ^ 2 := Real.exp_injective hexp_eq
      have hsq : lam ^ 2 = 0 := by linarith
      exact hlam (sq_eq_zero_iff.mp hsq)
    · exact hu₀ hvec
  · rintro (rfl | hx0)
    · refine ⟨u₀ x, ?_⟩
      simpa using (tendsto_const_nhds (x := u₀ x) (f := turbulentDoubleFilter))
    · refine ⟨0, ?_⟩
      simpa [hx0] using (tendsto_const_nhds (x := (0 : Vec3)) (f := turbulentDoubleFilter))

/-! ### 4. Turbulent Solution Classes $\mathbb{X}_{NS}$, $\mathbb{X}^s_{NS}$, $\mathbb{Y}_{NS}$,
and $\mathbb{Z}_{NS}$ -/

/-- Parameterized radial Navier–Stokes flow in $X_{ns\lambda} \subseteq \mathbb{X}_{NS}$ with
amplitudes $\alpha, \beta \in \mathbb{R}$. -/
def radialTurbulentFlow (A : Vec3) (lam α β ν : ℝ) : ℝ × Vec3 → Vec3 :=
  α • radialNSSinGen ν A lam + β • radialNSCosGen ν A lam

theorem radialTurbulentFlow_def (A : Vec3) (lam α β ν : ℝ) :
    radialTurbulentFlow A lam α β ν =
      α • radialNSSinGen ν A lam + β • radialNSCosGen ν A lam := by rfl

@[simp, grind =]
theorem radialTurbulentFlow_apply (A : Vec3) (lam α β ν : ℝ) (p : ℝ × Vec3) :
    radialTurbulentFlow A lam α β ν p =
      Real.exp (-ν * lam ^ 2 * p.1) •
        (α • radialEulerSinGen A lam p.2 + β • radialEulerCosGen A lam p.2) := by
  rw [radialTurbulentFlow_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    radialNSSinGen_apply, radialNSCosGen_apply, smul_add, smul_comm α, smul_comm β]

/-- Path-limit steady Euler field in $X_{e\lambda} \subseteq \mathbb{X}_E$ along $\Gamma_\omega$. -/
def radialTurbulentLimit (om : ℝ) (A : Vec3) (lam α β : ℝ) : Vec3 → Vec3 :=
  Real.exp (-om * lam ^ 2) • (α • radialEulerSinGen A lam + β • radialEulerCosGen A lam)

theorem radialTurbulentLimit_def (om : ℝ) (A : Vec3) (lam α β : ℝ) :
    radialTurbulentLimit om A lam α β =
      Real.exp (-om * lam ^ 2) •
        (α • radialEulerSinGen A lam + β • radialEulerCosGen A lam) := by rfl

@[simp, grind =]
theorem radialTurbulentLimit_apply (om : ℝ) (A : Vec3) (lam α β : ℝ) (x : Vec3) :
    radialTurbulentLimit om A lam α β x =
      Real.exp (-om * lam ^ 2) •
        (α • radialEulerSinGen A lam x + β • radialEulerCosGen A lam x) := by rfl

/-- **Path-limit theorem for $\mathbb{X}_{NS}$ along $\Gamma_\omega$:** for every $A \in
\mathbb{R}^3$, $\lambda, \alpha, \beta \in \mathbb{R}$, and $\omega > 0$, `turbulentPathFilter om`
is nontrivial (`NeBot`), `radialTurbulentFlow` belongs to $X_{ns\lambda} \subseteq \mathbb{X}_{NS}$,
solves the Navier–Stokes equations on $\mathbb{R} \times (\mathbb{R}^3 \setminus \{0\})$, and
converges along $\Gamma_\omega$ to `radialTurbulentLimit om A lam α β` in the linear space
$X_{e\lambda} \subseteq \mathbb{X}_E$ (which solves steady Euler on $\mathbb{R}^3 \setminus
\{0\}$). -/
theorem tendsto_radialTurbulentFlow_along_path {om : ℝ} (hom : 0 < om) (A : Vec3)
    (lam α β : ℝ) :
    let u_e := radialTurbulentLimit om A lam α β
    Filter.NeBot (turbulentPathFilter om) ∧
      (∀ ν : ℝ, radialTurbulentFlow A lam α β ν ∈ radialNSSubspace ν A lam) ∧
      (∀ ν : ℝ, radialTurbulentFlow A lam α β ν ∈ radialNSClass ν A) ∧
      u_e ∈ radialEulerSubspace A lam ∧
      u_e ∈ radialEulerClass A ∧
      IsSteadyEulerFlowOn puncturedVec3 u_e (symplecticBeltramiPressure u_e) ∧
      ∀ x : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ radialTurbulentFlow A lam α β p.1 (p.2, x))
          (turbulentPathFilter om) (𝓝 (u_e x)) := by
  intro u_e
  let u₀ : Vec3 → Vec3 := α • radialEulerSinGen A lam + β • radialEulerCosGen A lam
  have hu₀_mem : u₀ ∈ radialEulerSubspace A lam :=
    (mem_radialEulerSubspace_iff A lam u₀).mpr ⟨α, β, rfl⟩
  have hue_mem : u_e ∈ radialEulerSubspace A lam := by
    rw [show u_e = Real.exp (-om * lam ^ 2) • u₀ from radialTurbulentLimit_def om A lam α β]
    exact (radialEulerSubspace A lam).smul_mem (Real.exp (-om * lam ^ 2)) hu₀_mem
  have hns_mem : ∀ ν : ℝ, radialTurbulentFlow A lam α β ν ∈ radialNSSubspace ν A lam := fun ν ↦
    (mem_radialNSSubspace_iff ν A lam _).mpr ⟨α, β, radialTurbulentFlow_def A lam α β ν⟩
  refine ⟨neBot_turbulentPathFilter hom, hns_mem,
    fun ν ↦ (mem_radialNSClass_iff ν A _).mpr ⟨lam, hns_mem ν⟩,
    hue_mem, (mem_radialEulerClass_iff A u_e).mpr ⟨lam, hue_mem⟩,
    isSteadyEulerFlowOn_of_mem_radialEulerSubspace A lam hue_mem, fun x ↦ ?_⟩
  simpa only [radialTurbulentFlow_apply, u_e, radialTurbulentLimit_apply,
    Pi.add_apply, Pi.smul_apply, u₀] using
    (tendsto_exp_beltrami_along_path om lam u₀).2.2 x

/-- **Repaired double-limit non-existence for $\mathbb{X}_{NS}$ (with inhabited witness):**
for $\lambda \neq 0$, the double limit of `radialTurbulentFlow A lam α β` at $x$ fails to exist
whenever $(\alpha u_{\sin} + \beta u_{\cos})(x) \neq 0$; and for every $A \neq 0$, $\lambda \neq 0$,
there exists $x \in \mathbb{R}^3 \setminus \{0\}$ where the sine mode ($\alpha = 1, \beta = 0$) has
no double limit. -/
theorem not_exists_doubleLimit_radialTurbulentFlow {A : Vec3} {lam : ℝ} (hlam : lam ≠ 0) :
    (∀ {α β : ℝ} {x : Vec3},
      (α • radialEulerSinGen A lam x + β • radialEulerCosGen A lam x) ≠ 0 →
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ radialTurbulentFlow A lam α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L)) ∧
    (A ≠ 0 → ∃ x ∈ puncturedVec3,
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ radialTurbulentFlow A lam 1 0 p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L)) := by
  have hmain : ∀ {α β : ℝ} {x : Vec3},
      (α • radialEulerSinGen A lam x + β • radialEulerCosGen A lam x) ≠ 0 →
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ radialTurbulentFlow A lam α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L) := by
    intro α β x hne hL
    have hiff := exists_doubleLimit_exp_beltrami_iff lam
      (α • radialEulerSinGen A lam + β • radialEulerCosGen A lam) x
    have hdisj := hiff.mp (by
      simpa only [radialTurbulentFlow_apply, Pi.add_apply, Pi.smul_apply] using hL)
    exact hdisj.elim hlam hne
  refine ⟨hmain, fun hA ↦ ?_⟩
  obtain ⟨x, hx_mem, hx_ne⟩ := exists_mem_puncturedVec3_radialEulerSinGen_ne_zero hA hlam
  exact ⟨x, hx_mem, hmain (by simpa using hx_ne)⟩

/-- Parameterized globally smooth radial Navier–Stokes flow in $X^s_{ns\lambda} \subseteq
\mathbb{X}^s_{NS}$. -/
def smoothRadialTurbulentFlow (A : Vec3) (lam α ν : ℝ) : ℝ × Vec3 → Vec3 :=
  α • smoothRadialNSGen ν A lam

theorem smoothRadialTurbulentFlow_def (A : Vec3) (lam α ν : ℝ) :
    smoothRadialTurbulentFlow A lam α ν = α • smoothRadialNSGen ν A lam := by rfl

@[simp, grind =]
theorem smoothRadialTurbulentFlow_apply (A : Vec3) (lam α ν : ℝ) (p : ℝ × Vec3) :
    smoothRadialTurbulentFlow A lam α ν p =
      Real.exp (-ν * lam ^ 2 * p.1) • (α • smoothRadialEulerGen A lam p.2) := by
  rw [smoothRadialTurbulentFlow_def, Pi.smul_apply, smoothRadialNSGen_apply,
    symplecticBeltramiFlow_eq_exp_smul, ← smoothRadialEulerGen_apply, smul_comm]

/-- Path-limit globally smooth steady Euler field in $X^s_{e\lambda} \subseteq \mathbb{X}^s_E$. -/
def smoothRadialTurbulentLimit (om : ℝ) (A : Vec3) (lam α : ℝ) : Vec3 → Vec3 :=
  (Real.exp (-om * lam ^ 2) * α) • smoothRadialEulerGen A lam

theorem smoothRadialTurbulentLimit_def (om : ℝ) (A : Vec3) (lam α : ℝ) :
    smoothRadialTurbulentLimit om A lam α =
      (Real.exp (-om * lam ^ 2) * α) • smoothRadialEulerGen A lam := by rfl

@[simp, grind =]
theorem smoothRadialTurbulentLimit_apply (om : ℝ) (A : Vec3) (lam α : ℝ) (x : Vec3) :
    smoothRadialTurbulentLimit om A lam α x =
      Real.exp (-om * lam ^ 2) • (α • smoothRadialEulerGen A lam x) := by
  rw [smoothRadialTurbulentLimit_def, Pi.smul_apply, mul_smul]

/-- **Path-limit theorem for $\mathbb{X}^s_{NS}$ along $\Gamma_\omega$:** for every $\omega > 0$,
`turbulentPathFilter om` is nontrivial (`NeBot`), `smoothRadialTurbulentFlow` belongs to
$X^s_{ns\lambda} \subseteq \mathbb{X}^s_{NS}$, solves the global Navier–Stokes equations on
$\mathbb{R} \times \mathbb{R}^3$, and converges along $\Gamma_\omega$ to
`smoothRadialTurbulentLimit om A lam α` in
$X^s_{e\lambda} \subseteq \mathbb{X}^s_E \subseteq H^\infty_{\mathrm{loc}}(\mathbb{R}^3)$. -/
theorem tendsto_smoothRadialTurbulentFlow_along_path {om : ℝ} (hom : 0 < om) (A : Vec3)
    (lam α : ℝ) :
    let u_e := smoothRadialTurbulentLimit om A lam α
    Filter.NeBot (turbulentPathFilter om) ∧
      (∀ ν : ℝ, smoothRadialTurbulentFlow A lam α ν ∈ smoothRadialNSSubspace ν A lam) ∧
      (∀ ν : ℝ, smoothRadialTurbulentFlow A lam α ν ∈ smoothRadialNSClass ν A) ∧
      u_e ∈ smoothRadialEulerSubspace A lam ∧
      u_e ∈ smoothRadialEulerClass A ∧
      ContDiff ℝ ∞ u_e ∧
      IsSteadyEulerFlow u_e (symplecticBeltramiPressure u_e) ∧
      ∀ x : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ smoothRadialTurbulentFlow A lam α p.1 (p.2, x))
          (turbulentPathFilter om) (𝓝 (u_e x)) := by
  intro u_e
  have hns_mem : ∀ ν : ℝ, smoothRadialTurbulentFlow A lam α ν ∈ smoothRadialNSSubspace ν A lam :=
    fun ν ↦ (mem_smoothRadialNSSubspace_iff ν A lam _).mpr
      ⟨α, smoothRadialTurbulentFlow_def A lam α ν⟩
  have hue_sub : u_e ∈ smoothRadialEulerSubspace A lam :=
    (mem_smoothRadialEulerSubspace_iff A lam u_e).mpr
      ⟨Real.exp (-om * lam ^ 2) * α, smoothRadialTurbulentLimit_def om A lam α⟩
  have hue_cls : u_e ∈ smoothRadialEulerClass A :=
    (mem_smoothRadialEulerClass_iff A u_e).mpr ⟨lam, hue_sub⟩
  refine ⟨neBot_turbulentPathFilter hom, hns_mem,
    fun ν ↦ (mem_smoothRadialNSClass_iff ν A _).mpr ⟨lam, hns_mem ν⟩,
    hue_sub, hue_cls, contDiff_of_mem_smoothRadialEulerClass hue_cls,
    isSteadyEulerFlow_of_mem_smoothRadialEulerSubspace A lam hue_sub, fun x ↦ ?_⟩
  simpa only [smoothRadialTurbulentFlow_apply, u_e, smoothRadialTurbulentLimit_apply,
    Pi.smul_apply] using
    (tendsto_exp_beltrami_along_path om lam (α • smoothRadialEulerGen A lam)).2.2 x

/-- **Non-existence of the double limit for $\mathbb{X}^s_{NS}$ at the origin:** for every
$A \neq 0$, $\lambda \neq 0$, and $\alpha \neq 0$, the globally smooth flow
`smoothRadialTurbulentFlow A lam α` has nonzero origin value $\frac{2}{3} \alpha \lambda^3 A \neq 0$
at $t = 0$, and its double limit at $x = 0$ as $(\nu, 1 / t) \to (0, 0)$ does not exist. -/
theorem not_exists_doubleLimit_smoothRadialTurbulentFlow_zero {A : Vec3} (hA : A ≠ 0)
    {lam α : ℝ} (hlam : lam ≠ 0) (hα : α ≠ 0) :
    ¬ ∃ L : Vec3,
      Tendsto (fun p : ℝ × ℝ ↦ smoothRadialTurbulentFlow A lam α p.1 (p.2, 0))
        turbulentDoubleFilter (𝓝 L) := by
  intro hL
  have hiff := exists_doubleLimit_exp_beltrami_iff lam (α • smoothRadialEulerGen A lam) 0
  have hdisj := hiff.mp (by
    simpa only [smoothRadialTurbulentFlow_apply, Pi.smul_apply] using hL)
  rcases hdisj with rfl | h0
  · exact hlam rfl
  · rw [Pi.smul_apply, smoothRadialEulerGen_zero, smul_smul] at h0
    rcases smul_eq_zero.mp h0 with hscalar | hA0
    · exact mul_ne_zero hα (mul_ne_zero (by norm_num) (pow_ne_zero 3 hlam)) hscalar
    · exact hA hA0

/-- Parameterized cylindrical disc Navier–Stokes flow in $Y^{ns}_{j\eta}$. -/
def discTurbulentFlow (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η α β ν : ℝ) :
    ℝ × Vec3 → Vec3 :=
  α • discNSModeSin ν a W lam η + β • discNSModeCos ν a W lam η

theorem discTurbulentFlow_def (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η α β ν : ℝ) :
    discTurbulentFlow a W lam η α β ν =
      α • discNSModeSin ν a W lam η + β • discNSModeCos ν a W lam η := by rfl

@[simp, grind =]
theorem discTurbulentFlow_apply (a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η α β ν : ℝ)
    (p : ℝ × Vec3) :
    discTurbulentFlow a W lam η α β ν p =
      Real.exp (-ν * lam ^ 2 * p.1) •
        (α • discEulerModeSin a W lam η p.2 + β • discEulerModeCos a W lam η p.2) := by
  rw [discTurbulentFlow_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    discNSModeSin_apply, discNSModeCos_apply, smul_add, smul_comm α, smul_comm β]

/-- Path-limit cylindrical disc steady Euler field in $Y^e_{j\eta}$. -/
def discTurbulentLimit (om a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η α β : ℝ) :
    Vec3 → Vec3 :=
  Real.exp (-om * lam ^ 2) • (α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η)

theorem discTurbulentLimit_def (om a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η α β : ℝ) :
    discTurbulentLimit om a W lam η α β =
      Real.exp (-om * lam ^ 2) •
        (α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η) := by rfl

@[simp, grind =]
theorem discTurbulentLimit_apply (om a : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (lam η α β : ℝ)
    (x : Vec3) :
    discTurbulentLimit om a W lam η α β x =
      Real.exp (-om * lam ^ 2) •
        (α • discEulerModeSin a W lam η x + β • discEulerModeCos a W lam η x) := by rfl

/-- **Path-limit theorem for $\mathbb{Y}_{NS}$ along $\Gamma_\omega$:** for any radial disc
Dirichlet eigenmode $(W, \xi)$ on $D_0 = \{r < R_0\}$ with $\lambda^2 = \xi^2 + \eta^2$ and
$\omega > 0$, `turbulentPathFilter om` is nontrivial (`NeBot`) and `discTurbulentFlow` lies in
$Y^{ns}_{j\eta} \subseteq \mathbb{Y}_{NS}$ and converges along $\Gamma_\omega$ to
`discTurbulentLimit om a W lam η α β` in $Y^e_{j\eta} \subseteq \mathbb{Y}_E$, solving steady Euler
on `cylinderOverDisc R₀`. -/
theorem tendsto_discTurbulentFlow_along_path {om a R₀ xi η lam : ℝ} (hom : 0 < om)
    {W : EuclideanSpace ℝ (Fin 2) → ℝ} (hmode : IsRadialDiscDirichletMode R₀ xi W)
    (hlam : lam ^ 2 = xi ^ 2 + η ^ 2) (α β : ℝ) :
    let u_e := discTurbulentLimit om a W lam η α β
    Filter.NeBot (turbulentPathFilter om) ∧
      (∀ ν : ℝ, discTurbulentFlow a W lam η α β ν ∈ discNSSubspace ν a W lam η) ∧
      (∀ ν : ℝ, discTurbulentFlow a W lam η α β ν ∈ discNSClass ν a R₀) ∧
      u_e ∈ discEulerSubspace a W lam η ∧
      u_e ∈ discEulerClass a R₀ ∧
      (∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn (cylinderOverDisc R₀) u_e P) ∧
      ∀ x : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ discTurbulentFlow a W lam η α β p.1 (p.2, x))
          (turbulentPathFilter om) (𝓝 (u_e x)) := by
  intro u_e
  let u₀ : Vec3 → Vec3 := α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η
  have hu₀_sub : u₀ ∈ discEulerSubspace a W lam η :=
    mem_discEulerSubspace_iff.mpr ⟨α, β, rfl⟩
  have hue_sub : u_e ∈ discEulerSubspace a W lam η := by
    rw [show u_e = Real.exp (-om * lam ^ 2) • u₀ from discTurbulentLimit_def om a W lam η α β]
    exact (discEulerSubspace a W lam η).smul_mem (Real.exp (-om * lam ^ 2)) hu₀_sub
  have hue_cls : u_e ∈ discEulerClass a R₀ :=
    mem_discEulerClass.mpr ⟨xi, η, lam, W, hmode, hlam, hue_sub⟩
  have hns_sub : ∀ ν : ℝ, discTurbulentFlow a W lam η α β ν ∈ discNSSubspace ν a W lam η :=
    fun ν ↦ mem_discNSSubspace_iff.mpr ⟨u₀, hu₀_sub, funext fun p ↦ by
      rw [discTurbulentFlow_apply]; rfl⟩
  refine ⟨neBot_turbulentPathFilter hom, hns_sub,
    fun ν ↦ mem_discNSClass.mpr ⟨xi, η, lam, W, hmode, hlam, hns_sub ν⟩,
    hue_sub, hue_cls, isSteadyEulerFlowOn_of_mem_discEulerClass hue_cls, fun x ↦ ?_⟩
  simpa only [discTurbulentFlow_apply, u_e, discTurbulentLimit_apply,
    Pi.add_apply, Pi.smul_apply, u₀] using
    (tendsto_exp_beltrami_along_path om lam u₀).2.2 x

/-- **Non-existence of the double limit for $\mathbb{Y}_{NS}$ (with inhabited Bessel ground-state
witness):** because every disc Dirichlet eigenvalue satisfies $\xi > 0$, $\lambda^2 = \xi^2 +
\eta^2 > 0$ forces $\lambda \neq 0$ automatically, so the double limit fails at every point where
the spatial mode is nonzero; and for every $R_0 > 0$, $a \neq 0$, the radial Bessel ground state
provides a concrete flow in $\mathbb{Y}_{NS}$ with no double limit on $D_0 \times \mathbb{R}$. -/
theorem not_exists_doubleLimit_discTurbulentFlow {R₀ a : ℝ} (hR₀ : 0 < R₀) (ha : a ≠ 0) :
    (∀ {xi η lam α β : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3},
      IsRadialDiscDirichletMode R₀ xi W → lam ^ 2 = xi ^ 2 + η ^ 2 →
      (α • discEulerModeSin a W lam η x + β • discEulerModeCos a W lam η x) ≠ 0 →
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ discTurbulentFlow a W lam η α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L)) ∧
    ∃ (xi α β : ℝ) (W : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3),
      IsRadialDiscDirichletMode R₀ xi W ∧ x ∈ cylinderOverDisc R₀ ∧
      (∀ ν : ℝ, discTurbulentFlow a W xi 0 α β ν ∈ discNSClass ν a R₀) ∧
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ discTurbulentFlow a W xi 0 α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L) := by
  have hgen : ∀ {xi η lam α β : ℝ} {W : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3},
      IsRadialDiscDirichletMode R₀ xi W → lam ^ 2 = xi ^ 2 + η ^ 2 →
      (α • discEulerModeSin a W lam η x + β • discEulerModeCos a W lam η x) ≠ 0 →
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ discTurbulentFlow a W lam η α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L) := by
    intro xi η lam α β W x hmode hlam hne hL
    have hxi_pos : 0 < xi := (isRadialDiscDirichletMode_iff.mp hmode).1
    have hlam_ne : lam ≠ 0 := by
      intro h0; rw [h0] at hlam; nlinarith [sq_pos_of_pos hxi_pos, sq_nonneg η]
    have hiff := exists_doubleLimit_exp_beltrami_iff lam
      (α • discEulerModeSin a W lam η + β • discEulerModeCos a W lam η) x
    have hdisj := hiff.mp (by
      simpa only [discTurbulentFlow_apply, Pi.add_apply, Pi.smul_apply] using hL)
    exact hdisj.elim hlam_ne hne
  refine ⟨hgen, ?_⟩
  obtain ⟨xi, W, u₀, hmode, _hxi, hu₀_sub, _hu₀_cls, _, x, hx_mem, hx_ne⟩ :=
    exists_nontrivial_mem_discEulerClass hR₀ ha 1
  obtain ⟨α, β, rfl⟩ := mem_discEulerSubspace_iff.mp hu₀_sub
  exact ⟨xi, α, β, W, x, hmode, hx_mem,
    fun ν ↦ (tendsto_discTurbulentFlow_along_path zero_lt_one hmode (by ring) α β).2.2.1 ν,
    hgen hmode (by ring) hx_ne⟩

/-- Parameterized annular cylinder Navier–Stokes flow in $Z^{ns}_{j\eta}$. -/
def annulusTurbulentFlow (a : ℝ) (V : ℝ → ℝ) (lam η α β ν : ℝ) : ℝ × Vec3 → Vec3 :=
  α • annulusNSModeSin ν a V lam η + β • annulusNSModeCos ν a V lam η

theorem annulusTurbulentFlow_def (a : ℝ) (V : ℝ → ℝ) (lam η α β ν : ℝ) :
    annulusTurbulentFlow a V lam η α β ν =
      α • annulusNSModeSin ν a V lam η + β • annulusNSModeCos ν a V lam η := by rfl

@[simp, grind =]
theorem annulusTurbulentFlow_apply (a : ℝ) (V : ℝ → ℝ) (lam η α β ν : ℝ) (p : ℝ × Vec3) :
    annulusTurbulentFlow a V lam η α β ν p =
      Real.exp (-ν * lam ^ 2 * p.1) •
        (α • annulusEulerModeSin a V lam η p.2 + β • annulusEulerModeCos a V lam η p.2) := by
  rw [annulusTurbulentFlow_def, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    annulusNSModeSin_apply, annulusNSModeCos_apply, smul_add, smul_comm α, smul_comm β]

/-- Path-limit annular cylinder steady Euler field in $Z^e_{j\eta}$. -/
def annulusTurbulentLimit (om a : ℝ) (V : ℝ → ℝ) (lam η α β : ℝ) : Vec3 → Vec3 :=
  Real.exp (-om * lam ^ 2) • (α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η)

theorem annulusTurbulentLimit_def (om a : ℝ) (V : ℝ → ℝ) (lam η α β : ℝ) :
    annulusTurbulentLimit om a V lam η α β =
      Real.exp (-om * lam ^ 2) •
        (α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η) := by rfl

@[simp, grind =]
theorem annulusTurbulentLimit_apply (om a : ℝ) (V : ℝ → ℝ) (lam η α β : ℝ) (x : Vec3) :
    annulusTurbulentLimit om a V lam η α β x =
      Real.exp (-om * lam ^ 2) •
        (α • annulusEulerModeSin a V lam η x + β • annulusEulerModeCos a V lam η x) := by rfl

/-- **Path-limit theorem for $\mathbb{Z}_{NS}$ along $\Gamma_\omega$:** for any annular
Sturm–Liouville mode $(V, \zeta)$ on $0 < R_1 < R_2$ with $\lambda^2 = \zeta^2 + \eta^2$ and
$\omega > 0$, `turbulentPathFilter om` is nontrivial (`NeBot`) and `annulusTurbulentFlow` belongs
to $Z^{ns}_{j\eta} \subseteq \mathbb{Z}_{NS}$ and converges along $\Gamma_\omega$ to
`annulusTurbulentLimit om a V lam η α β` in $Z^e_{j\eta} \subseteq \mathbb{Z}_E$, solving steady
Euler on `cylinderOverAnnulus R₁ R₂`. -/
theorem tendsto_annulusTurbulentFlow_along_path {om a R₁ R₂ ζ η lam : ℝ} (hom : 0 < om)
    (hR₁ : 0 < R₁) {V : ℝ → ℝ} (hmode : IsAnnulusSLMode R₁ R₂ ζ V)
    (hlam : lam ^ 2 = ζ ^ 2 + η ^ 2) (α β : ℝ) :
    let u_e := annulusTurbulentLimit om a V lam η α β
    Filter.NeBot (turbulentPathFilter om) ∧
      (∀ ν : ℝ, annulusTurbulentFlow a V lam η α β ν ∈ annulusNSSubspace ν a V lam η) ∧
      (∀ ν : ℝ, annulusTurbulentFlow a V lam η α β ν ∈ annulusNSClass ν a R₁ R₂) ∧
      u_e ∈ annulusEulerSubspace a V lam η ∧
      u_e ∈ annulusEulerClass a R₁ R₂ ∧
      (∃ P : Vec3 → ℝ, IsSteadyEulerFlowOn (cylinderOverAnnulus R₁ R₂) u_e P) ∧
      ∀ x : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ annulusTurbulentFlow a V lam η α β p.1 (p.2, x))
          (turbulentPathFilter om) (𝓝 (u_e x)) := by
  intro u_e
  let u₀ : Vec3 → Vec3 := α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η
  have hu₀_sub : u₀ ∈ annulusEulerSubspace a V lam η :=
    mem_annulusEulerSubspace_iff.mpr ⟨α, β, rfl⟩
  have hue_sub : u_e ∈ annulusEulerSubspace a V lam η := by
    rw [show u_e = Real.exp (-om * lam ^ 2) • u₀ from annulusTurbulentLimit_def om a V lam η α β]
    exact (annulusEulerSubspace a V lam η).smul_mem (Real.exp (-om * lam ^ 2)) hu₀_sub
  have hue_cls : u_e ∈ annulusEulerClass a R₁ R₂ :=
    mem_annulusEulerClass.mpr ⟨ζ, η, lam, V, hmode, hlam, hue_sub⟩
  have hns_sub : ∀ ν : ℝ, annulusTurbulentFlow a V lam η α β ν ∈ annulusNSSubspace ν a V lam η :=
    fun ν ↦ mem_annulusNSSubspace_iff.mpr ⟨u₀, hu₀_sub, funext fun p ↦ by
      rw [annulusTurbulentFlow_apply]; rfl⟩
  refine ⟨neBot_turbulentPathFilter hom, hns_sub,
    fun ν ↦ mem_annulusNSClass.mpr ⟨ζ, η, lam, V, hmode, hlam, hns_sub ν⟩,
    hue_sub, hue_cls, isSteadyEulerFlowOn_of_mem_annulusEulerClass hR₁ hue_cls, fun x ↦ ?_⟩
  simpa only [annulusTurbulentFlow_apply, u_e, annulusTurbulentLimit_apply,
    Pi.add_apply, Pi.smul_apply, u₀] using
    (tendsto_exp_beltrami_along_path om lam u₀).2.2 x

/-- **Non-existence of the double limit for $\mathbb{Z}_{NS}$ (with inhabited Dirichlet annular
witness):** whenever $\lambda \neq 0$ and the spatial mode is nonzero at $x$, the double limit of
`annulusTurbulentFlow` does not exist; and for every $0 < R_1 < R_2$, $a \neq 0$, the Dirichlet
Sturm–Liouville ground state provides an inhabited flow in $\mathbb{Z}_{NS}$ with no double limit
on $\mathcal{R} \times \mathbb{R}$. -/
theorem not_exists_doubleLimit_annulusTurbulentFlow {R₁ R₂ a : ℝ} (hR₁ : 0 < R₁)
    (hR₁₂ : R₁ < R₂) (ha : a ≠ 0) :
    (∀ {lam η α β : ℝ} {V : ℝ → ℝ} {x : Vec3},
      lam ≠ 0 →
      (α • annulusEulerModeSin a V lam η x + β • annulusEulerModeCos a V lam η x) ≠ 0 →
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ annulusTurbulentFlow a V lam η α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L)) ∧
    ∃ (ζ α β : ℝ) (V : ℝ → ℝ) (x : Vec3),
      IsAnnulusSLMode R₁ R₂ ζ V ∧ 0 < ζ ∧ x ∈ cylinderOverAnnulus R₁ R₂ ∧
      (∀ ν : ℝ, annulusTurbulentFlow a V ζ 0 α β ν ∈ annulusNSClass ν a R₁ R₂) ∧
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ annulusTurbulentFlow a V ζ 0 α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L) := by
  have hgen : ∀ {lam η α β : ℝ} {V : ℝ → ℝ} {x : Vec3},
      lam ≠ 0 →
      (α • annulusEulerModeSin a V lam η x + β • annulusEulerModeCos a V lam η x) ≠ 0 →
      ¬ ∃ L : Vec3,
        Tendsto (fun p : ℝ × ℝ ↦ annulusTurbulentFlow a V lam η α β p.1 (p.2, x))
          turbulentDoubleFilter (𝓝 L) := by
    intro lam η α β V x hlam hne hL
    have hiff := exists_doubleLimit_exp_beltrami_iff lam
      (α • annulusEulerModeSin a V lam η + β • annulusEulerModeCos a V lam η) x
    have hdisj := hiff.mp (by
      simpa only [annulusTurbulentFlow_apply, Pi.add_apply, Pi.smul_apply] using hL)
    exact hdisj.elim hlam hne
  refine ⟨hgen, ?_⟩
  obtain ⟨ζ, V, u₀, hmode, hζ, hu₀_sub, _hu₀_cls, _, x, hx_mem, hx_ne⟩ :=
    exists_nontrivial_mem_annulusEulerClass hR₁ hR₁₂ ha 1
  obtain ⟨α, β, rfl⟩ := mem_annulusEulerSubspace_iff.mp hu₀_sub
  exact ⟨ζ, α, β, V, x, hmode, hζ, hx_mem,
    fun ν ↦ (tendsto_annulusTurbulentFlow_along_path zero_lt_one hR₁ hmode (by ring) α β).2.2.1 ν,
    hgen hζ.ne' hx_ne⟩

/-! ### 5. Discrete Long-Time Observation Sequences $(\nu, t_n) \in \Gamma_{\omega_n}$ -/

/-- Effective path parameter $\omega_n = t_n \nu$ associated to viscosity $\nu$ and observation time
$t_n$. -/
def omSeq (ν : ℝ) (t : ℕ → ℝ) (n : ℕ) : ℝ := t n * ν

theorem omSeq_def (ν : ℝ) (t : ℕ → ℝ) (n : ℕ) : omSeq ν t n = t n * ν := by rfl

@[simp, grind =]
theorem omSeq_apply (ν : ℝ) (t : ℕ → ℝ) (n : ℕ) : omSeq ν t n = t n * ν := by rfl

/-- Given viscosity $\nu > 0$ and a strictly increasing sequence of positive observation times
$0 < t_0 < t_1 < \cdots$, the parameters $\omega_n = t_n \nu$ satisfy $0 < \omega_n$, form a
strictly increasing sequence, and locate each observation pair $(\nu, t_n)$ on
$\Gamma_{\omega_n}$. -/
theorem observation_mem_reynoldsTimePath {ν : ℝ} (hν : 0 < ν) {t : ℕ → ℝ}
    (ht_pos : ∀ n, 0 < t n) (ht_mono : StrictMono t) :
    StrictMono (omSeq ν t) ∧
      ∀ n : ℕ, 0 < omSeq ν t n ∧ (ν, t n) ∈ reynoldsTimePath (omSeq ν t n) :=
  ⟨fun _ _ hmn ↦ by rw [omSeq_apply, omSeq_apply]; exact mul_lt_mul_of_pos_right (ht_mono hmn) hν,
    fun n ↦ ⟨by rw [omSeq_apply]; exact mul_pos (ht_pos n) hν,
      by rw [mem_reynoldsTimePath_iff, omSeq_apply]; exact ⟨hν, ht_pos n, rfl⟩⟩⟩

/-- At each discrete observation time $t_n > 0$ ($\nu > 0$), a Navier–Stokes velocity field in
$\mathbb{X}_{NS}^{2R}$ coincides with the steady Euler path limit along $\Gamma_{\omega_n}$
($\omega_n = t_n \nu$), which belongs to $\mathbb{X}_E^{2R}$. -/
theorem cyl2RNSFlow_at_observation_eq_pathLimit {ν : ℝ} (hν : 0 < ν) (a : ℝ) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) (hΨ : IsBoundedMeasurableProfile Ψ)
    {t : ℕ → ℝ} (ht_pos : ∀ n, 0 < t n) (n : ℕ) :
    cyl2RLimitVelocity (omSeq ν t n) a Φ Ψ ∈ cyl2REulerClass a ∧
      ∀ x : Vec3,
        cyl2RNSFlow ν a Φ Ψ (t n, x) = cyl2RLimitVelocity (omSeq ν t n) a Φ Ψ x := by
  have hom : 0 < omSeq ν t n := by rw [omSeq_apply]; exact mul_pos (ht_pos n) hν
  refine ⟨(tendsto_cyl2RNSFlow_along_path hom a hΦ hΨ).2.2.1, fun x ↦ ?_⟩
  rw [cyl2RLimitVelocity_apply, cyl2RLimitPotential_def, cyl2RLimitPotential_def]
  exact cyl2RNSFlow_eq_of_mul_eq a Φ Ψ (omSeq_apply ν t n).symm x

/-- At each discrete observation time $t_n > 0$ ($\nu > 0$), any viscous Beltrami flow
$u_\nu(t, x) = e^{-\nu \lambda^2 t} u_0(x)$ generated by an initial field $u_0$ in a steady Euler
linear subspace $S$ ($X_{e\lambda}$, $X^s_{e\lambda}$, $Y^e_{j\eta}$, or $Z^e_{j\eta}$) coincides
with its $\Gamma_{\omega_n}$ path limit $e^{-\omega_n \lambda^2} u_0 \in S$. -/
theorem exp_beltrami_at_observation_eq_pathLimit {ν : ℝ} (hν : 0 < ν) {t : ℕ → ℝ}
    (ht_pos : ∀ n, 0 < t n) (lam : ℝ) {S : Submodule ℝ (Vec3 → Vec3)} {u₀ : Vec3 → Vec3}
    (hu₀ : u₀ ∈ S) (n : ℕ) :
    (fun x ↦ Real.exp (-omSeq ν t n * lam ^ 2) • u₀ x) ∈ S ∧
      ∀ x : Vec3,
        Real.exp (-ν * lam ^ 2 * t n) • u₀ x =
          Real.exp (-omSeq ν t n * lam ^ 2) • u₀ x := by
  have hmem : (ν, t n) ∈ reynoldsTimePath (omSeq ν t n) := by
    rw [mem_reynoldsTimePath_iff, omSeq_apply]; exact ⟨hν, ht_pos n, rfl⟩
  exact ⟨S.smul_mem _ hu₀,
    fun x ↦ (tendsto_exp_beltrami_along_path (omSeq ν t n) lam u₀).1 (ν, t n) hmem x⟩

end Papers.arxiv_2311_18308

end
