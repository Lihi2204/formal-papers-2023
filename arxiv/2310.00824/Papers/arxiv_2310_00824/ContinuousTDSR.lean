module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dianming Hou, Lili Ju, Zhonghua Qiao,
   "Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
   Problems", arXiv:2310.00824, https://arxiv.org/abs/2310.00824, DOI:
   https://doi.org/10.1137/23m158190x. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_00824.GradientFlow

/-!
# Continuous Time-Dependent Spectral Renormalization, Gauge Non-Uniqueness, and Repaired Uniqueness

This module formalizes the continuous Time-Dependent Spectral Renormalization (TDSR) coupled
PDE-ODE systems from Sections 2.1 and 2.2 of Dianming Hou, Lili Ju, and Zhonghua Qiao,
*Energy-Dissipative Spectral Renormalization Exponential Integrator Method for Gradient Flow
Problems* (`arXiv:2310.00824`, `ETD-TDSR.tex`).

It proves both the general normed-space and callback-free Hilbert-space uniqueness theorems for
the $\theta$-enforced continuous TDSR system ($\theta \ne 0$), together with the **Erratum 1**
scalar gauge non-uniqueness counterexample at $\theta = 0$ on the two-dimensional periodic torus
$[0, 2\pi]^2$ (`UnitAddTorus.PeriodicSobolev 2 (2 * Real.pi) 2`) and the sharp repaired uniqueness
theorem for $\theta > 0$.

## Main declarations

* **Continuous TDSR coupled systems and callback-free Hilbert uniqueness**:
  * `IsContinuousTDSRSolution`, `isContinuousTDSRSolution_def`, `isContinuousTDSRSolution_iff`,
    `isContinuousTDSRSolution_const_one`, `isContinuousTDSRSolution_const_one_of_isGradientFlowOn`,
    `product_solves_of_isContinuousTDSRSolution`:
    continuous TDSR coupled PDE-ODE solution predicate, canonical $(1, \phi)$ solution, and product
    reconstruction $\phi(t) = R(t)\psi(t)$.
  * `isContinuousTDSRSolution_zero_gauge`:
    multiplicative scalar gauge invariance $(R(t), R(t)^{-1}\phi(t))$ at $\theta = 0$.
  * `hasDerivAt_sq_factor_zero_of_isContinuousTDSRSolution`,
    `factor_eq_of_isContinuousTDSRSolution`, `eq_one_and_eq_flow_of_isContinuousTDSRSolution`:
    general normed-space $(R^2)' = 0$ and $(R, \psi) = (1, \phi)$ uniqueness for $\theta \ne 0$.
  * `hasDerivAt_sq_factor_zero_of_hasVariationalGradOn`, `factor_eq_of_hasVariationalGradOn`,
    `tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz`:
    callback-free Hilbert-space uniqueness of $(R, \psi) = (1, \phi)$ for $\theta \ne 0$ from
    Fréchet Riesz differentiability and a one-sided Lipschitz bound on $\mathrm{grad}_H E$.
* **Concrete 2D Allen--Cahn flow on $[0, 2\pi]^2$, Erratum 1, and repaired uniqueness**:
  * `allenCahnWavevec`, `allenCahnInitMode`, `allenCahnTrajectory`, `allenCahnLowModeSym`,
    `allenCahnSpectralGen`, `allenCahnQuadraticEnergy`, `allenCahnSpectralDissipation`,
    `allenCahn_energyLaw`, `allenCahn_trajectory_unique`.
  * `erratum1_theta_zero_nonuniqueness_counterexample`:
    compiling non-uniqueness counterexample at $\theta = 0$ on
    `UnitAddTorus.PeriodicSobolev 2 (2 * Real.pi) 2` (`ETD-TDSR.tex`, Section 2.1, line 139).
  * `allenCahn_tdsr_unique_of_theta_pos`, `exists_isContinuousTDSRSolution_and_not_witness`:
    sharp repaired uniqueness for $\theta > 0$ and nontrivial positive/negative witnesses.

## Source correspondence

* `ETD-TDSR.tex`, Section 2.1 & Section 2.2:
  * `\label{ttt}`, `\label{prob1-b}` (lines 118--139):
    `IsContinuousTDSRSolution`, `isContinuousTDSRSolution_const_one`,
    `product_solves_of_isContinuousTDSRSolution`, `isContinuousTDSRSolution_zero_gauge`,
    `erratum1_theta_zero_nonuniqueness_counterexample`.
  * `\label{ef1}`,
    `\label{prob12-b}` (lines 264--280, 313--328):
    `hasDerivAt_sq_factor_zero_of_hasVariationalGradOn`, `factor_eq_of_hasVariationalGradOn`,
    `tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz`, `allenCahn_tdsr_unique_of_theta_pos`.

## Formalization Notes

* **Erratum 1 (`arXiv:2310.00824`, `ETD-TDSR.tex`, Section 2.1, line 139)**:
  Line 139 states that if $R_0 = 1$, the unenforced ($\theta = 0$) coupled system `\eqref{prob1}`
  has a unique solution $R(t) \equiv 1$ and $\psi(\mathbf{x}, t) = \phi(\mathbf{x}, t)$. Because
  both equations in `\eqref{prob1}` depend on $(R, \psi)$ only through the product $R(t)\psi(t)$,
  every nowhere-vanishing scalar profile $R : \mathbb{R} \to \mathbb{R}$ with $R(0) = 1$ yields a
  distinct solution $(R(t), R(t)^{-1}\phi(t))$ (`isContinuousTDSRSolution_zero_gauge`,
  `erratum1_theta_zero_nonuniqueness_counterexample`). Uniqueness holds once the enforcing term
  $\theta \frac{d(R^2)}{dt}$ of `\eqref{prob12}` is included with $\theta \ne 0$
  (`tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz`, `allenCahn_tdsr_unique_of_theta_pos`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology UnitAddTorus
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2310_00824

/-! ### 1. Continuous TDSR Coupled Systems and Uniqueness Theorems -/

section AbstractTDSR

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Continuous Time-Dependent Spectral Renormalization (TDSR) coupled solution predicate** on a
real normed space `V`: for evolution operator `G : V → V`, free energy `E : V → ℝ`, dissipation
functional `D : V → ℝ`, enforcing parameter `θ : ℝ`, initial datum `φ₀ : V`, initial
renormalization factor `R₀ : ℝ` (canonically `R₀ = 1`), and terminal time `T : ℝ`, a pair
`(R, ψ)` solves the continuous TDSR system on `(0, T)` when `R 0 = R₀`, `ψ 0 = R₀⁻¹ • φ₀`,
`(R · • ψ ·)'(t) = G(R(t) • ψ(t))`, and `(E(R · • ψ ·) + θ R²)'(t) = -D(R(t) • ψ(t))` for every
`t ∈ (0, T)`. -/
def IsContinuousTDSRSolution (G : V → V) (E D : V → ℝ) (θ : ℝ) (φ₀ : V) (R₀ T : ℝ)
    (R : ℝ → ℝ) (ψ : ℝ → V) : Prop :=
  R 0 = R₀ ∧
    ψ 0 = R₀⁻¹ • φ₀ ∧
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ R s • ψ s) (G (R t • ψ t)) t) ∧
    (∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (fun s ↦ E (R s • ψ s) + θ * (R s) ^ 2) (-D (R t • ψ t)) t)

/-- Definitional unfolding of `IsContinuousTDSRSolution`. -/
theorem isContinuousTDSRSolution_def (G : V → V) (E D : V → ℝ) (θ : ℝ) (φ₀ : V) (R₀ T : ℝ)
    (R : ℝ → ℝ) (ψ : ℝ → V) :
    IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ =
      (R 0 = R₀ ∧
        ψ 0 = R₀⁻¹ • φ₀ ∧
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ R s • ψ s) (G (R t • ψ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt (fun s ↦ E (R s • ψ s) + θ * (R s) ^ 2) (-D (R t • ψ t)) t)) := by rfl

@[simp, grind =]
theorem isContinuousTDSRSolution_iff (G : V → V) (E D : V → ℝ) (θ : ℝ) (φ₀ : V) (R₀ T : ℝ)
    (R : ℝ → ℝ) (ψ : ℝ → V) :
    IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ ↔
      R 0 = R₀ ∧
        ψ 0 = R₀⁻¹ • φ₀ ∧
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ R s • ψ s) (G (R t • ψ t)) t) ∧
        (∀ t ∈ Set.Ioo 0 T,
          HasDerivAt (fun s ↦ E (R s • ψ s) + θ * (R s) ^ 2) (-D (R t • ψ t)) t) := by rfl

/-- **Canonical unit-factor TDSR solution**: if `φ` solves `φ 0 = φ₀`, `φ'(t) = G(φ(t))`, and
`(E ∘ φ)'(t) = -D(φ(t))` on `(0, T)`, then `(fun _ ↦ 1, φ)` satisfies
`IsContinuousTDSRSolution G E D θ φ₀ 1 T (fun _ ↦ 1) φ` for **every** enforcing parameter `θ : ℝ`.
-/
theorem isContinuousTDSRSolution_const_one {G : V → V} {E D : V → ℝ} (θ : ℝ) {φ₀ : V} {T : ℝ}
    {φ : ℝ → V} (hφ0 : φ 0 = φ₀)
    (hODE : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (G (φ t)) t)
    (hED : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (E ∘ φ) (-D (φ t)) t) :
    IsContinuousTDSRSolution G E D θ φ₀ 1 T (fun _ ↦ 1) φ := by
  refine ⟨rfl, by simp [hφ0], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [one_smul] using hODE t ht
  · simpa only [Function.comp_def, one_smul] using (hED t ht).add_const (θ * (1 : ℝ) ^ 2)

/-- Every Hilbert gradient flow `φ` with initial value `φ 0 = φ₀` and variational gradient
compatibility on `(0, T)` induces the canonical unit-factor TDSR solution `(fun _ ↦ 1, φ)` for all
`θ : ℝ`. -/
theorem isContinuousTDSRSolution_const_one_of_isGradientFlowOn {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {E : H → ℝ} {gradE : H → H} (θ : ℝ)
    {φ₀ : H} {T : ℝ} {φ : ℝ → H} (hφ0 : φ 0 = φ₀)
    (hflow : IsGradientFlowOn gradE φ (Set.Ioo 0 T))
    (hvar : HasVariationalGradOn E gradE φ (Set.Ioo 0 T)) :
    IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ 1 T (fun _ ↦ 1) φ :=
  isContinuousTDSRSolution_const_one θ hφ0 (isGradientFlowOn_iff _ _ _ |>.1 hflow)
    (fun _ ht ↦ hasDerivAt_energy_of_isGradientFlowOn hflow hvar ht)

/-- **Product reconstruction equivalence**: for any `(R, ψ)` satisfying
`IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ` with `R₀ ≠ 0`, the reconstructed trajectory
`t ↦ R t • ψ t` satisfies initial condition `R 0 • ψ 0 = φ₀` and the target evolution equation
`(R · • ψ ·)'(t) = G(R(t) • ψ(t))` on `(0, T)`. -/
theorem product_solves_of_isContinuousTDSRSolution {G : V → V} {E D : V → ℝ} {θ : ℝ} {φ₀ : V}
    {R₀ T : ℝ} {R : ℝ → ℝ} {ψ : ℝ → V}
    (hsol : IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ) (hR₀ : R₀ ≠ 0) :
    R 0 • ψ 0 = φ₀ ∧
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ R s • ψ s) (G (R t • ψ t)) t := by
  obtain ⟨hR0, hψ0, hODE, -⟩ := hsol
  refine ⟨?_, hODE⟩
  rw [hR0, hψ0, smul_smul, mul_inv_cancel₀ hR₀, one_smul]

/-- **Scalar gauge invariance at `θ = 0`**: when `θ = 0`, for **any** nowhere-vanishing scalar
profile `R : ℝ → ℝ` with `R 0 = 1`, the rescaled pair `(R, fun t ↦ (R t)⁻¹ • φ t)` satisfies
`IsContinuousTDSRSolution G E D 0 φ₀ 1 T`. -/
theorem isContinuousTDSRSolution_zero_gauge {G : V → V} {E D : V → ℝ} {φ₀ : V} {T : ℝ}
    {φ : ℝ → V} (hφ0 : φ 0 = φ₀)
    (hODE : ∀ t ∈ Set.Ioo 0 T, HasDerivAt φ (G (φ t)) t)
    (hED : ∀ t ∈ Set.Ioo 0 T, HasDerivAt (E ∘ φ) (-D (φ t)) t)
    {R : ℝ → ℝ} (hR0 : R 0 = 1) (hR_ne : ∀ t, R t ≠ 0) :
    IsContinuousTDSRSolution G E D 0 φ₀ 1 T R (fun t ↦ (R t)⁻¹ • φ t) := by
  have hprod : (fun s ↦ R s • ((R s)⁻¹ • φ s)) = φ := by
    funext s; rw [smul_smul, mul_inv_cancel₀ (hR_ne s), one_smul]
  refine ⟨hR0, by dsimp only; rw [hR0, hφ0], fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hprod, show R t • ((R t)⁻¹ • φ t) = φ t from congrFun hprod t]
    exact hODE t ht
  · have he : (fun s ↦ E (R s • ((R s)⁻¹ • φ s)) + 0 * (R s) ^ 2) = E ∘ φ := by
      funext s; simp [congrFun hprod s]
    rw [he, show R t • ((R t)⁻¹ • φ t) = φ t from congrFun hprod t]
    exact hED t ht

/-- **Exact squared-factor conservation law `(R²)'(t) = 0` for `θ ≠ 0`**: whenever the underlying
evolution equation satisfies the energy dissipation law along `(0, T)` and `θ ≠ 0`, every solution
`(R, ψ)` of `IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ` satisfies
`HasDerivAt (fun s ↦ (R s) ^ 2) 0 t` for all `t ∈ (0, T)`. -/
theorem hasDerivAt_sq_factor_zero_of_isContinuousTDSRSolution {G : V → V} {E D : V → ℝ} {θ : ℝ}
    (hθ : θ ≠ 0) {φ₀ : V} {R₀ T : ℝ} {R : ℝ → ℝ} {ψ : ℝ → V}
    (hEnergyLaw : ∀ w : ℝ → V, (∀ t ∈ Set.Ioo 0 T, HasDerivAt w (G (w t)) t) →
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt (E ∘ w) (-D (w t)) t)
    (hsol : IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ (R s) ^ 2) 0 t := by
  obtain ⟨-, -, hODE, hED_theta⟩ := hsol
  have hED_base := hEnergyLaw (fun s ↦ R s • ψ s) hODE t ht
  have hdiff := (hED_theta t ht).sub hED_base
  have hfun : ((fun s ↦ E (R s • ψ s) + θ * (R s) ^ 2) - E ∘ fun r ↦ R r • ψ r) =
      fun s ↦ θ * (R s) ^ 2 := by ext s; simp
  rw [hfun, sub_self] at hdiff
  have hscaled := hdiff.const_mul θ⁻¹
  have hfun2 : (fun s ↦ θ⁻¹ * (θ * (R s) ^ 2)) = fun s ↦ (R s) ^ 2 := by
    funext s; exact inv_mul_cancel_left₀ hθ ((R s) ^ 2)
  rwa [hfun2, mul_zero] at hscaled

/-- If `R` is continuous on `[0, T]`, `R 0 = R₀`, and `(R²)' = 0` on `(0, T)`, then `R t = R₀` for
every `t ∈ [0, T]`. -/
private theorem factor_eq_of_hasDerivAt_sq_zero {R₀ T : ℝ} {R : ℝ → ℝ}
    (hR0 : R 0 = R₀) (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hsq_deriv : ∀ s ∈ Set.Ioo 0 T, HasDerivAt (fun r ↦ (R r) ^ 2) 0 s)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = R₀ := by
  have h0T : 0 ≤ T := ht.1.trans ht.2
  have hsq_cont : ContinuousOn (fun s ↦ (R s) ^ 2) (Set.Icc 0 T) := hR_cont.pow 2
  have hant : AntitoneOn (fun s ↦ (R s) ^ 2) (Set.Icc 0 T) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T) hsq_cont
      (fun s hs ↦ (hsq_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hmono : MonotoneOn (fun s ↦ (R s) ^ 2) (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hsq_cont
      (fun s hs ↦ (hsq_deriv s (by rwa [interior_Icc] at hs)).hasDerivWithinAt)
      (fun _ _ ↦ le_rfl)
  have hsq_eq : ∀ s ∈ Set.Icc 0 T, (R s) ^ 2 = R₀ ^ 2 := fun s hs ↦ by
    have h1 := hant (Set.left_mem_Icc.2 h0T) hs hs.1
    have h2 := hmono (Set.left_mem_Icc.2 h0T) hs hs.1
    dsimp only at h1 h2; rw [hR0] at h1 h2; linarith
  rcases eq_or_ne R₀ 0 with rfl | hR₀_ne
  · exact sq_eq_zero_iff.1 (by simpa using hsq_eq t ht)
  · rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq_eq t ht) with hpos | hneg
    · exact hpos
    · exfalso
      have hcont_sub : ContinuousOn R (Set.Icc 0 t) :=
        hR_cont.mono (Set.Icc_subset_Icc_right ht.2)
      rcases lt_trichotomy R₀ 0 with hlt | rfl | hgt
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (R 0) (R t) := by
          rw [hR0, hneg]; exact ⟨hlt.le, by linarith⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht.1 hcont_sub h0_mem
        have hs_sq := hsq_eq s ⟨hs.1, hs.2.trans ht.2⟩
        rw [hs0, zero_pow two_ne_zero] at hs_sq
        exact hR₀_ne (sq_eq_zero_iff.1 hs_sq.symm)
      · exact hR₀_ne rfl
      · have h0_mem : (0 : ℝ) ∈ Set.Icc (R t) (R 0) := by
          rw [hR0, hneg]; exact ⟨by linarith, hgt.le⟩
        obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht.1 hcont_sub h0_mem
        have hs_sq := hsq_eq s ⟨hs.1, hs.2.trans ht.2⟩
        rw [hs0, zero_pow two_ne_zero] at hs_sq
        exact hR₀_ne (sq_eq_zero_iff.1 hs_sq.symm)

/-- For `θ ≠ 0`, any `R` continuous on `[0, T]` belonging to a solution `(R, ψ)` of
`IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ` under `hEnergyLaw` equals `R₀` on `[0, T]`. -/
theorem factor_eq_of_isContinuousTDSRSolution {G : V → V} {E D : V → ℝ} {θ : ℝ} (hθ : θ ≠ 0)
    {φ₀ : V} {R₀ T : ℝ} {R : ℝ → ℝ} {ψ : ℝ → V}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hEnergyLaw : ∀ w : ℝ → V, (∀ t ∈ Set.Ioo 0 T, HasDerivAt w (G (w t)) t) →
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt (E ∘ w) (-D (w t)) t)
    (hsol : IsContinuousTDSRSolution G E D θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = R₀ :=
  factor_eq_of_hasDerivAt_sq_zero hsol.1 hR_cont
    (fun _ hs ↦ hasDerivAt_sq_factor_zero_of_isContinuousTDSRSolution hθ hEnergyLaw hsol hs) ht

/-- **General normed-space uniqueness theorem for enforced continuous TDSR systems (`θ ≠ 0`)**:
when `θ ≠ 0`, `R` and `t ↦ R t • ψ t` are continuous on `[0, T]`, the PDE satisfies `hEnergyLaw`,
and continuous trajectories from `φ₀` solving `w'(t) = G(w(t))` on `(0, T)` coincide with `φ` on
`[0, T]`, any `(R, ψ)` satisfying `IsContinuousTDSRSolution G E D θ φ₀ 1 T R ψ` satisfies
`(R²)' = 0` on `(0, T)`, `R = 1` on `[0, T]`, and `ψ = φ` on `[0, T]`. -/
theorem eq_one_and_eq_flow_of_isContinuousTDSRSolution {G : V → V} {E D : V → ℝ} {θ : ℝ}
    (hθ : θ ≠ 0) {φ₀ : V} {T : ℝ} {φ : ℝ → V} {R : ℝ → ℝ} {ψ : ℝ → V}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hw_cont : ContinuousOn (fun t ↦ R t • ψ t) (Set.Icc 0 T))
    (hEnergyLaw : ∀ w : ℝ → V, (∀ t ∈ Set.Ioo 0 T, HasDerivAt w (G (w t)) t) →
      ∀ t ∈ Set.Ioo 0 T, HasDerivAt (E ∘ w) (-D (w t)) t)
    (hUnique : ∀ w : ℝ → V, w 0 = φ₀ → ContinuousOn w (Set.Icc 0 T) →
      (∀ t ∈ Set.Ioo 0 T, HasDerivAt w (G (w t)) t) → ∀ t ∈ Set.Icc 0 T, w t = φ t)
    (hsol : IsContinuousTDSRSolution G E D θ φ₀ 1 T R ψ) :
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧
      (∀ t ∈ Set.Icc 0 T, R t = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ψ t = φ t) := by
  have hR_one : ∀ t ∈ Set.Icc 0 T, R t = 1 :=
    fun t ht ↦ factor_eq_of_isContinuousTDSRSolution hθ hR_cont hEnergyLaw hsol ht
  obtain ⟨hw0, hw_ode⟩ := product_solves_of_isContinuousTDSRSolution hsol one_ne_zero
  have hw_eq : ∀ t ∈ Set.Icc 0 T, R t • ψ t = φ t :=
    hUnique (fun s ↦ R s • ψ s) hw0 hw_cont hw_ode
  refine ⟨fun t ht ↦ hasDerivAt_sq_factor_zero_of_isContinuousTDSRSolution hθ hEnergyLaw hsol ht,
    hR_one, fun t ht ↦ ?_⟩
  have hprod := hw_eq t ht
  rwa [hR_one t ht, one_smul] at hprod

end AbstractTDSR

section HilbertTDSRUniqueness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Callback-free `(R²)' = 0` law on Hilbert spaces**: if `E : H → ℝ` has variational gradient
`gradE` along `t ↦ R t • ψ t` on `(0, T)` and `θ ≠ 0`, then any solution `(R, ψ)` of
`IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ R₀ T R ψ` satisfies
`HasDerivAt (fun s ↦ (R s) ^ 2) 0 t` for every `t ∈ (0, T)`. -/
theorem hasDerivAt_sq_factor_zero_of_hasVariationalGradOn {E : H → ℝ} {gradE : H → H} {θ : ℝ}
    (hθ : θ ≠ 0) {φ₀ : H} {R₀ T : ℝ} {R : ℝ → ℝ} {ψ : ℝ → H}
    (hvar : HasVariationalGradOn E gradE (fun s ↦ R s • ψ s) (Set.Ioo 0 T))
    (hsol : IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt (fun s ↦ (R s) ^ 2) 0 t := by
  obtain ⟨-, -, hODE, hED_theta⟩ := hsol
  have hED_base := hasDerivAt_energy_of_isGradientFlowOn
    ((isGradientFlowOn_iff _ _ _).2 hODE) hvar ht
  have hdiff := (hED_theta t ht).sub hED_base
  have hfun : ((fun s ↦ E (R s • ψ s) + θ * (R s) ^ 2) - E ∘ fun r ↦ R r • ψ r) =
      fun s ↦ θ * (R s) ^ 2 := by ext s; simp
  rw [hfun, sub_self] at hdiff
  have hscaled := hdiff.const_mul θ⁻¹
  have hfun2 : (fun s ↦ θ⁻¹ * (θ * (R s) ^ 2)) = fun s ↦ (R s) ^ 2 := by
    funext s; exact inv_mul_cancel_left₀ hθ ((R s) ^ 2)
  rwa [hfun2, mul_zero] at hscaled

/-- **Callback-free `R ≡ R₀` law on Hilbert spaces**: if `R` is continuous on `[0, T]`, `E` has
variational gradient `gradE` along `t ↦ R t • ψ t` on `(0, T)`, and `θ ≠ 0`, then any solution
`(R, ψ)` of `IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ R₀ T R ψ` satisfies
`R t = R₀` on `[0, T]` and `ψ` solves the unrenormalized gradient flow when `R₀ = 1`. -/
theorem factor_eq_of_hasVariationalGradOn {E : H → ℝ} {gradE : H → H} {θ : ℝ}
    (hθ : θ ≠ 0) {φ₀ : H} {R₀ T : ℝ} {R : ℝ → ℝ} {ψ : ℝ → H}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hvar : HasVariationalGradOn E gradE (fun s ↦ R s • ψ s) (Set.Ioo 0 T))
    (hsol : IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ R₀ T R ψ)
    {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    R t = R₀ :=
  factor_eq_of_hasDerivAt_sq_zero hsol.1 hR_cont
    (fun _ hs ↦ hasDerivAt_sq_factor_zero_of_hasVariationalGradOn hθ hvar hsol hs) ht

/-- **Callback-free Hilbert-space uniqueness theorem for enforced continuous TDSR (`θ ≠ 0`)**:
given an energy functional `E : H → ℝ` with Fréchet Riesz gradient `gradE : H → H` satisfying the
one-sided Lipschitz bound `-K * ‖u - v‖ ^ 2 ≤ ⟪gradE u - gradE v, u - v⟫_ℝ`, any reference
gradient-flow trajectory `φ` continuous on `[0, T]` with `φ 0 = φ₀` and any continuous solution
`(R, ψ)` of `IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ 1 T R ψ` (`θ ≠ 0`)
satisfy `(R²)' = 0` on `(0, T)`, `R = 1` on `[0, T]`, and `ψ = φ` on `[0, T]`. -/
theorem tdsr_unique_of_hasFDerivAt_and_oneSidedLipschitz {E : H → ℝ} {gradE : H → H}
    {K θ T : ℝ} (hθ : θ ≠ 0)
    (hFDeriv : ∀ u : H, HasFDerivAt E (innerSL ℝ (gradE u)) u)
    (hLip : ∀ u v : H, -K * ‖u - v‖ ^ 2 ≤ ⟪gradE u - gradE v, u - v⟫_ℝ)
    {φ₀ : H} {φ : ℝ → H} (hφ0 : φ 0 = φ₀) (hφ_cont : ContinuousOn φ (Set.Icc 0 T))
    (hφ_flow : IsGradientFlowOn gradE φ (Set.Ioo 0 T))
    {R : ℝ → ℝ} {ψ : ℝ → H}
    (hR_cont : ContinuousOn R (Set.Icc 0 T))
    (hw_cont : ContinuousOn (fun t ↦ R t • ψ t) (Set.Icc 0 T))
    (hsol : IsContinuousTDSRSolution (-gradE) E (fun u ↦ ‖gradE u‖ ^ 2) θ φ₀ 1 T R ψ) :
    (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧
      (∀ t ∈ Set.Icc 0 T, R t = 1) ∧
      (∀ t ∈ Set.Icc 0 T, ψ t = φ t) := by
  have hvar := hasVariationalGradOn_of_hasFDerivAt hFDeriv (fun s ↦ R s • ψ s) (Set.Ioo 0 T)
  have hR_one : ∀ t ∈ Set.Icc 0 T, R t = 1 :=
    fun t ht ↦ factor_eq_of_hasVariationalGradOn hθ hR_cont hvar hsol ht
  obtain ⟨hw0, hw_ode⟩ := product_solves_of_isContinuousTDSRSolution hsol one_ne_zero
  have hw_eq : ∀ t ∈ Set.Icc 0 T, R t • ψ t = φ t :=
    gradientFlow_unique_of_oneSidedLipschitz hLip (hw0.trans hφ0.symm) hw_cont hφ_cont
      ((isGradientFlowOn_iff _ _ _).2 hw_ode) hφ_flow
  refine ⟨fun _ ht ↦ hasDerivAt_sq_factor_zero_of_hasVariationalGradOn hθ hvar hsol ht,
    hR_one, fun t ht ↦ ?_⟩
  have hprod := hw_eq t ht
  rwa [hR_one t ht, one_smul] at hprod

end HilbertTDSRUniqueness

/-! ### 2. Concrete 2D Periodic Allen--Cahn Flow on `(0, 2π)²`: Erratum 1 & Repaired Uniqueness -/

section ConcreteAllenCahn2D

/-- Canonical positivity instance `0 < 2 * Real.pi` scoped to `Papers.arxiv_2310_00824`. -/
scoped instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Fundamental first horizontal wavevector `(1, 0) : Fin 2 → ℤ` on `[0, 2π]²`. -/
def allenCahnWavevec : Fin 2 → ℤ := fun i ↦ if i = 0 then 1 else 0

/-- Definitional unfolding of `allenCahnWavevec`. -/
theorem allenCahnWavevec_def (i : Fin 2) :
    allenCahnWavevec i = if i = 0 then 1 else 0 := by rfl

@[simp]
theorem periodicFreqSq_allenCahnWavevec :
    periodicFreqSq (2 * Real.pi) allenCahnWavevec = 1 := by
  rw [periodicFreqSq_def, Fin.sum_univ_two]
  have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  simp [allenCahnWavevec_def, h2pi]

private theorem allenCahnInitCos_even (k : Fin 2 → ℤ) :
    (if -k = allenCahnWavevec ∨ -k = -allenCahnWavevec then (1 : ℝ) else 0) =
      if k = allenCahnWavevec ∨ k = -allenCahnWavevec then (1 : ℝ) else 0 := by
  by_cases h1 : k = allenCahnWavevec
  · subst h1; simp
  · by_cases h2 : k = -allenCahnWavevec
    · subst h2; simp
    · simp [h1, h2, show -k ≠ allenCahnWavevec from fun h ↦ h2 (by rw [← h, neg_neg]),
        show -k ≠ -allenCahnWavevec from fun h ↦ h1 (neg_inj.1 h)]

private theorem allenCahnInitSin_odd : ∀ _ : Fin 2 → ℤ, (0 : ℝ) = -(0 : ℝ) :=
  fun _ ↦ neg_zero.symm

private theorem allenCahnInit_summable :
    Summable fun k : Fin 2 → ℤ ↦
      (1 + periodicFreqSq (2 * Real.pi) k) ^ 2 *
        ((if k = allenCahnWavevec ∨ k = -allenCahnWavevec then (1 : ℝ) else 0) ^ 2 +
          (0 : ℝ) ^ 2) :=
  summable_of_ne_finset_zero (s := {allenCahnWavevec, -allenCahnWavevec}) fun k hk ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [hk.1, hk.2]

/-- Nonzero smooth first-mode cosine initial datum in `PeriodicSobolev 2 (2 * Real.pi) 2`. -/
def allenCahnInitMode : PeriodicSobolev 2 (2 * Real.pi) 2 :=
  PeriodicSobolev.ofRealFourierCoeffs
    (fun k ↦ if k = allenCahnWavevec ∨ k = -allenCahnWavevec then (1 : ℝ) else 0)
    (fun _ ↦ 0)
    allenCahnInitCos_even
    allenCahnInitSin_odd
    allenCahnInit_summable

@[simp]
theorem torusCosCoeff_allenCahnInitMode (k : Fin 2 → ℤ) :
    torusCosCoeff allenCahnInitMode.val k =
      if k = allenCahnWavevec ∨ k = -allenCahnWavevec then 1 else 0 := by
  unfold allenCahnInitMode
  exact PeriodicSobolev.torusCosCoeff_ofRealFourierCoeffs _ _ _ _ _ k

@[simp]
theorem torusSinCoeff_allenCahnInitMode (k : Fin 2 → ℤ) :
    torusSinCoeff allenCahnInitMode.val k = 0 := by
  unfold allenCahnInitMode
  exact PeriodicSobolev.torusSinCoeff_ofRealFourierCoeffs _ _ _ _ _ k

/-- `allenCahnInitMode` is nonzero in `PeriodicSobolev 2 (2 * Real.pi) 2`. -/
theorem allenCahnInitMode_ne_zero : allenCahnInitMode ≠ 0 := by
  intro h0
  have hc := congrArg
    (fun w : PeriodicSobolev 2 (2 * Real.pi) 2 ↦ torusCosCoeff w.val allenCahnWavevec) h0
  rw [torusCosCoeff_allenCahnInitMode, PeriodicSobolev.val_zero,
    torusCosCoeff_zero_periodic Real.two_pi_pos] at hc
  simp at hc

/-- Scoped nontriviality instance on `PeriodicSobolev 2 (2 * Real.pi) 2`. -/
scoped instance instNontrivialPeriodicSobolevTwoTwoPiTwo :
    Nontrivial (PeriodicSobolev 2 (2 * Real.pi) 2) :=
  ⟨⟨allenCahnInitMode, 0, allenCahnInitMode_ne_zero⟩⟩

/-- Exact $L^2$ Allen--Cahn trajectory `φ(t) = exp(-2 t) • allenCahnInitMode` solving
`∂_t φ = Δ φ - φ` (`ε = 1`, `F(u) = u ^ 2 / 2`, `f(u) = u`) on `[0, 2π]²`. -/
def allenCahnTrajectory (t : ℝ) : PeriodicSobolev 2 (2 * Real.pi) 2 :=
  Real.exp (-2 * t) • allenCahnInitMode

/-- Definitional unfolding of `allenCahnTrajectory`. -/
theorem allenCahnTrajectory_def (t : ℝ) :
    allenCahnTrajectory t = Real.exp (-2 * t) • allenCahnInitMode := by rfl

@[simp, grind =]
theorem allenCahnTrajectory_zero : allenCahnTrajectory 0 = allenCahnInitMode := by
  simp [allenCahnTrajectory_def]

/-- `allenCahnTrajectory t` is nonzero at every time `t : ℝ`. -/
theorem allenCahnTrajectory_ne_zero (t : ℝ) : allenCahnTrajectory t ≠ 0 :=
  smul_ne_zero (Real.exp_ne_zero _) allenCahnInitMode_ne_zero

/-- `allenCahnTrajectory` is globally continuous into `PeriodicSobolev 2 (2 * Real.pi) 2`. -/
theorem continuous_allenCahnTrajectory : Continuous allenCahnTrajectory := by
  rw [funext allenCahnTrajectory_def]
  exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul continuous_const

/-- Exact time derivative `HasDerivAt allenCahnTrajectory ((-2) • allenCahnTrajectory t) t` at
every `t : ℝ`. -/
theorem hasDerivAt_allenCahnTrajectory (t : ℝ) :
    HasDerivAt allenCahnTrajectory ((-2 : ℝ) • allenCahnTrajectory t) t := by
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t := by
    simpa only [mul_one] using ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
  have hsmul : HasDerivAt allenCahnTrajectory
      ((Real.exp (-2 * t) * (-2)) • allenCahnInitMode) t :=
    hexp.smul_const allenCahnInitMode
  have hrew : (Real.exp (-2 * t) * (-2)) • allenCahnInitMode =
      (-2 : ℝ) • allenCahnTrajectory t := by
    rw [allenCahnTrajectory_def, smul_smul]; congr 1; ring
  rwa [hrew] at hsmul

/-- Spectral Fourier symbol `-(periodicFreqSq (2π) k + 1)` on the low-frequency shell
`∀ i, |k i| ≤ 1` (and `0` outside), representing `Δ - I` on `X₁((0, 2π)²)`. -/
def allenCahnLowModeSym (k : Fin 2 → ℤ) : ℝ :=
  if ∀ i : Fin 2, |k i| ≤ 1 then -(periodicFreqSq (2 * Real.pi) k + 1) else 0

/-- Definitional unfolding of `allenCahnLowModeSym`. -/
theorem allenCahnLowModeSym_def (k : Fin 2 → ℤ) :
    allenCahnLowModeSym k =
      if ∀ i : Fin 2, |k i| ≤ 1 then -(periodicFreqSq (2 * Real.pi) k + 1) else 0 := by rfl

@[simp]
theorem allenCahnLowModeSym_even (k : Fin 2 → ℤ) :
    allenCahnLowModeSym (-k) = allenCahnLowModeSym k := by
  simp [allenCahnLowModeSym_def]

private theorem allenCahnLowModeSym_nonpos (k : Fin 2 → ℤ) :
    allenCahnLowModeSym k ≤ 0 := by
  rw [allenCahnLowModeSym_def]
  split_ifs
  · linarith [periodicFreqSq_nonneg (2 * Real.pi) k]
  · exact le_rfl

private theorem allenCahnLowModeSym_abs_le (k : Fin 2 → ℤ) :
    |allenCahnLowModeSym k| ≤ 3 * (1 + periodicFreqSq (2 * Real.pi) k) ^ 0 := by
  rw [pow_zero, mul_one, allenCahnLowModeSym_def]
  split_ifs with hk
  · rw [abs_neg, abs_of_nonneg (by linarith [periodicFreqSq_nonneg (2 * Real.pi) k]),
      periodicFreqSq_def, Fin.sum_univ_two]
    have h2pi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    have h0 : |(k 0 : ℝ)| ≤ 1 := by exact_mod_cast hk 0
    have h1 : |(k 1 : ℝ)| ≤ 1 := by exact_mod_cast hk 1
    have hsq0 : (2 * Real.pi * (k 0 : ℝ) / (2 * Real.pi)) ^ 2 ≤ 1 := by
      have hsimp : 2 * Real.pi * (k 0 : ℝ) / (2 * Real.pi) = (k 0 : ℝ) := by field_simp [h2pi]
      rw [hsimp, ← sq_abs]; nlinarith [abs_nonneg (k 0 : ℝ)]
    have hsq1 : (2 * Real.pi * (k 1 : ℝ) / (2 * Real.pi)) ^ 2 ≤ 1 := by
      have hsimp : 2 * Real.pi * (k 1 : ℝ) / (2 * Real.pi) = (k 1 : ℝ) := by field_simp [h2pi]
      rw [hsimp, ← sq_abs]; nlinarith [abs_nonneg (k 1 : ℝ)]
    linarith
  · simp

/-- Bounded linear spectral Allen--Cahn evolution generator `Δ - I` on the first Fourier shell
`max_i |k_i| ≤ 1` of `PeriodicSobolev 2 (2 * Real.pi) 2`, agreeing identically with
`-chemicalPotentialL2 2 (2 * Real.pi) 1` along `allenCahnTrajectory`. -/
def allenCahnSpectralGen :
    PeriodicSobolev 2 (2 * Real.pi) 2 →L[ℝ] PeriodicSobolev 2 (2 * Real.pi) 2 :=
  periodicMultiplierCLM (d := 2) (L := 2 * Real.pi) (m := 2) (s := 0)
    allenCahnLowModeSym allenCahnLowModeSym_even ⟨3, allenCahnLowModeSym_abs_le⟩

/-- Ginzburg--Landau quadratic free energy `E[u] = ginzburgLandauEnergy 2 (2π) 1 (r ↦ r²/2) u`
on `PeriodicSobolev 2 (2 * Real.pi) 2`. -/
def allenCahnQuadraticEnergy (u : PeriodicSobolev 2 (2 * Real.pi) 2) : ℝ :=
  ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
    (PeriodicSobolev.toLower (by omega) u)

/-- Definitional unfolding of `allenCahnQuadraticEnergy`. -/
theorem allenCahnQuadraticEnergy_def (u : PeriodicSobolev 2 (2 * Real.pi) 2) :
    allenCahnQuadraticEnergy u =
      ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
        (PeriodicSobolev.toLower (by omega) u) := by rfl

/-- Squared $L^2([0, 2\pi]^2)$ dissipation functional `‖toL2 (allenCahnSpectralGen u)‖ ^ 2` on
`PeriodicSobolev 2 (2 * Real.pi) 2`. -/
def allenCahnSpectralDissipation (u : PeriodicSobolev 2 (2 * Real.pi) 2) : ℝ :=
  ‖PeriodicSobolev.toL2 (allenCahnSpectralGen u)‖ ^ 2

/-- Definitional unfolding of `allenCahnSpectralDissipation`. -/
theorem allenCahnSpectralDissipation_def (u : PeriodicSobolev 2 (2 * Real.pi) 2) :
    allenCahnSpectralDissipation u = ‖PeriodicSobolev.toL2 (allenCahnSpectralGen u)‖ ^ 2 := by rfl

private theorem allenCahnSpectralGen_initMode :
    allenCahnSpectralGen allenCahnInitMode = (-2 : ℝ) • allenCahnInitMode := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · unfold allenCahnSpectralGen
    rw [torusCosCoeff_periodicMultiplierCLM, PeriodicSobolev.val_smul,
      torusCosCoeff_smul_periodic Real.two_pi_pos, torusCosCoeff_allenCahnInitMode]
    by_cases hk : k = allenCahnWavevec ∨ k = -allenCahnWavevec
    · have hbox : ∀ i : Fin 2, |k i| ≤ 1 := by
        intro i; rcases hk with rfl | rfl <;> fin_cases i <;> simp [allenCahnWavevec_def]
      have hfreq : periodicFreqSq (2 * Real.pi) k = 1 := by
        rcases hk with rfl | rfl <;> simp [periodicFreqSq_allenCahnWavevec]
      simp only [allenCahnLowModeSym_def, hk, hbox, ↓reduceIte, hfreq]
      norm_num
    · simp [hk]
  · unfold allenCahnSpectralGen
    rw [torusSinCoeff_periodicMultiplierCLM, PeriodicSobolev.val_smul,
      torusSinCoeff_smul_periodic Real.two_pi_pos, torusSinCoeff_allenCahnInitMode]
    simp

private theorem allenCahnSpectralGen_trajectory (t : ℝ) :
    allenCahnSpectralGen (allenCahnTrajectory t) = (-2 : ℝ) • allenCahnTrajectory t := by
  rw [allenCahnTrajectory_def, map_smul, allenCahnSpectralGen_initMode, smul_comm]

private theorem chemicalPotentialL2_trajectory (t : ℝ) :
    chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory t)
        (PeriodicSobolev.toL2 (allenCahnTrajectory t)) =
      -PeriodicSobolev.toL2 (allenCahnSpectralGen (allenCahnTrajectory t)) := by
  have hlap : PeriodicSobolev.toL2 (periodicLaplacianL 2 (2 * Real.pi) 0 allenCahnInitMode) =
      -PeriodicSobolev.toL2 allenCahnInitMode := by
    refine eq_of_torusCoeff_eq_periodic Real.two_pi_pos (fun k ↦ ?_) (fun k ↦ ?_)
    · rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
        torusCosCoeff_periodicLaplacianL, torusCosCoeff_neg_periodic Real.two_pi_pos,
        torusCosCoeff_allenCahnInitMode]
      rcases Classical.em (k = allenCahnWavevec ∨ k = -allenCahnWavevec) with hk | hk
      · have hfreq : periodicFreqSq (2 * Real.pi) k = 1 := by
          rcases hk with rfl | rfl <;> simp [periodicFreqSq_allenCahnWavevec]
        simp [hk, hfreq]
      · simp [hk]
    · rw [PeriodicSobolev.toL2_apply, PeriodicSobolev.toL2_apply,
        torusSinCoeff_periodicLaplacianL, torusSinCoeff_neg_periodic Real.two_pi_pos,
        torusSinCoeff_allenCahnInitMode]
      simp
  rw [allenCahnSpectralGen_trajectory, chemicalPotentialL2_def, allenCahnTrajectory_def]
  simp only [map_smul, hlap, one_pow, smul_neg, smul_smul, ← neg_smul, ← add_smul]
  congr 1; ring

private theorem inner_toLower_allenCahnSpectralGen
    (u : PeriodicSobolev 2 (2 * Real.pi) 2) :
    ⟪PeriodicSobolev.toLower (m₁ := 1) (by omega) u,
        PeriodicSobolev.toLower (m₁ := 1) (by omega) (allenCahnSpectralGen u)⟫_ℝ =
      -allenCahnSpectralDissipation u := by
  have h1 := PeriodicSobolev.hasSum_inner
    (PeriodicSobolev.toLower (m₁ := 1) (by omega) u)
    (PeriodicSobolev.toLower (m₁ := 1) (by omega) (allenCahnSpectralGen u))
  have h2 := (hasSum_norm_sq_periodicBoxMeasure Real.two_pi_pos (allenCahnSpectralGen u).val).neg
  rw [allenCahnSpectralDissipation_def, PeriodicSobolev.toL2_apply]
  refine h1.unique (h2.congr_fun fun k ↦ ?_)
  unfold allenCahnSpectralGen
  rw [PeriodicSobolev.val_toLower, PeriodicSobolev.val_toLower,
    torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM, pow_one,
    allenCahnLowModeSym_def]
  split_ifs <;> ring

private theorem inner_self_allenCahnSpectralGen_nonpos
    (u : PeriodicSobolev 2 (2 * Real.pi) 2) :
    ⟪u, allenCahnSpectralGen u⟫_ℝ ≤ 0 := by
  rw [PeriodicSobolev.inner_eq_tsum]
  refine tsum_nonpos fun k ↦ ?_
  unfold allenCahnSpectralGen
  rw [torusCosCoeff_periodicMultiplierCLM, torusSinCoeff_periodicMultiplierCLM]
  have hw : 0 ≤ (2 * Real.pi) ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k) ^ 2 :=
    mul_nonneg (sq_nonneg _) (one_add_periodicFreqSq_pow_pos (2 * Real.pi) 2 k).le
  have hcs : 0 ≤ torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2 := by positivity
  have hsym : allenCahnLowModeSym k ≤ 0 := allenCahnLowModeSym_nonpos k
  calc (2 * Real.pi) ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k) ^ 2 *
        (torusCosCoeff u.val k * (allenCahnLowModeSym k * torusCosCoeff u.val k) +
          torusSinCoeff u.val k * (allenCahnLowModeSym k * torusSinCoeff u.val k))
      = ((2 * Real.pi) ^ 2 * (1 + periodicFreqSq (2 * Real.pi) k) ^ 2 *
          (torusCosCoeff u.val k ^ 2 + torusSinCoeff u.val k ^ 2)) * allenCahnLowModeSym k := by
            ring
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hw hcs) hsym

/-- Every differentiable trajectory of `w'(t) = allenCahnSpectralGen (w t)` satisfies the exact
Ginzburg--Landau energy dissipation law
`(allenCahnQuadraticEnergy ∘ w)'(t) = -allenCahnSpectralDissipation (w t)`. -/
theorem allenCahn_energyLaw {T : ℝ}
    (w : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2)
    (hw : ∀ t ∈ Set.Ioo 0 T, HasDerivAt w (allenCahnSpectralGen (w t)) t) :
    ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt (allenCahnQuadraticEnergy ∘ w) (-allenCahnSpectralDissipation (w t)) t := by
  intro t ht
  let Llow := PeriodicSobolev.toLower (d := 2) (L := 2 * Real.pi) (m₁ := 1) (m₂ := 2) (by omega)
  have hlow : HasDerivAt (Llow ∘ w) (Llow (allenCahnSpectralGen (w t))) t :=
    Llow.hasFDerivAt.comp_hasDerivAt t (hw t ht)
  have hhalf := hasDerivAt_half_norm_sq hlow
  have hE : allenCahnQuadraticEnergy ∘ w = fun s ↦ (1 / 2 : ℝ) * ‖(Llow ∘ w) s‖ ^ 2 := by
    funext s
    exact ginzburgLandauEnergy_unit_quad_eq_half_norm_sq 2 (2 * Real.pi) (Llow (w s))
  rw [hE]
  dsimp only [Function.comp_apply, Llow] at hhalf ⊢
  rwa [inner_toLower_allenCahnSpectralGen] at hhalf

/-- Trajectory uniqueness for `w'(t) = allenCahnSpectralGen (w t)` on `[0, T]` from initial datum
`allenCahnInitMode`. -/
theorem allenCahn_trajectory_unique {T : ℝ}
    (w : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2)
    (hw0 : w 0 = allenCahnInitMode)
    (hw_cont : ContinuousOn w (Set.Icc 0 T))
    (hw_ode : ∀ t ∈ Set.Ioo 0 T, HasDerivAt w (allenCahnSpectralGen (w t)) t) :
    ∀ t ∈ Set.Icc 0 T, w t = allenCahnTrajectory t := by
  have hODE : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt allenCahnTrajectory (allenCahnSpectralGen (allenCahnTrajectory t)) t := by
    intro t _; rw [allenCahnSpectralGen_trajectory]; exact hasDerivAt_allenCahnTrajectory t
  refine gradientFlow_unique_of_oneSidedLipschitz (gradE := fun u ↦ -allenCahnSpectralGen u)
    (K := 0) (fun u v ↦ ?_) (hw0.trans allenCahnTrajectory_zero.symm) hw_cont
    continuous_allenCahnTrajectory.continuousOn
    ((isGradientFlowOn_iff _ _ _).2 fun t ht ↦ by simpa using hw_ode t ht)
    ((isGradientFlowOn_iff _ _ _).2 fun t ht ↦ by simpa using hODE t ht)
  simp only [zero_mul, neg_zero]
  have hlin : -allenCahnSpectralGen u - -allenCahnSpectralGen v =
      -allenCahnSpectralGen (u - v) := by
    rw [map_sub]; abel
  rw [hlin, inner_neg_left, real_inner_comm]
  exact neg_nonneg.2 (inner_self_allenCahnSpectralGen_nonpos (u - v))

/-- **Erratum 1 counterexample: gauge non-uniqueness at `θ = 0` on `(0, 2π)²`**:
on `PeriodicSobolev 2 (2 * Real.pi) 2` over time horizon `T = 1 > 0` for the $L^2$ Allen--Cahn
gradient flow (`ε = 1`, `F(u) = u ^ 2 / 2`, `f(u) = u`) starting at the nonzero mode
`allenCahnInitMode`:
1. Both `(R₁, ψ₁) = (fun _ ↦ 1, allenCahnTrajectory)` and
   `(R₂, ψ₂) = (Real.exp, fun t ↦ Real.exp (-t) • allenCahnTrajectory t)` are smooth solutions of
   `IsContinuousTDSRSolution` at `θ = 0` and `R₀ = 1`;
2. Both `(R₁, ψ₁)` and `(R₂, ψ₂)` also satisfy the exact unprojected $L^2$ Allen--Cahn PDE
   `∂_t (R ψ) = -chemicalPotentialL2 2 (2π) 1 (R ψ) (toL2 (R ψ))` and the exact unprojected
   Ginzburg--Landau energy dissipation law
   `d/dt ginzburgLandauEnergy[R ψ] = -‖chemicalPotentialL2 2 (2π) 1 (R ψ) (toL2 (R ψ))‖²` on
   `(0, 1)`;
3. Yet `R₂ (1 / 2) ≠ R₁ (1 / 2)` **and** `ψ₂ (1 / 2) ≠ ψ₁ (1 / 2)`. -/
theorem erratum1_theta_zero_nonuniqueness_counterexample :
    let R₁ : ℝ → ℝ := fun _ ↦ 1
    let ψ₁ : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2 := allenCahnTrajectory
    let R₂ : ℝ → ℝ := Real.exp
    let ψ₂ : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2 :=
      fun t ↦ Real.exp (-t) • allenCahnTrajectory t
    IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
        allenCahnSpectralDissipation 0 allenCahnInitMode 1 1 R₁ ψ₁ ∧
      IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
        allenCahnSpectralDissipation 0 allenCahnInitMode 1 1 R₂ ψ₂ ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ PeriodicSobolev.toL2 (R₁ s • ψ₁ s))
          (-chemicalPotentialL2 2 (2 * Real.pi) 1 (R₁ t • ψ₁ t)
            (PeriodicSobolev.toL2 (R₁ t • ψ₁ t))) t ∧
        HasDerivAt
          (fun s ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
            (PeriodicSobolev.toLower (by omega) (R₁ s • ψ₁ s)))
          (-‖chemicalPotentialL2 2 (2 * Real.pi) 1 (R₁ t • ψ₁ t)
            (PeriodicSobolev.toL2 (R₁ t • ψ₁ t))‖ ^ 2) t) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (fun s ↦ PeriodicSobolev.toL2 (R₂ s • ψ₂ s))
          (-chemicalPotentialL2 2 (2 * Real.pi) 1 (R₂ t • ψ₂ t)
            (PeriodicSobolev.toL2 (R₂ t • ψ₂ t))) t ∧
        HasDerivAt
          (fun s ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
            (PeriodicSobolev.toLower (by omega) (R₂ s • ψ₂ s)))
          (-‖chemicalPotentialL2 2 (2 * Real.pi) 1 (R₂ t • ψ₂ t)
            (PeriodicSobolev.toL2 (R₂ t • ψ₂ t))‖ ^ 2) t) ∧
      R₂ (1 / 2) ≠ R₁ (1 / 2) ∧
      ψ₂ (1 / 2) ≠ ψ₁ (1 / 2) := by
  intro R₁ ψ₁ R₂ ψ₂
  have hODE : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt allenCahnTrajectory (allenCahnSpectralGen (allenCahnTrajectory t)) t := by
    intro t _; rw [allenCahnSpectralGen_trajectory]; exact hasDerivAt_allenCahnTrajectory t
  have hED := allenCahn_energyLaw allenCahnTrajectory hODE
  have hsol1 : IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
      allenCahnSpectralDissipation 0 allenCahnInitMode 1 1 R₁ ψ₁ :=
    isContinuousTDSRSolution_const_one 0 allenCahnTrajectory_zero hODE hED
  have hψ₂_eq : ψ₂ = fun t ↦ (R₂ t)⁻¹ • allenCahnTrajectory t := by
    funext t; dsimp only [R₂, ψ₂]; rw [Real.exp_neg]
  have hsol2 : IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
      allenCahnSpectralDissipation 0 allenCahnInitMode 1 1 R₂ ψ₂ := by
    rw [hψ₂_eq]
    exact isContinuousTDSRSolution_zero_gauge allenCahnTrajectory_zero hODE hED Real.exp_zero
      Real.exp_ne_zero
  have hprod1 : (fun s ↦ R₁ s • ψ₁ s) = allenCahnTrajectory := by
    funext s; exact one_smul ℝ (allenCahnTrajectory s)
  have hprod2 : (fun s ↦ R₂ s • ψ₂ s) = allenCahnTrajectory := by
    funext s; dsimp only [R₂, ψ₂]; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      one_smul]
  have hexact : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun s ↦ PeriodicSobolev.toL2 (allenCahnTrajectory s))
        (-chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory t)
          (PeriodicSobolev.toL2 (allenCahnTrajectory t))) t ∧
      HasDerivAt
        (fun s ↦ ginzburgLandauEnergy 2 (2 * Real.pi) 1 (fun r ↦ r ^ 2 / 2)
          (PeriodicSobolev.toLower (by omega) (allenCahnTrajectory s)))
        (-‖chemicalPotentialL2 2 (2 * Real.pi) 1 (allenCahnTrajectory t)
          (PeriodicSobolev.toL2 (allenCahnTrajectory t))‖ ^ 2) t := by
    intro t ht
    refine ⟨?_, ?_⟩
    · rw [chemicalPotentialL2_trajectory, neg_neg]
      exact PeriodicSobolev.toL2.hasFDerivAt.comp_hasDerivAt t (hODE t ht)
    · rw [chemicalPotentialL2_trajectory, norm_neg, ← allenCahnSpectralDissipation_def]
      exact hED t ht
  refine ⟨hsol1, hsol2, ?_, ?_, ?_, ?_⟩
  · intro t ht
    have hpt1 (s : ℝ) : R₁ s • ψ₁ s = allenCahnTrajectory s := congrFun hprod1 s
    simp_rw [hpt1]; exact hexact t ht
  · intro t ht
    have hpt2 (s : ℝ) : R₂ s • ψ₂ s = allenCahnTrajectory s := congrFun hprod2 s
    simp_rw [hpt2]; exact hexact t ht
  · dsimp only [R₁, R₂]; rw [ne_eq, Real.exp_eq_one_iff]; norm_num
  · dsimp only [ψ₁, ψ₂]; intro heq
    have hzero : (Real.exp (-(1 / 2 : ℝ)) - 1) • allenCahnTrajectory (1 / 2) = 0 := by
      rw [sub_smul, one_smul, heq, sub_self]
    rcases smul_eq_zero.1 hzero with hsc | hv
    · have hexp1 : Real.exp (-(1 / 2 : ℝ)) = 1 := sub_eq_zero.1 hsc
      rw [Real.exp_eq_one_iff] at hexp1; norm_num at hexp1
    · exact allenCahnTrajectory_ne_zero (1 / 2) hv

/-- **Concrete instantiation of the sharp repaired uniqueness theorem on `(0, 2π)²` for `0 < θ`**:
on `PeriodicSobolev 2 (2 * Real.pi) 2`, for every enforcing parameter `θ > 0` and horizon `T : ℝ`,
`(fun _ ↦ 1, allenCahnTrajectory)` actively satisfies `IsContinuousTDSRSolution` and **every**
continuous solution `(R, ψ)` on `[0, T]` satisfies `(R²)' = 0` on `(0, T)`, `R = 1` on `[0, T]`,
and `ψ = allenCahnTrajectory` on `[0, T]`. -/
theorem allenCahn_tdsr_unique_of_theta_pos {θ : ℝ} (hθ : 0 < θ) (T : ℝ) :
    IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
        allenCahnSpectralDissipation θ allenCahnInitMode 1 T (fun _ ↦ 1) allenCahnTrajectory ∧
      ∀ (R : ℝ → ℝ) (ψ : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2),
        ContinuousOn R (Set.Icc 0 T) →
        ContinuousOn (fun t ↦ R t • ψ t) (Set.Icc 0 T) →
        IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
          allenCahnSpectralDissipation θ allenCahnInitMode 1 T R ψ →
        (∀ t ∈ Set.Ioo 0 T, HasDerivAt (fun s ↦ (R s) ^ 2) 0 t) ∧
          (∀ t ∈ Set.Icc 0 T, R t = 1) ∧
          (∀ t ∈ Set.Icc 0 T, ψ t = allenCahnTrajectory t) := by
  have hODE : ∀ t ∈ Set.Ioo 0 T,
      HasDerivAt allenCahnTrajectory (allenCahnSpectralGen (allenCahnTrajectory t)) t := by
    intro t _; rw [allenCahnSpectralGen_trajectory]; exact hasDerivAt_allenCahnTrajectory t
  refine ⟨isContinuousTDSRSolution_const_one θ allenCahnTrajectory_zero hODE
      (allenCahn_energyLaw allenCahnTrajectory hODE),
    fun R ψ hR_cont hw_cont hsol ↦
      eq_one_and_eq_flow_of_isContinuousTDSRSolution hθ.ne' hR_cont hw_cont
        allenCahn_energyLaw allenCahn_trajectory_unique hsol⟩

/-- Nontrivial positive and negative witnesses for `IsContinuousTDSRSolution` on
`PeriodicSobolev 2 (2 * Real.pi) 2`: for every `θ ≠ 0`, `(fun _ ↦ 1, allenCahnTrajectory)`
satisfies `IsContinuousTDSRSolution` on `(0, 1)`, whereas the exponentially rescaled pair
`(Real.exp, fun t ↦ Real.exp (-t) • allenCahnTrajectory t)` fails `IsContinuousTDSRSolution`. -/
theorem exists_isContinuousTDSRSolution_and_not_witness {θ : ℝ} (hθ : θ ≠ 0) :
    ∃ (RPos RNeg : ℝ → ℝ) (ψPos ψNeg : ℝ → PeriodicSobolev 2 (2 * Real.pi) 2),
      ψPos 0 ≠ 0 ∧
      IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
        allenCahnSpectralDissipation θ allenCahnInitMode 1 1 RPos ψPos ∧
      ψNeg 0 ≠ 0 ∧
      ¬ IsContinuousTDSRSolution allenCahnSpectralGen allenCahnQuadraticEnergy
        allenCahnSpectralDissipation θ allenCahnInitMode 1 1 RNeg ψNeg := by
  have hODE : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt allenCahnTrajectory (allenCahnSpectralGen (allenCahnTrajectory t)) t := by
    intro t _; rw [allenCahnSpectralGen_trajectory]; exact hasDerivAt_allenCahnTrajectory t
  refine ⟨fun _ ↦ 1, Real.exp, allenCahnTrajectory,
    fun t ↦ Real.exp (-t) • allenCahnTrajectory t, by simpa using allenCahnInitMode_ne_zero,
    isContinuousTDSRSolution_const_one θ allenCahnTrajectory_zero hODE
      (allenCahn_energyLaw allenCahnTrajectory hODE),
    by simpa using allenCahnInitMode_ne_zero, fun hsol_bad ↦ ?_⟩
  have hprod_cont : ContinuousOn
      (fun t ↦ Real.exp t • (Real.exp (-t) • allenCahnTrajectory t)) (Set.Icc 0 1) := by
    have hprod : (fun t ↦ Real.exp t • (Real.exp (-t) • allenCahnTrajectory t)) =
        allenCahnTrajectory := by
      funext t; rw [smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]
    rw [hprod]; exact continuous_allenCahnTrajectory.continuousOn
  have huniq := eq_one_and_eq_flow_of_isContinuousTDSRSolution hθ
    Real.continuous_exp.continuousOn hprod_cont allenCahn_energyLaw
    allenCahn_trajectory_unique hsol_bad
  have hhalf : Real.exp (1 / 2 : ℝ) = 1 := huniq.2.1 (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [Real.exp_eq_one_iff] at hhalf
  norm_num at hhalf

end ConcreteAllenCahn2D

end Papers.arxiv_2310_00824
