module
/- Source paper attribution (adapted work):
   Adapted from: Dima Abou El Nasser El Yafi and Victor Péron, "Efficient Asymptotic Models for
   Axisymmetric Eddy Current Problems in Linear Ferromagnetic Materials", arXiv:2302.10457 (v1),
   https://arxiv.org/abs/2302.10457v1. Copyright (c) 2023 Dima Abou El Nasser El Yafi and Victor
   Péron, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/; legal code:
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Electromagnetism.Basic

/-!
# Eddy Current Material Parameters, Asymptotic Scales, and 3D Vector Potential BVP

This module formalizes the physical parameters, asymptotic scaling constants, and
three-dimensional magnetic vector potential boundary value problem for a linear ferromagnetic
conductor $\Omega_-$ surrounded by a dielectric medium $\Omega_0$ inside $\Omega \subset
\mathbb{R}^3$ with interface $\Sigma$ and outer boundary $\Gamma$.

We define the piecewise-constant permeability $\underline{\mu}$ and conductivity
$\underline{\sigma}$, subdomain restrictions $h^\pm$, the skin depth $\delta$, the non-magnetic
reference skin depth $\delta_0$, the small parameters $\varepsilon = (\mu_r \delta)^{-1}$ and
$\nu = \mu_r^{-1/2}$, the complex skin-layer constant $\hat{\alpha} = (1 - i)/2$, and the radial
wave number $\gamma = \sqrt{\omega \sigma \mu_r \mu_0}\, e^{i\pi/4}$, establishing all algebraic
identities and high-permeability limits as $\mu_r \to +\infty$. We then formalize the
seven-equation 3D magnetic vector potential BVP in both physical and $(\delta, \varepsilon)$
formulations (for both $-i\omega$ and $+i\omega$ time-harmonic conventions and the
non-homogeneous outer trace modification), prove their exact equivalence, state the dielectric
Coulomb gauge and source divergence-free compatibility, and construct explicit 3D skin-effect
and negative witnesses.

## Main declarations

* Material parameters, restrictions, and asymptotic constants:
  `vacuumMu0`, `piecewisePermeability`,
  `piecewiseConductivity`, `isRegularEMMedium_piecewise`,
  `restrictSubdomain`, `skinDepth`,
  `epsParam`, `nuParam`, `deltaZero`,
  `alphaHat`, `gammaWave`,
  `inv_alphaHat`, `one_div_alphaHat`,
  `one_div_alphaHat_sq`, `two_mul_skinDepth_inv_sq`,
  `skinDepth_mul_epsParam`, `nuParam_sq`,
  `skinDepth_eq_deltaZero_mul_nuParam`,
  `epsParam_eq_nuParam_div_deltaZero`,
  `skinDepth_eq_deltaZero_sq_mul_epsParam`,
  `exp_I_mul_pi_div_four`, `gammaWave_sq`,
  `gammaWave_eq_one_div_alphaHat_mul_skinDepth`,
  `gammaWave_div_mu_r`, `re_gammaWave_pos`,
  `im_gammaWave_pos`, `tendsto_nuParam_atTop_nhds_zero`,
  `tendsto_skinDepth_atTop_nhds_zero`,
  `tendsto_epsParam_atTop_nhds_zero`.
* Three-dimensional magnetic vector potential boundary value problems and gauge conditions:
  `SatisfiesMagPotBVPPhys`, `SatisfiesMagPotBVPAsymp`,
  `satisfiesMagPotBVPPhys_iff_asymp`,
  `SatisfiesMagPotBVPPlusPhys`, `SatisfiesMagPotBVPPlusAsymp`,
  `satisfiesMagPotBVPPlusPhys_iff_asymp`,
  `satisfiesMagPotBVPPlusPhys_conj_iff`,
  `SatisfiesMagPotBVPNonHomog`,
  `SatisfiesMagPotBVPPlusNonHomog`,
  `SatisfiesDielectricGauge`,
  `div3DC_source_eq_zero_of_satisfiesMagPotBVPPhys`,
  `exists_satisfiesMagPotBVPPhys_skinEffect`,
  `exists_not_satisfiesMagPotBVPPhys`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10457v1`), Section 2.1--2.2 and associated asymptotic
constants:
* Section 2.1, Eq. (1) and Notations 1--2 (`main.tex:74--98`, plus `main.tex:149, 319, 352, 412`):
  `vacuumMu0`, `piecewisePermeability`, `piecewiseConductivity`, `restrictSubdomain`,
  `skinDepth`, `epsParam`, `nuParam`, `deltaZero`, `alphaHat`, `gammaWave`, and their algebraic and
  asymptotic identities.
* Section 2.2, Eqs. (2)--(3) (`\label{mag pot A}`, `main.tex:99--135`,
  and the non-homogeneous outer boundary condition `main.tex:222--226`):
  `SatisfiesMagPotBVPPhys`, `SatisfiesMagPotBVPAsymp`, `satisfiesMagPotBVPPhys_iff_asymp`,
  `SatisfiesMagPotBVPPlusPhys`, `SatisfiesMagPotBVPPlusAsymp`,
  `satisfiesMagPotBVPPlusPhys_iff_asymp`, `SatisfiesMagPotBVPNonHomog`,
  `SatisfiesMagPotBVPPlusNonHomog`, `SatisfiesDielectricGauge`, and
  `div3DC_source_eq_zero_of_satisfiesMagPotBVPPhys`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Electromagnetism

open Filter Matrix MeasureTheory
open scoped Matrix Topology

/-! ### Piecewise Material Parameters, Subdomain Restrictions, and Asymptotic Constants -/

section MaterialAndAsymptoticParameters

/-- Vacuum magnetic permeability $\mu_0 = 4\pi \times 10^{-7}$ in henries per meter. -/
noncomputable def vacuumMu0 : ℝ := 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ)
lemma vacuumMu0_def : vacuumMu0 = 4 * Real.pi * (10 : ℝ) ^ (-7 : ℤ) := rfl
/-- Strict positivity of the vacuum magnetic permeability $\mu_0 > 0$. -/
theorem vacuumMu0_pos : 0 < vacuumMu0 := by rw [vacuumMu0_def]; positivity
/-- Non-vanishing of the vacuum magnetic permeability $\mu_0 \ne 0$. -/
theorem vacuumMu0_ne_zero : vacuumMu0 ≠ 0 := vacuumMu0_pos.ne'

/-- Piecewise-constant magnetic permeability $\underline{\mu}(x)$, equal to $\mu_0$ in the
dielectric region $\Omega_0$ and $\mu_r \mu_0$ in its complement (representing $\Omega_-$). -/
noncomputable def piecewisePermeability (Ω₀ : Set Vec3R) (μ₀ μ_r : ℝ) (x : Vec3R) : ℝ :=
  by classical exact if x ∈ Ω₀ then μ₀ else μ_r * μ₀
lemma piecewisePermeability_def (Ω₀ : Set Vec3R) (μ₀ μ_r : ℝ) (x : Vec3R) :
    piecewisePermeability Ω₀ μ₀ μ_r x =
      by classical exact if x ∈ Ω₀ then μ₀ else μ_r * μ₀ := rfl
@[simp, grind =]
lemma piecewisePermeability_of_mem {Ω₀ : Set Vec3R} {μ₀ μ_r : ℝ} {x : Vec3R} (hx : x ∈ Ω₀) :
    piecewisePermeability Ω₀ μ₀ μ_r x = μ₀ := by
  classical simp [piecewisePermeability_def, hx]
@[simp, grind =]
lemma piecewisePermeability_of_notMem {Ω₀ : Set Vec3R} {μ₀ μ_r : ℝ} {x : Vec3R} (hx : x ∉ Ω₀) :
    piecewisePermeability Ω₀ μ₀ μ_r x = μ_r * μ₀ := by
  classical simp [piecewisePermeability_def, hx]
/-- Strict positivity of `piecewisePermeability` whenever $\mu_0 > 0$ and $\mu_r > 0$. -/
theorem piecewisePermeability_pos (Ω₀ : Set Vec3R) {μ₀ μ_r : ℝ} (hμ₀ : 0 < μ₀) (hμr : 0 < μ_r)
    (x : Vec3R) : 0 < piecewisePermeability Ω₀ μ₀ μ_r x := by
  by_cases hx : x ∈ Ω₀ <;> simp [hx, hμ₀, mul_pos hμr hμ₀]
theorem piecewisePermeability_ne_zero (Ω₀ : Set Vec3R) {μ₀ μ_r : ℝ} (hμ₀ : 0 < μ₀)
    (hμr : 0 < μ_r) (x : Vec3R) : piecewisePermeability Ω₀ μ₀ μ_r x ≠ 0 :=
  (piecewisePermeability_pos Ω₀ hμ₀ hμr x).ne'

/-- Piecewise-constant electrical conductivity $\underline{\sigma}(x)$, equal to $0$ in the
dielectric region $\Omega_0$ and $\sigma$ in its complement (representing $\Omega_-$). -/
noncomputable def piecewiseConductivity (Ω₀ : Set Vec3R) (σ : ℝ) (x : Vec3R) : ℝ :=
  by classical exact if x ∈ Ω₀ then 0 else σ
lemma piecewiseConductivity_def (Ω₀ : Set Vec3R) (σ : ℝ) (x : Vec3R) :
    piecewiseConductivity Ω₀ σ x = by classical exact if x ∈ Ω₀ then 0 else σ := rfl
@[simp, grind =]
lemma piecewiseConductivity_of_mem {Ω₀ : Set Vec3R} {σ : ℝ} {x : Vec3R} (hx : x ∈ Ω₀) :
    piecewiseConductivity Ω₀ σ x = 0 := by
  classical simp [piecewiseConductivity_def, hx]
@[simp, grind =]
lemma piecewiseConductivity_of_notMem {Ω₀ : Set Vec3R} {σ : ℝ} {x : Vec3R} (hx : x ∉ Ω₀) :
    piecewiseConductivity Ω₀ σ x = σ := by
  classical simp [piecewiseConductivity_def, hx]
/-- Non-negativity of `piecewiseConductivity` whenever $\sigma \ge 0$. -/
theorem piecewiseConductivity_nonneg (Ω₀ : Set Vec3R) {σ : ℝ} (hσ : 0 ≤ σ) (x : Vec3R) :
    0 ≤ piecewiseConductivity Ω₀ σ x := by
  by_cases hx : x ∈ Ω₀ <;> simp [hx, hσ]

/-- Isotropic tensors induced by `piecewisePermeability` and `piecewiseConductivity` with positive
dielectric permittivity $\varepsilon_0 > 0$, permeability $\mu_0 > 0$, relative permeability
$\mu_r > 0$, and non-negative conductivity $\sigma \ge 0$ form a regular electromagnetic medium on
every domain $\Omega \subseteq \mathbb{R}^3$. -/
theorem isRegularEMMedium_piecewise (Ω Ω₀ : Set Vec3R) {ε₀ μ₀ μ_r σ : ℝ}
    (hε₀ : 0 < ε₀) (hμ₀ : 0 < μ₀) (hμr : 0 < μ_r) (hσ : 0 ≤ σ) :
    IsRegularEMMedium Ω (fun _ ↦ ε₀ • (1 : Mat3R))
      (fun x ↦ piecewisePermeability Ω₀ μ₀ μ_r x • (1 : Mat3R))
      (fun x ↦ piecewiseConductivity Ω₀ σ x • (1 : Mat3R))
      (min ε₀ (min μ₀ (μ_r * μ₀))) (max ε₀ (max (max μ₀ (μ_r * μ₀)) σ)) := by
  rw [isRegularEMMedium_iff]
  refine ⟨lt_min hε₀ (lt_min hμ₀ (mul_pos hμr hμ₀)),
    lt_of_lt_of_le hε₀ (le_max_left _ _), fun x _ ξ ↦ ?_⟩
  have hξ : 0 ≤ normSqR ξ := normSqR_nonneg ξ
  have hcm_μ : min ε₀ (min μ₀ (μ_r * μ₀)) ≤ piecewisePermeability Ω₀ μ₀ μ_r x := by
    by_cases hx : x ∈ Ω₀ <;> simp only [hx, not_false_eq_true, piecewisePermeability_of_mem,
      piecewisePermeability_of_notMem]
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have hcM_μ : piecewisePermeability Ω₀ μ₀ μ_r x ≤ max ε₀ (max (max μ₀ (μ_r * μ₀)) σ) := by
    by_cases hx : x ∈ Ω₀ <;> simp only [hx, not_false_eq_true, piecewisePermeability_of_mem,
      piecewisePermeability_of_notMem]
    · exact ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
    · exact ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hcM_σ : piecewiseConductivity Ω₀ σ x ≤ max ε₀ (max (max μ₀ (μ_r * μ₀)) σ) := by
    by_cases hx : x ∈ Ω₀ <;> simp only [hx, not_false_eq_true, piecewiseConductivity_of_mem,
      piecewiseConductivity_of_notMem]
    · exact (lt_of_lt_of_le hε₀ (le_max_left _ _)).le
    · exact (le_max_right _ _).trans (le_max_right _ _)
  simp only [quadFormR_smul, quadFormR_one]
  exact ⟨mul_le_mul_of_nonneg_right (min_le_left _ _) hξ,
    mul_le_mul_of_nonneg_right (le_max_left _ _) hξ,
    mul_le_mul_of_nonneg_right hcm_μ hξ, mul_le_mul_of_nonneg_right hcM_μ hξ,
    mul_nonneg (piecewiseConductivity_nonneg Ω₀ hσ x) hξ,
    mul_le_mul_of_nonneg_right hcM_σ hξ⟩

/-- Restriction $h|_S : S \to \beta$ of a function $h : \alpha \to \beta$ to a subdomain $S$,
modeling the dielectric restriction $h^+$ on $\Omega_0$ and conductor restriction $h^-$ on
$\Omega_-$. -/
def restrictSubdomain {α β : Type*} (S : Set α) (h : α → β) : S → β := fun x ↦ h x.1
lemma restrictSubdomain_def {α β : Type*} (S : Set α) (h : α → β) :
    restrictSubdomain S h = fun x ↦ h x.1 := rfl
@[simp, grind =]
lemma restrictSubdomain_apply {α β : Type*} (S : Set α) (h : α → β) (x : S) :
    restrictSubdomain S h x = h x.1 := rfl

/-- Electromagnetic skin depth $\delta = \sqrt{2 / (\omega \sigma \mu_r \mu_0)}$ in the linear
ferromagnetic conductor. -/
noncomputable def skinDepth (ω σ μ_r μ₀ : ℝ) : ℝ := Real.sqrt (2 / (ω * σ * μ_r * μ₀))
lemma skinDepth_def (ω σ μ_r μ₀ : ℝ) :
    skinDepth ω σ μ_r μ₀ = Real.sqrt (2 / (ω * σ * μ_r * μ₀)) := rfl

/-- Asymptotic coupling parameter $\varepsilon = (\mu_r \delta)^{-1}$. -/
noncomputable def epsParam (ω σ μ_r μ₀ : ℝ) : ℝ := 1 / (μ_r * skinDepth ω σ μ_r μ₀)
lemma epsParam_def (ω σ μ_r μ₀ : ℝ) :
    epsParam ω σ μ_r μ₀ = 1 / (μ_r * skinDepth ω σ μ_r μ₀) := rfl

/-- High-permeability variational parameter $\nu = 1 / \sqrt{\mu_r}$. -/
noncomputable def nuParam (μ_r : ℝ) : ℝ := 1 / Real.sqrt μ_r
lemma nuParam_def (μ_r : ℝ) : nuParam μ_r = 1 / Real.sqrt μ_r := rfl

/-- Reference non-magnetic skin depth $\delta_0 = \sqrt{2 / (\omega \sigma \mu_0)}$. -/
noncomputable def deltaZero (ω σ μ₀ : ℝ) : ℝ := Real.sqrt (2 / (ω * σ * μ₀))
lemma deltaZero_def (ω σ μ₀ : ℝ) : deltaZero ω σ μ₀ = Real.sqrt (2 / (ω * σ * μ₀)) := rfl

/-- Complex skin-layer decay constant $\hat{\alpha} = (1 - i) / 2$. -/
noncomputable def alphaHat : ℂ := (1 - Complex.I) / 2
lemma alphaHat_def : alphaHat = (1 - Complex.I) / 2 := rfl

/-- Complex radial wave propagation constant
$\gamma = \sqrt{\omega \sigma \mu_r \mu_0}\, e^{i\pi/4}$. -/
noncomputable def gammaWave (ω σ μ_r μ₀ : ℝ) : ℂ :=
  (Real.sqrt (ω * σ * μ_r * μ₀) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4))
lemma gammaWave_def (ω σ μ_r μ₀ : ℝ) :
    gammaWave ω σ μ_r μ₀ =
      (Real.sqrt (ω * σ * μ_r * μ₀) : ℂ) * Complex.exp (Complex.I * (Real.pi / 4)) := rfl

/-- Strict positivity of the skin depth $\delta > 0$ for $\omega, \sigma, \mu_r, \mu_0 > 0$. -/
theorem skinDepth_pos {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : 0 < skinDepth ω σ μ_r μ₀ := by rw [skinDepth_def]; positivity
theorem skinDepth_ne_zero {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : skinDepth ω σ μ_r μ₀ ≠ 0 := (skinDepth_pos hω hσ hμr hμ₀).ne'

/-- Strict positivity of the small parameter $\varepsilon > 0$ for
$\omega, \sigma, \mu_r, \mu_0 > 0$. -/
theorem epsParam_pos {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : 0 < epsParam ω σ μ_r μ₀ := by
  rw [epsParam_def]; have hδ := skinDepth_pos hω hσ hμr hμ₀; positivity
theorem epsParam_ne_zero {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : epsParam ω σ μ_r μ₀ ≠ 0 := (epsParam_pos hω hσ hμr hμ₀).ne'

/-- Strict positivity of $\nu = 1 / \sqrt{\mu_r} > 0$ for $\mu_r > 0$. -/
theorem nuParam_pos {μ_r : ℝ} (hμr : 0 < μ_r) : 0 < nuParam μ_r := by rw [nuParam_def]; positivity
theorem nuParam_ne_zero {μ_r : ℝ} (hμr : 0 < μ_r) : nuParam μ_r ≠ 0 := (nuParam_pos hμr).ne'

/-- Strict positivity of $\delta_0 = \sqrt{2 / (\omega \sigma \mu_0)} > 0$ for
$\omega, \sigma, \mu_0 > 0$. -/
theorem deltaZero_pos {ω σ μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    0 < deltaZero ω σ μ₀ := by rw [deltaZero_def]; positivity
theorem deltaZero_ne_zero {ω σ μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    deltaZero ω σ μ₀ ≠ 0 := (deltaZero_pos hω hσ hμ₀).ne'

/-- Square of the skin depth: $\delta^2 = 2 / (\omega \sigma \mu_r \mu_0)$ for positive physical
parameters. -/
theorem skinDepth_sq {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : skinDepth ω σ μ_r μ₀ ^ 2 = 2 / (ω * σ * μ_r * μ₀) := by
  rw [skinDepth_def, Real.sq_sqrt (by positivity)]

/-- Square of the reference skin depth: $\delta_0^2 = 2 / (\omega \sigma \mu_0)$ for positive
physical parameters. -/
theorem deltaZero_sq {ω σ μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμ₀ : 0 < μ₀) :
    deltaZero ω σ μ₀ ^ 2 = 2 / (ω * σ * μ₀) := by
  rw [deltaZero_def, Real.sq_sqrt (by positivity)]

/-- Non-vanishing of $\hat{\alpha} = (1 - i) / 2$. -/
theorem alphaHat_ne_zero : alphaHat ≠ 0 := by
  intro h
  have hre : alphaHat.re = 1 / 2 := by simp [alphaHat_def]
  rw [h, Complex.zero_re] at hre
  norm_num at hre

/-- Inverse of $\hat{\alpha}$: $\hat{\alpha}^{-1} = 1 + i$. -/
theorem inv_alphaHat : alphaHat⁻¹ = 1 + Complex.I := by
  apply inv_eq_of_mul_eq_one_right
  rw [alphaHat_def]
  apply Complex.ext <;> simp <;> norm_num

/-- Reciprocal of $\hat{\alpha}$: $1 / \hat{\alpha} = 1 + i$. -/
theorem one_div_alphaHat : 1 / alphaHat = 1 + Complex.I := by rw [one_div, inv_alphaHat]

/-- Square of $1 / \hat{\alpha}$: $(1 / \hat{\alpha})^2 = 2 i$. -/
theorem one_div_alphaHat_sq : (1 / alphaHat) ^ 2 = 2 * Complex.I := by
  rw [one_div_alphaHat]; ring_nf; simp [Complex.I_sq]

/-- Real part of $1 / \hat{\alpha}$ equals $1$. -/
theorem re_one_div_alphaHat : (1 / alphaHat).re = 1 := by rw [one_div_alphaHat]; simp
/-- Imaginary part of $1 / \hat{\alpha}$ equals $1$. -/
theorem im_one_div_alphaHat : (1 / alphaHat).im = 1 := by rw [one_div_alphaHat]; simp

/-- Skin-depth wave-number identity $2 \delta^{-2} = \omega \sigma \mu_r \mu_0$. -/
theorem two_mul_skinDepth_inv_sq {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : 2 * (skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 = ω * σ * μ_r * μ₀ := by
  rw [inv_pow, skinDepth_sq hω hσ hμr hμ₀]
  field_simp [hω.ne', hσ.ne', hμr.ne', hμ₀.ne']

/-- Interface transmission parameter identity $\delta \varepsilon = \mu_r^{-1}$. -/
theorem skinDepth_mul_epsParam {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : skinDepth ω σ μ_r μ₀ * epsParam ω σ μ_r μ₀ = μ_r⁻¹ := by
  have hδ : skinDepth ω σ μ_r μ₀ ≠ 0 := skinDepth_ne_zero hω hσ hμr hμ₀
  rw [epsParam_def]; field_simp [hδ, hμr.ne']

/-- Square of the variational parameter: $\nu^2 = \mu_r^{-1}$ for $\mu_r > 0$. -/
theorem nuParam_sq {μ_r : ℝ} (hμr : 0 < μ_r) : nuParam μ_r ^ 2 = μ_r⁻¹ := by
  rw [nuParam_def, div_pow, one_pow, Real.sq_sqrt hμr.le, one_div]

/-- Factorization $\delta = \delta_0 \nu$ separating the ferromagnetic permeability $\mu_r$ from
$(\omega, \sigma, \mu_0)$. -/
theorem skinDepth_eq_deltaZero_mul_nuParam {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) :
    skinDepth ω σ μ_r μ₀ = deltaZero ω σ μ₀ * nuParam μ_r := by
  rw [skinDepth_def, deltaZero_def, nuParam_def]
  have hden : 2 / (ω * σ * μ_r * μ₀) = (2 / (ω * σ * μ₀)) * μ_r⁻¹ := by
    field_simp [hω.ne', hσ.ne', hμr.ne', hμ₀.ne']
  rw [hden, Real.sqrt_mul (by positivity), Real.sqrt_inv, one_div]

/-- Factorization $\varepsilon = \nu / \delta_0$ expressing the small parameter $\varepsilon$ in
terms of $\nu = \mu_r^{-1/2}$ and $\delta_0$. -/
theorem epsParam_eq_nuParam_div_deltaZero {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) :
    epsParam ω σ μ_r μ₀ = nuParam μ_r / deltaZero ω σ μ₀ := by
  have hδ₀ : deltaZero ω σ μ₀ ≠ 0 := deltaZero_ne_zero hω hσ hμ₀
  have hsqrt : Real.sqrt μ_r ≠ 0 := (Real.sqrt_pos.mpr hμr).ne'
  have hsq : Real.sqrt μ_r * Real.sqrt μ_r = μ_r := Real.mul_self_sqrt hμr.le
  rw [epsParam_def, skinDepth_eq_deltaZero_mul_nuParam hω hσ hμr hμ₀, nuParam_def]
  field_simp [hδ₀, hsqrt, hμr.ne']; linarith [hsq]

/-- Quadratic skin-depth relation $\delta = \delta_0^2 \varepsilon$. -/
theorem skinDepth_eq_deltaZero_sq_mul_epsParam {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) :
    skinDepth ω σ μ_r μ₀ = deltaZero ω σ μ₀ ^ 2 * epsParam ω σ μ_r μ₀ := by
  have hδ₀ : deltaZero ω σ μ₀ ≠ 0 := deltaZero_ne_zero hω hσ hμ₀
  rw [skinDepth_eq_deltaZero_mul_nuParam hω hσ hμr hμ₀,
    epsParam_eq_nuParam_div_deltaZero hω hσ hμr hμ₀]
  field_simp [hδ₀]

/-- Evaluation of the eighth root of unity $e^{i\pi/4} = (1 + i) / \sqrt{2}$. -/
theorem exp_I_mul_pi_div_four :
    Complex.exp (Complex.I * (Real.pi / 4)) = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  have harg : Complex.I * (Real.pi / 4 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast; exact Real.mul_self_sqrt (by norm_num)
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_four, Real.sin_pi_div_four]
  push_cast
  apply eq_div_of_mul_eq hsqrt2
  calc ((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * Complex.I) * (Real.sqrt 2 : ℂ)
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 * (1 + Complex.I) := by ring
    _ = 1 + Complex.I := by rw [hsq2]; ring

/-- Square of the complex propagation constant: $\gamma^2 = i \omega \sigma \mu_r \mu_0$ for
positive physical parameters. -/
theorem gammaWave_sq {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) :
    gammaWave ω σ μ_r μ₀ ^ 2 = Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) := by
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by norm_cast; exact Real.sq_sqrt (by norm_num)
  have hprod : ((Real.sqrt (ω * σ * μ_r * μ₀) : ℝ) : ℂ) ^ 2 = ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) := by
    norm_cast; exact Real.sq_sqrt (by positivity)
  have h1i : (1 + Complex.I) ^ 2 = 2 * Complex.I := by ring_nf; simp [Complex.I_sq]
  rw [gammaWave_def, exp_I_mul_pi_div_four, mul_pow, div_pow, hprod, hsq2, h1i]; ring

/-- Representation $\gamma = (\hat{\alpha} \delta)^{-1}$ linking the Bessel wave number $\gamma$ to
$\hat{\alpha}$ and the skin depth $\delta$. -/
theorem gammaWave_eq_one_div_alphaHat_mul_skinDepth {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) :
    gammaWave ω σ μ_r μ₀ = 1 / (alphaHat * (skinDepth ω σ μ_r μ₀ : ℂ)) := by
  have hprod_pos : 0 < ω * σ * μ_r * μ₀ := by positivity
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsqrtP : (Real.sqrt (ω * σ * μ_r * μ₀) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hprod_pos).ne'
  have hδ_eq : (skinDepth ω σ μ_r μ₀ : ℂ) =
      (Real.sqrt 2 : ℂ) / (Real.sqrt (ω * σ * μ_r * μ₀) : ℂ) := by
    rw [skinDepth_def, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]; push_cast; rfl
  rw [gammaWave_def, exp_I_mul_pi_div_four, hδ_eq]
  have hα : alphaHat ≠ 0 := alphaHat_ne_zero
  calc (Real.sqrt (ω * σ * μ_r * μ₀) : ℂ) * ((1 + Complex.I) / (Real.sqrt 2 : ℂ))
      = (1 / alphaHat) * ((Real.sqrt (ω * σ * μ_r * μ₀) : ℂ) / (Real.sqrt 2 : ℂ)) := by
        rw [one_div_alphaHat]; ring
    _ = 1 / (alphaHat * ((Real.sqrt 2 : ℂ) / (Real.sqrt (ω * σ * μ_r * μ₀) : ℂ))) := by
        field_simp [hα, hsqrt2, hsqrtP]

/-- Ratio $\gamma / \mu_r = \varepsilon / \hat{\alpha}$ governing the interface impedance
scaling. -/
theorem gammaWave_div_mu_r {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) :
    gammaWave ω σ μ_r μ₀ / (μ_r : ℂ) = (epsParam ω σ μ_r μ₀ : ℂ) / alphaHat := by
  have hα : alphaHat ≠ 0 := alphaHat_ne_zero
  have hδC : (skinDepth ω σ μ_r μ₀ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (skinDepth_ne_zero hω hσ hμr hμ₀)
  have hμrC : (μ_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμr.ne'
  rw [gammaWave_eq_one_div_alphaHat_mul_skinDepth hω hσ hμr hμ₀, epsParam_def]
  push_cast; field_simp [hα, hδC, hμrC]

/-- Exact real part of $\gamma$: $\mathrm{Re}\,\gamma = \delta^{-1}$. -/
theorem re_gammaWave {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : (gammaWave ω σ μ_r μ₀).re = (skinDepth ω σ μ_r μ₀)⁻¹ := by
  rw [gammaWave_eq_one_div_alphaHat_mul_skinDepth hω hσ hμr hμ₀]
  have hrew : 1 / (alphaHat * (skinDepth ω σ μ_r μ₀ : ℂ)) =
      (1 / alphaHat) * (((skinDepth ω σ μ_r μ₀)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hrew, one_div_alphaHat]; simp

/-- Exact imaginary part of $\gamma$: $\mathrm{Im}\,\gamma = \delta^{-1}$. -/
theorem im_gammaWave {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : (gammaWave ω σ μ_r μ₀).im = (skinDepth ω σ μ_r μ₀)⁻¹ := by
  rw [gammaWave_eq_one_div_alphaHat_mul_skinDepth hω hσ hμr hμ₀]
  have hrew : 1 / (alphaHat * (skinDepth ω σ μ_r μ₀ : ℂ)) =
      (1 / alphaHat) * (((skinDepth ω σ μ_r μ₀)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  rw [hrew, one_div_alphaHat]; simp

/-- Strict positivity $\mathrm{Re}\,\gamma > 0$ for $\omega, \sigma, \mu_r, \mu_0 > 0$. -/
theorem re_gammaWave_pos {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : 0 < (gammaWave ω σ μ_r μ₀).re := by
  rw [re_gammaWave hω hσ hμr hμ₀]; exact inv_pos.mpr (skinDepth_pos hω hσ hμr hμ₀)

/-- Strict positivity $\mathrm{Im}\,\gamma > 0$ for $\omega, \sigma, \mu_r, \mu_0 > 0$. -/
theorem im_gammaWave_pos {ω σ μ_r μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r)
    (hμ₀ : 0 < μ₀) : 0 < (gammaWave ω σ μ_r μ₀).im := by
  rw [im_gammaWave hω hσ hμr hμ₀]; exact inv_pos.mpr (skinDepth_pos hω hσ hμr hμ₀)

/-- High-permeability limit $\nu(\mu_r) = \mu_r^{-1/2} \to 0$ as $\mu_r \to +\infty$. -/
theorem tendsto_nuParam_atTop_nhds_zero : Tendsto nuParam atTop (nhds 0) := by
  have hfun : nuParam = fun μ_r : ℝ ↦ (Real.sqrt μ_r)⁻¹ := by
    ext μ_r; rw [nuParam_def, one_div]
  rw [hfun]; exact tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop

/-- High-permeability skin-depth limit $\delta(\mu_r) \to 0$ as $\mu_r \to +\infty$ for fixed
$\omega, \sigma, \mu_0 > 0$. -/
theorem tendsto_skinDepth_atTop_nhds_zero {ω σ μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hμ₀ : 0 < μ₀) : Tendsto (fun μ_r ↦ skinDepth ω σ μ_r μ₀) atTop (nhds 0) := by
  have hlim : Tendsto (fun μ_r ↦ deltaZero ω σ μ₀ * nuParam μ_r) atTop (nhds 0) := by
    simpa [mul_zero] using tendsto_nuParam_atTop_nhds_zero.const_mul (deltaZero ω σ μ₀)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ_r hμr
  exact (skinDepth_eq_deltaZero_mul_nuParam hω hσ hμr hμ₀).symm

/-- High-permeability asymptotic parameter limit $\varepsilon(\mu_r) \to 0$ as $\mu_r \to +\infty$
for fixed $\omega, \sigma, \mu_0 > 0$. -/
theorem tendsto_epsParam_atTop_nhds_zero {ω σ μ₀ : ℝ} (hω : 0 < ω) (hσ : 0 < σ)
    (hμ₀ : 0 < μ₀) : Tendsto (fun μ_r ↦ epsParam ω σ μ_r μ₀) atTop (nhds 0) := by
  have hlim : Tendsto (fun μ_r ↦ nuParam μ_r / deltaZero ω σ μ₀) atTop (nhds 0) := by
    simpa [zero_div] using tendsto_nuParam_atTop_nhds_zero.div_const (deltaZero ω σ μ₀)
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with μ_r hμr
  exact (epsParam_eq_nuParam_div_deltaZero hω hσ hμr hμ₀).symm

end MaterialAndAsymptoticParameters

/-! ### Three-Dimensional Magnetic Vector Potential BVP and Dielectric Gauge -/

section BoundaryValueProblem

/-- Three-dimensional boundary value problem for $(\mathcal{A}^+, \mathcal{A}^-)$ in physical
parameters $(\omega, \sigma, \mu_0, \mu_r)$ under the $-i\omega$ time-harmonic convention:
1. $\nabla \times (\nabla \times \mathcal{A}^+) = \mu_0 J_s$ in $\Omega_0$,
2. $\nabla \times (\nabla \times \mathcal{A}^-) - i \omega \sigma \mu_0 \mu_r \mathcal{A}^- = 0$
   in $\Omega_-$,
3. $\nabla \cdot \mathcal{A}^- = 0$ in $\Omega_-$,
4. $\mathcal{A}^+ \times n_\Sigma = \mathcal{A}^- \times n_\Sigma$ on $\Sigma$,
5. $(\nabla \times \mathcal{A}^+) \times n_\Sigma =
   \mu_r^{-1} ((\nabla \times \mathcal{A}^-) \times n_\Sigma)$ on $\Sigma$,
6. $\mathcal{A}^- \cdot n_\Sigma = 0$ on $\Sigma$,
7. $\mathcal{A}^+ \times n_\Gamma = 0$ on $\Gamma$. -/
def SatisfiesMagPotBVPPhys (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (ω σ μ₀ μ_r : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
  (∀ x ∈ Ωm,
    curlCurl3DC Aminus x - (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x = 0) ∧
  (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
  (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
  (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
    ((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
  (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
  (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0)

lemma satisfiesMagPotBVPPhys_def (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (ω σ μ₀ μ_r : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm,
        curlCurl3DC Aminus x - (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

@[simp, grind =]
lemma satisfiesMagPotBVPPhys_iff {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R}
    {ω σ μ₀ μ_r : ℝ} {Js Aplus Aminus : Vec3R → Vec3C} :
    SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm,
        curlCurl3DC Aminus x - (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

/-- Three-dimensional boundary value problem for $(\mathcal{A}^+, \mathcal{A}^-)$ in asymptotic
parameters $(\mu_0, \delta, \varepsilon)$ under the $-2i\delta^{-2}$ convention. -/
def SatisfiesMagPotBVPAsymp (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (μ₀ δ ε : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
  (∀ x ∈ Ωm, curlCurl3DC Aminus x - (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
  (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
  (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
  (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
    ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
  (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
  (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0)

lemma satisfiesMagPotBVPAsymp_def (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (μ₀ δ ε : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPAsymp Ω₀ Ωm S G nS nG μ₀ δ ε Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x - (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

@[simp, grind =]
lemma satisfiesMagPotBVPAsymp_iff {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R}
    {μ₀ δ ε : ℝ} {Js Aplus Aminus : Vec3R → Vec3C} :
    SatisfiesMagPotBVPAsymp Ω₀ Ωm S G nS nG μ₀ δ ε Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x - (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

/-- Exact equivalence between the physical magnetic vector potential system and its rescaled
$(\delta, \varepsilon)$-system when $\delta = \sqrt{2 / (\omega \sigma \mu_r \mu_0)}$ and
$\varepsilon = (\mu_r \delta)^{-1}$ for $\omega, \sigma, \mu_r, \mu_0 > 0$. -/
theorem satisfiesMagPotBVPPhys_iff_asymp (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    {ω σ μ₀ μ_r : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀)
    (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ↔
      SatisfiesMagPotBVPAsymp Ω₀ Ωm S G nS nG μ₀ (skinDepth ω σ μ_r μ₀)
        (epsParam ω σ μ_r μ₀) Js Aplus Aminus := by
  have hcoeff : 2 * Complex.I * (((skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ) : ℂ) =
      Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ) := by
    have h2' : 2 * (skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 = ω * σ * μ₀ * μ_r := by
      linarith [two_mul_skinDepth_inv_sq hω hσ hμr hμ₀]
    calc 2 * Complex.I * (((skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ) : ℂ)
        = Complex.I * (((2 * (skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      _ = Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ) := by rw [h2']
  simp only [satisfiesMagPotBVPPhys_iff, satisfiesMagPotBVPAsymp_iff, hcoeff,
    skinDepth_mul_epsParam hω hσ hμr hμ₀]

/-- Conjugate $+i\omega$ time-harmonic counterpart of `SatisfiesMagPotBVPPhys` in physical
parameters $(\omega, \sigma, \mu_0, \mu_r)$. -/
def SatisfiesMagPotBVPPlusPhys (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (ω σ μ₀ μ_r : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
  (∀ x ∈ Ωm,
    curlCurl3DC Aminus x + (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x = 0) ∧
  (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
  (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
  (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
    ((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
  (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
  (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0)

lemma satisfiesMagPotBVPPlusPhys_def (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (ω σ μ₀ μ_r : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPlusPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm,
        curlCurl3DC Aminus x + (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

@[simp, grind =]
lemma satisfiesMagPotBVPPlusPhys_iff {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R}
    {ω σ μ₀ μ_r : ℝ} {Js Aplus Aminus : Vec3R → Vec3C} :
    SatisfiesMagPotBVPPlusPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm,
        curlCurl3DC Aminus x + (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

/-- Conjugate $+2i\delta^{-2}$ time-harmonic counterpart of `SatisfiesMagPotBVPAsymp` in
asymptotic parameters $(\mu_0, \delta, \varepsilon)$. -/
def SatisfiesMagPotBVPPlusAsymp (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (μ₀ δ ε : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
  (∀ x ∈ Ωm, curlCurl3DC Aminus x + (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
  (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
  (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
  (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
    ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
  (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
  (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0)

lemma satisfiesMagPotBVPPlusAsymp_def (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (μ₀ δ ε : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPlusAsymp Ω₀ Ωm S G nS nG μ₀ δ ε Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x + (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

@[simp, grind =]
lemma satisfiesMagPotBVPPlusAsymp_iff {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R}
    {μ₀ δ ε : ℝ} {Js Aplus Aminus : Vec3R → Vec3C} :
    SatisfiesMagPotBVPPlusAsymp Ω₀ Ωm S G nS nG μ₀ δ ε Js Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = (μ₀ : ℂ) • Js x) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x + (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = 0) := Iff.rfl

/-- Exact equivalence between the $+i\omega$ physical magnetic vector potential system and its
$+2i\delta^{-2}$ asymptotic $(\delta, \varepsilon)$-system for
$\omega, \sigma, \mu_r, \mu_0 > 0$. -/
theorem satisfiesMagPotBVPPlusPhys_iff_asymp (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    {ω σ μ₀ μ_r : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀)
    (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPlusPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ↔
      SatisfiesMagPotBVPPlusAsymp Ω₀ Ωm S G nS nG μ₀ (skinDepth ω σ μ_r μ₀)
        (epsParam ω σ μ_r μ₀) Js Aplus Aminus := by
  have hcoeff : 2 * Complex.I * (((skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ) : ℂ) =
      Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ) := by
    have h2' : 2 * (skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 = ω * σ * μ₀ * μ_r := by
      linarith [two_mul_skinDepth_inv_sq hω hσ hμr hμ₀]
    calc 2 * Complex.I * (((skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ) : ℂ)
        = Complex.I * (((2 * (skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
      _ = Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ) := by rw [h2']
  simp only [satisfiesMagPotBVPPlusPhys_iff, satisfiesMagPotBVPPlusAsymp_iff, hcoeff,
    skinDepth_mul_epsParam hω hσ hμr hμ₀]

private lemma partialDerivC_star (i : Fin 3) (f : Vec3R → ℂ) (x : Vec3R) :
    partialDerivC i (fun y ↦ star (f y)) x = star (partialDerivC i f x) := by
  rw [partialDerivC_def, partialDerivC_def]
  change fderiv ℝ (⇑Complex.conjCLE ∘ f) x (stdBasisR i) =
    Complex.conjCLE (fderiv ℝ f x (stdBasisR i))
  rw [Complex.conjCLE.comp_fderiv]; rfl

private lemma curl3DC_star (u : Vec3R → Vec3C) (x : Vec3R) :
    curl3DC (fun y ↦ star (u y)) x = star (curl3DC u x) := by
  ext i; fin_cases i
  · simp only [Fin.zero_eta, curl3DC_apply_zero, Pi.star_apply]
    rw [partialDerivC_star, partialDerivC_star, star_sub]
  · simp only [Fin.mk_one, curl3DC_apply_one, Pi.star_apply]
    rw [partialDerivC_star, partialDerivC_star, star_sub]
  · simp only [Fin.reduceFinMk, curl3DC_apply_two, Pi.star_apply]
    rw [partialDerivC_star, partialDerivC_star, star_sub]

private lemma div3DC_star (u : Vec3R → Vec3C) (x : Vec3R) :
    div3DC (fun y ↦ star (u y)) x = star (div3DC u x) := by
  rw [div3DC_def, div3DC_def, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simpa using partialDerivC_star i (fun y ↦ u y i) x

private lemma curlCurl3DC_star (u : Vec3R → Vec3C) (x : Vec3R) :
    curlCurl3DC (fun y ↦ star (u y)) x = star (curlCurl3DC u x) := by
  rw [curlCurl3DC_def, curlCurl3DC_def, show curl3DC (fun y ↦ star (u y)) =
    fun y ↦ star (curl3DC u y) from funext (curl3DC_star u), curl3DC_star]

private lemma star_crossProduct_realToComplexVec (v : Vec3C) (n : Vec3R) :
    star v ⨯₃ realToComplexVec n = star (v ⨯₃ realToComplexVec n) := by
  ext i; fin_cases i <;> simp [cross_apply]

private lemma star_dotProduct_realToComplexVec (v : Vec3C) (n : Vec3R) :
    star v ⬝ᵥ realToComplexVec n = star (v ⬝ᵥ realToComplexVec n) := by
  simp [dotProduct, Fin.sum_univ_three]

/-- Complex conjugation exchanges the $-i\omega$ magnetic vector potential system
`SatisfiesMagPotBVPPhys` and the $+i\omega$ system `SatisfiesMagPotBVPPlusPhys` unconditionally. -/
theorem satisfiesMagPotBVPPlusPhys_conj_iff (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (ω σ μ₀ μ_r : ℝ) (Js Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPlusPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r
      (fun x ↦ star (Js x)) (fun x ↦ star (Aplus x)) (fun x ↦ star (Aminus x)) ↔
      SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus := by
  simp only [satisfiesMagPotBVPPlusPhys_iff, satisfiesMagPotBVPPhys_iff, curlCurl3DC_star,
    div3DC_star, curl3DC_star, star_crossProduct_realToComplexVec,
    star_dotProduct_realToComplexVec, star_eq_zero]
  refine and_congr ?_ (and_congr ?_ (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ Iff.rfl))))
  · refine forall₂_congr fun x _ ↦ ?_
    have hsmul : ((μ₀ : ℂ) • star (Js x)) = star ((μ₀ : ℂ) • Js x) := by ext i; simp
    rw [hsmul, star_inj]
  · refine forall₂_congr fun x _ ↦ ?_
    have hterm : star (curlCurl3DC Aminus x) +
        (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • star (Aminus x) =
        star (curlCurl3DC Aminus x -
          (Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ)) • Aminus x) := by
      ext i; simp [sub_eq_add_neg, mul_comm]
    rw [hterm, star_eq_zero]
  · exact forall₂_congr fun x _ ↦ star_inj
  · refine forall₂_congr fun x _ ↦ ?_
    have hsmul : (((μ_r⁻¹ : ℝ) : ℂ) • star (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) =
        star (((μ_r⁻¹ : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) := by
      ext i; simp
    rw [hsmul, star_inj]

/-- Non-homogeneous outer boundary modification of `SatisfiesMagPotBVPAsymp` with $J_s = 0$ and
prescribed outer tangential trace $\mathcal{A}^+ \times n_\Gamma = G_{\mathrm{bd}} \times n_\Gamma$
on $\Gamma$ under the $-2i\delta^{-2}$ convention. -/
def SatisfiesMagPotBVPNonHomog (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (δ ε : ℝ) (Gbd Aplus Aminus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, curlCurl3DC Aplus x = 0) ∧
  (∀ x ∈ Ωm, curlCurl3DC Aminus x - (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
  (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
  (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
  (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
    ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
  (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
  (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = Gbd x ⨯₃ realToComplexVec (nG x))

lemma satisfiesMagPotBVPNonHomog_def (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (δ ε : ℝ) (Gbd Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPNonHomog Ω₀ Ωm S G nS nG δ ε Gbd Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = 0) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x - (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = Gbd x ⨯₃ realToComplexVec (nG x)) := Iff.rfl

@[simp, grind =]
lemma satisfiesMagPotBVPNonHomog_iff {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R}
    {δ ε : ℝ} {Gbd Aplus Aminus : Vec3R → Vec3C} :
    SatisfiesMagPotBVPNonHomog Ω₀ Ωm S G nS nG δ ε Gbd Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = 0) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x - (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = Gbd x ⨯₃ realToComplexVec (nG x)) := Iff.rfl

/-- For zero boundary datum $G_{\mathrm{bd}} = 0$, `SatisfiesMagPotBVPNonHomog` coincides with
`SatisfiesMagPotBVPAsymp` at $J_s = 0$ for any $\mu_0$. -/
theorem satisfiesMagPotBVPNonHomog_zero_iff (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (μ₀ δ ε : ℝ) (Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPNonHomog Ω₀ Ωm S G nS nG δ ε 0 Aplus Aminus ↔
      SatisfiesMagPotBVPAsymp Ω₀ Ωm S G nS nG μ₀ δ ε 0 Aplus Aminus := by
  simp [satisfiesMagPotBVPNonHomog_iff, satisfiesMagPotBVPAsymp_iff]

/-- Non-homogeneous outer boundary modification of `SatisfiesMagPotBVPPlusAsymp` with $J_s = 0$ and
$\mathcal{A}^+ \times n_\Gamma = G_{\mathrm{bd}} \times n_\Gamma$ on $\Gamma$ under the
$+2i\delta^{-2}$ convention. -/
def SatisfiesMagPotBVPPlusNonHomog (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (δ ε : ℝ) (Gbd Aplus Aminus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, curlCurl3DC Aplus x = 0) ∧
  (∀ x ∈ Ωm, curlCurl3DC Aminus x + (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
  (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
  (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
  (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
    ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
  (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
  (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = Gbd x ⨯₃ realToComplexVec (nG x))

lemma satisfiesMagPotBVPPlusNonHomog_def (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (δ ε : ℝ) (Gbd Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPlusNonHomog Ω₀ Ωm S G nS nG δ ε Gbd Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = 0) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x + (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = Gbd x ⨯₃ realToComplexVec (nG x)) := Iff.rfl

@[simp, grind =]
lemma satisfiesMagPotBVPPlusNonHomog_iff {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R}
    {δ ε : ℝ} {Gbd Aplus Aminus : Vec3R → Vec3C} :
    SatisfiesMagPotBVPPlusNonHomog Ω₀ Ωm S G nS nG δ ε Gbd Aplus Aminus ↔
      (∀ x ∈ Ω₀, curlCurl3DC Aplus x = 0) ∧
      (∀ x ∈ Ωm, curlCurl3DC Aminus x + (2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ)) • Aminus x = 0) ∧
      (∀ x ∈ Ωm, div3DC Aminus x = 0) ∧
      (∀ x ∈ S, Aplus x ⨯₃ realToComplexVec (nS x) = Aminus x ⨯₃ realToComplexVec (nS x)) ∧
      (∀ x ∈ S, curl3DC Aplus x ⨯₃ realToComplexVec (nS x) =
        ((δ * ε : ℝ) : ℂ) • (curl3DC Aminus x ⨯₃ realToComplexVec (nS x))) ∧
      (∀ x ∈ S, Aminus x ⬝ᵥ realToComplexVec (nS x) = 0) ∧
      (∀ x ∈ G, Aplus x ⨯₃ realToComplexVec (nG x) = Gbd x ⨯₃ realToComplexVec (nG x)) := Iff.rfl

/-- For zero boundary datum $G_{\mathrm{bd}} = 0$, `SatisfiesMagPotBVPPlusNonHomog` coincides with
`SatisfiesMagPotBVPPlusAsymp` at $J_s = 0$ for any $\mu_0$. -/
theorem satisfiesMagPotBVPPlusNonHomog_zero_iff (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R)
    (μ₀ δ ε : ℝ) (Aplus Aminus : Vec3R → Vec3C) :
    SatisfiesMagPotBVPPlusNonHomog Ω₀ Ωm S G nS nG δ ε 0 Aplus Aminus ↔
      SatisfiesMagPotBVPPlusAsymp Ω₀ Ωm S G nS nG μ₀ δ ε 0 Aplus Aminus := by
  simp [satisfiesMagPotBVPPlusNonHomog_iff, satisfiesMagPotBVPPlusAsymp_iff]

/-- Dielectric Coulomb gauge conditions $\nabla \cdot \mathcal{A}^+ = 0$ in $\Omega_0$ and
$\int_\Sigma \mathcal{A}^+ \cdot n_\Sigma\, \mathrm{d}S = 0$ with respect to the interface surface
measure $\mu_\Sigma$. -/
def SatisfiesDielectricGauge (Ω₀ : Set Vec3R) (μS : Measure Vec3R) (nS : Vec3R → Vec3R)
    (Aplus : Vec3R → Vec3C) : Prop :=
  (∀ x ∈ Ω₀, div3DC Aplus x = 0) ∧ ∫ x, Aplus x ⬝ᵥ realToComplexVec (nS x) ∂μS = 0

lemma satisfiesDielectricGauge_def (Ω₀ : Set Vec3R) (μS : Measure Vec3R) (nS : Vec3R → Vec3R)
    (Aplus : Vec3R → Vec3C) :
    SatisfiesDielectricGauge Ω₀ μS nS Aplus ↔
      (∀ x ∈ Ω₀, div3DC Aplus x = 0) ∧ ∫ x, Aplus x ⬝ᵥ realToComplexVec (nS x) ∂μS = 0 := Iff.rfl

@[simp, grind =]
lemma satisfiesDielectricGauge_iff {Ω₀ : Set Vec3R} {μS : Measure Vec3R} {nS : Vec3R → Vec3R}
    {Aplus : Vec3R → Vec3C} :
    SatisfiesDielectricGauge Ω₀ μS nS Aplus ↔
      (∀ x ∈ Ω₀, div3DC Aplus x = 0) ∧ ∫ x, Aplus x ⬝ᵥ realToComplexVec (nS x) ∂μS = 0 := Iff.rfl

private lemma div3DC_congr_nhds {u v : Vec3R → Vec3C} {x : Vec3R} (huv : u =ᶠ[nhds x] v) :
    div3DC u x = div3DC v x := by
  rw [div3DC_def, div3DC_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact partialDerivC_congr_nhds (huv.mono fun y hy ↦ congr_fun hy i) i

/-- Source divergence compatibility: on an open dielectric domain $\Omega_0$, if
$(\mathcal{A}^+, \mathcal{A}^-)$ satisfies `SatisfiesMagPotBVPPhys` with $\mu_0 \ne 0$ and
$\nabla \times \mathcal{A}^+$ is $C^2$ at $x \in \Omega_0$, then $\nabla \cdot J_s(x) = 0$. -/
theorem div3DC_source_eq_zero_of_satisfiesMagPotBVPPhys
    {Ω₀ Ωm S G : Set Vec3R} {nS nG : Vec3R → Vec3R} {ω σ μ₀ μ_r : ℝ}
    {Js Aplus Aminus : Vec3R → Vec3C} {x : Vec3R}
    (hΩ₀ : IsOpen Ω₀)
    (hBVP : SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus)
    (hμ₀ : μ₀ ≠ 0) (hx : x ∈ Ω₀) (hreg : ContDiffAt ℝ 2 (curl3DC Aplus) x) :
    div3DC Js x = 0 := by
  have hμ₀C : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀
  have hnhds : Js =ᶠ[nhds x] fun y ↦ μ₀⁻¹ • curlCurl3DC Aplus y := by
    filter_upwards [hΩ₀.mem_nhds hx] with y hy
    have heq := hBVP.1 y hy
    ext i
    have hi := congr_fun heq i
    simp only [Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_inv] at hi ⊢
    calc Js y i = (μ₀ : ℂ)⁻¹ * ((μ₀ : ℂ) * Js y i) := by field_simp [hμ₀C]
      _ = (μ₀ : ℂ)⁻¹ * curlCurl3DC Aplus y i := by rw [← hi]
  rw [div3DC_congr_nhds hnhds, div3DC_def]
  have hsmul : (∑ i : Fin 3, partialDerivC i (fun y ↦ (μ₀⁻¹ • curlCurl3DC Aplus y) i) x) =
      (μ₀⁻¹ : ℝ) • div3DC (curl3DC (curl3DC Aplus)) x := by
    rw [div3DC_def, Complex.real_smul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfun : (fun y : Vec3R ↦ (μ₀⁻¹ • curlCurl3DC Aplus y) i) =
        fun y : Vec3R ↦ μ₀⁻¹ • curl3DC (curl3DC Aplus) y i := funext fun y ↦ rfl
    rw [hfun, partialDerivC_smul_real, Complex.real_smul]
  rw [hsmul, div3DC_curl3DC hreg, smul_zero]

end BoundaryValueProblem

/-! ### Three-Dimensional Skin-Effect and Negative BVP Witnesses -/

section BVPWitnesses

private def shearField1 (f : ℝ → ℂ) (x : Vec3R) : Vec3C := ![0, f (x 0), 0]
private def shearField2 (g : ℝ → ℂ) (x : Vec3R) : Vec3C := ![0, 0, g (x 0)]

private lemma partialDerivC_comp_coord0 {f : ℝ → ℂ} {d : ℂ} {x : Vec3R}
    (hf : HasDerivAt f d (x 0)) (i : Fin 3) :
    partialDerivC i (fun y : Vec3R ↦ f (y 0)) x = if i = 0 then d else 0 := by
  let p0 : Vec3R →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  have hfd : HasFDerivAt (fun y : Vec3R ↦ f (y 0))
      ((ContinuousLinearMap.toSpanSingleton ℝ d).comp p0) x :=
    hf.hasFDerivAt.comp x p0.hasFDerivAt
  rw [partialDerivC_def, hfd.fderiv]
  simp only [ContinuousLinearMap.comp_apply, p0, ContinuousLinearMap.proj_apply,
    ContinuousLinearMap.toSpanSingleton_apply, stdBasisR_apply]
  fin_cases i <;> simp

private lemma div3DC_shearField1 (f : ℝ → ℂ) {d : ℂ} {x : Vec3R} (hf : HasDerivAt f d (x 0)) :
    div3DC (shearField1 f) x = 0 := by
  rw [div3DC_def, Fin.sum_univ_three]; simp [shearField1, partialDerivC_comp_coord0 hf]

private lemma curl3DC_shearField1 (f : ℝ → ℂ) {d : ℂ} {x : Vec3R} (hf : HasDerivAt f d (x 0)) :
    curl3DC (shearField1 f) x = ![0, 0, d] := by
  ext i; fin_cases i <;> simp [shearField1, partialDerivC_comp_coord0 hf]

private lemma curl3DC_shearField2 (g : ℝ → ℂ) {d : ℂ} {x : Vec3R} (hg : HasDerivAt g d (x 0)) :
    curl3DC (shearField2 g) x = ![0, -d, 0] := by
  ext i; fin_cases i <;> simp [shearField2, partialDerivC_comp_coord0 hg]

/-- Non-vacuity witness for `SatisfiesMagPotBVPPhys` and `SatisfiesDielectricGauge`: for arbitrary
physical parameters $\omega, \sigma, \mu_r, \mu_0 > 0$ and any interface measure $\mu_\Sigma$,
there exist disjoint finite-positive-measure three-dimensional dielectric and ferromagnetic boxes
$\Omega_0, \Omega_- \subset \mathbb{R}^3$ and smooth nonzero skin-effect fields
$(\mathcal{A}^+, \mathcal{A}^-, J_s)$ jointly solving `SatisfiesMagPotBVPPhys`,
`SatisfiesMagPotBVPAsymp`, and `SatisfiesDielectricGauge`. -/
theorem exists_satisfiesMagPotBVPPhys_skinEffect {ω σ μ₀ μ_r : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (μS : Measure Vec3R) :
    ∃ (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R) (Js Aplus Aminus : Vec3R → Vec3C),
      0 < volume Ω₀ ∧ volume Ω₀ < ⊤ ∧ 0 < volume Ωm ∧ volume Ωm < ⊤ ∧ Disjoint Ω₀ Ωm ∧
      Aplus ≠ 0 ∧ Aminus ≠ 0 ∧ Js ≠ 0 ∧
      SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus ∧
      SatisfiesDielectricGauge Ω₀ μS nS Aplus := by
  let Ω₀ : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1
  let Ωm : Set Vec3R :=
    Set.univ.pi fun i : Fin 3 ↦ if i = 0 then Set.Ioo (-1 : ℝ) 0 else Set.Ioo (0 : ℝ) 1
  let S : Set Vec3R := {x : Vec3R | x 0 = 0}
  let G : Set Vec3R := {x : Vec3R | x 0 = 1}
  let nS : Vec3R → Vec3R := fun _ ↦ -stdBasisR 0
  let nG : Vec3R → Vec3R := fun _ ↦ stdBasisR 0
  let δ : ℝ := skinDepth ω σ μ_r μ₀
  let κ : ℂ := (1 - Complex.I) / (δ : ℂ)
  let m : ℂ := ((μ_r⁻¹ : ℝ) : ℂ) * κ
  let fplus : ℝ → ℂ := fun t ↦ 1 + m * (t : ℂ) - (1 + m) * (t : ℂ) ^ 2
  let fminus : ℝ → ℂ := fun t ↦ Complex.exp (κ * (t : ℂ))
  let Aplus : Vec3R → Vec3C := shearField1 fplus
  let Aminus : Vec3R → Vec3C := shearField1 fminus
  let Js : Vec3R → Vec3C := fun _ ↦ (μ₀⁻¹ : ℝ) • ![0, 2 * (1 + m), 0]
  have hvol₀ : volume Ω₀ = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = 1
    rw [Measure.pi_pi]; simp [Real.volume_Ioo]
  have hvolm : volume Ωm = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = 1
    rw [Measure.pi_pi, Fin.prod_univ_three]; simp [Real.volume_Ioo]
  have hdisj : Disjoint Ω₀ Ωm := Set.disjoint_left.mpr fun x hx₀ hxm ↦ by
    have h1 : 0 < x 0 := (hx₀ 0 (Set.mem_univ 0)).1
    have h2 : x 0 < 0 := (hxm 0 (Set.mem_univ 0)).2
    linarith
  have hdfminus : ∀ t : ℝ, HasDerivAt fminus (κ * fminus t) t := fun t ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ κ * (s : ℂ)) (κ * 1) t :=
      Complex.ofRealCLM.hasDerivAt.const_mul κ
    simpa [fminus, mul_comm] using hlin.cexp
  have hdd_fminus : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ κ * fminus s) (κ ^ 2 * fminus t) t :=
    fun t ↦ by simpa [sq, mul_assoc] using (hdfminus t).const_mul κ
  have hdfplus : ∀ t : ℝ, HasDerivAt fplus (m - 2 * (1 + m) * (t : ℂ)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have ht2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (t : ℂ) * 1) t := by
      simpa using ht.fun_pow 2
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + m * (s : ℂ)) (0 + m * 1) t :=
      (hasDerivAt_const t (1 : ℂ)).add (ht.const_mul m)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 + m) * (s : ℂ) ^ 2) ((1 + m) * (2 * (t : ℂ) * 1)) t :=
      ht2.const_mul (1 + m)
    convert h1.sub h2 using 1; ring
  have hdd_fplus : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ m - 2 * (1 + m) * (s : ℂ)) (-2 * (1 + m)) t := fun t ↦ by
    have ht : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
    have hmul : HasDerivAt (fun s : ℝ ↦ 2 * (1 + m) * (s : ℂ)) (2 * (1 + m) * 1) t :=
      ht.const_mul (2 * (1 + m))
    convert (hasDerivAt_const t m).sub hmul using 1; ring
  have hcurl_minus : curl3DC Aminus = shearField2 (fun s ↦ κ * fminus s) :=
    funext fun y ↦ curl3DC_shearField1 fminus (hdfminus (y 0))
  have hcurl_plus : curl3DC Aplus = shearField2 (fun s ↦ m - 2 * (1 + m) * (s : ℂ)) :=
    funext fun y ↦ curl3DC_shearField1 fplus (hdfplus (y 0))
  have hκ_sq : -κ ^ 2 = Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ) := by
    have h1i : (1 - Complex.I) ^ 2 = -2 * Complex.I := by
      apply Complex.ext <;> simp [pow_two]; norm_num
    have h2' : 2 * δ⁻¹ ^ 2 = ω * σ * μ₀ * μ_r := by
      dsimp [δ]; linarith [two_mul_skinDepth_inv_sq hω hσ hμr hμ₀]
    calc -κ ^ 2 = -((1 - Complex.I) ^ 2 / (δ : ℂ) ^ 2) := by dsimp [κ]; rw [div_pow]
      _ = Complex.I * (((2 * δ⁻¹ ^ 2 : ℝ)) : ℂ) := by rw [h1i]; push_cast; ring
      _ = Complex.I * ((ω * σ * μ₀ * μ_r : ℝ) : ℂ) := by rw [h2']
  refine ⟨Ω₀, Ωm, S, G, nS, nG, Js, Aplus, Aminus, by simp [hvol₀], by simp [hvol₀],
    by simp [hvolm], by simp [hvolm], hdisj, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; have h1 := congr_fun (congr_fun h0 0) 1; simp [Aplus, shearField1, fplus] at h1
  · intro h0; have h1 := congr_fun (congr_fun h0 0) 1; simp [Aminus, shearField1, fminus] at h1
  · intro h0
    have h1 := congr_fun (congr_fun h0 0) 1
    have h1m : 1 + m ≠ 0 := by
      intro hm0
      have hre : (1 + m).re = 1 + μ_r⁻¹ * δ⁻¹ := by
        have hκre : κ = ((δ⁻¹ : ℝ) : ℂ) - ((δ⁻¹ : ℝ) : ℂ) * Complex.I := by
          dsimp [κ]; rw [div_eq_mul_inv, Complex.ofReal_inv]; ring
        rw [show m = ((μ_r⁻¹ : ℝ) : ℂ) * κ from rfl, hκre]
        simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.sub_re, Complex.I_re, Complex.sub_im, Complex.I_im,
          mul_zero, sub_zero, mul_one, zero_mul, zero_sub]
      rw [hm0, Complex.zero_re] at hre
      have hδ := skinDepth_pos hω hσ hμr hμ₀
      have hpos : 0 < μ_r⁻¹ * δ⁻¹ := by positivity
      linarith
    simp [Js, Complex.real_smul, hμ₀.ne', h1m] at h1
  · rw [satisfiesMagPotBVPPhys_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      rw [curlCurl3DC_def, hcurl_plus, curl3DC_shearField2 _ (hdd_fplus (x 0))]
      have hμC : (μ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμ₀.ne'
      ext i; fin_cases i <;> simp [Js, Complex.real_smul, mul_inv_cancel_left₀ hμC]
    · intro x _
      rw [curlCurl3DC_def, hcurl_minus, curl3DC_shearField2 _ (hdd_fminus (x 0)), ← hκ_sq]
      ext i; fin_cases i <;> simp [Aminus, shearField1]
    · exact fun x _ ↦ div3DC_shearField1 fminus (hdfminus (x 0))
    · intro x hx
      have hx0 : x 0 = 0 := hx
      ext i; fin_cases i <;> simp [Aplus, Aminus, shearField1, fplus, fminus, hx0, nS, cross_apply]
    · intro x hx
      have hx0 : x 0 = 0 := hx
      rw [hcurl_plus, hcurl_minus]
      ext i; fin_cases i <;> simp [shearField2, fminus, hx0, m, nS, cross_apply]
    · intro x _; simp [Aminus, shearField1, nS, dotProduct, Fin.sum_univ_three]
    · intro x hx
      have hx1 : x 0 = 1 := hx
      have hf1 : fplus 1 = 0 := by dsimp [fplus]; ring
      ext i; fin_cases i <;> simp [Aplus, shearField1, hx1, hf1, nG, cross_apply]
  · rw [satisfiesDielectricGauge_iff]
    refine ⟨fun x _ ↦ div3DC_shearField1 fplus (hdfplus (x 0)), ?_⟩
    have hdot : ∀ x : Vec3R, Aplus x ⬝ᵥ realToComplexVec (nS x) = 0 := fun x ↦ by
      simp [Aplus, shearField1, nS, dotProduct, Fin.sum_univ_three]
    simp [hdot]

/-- Non-tautology witness for `SatisfiesMagPotBVPPhys` on non-empty three-dimensional domains. -/
theorem exists_not_satisfiesMagPotBVPPhys :
    ∃ (Ω₀ Ωm S G : Set Vec3R) (nS nG : Vec3R → Vec3R) (ω σ μ₀ μ_r : ℝ)
      (Js Aplus Aminus : Vec3R → Vec3C),
      0 < volume Ω₀ ∧ 0 < volume Ωm ∧
      ¬ SatisfiesMagPotBVPPhys Ω₀ Ωm S G nS nG ω σ μ₀ μ_r Js Aplus Aminus := by
  let Ω₀ : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (0 : ℝ) 1
  let Ωm : Set Vec3R := Set.univ.pi fun _ : Fin 3 ↦ Set.Ioo (-1 : ℝ) 0
  have hvol₀ : volume Ω₀ = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = 1
    rw [Measure.pi_pi]; simp [Real.volume_Ioo]
  have hvolm : volume Ωm = 1 := by
    change Measure.pi (fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi _) = 1
    rw [Measure.pi_pi]; simp [Real.volume_Ioo]
  refine ⟨Ω₀, Ωm, ∅, ∅, 0, 0, 1, 1, 1, 1, fun _ ↦ realToComplexVec (stdBasisR 0), 0, 0,
    by simp [hvol₀], by simp [hvolm], ?_⟩
  intro h
  have hx : (fun _ : Fin 3 ↦ (1 / 2 : ℝ)) ∈ Ω₀ := fun _ _ ↦ by norm_num
  have heq := congr_fun (h.1 _ hx) 0
  simp at heq

end BVPWitnesses

end Papers.arxiv_2302_10457
