module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Pironneau, Pierre-Henri Tournier,
   "Simulation of the 3D Radiative Transfer with Anisotropic Scattering for Convective Trails",
   arXiv:2306.05833, https://arxiv.org/abs/2306.05833. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Generalized
public import Papers.arxiv_2306_05833.PhaseAndPlanck

/-!
# Stratified 1D Radiative Transfer Approximation and Exponential Integrals

Formalization of Section 5 ("The Stratified One Dimensional Approximation") of Pironneau and
Tournier (`arXiv:2306.05833`) under standard Lean axioms:

1. **Optical thickness, 1D angular moments, boundary conditions, and equilibrium**:
   `opticalThickness`, derivative and strict monotonicity for continuous positive density $\rho$,
   1D angular moments `meanIntensity1D` ($J$), `flux1D` ($K$), and `secondMoment1D` ($L$) on
   $[-1, 1]$, moment bounds $|K| \le J$ and $L \le J$, half-range decomposition of $J$, specular
   boundary conditions `StratifiedBoundaryCond`, and radiative equilibrium
   `StratifiedRadiativeEquilibrium`.
2. **Composite cloud and Rayleigh 1D phase function**: `rayleighPhase1D` and `compositePhase1D`,
   specializations to the cloud ($b = 1$) and high-altitude Rayleigh ($b = \beta = 0$) regimes,
   nonnegativity for $b \in [0, 1]$, $|\beta| \le b$, $\mu, \mu' \in [-1, 1]$, and exact
   normalization $\frac{1}{2} \int_{-1}^1 p(\mu, \mu')\,\mathrm{d}\mu' = 1$.
3. **Moment reduction of the 1D scattering integral**: `stratifiedR`, `stratifiedP`,
   `stratifiedSource1D`, and `scatteringIntegral1D_eq_stratifiedRP` reducing the 1D scattering
   integral to $\mathcal{R} + \mathcal{P} \mu^2$.
4. **Exponential integrals $E_p(X)$**: `expIntegral`, real-part bridge
   `expIntegral_eq_re_expIntegralTail` to `Complex.expIntegralTail`, positivity, strict
   antitonicity on $(0, \infty)$, integration-by-parts recurrence, differentiation with respect to
   optical depth, and the $X = 0$ value $E_p(0) = 1 / (p - 1)$ for $p \ge 2$.

## Source correspondence

- `scatteringPHT.tex`, Section 5 (compiled lines 429–525):
  equations `\eqref{RTSlab1}`–`\eqref{jeq}`, Section 5.1 composite phase function, equations
  `\eqref{RTSlab2R}`–`\eqref{DefPRS}`, and Section 5.2 exponential integrals `\eqref{expintegr}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open Filter MeasureTheory Set
open scoped Interval Topology

/-! ### 1. Optical thickness, 1D angular moments, boundary conditions, and equilibrium -/

/-- Optical thickness $\tau(z) = \int_0^z \rho(z')\,\mathrm{d}z'$ as a function of altitude $z$. -/
def opticalThickness (ρ : ℝ → ℝ) (z : ℝ) : ℝ := ∫ z' in (0 : ℝ)..z, ρ z'

/-- Function-level unfolding lemma for `opticalThickness`. -/
theorem opticalThickness_def :
    opticalThickness = fun ρ : ℝ → ℝ ↦ fun z : ℝ ↦ ∫ z' in (0 : ℝ)..z, ρ z' := by
  funext ρ z; rw [opticalThickness]

/-- Pointwise evaluation lemma for `opticalThickness`. -/
theorem opticalThickness_apply (ρ : ℝ → ℝ) (z : ℝ) :
    opticalThickness ρ z = ∫ z' in (0 : ℝ)..z, ρ z' := by rw [opticalThickness]

/-- Optical thickness vanishes at $z = 0$. -/
@[simp] theorem opticalThickness_zero (ρ : ℝ → ℝ) : opticalThickness ρ 0 = 0 := by
  simp [opticalThickness_apply]

/-- Derivative of optical thickness with respect to altitude: $\mathrm{d}\tau / \mathrm{d}z =
\rho(z)$ whenever $\rho$ is continuous. -/
theorem hasDerivAt_opticalThickness {ρ : ℝ → ℝ} (hρ : Continuous ρ) (z : ℝ) :
    HasDerivAt (opticalThickness ρ) (ρ z) z :=
  intervalIntegral.integral_hasDerivAt_right (hρ.intervalIntegrable 0 z)
    (hρ.stronglyMeasurableAtFilter _ _) hρ.continuousAt

/-- Optical thickness is strictly increasing in altitude $z$ for continuous positive density
$\rho > 0$. -/
theorem opticalThickness_strictMono {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (hρ_pos : ∀ z, 0 < ρ z) : StrictMono (opticalThickness ρ) :=
  strictMono_of_deriv_pos fun z ↦ by
    rw [(hasDerivAt_opticalThickness hρ z).deriv]; exact hρ_pos z

/-- Zeroth 1D angular moment (mean intensity) $J = \frac{1}{2} \int_{-1}^1 I(\mu)\,
\mathrm{d}\mu$ (`\eqref{jeq}`). -/
def meanIntensity1D (I : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, I μ

/-- Pointwise evaluation lemma for `meanIntensity1D`. -/
theorem meanIntensity1D_apply (I : ℝ → ℝ) :
    meanIntensity1D I = (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, I μ := by rw [meanIntensity1D]

/-- First 1D angular moment (radiative flux) $K = \frac{1}{2} \int_{-1}^1 \mu I(\mu)\,
\mathrm{d}\mu$ (`\eqref{DefPRS}`). -/
def flux1D (I : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, μ * I μ

/-- Pointwise evaluation lemma for `flux1D`. -/
theorem flux1D_apply (I : ℝ → ℝ) :
    flux1D I = (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, μ * I μ := by rw [flux1D]

/-- Second 1D angular moment $L = \frac{1}{2} \int_{-1}^1 \mu^2 I(\mu)\,\mathrm{d}\mu$
(`\eqref{DefPRS}`). -/
def secondMoment1D (I : ℝ → ℝ) : ℝ := (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ

/-- Pointwise evaluation lemma for `secondMoment1D`. -/
theorem secondMoment1D_apply (I : ℝ → ℝ) :
    secondMoment1D I = (1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, μ ^ 2 * I μ := by rw [secondMoment1D]

/-- Mean intensity of a constant 1D radiance field equals the constant. -/
@[simp] theorem meanIntensity1D_const (c : ℝ) : meanIntensity1D (fun _ ↦ c) = c := by
  rw [meanIntensity1D_apply, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- Radiative flux of a constant 1D radiance field vanishes. -/
@[simp] theorem flux1D_const (c : ℝ) : flux1D (fun _ ↦ c) = 0 := by
  rw [flux1D_apply]
  have heq : (fun μ : ℝ ↦ μ * c) = fun μ ↦ c * μ := funext fun μ ↦ mul_comm μ c
  rw [heq, intervalIntegral.integral_const_mul, integral_id]
  norm_num

/-- Second angular moment of a constant 1D radiance field equals $c / 3$. -/
@[simp] theorem secondMoment1D_const (c : ℝ) : secondMoment1D (fun _ ↦ c) = c / 3 := by
  rw [secondMoment1D_apply]
  have heq : (fun μ : ℝ ↦ μ ^ 2 * c) = fun μ ↦ c * μ ^ 2 := funext fun μ ↦ mul_comm _ c
  rw [heq, intervalIntegral.integral_const_mul, integral_pow]
  norm_num; ring

/-- Nonnegativity of `meanIntensity1D` for nonnegative radiance on $[-1, 1]$. -/
theorem meanIntensity1D_nonneg {I : ℝ → ℝ} (hI : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ I μ) :
    0 ≤ meanIntensity1D I := by
  rw [meanIntensity1D_apply]
  exact mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) hI)

/-- Nonnegativity of `secondMoment1D` for nonnegative radiance on $[-1, 1]$. -/
theorem secondMoment1D_nonneg {I : ℝ → ℝ} (hI : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ I μ) :
    0 ≤ secondMoment1D I := by
  rw [secondMoment1D_apply]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun μ hμ ↦ ?_)
  exact mul_nonneg (sq_nonneg μ) (hI μ hμ)

/-- Radiative flux magnitude is bounded by mean intensity for integrable nonnegative radiance on
$[-1, 1]$: $|K| \le J$. -/
theorem abs_flux1D_le_meanIntensity1D {I : ℝ → ℝ}
    (hI_int : IntervalIntegrable I volume (-1) 1) (hI_nn : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ I μ) :
    |flux1D I| ≤ meanIntensity1D I := by
  rw [flux1D_apply, meanIntensity1D_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hmul_int : IntervalIntegrable (fun μ : ℝ ↦ μ * I μ) volume (-1) 1 :=
    hI_int.continuousOn_mul continuous_id.continuousOn
  calc |∫ μ in (-1 : ℝ)..1, μ * I μ|
    _ ≤ ∫ μ in (-1 : ℝ)..1, ‖μ * I μ‖ :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ ≤ ∫ μ in (-1 : ℝ)..1, I μ := by
      refine intervalIntegral.integral_mono_on (by norm_num) hmul_int.norm hI_int fun μ hμ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hI_nn μ hμ)]
      exact mul_le_of_le_one_left (hI_nn μ hμ) (abs_le.mpr ⟨hμ.1, hμ.2⟩)

/-- Second angular moment is bounded by mean intensity for integrable nonnegative radiance on
$[-1, 1]$: $L \le J$. -/
theorem secondMoment1D_le_meanIntensity1D {I : ℝ → ℝ}
    (hI_int : IntervalIntegrable I volume (-1) 1) (hI_nn : ∀ μ ∈ Icc (-1 : ℝ) 1, 0 ≤ I μ) :
    secondMoment1D I ≤ meanIntensity1D I := by
  rw [secondMoment1D_apply, meanIntensity1D_apply]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsq_int : IntervalIntegrable (fun μ : ℝ ↦ μ ^ 2 * I μ) volume (-1) 1 :=
    hI_int.continuousOn_mul (continuous_pow 2).continuousOn
  refine intervalIntegral.integral_mono_on (by norm_num) hsq_int hI_int fun μ hμ ↦ ?_
  exact mul_le_of_le_one_left (hI_nn μ hμ) (by nlinarith [hμ.1, hμ.2])

/-- Half-range decomposition of 1D mean intensity:
$J = \frac{1}{2} \left(\int_0^1 I(\mu)\,\mathrm{d}\mu + \int_0^1 I(-\mu)\,\mathrm{d}\mu\right)$.
-/
theorem meanIntensity1D_eq_split {I : ℝ → ℝ} (hI_int : IntervalIntegrable I volume (-1) 1) :
    meanIntensity1D I =
      (1 / 2 : ℝ) * ((∫ μ in (0 : ℝ)..1, I μ) + (∫ μ in (0 : ℝ)..1, I (-μ))) := by
  rw [meanIntensity1D_apply]
  have h1 : IntervalIntegrable I volume (-1) 0 := hI_int.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable I volume 0 1 := hI_int.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ μ in (-1 : ℝ)..0, I μ = ∫ μ in (0 : ℝ)..1, I (-μ) := by
    simp [intervalIntegral.integral_comp_neg]
  rw [hneg, add_comm]

/-- Stratified 1D radiative transfer boundary conditions (`\eqref{RTSlab2}`): specular ground
reflection $r_\nu$ plus bottom boundary source $\mu Q^+_\nu$ at $\tau = 0$, and top boundary
source $\mu Q^-_\nu$ at $\tau = Z$, for all $0 < \mu < 1$. -/
def StratifiedBoundaryCond (Z r Q_plus Q_minus : ℝ) (I : ℝ → ℝ → ℝ) : Prop :=
  ∀ μ ∈ Ioo (0 : ℝ) 1,
    I 0 μ = r * I 0 (-μ) + μ * Q_plus ∧ I Z (-μ) = μ * Q_minus

/-- Characterization of `StratifiedBoundaryCond`. -/
theorem stratifiedBoundaryCond_iff (Z r Q_plus Q_minus : ℝ) (I : ℝ → ℝ → ℝ) :
    StratifiedBoundaryCond Z r Q_plus Q_minus I ↔
      ∀ μ ∈ Ioo (0 : ℝ) 1,
        I 0 μ = r * I 0 (-μ) + μ * Q_plus ∧ I Z (-μ) = μ * Q_minus :=
  Iff.rfl

/-- Stratified 1D radiative equilibrium condition (`\eqref{RTSlab3}`) at optical depth $\tau$:
$\int_0^\infty \kappa_\nu (1 - a_\nu) B_\nu(T(\tau))\,\mathrm{d}\nu =
\int_0^\infty \kappa_\nu (1 - a_\nu) J_\nu(\tau)\,\mathrm{d}\nu$. -/
def StratifiedRadiativeEquilibrium (h c k : ℝ) (κ a T : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ) (τ : ℝ) : Prop :=
  ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν (T τ) =
    ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * meanIntensity1D (I ν τ)

/-- Characterization of `StratifiedRadiativeEquilibrium`. -/
theorem stratifiedRadiativeEquilibrium_iff (h c k : ℝ) (κ a T : ℝ → ℝ)
    (I : ℝ → ℝ → ℝ → ℝ) (τ : ℝ) :
    StratifiedRadiativeEquilibrium h c k κ a T I τ ↔
      ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * planckFun h c k ν (T τ) =
        ∫ ν in Ioi (0 : ℝ), κ ν * (1 - a ν) * meanIntensity1D (I ν τ) :=
  Iff.rfl

/-- Monotonicity of equilibrium temperature $T_1(\tau) \le T_2(\tau)$ under
`StratifiedRadiativeEquilibrium` when $J_1(\nu, \tau) \le J_2(\nu, \tau)$ on $(0, \infty)$. -/
theorem stratifiedTempUpdate_mono {h c k τ : ℝ} {κ a T₁ T₂ : ℝ → ℝ}
    {I₁ I₂ : ℝ → ℝ → ℝ → ℝ}
    (hh : 0 < h) (hc : 0 < c) (hk : 0 < k) (hT₂ : 0 < T₂ τ)
    (hκa_nn : ∀ ν ∈ Ioi (0 : ℝ), 0 ≤ κ ν * (1 - a ν))
    (hB₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν (T₁ τ)) (Ioi 0))
    (hB₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * planckFun h c k ν (T₂ τ)) (Ioi 0))
    (hJ₁_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * meanIntensity1D (I₁ ν τ)) (Ioi 0))
    (hJ₂_int : IntegrableOn (fun ν ↦ κ ν * (1 - a ν) * meanIntensity1D (I₂ ν τ)) (Ioi 0))
    (hpos_band : ∃ r₁ r₂, 0 ≤ r₁ ∧ r₁ < r₂ ∧ ∀ ν ∈ Ioo r₁ r₂, 0 < κ ν * (1 - a ν))
    (hEq₁ : StratifiedRadiativeEquilibrium h c k κ a T₁ I₁ τ)
    (hEq₂ : StratifiedRadiativeEquilibrium h c k κ a T₂ I₂ τ)
    (hJ_le : ∀ ν ∈ Ioi (0 : ℝ), meanIntensity1D (I₁ ν τ) ≤ meanIntensity1D (I₂ ν τ)) :
    T₁ τ ≤ T₂ τ :=
  tempUpdate_mono hh hc hk hT₂ hκa_nn hB₁_int hB₂_int hJ₁_int hJ₂_int hpos_band
    ((stratifiedRadiativeEquilibrium_iff h c k κ a T₁ I₁ τ).mp hEq₁)
    ((stratifiedRadiativeEquilibrium_iff h c k κ a T₂ I₂ τ).mp hEq₂) hJ_le

/-! ### 2. Composite cloud and Rayleigh 1D phase function (Section 5.1) -/

/-- Azimuthally averaged Rayleigh 1D phase function
$p_{\mathrm{Ray}}(\mu, \mu') = \frac{3}{16} (3 - \mu^2 + (3 \mu^2 - 1) \mu'^2)$
(Section 5.1, line 466). -/
def rayleighPhase1D (μ μ' : ℝ) : ℝ :=
  (3 / 16 : ℝ) * (3 - μ ^ 2 + (3 * μ ^ 2 - 1) * μ' ^ 2)

/-- Pointwise evaluation lemma for `rayleighPhase1D`. -/
theorem rayleighPhase1D_apply (μ μ' : ℝ) :
    rayleighPhase1D μ μ' = (3 / 16 : ℝ) * (3 - μ ^ 2 + (3 * μ ^ 2 - 1) * μ' ^ 2) := by
  rw [rayleighPhase1D]

/-- Symmetry of the 1D Rayleigh phase function: $p_{\mathrm{Ray}}(\mu, \mu') =
p_{\mathrm{Ray}}(\mu', \mu)$. -/
theorem rayleighPhase1D_symm (μ μ' : ℝ) :
    rayleighPhase1D μ μ' = rayleighPhase1D μ' μ := by
  simp only [rayleighPhase1D_apply]; ring

/-- Nonnegativity of the 1D Rayleigh phase function on $[-1, 1]^2$. -/
theorem rayleighPhase1D_nonneg {μ μ' : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 1)
    (hμ' : μ' ∈ Icc (-1 : ℝ) 1) : 0 ≤ rayleighPhase1D μ μ' := by
  rw [rayleighPhase1D_apply]
  have h1 : 0 ≤ 1 - μ ^ 2 := by nlinarith [hμ.1, hμ.2]
  have h2 : 0 ≤ 1 - μ' ^ 2 := by nlinarith [hμ'.1, hμ'.2]
  have hid : 3 - μ ^ 2 + (3 * μ ^ 2 - 1) * μ' ^ 2 =
      (1 - μ ^ 2) * (1 - μ' ^ 2) + 2 + 2 * (μ * μ') ^ 2 := by ring
  rw [hid]
  nlinarith [sq_nonneg (μ * μ')]

/-- Half-range integral of the 1D Rayleigh phase function:
$\frac{1}{2} \int_{-1}^1 p_{\mathrm{Ray}}(\mu, \mu')\,\mathrm{d}\mu' = \frac{1}{2}$. -/
theorem integral_rayleighPhase1D_eq_half (μ : ℝ) :
    (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, rayleighPhase1D μ μ' = 1 / 2 := by
  have heq : (fun μ' : ℝ ↦ rayleighPhase1D μ μ') =
      fun μ' ↦ (3 / 16 : ℝ) * (3 - μ ^ 2) + ((3 / 16 : ℝ) * (3 * μ ^ 2 - 1)) * μ' ^ 2 :=
    funext fun μ' ↦ by rw [rayleighPhase1D_apply]; ring
  rw [heq, intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable (-1) 1 |>.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow,
    smul_eq_mul]
  push_cast; ring

/-- Composite 1D cloud and Rayleigh phase function (Section 5.1, eq. 469):
$p(\mu, \mu') = b + \beta \mu' + \frac{3}{16} (1 - b) (3 - \mu^2 + (3 \mu^2 - 1) \mu'^2)$. -/
def compositePhase1D (b β μ μ' : ℝ) : ℝ :=
  b + β * μ' + (1 - b) * rayleighPhase1D μ μ'

/-- Pointwise evaluation lemma for `compositePhase1D`. -/
theorem compositePhase1D_apply (b β μ μ' : ℝ) :
    compositePhase1D b β μ μ' = b + β * μ' + (1 - b) * rayleighPhase1D μ μ' := by
  rw [compositePhase1D]

/-- Specialization of `compositePhase1D` to the pure cloud regime $b = 1$:
$p(\mu, \mu') = 1 + \beta \mu'$ (eq. 461). -/
@[simp] theorem compositePhase1D_one (β μ μ' : ℝ) :
    compositePhase1D 1 β μ μ' = 1 + β * μ' := by
  simp [compositePhase1D_apply]

/-- Specialization of `compositePhase1D` to the high-altitude Rayleigh regime $b = \beta = 0$:
$p(\mu, \mu') = p_{\mathrm{Ray}}(\mu, \mu')$ (eq. 466). -/
@[simp] theorem compositePhase1D_zero (μ μ' : ℝ) :
    compositePhase1D 0 0 μ μ' = rayleighPhase1D μ μ' := by
  simp [compositePhase1D_apply]

/-- Nonnegativity of `compositePhase1D` (eq. 472) for $b \in [0, 1]$, $|\beta| \le b$, and
$\mu, \mu' \in [-1, 1]$. -/
theorem compositePhase1D_nonneg {b β μ μ' : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) (hβ : |β| ≤ b)
    (hμ : μ ∈ Icc (-1 : ℝ) 1) (hμ' : μ' ∈ Icc (-1 : ℝ) 1) :
    0 ≤ compositePhase1D b β μ μ' := by
  rw [compositePhase1D_apply]
  have habs_μ' : |μ'| ≤ 1 := abs_le.mpr ⟨hμ'.1, hμ'.2⟩
  have hlin : 0 ≤ b + β * μ' := by
    have hmul : |β * μ'| ≤ b := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left habs_μ' (abs_nonneg β)).trans (by linarith)
    linarith [(abs_le.mp hmul).1]
  have hray : 0 ≤ (1 - b) * rayleighPhase1D μ μ' :=
    mul_nonneg (sub_nonneg.mpr hb.2) (rayleighPhase1D_nonneg hμ hμ')
  linarith

/-- Exact half-range integral of `compositePhase1D` (sharp form of eq. 473):
$\frac{1}{2} \int_{-1}^1 p(\mu, \mu')\,\mathrm{d}\mu' = \frac{1 + b}{2}$ for all
$b, \beta, \mu \in \mathbb{R}$. -/
theorem integral_compositePhase1D_eq (b β μ : ℝ) :
    (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, compositePhase1D b β μ μ' = (1 + b) / 2 := by
  have heq : (fun μ' : ℝ ↦ compositePhase1D b β μ μ') =
      fun μ' ↦ (b + β * μ') + (1 - b) * rayleighPhase1D μ μ' :=
    funext fun μ' ↦ by rw [compositePhase1D_apply]
  have hint_b : IntervalIntegrable (fun _ : ℝ ↦ b) volume (-1) 1 := intervalIntegrable_const
  have hint_β : IntervalIntegrable (fun μ' : ℝ ↦ β * μ') volume (-1) 1 :=
    (continuous_const.mul continuous_id').intervalIntegrable (-1) 1
  have hint1 : IntervalIntegrable (fun μ' : ℝ ↦ b + β * μ') volume (-1) 1 := hint_b.add hint_β
  have hint2 : IntervalIntegrable (fun μ' : ℝ ↦ (1 - b) * rayleighPhase1D μ μ') volume (-1) 1 := by
    have hcont : Continuous (fun μ' : ℝ ↦ (1 - b) * rayleighPhase1D μ μ') := by
      simp_rw [rayleighPhase1D_apply]; fun_prop
    exact hcont.intervalIntegrable (-1) 1
  rw [heq, intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_add hint_b hint_β,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_id,
    intervalIntegral.integral_const_mul]
  have hray : ∫ μ' in (-1 : ℝ)..1, rayleighPhase1D μ μ' = 1 := by
    have h := integral_rayleighPhase1D_eq_half μ; linarith
  rw [hray, smul_eq_mul]
  norm_num; ring

/-- Normalization of `compositePhase1D` to $1$ holds in the cloud regime $b = 1$, whereas at
$b = 0$ the half-range integral equals $1 / 2$. -/
theorem integral_compositePhase1D_one_eq_one (β μ : ℝ) :
    (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, compositePhase1D 1 β μ μ' = 1 := by
  rw [integral_compositePhase1D_eq]; norm_num

/-- Counterexample showing that eq. 473 ($\frac{1}{2}\int_{-1}^1 p(\mu, \mu')\,\mathrm{d}\mu' = 1$)
fails for $b < 1$ under the $\frac{3}{16}$ Rayleigh coefficient of eq. 469 (e.g., at $b = 0$). -/
theorem integral_compositePhase1D_zero_ne_one (β μ : ℝ) :
    (1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, compositePhase1D 0 β μ μ' ≠ 1 := by
  rw [integral_compositePhase1D_eq]; norm_num

/-! ### 3. Moment reduction of the 1D scattering integral (`\eqref{RTSlab2R}`–`\eqref{DefPRS}`) -/

/-- Constant-in-$\mu$ source coefficient $\mathcal{R}$ in the moment-reduced 1D RTE
`\eqref{DefPRS}`:
$\mathcal{R} = \kappa a ((\frac{7}{16} b + \frac{9}{16}) J + \beta K - \frac{3}{16} (1 - b) L) +
\kappa (1 - a) B$. -/
def stratifiedR (κ a b β B J K L : ℝ) : ℝ :=
  κ * a * (((7 / 16 : ℝ) * b + 9 / 16) * J + β * K - (3 / 16 : ℝ) * (1 - b) * L) +
    κ * (1 - a) * B

/-- Pointwise evaluation lemma for `stratifiedR`. -/
theorem stratifiedR_apply (κ a b β B J K L : ℝ) :
    stratifiedR κ a b β B J K L =
      κ * a * (((7 / 16 : ℝ) * b + 9 / 16) * J + β * K - (3 / 16 : ℝ) * (1 - b) * L) +
        κ * (1 - a) * B := by
  rw [stratifiedR]

/-- Quadratic-in-$\mu$ source coefficient $\mathcal{P}$ in the moment-reduced 1D RTE
`\eqref{DefPRS}`:
$\mathcal{P} = \kappa a \cdot \frac{3}{16} (1 - b) (-J + 3 L)$. -/
def stratifiedP (κ a b J L : ℝ) : ℝ :=
  κ * a * ((3 / 16 : ℝ) * (1 - b) * (-J + 3 * L))

/-- Pointwise evaluation lemma for `stratifiedP`. -/
theorem stratifiedP_apply (κ a b J L : ℝ) :
    stratifiedP κ a b J L = κ * a * ((3 / 16 : ℝ) * (1 - b) * (-J + 3 * L)) := by
  rw [stratifiedP]

/-- Combined 1D RTE source term $\mathcal{S}(\mu) = \mathcal{R} + \mathcal{P} \mu^2$
(`\eqref{RTSlab2R}`). -/
def stratifiedSource1D (R P μ : ℝ) : ℝ := R + P * μ ^ 2

/-- Pointwise evaluation lemma for `stratifiedSource1D`. -/
theorem stratifiedSource1D_apply (R P μ : ℝ) :
    stratifiedSource1D R P μ = R + P * μ ^ 2 := by
  rw [stratifiedSource1D]

/-- In the pure cloud regime $b = 1$, the quadratic coefficient $\mathcal{P}$ vanishes. -/
@[simp] theorem stratifiedP_one (κ a J L : ℝ) : stratifiedP κ a 1 J L = 0 := by
  simp [stratifiedP_apply]

/-- In the pure cloud regime $b = 1$, $\mathcal{R}$ reduces to $\kappa a (J + \beta K) +
\kappa (1 - a) B$. -/
@[simp] theorem stratifiedR_one (κ a β B J K L : ℝ) :
    stratifiedR κ a 1 β B J K L = κ * a * (J + β * K) + κ * (1 - a) * B := by
  simp only [stratifiedR_apply]; ring

/-- Exact 1D moment reduction of the stratified scattering integral (`\eqref{RTSlab1}`–
`\eqref{DefPRS}`): for any integrable radiance field $I$ on $[-1, 1]$,
$\kappa (1 - a) B + \frac{1}{2} \kappa a \int_{-1}^1 p(\mu, \mu') I(\mu')\,\mathrm{d}\mu' =
\mathcal{R} + \mathcal{P} \mu^2$. -/
theorem scatteringIntegral1D_eq_stratifiedRP {I : ℝ → ℝ}
    (hI : IntervalIntegrable I volume (-1) 1) (κ a b β B μ : ℝ) :
    κ * (1 - a) * B +
        (1 / 2 : ℝ) * κ * a * ∫ μ' in (-1 : ℝ)..1, compositePhase1D b β μ μ' * I μ' =
      stratifiedR κ a b β B (meanIntensity1D I) (flux1D I) (secondMoment1D I) +
        stratifiedP κ a b (meanIntensity1D I) (secondMoment1D I) * μ ^ 2 := by
  have hK_int : IntervalIntegrable (fun μ' : ℝ ↦ μ' * I μ') volume (-1) 1 :=
    hI.continuousOn_mul continuous_id.continuousOn
  have hL_int : IntervalIntegrable (fun μ' : ℝ ↦ μ' ^ 2 * I μ') volume (-1) 1 :=
    hI.continuousOn_mul (continuous_pow 2).continuousOn
  set c₀ : ℝ := ((7 / 16 : ℝ) * b + 9 / 16) + ((3 / 16 : ℝ) * (1 - b) * (-1)) * μ ^ 2
  set c₁ : ℝ := β
  set c₂ : ℝ := -(3 / 16 : ℝ) * (1 - b) + ((3 / 16 : ℝ) * (1 - b) * 3) * μ ^ 2
  have hpt : (fun μ' : ℝ ↦ compositePhase1D b β μ μ' * I μ') =
      fun μ' ↦ (c₀ * I μ' + c₁ * (μ' * I μ')) + c₂ * (μ' ^ 2 * I μ') := by
    funext μ'
    simp only [compositePhase1D_apply, rayleighPhase1D_apply, c₀, c₁, c₂]
    ring
  rw [hpt, intervalIntegral.integral_add
      ((hI.const_mul c₀).add (hK_int.const_mul c₁)) (hL_int.const_mul c₂),
    intervalIntegral.integral_add (hI.const_mul c₀) (hK_int.const_mul c₁),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  simp only [stratifiedR_apply, stratifiedP_apply, meanIntensity1D_apply, flux1D_apply,
    secondMoment1D_apply, c₀, c₁, c₂]
  ring

/-- Rewriting `scatteringIntegral1D_eq_stratifiedRP` in terms of `stratifiedSource1D`. -/
theorem scatteringIntegral1D_eq_stratifiedSource1D {I : ℝ → ℝ}
    (hI : IntervalIntegrable I volume (-1) 1) (κ a b β B μ : ℝ) :
    κ * (1 - a) * B +
        (1 / 2 : ℝ) * κ * a * ∫ μ' in (-1 : ℝ)..1, compositePhase1D b β μ μ' * I μ' =
      stratifiedSource1D
        (stratifiedR κ a b β B (meanIntensity1D I) (flux1D I) (secondMoment1D I))
        (stratifiedP κ a b (meanIntensity1D I) (secondMoment1D I)) μ := by
  rw [stratifiedSource1D_apply, scatteringIntegral1D_eq_stratifiedRP hI]

/-! ### 4. Exponential integrals $E_p(X)$ bridged to `Complex.expIntegralTail` (Section 5.2) -/

/-- Exponential integral of integer order $p \in \mathbb{N}$ (`\eqref{expintegr}`, line 515):
$E_p(X) = \int_0^1 e^{-X / \mu} \mu^{p - 2}\,\mathrm{d}\mu$. -/
def expIntegral (p : ℕ) (X : ℝ) : ℝ :=
  ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-X / μ) * μ ^ ((p : ℝ) - 2)

/-- Pointwise evaluation lemma for `expIntegral`. -/
theorem expIntegral_apply (p : ℕ) (X : ℝ) :
    expIntegral p X = ∫ μ in Ioo (0 : ℝ) 1, Real.exp (-X / μ) * μ ^ ((p : ℝ) - 2) := by
  rw [expIntegral]

/-- Lebesgue integrability of the defining integrand $\mu \mapsto e^{-X / \mu} \mu^{p - 2}$ on
$(0, 1)$ for every $p \in \mathbb{N}$ and $X > 0$. -/
theorem integrableOn_expIntegral_integrand (p : ℕ) {X : ℝ} (hX : 0 < X) :
    IntegrableOn (fun μ : ℝ ↦ Real.exp (-X / μ) * μ ^ ((p : ℝ) - 2)) (Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun μ ↦ if μ = 0 then 0 else Real.exp (-X / μ) * μ ^ ((p : ℝ) - 2)
  have hg_lim : Tendsto (fun μ : ℝ ↦ Real.exp (-X / μ) * μ ^ ((p : ℝ) - 2)) (𝓝[>] 0) (𝓝 0) := by
    have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2 - (p : ℝ)) X hX).comp
      tendsto_inv_nhdsGT_zero
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with μ (hμ : 0 < μ)
    dsimp only [Function.comp_apply]
    have hpow : (μ⁻¹) ^ (2 - (p : ℝ)) = μ ^ ((p : ℝ) - 2) := by
      rw [Real.inv_rpow hμ.le, ← Real.rpow_neg hμ.le]; congr 1; ring
    rw [hpow, show -X * μ⁻¹ = -X / μ by ring, mul_comm]
  have hg_cont : ContinuousOn g (Icc (0 : ℝ) 1) := by
    intro μ hμ
    by_cases hμ0 : μ = 0
    · subst hμ0
      have hg0 : g 0 = 0 := by simp [g]
      rw [ContinuousWithinAt, hg0, Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hg_lim ε hε
      refine ⟨δ, hδ_pos, fun x hx hdist ↦ ?_⟩
      by_cases hx0 : x = 0
      · subst hx0; simpa [hg0] using hε
      · have hgx : g x = Real.exp (-X / x) * x ^ ((p : ℝ) - 2) := by
          dsimp only [g]; split_ifs; rfl
        rw [hgx]; exact hδ (lt_of_le_of_ne hx.1 (Ne.symm hx0)) hdist
    · have hμ_pos : 0 < μ := lt_of_le_of_ne hμ.1 (Ne.symm hμ0)
      have hcont_at : ContinuousAt g μ := by
        have hbase : ContinuousAt (fun x : ℝ ↦ Real.exp (-X / x) * x ^ ((p : ℝ) - 2)) μ :=
          (Real.continuous_exp.continuousAt.comp
            (continuousAt_const.div continuousAt_id hμ0)).mul
            (continuousAt_id.rpow_const (Or.inl hμ0))
        refine hbase.congr ?_
        filter_upwards [Ioi_mem_nhds hμ_pos] with x (hx : 0 < x)
        dsimp only [g]; split_ifs with h
        · exact absurd h hx.ne'
        · rfl
      exact hcont_at.continuousWithinAt
  refine (hg_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun (fun μ hμ ↦ ?_)
    measurableSet_Ioo
  dsimp only [g]; split_ifs with h
  · exact absurd h hμ.1.ne'
  · rfl

/-- Exact bridge relating `expIntegral p X` to the real part of `Complex.expIntegralTail` for
every $p \in \mathbb{N}$ and $X > 0$:
$E_p(X) = \mathrm{Re}\,E_p^{\mathbb{C}}(X)$. -/
theorem expIntegral_eq_re_expIntegralTail (p : ℕ) {X : ℝ} (hX : 0 < X) :
    expIntegral p X = (Complex.expIntegralTail (p : ℂ) X).re := by
  rw [Complex.expIntegralTail_eq_integral_Ioo_zero_one (p : ℂ) X, expIntegral_apply]
  have hpt : EqOn (fun u : ℝ ↦ (u : ℂ) ^ ((p : ℂ) - 2) * Complex.exp (-((X : ℂ) / (u : ℂ))))
      (fun u : ℝ ↦ ((Real.exp (-X / u) * u ^ ((p : ℝ) - 2) : ℝ) : ℂ)) (Ioo (0 : ℝ) 1) := by
    intro u hu
    dsimp only
    rw [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow hu.1.le, mul_comm]
    push_cast; rw [neg_div]
  have hint_cplx : IntegrableOn
      (fun u : ℝ ↦ (u : ℂ) ^ ((p : ℂ) - 2) * Complex.exp (-((X : ℂ) / (u : ℂ))))
      (Ioo (0 : ℝ) 1) :=
    ((integrableOn_expIntegral_integrand p hX).ofReal).congr_fun hpt.symm measurableSet_Ioo
  have hcomm := Complex.reCLM.integral_comp_comm hint_cplx
  change _ = Complex.reCLM
    (∫ u in Ioo (0 : ℝ) 1, (u : ℂ) ^ ((p : ℂ) - 2) * Complex.exp (-((X : ℂ) / (u : ℂ))))
  rw [← hcomm]
  refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
  have h := hpt hu
  dsimp only at h
  change Real.exp (-X / u) * u ^ ((p : ℝ) - 2) =
    ((u : ℂ) ^ ((p : ℂ) - 2) * Complex.exp (-((X : ℂ) / (u : ℂ)))).re
  rw [h, Complex.ofReal_re]

/-- Strict positivity $E_p(X) > 0$ for every $p \in \mathbb{N}$ and $X > 0$. -/
theorem expIntegral_pos (p : ℕ) {X : ℝ} (hX : 0 < X) : 0 < expIntegral p X := by
  rw [expIntegral_eq_re_expIntegralTail p hX]
  exact Complex.expIntegralTail_ofReal_re_pos (p : ℝ) hX

/-- Integration-by-parts recurrence for integer-order exponential integrals:
$p E_{p + 1}(X) + X E_p(X) = e^{-X}$ for every $p \in \mathbb{N}$ and $X > 0$. -/
theorem expIntegral_recurrence (p : ℕ) {X : ℝ} (hX : 0 < X) :
    (p : ℝ) * expIntegral (p + 1) X + X * expIntegral p X = Real.exp (-X) := by
  have hrec := congrArg Complex.re (Complex.expIntegralTail_recurrence (p : ℂ) hX)
  simp only [Complex.add_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul,
    sub_zero, Complex.ofReal_re, Complex.ofReal_im, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
    at hrec
  rw [expIntegral_eq_re_expIntegralTail (p + 1) hX, expIntegral_eq_re_expIntegralTail p hX]
  push_cast at hrec ⊢
  exact hrec

/-- Derivative of $E_p(X)$ with respect to $X > 0$ for $p \ge 1$:
$\frac{\mathrm{d}}{\mathrm{d}X} E_p(X) = -E_{p - 1}(X)$. -/
theorem hasDerivAt_expIntegral {p : ℕ} (hp : 1 ≤ p) {X : ℝ} (hX : 0 < X) :
    HasDerivAt (expIntegral p) (-expIntegral (p - 1) X) X := by
  have hcplx := Complex.hasDerivAt_expIntegralTail_arg (p : ℂ) hX
  have hre : HasDerivAt (fun x : ℝ ↦ (Complex.expIntegralTail (p : ℂ) x).re)
      (-(Complex.expIntegralTail ((p : ℂ) - 1) X).re) X :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt X hcplx
  have hev : expIntegral p =ᶠ[𝓝 X] fun x : ℝ ↦ (Complex.expIntegralTail (p : ℂ) x).re := by
    filter_upwards [Ioi_mem_nhds hX] with x hx
    exact expIntegral_eq_re_expIntegralTail p hx
  have hsub : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by rw [Nat.cast_sub hp]; norm_num
  rw [expIntegral_eq_re_expIntegralTail (p - 1) hX, hsub]
  exact hre.congr_of_eventuallyEq hev

/-- Strict antitonicity of $X \mapsto E_p(X)$ on $(0, \infty)$ for every $p \in \mathbb{N}$. -/
theorem expIntegral_strictAnti (p : ℕ) :
    StrictAntiOn (expIntegral p) (Ioi (0 : ℝ)) := by
  have hderiv : ∀ X ∈ Ioi (0 : ℝ),
      HasDerivAt (expIntegral p) (-(Complex.expIntegralTail (((p : ℝ) - 1 : ℝ) : ℂ) X).re) X := by
    intro X (hX : 0 < X)
    have hcplx := Complex.hasDerivAt_expIntegralTail_arg (p : ℂ) hX
    have hre : HasDerivAt (fun x : ℝ ↦ (Complex.expIntegralTail (p : ℂ) x).re)
        (-(Complex.expIntegralTail ((p : ℂ) - 1) X).re) X :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt X hcplx
    have hev : expIntegral p =ᶠ[𝓝 X] fun x : ℝ ↦ (Complex.expIntegralTail (p : ℂ) x).re := by
      filter_upwards [Ioi_mem_nhds hX] with x hx
      exact expIntegral_eq_re_expIntegralTail p hx
    push_cast
    exact hre.congr_of_eventuallyEq hev
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
    (fun X hX ↦ (hderiv X hX).continuousAt.continuousWithinAt) fun X hX ↦ ?_
  rw [interior_Ioi] at hX
  rw [(hderiv X hX).deriv, neg_lt_zero]
  exact Complex.expIntegralTail_ofReal_re_pos ((p : ℝ) - 1) hX

/-- Exact boundary value at $X = 0$ for $p \ge 2$: $E_p(0) = 1 / (p - 1)$. -/
theorem expIntegral_zero_val {p : ℕ} (hp : 2 ≤ p) :
    expIntegral p 0 = 1 / ((p : ℝ) - 1) := by
  rw [expIntegral_apply]
  have heq : EqOn (fun μ : ℝ ↦ Real.exp (-0 / μ) * μ ^ ((p : ℝ) - 2))
      (fun μ : ℝ ↦ μ ^ (p - 2)) (Ioo (0 : ℝ) 1) := by
    intro μ _
    have hsub : ((p : ℝ) - 2) = ((p - 2 : ℕ) : ℝ) := by rw [Nat.cast_sub hp]; norm_num
    simp only [neg_zero, zero_div, Real.exp_zero, one_mul, hsub, Real.rpow_natCast]
  rw [setIntegral_congr_fun measurableSet_Ioo heq, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
  have hsub : ((p - 2 : ℕ) : ℝ) + 1 = (p : ℝ) - 1 := by
    rw [Nat.cast_sub hp]; norm_num; ring
  rw [hsub, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero]

/-- Non-vacuity witness demonstrating joint consistency of optical thickness, 1D angular moments,
boundary conditions, composite phase function, moment reduction, and exponential integrals. -/
theorem stratified1D_consistency_witness :
    (StrictMono (opticalThickness (fun _ : ℝ ↦ (2 : ℝ)))) ∧
    (StratifiedBoundaryCond 1 0 3 5
      (fun _ μ ↦ if 0 < μ then μ * 3 else (-μ) * 5)) ∧
    (∀ μ ∈ Icc (-1 : ℝ) 1, ∀ μ' ∈ Icc (-1 : ℝ) 1,
      0 ≤ compositePhase1D (1 / 2) (1 / 4) μ μ') ∧
    ((1 / 2 : ℝ) * ∫ μ' in (-1 : ℝ)..1, compositePhase1D 1 (1 / 4) (1 / 3) μ' = 1) ∧
    (3 * expIntegral 4 1 + 1 * expIntegral 3 1 = Real.exp (-1)) ∧
    (expIntegral 3 0 = 1 / 2) := by
  refine ⟨opticalThickness_strictMono continuous_const (fun _ ↦ two_pos), ?_, ?_,
    integral_compositePhase1D_one_eq_one (1 / 4) (1 / 3),
    expIntegral_recurrence 3 one_pos, ?_⟩
  · intro μ hμ
    have hμ_pos : 0 < μ := hμ.1
    have hneg_not_pos : ¬ (0 < -μ) := not_lt.mpr (neg_nonpos.mpr hμ_pos.le)
    refine ⟨?_, ?_⟩
    · dsimp only; split_ifs; ring
    · dsimp only; split_ifs; ring
  · intro μ hμ μ' hμ'
    exact compositePhase1D_nonneg ⟨by norm_num, by norm_num⟩ (by norm_num) hμ hμ'
  · have h := expIntegral_zero_val (p := 3) (by norm_num)
    norm_num at h
    exact h

end Papers.arxiv_2306_05833
