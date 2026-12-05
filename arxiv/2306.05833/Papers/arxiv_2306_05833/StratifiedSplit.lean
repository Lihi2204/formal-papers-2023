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

public import PaperLib.Analysis.KineticTransport.SphericalTurnOperator
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Papers.arxiv_2306_05833.ConvexRayGeometry
public import Papers.arxiv_2306_05833.PhaseAndPlanck
public import Papers.arxiv_2306_05833.Stratified1D
public import Papers.arxiv_2306_05833.StratifiedMoments

import PaperLib.Probability.Distributions.UniformSphere

/-!
# Parabolic Cloud Profile and 3D Radiative Transfer Superposition Split

Formalization of Sections 5.3.2 and 6 of Pironneau and Tournier (`arXiv:2306.05833`) under
standard Lean axioms:

1. **Parabolic cloud scattering profile**: `cloudScatteringCoeff`, nonnegativity, upper bound
   $0.3$, midpoint peak, compact support in $(Z_m, Z_M)$, and 1D anisotropic phase bounds.
2. **3D superposition split and flat-ground reflected solar average**: `rteCollisionOp3D`,
   exact linear superposition `rte3D_superposition_split` into solar ($I^S$) and thermal ($I^E$)
   components, the no-scattering stratified solar profile `solarIntensityNoScatter`, Archimedes'
   axial projection identity on $S^2$, and `flatGroundReflectedSolarMean`.
3. **Joint consistency witness**: `stratifiedMomentsAndSplit_consistency_witness`.

## Source correspondence

- `scatteringPHT.tex`, Section 5.3.2 (compiled lines 734–737):
  parabolic cloud scattering profile $a_\nu(z)$ between $Z_m$ and $Z_M$.
- `scatteringPHT.tex`, Section 6 (compiled lines 875–940):
  3D radiative transfer superposition `\eqref{oneaz}`–`\eqref{onea4}`, no-scattering solar
  solution, and flat-ground reflected solar average
  $\frac{1}{2} Q^S B_\nu(T_S) r_\nu E_3(\kappa Z)$.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_05833

open KineticTransport MeasureTheory Filter Metric Set
open scoped Interval Topology InnerProductSpace RealInnerProductSpace

/-! ### 3. Parabolic cloud scattering profile (Section 5.3.2, lines 734–737) -/

/-- Parabolic cloud scattering albedo profile between altitudes $Z_m$ and $Z_M$ (Section 5.3.2,
line 736): $a(z) = 0.3 \cdot \frac{4}{(Z_M - Z_m)^2} (z - Z_m)^+ (Z_M - z)^+$. -/
def cloudScatteringCoeff (Z_m Z_M z : ℝ) : ℝ :=
  0.3 * (4 / (Z_M - Z_m) ^ 2) * max 0 (z - Z_m) * max 0 (Z_M - z)

/-- Function-level unfolding lemma for `cloudScatteringCoeff`. -/
theorem cloudScatteringCoeff_def : cloudScatteringCoeff = fun Z_m Z_M z : ℝ ↦
    0.3 * (4 / (Z_M - Z_m) ^ 2) * max 0 (z - Z_m) * max 0 (Z_M - z) := by
  funext Z_m Z_M z; rw [cloudScatteringCoeff]

/-- Pointwise evaluation lemma for `cloudScatteringCoeff`. -/
theorem cloudScatteringCoeff_apply (Z_m Z_M z : ℝ) : cloudScatteringCoeff Z_m Z_M z =
    0.3 * (4 / (Z_M - Z_m) ^ 2) * max 0 (z - Z_m) * max 0 (Z_M - z) := by rw [cloudScatteringCoeff]

/-- Nonnegativity of the cloud scattering coefficient at every altitude $z \in \mathbb{R}$. -/
theorem cloudScatteringCoeff_nonneg (Z_m Z_M z : ℝ) : 0 ≤ cloudScatteringCoeff Z_m Z_M z := by
  rw [cloudScatteringCoeff_apply]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num)
    (div_nonneg (by norm_num) (sq_nonneg _))) (le_max_left 0 _)) (le_max_left 0 _)

/-- Upper bound $a(z) \le 0.3$ for $Z_m < Z_M$ and all $z \in \mathbb{R}$. -/
theorem cloudScatteringCoeff_le {Z_m Z_M : ℝ} (hZ : Z_m < Z_M) (z : ℝ) :
    cloudScatteringCoeff Z_m Z_M z ≤ 0.3 := by
  rw [cloudScatteringCoeff_apply]
  by_cases hz₁ : z ≤ Z_m
  · rw [max_eq_left (sub_nonpos.mpr hz₁)]; norm_num
  · push Not at hz₁
    by_cases hz₂ : Z_M ≤ z
    · rw [max_eq_left (sub_nonpos.mpr hz₂)]; norm_num
    · push Not at hz₂
      rw [max_eq_right (sub_pos.mpr hz₁).le, max_eq_right (sub_pos.mpr hz₂).le]
      have hden : 0 < (Z_M - Z_m) ^ 2 := sq_pos_of_pos (sub_pos.mpr hZ)
      have hamgm : 4 * (z - Z_m) * (Z_M - z) ≤ (Z_M - Z_m) ^ 2 := by
        nlinarith [sq_nonneg ((z - Z_m) - (Z_M - z))]
      calc 0.3 * (4 / (Z_M - Z_m) ^ 2) * (z - Z_m) * (Z_M - z)
        _ = 0.3 * ((4 * (z - Z_m) * (Z_M - z)) / (Z_M - Z_m) ^ 2) := by ring
        _ ≤ 0.3 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr hamgm) (by norm_num)
        _ = 0.3 := mul_one _

/-- Peak value at the cloud midpoint $(Z_m + Z_M) / 2$ for $Z_m < Z_M$:
$a((Z_m + Z_M) / 2) = 0.3$. -/
theorem cloudScatteringCoeff_midpoint {Z_m Z_M : ℝ} (hZ : Z_m < Z_M) :
    cloudScatteringCoeff Z_m Z_M ((Z_m + Z_M) / 2) = 0.3 := by
  rw [cloudScatteringCoeff_apply,
    max_eq_right (by linarith : (0 : ℝ) ≤ (Z_m + Z_M) / 2 - Z_m),
    max_eq_right (by linarith : (0 : ℝ) ≤ Z_M - (Z_m + Z_M) / 2)]
  have hne : Z_M - Z_m ≠ 0 := (sub_pos.mpr hZ).ne'
  field_simp; ring

/-- `cloudScatteringCoeff` vanishes below the cloud base $z \le Z_m$. -/
theorem cloudScatteringCoeff_eq_zero_of_le_left {Z_m Z_M z : ℝ} (hz : z ≤ Z_m) :
    cloudScatteringCoeff Z_m Z_M z = 0 := by
  rw [cloudScatteringCoeff_apply, max_eq_left (sub_nonpos.mpr hz)]; ring

/-- `cloudScatteringCoeff` vanishes above the cloud top $z \ge Z_M$. -/
theorem cloudScatteringCoeff_eq_zero_of_ge_right {Z_m Z_M z : ℝ} (hz : Z_M ≤ z) :
    cloudScatteringCoeff Z_m Z_M z = 0 := by
  rw [cloudScatteringCoeff_apply, max_eq_left (sub_nonpos.mpr hz)]; ring

/-- Inside a cloud ($b = 1$, $\beta = a(z) / 2$), `cloudScatteringCoeff` satisfies $a(z) \in [0, 1]$
and nonnegativity of the 1D composite phase function on $[-1, 1]^2$. -/
theorem cloudScatteringCoeff_aniso_bounds {Z_m Z_M : ℝ} (hZ : Z_m < Z_M) (z : ℝ) :
    cloudScatteringCoeff Z_m Z_M z ∈ Icc (0 : ℝ) 1 ∧
      |cloudScatteringCoeff Z_m Z_M z / 2| ≤ 1 ∧
      ∀ μ ∈ Icc (-1 : ℝ) 1, ∀ μ' ∈ Icc (-1 : ℝ) 1,
        0 ≤ compositePhase1D 1 (cloudScatteringCoeff Z_m Z_M z / 2) μ μ' := by
  have h0 : 0 ≤ cloudScatteringCoeff Z_m Z_M z := cloudScatteringCoeff_nonneg Z_m Z_M z
  have h1 : cloudScatteringCoeff Z_m Z_M z ≤ 1 := (cloudScatteringCoeff_le hZ z).trans (by norm_num)
  have hβ : |cloudScatteringCoeff Z_m Z_M z / 2| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg h0 two_pos.le)]; linarith
  exact ⟨⟨h0, h1⟩, hβ, fun μ hμ μ' hμ' ↦ compositePhase1D_nonneg ⟨zero_le_one, le_rfl⟩ hβ hμ hμ'⟩

/-! ### 4. 3D superposition split and flat-ground solar albedo average (Section 6) -/

/-- Local 3D radiative transfer collision and absorption operator (`\eqref{oneaz}`):
$\rho \bar{\kappa} a \left(I(\omega) - \frac{1}{4\pi} \int_{S^2} p_\beta(\omega, \omega')
I(\omega')\,\mathrm{d}\sigma(\omega')\right) + \rho \bar{\kappa} (1 - a) I(\omega)$. -/
def rteCollisionOp3D (ρ κ a β : ℝ) (I : UnitSphere 3 → ℝ) (ω : UnitSphere 3) : ℝ :=
  ρ * κ * a * (I ω - (4 * Real.pi)⁻¹ * ∫ ω', anisoPhase3D β ω ω' * I ω' ∂sphereMeasure 3) +
    ρ * κ * (1 - a) * I ω

/-- Function-level unfolding lemma for `rteCollisionOp3D`. -/
theorem rteCollisionOp3D_def :
    rteCollisionOp3D = fun (ρ κ a β : ℝ) (I : UnitSphere 3 → ℝ) (ω : UnitSphere 3) ↦
      ρ * κ * a * (I ω - (4 * Real.pi)⁻¹ * ∫ ω', anisoPhase3D β ω ω' * I ω' ∂sphereMeasure 3) +
        ρ * κ * (1 - a) * I ω := by funext ρ κ a β I ω; rw [rteCollisionOp3D]

/-- Pointwise evaluation lemma for `rteCollisionOp3D`. -/
theorem rteCollisionOp3D_apply (ρ κ a β : ℝ) (I : UnitSphere 3 → ℝ) (ω : UnitSphere 3) :
    rteCollisionOp3D ρ κ a β I ω =
      ρ * κ * a * (I ω - (4 * Real.pi)⁻¹ * ∫ ω', anisoPhase3D β ω ω' * I ω' ∂sphereMeasure 3) +
        ρ * κ * (1 - a) * I ω := by rw [rteCollisionOp3D]

/-- **3D RTE superposition split** (`\eqref{oneaz}`–`\eqref{onea4}`, lines 881–912): if $I^S$
solves the homogeneous ($T = 0$) 3D transport equation and $I^E$ solves the inhomogeneous thermal
3D transport equation with source $\rho \bar{\kappa} (1 - a) B(x)$, then $I = I^E + I^S$
solves the full 3D integro-differential RTE `\eqref{oneaz}`. -/
theorem rte3D_superposition_split
    {ρ : EuclideanSpace ℝ (Fin 3) → ℝ} {κ a β : ℝ} {B : EuclideanSpace ℝ (Fin 3) → ℝ}
    {I_S I_E : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {ω : UnitSphere 3} {dIS dIE : ℝ}
    (hIS_int : Integrable (I_S x) (sphereMeasure 3))
    (hIE_int : Integrable (I_E x) (sphereMeasure 3))
    (hdIS : HasDerivAt (fun s : ℝ ↦ I_S (x + s • ω.1) ω) dIS 0)
    (hdIE : HasDerivAt (fun s : ℝ ↦ I_E (x + s • ω.1) ω) dIE 0)
    (hIS_rte : dIS + rteCollisionOp3D (ρ x) κ a β (I_S x) ω = 0)
    (hIE_rte : dIE + rteCollisionOp3D (ρ x) κ a β (I_E x) ω = ρ x * κ * (1 - a) * B x) :
    HasDerivAt (fun s : ℝ ↦ I_E (x + s • ω.1) ω + I_S (x + s • ω.1) ω) (dIE + dIS) 0 ∧
      (dIE + dIS) + ρ x * κ * a *
          ((I_E x ω + I_S x ω) -
            (4 * Real.pi)⁻¹ *
              ∫ ω', anisoPhase3D β ω ω' * (I_E x ω' + I_S x ω') ∂sphereMeasure 3) =
        ρ x * κ * (1 - a) * (B x - (I_E x ω + I_S x ω)) := by
  refine ⟨hdIE.add hdIS, ?_⟩
  have hp_cont : Continuous fun ω' : UnitSphere 3 ↦ anisoPhase3D β ω ω' := by
    simp_rw [anisoPhase3D_apply]; fun_prop
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hp_cont.continuousOn
  have hm_int : ∀ {f : UnitSphere 3 → ℝ}, Integrable f (sphereMeasure 3) →
      Integrable (fun ω' : UnitSphere 3 ↦ anisoPhase3D β ω ω' * f ω') (sphereMeasure 3) :=
    fun hf ↦ (hf.norm.const_mul (max M 0)).mono'
      (hp_cont.aestronglyMeasurable.mul hf.aestronglyMeasurable)
      (ae_of_all _ fun ω' ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right
          ((hM ω' (mem_univ _)).trans (le_max_left _ _)) (norm_nonneg _))
  have hint_add : (∫ ω', anisoPhase3D β ω ω' * (I_E x ω' + I_S x ω') ∂sphereMeasure 3) =
      (∫ ω', anisoPhase3D β ω ω' * I_E x ω' ∂sphereMeasure 3) +
        (∫ ω', anisoPhase3D β ω ω' * I_S x ω' ∂sphereMeasure 3) := by
    simp_rw [mul_add]; exact integral_add (hm_int hIE_int) (hm_int hIS_int)
  rw [rteCollisionOp3D_apply] at hIS_rte hIE_rte; rw [hint_add]; linarith

theorem norm_reflect_outerNormal_eq_one
    (ω : UnitSphere 3) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) :
    ‖ω.1 - (2 * ⟪ω.1, n⟫_ℝ) • n‖ = 1 := by
  have h1 : ⟪ω.1, ω.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp ω.2, one_pow]
  have h2 : ⟪n, n⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hn, one_pow]
  have hsq : ‖ω.1 - (2 * ⟪ω.1, n⟫_ℝ) • n‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, h1, h2, real_inner_comm n ω.1]
    ring
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    nlinarith [norm_nonneg (ω.1 - (2 * ⟪ω.1, n⟫_ℝ) • n)]

/-- Geometric boundary-condition superposition for `I = I_E + I_S` (`\eqref{oneaz}`,
`\eqref{onea4}`, lines 889–923): using the domain outward unit normal
`domainOuterNormal Ω x_g` at a ground point `x_g` with incoming direction
`⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ < 0` and downward top direction `ω.1.ofLp 2 < 0`,
compensating the ground trace of $I^S$ in $I^E|_{g, \omega \cdot n < 0}$ with ground albedo
`r_g` produces an outgoing reflected direction `ω_refl ∈ UnitSphere 3` (`0 < ⟪ω_refl, n⟫`) and
recovers the exact incoming boundary data at ground and top. -/
theorem rte3D_boundary_superposition
    {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {I_S I_E : EuclideanSpace ℝ (Fin 3) → UnitSphere 3 → ℝ}
    {x_g x_Z : EuclideanSpace ℝ (Fin 3)} {ω : UnitSphere 3}
    {Q_E B_E Q_S B_S r_g : ℝ}
    (h_ground_inflow : ⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ < 0)
    (h_top_inflow : ω.1.ofLp 2 < 0)
    (h_norm_ng : ‖domainOuterNormal Ω x_g‖ = 1)
    (h_ground_E : I_E x_g ω =
      Q_E * negPart ⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ * B_E - I_S x_g ω +
        r_g * I_S x_g ⟨ω.1 - (2 * ⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ) • domainOuterNormal Ω x_g,
          mem_sphere_zero_iff_norm.mpr (norm_reflect_outerNormal_eq_one ω h_norm_ng)⟩)
    (h_top_S : I_S x_Z ω = negPart (ω.1.ofLp 2) * Q_S * B_S)
    (h_top_E : I_E x_Z ω = 0) :
    let ω_refl : UnitSphere 3 :=
      ⟨ω.1 - (2 * ⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ) • domainOuterNormal Ω x_g,
        mem_sphere_zero_iff_norm.mpr (norm_reflect_outerNormal_eq_one ω h_norm_ng)⟩
    0 < ⟪ω_refl.1, domainOuterNormal Ω x_g⟫_ℝ ∧
      I_E x_g ω + I_S x_g ω =
        Q_E * (-⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ) * B_E + r_g * I_S x_g ω_refl ∧
      I_E x_Z ω + I_S x_Z ω = (-ω.1.ofLp 2) * Q_S * B_S := by
  intro ω_refl
  have h_refl_out : 0 < ⟪ω_refl.1, domainOuterNormal Ω x_g⟫_ℝ := by
    have h2 : ⟪domainOuterNormal Ω x_g, domainOuterNormal Ω x_g⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, h_norm_ng, one_pow]
    dsimp only [ω_refl]
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, h2]
    linarith
  have hng_neg : negPart ⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ = -⟪ω.1, domainOuterNormal Ω x_g⟫_ℝ :=
    negPart_of_nonpos h_ground_inflow.le
  have htop_neg : negPart (ω.1.ofLp 2) = -ω.1.ofLp 2 :=
    negPart_of_nonpos h_top_inflow.le
  rw [hng_neg] at h_ground_E
  rw [htop_neg] at h_top_S
  refine ⟨h_refl_out, ?_, ?_⟩
  · linarith
  · linarith

/-- Explicit no-scattering ($a_\nu = 0$) stratified solar radiance for downward directions
$\omega_3 < 0$ (Section 6, line 922):
$I^S(x, \omega) = (-\omega_3) Q^S B_S \exp\bigl(-\kappa (Z - \tau(x_3)) / (-\omega_3)\bigr)$. -/
def solarIntensityNoScatter (ρ : ℝ → ℝ) (κ Z Q_S B_S : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) : ℝ :=
  (-ω.1.ofLp 2) * Q_S * B_S *
    Real.exp (-κ * (Z - opticalThickness ρ (x.ofLp 2)) / (-ω.1.ofLp 2))

/-- Function-level unfolding lemma for `solarIntensityNoScatter`. -/
theorem solarIntensityNoScatter_def :
    solarIntensityNoScatter = fun (ρ : ℝ → ℝ) (κ Z Q_S B_S : ℝ)
      (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) ↦
      (-ω.1.ofLp 2) * Q_S * B_S *
        Real.exp (-κ * (Z - opticalThickness ρ (x.ofLp 2)) / (-ω.1.ofLp 2)) := by
  funext ρ κ Z Q_S B_S x ω; rw [solarIntensityNoScatter]

/-- Pointwise evaluation lemma for `solarIntensityNoScatter`. -/
theorem solarIntensityNoScatter_apply (ρ : ℝ → ℝ) (κ Z Q_S B_S : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ω : UnitSphere 3) :
    solarIntensityNoScatter ρ κ Z Q_S B_S x ω =
      (-ω.1.ofLp 2) * Q_S * B_S *
        Real.exp (-κ * (Z - opticalThickness ρ (x.ofLp 2)) / (-ω.1.ofLp 2)) := by
  rw [solarIntensityNoScatter]

/-- For continuous density $\rho$ and downward direction $\omega_3 < 0$, `solarIntensityNoScatter`
satisfies the no-scattering 3D solar transport PDE
$\omega \cdot \nabla_x I^S + \rho(x_3) \kappa I^S = 0$ (Section 6, lines 920–922). -/
theorem hasDerivAt_solarIntensityNoScatter {ρ : ℝ → ℝ} (hρ : Continuous ρ)
    (κ Z Q_S B_S : ℝ) (x : EuclideanSpace ℝ (Fin 3)) {ω : UnitSphere 3}
    (hω₃ : ω.1.ofLp 2 < 0) :
    ∃ dIS : ℝ,
      HasDerivAt (fun s : ℝ ↦ solarIntensityNoScatter ρ κ Z Q_S B_S (x + s • ω.1) ω) dIS 0 ∧
        dIS + ρ (x.ofLp 2) * κ * solarIntensityNoScatter ρ κ Z Q_S B_S x ω = 0 := by
  have hν_ne : -ω.1.ofLp 2 ≠ 0 := (neg_pos.mpr hω₃).ne'
  have hz_deriv : HasDerivAt (fun s : ℝ ↦ x.ofLp 2 + s * ω.1.ofLp 2) (ω.1.ofLp 2) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (ω.1.ofLp 2) |>.const_add (x.ofLp 2)
  have hτ_deriv : HasDerivAt (fun s : ℝ ↦ opticalThickness ρ ((x + s • ω.1).ofLp 2))
      (ρ (x.ofLp 2) * ω.1.ofLp 2) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ opticalThickness ρ (x.ofLp 2 + s * ω.1.ofLp 2))
        (ρ (x.ofLp 2 + 0 * ω.1.ofLp 2) * ω.1.ofLp 2) 0 :=
      (hasDerivAt_opticalThickness hρ (x.ofLp 2 + 0 * ω.1.ofLp 2)).comp 0 hz_deriv
    simp only [zero_mul, add_zero] at h1
    convert h1 using 1
    ext s; simp
  have hexp_arg : HasDerivAt
      (fun s : ℝ ↦ -κ * (Z - opticalThickness ρ ((x + s • ω.1).ofLp 2)) / (-ω.1.ofLp 2))
      (-ρ (x.ofLp 2) * κ) 0 := by
    have h1 := ((hτ_deriv.const_sub Z).const_mul (-κ)).div_const (-ω.1.ofLp 2)
    convert h1 using 1
    field_simp [hν_ne, hω₃.ne]
  have hfull := ((Real.hasDerivAt_exp _).comp 0 hexp_arg).const_mul ((-ω.1.ofLp 2) * Q_S * B_S)
  refine ⟨_, hfull, ?_⟩
  simp only [zero_smul, add_zero] at hfull ⊢
  rw [solarIntensityNoScatter_apply]; ring

/-- At the top boundary $x_3 = H$ where $\tau(H) = Z$, `solarIntensityNoScatter` equals
$(-\omega_3) Q^S B_S$. -/
theorem solarIntensityNoScatter_top_boundary (ρ : ℝ → ℝ) (κ Z Q_S B_S H : ℝ)
    (hZ : opticalThickness ρ H = Z) (x : EuclideanSpace ℝ (Fin 3)) (hx : x.ofLp 2 = H)
    (ω : UnitSphere 3) :
    solarIntensityNoScatter ρ κ Z Q_S B_S x ω = (-ω.1.ofLp 2) * Q_S * B_S := by
  rw [solarIntensityNoScatter_apply, hx, hZ, sub_self, mul_zero, zero_div, Real.exp_zero, mul_one]

/-- **Archimedes' axial projection identity on $S^2$**: the spherical mean `meanIntensity3D` of
any measurable function of the vertical direction cosine $\omega_3$ equals `meanIntensity1D`. -/
theorem meanIntensity3D_comp_coord2 {g : ℝ → ℝ} (hg : Measurable g) :
    meanIntensity3D (fun ω : UnitSphere 3 ↦ g (ω.1.ofLp 2)) = meanIntensity1D g := by
  let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  have he₂ : ‖e₂‖ = 1 := by simp [e₂]
  have hinner : (fun ω : UnitSphere 3 ↦ g (ω.1.ofLp 2)) =
      fun ω : UnitSphere 3 ↦ g ⟪e₂, ω.1⟫_ℝ := by
    ext ω; simp [e₂, EuclideanSpace.inner_single_left]
  rw [hinner, meanIntensity3D_apply]
  have hunif_def : TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (ENNReal.ofReal (4 * Real.pi))⁻¹ • sphereMeasure 3 := by
    rw [TauCeti.Probability.uniformSphereMeasure_def, ← sphereMeasure_def,
      ← ENNReal.ofReal_toReal (measure_ne_top _ _),
      show (sphereMeasure 3 univ).toReal = 4 * Real.pi by
        simpa [sphereArea_def, Measure.real] using sphereArea_three]
  have hint_unif : ∫ ω : UnitSphere 3, g ⟪e₂, ω.1⟫_ℝ ∂
      TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) =
      (4 * Real.pi)⁻¹ * ∫ ω : UnitSphere 3, g ⟪e₂, ω.1⟫_ℝ ∂sphereMeasure 3 := by
    rw [hunif_def, integral_smul_measure, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  have hmap : ∫ μ : ℝ, g μ ∂
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        (fun ω : UnitSphere 3 ↦ ⟪e₂, ω.1⟫_ℝ)) =
      ∫ ω : UnitSphere 3, g ⟪e₂, ω.1⟫_ℝ ∂
        TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)) :=
    integral_map (by fun_prop) hg.aestronglyMeasurable
  rw [← hint_unif, ← hmap,
    ProbabilityTheory.map_inner_uniformSphereMeasure_of_finrank_eq_three (by simp) he₂,
    TauCeti.Probability.integral_uniformMeasure (by norm_num : (-1 : ℝ) ≤ 1) g,
    meanIntensity1D_apply, smul_eq_mul]
  norm_num

/-- **Archimedes' theorem (surface integral form on $S^2$)**:
$\int_{S^2} g(\omega_3)\,\mathrm{d}\sigma(\omega) = 2\pi \int_{-1}^1 g(\mu)\,\mathrm{d}\mu$. -/
theorem integral_sphere_comp_coord2_eq {g : ℝ → ℝ} (hg : Measurable g) :
    ∫ ω : UnitSphere 3, g (ω.1.ofLp 2) ∂sphereMeasure 3 =
      2 * Real.pi * ∫ μ in (-1 : ℝ)..1, g μ := by
  have h := meanIntensity3D_comp_coord2 hg
  rw [meanIntensity3D_apply, meanIntensity1D_apply] at h
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  calc ∫ ω : UnitSphere 3, g (ω.1.ofLp 2) ∂sphereMeasure 3
    _ = (4 * Real.pi) *
          ((4 * Real.pi)⁻¹ * ∫ ω : UnitSphere 3, g (ω.1.ofLp 2) ∂sphereMeasure 3) := by
        field_simp [hpi]
    _ = (4 * Real.pi) * ((1 / 2 : ℝ) * ∫ μ in (-1 : ℝ)..1, g μ) := by rw [h]
    _ = 2 * Real.pi * ∫ μ in (-1 : ℝ)..1, g μ := by ring

private lemma intervalIntegrable_neg_one_one_of_Ioo {f : ℝ → ℝ}
    (hpos : IntegrableOn f (Ioo (0 : ℝ) 1))
    (hneg : IntegrableOn (fun μ ↦ f (-μ)) (Ioo (0 : ℝ) 1)) :
    IntervalIntegrable f volume (-1) 1 := by
  have h_pos_Ioc : IntegrableOn f (Ioc 0 1) :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mpr hpos
  have h_neg_Ioc : IntegrableOn f (Ioc (-1) 0) := by
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).toMeasurableEquiv.measurableEmbedding (s := Ioo (-1) 0) (f := f)
    have hpre : Neg.neg ⁻¹' Ioo (-1 : ℝ) 0 = Ioo 0 1 := by
      ext x; simp only [mem_preimage, mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith
    rw [hpre] at hcomp
    exact hcomp.mp hneg
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (-1 : ℝ) ≤ 0)).mpr h_neg_Ioc
    |>.trans ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr h_pos_Ioc)

private lemma integral_Icc_neg_one_one_eq_Ioo {f : ℝ → ℝ}
    (hf : IntervalIntegrable f volume (-1) 1) :
    ∫ μ in (-1 : ℝ)..1, f μ =
      (∫ μ in Ioo (0 : ℝ) 1, f μ) + (∫ μ in Ioo (0 : ℝ) 1, f (-μ)) := by
  have h1 : IntervalIntegrable f volume (-1) 0 := hf.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_right (by norm_num))
  have h2 : IntervalIntegrable f volume 0 1 := hf.mono_set (by
    rw [uIcc_of_le (by norm_num), uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc_left (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hneg : ∫ μ in (-1 : ℝ)..0, f μ = ∫ μ in (0 : ℝ)..1, f (-μ) := by
    simp [intervalIntegral.integral_comp_neg]
  rw [hneg, add_comm, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]

/-- **Flat-ground reflected solar spherical average** (Section 6, line 932):
the spherical average on $S^2$ of the ground-reflected upward solar radiance
$\omega_3^+ Q^S B_S r_\nu e^{-\kappa Z / \omega_3^+}$ equals
$\frac{1}{2} Q^S B_S r_\nu E_3(\kappa Z)$. -/
theorem flatGroundReflectedSolarMean {κ Z Q_S B_S r_ν : ℝ} (hκ : 0 < κ) (hZ : 0 < Z) :
    meanIntensity3D (fun ω : UnitSphere 3 ↦
      max 0 (ω.1.ofLp 2) * Q_S * B_S * r_ν *
        Real.exp (-κ * Z / max 0 (ω.1.ofLp 2))) =
      (1 / 2 : ℝ) * Q_S * B_S * r_ν * expIntegral 3 (κ * Z) := by
  let g : ℝ → ℝ := fun μ ↦ max 0 μ * Q_S * B_S * r_ν * Real.exp (-κ * Z / max 0 μ)
  have hg_meas : Measurable g := by
    dsimp only [g]
    have hm : Measurable (fun μ : ℝ ↦ max 0 μ) := measurable_const.max measurable_id
    exact (((hm.mul measurable_const).mul measurable_const).mul measurable_const).mul
      (Real.measurable_exp.comp (measurable_const.div hm))
  have hpos_eq : EqOn g
      (fun μ : ℝ ↦ (Q_S * B_S * r_ν) *
        (Real.exp (-(κ * Z) / μ) * μ ^ (((3 : ℕ) : ℝ) - 2))) (Ioo 0 1) := by
    intro μ hμ; dsimp only [g]
    rw [max_eq_right hμ.1.le, show ((3 : ℕ) : ℝ) - 2 = 1 by norm_num, Real.rpow_one, neg_mul]
    ring
  have hneg_eq : EqOn (fun μ : ℝ ↦ g (-μ)) (fun _ : ℝ ↦ (0 : ℝ)) (Ioo 0 1) := by
    intro μ hμ; dsimp only [g]; rw [max_eq_left (neg_nonpos.mpr hμ.1.le)]; ring
  have hint_pos : IntegrableOn g (Ioo 0 1) :=
    IntegrableOn.congr_fun ((integrableOn_expIntegral_integrand 3 (mul_pos hκ hZ)).const_mul
      (Q_S * B_S * r_ν)) hpos_eq.symm measurableSet_Ioo
  have hint_neg : IntegrableOn (fun μ : ℝ ↦ g (-μ)) (Ioo 0 1) :=
    IntegrableOn.congr_fun (integrableOn_const (by simp : volume (Ioo (0 : ℝ) 1) ≠ ⊤))
      hneg_eq.symm measurableSet_Ioo
  rw [show (fun ω : UnitSphere 3 ↦ max 0 (ω.1.ofLp 2) * Q_S * B_S * r_ν *
        Real.exp (-κ * Z / max 0 (ω.1.ofLp 2))) = fun ω ↦ g (ω.1.ofLp 2) from rfl,
    meanIntensity3D_comp_coord2 hg_meas, meanIntensity1D_apply,
    integral_Icc_neg_one_one_eq_Ioo (intervalIntegrable_neg_one_one_of_Ioo hint_pos hint_neg),
    setIntegral_congr_fun measurableSet_Ioo hpos_eq,
    setIntegral_congr_fun measurableSet_Ioo hneg_eq,
    integral_zero, add_zero, integral_const_mul, ← expIntegral_apply 3 (κ * Z)]
  ring

/-! ### 5. Joint consistency witness -/

/-- Non-vacuity witness demonstrating joint consistency of the 1D characteristic boundary
conditions, cloud scattering profile bounds ($Z_m = 7000$, $Z_M = 9000$), no-scattering solar
profile, and flat-ground reflected solar spherical average. -/
theorem stratifiedMomentsAndSplit_consistency_witness :
    (StratifiedBoundaryCond 2 (0.3 : ℝ) 1 1
      (charIntensity1D 1 2 0.3 1 1 (fun _ _ ↦ 0))) ∧
    (cloudScatteringCoeff 7000 9000 8000 = 0.3) ∧
    (0 ≤ cloudScatteringCoeff 7000 9000 7500 ∧ cloudScatteringCoeff 7000 9000 7500 ≤ 0.3) ∧
    (meanIntensity3D (fun ω : UnitSphere 3 ↦
      max 0 (ω.1.ofLp 2) * 1 * 1 * 0.3 * Real.exp (-1 * 2 / max 0 (ω.1.ofLp 2))) =
      (1 / 2 : ℝ) * 1 * 1 * 0.3 * expIntegral 3 (1 * 2)) :=
  ⟨charIntensity1D_satisfies_boundaryCond 1 2 0.3 1 1 (fun _ _ ↦ 0),
    (by norm_num : ((7000 : ℝ) + 9000) / 2 = 8000) ▸
      cloudScatteringCoeff_midpoint (show (7000 : ℝ) < 9000 by norm_num),
    ⟨cloudScatteringCoeff_nonneg 7000 9000 7500,
      cloudScatteringCoeff_le (show (7000 : ℝ) < 9000 by norm_num) 7500⟩,
    flatGroundReflectedSolarMean one_pos two_pos⟩

end Papers.arxiv_2306_05833
