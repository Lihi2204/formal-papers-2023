module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evripides Georgiades, Michael J. S. Lowe,
   Richard V. Craster, "Computing leaky Lamb waves for waveguides between elastic half-spaces
   using spectral collocation", arXiv:2306.10064 (v2), https://arxiv.org/abs/2306.10064v2, DOI:
   https://doi.org/10.1121/10.0024467. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarElasticScattering.HelmholtzDecomposition

/-!
# Elastic Waveguide Media, Bulk Wavenumbers, and Dispersion Relations

Isotropic planar linear-elastic media, Lamé parameter reconstruction from bulk wave speeds,
sandwiched waveguide–half-space geometry, bulk and transverse dispersion relations, leaky-mode
transverse wavenumber sign analysis, and concrete benchmark material witnesses from Section 2 and
Section 4 of `arXiv:2306.10064v2`.

## Main declarations

- `Papers.arxiv_2306_10064.ElasticMedium`: isotropic planar linear-elastic medium carrying Lamé
  parameters `λ, μ`, positive density `ρ > 0`, and planar strong ellipticity, together with
  `pWaveSpeed`, `sWaveSpeed`, `pWaveNumber`, `sWaveNumber`, `IsEnergyCoercive`, positivity/square
  identities, and speed/wavenumber hierarchy theorems.
- `Papers.arxiv_2306_10064.lameOfWaveSpeeds`: reconstruction of `ElasticMedium` from
  `(ρ, c_l, c_t)` with `0 < ρ`, `0 < c_t < c_l`, proving exact recovery of `ρ`, `c_l`, `c_t`, and
  coercivity.
- `Papers.arxiv_2306_10064.SandwichedWaveguide`: elastic core of thickness `2 d` (`d > 0`)
  sandwiched between two elastic half-spaces (`halfSpace₁`, `halfSpace₂`), with `thickness`,
  `halfSpace`, `interfaceCoord` (`-d` at `0`, `d` at `1`), and `-d < d`.
- `Papers.arxiv_2306_10064.IsDispersionWavenumbers`,
  `Papers.arxiv_2306_10064.isDispersionWavenumbers_iff_div_speeds`,
  `Papers.arxiv_2306_10064.isDispersionWavenumbers_iff_helmholtzPoly`,
  `Papers.arxiv_2306_10064.exists_isDispersionWavenumbers`,
  `Papers.arxiv_2306_10064.re_mul_im_eq_neg_of_sq_eq_real_sq_sub`,
  `Papers.arxiv_2306_10064.im_transverse_neg_of_forward_attenuating_outgoing`: transverse
  dispersion relations, Helmholtz polynomial equivalences, unconditional complex existence, and the
  identity `Re(k_y) Im(k_y) = -Re(k_x) Im(k_x)` forcing `Im(k_y) < 0` (`-Im(k_y) > 0`) for
  forward-propagating attenuating outgoing leaky partial waves.
- `Papers.arxiv_2306_10064.printed_wavenumberDecomp_longitudinal_forces_kx_eq_zero`,
  `Papers.arxiv_2306_10064.printed_wavenumberDecomp_transverse_forces_kx_eq_zero`,
  `Papers.arxiv_2306_10064.aluminium_wavenumberDecomp_counterexample`: formal analysis of the
  printed equalities in  forcing `k_x = 0`, and an explicit
  nonzero-`k_x` dispersion witness on aluminium.
- `Papers.arxiv_2306_10064.epoxyMedium`, `Papers.arxiv_2306_10064.aluminiumMedium`,
  `Papers.arxiv_2306_10064.epoxyAluminiumWaveguide`,
  `Papers.arxiv_2306_10064.asymmetricWaveguideWitness`: Section 4 benchmark materials and
  asymmetric strictly ordered half-space witness.

## Source correspondence

Corresponds to `ManuscriptArxiv.tex` (`arXiv:2306.10064v2`):
- Section 2 (, lines 131–139, ):
  `ElasticMedium`, `lameOfWaveSpeeds`, `SandwichedWaveguide`, `SandwichedWaveguide.thickness`,
  `SandwichedWaveguide.halfSpace`, `SandwichedWaveguide.interfaceCoord`.
- Section 2 (lines 141–145, Eq. (1)  at line 144) and
  Section 1 / 3.1 (lines 121, 278): `IsDispersionWavenumbers`,
  `isDispersionWavenumbers_iff_div_speeds`, `isDispersionWavenumbers_iff_helmholtzPoly`,
  `exists_isDispersionWavenumbers`, `re_mul_im_eq_neg_of_sq_eq_real_sq_sub`,
  `im_transverse_neg_of_forward_attenuating_outgoing`.
- Section 4 (lines 325 and 331): `epoxyMedium`, `aluminiumMedium`, `epoxyAluminiumWaveguide`,
  `asymmetricWaveguideWitness`.

## Formalization notes

- Equation (1)  (Section 2, line 144 of
  `arXiv:2306.10064v2`) prints `k_{y_{l_j}} = \omega / c_{l_j}` and
  `k_{y_{t_j}} = \omega / c_{t_j}` in place of the bulk wavenumbers
  `k_{l_j} = \omega / c_{l_j}` and `k_{t_j} = \omega / c_{t_j}`. Together with
  `k_{y_{l_j}}^2 = k_{l_j}^2 - k_x^2` or `k_{y_{t_j}}^2 = k_{t_j}^2 - k_x^2`, either printed
  equality forces `k_x = 0` (`printed_wavenumberDecomp_longitudinal_forces_kx_eq_zero`,
  `printed_wavenumberDecomp_transverse_forces_kx_eq_zero`), whereas propagating and leaky modes
  with `k_x ≠ 0` satisfy `IsDispersionWavenumbers` while violating both printed equalities
  (`aluminium_wavenumberDecomp_counterexample`).
-/

public section

namespace Papers.arxiv_2306_10064

/-! ### Elastic Media and Lamé Parameter Reconstruction -/

/-- Isotropic planar linear-elastic medium specified by Lamé constants `λ, μ ∈ ℝ`, positive
mass density `ρ > 0`, and planar strong ellipticity (`0 < μ` and `0 < λ + 2 μ`). -/
@[ext]
structure ElasticMedium where
  /-- First Lamé parameter `λ`. -/
  lam : ℝ
  /-- Second Lamé parameter (shear modulus) `μ`. -/
  mu : ℝ
  /-- Mass density `ρ`. -/
  rho : ℝ
  /-- Strict positivity of the mass density (`0 < ρ`). -/
  rho_pos : 0 < rho
  /-- Planar Legendre–Hadamard strong ellipticity (`0 < μ` and `0 < λ + 2 μ`). -/
  stronglyElliptic : Elasticity.IsPlanarStronglyElliptic lam mu

namespace ElasticMedium

/-- Strict positivity `0 < m.mu` of the shear modulus of an elastic medium. -/
theorem mu_pos (m : ElasticMedium) : 0 < m.mu :=
  ((Elasticity.isPlanarStronglyElliptic_iff m.lam m.mu).mp m.stronglyElliptic).1

/-- Strict positivity `0 < m.lam + 2 * m.mu` of the longitudinal modulus of an elastic medium. -/
theorem pWaveModulus_pos (m : ElasticMedium) : 0 < m.lam + 2 * m.mu :=
  ((Elasticity.isPlanarStronglyElliptic_iff m.lam m.mu).mp m.stronglyElliptic).2

/-- Bulk longitudinal (`P`-wave) speed `c_l = √((λ + 2 μ) / ρ)` of medium `m`. -/
noncomputable def pWaveSpeed (m : ElasticMedium) : ℝ :=
  Elasticity.pWaveSpeed m.lam m.mu m.rho

/-- Definitional unfolding of `ElasticMedium.pWaveSpeed`. -/
lemma pWaveSpeed_def (m : ElasticMedium) :
    m.pWaveSpeed = Elasticity.pWaveSpeed m.lam m.mu m.rho := by rfl

/-- Bulk shear (`SV`-wave) speed `c_t = √(μ / ρ)` of medium `m`. -/
noncomputable def sWaveSpeed (m : ElasticMedium) : ℝ :=
  Elasticity.sWaveSpeed m.mu m.rho

/-- Definitional unfolding of `ElasticMedium.sWaveSpeed`. -/
lemma sWaveSpeed_def (m : ElasticMedium) :
    m.sWaveSpeed = Elasticity.sWaveSpeed m.mu m.rho := by rfl

/-- Bulk longitudinal wavenumber `k_l(ω) = ω √(ρ / (λ + 2 μ))` in medium `m`. -/
noncomputable def pWaveNumber (m : ElasticMedium) (omega : ℝ) : ℝ :=
  Elasticity.pWaveNumber m.lam m.mu m.rho omega

/-- Definitional unfolding of `ElasticMedium.pWaveNumber`. -/
lemma pWaveNumber_def (m : ElasticMedium) (omega : ℝ) :
    m.pWaveNumber omega = Elasticity.pWaveNumber m.lam m.mu m.rho omega := by rfl

/-- Bulk shear wavenumber `k_t(ω) = ω √(ρ / μ)` in medium `m`. -/
noncomputable def sWaveNumber (m : ElasticMedium) (omega : ℝ) : ℝ :=
  Elasticity.sWaveNumber m.mu m.rho omega

/-- Definitional unfolding of `ElasticMedium.sWaveNumber`. -/
lemma sWaveNumber_def (m : ElasticMedium) (omega : ℝ) :
    m.sWaveNumber omega = Elasticity.sWaveNumber m.mu m.rho omega := by rfl

/-- Strict positivity `0 < m.pWaveSpeed` of the longitudinal bulk wave speed. -/
theorem pWaveSpeed_pos (m : ElasticMedium) : 0 < m.pWaveSpeed :=
  Elasticity.pWaveSpeed_pos m.rho_pos m.pWaveModulus_pos

/-- Strict positivity `0 < m.sWaveSpeed` of the shear bulk wave speed. -/
theorem sWaveSpeed_pos (m : ElasticMedium) : 0 < m.sWaveSpeed :=
  Elasticity.sWaveSpeed_pos m.rho_pos m.mu_pos

/-- Strict positivity `0 < m.pWaveNumber omega` for positive angular frequency `0 < ω`. -/
theorem pWaveNumber_pos (m : ElasticMedium) {omega : ℝ} (homega : 0 < omega) :
    0 < m.pWaveNumber omega :=
  Elasticity.pWaveNumber_pos m.rho_pos homega m.pWaveModulus_pos

/-- Strict positivity `0 < m.sWaveNumber omega` for positive angular frequency `0 < ω`. -/
theorem sWaveNumber_pos (m : ElasticMedium) {omega : ℝ} (homega : 0 < omega) :
    0 < m.sWaveNumber omega :=
  Elasticity.sWaveNumber_pos m.rho_pos homega m.mu_pos

/-- Kinematic identity `k_l(ω) = ω / c_l` for the longitudinal bulk wavenumber. -/
theorem pWaveNumber_eq_div (m : ElasticMedium) (omega : ℝ) :
    m.pWaveNumber omega = omega / m.pWaveSpeed :=
  Elasticity.pWaveNumber_eq_div_pWaveSpeed m.rho_pos.le m.pWaveModulus_pos.le omega

/-- Kinematic identity `k_t(ω) = ω / c_t` for the shear bulk wavenumber. -/
theorem sWaveNumber_eq_div (m : ElasticMedium) (omega : ℝ) :
    m.sWaveNumber omega = omega / m.sWaveSpeed :=
  Elasticity.sWaveNumber_eq_div_sWaveSpeed m.rho_pos.le m.mu_pos.le omega

/-- Squared longitudinal bulk wave speed `c_l^2 = (λ + 2 μ) / ρ`. -/
@[simp, grind =] theorem pWaveSpeed_sq (m : ElasticMedium) :
    m.pWaveSpeed ^ 2 = (m.lam + 2 * m.mu) / m.rho :=
  Elasticity.pWaveSpeed_sq m.rho_pos.le m.pWaveModulus_pos.le

/-- Squared shear bulk wave speed `c_t^2 = μ / ρ`. -/
@[simp, grind =] theorem sWaveSpeed_sq (m : ElasticMedium) :
    m.sWaveSpeed ^ 2 = m.mu / m.rho :=
  Elasticity.sWaveSpeed_sq m.rho_pos.le m.mu_pos.le

/-- Longitudinal elastodynamic dispersion identity `(λ + 2 μ) k_l(ω)^2 = ρ ω^2`. -/
@[simp, grind =] theorem mul_pWaveNumber_sq (m : ElasticMedium) (omega : ℝ) :
    (m.lam + 2 * m.mu) * m.pWaveNumber omega ^ 2 = m.rho * omega ^ 2 :=
  Elasticity.mul_pWaveNumber_sq m.rho_pos.le m.pWaveModulus_pos omega

/-- Shear elastodynamic dispersion identity `μ k_t(ω)^2 = ρ ω^2`. -/
@[simp, grind =] theorem mul_sWaveNumber_sq (m : ElasticMedium) (omega : ℝ) :
    m.mu * m.sWaveNumber omega ^ 2 = m.rho * omega ^ 2 :=
  Elasticity.mul_sWaveNumber_sq m.rho_pos.le m.mu_pos omega

/-- Planar strain-energy coercivity `Elasticity.IsPlanarEnergyCoercive m.lam m.mu` for medium
`m`, ensuring `0 < μ` and `0 < λ + μ`. -/
def IsEnergyCoercive (m : ElasticMedium) : Prop :=
  Elasticity.IsPlanarEnergyCoercive m.lam m.mu

/-- Definitional unfolding of `ElasticMedium.IsEnergyCoercive`. -/
lemma isEnergyCoercive_def (m : ElasticMedium) :
    m.IsEnergyCoercive ↔ Elasticity.IsPlanarEnergyCoercive m.lam m.mu := by rfl

/-- Characterization of `ElasticMedium.IsEnergyCoercive` as positivity of the planar bulk modulus
`0 < m.lam + m.mu` (given `0 < m.mu` from strong ellipticity). -/
@[simp, grind =] lemma isEnergyCoercive_iff (m : ElasticMedium) :
    m.IsEnergyCoercive ↔ 0 < m.lam + m.mu := by
  rw [isEnergyCoercive_def, Elasticity.isPlanarEnergyCoercive_iff]
  exact and_iff_right m.mu_pos

/-- Strict bulk speed ordering `c_t < c_l` for a planar energy-coercive medium. -/
theorem sWaveSpeed_lt_pWaveSpeed (m : ElasticMedium) (hm : m.IsEnergyCoercive) :
    m.sWaveSpeed < m.pWaveSpeed :=
  Elasticity.sWaveSpeed_lt_pWaveSpeed m.rho_pos hm

/-- Strict bulk wavenumber ordering `k_l(ω) < k_t(ω)` for `0 < ω` in an energy-coercive medium. -/
theorem pWaveNumber_lt_sWaveNumber (m : ElasticMedium) {omega : ℝ} (homega : 0 < omega)
    (hm : m.IsEnergyCoercive) : m.pWaveNumber omega < m.sWaveNumber omega :=
  Elasticity.pWaveNumber_lt_sWaveNumber m.rho_pos homega hm

end ElasticMedium

/-- Reconstructs an isotropic planar `ElasticMedium` from mass density `ρ > 0`, longitudinal wave
speed `c_l`, and shear wave speed `c_t` satisfying `0 < c_t < c_l`, via `λ = ρ (c_l^2 - 2 c_t^2)`
and `μ = ρ c_t^2`. -/
noncomputable def lameOfWaveSpeeds (rho cl ct : ℝ) (hrho : 0 < rho) (hct : 0 < ct)
    (hcl : ct < cl) : ElasticMedium where
  lam := rho * (cl ^ 2 - 2 * ct ^ 2)
  mu := rho * ct ^ 2
  rho := rho
  rho_pos := hrho
  stronglyElliptic := by
    rw [Elasticity.isPlanarStronglyElliptic_iff]
    have hcl_pos : 0 < cl := lt_trans hct hcl
    refine ⟨mul_pos hrho (sq_pos_of_pos hct), ?_⟩
    have hp : rho * (cl ^ 2 - 2 * ct ^ 2) + 2 * (rho * ct ^ 2) = rho * cl ^ 2 := by ring
    rw [hp]
    exact mul_pos hrho (sq_pos_of_pos hcl_pos)

/-- First Lamé parameter `λ = ρ (c_l^2 - 2 c_t^2)` of `lameOfWaveSpeeds`. -/
@[simp, grind =] lemma lameOfWaveSpeeds_lam (rho cl ct : ℝ) (hrho : 0 < rho) (hct : 0 < ct)
    (hcl : ct < cl) :
    (lameOfWaveSpeeds rho cl ct hrho hct hcl).lam = rho * (cl ^ 2 - 2 * ct ^ 2) := by rfl

/-- Shear modulus `μ = ρ c_t^2` of `lameOfWaveSpeeds`. -/
@[simp, grind =] lemma lameOfWaveSpeeds_mu (rho cl ct : ℝ) (hrho : 0 < rho) (hct : 0 < ct)
    (hcl : ct < cl) :
    (lameOfWaveSpeeds rho cl ct hrho hct hcl).mu = rho * ct ^ 2 := by rfl

/-- Mass density `ρ` of `lameOfWaveSpeeds`. -/
@[simp, grind =] lemma lameOfWaveSpeeds_rho (rho cl ct : ℝ) (hrho : 0 < rho) (hct : 0 < ct)
    (hcl : ct < cl) :
    (lameOfWaveSpeeds rho cl ct hrho hct hcl).rho = rho := by rfl

/-- Exact recovery of longitudinal speed `(lameOfWaveSpeeds rho cl ct ...).pWaveSpeed = c_l`. -/
@[simp, grind =] theorem lameOfWaveSpeeds_pWaveSpeed (rho cl ct : ℝ) (hrho : 0 < rho)
    (hct : 0 < ct) (hcl : ct < cl) :
    (lameOfWaveSpeeds rho cl ct hrho hct hcl).pWaveSpeed = cl := by
  have hcl_pos : 0 < cl := lt_trans hct hcl
  rw [ElasticMedium.pWaveSpeed_def, Elasticity.pWaveSpeed_def]
  simp only [lameOfWaveSpeeds_lam, lameOfWaveSpeeds_mu, lameOfWaveSpeeds_rho]
  have hmod : (rho * (cl ^ 2 - 2 * ct ^ 2) + 2 * (rho * ct ^ 2)) / rho = cl ^ 2 := by
    field_simp [hrho.ne']
    ring
  rw [hmod, Real.sqrt_sq hcl_pos.le]

/-- Exact recovery of shear wave speed `(lameOfWaveSpeeds rho cl ct ...).sWaveSpeed = c_t`. -/
@[simp, grind =] theorem lameOfWaveSpeeds_sWaveSpeed (rho cl ct : ℝ) (hrho : 0 < rho)
    (hct : 0 < ct) (hcl : ct < cl) :
    (lameOfWaveSpeeds rho cl ct hrho hct hcl).sWaveSpeed = ct := by
  rw [ElasticMedium.sWaveSpeed_def, Elasticity.sWaveSpeed_def]
  simp only [lameOfWaveSpeeds_mu, lameOfWaveSpeeds_rho]
  have hmod : rho * ct ^ 2 / rho = ct ^ 2 := by
    field_simp [hrho.ne']
  rw [hmod, Real.sqrt_sq hct.le]

/-- `lameOfWaveSpeeds` produces a planar energy-coercive elastic medium whenever `0 < c_t < c_l`. -/
theorem lameOfWaveSpeeds_isEnergyCoercive (rho cl ct : ℝ) (hrho : 0 < rho) (hct : 0 < ct)
    (hcl : ct < cl) :
    (lameOfWaveSpeeds rho cl ct hrho hct hcl).IsEnergyCoercive := by
  rw [ElasticMedium.isEnergyCoercive_iff, lameOfWaveSpeeds_lam, lameOfWaveSpeeds_mu]
  have hsq : ct ^ 2 < cl ^ 2 := sq_lt_sq' (by linarith) hcl
  have hsum : rho * (cl ^ 2 - 2 * ct ^ 2) + rho * ct ^ 2 = rho * (cl ^ 2 - ct ^ 2) := by ring
  rw [hsum]
  exact mul_pos hrho (sub_pos.mpr hsq)

/-! ### Sandwiched Waveguide Geometry -/

/-- Planar isotropic elastic waveguide core of thickness `2 d` (`d = halfThickness > 0`)
sandwiched between two isotropic elastic half-spaces (`halfSpace₁` on `y ≤ -d` and `halfSpace₂`
on `y ≥ d`). -/
@[ext]
structure SandwichedWaveguide where
  /-- Elastic medium of the finite-thickness waveguide core (`-d ≤ y ≤ d`). -/
  core : ElasticMedium
  /-- Elastic medium of the first exterior half-space (`y ≤ -d`). -/
  halfSpace₁ : ElasticMedium
  /-- Elastic medium of the second exterior half-space (`y ≥ d`). -/
  halfSpace₂ : ElasticMedium
  /-- Half-thickness `d` of the waveguide core. -/
  halfThickness : ℝ
  /-- Strict positivity of the half-thickness (`0 < d`). -/
  halfThickness_pos : 0 < halfThickness

namespace SandwichedWaveguide

/-- Total thickness `2 d` of the sandwiched elastic waveguide core. -/
noncomputable def thickness (w : SandwichedWaveguide) : ℝ := 2 * w.halfThickness

/-- Definitional unfolding of `SandwichedWaveguide.thickness`. -/
lemma thickness_def (w : SandwichedWaveguide) : w.thickness = 2 * w.halfThickness := by rfl

/-- Strict positivity `0 < w.thickness` of the waveguide thickness. -/
theorem thickness_pos (w : SandwichedWaveguide) : 0 < w.thickness := by
  rw [thickness_def]
  linarith [w.halfThickness_pos]

/-- Exterior elastic half-space indexed by `j : Fin 2` (`0 ↦ halfSpace₁`, `1 ↦ halfSpace₂`). -/
def halfSpace (w : SandwichedWaveguide) (j : Fin 2) : ElasticMedium :=
  if j = 0 then w.halfSpace₁ else w.halfSpace₂

/-- Definitional unfolding of `SandwichedWaveguide.halfSpace`. -/
lemma halfSpace_def (w : SandwichedWaveguide) (j : Fin 2) :
    w.halfSpace j = if j = 0 then w.halfSpace₁ else w.halfSpace₂ := by rfl

/-- First exterior half-space `w.halfSpace 0 = w.halfSpace₁`. -/
@[simp, grind =] lemma halfSpace_zero (w : SandwichedWaveguide) :
    w.halfSpace 0 = w.halfSpace₁ := by rfl

/-- Second exterior half-space `w.halfSpace 1 = w.halfSpace₂`. -/
@[simp, grind =] lemma halfSpace_one (w : SandwichedWaveguide) :
    w.halfSpace 1 = w.halfSpace₂ := by rfl

/-- Transverse coordinate `y_j` of the `j`-th waveguide–half-space interface
(`y_0 = -d`, `y_1 = d`). -/
noncomputable def interfaceCoord (w : SandwichedWaveguide) (j : Fin 2) : ℝ :=
  if j = 0 then -w.halfThickness else w.halfThickness

/-- Definitional unfolding of `SandwichedWaveguide.interfaceCoord`. -/
lemma interfaceCoord_def (w : SandwichedWaveguide) (j : Fin 2) :
    w.interfaceCoord j = if j = 0 then -w.halfThickness else w.halfThickness := by rfl

/-- Lower interface coordinate `w.interfaceCoord 0 = -w.halfThickness`. -/
@[simp, grind =] lemma interfaceCoord_zero (w : SandwichedWaveguide) :
    w.interfaceCoord 0 = -w.halfThickness := by simp [interfaceCoord_def]

/-- Upper interface coordinate `w.interfaceCoord 1 = w.halfThickness`. -/
@[simp, grind =] lemma interfaceCoord_one (w : SandwichedWaveguide) :
    w.interfaceCoord 1 = w.halfThickness := by simp [interfaceCoord_def]

/-- Strict ordering `-d < d` between the lower and upper interface coordinates. -/
theorem neg_halfThickness_lt_halfThickness (w : SandwichedWaveguide) :
    -w.halfThickness < w.halfThickness := by
  linarith [w.halfThickness_pos]

/-- Strict ordering `w.interfaceCoord 0 < w.interfaceCoord 1` across the waveguide core. -/
theorem interfaceCoord_zero_lt_one (w : SandwichedWaveguide) :
    w.interfaceCoord 0 < w.interfaceCoord 1 := by
  simp only [interfaceCoord_zero, interfaceCoord_one]
  exact w.neg_halfThickness_lt_halfThickness

end SandwichedWaveguide

/-! ### Wavenumber Decomposition, Leaky Growth Sign, and Printed Discrepancy -/

/-- Transverse dispersion relation connecting the axial wavenumber `k_x ∈ ℂ` with the transverse
longitudinal and shear wavenumbers `k_{y_l}, k_{y_t} ∈ ℂ` in medium `m` at angular frequency
`ω ∈ ℝ`: `k_{y_l}^2 = k_l^2 - k_x^2` and `k_{y_t}^2 = k_t^2 - k_x^2`. -/
def IsDispersionWavenumbers (m : ElasticMedium) (omega : ℝ) (kx kyl kyt : ℂ) : Prop :=
  kyl ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2 ∧
    kyt ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2

/-- Definitional unfolding of `IsDispersionWavenumbers`. -/
lemma isDispersionWavenumbers_def (m : ElasticMedium) (omega : ℝ) (kx kyl kyt : ℂ) :
    IsDispersionWavenumbers m omega kx kyl kyt ↔
      kyl ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2 ∧
        kyt ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2 := by rfl

/-- Characterization of `IsDispersionWavenumbers` via `m.pWaveNumber` and `m.sWaveNumber`. -/
@[simp, grind =] lemma isDispersionWavenumbers_iff (m : ElasticMedium) (omega : ℝ)
    (kx kyl kyt : ℂ) :
    IsDispersionWavenumbers m omega kx kyl kyt ↔
      kyl ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2 ∧
        kyt ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2 := by rfl

/-- Equivalent formulation of `IsDispersionWavenumbers` in terms of wave speeds
`k_l = ω / c_l` and `k_t = ω / c_t`. -/
theorem isDispersionWavenumbers_iff_div_speeds (m : ElasticMedium) (omega : ℝ)
    (kx kyl kyt : ℂ) :
    IsDispersionWavenumbers m omega kx kyl kyt ↔
      kyl ^ 2 = ((omega : ℂ) / (m.pWaveSpeed : ℂ)) ^ 2 - kx ^ 2 ∧
        kyt ^ 2 = ((omega : ℂ) / (m.sWaveSpeed : ℂ)) ^ 2 - kx ^ 2 := by
  rw [isDispersionWavenumbers_def, m.pWaveNumber_eq_div, m.sWaveNumber_eq_div,
    Complex.ofReal_div, Complex.ofReal_div]

/-- Helmholtz polynomial form of `IsDispersionWavenumbers`:
`(λ + 2 μ)(k_x^2 + k_{y_l}^2) = ρ ω^2` and `μ(k_x^2 + k_{y_t}^2) = ρ ω^2`. -/
theorem isDispersionWavenumbers_iff_helmholtzPoly (m : ElasticMedium) (omega : ℝ)
    (kx kyl kyt : ℂ) :
    IsDispersionWavenumbers m omega kx kyl kyt ↔
      (m.lam + 2 * m.mu : ℂ) * (kx ^ 2 + kyl ^ 2) = (m.rho * omega ^ 2 : ℂ) ∧
        (m.mu : ℂ) * (kx ^ 2 + kyt ^ 2) = (m.rho * omega ^ 2 : ℂ) := by
  have hp_ne : (m.lam + 2 * m.mu : ℂ) ≠ 0 := by
    have h0 : ((m.lam + 2 * m.mu : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr m.pWaveModulus_pos.ne'
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using h0
  have hs_ne : (m.mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr m.mu_pos.ne'
  have hp_id : (m.lam + 2 * m.mu : ℂ) * (m.pWaveNumber omega : ℂ) ^ 2 =
      (m.rho * omega ^ 2 : ℂ) := by
    have h : ((m.lam + 2 * m.mu : ℝ) : ℂ) * (m.pWaveNumber omega : ℂ) ^ 2 =
        ((m.rho * omega ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast m.mul_pWaveNumber_sq omega
    simpa [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
      using h
  have hs_id : (m.mu : ℂ) * (m.sWaveNumber omega : ℂ) ^ 2 = (m.rho * omega ^ 2 : ℂ) := by
    have h : (m.mu : ℂ) * (m.sWaveNumber omega : ℂ) ^ 2 = ((m.rho * omega ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast m.mul_sWaveNumber_sq omega
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using h
  rw [isDispersionWavenumbers_def]
  constructor
  · rintro ⟨hl, ht⟩
    refine ⟨?_, ?_⟩
    · calc (m.lam + 2 * m.mu : ℂ) * (kx ^ 2 + kyl ^ 2)
          = (m.lam + 2 * m.mu : ℂ) * (m.pWaveNumber omega : ℂ) ^ 2 := by rw [hl]; ring
        _ = (m.rho * omega ^ 2 : ℂ) := hp_id
    · calc (m.mu : ℂ) * (kx ^ 2 + kyt ^ 2)
          = (m.mu : ℂ) * (m.sWaveNumber omega : ℂ) ^ 2 := by rw [ht]; ring
        _ = (m.rho * omega ^ 2 : ℂ) := hs_id
  · rintro ⟨hl, ht⟩
    have hl_sum : kx ^ 2 + kyl ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 :=
      mul_left_cancel₀ hp_ne (hl.trans hp_id.symm)
    have ht_sum : kx ^ 2 + kyt ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 :=
      mul_left_cancel₀ hs_ne (ht.trans hs_id.symm)
    exact ⟨eq_sub_of_add_eq' hl_sum, eq_sub_of_add_eq' ht_sum⟩

/-- Imaginary-part dispersion identity: whenever `ky ^ 2 = (kb : ℂ) ^ 2 - kx ^ 2` for a real bulk
wavenumber `kb ∈ ℝ`, `ky.re * ky.im = -(kx.re * kx.im)`. -/
theorem re_mul_im_eq_neg_of_sq_eq_real_sq_sub {kb : ℝ} {kx ky : ℂ}
    (h : ky ^ 2 = (kb : ℂ) ^ 2 - kx ^ 2) : ky.re * ky.im = -(kx.re * kx.im) := by
  have him := congr_arg Complex.im h
  simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero] at him
  linarith

/-- Physical leaky-wave transverse sign law: for any forward-propagating (`0 < kx.re`),
attenuating (`0 < kx.im`) mode whose partial wave radiates outward (`0 < ky.re`) and satisfies
`ky ^ 2 = (kb : ℂ) ^ 2 - kx ^ 2` with `kb ∈ ℝ`, the transverse wavenumber satisfies `ky.im < 0`
(equivalently `0 < -ky.im`, causing exponential growth far into the exterior half-space). -/
theorem im_transverse_neg_of_forward_attenuating_outgoing {kb : ℝ} {kx ky : ℂ}
    (h : ky ^ 2 = (kb : ℂ) ^ 2 - kx ^ 2) (hkx_re : 0 < kx.re) (hkx_im : 0 < kx.im)
    (hky_re : 0 < ky.re) : ky.im < 0 := by
  have hprod : ky.re * ky.im < 0 := by
    rw [re_mul_im_eq_neg_of_sq_eq_real_sq_sub h]
    exact neg_lt_zero.mpr (mul_pos hkx_re hkx_im)
  nlinarith

private lemma complex_exists_sq_eq (z : ℂ) : ∃ w : ℂ, w ^ 2 = z := by
  set a : ℝ := z.re
  set b : ℝ := z.im
  set r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
  have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have ha_sq : a ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg b, hr_sq]
  have ha_pair : -r ≤ a ∧ a ≤ r := abs_le_of_sq_le_sq' ha_sq hr_nonneg
  have hra_add : 0 ≤ (r + a) / 2 := by linarith [ha_pair.1]
  have hra_sub : 0 ≤ (r - a) / 2 := by linarith [ha_pair.2]
  set u : ℝ := Real.sqrt ((r + a) / 2)
  set v0 : ℝ := Real.sqrt ((r - a) / 2)
  set v : ℝ := if 0 ≤ b then v0 else -v0
  have hu_sq : u ^ 2 = (r + a) / 2 := Real.sq_sqrt hra_add
  have hv0_sq : v0 ^ 2 = (r - a) / 2 := Real.sq_sqrt hra_sub
  have hv_sq : v ^ 2 = (r - a) / 2 := by
    by_cases hb : 0 ≤ b <;> simp [v, hb, hv0_sq]
  have huv0 : u * v0 = |b / 2| := by
    have hmul : u * v0 = Real.sqrt (((r + a) / 2) * ((r - a) / 2)) :=
      (Real.sqrt_mul hra_add ((r - a) / 2)).symm
    have hrad : ((r + a) / 2) * ((r - a) / 2) = (b / 2) ^ 2 := by
      calc ((r + a) / 2) * ((r - a) / 2) = (r ^ 2 - a ^ 2) / 4 := by ring
        _ = (b / 2) ^ 2 := by rw [hr_sq]; ring
    rw [hmul, hrad, Real.sqrt_sq_eq_abs]
  have huv : 2 * (u * v) = b := by
    by_cases hb : 0 ≤ b
    · have hb2 : |b / 2| = b / 2 := abs_of_nonneg (by linarith)
      simp only [v, hb, ↓reduceIte, huv0, hb2]; ring
    · have hb2 : |b / 2| = -(b / 2) := abs_of_neg (by linarith)
      simp only [v, hb, ↓reduceIte, mul_neg, huv0, hb2]; ring
  refine ⟨⟨u, v⟩, ?_⟩
  apply Complex.ext
  · simp only [sq, Complex.mul_re]
    change u * u - v * v = a
    nlinarith [hu_sq, hv_sq]
  · simp only [sq, Complex.mul_im]
    change u * v + v * u = b
    linarith [huv]

/-- Unconditional complex existence of transverse wavenumbers `(k_{y_l}, k_{y_t})` solving
`IsDispersionWavenumbers m omega kx kyl kyt` for every `m`, `ω ∈ ℝ`, and `k_x ∈ ℂ`. -/
theorem exists_isDispersionWavenumbers (m : ElasticMedium) (omega : ℝ) (kx : ℂ) :
    ∃ kyl kyt : ℂ, IsDispersionWavenumbers m omega kx kyl kyt := by
  obtain ⟨kyl, hkyl⟩ := complex_exists_sq_eq ((m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2)
  obtain ⟨kyt, hkyt⟩ := complex_exists_sq_eq ((m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2)
  exact ⟨kyl, kyt, hkyl, hkyt⟩

/-- Statement discrepancy in  (longitudinal equation):
combining the dispersion identity `k_{y_l}^2 = k_l^2 - k_x^2` with the printed identity
`k_{y_l} = ω / c_l` forces `k_x = 0`. -/
theorem printed_wavenumberDecomp_longitudinal_forces_kx_eq_zero (m : ElasticMedium)
    (omega : ℝ) {kx kyl : ℂ}
    (hdisp : kyl ^ 2 = (m.pWaveNumber omega : ℂ) ^ 2 - kx ^ 2)
    (hprinted : kyl = (omega : ℂ) / (m.pWaveSpeed : ℂ)) : kx = 0 := by
  have hkl : kyl = (m.pWaveNumber omega : ℂ) := by
    rw [hprinted, m.pWaveNumber_eq_div, Complex.ofReal_div]
  have hsq : kx ^ 2 = 0 := by
    rw [hkl] at hdisp
    exact sub_eq_self.mp hdisp.symm
  exact sq_eq_zero_iff.mp hsq

/-- Statement discrepancy in  (transverse equation):
combining the dispersion identity `k_{y_t}^2 = k_t^2 - k_x^2` with the printed identity
`k_{y_t} = ω / c_t` forces `k_x = 0`. -/
theorem printed_wavenumberDecomp_transverse_forces_kx_eq_zero (m : ElasticMedium)
    (omega : ℝ) {kx kyt : ℂ}
    (hdisp : kyt ^ 2 = (m.sWaveNumber omega : ℂ) ^ 2 - kx ^ 2)
    (hprinted : kyt = (omega : ℂ) / (m.sWaveSpeed : ℂ)) : kx = 0 := by
  have hkt : kyt = (m.sWaveNumber omega : ℂ) := by
    rw [hprinted, m.sWaveNumber_eq_div, Complex.ofReal_div]
  have hsq : kx ^ 2 = 0 := by
    rw [hkt] at hdisp
    exact sub_eq_self.mp hdisp.symm
  exact sq_eq_zero_iff.mp hsq

/-! ### Section 4 Benchmark Materials and Non-Vacuity Witnesses -/

/-- Epoxy waveguide core medium from Section 4 (`ρ = 1.17`, `c_l = 2.61`, `c_t = 1.1`). -/
noncomputable def epoxyMedium : ElasticMedium :=
  lameOfWaveSpeeds (117 / 100) (261 / 100) (11 / 10)
    (by norm_num) (by norm_num) (by norm_num)

/-- Coercivity of `epoxyMedium`. -/
theorem epoxyMedium_isEnergyCoercive : epoxyMedium.IsEnergyCoercive :=
  lameOfWaveSpeeds_isEnergyCoercive _ _ _ _ _ _

/-- Mass density `epoxyMedium.rho = 117 / 100`. -/
@[simp, grind =] lemma epoxyMedium_rho : epoxyMedium.rho = 117 / 100 := by rfl

/-- First Lamé parameter `epoxyMedium.lam`. -/
@[simp, grind =] lemma epoxyMedium_lam :
    epoxyMedium.lam = (117 / 100 : ℝ) * ((261 / 100) ^ 2 - 2 * (11 / 10) ^ 2) := by rfl

/-- Shear modulus `epoxyMedium.mu`. -/
@[simp, grind =] lemma epoxyMedium_mu :
    epoxyMedium.mu = (117 / 100 : ℝ) * (11 / 10) ^ 2 := by rfl

/-- Longitudinal bulk wave speed `epoxyMedium.pWaveSpeed = 261 / 100`. -/
@[simp, grind =] theorem epoxyMedium_pWaveSpeed : epoxyMedium.pWaveSpeed = 261 / 100 :=
  lameOfWaveSpeeds_pWaveSpeed _ _ _ _ _ _

/-- Shear bulk wave speed `epoxyMedium.sWaveSpeed = 11 / 10`. -/
@[simp, grind =] theorem epoxyMedium_sWaveSpeed : epoxyMedium.sWaveSpeed = 11 / 10 :=
  lameOfWaveSpeeds_sWaveSpeed _ _ _ _ _ _

/-- Aluminium half-space medium from Section 4 (`ρ = 2.82`, `c_l = 6.33`, `c_t = 3.12`). -/
noncomputable def aluminiumMedium : ElasticMedium :=
  lameOfWaveSpeeds (282 / 100) (633 / 100) (312 / 100)
    (by norm_num) (by norm_num) (by norm_num)

/-- Coercivity of `aluminiumMedium`. -/
theorem aluminiumMedium_isEnergyCoercive : aluminiumMedium.IsEnergyCoercive :=
  lameOfWaveSpeeds_isEnergyCoercive _ _ _ _ _ _

/-- Mass density `aluminiumMedium.rho = 282 / 100`. -/
@[simp, grind =] lemma aluminiumMedium_rho : aluminiumMedium.rho = 282 / 100 := by rfl

/-- First Lamé parameter `aluminiumMedium.lam`. -/
@[simp, grind =] lemma aluminiumMedium_lam :
    aluminiumMedium.lam = (282 / 100 : ℝ) * ((633 / 100) ^ 2 - 2 * (312 / 100) ^ 2) := by rfl

/-- Shear modulus `aluminiumMedium.mu`. -/
@[simp, grind =] lemma aluminiumMedium_mu :
    aluminiumMedium.mu = (282 / 100 : ℝ) * (312 / 100) ^ 2 := by rfl

/-- Longitudinal bulk wave speed `aluminiumMedium.pWaveSpeed = 633 / 100`. -/
@[simp, grind =] theorem aluminiumMedium_pWaveSpeed : aluminiumMedium.pWaveSpeed = 633 / 100 :=
  lameOfWaveSpeeds_pWaveSpeed _ _ _ _ _ _

/-- Shear bulk wave speed `aluminiumMedium.sWaveSpeed = 312 / 100`. -/
@[simp, grind =] theorem aluminiumMedium_sWaveSpeed : aluminiumMedium.sWaveSpeed = 312 / 100 :=
  lameOfWaveSpeeds_sWaveSpeed _ _ _ _ _ _

/-- Epoxy-core waveguide sandwiched between two aluminium half-spaces with half-thickness
`d = 0.5` (`thickness = 1`) from Section 4 (lines 325 and 331). -/
noncomputable def epoxyAluminiumWaveguide : SandwichedWaveguide where
  core := epoxyMedium
  halfSpace₁ := aluminiumMedium
  halfSpace₂ := aluminiumMedium
  halfThickness := 1 / 2
  halfThickness_pos := by norm_num

@[simp, grind =] lemma epoxyAluminiumWaveguide_core :
    epoxyAluminiumWaveguide.core = epoxyMedium := by rfl

@[simp, grind =] lemma epoxyAluminiumWaveguide_halfSpace₁ :
    epoxyAluminiumWaveguide.halfSpace₁ = aluminiumMedium := by rfl

@[simp, grind =] lemma epoxyAluminiumWaveguide_halfSpace₂ :
    epoxyAluminiumWaveguide.halfSpace₂ = aluminiumMedium := by rfl

@[simp, grind =] lemma epoxyAluminiumWaveguide_halfThickness :
    epoxyAluminiumWaveguide.halfThickness = 1 / 2 := by rfl

/-- Total thickness `epoxyAluminiumWaveguide.thickness = 1`. -/
@[simp, grind =] theorem epoxyAluminiumWaveguide_thickness :
    epoxyAluminiumWaveguide.thickness = 1 := by
  rw [SandwichedWaveguide.thickness_def, epoxyAluminiumWaveguide_halfThickness]
  norm_num

/-- Energy coercivity of the core and both exterior half-spaces in `epoxyAluminiumWaveguide`. -/
theorem epoxyAluminiumWaveguide_isEnergyCoercive :
    epoxyAluminiumWaveguide.core.IsEnergyCoercive ∧
      epoxyAluminiumWaveguide.halfSpace₁.IsEnergyCoercive ∧
      epoxyAluminiumWaveguide.halfSpace₂.IsEnergyCoercive :=
  ⟨epoxyMedium_isEnergyCoercive, aluminiumMedium_isEnergyCoercive,
    aluminiumMedium_isEnergyCoercive⟩

/-- Exterior wave-speed hierarchy `c_{l₁} ≥ c_{l₂} > c_{t₁} ≥ c_{t₂}` for
`epoxyAluminiumWaveguide`. -/
theorem epoxyAluminiumWaveguide_speed_ordering :
    epoxyAluminiumWaveguide.halfSpace₂.sWaveSpeed ≤
        epoxyAluminiumWaveguide.halfSpace₁.sWaveSpeed ∧
      epoxyAluminiumWaveguide.halfSpace₁.sWaveSpeed <
        epoxyAluminiumWaveguide.halfSpace₂.pWaveSpeed ∧
      epoxyAluminiumWaveguide.halfSpace₂.pWaveSpeed ≤
        epoxyAluminiumWaveguide.halfSpace₁.pWaveSpeed := by
  simp only [epoxyAluminiumWaveguide_halfSpace₁, epoxyAluminiumWaveguide_halfSpace₂,
    aluminiumMedium_sWaveSpeed, aluminiumMedium_pWaveSpeed]
  norm_num

/-- Asymmetric sandwiched waveguide witness with distinct energy-coercive half-spaces satisfying
the strict speed ordering `c_{l₁} > c_{l₂} > c_{t₁} > c_{t₂}`. -/
noncomputable def asymmetricWaveguideWitness : SandwichedWaveguide where
  core := epoxyMedium
  halfSpace₁ := aluminiumMedium
  halfSpace₂ := lameOfWaveSpeeds 2 4 2 (by norm_num) (by norm_num) (by norm_num)
  halfThickness := 1 / 2
  halfThickness_pos := by norm_num

@[simp, grind =] lemma asymmetricWaveguideWitness_core :
    asymmetricWaveguideWitness.core = epoxyMedium := by rfl

@[simp, grind =] lemma asymmetricWaveguideWitness_halfSpace₁ :
    asymmetricWaveguideWitness.halfSpace₁ = aluminiumMedium := by rfl

@[simp, grind =] lemma asymmetricWaveguideWitness_halfSpace₂ :
    asymmetricWaveguideWitness.halfSpace₂ =
      lameOfWaveSpeeds 2 4 2 (by norm_num) (by norm_num) (by norm_num) := by rfl

@[simp, grind =] lemma asymmetricWaveguideWitness_halfThickness :
    asymmetricWaveguideWitness.halfThickness = 1 / 2 := by rfl

/-- Energy coercivity of all three media in `asymmetricWaveguideWitness`. -/
theorem asymmetricWaveguideWitness_isEnergyCoercive :
    asymmetricWaveguideWitness.core.IsEnergyCoercive ∧
      asymmetricWaveguideWitness.halfSpace₁.IsEnergyCoercive ∧
      asymmetricWaveguideWitness.halfSpace₂.IsEnergyCoercive :=
  ⟨epoxyMedium_isEnergyCoercive, aluminiumMedium_isEnergyCoercive,
    lameOfWaveSpeeds_isEnergyCoercive 2 4 2 (by norm_num) (by norm_num) (by norm_num)⟩

/-- Strict exterior wave-speed ordering `c_{l₁} > c_{l₂} > c_{t₁} > c_{t₂}` for
`asymmetricWaveguideWitness`. -/
theorem asymmetricWaveguideWitness_speed_ordering :
    asymmetricWaveguideWitness.halfSpace₂.sWaveSpeed <
        asymmetricWaveguideWitness.halfSpace₁.sWaveSpeed ∧
      asymmetricWaveguideWitness.halfSpace₁.sWaveSpeed <
        asymmetricWaveguideWitness.halfSpace₂.pWaveSpeed ∧
      asymmetricWaveguideWitness.halfSpace₂.pWaveSpeed <
        asymmetricWaveguideWitness.halfSpace₁.pWaveSpeed := by
  simp only [asymmetricWaveguideWitness_halfSpace₁, asymmetricWaveguideWitness_halfSpace₂,
    lameOfWaveSpeeds_sWaveSpeed, lameOfWaveSpeeds_pWaveSpeed,
    aluminiumMedium_sWaveSpeed, aluminiumMedium_pWaveSpeed]
  norm_num

/-- Explicit counterexample on `aluminiumMedium` at `ω = 10 > 0` and `k_x = 1 ≠ 0`: there exist
transverse wavenumbers `(k_{y_l}, k_{y_t})` satisfying `IsDispersionWavenumbers` while violating
both printed identities `k_{y_l} = ω / c_l` and `k_{y_t} = ω / c_t` from
. -/
theorem aluminium_wavenumberDecomp_counterexample :
    ∃ kyl kyt : ℂ,
      (0 : ℝ) < 10 ∧ (1 : ℂ) ≠ 0 ∧
        IsDispersionWavenumbers aluminiumMedium 10 1 kyl kyt ∧
        kyl ≠ (10 : ℂ) / (aluminiumMedium.pWaveSpeed : ℂ) ∧
        kyt ≠ (10 : ℂ) / (aluminiumMedium.sWaveSpeed : ℂ) := by
  have hkl : aluminiumMedium.pWaveNumber 10 = 1000 / 633 := by
    rw [aluminiumMedium.pWaveNumber_eq_div, aluminiumMedium_pWaveSpeed]
    norm_num
  have hkt : aluminiumMedium.sWaveNumber 10 = 1000 / 312 := by
    rw [aluminiumMedium.sWaveNumber_eq_div, aluminiumMedium_sWaveSpeed]
    norm_num
  set kyl : ℂ := ((Real.sqrt (aluminiumMedium.pWaveNumber 10 ^ 2 - 1) : ℝ) : ℂ)
  set kyt : ℂ := ((Real.sqrt (aluminiumMedium.sWaveNumber 10 ^ 2 - 1) : ℝ) : ℂ)
  have hdisp_l : kyl ^ 2 = (aluminiumMedium.pWaveNumber 10 : ℂ) ^ 2 - (1 : ℂ) ^ 2 := by
    have hnn : 0 ≤ aluminiumMedium.pWaveNumber 10 ^ 2 - 1 := by
      rw [hkl]; norm_num
    have hsq : Real.sqrt (aluminiumMedium.pWaveNumber 10 ^ 2 - 1) ^ 2 =
        aluminiumMedium.pWaveNumber 10 ^ 2 - 1 := Real.sq_sqrt hnn
    have hc := congr_arg Complex.ofReal hsq
    simpa [kyl, Complex.ofReal_pow, Complex.ofReal_sub] using hc
  have hdisp_t : kyt ^ 2 = (aluminiumMedium.sWaveNumber 10 : ℂ) ^ 2 - (1 : ℂ) ^ 2 := by
    have hnn : 0 ≤ aluminiumMedium.sWaveNumber 10 ^ 2 - 1 := by
      rw [hkt]; norm_num
    have hsq : Real.sqrt (aluminiumMedium.sWaveNumber 10 ^ 2 - 1) ^ 2 =
        aluminiumMedium.sWaveNumber 10 ^ 2 - 1 := Real.sq_sqrt hnn
    have hc := congr_arg Complex.ofReal hsq
    simpa [kyt, Complex.ofReal_pow, Complex.ofReal_sub] using hc
  have hdisp : IsDispersionWavenumbers aluminiumMedium 10 1 kyl kyt :=
    ⟨hdisp_l, hdisp_t⟩
  refine ⟨kyl, kyt, by norm_num, one_ne_zero, hdisp, ?_, ?_⟩
  · intro hprinted
    exact one_ne_zero
      (printed_wavenumberDecomp_longitudinal_forces_kx_eq_zero
        aluminiumMedium 10 hdisp_l hprinted)
  · intro hprinted
    exact one_ne_zero
      (printed_wavenumberDecomp_transverse_forces_kx_eq_zero
        aluminiumMedium 10 hdisp_t hprinted)

end Papers.arxiv_2306_10064
