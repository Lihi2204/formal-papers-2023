module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian J. Dukes, Brian Shotwell, "A family
   of repulsive neutral conductor geometries via abstract vector spaces", arXiv:2308.11697 (v1),
   https://arxiv.org/abs/2308.11697v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_11697.PointChargeRepulsion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.Order.IntermediateValue

/-!
# Dipole Repulsion, Casimir Force Scaling, and Cubic Surface Root Classification

This module formalizes Section III.B (`subsec:dipole`) of Julian J. Dukes and Brian Shotwell,
*"A family of repulsive neutral conductor geometries via abstract vector spaces"*
(`arXiv:2308.11697v1`).

We formalize the induced surface charge density $|\sigma\rangle = Q|d\rangle$ for a point dipole at
the origin pointing in the $-\hat{z}$ direction, the surface integral and inner-product expressions
$F_z = 2\langle q | \sigma \rangle = 2\langle q | Q | d \rangle$ for the $z$-component of the force
on the dipole, the dipole repulsion theorem ($F_z > 0$ under $k_1 |d\rangle + k_2 |q\rangle =
k_3 |c\rangle$ with $k_1, k_2 > 0$ and $|d\rangle \notin \mathbb{R}|c\rangle$) directly on the
domain-restricted inverse $S^{-1} : \mathrm{Im}(S) \to F$, the derived $R^{-4}$ Casimir force
scaling under geometric dilation, the rescaled dipole surface family $\Omega_{\mathrm{dipole}}(k,R)$
(including boundedness $r \le R$ and non-constancy of $d$), the critical angle
$\theta_{\mathrm{crit}} = \arccos(1/\sqrt{3})$ and maximum angle $\theta_{\mathrm{max}}(k)$, the
complete angle-form root-count trichotomy across $[0, \theta_{\mathrm{crit}}]$,
$(\theta_{\mathrm{crit}}, \theta_{\mathrm{max}}(k))$, $\theta_{\mathrm{max}}(k)$, and
$(\theta_{\mathrm{max}}(k), \pi/2)$, the asymptotic limits
$\lim_{k \to 1^-} \theta_{\mathrm{max}}(k) = \pi/2$ and
$\lim_{k \to 0^+} \theta_{\mathrm{max}}(k) = \theta_{\mathrm{crit}}$, and the convergence of the
smaller-radius cap to the origin as $\theta \to \theta_{\mathrm{crit}}^+$.

## Main declarations

- `Papers.arxiv_2308_11697.dipoleForceIntegral`: surface integral expression for the
  $z$-component of the force on a point dipole (`Fz-dipole-integral`).
- `Papers.arxiv_2308_11697.dipoleForceZ`: inner-product expression
  $F_z = 2\langle q | Q | d \rangle$ on `validPotentials S`.
- `Papers.arxiv_2308_11697.dipoleForceZ_eq_of_constraint`:
  $F_z = -2\frac{k_1}{k_2}\langle d | Q | d \rangle$ (`constraint-dipole`).
- `Papers.arxiv_2308_11697.dipoleForceZ_pos`: strict dipole repulsion $F_z > 0$ (`subsec:dipole`).
- `Papers.arxiv_2308_11697.dipoleForceZ_scale_dependence`: derived $R^{-4}$ Casimir force scaling
  law under geometric dilation.
- `Papers.arxiv_2308_11697.dipoleSurface`: rescaled dipole-repulsive surface family in
  $\mathbb{R}^3$ (`parameterization-dipole`).
- `Papers.arxiv_2308_11697.thetaCrit` and `Papers.arxiv_2308_11697.thetaMax`: critical polar
  angle $\theta_{\mathrm{crit}} = \arccos(1/\sqrt{3})$ and $k$-dependent maximum polar angle
  $\theta_{\mathrm{max}}(k) \in (\theta_{\mathrm{crit}}, \pi/2)$.
- `Papers.arxiv_2308_11697.dipoleRadialEq_unique_of_angle_le_crit`,
  `Papers.arxiv_2308_11697.dipoleRadialEq_two_solutions_of_angle_between`,
  `Papers.arxiv_2308_11697.dipoleRadialEq_unique_of_angle_eq_max`, and
  `Papers.arxiv_2308_11697.dipoleRadialEq_no_solution_of_angle_gt_max`: angle-form root-count
  trichotomy of the dipole surface equation.
- `Papers.arxiv_2308_11697.tendsto_thetaMax_one` and
  `Papers.arxiv_2308_11697.tendsto_thetaMax_zero`: exact asymptotic limits of
  $\theta_{\mathrm{max}}(k)$ as $k \to 1^-$ and $k \to 0^+$.

## Source correspondence

- `Fz-dipole-integral` (`Conductor-Repulsion.tex:233-248`): `dipoleInducedCharge`,
  `dipoleForceIntegral`, `dipoleForceIntegral_eq_two_mul_surfaceInner`, `dipoleForceZ`,
  `dipoleForceZ_comm`.
- `constraint-dipole` (`Conductor-Repulsion.tex:249-259`):
  `inducedChargeOp_dipole_constraint_eq_zero`, `dipoleForceZ_eq_of_constraint`,
  `dipoleForceZ_eq_quadrupole_of_constraint`, `dipoleForceZ_pos`,
  `dipole_equilibrium_and_repulsion`, `dipoleForceZ_scale_dependence`.
- `parameterization-dipole` (`Conductor-Repulsion.tex:253-286`): `dipoleSurface`,
  `dipoleSurface_eq_image_smul`, `dipoleSurface_satisfies_constraint`,
  `dipoleSurface_radius_le_scale`, `unit_surfaces_eq_convex_combination_level_sets`, `thetaCrit`,
  `cos_thetaCrit`, `dipoleSurface_dipole_nonconstant`, `dipoleRadialEq_unique_of_cos_ge`,
  `dipoleRadialEq_two_solutions_of_peak_gt_one`, `dipoleRadialEq_no_solution_of_peak_lt_one`,
  `existsUnique_cosThetaMax`, `cosThetaMax`, `thetaMax`, `dipoleRadialEq_unique_of_angle_le_crit`,
  `dipoleRadialEq_two_solutions_of_angle_between`, `dipoleRadialEq_unique_of_angle_eq_max`,
  `dipoleRadialEq_no_solution_of_angle_gt_max`, `tendsto_thetaMax_one`, `tendsto_thetaMax_zero`,
  `tendsto_dipolePeakArg_inv_crit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_11697

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

/-! ### Section III.B: Dipole Induced Charge, Force Integral, and Repulsion Theorem -/

/-- Surface integral expression for the $z$-component of the force on a unit dipole at the origin
pointing in the $-\hat{z}$ direction:
$F_z = \int_{\vec{r} \in \Omega} \frac{3\cos^2\theta - 1}{r^3} \sigma(\vec{r})\,dA$
(`Fz-dipole-integral`). -/
noncomputable def dipoleForceIntegral (μ : Measure Vec3) (Ω : Set Vec3)
    (σ : Vec3 → ℝ) : ℝ :=
  ∫ r in Ω, ((3 * cosTheta r ^ 2 - 1) / radius r ^ 3) * σ r ∂μ

lemma dipoleForceIntegral_def (μ : Measure Vec3) (Ω : Set Vec3) (σ : Vec3 → ℝ) :
    dipoleForceIntegral μ Ω σ =
      ∫ r in Ω, ((3 * cosTheta r ^ 2 - 1) / radius r ^ 3) * σ r ∂μ := by rfl

/-- The dipole force surface integral equals $2\langle q | \sigma \rangle$ where
$q(\vec{r}) = \frac{3\cos^2\theta - 1}{2r^3}$ is `quadrupolePotential`
(`Conductor-Repulsion.tex:245-246`). -/
theorem dipoleForceIntegral_eq_two_mul_surfaceInner (μ : Measure Vec3) (Ω : Set Vec3)
    (σ : Vec3 → ℝ) :
    dipoleForceIntegral μ Ω σ = 2 * surfaceInner μ Ω quadrupolePotential σ := by
  rw [dipoleForceIntegral, surfaceInner_def, ← integral_const_mul]
  congr 1
  ext r
  rw [quadrupolePotential_def]
  ring

section DipoleOperatorTheory

variable {F F₀ : Type*}
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable [NormedAddCommGroup F₀] [InnerProductSpace ℝ F₀]

/-- Induced surface charge distribution $|\sigma\rangle = Q|d\rangle$ on an isolated neutral
conductor due to a unit point dipole at the origin (`Conductor-Repulsion.tex:235`). -/
noncomputable def dipoleInducedCharge (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c d : validPotentials S) : F :=
  inducedChargeOp S hS c d

@[simp]
lemma dipoleInducedCharge_apply (S : F →ₗ[ℝ] F) (hS : IsPosDef S) (c d : validPotentials S) :
    dipoleInducedCharge S hS c d = inducedChargeOp S hS c d := by rfl

/-- The $z$-component of the force $F_z = 2\langle q | Q | d \rangle$ on a unit point dipole at the
origin (`Conductor-Repulsion.tex:246`). -/
noncomputable def dipoleForceZ (S : F →ₗ[ℝ] F) (hS : IsPosDef S)
    (c d q : validPotentials S) : ℝ :=
  2 * ⟪(q : F), inducedChargeOp S hS c d⟫

lemma dipoleForceZ_def (S : F →ₗ[ℝ] F) (hS : IsPosDef S) (c d q : validPotentials S) :
    dipoleForceZ S hS c d q = 2 * ⟪(q : F), inducedChargeOp S hS c d⟫ := by rfl

/-- By self-adjointness of $Q$, $F_z = 2\langle q | Q | d \rangle = 2\langle d | Q | q \rangle$. -/
theorem dipoleForceZ_comm {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    (c d q : validPotentials S) :
    dipoleForceZ S hS c d q = 2 * ⟪(d : F), inducedChargeOp S hS c q⟫ := by
  rw [dipoleForceZ, inner_inducedChargeOp_comm hSymm hS]

/-- Under the dipole-quadrupole surface constraint $k_1 |d\rangle + k_2 |q\rangle = k_3 |c\rangle$
(`constraint-dipole`), $Q(k_1 d + k_2 q) = 0$. -/
theorem inducedChargeOp_dipole_constraint_eq_zero {S : F →ₗ[ℝ] F} (hSymm : S.IsSymmetric)
    (hS : IsPosDef S) {c d q : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ}
    (h_constr : k₁ • d + k₂ • q = k₃ • c) :
    inducedChargeOp S hS c (k₁ • d + k₂ • q) = 0 :=
  inducedChargeOp_constraint_eq_zero hSymm hS hc h_constr

/-- Under $k_1 |d\rangle + k_2 |q\rangle = k_3 |c\rangle$ with $k_2 \neq 0$, the dipole force is
$F_z = -2\frac{k_1}{k_2}\langle d | Q | d \rangle$ (`Conductor-Repulsion.tex:249-253`). -/
theorem dipoleForceZ_eq_of_constraint {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c d q : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ} (hk₂ : k₂ ≠ 0)
    (h_constr : k₁ • d + k₂ • q = k₃ • c) :
    dipoleForceZ S hS c d q = -2 * (k₁ / k₂) * ⟪(d : F), inducedChargeOp S hS c d⟫ := by
  have h := pointChargeForceZ_eq_of_constraint hSymm hS hc hk₂ h_constr
  rw [pointChargeForceZ_def] at h
  rw [dipoleForceZ, h]
  ring

/-- Dual expression: under $k_1 |d\rangle + k_2 |q\rangle = k_3 |c\rangle$ with $k_1 \neq 0$,
$F_z = -2\frac{k_2}{k_1}\langle q | Q | q \rangle$. -/
theorem dipoleForceZ_eq_quadrupole_of_constraint {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c d q : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ} (hk₁ : k₁ ≠ 0)
    (h_constr : k₁ • d + k₂ • q = k₃ • c) :
    dipoleForceZ S hS c d q = -2 * (k₂ / k₁) * ⟪(q : F), inducedChargeOp S hS c q⟫ := by
  have h := pointChargeForceZ_eq_dipole_of_constraint hSymm hS hc hk₁ h_constr
  rw [pointChargeForceZ_def] at h
  rw [dipoleForceZ, h]
  ring

/-- Main Dipole Repulsion Theorem (`Conductor-Repulsion.tex:249-253`): if there exist positive
constants $k_1, k_2 > 0$ such that $k_1 |d\rangle + k_2 |q\rangle = k_3 |c\rangle$ in
`validPotentials S` with $c \neq 0$ and $|d\rangle$ not a scalar multiple of $|c\rangle$, then
$F_z = 2\langle q | Q | d \rangle > 0$ (the neutral isolated conductor repels the point dipole). -/
theorem dipoleForceZ_pos {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c d q : validPotentials S} (hc : c ≠ 0) {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h_constr : k₁ • d + k₂ • q = k₃ • c)
    (hd_nonconst : ∀ α : ℝ, d ≠ α • c) :
    0 < dipoleForceZ S hS c d q := by
  have hpos := pointChargeForceZ_pos hSymm hS hc hk₁ hk₂ h_constr hd_nonconst
  rw [pointChargeForceZ_def] at hpos
  rw [dipoleForceZ]
  linarith

/-- End-to-end dipole equilibrium and repulsion on `validPotentials S`
(`app:Invertibility`, `subsec:dipole`): the induced charge density $\sigma = Q d \in F$ is
charge-neutral, satisfies $S \sigma + d = \kappa c$, uniquely minimizes electrostatic potential
energy among neutral charge distributions, and exerts a strictly positive repulsive dipole force
$F_z = 2\langle q, \sigma \rangle > 0$. -/
theorem dipole_equilibrium_and_repulsion {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS : IsPosDef S)
    {c d q : validPotentials S} (hc : c ≠ 0)
    {k₁ k₂ k₃ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    (h_constr : k₁ • d + k₂ • q = k₃ • c)
    (hd_nonconst : ∀ α : ℝ, d ≠ α • c) :
    let σ := dipoleInducedCharge S hS c d
    ⟪(c : F), σ⟫ = 0 ∧
      (∃ κ : ℝ, S σ + (d : F) = κ • (c : F)) ∧
      (∀ τ : F, ⟪(c : F), τ⟫ = 0 → conductorEnergy S (d : F) σ ≤ conductorEnergy S (d : F) τ) ∧
      0 < 2 * ⟪(q : F), σ⟫ := by
  rcases pointCharge_equilibrium_and_repulsion hSymm hS hc hk₁ hk₂ h_constr hd_nonconst with
    ⟨h1, h2, h3, h4⟩
  dsimp only
  rw [dipoleInducedCharge_apply]
  exact ⟨h1, h2, h3, by linarith⟩

/-- Derived Casimir / dipole $R^{-4}$ force scale dependence (`Conductor-Repulsion.tex:258`):
under geometric dilation $\Phi : F_0 \simeq_{\mathbb{R}} F$ ($dA_\Omega = R^2 dA_{\Omega_0}$,
$S = R S_0$, $c = c_0$, $d = R^{-2} d_0$, $q = R^{-3} q_0$) on the dipole surface family
$k |d_0\rangle + (1 - k) |q_0\rangle = |c_0\rangle$, the dipole force scales as $R^{-4}$:
$$F_z = -2 R^{-4} \frac{k}{1 - k} \langle d_0 | Q_0 | d_0 \rangle_0 =
-2 R^{-4} \frac{1 - k}{k} \langle q_0 | Q_0 | q_0 \rangle_0.$$ -/
theorem dipoleForceZ_scale_dependence {S₀ : F₀ →ₗ[ℝ] F₀} {S : F →ₗ[ℝ] F}
    (hSymm : S.IsSymmetric) (hS₀ : IsPosDef S₀) (hS : IsPosDef S)
    (Φ : F₀ ≃ₗ[ℝ] F) {R k : ℝ} (hR : 0 < R) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hΦ_inner : ∀ x y : F₀, ⟪Φ x, Φ y⟫ = R ^ 2 * ⟪x, y⟫)
    (hΦ_S : ∀ σ : F₀, S (Φ σ) = R • Φ (S₀ σ))
    {c₀ d₀ q₀ : validPotentials S₀} (hc₀ : c₀ ≠ 0)
    {c d q : validPotentials S}
    (hc : (c : F) = Φ (c₀ : F₀))
    (hd : (d : F) = (R ^ 2)⁻¹ • Φ (d₀ : F₀))
    (hq : (q : F) = (R ^ 3)⁻¹ • Φ (q₀ : F₀))
    (h_constr₀ : k • d₀ + (1 - k) • q₀ = c₀) :
    dipoleForceZ S hS c d q =
        -2 * (R ^ 4)⁻¹ * (k / (1 - k)) * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ ∧
      dipoleForceZ S hS c d q =
        -2 * (R ^ 4)⁻¹ * ((1 - k) / k) * ⟪(q₀ : F₀), inducedChargeOp S₀ hS₀ c₀ q₀⟫ := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  have hk_ne : k ≠ 0 := ne_of_gt hk₀
  have h1k_ne : 1 - k ≠ 0 := ne_of_gt (sub_pos.2 hk₁)
  have hc_ne : c ≠ 0 := by
    intro h0
    apply hc₀
    apply Subtype.ext
    apply Φ.injective
    rw [Submodule.coe_zero, map_zero, ← hc, h0, Submodule.coe_zero]
  have h_constr : (k * R ^ 2) • d + ((1 - k) * R ^ 3) • q = (1 : ℝ) • c := by
    apply Subtype.ext
    simp only [Submodule.coe_add, Submodule.coe_smul, one_smul, hd, hq, hc, smul_smul]
    have h1 : k * R ^ 2 * (R ^ 2)⁻¹ = k := by field_simp
    have h2 : (1 - k) * R ^ 3 * (R ^ 3)⁻¹ = 1 - k := by field_simp
    rw [h1, h2, ← map_smul, ← map_smul, ← map_add]
    exact congrArg Φ (congrArg Subtype.val h_constr₀)
  have hk₁_ne : k * R ^ 2 ≠ 0 := mul_ne_zero hk_ne (pow_ne_zero 2 hR_ne)
  have hk₂_ne : (1 - k) * R ^ 3 ≠ 0 := mul_ne_zero h1k_ne (pow_ne_zero 3 hR_ne)
  have hF₁ := dipoleForceZ_eq_of_constraint hSymm hS hc_ne hk₂_ne h_constr
  have hF₂ := dipoleForceZ_eq_quadrupole_of_constraint hSymm hS hc_ne hk₁_ne h_constr
  have hd_scale : ⟪(d : F), inducedChargeOp S hS c d⟫ =
      (R ^ 3)⁻¹ * ⟪(d₀ : F₀), inducedChargeOp S₀ hS₀ c₀ d₀⟫ := by
    rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hd hd]
    field_simp
  have hq_scale : ⟪(q : F), inducedChargeOp S hS c q⟫ =
      (R ^ 5)⁻¹ * ⟪(q₀ : F₀), inducedChargeOp S₀ hS₀ c₀ q₀⟫ := by
    rw [inner_inducedChargeOp_dilate hS₀ hS Φ hR hΦ_inner hΦ_S hc hq hq]
    field_simp
  rw [hd_scale] at hF₁
  rw [hq_scale] at hF₂
  constructor
  · rw [hF₁]
    field_simp
  · rw [hF₂]
    field_simp

end DipoleOperatorTheory

/-! ### Section III.B: Dipole Surface Parameterization and Cubic Root Trichotomy -/

/-- Rescaled dipole-repulsive surface family $\Omega_{\mathrm{dipole}}(k, R) \subset \mathbb{R}^3$
below the $xy$-plane ($z < 0$) defined by
$k\left(\frac{R}{r}\right)^2 \cos\theta + (1 - k)\left(\frac{R}{r}\right)^3
\frac{3\cos^2\theta - 1}{2} = 1$ (`parameterization-dipole`). -/
def dipoleSurface (k R : ℝ) : Set Vec3 :=
  {r : Vec3 | zCoord r < 0 ∧
    k * (R / radius r) ^ 2 * cosTheta r +
      (1 - k) * (R / radius r) ^ 3 * ((3 * cosTheta r ^ 2 - 1) / 2) = 1}

@[simp]
lemma mem_dipoleSurface_iff (k R : ℝ) (r : Vec3) :
    r ∈ dipoleSurface k R ↔
      zCoord r < 0 ∧
        k * (R / radius r) ^ 2 * cosTheta r +
          (1 - k) * (R / radius r) ^ 3 * ((3 * cosTheta r ^ 2 - 1) / 2) = 1 :=
  Iff.rfl

/-- For every $R > 0$, `dipoleSurface k R` is the $R$-dilation of the unit dipole surface
`dipoleSurface k 1`. -/
theorem dipoleSurface_eq_image_smul (k : ℝ) {R : ℝ} (hR : 0 < R) :
    dipoleSurface k R = (fun u : Vec3 ↦ R • u) '' dipoleSurface k 1 := by
  have hR_ne : R ≠ 0 := ne_of_gt hR
  ext r
  constructor
  · intro hr
    refine ⟨R⁻¹ • r, ?_, smul_inv_smul₀ hR_ne r⟩
    rcases hr with ⟨hz, hEq⟩
    refine ⟨?_, ?_⟩
    · rw [zCoord_apply, PiLp.smul_apply, smul_eq_mul, ← zCoord_apply]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hR) hz
    · rw [radius_smul_of_nonneg (le_of_lt (inv_pos.2 hR)), cosTheta_smul_of_pos (inv_pos.2 hR)]
      have hdiv : 1 / (R⁻¹ * radius r) = R / radius r := by field_simp
      rw [hdiv]
      exact hEq
  · rintro ⟨u, ⟨hz, hEq⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [zCoord_apply, PiLp.smul_apply, smul_eq_mul, ← zCoord_apply]
      exact mul_neg_of_pos_of_neg hR hz
    · rw [radius_smul_of_nonneg (le_of_lt hR), cosTheta_smul_of_pos hR]
      have hdiv : R / (R * radius u) = 1 / radius u := by field_simp
      rw [hdiv]
      exact hEq

/-- Every point $\vec{r} \in \Omega_{\mathrm{dipole}}(k, R)$ satisfies the linear potential
constraint $(k R^2) d(\vec{r}) + ((1 - k) R^3) q(\vec{r}) = c(\vec{r})$
(`constraint-dipole`, `parameterization-dipole`). -/
theorem dipoleSurface_satisfies_constraint (k R : ℝ) {r : Vec3}
    (hr : r ∈ dipoleSurface k R) :
    (k * R ^ 2) * dipolePotential r + ((1 - k) * R ^ 3) * quadrupolePotential r =
      constPotential r := by
  rcases hr with ⟨_, hEq⟩
  simp only [dipolePotential_def, quadrupolePotential_def, constPotential_apply]
  linarith [show (k * R ^ 2) * (cosTheta r / radius r ^ 2) +
      ((1 - k) * R ^ 3) * ((3 * cosTheta r ^ 2 - 1) / (2 * radius r ^ 3)) =
    k * (R / radius r) ^ 2 * cosTheta r +
      (1 - k) * (R / radius r) ^ 3 * ((3 * cosTheta r ^ 2 - 1) / 2) by ring]

/-- Figure 4 caption (`Conductor-Repulsion.tex:283-286`): on the unit dimensionless scale $R = 1$,
`pointChargeSurface k 1` is the level set $k m(\vec{u}) + (1 - k) d(\vec{u}) = 1$ below the
$xy$-plane, and `dipoleSurface k 1` is the level set $k d(\vec{u}) + (1 - k) q(\vec{u}) = 1$ below
the $xy$-plane. -/
theorem unit_surfaces_eq_convex_combination_level_sets (k : ℝ) (u : Vec3) :
    (u ∈ pointChargeSurface k 1 ↔
      zCoord u < 0 ∧ k * monopolePotential u + (1 - k) * dipolePotential u = 1) ∧
    (u ∈ dipoleSurface k 1 ↔
      zCoord u < 0 ∧ k * dipolePotential u + (1 - k) * quadrupolePotential u = 1) := by
  simp only [mem_pointChargeSurface_iff, mem_dipoleSurface_iff, monopolePotential_def,
    dipolePotential_def, quadrupolePotential_def]
  have h1 : k * (1 / radius u) + (1 - k) * (1 / radius u) ^ 2 * cosTheta u =
      k * (1 / radius u) + (1 - k) * (cosTheta u / radius u ^ 2) := by ring
  have h2 : k * (1 / radius u) ^ 2 * cosTheta u +
      (1 - k) * (1 / radius u) ^ 3 * ((3 * cosTheta u ^ 2 - 1) / 2) =
      k * (cosTheta u / radius u ^ 2) +
      (1 - k) * ((3 * cosTheta u ^ 2 - 1) / (2 * radius u ^ 3)) := by ring
  rw [h1, h2]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- The critical polar cosine $c\theta_{\mathrm{crit}} = 1 / \sqrt{3}$ where
$3\cos^2\theta - 1 = 0$ (`Conductor-Repulsion.tex:278`). -/
noncomputable def cosThetaCrit : ℝ :=
  1 / Real.sqrt 3

/-- The critical polar angle $\theta_{\mathrm{crit}} = \arccos(1 / \sqrt{3})$ separating the
single-solution regime $\theta \in [0, \theta_{\mathrm{crit}}]$ from the double/zero-solution
regime (`Conductor-Repulsion.tex:278`). -/
noncomputable def thetaCrit : ℝ :=
  Real.arccos cosThetaCrit

lemma cosThetaCrit_pos : 0 < cosThetaCrit := by
  rw [cosThetaCrit]
  positivity

lemma cosThetaCrit_sq : cosThetaCrit ^ 2 = 1 / 3 := by
  rw [cosThetaCrit, div_pow, one_pow, Real.sq_sqrt (by norm_num)]

lemma cosThetaCrit_lt_one : cosThetaCrit < 1 := by
  rw [cosThetaCrit, div_lt_one (Real.sqrt_pos.2 (by norm_num))]
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- $\cos(\theta_{\mathrm{crit}}) = 1 / \sqrt{3}$ (`Conductor-Repulsion.tex:278`). -/
theorem cos_thetaCrit : Real.cos thetaCrit = 1 / Real.sqrt 3 := by
  rw [thetaCrit, Real.cos_arccos]
  · rfl
  · linarith [cosThetaCrit_pos]
  · exact le_of_lt cosThetaCrit_lt_one

/-- $0 < \theta_{\mathrm{crit}} < \pi / 2$. -/
theorem thetaCrit_mem_Ioo : 0 < thetaCrit ∧ thetaCrit < Real.pi / 2 := by
  constructor
  · rw [thetaCrit]
    exact Real.arccos_pos.2 cosThetaCrit_lt_one
  · rw [thetaCrit]
    exact Real.arccos_lt_pi_div_two.2 cosThetaCrit_pos

/-- For $c\theta > 0$, the quadrupole angular factor $\frac{3 c\theta^2 - 1}{2}$ vanishes if and
only if $c\theta = 1 / \sqrt{3}$, is positive for $c\theta > 1/\sqrt{3}$, and is negative for
$c\theta < 1/\sqrt{3}$. -/
theorem quadrupole_angular_sign {cθ : ℝ} (hcθ : 0 < cθ) :
    ((3 * cθ ^ 2 - 1) / 2 = 0 ↔ cθ = cosThetaCrit) ∧
      (0 < (3 * cθ ^ 2 - 1) / 2 ↔ cosThetaCrit < cθ) ∧
      ((3 * cθ ^ 2 - 1) / 2 < 0 ↔ cθ < cosThetaCrit) := by
  have hcrit_pos : 0 < cosThetaCrit := cosThetaCrit_pos
  have hsq : cosThetaCrit ^ 2 = 1 / 3 := cosThetaCrit_sq
  have h_diff : (3 * cθ ^ 2 - 1) / 2 = (3 / 2) * (cθ - cosThetaCrit) * (cθ + cosThetaCrit) := by
    calc
      (3 * cθ ^ 2 - 1) / 2 = (3 / 2) * (cθ ^ 2 - 1 / 3) := by ring
      _ = (3 / 2) * (cθ ^ 2 - cosThetaCrit ^ 2) := by rw [hsq]
      _ = (3 / 2) * (cθ - cosThetaCrit) * (cθ + cosThetaCrit) := by ring
  have hsum_pos : 0 < cθ + cosThetaCrit := add_pos hcθ hcrit_pos
  rw [h_diff]
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h0
      have h1 : cθ - cosThetaCrit = 0 := by nlinarith
      linarith
    · rintro rfl
      ring
  · constructor <;> intro h <;> nlinarith
  · constructor <;> intro h <;> nlinarith

/-- For every $k \in \mathbb{R}$ and $R > 0$, the apex $(0, 0, -R)$ lies on `dipoleSurface k R`. -/
theorem pointChargeApex_mem_dipoleSurface (k : ℝ) {R : ℝ} (hR : 0 < R) :
    pointChargeApex R ∈ dipoleSurface k R := by
  refine ⟨?_, ?_⟩
  · rw [zCoord_pointChargeApex, neg_lt_zero]
    exact hR
  · rw [radius_pointChargeApex hR, cosTheta_pointChargeApex hR, div_self (ne_of_gt hR)]
    ring

/-- Boundedness and unique maximum distance of `dipoleSurface k R`: for $k \in (0, 1)$ and $R > 0$,
every point $\vec{r} \in \Omega_{\mathrm{dipole}}(k, R)$ lies within distance $R$ of the origin,
with $r = R$ if and only if $\vec{r} = (0, 0, -R)$. -/
theorem dipoleSurface_radius_le_scale {k R : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) {r : Vec3} (hr : r ∈ dipoleSurface k R) :
    radius r ≤ R ∧ (radius r = R ↔ r = pointChargeApex R) := by
  rcases hr with ⟨hz, hEq⟩
  have hr_pos : 0 < radius r := radius_pos_of_zCoord_neg hz
  have hcθ_pos : 0 < cosTheta r := cosTheta_pos_of_z_neg hz
  have hcθ_le : cosTheta r ≤ 1 := cosTheta_le_one r
  have hq_le : (3 * cosTheta r ^ 2 - 1) / 2 ≤ 1 := by nlinarith
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have hrad_le : radius r ≤ R := by
    by_contra hgt
    push Not at hgt
    have hw_lt : R / radius r < 1 := (div_lt_one hr_pos).2 hgt
    have hw_pos : 0 < R / radius r := div_pos hR hr_pos
    have hw2_lt : (R / radius r) ^ 2 < 1 := by nlinarith
    have hw3_lt : (R / radius r) ^ 3 < 1 := by nlinarith
    have hprod_lt : (R / radius r) ^ 2 * cosTheta r < 1 := by nlinarith
    have hterm1 : k * (R / radius r) ^ 2 * cosTheta r < k := by nlinarith
    have hterm2 : (1 - k) * (R / radius r) ^ 3 * ((3 * cosTheta r ^ 2 - 1) / 2) ≤ 1 - k := by
      have : (R / radius r) ^ 3 * ((3 * cosTheta r ^ 2 - 1) / 2) ≤ (R / radius r) ^ 3 * 1 :=
        mul_le_mul_of_nonneg_left hq_le (pow_nonneg (le_of_lt hw_pos) 3)
      nlinarith
    linarith
  refine ⟨hrad_le, ?_⟩
  constructor
  · intro hR_eq
    rw [hR_eq, div_self (ne_of_gt hR)] at hEq
    have hc1 : cosTheta r = 1 := by nlinarith
    have hz_eq : zCoord r = -R := by
      rw [cosTheta_def, hR_eq, div_eq_one_iff_eq (ne_of_gt hR)] at hc1
      linarith
    have hxy : xCoord r ^ 2 + yCoord r ^ 2 = 0 := by
      have hsq := radius_sq_eq_coords r
      rw [hR_eq, hz_eq] at hsq
      nlinarith
    have hx0 : xCoord r = 0 := by nlinarith [sq_nonneg (xCoord r), sq_nonneg (yCoord r)]
    have hy0 : yCoord r = 0 := by nlinarith [sq_nonneg (xCoord r), sq_nonneg (yCoord r)]
    ext i
    fin_cases i
    · change r 0 = (pointChargeApex R) 0
      rw [← xCoord_apply, ← xCoord_apply, hx0, xCoord_pointChargeApex]
    · change r 1 = (pointChargeApex R) 1
      rw [← yCoord_apply, ← yCoord_apply, hy0, yCoord_pointChargeApex]
    · change r 2 = (pointChargeApex R) 2
      rw [← zCoord_apply, ← zCoord_apply, hz_eq, zCoord_pointChargeApex]
  · rintro rfl
    exact radius_pointChargeApex hR

/-- Explicit point on `dipoleSurface k R` at the critical angle $\cos\theta = 1/\sqrt{3}$, where
the cubic term vanishes and $r = R \sqrt{k / \sqrt{3}}$. -/
noncomputable def dipoleCritPoint (k R : ℝ) : Vec3 :=
  let r := R * Real.sqrt (k * cosThetaCrit)
  vec3Mk (r * Real.sqrt (1 - cosThetaCrit ^ 2)) 0 (-r * cosThetaCrit)

/-- For $k > 0$ and $R > 0$, `dipoleCritPoint k R` belongs to `dipoleSurface k R` and has
`dipolePotential (dipoleCritPoint k R) = 1 / (k * R ^ 2)`. -/
theorem dipoleCritPoint_mem_dipoleSurface {k R : ℝ} (hk : 0 < k) (hR : 0 < R) :
    dipoleCritPoint k R ∈ dipoleSurface k R ∧
      dipolePotential (dipoleCritPoint k R) = 1 / (k * R ^ 2) := by
  have hcrit_pos : 0 < cosThetaCrit := cosThetaCrit_pos
  have hcrit_sq : cosThetaCrit ^ 2 = 1 / 3 := cosThetaCrit_sq
  set r := R * Real.sqrt (k * cosThetaCrit)
  have hkc_pos : 0 < k * cosThetaCrit := mul_pos hk hcrit_pos
  have hr_pos : 0 < r := mul_pos hR (Real.sqrt_pos.2 hkc_pos)
  have hr_sq : r ^ 2 = R ^ 2 * (k * cosThetaCrit) := by
    dsimp [r]
    rw [mul_pow, Real.sq_sqrt (le_of_lt hkc_pos)]
  have h1c : 0 ≤ 1 - cosThetaCrit ^ 2 := by linarith
  have hrad : radius (dipoleCritPoint k R) = r := by
    rw [dipoleCritPoint, radius_vec3Mk]
    have hsq :
        (r * Real.sqrt (1 - cosThetaCrit ^ 2)) ^ 2 + 0 ^ 2 + (-r * cosThetaCrit) ^ 2 = r ^ 2 := by
      calc
        (r * Real.sqrt (1 - cosThetaCrit ^ 2)) ^ 2 + 0 ^ 2 + (-r * cosThetaCrit) ^ 2
          = r ^ 2 * (Real.sqrt (1 - cosThetaCrit ^ 2) ^ 2 + cosThetaCrit ^ 2) := by ring
        _ = r ^ 2 * (1 - cosThetaCrit ^ 2 + cosThetaCrit ^ 2) := by rw [Real.sq_sqrt h1c]
        _ = r ^ 2 := by ring
    rw [hsq, Real.sqrt_sq (le_of_lt hr_pos)]
  have hcos : cosTheta (dipoleCritPoint k R) = cosThetaCrit := by
    rw [cosTheta_def, hrad, dipoleCritPoint, zCoord_vec3Mk]
    have hr_ne : r ≠ 0 := ne_of_gt hr_pos
    field_simp
    rfl
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [dipoleCritPoint, zCoord_vec3Mk]
    nlinarith
  · rw [hrad, hcos, div_pow, hr_sq, hcrit_sq]
    have hR_ne : R ≠ 0 := ne_of_gt hR
    have hk_ne : k ≠ 0 := ne_of_gt hk
    have hc_ne : cosThetaCrit ≠ 0 := ne_of_gt hcrit_pos
    field_simp
    ring
  · rw [dipolePotential_def, hrad, hcos, hr_sq]
    have hc_ne : cosThetaCrit ≠ 0 := ne_of_gt hcrit_pos
    field_simp

/-- Non-constancy of the dipole potential on `dipoleSurface k R` for $k \in (0, 1)$ and $R > 0$:
the dipole potential takes distinct values at the apex $(0, 0, -R)$ and at the critical-angle point
`dipoleCritPoint k R`, so $d$ is not a scalar multiple of $c$ on `dipoleSurface k R`. -/
theorem dipoleSurface_dipole_nonconstant {k R : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hR : 0 < R) :
    ∃ r₁ ∈ dipoleSurface k R, ∃ r₂ ∈ dipoleSurface k R,
      dipolePotential r₁ ≠ dipolePotential r₂ := by
  refine ⟨pointChargeApex R, pointChargeApex_mem_dipoleSurface k hR,
    dipoleCritPoint k R, (dipoleCritPoint_mem_dipoleSurface hk₀ hR).1, ?_⟩
  have hd₁ : dipolePotential (pointChargeApex R) = 1 / R ^ 2 := by
    rw [dipolePotential_def, radius_pointChargeApex hR, cosTheta_pointChargeApex hR]
  have hd₂ : dipolePotential (dipoleCritPoint k R) = 1 / (k * R ^ 2) :=
    (dipoleCritPoint_mem_dipoleSurface hk₀ hR).2
  rw [hd₁, hd₂]
  intro hEq
  have hR2_pos : 0 < R ^ 2 := sq_pos_of_pos hR
  have hkR2_eq : R ^ 2 = k * R ^ 2 := by
    rw [one_div, one_div, inv_inj] at hEq
    exact hEq
  nlinarith

/-- The cubic polynomial $f(w) = k c\theta w^2 + (1 - k)\frac{3 c\theta^2 - 1}{2} w^3$ in the
inverse dimensionless radius $w = R / r = 1 / u$, whose level equation $f(w) = 1$ parameterizes
the dipole-repulsive surface (`parameterization-dipole`). -/
noncomputable def dipoleCubicPoly (k cθ w : ℝ) : ℝ :=
  k * cθ * w ^ 2 + (1 - k) * ((3 * cθ ^ 2 - 1) / 2) * w ^ 3

/-- The dimensionless radial equation for $u = r / R > 0$ (`parameterization-dipole`):
$k u^{-2} \cos\theta + (1 - k) u^{-3} \frac{3\cos^2\theta - 1}{2} = 1$. -/
def dipoleRadialEq (k cθ u : ℝ) : Prop :=
  dipoleCubicPoly k cθ u⁻¹ = 1

lemma dipoleRadialEq_iff (k cθ u : ℝ) :
    dipoleRadialEq k cθ u ↔
      k * u⁻¹ ^ 2 * cθ + (1 - k) * u⁻¹ ^ 3 * ((3 * cθ ^ 2 - 1) / 2) = 1 := by
  simp only [dipoleRadialEq, dipoleCubicPoly]
  have h : k * cθ * u⁻¹ ^ 2 + (1 - k) * ((3 * cθ ^ 2 - 1) / 2) * u⁻¹ ^ 3 =
      k * u⁻¹ ^ 2 * cθ + (1 - k) * u⁻¹ ^ 3 * ((3 * cθ ^ 2 - 1) / 2) := by ring
  rw [h]

/-- Regime 1 (`Conductor-Repulsion.tex:278`): for $k \in (0, 1)$ and $\cos\theta \ge 1/\sqrt{3}$
($\theta \in [0, \theta_{\mathrm{crit}}]$), the dipole radial equation has a **unique** positive
solution $u = r / R > 0$. -/
theorem dipoleRadialEq_unique_of_cos_ge {k cθ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hcθ : cosThetaCrit ≤ cθ) :
    ∃! u : ℝ, 0 < u ∧ dipoleRadialEq k cθ u := by
  set a := k * cθ
  set b := (1 - k) * ((3 * cθ ^ 2 - 1) / 2)
  have h_poly : ∀ w : ℝ, dipoleCubicPoly k cθ w = a * w ^ 2 + b * w ^ 3 := fun _ ↦ rfl
  have hcθ_pos : 0 < cθ := lt_of_lt_of_le cosThetaCrit_pos hcθ
  have ha_pos : 0 < a := mul_pos hk₀ hcθ_pos
  have hb_nonneg : 0 ≤ b := by
    have h1k : 0 ≤ 1 - k := le_of_lt (sub_pos.2 hk₁)
    have h3 : 0 ≤ (3 * cθ ^ 2 - 1) / 2 := by
      have hsq : cosThetaCrit ^ 2 ≤ cθ ^ 2 :=
        pow_le_pow_left₀ (le_of_lt cosThetaCrit_pos) hcθ 2
      rw [cosThetaCrit_sq] at hsq
      linarith
    exact mul_nonneg h1k h3
  have h_strictMono : StrictMonoOn (dipoleCubicPoly k cθ) (Ici 0) := by
    intro w₁ hw₁ w₂ hw₂ hlt
    change 0 ≤ w₁ at hw₁
    change 0 ≤ w₂ at hw₂
    have hw₂_pos : 0 < w₂ := lt_of_le_of_lt hw₁ hlt
    have hsq_lt : w₁ ^ 2 < w₂ ^ 2 :=
      sq_lt_sq.2 (by rw [abs_of_nonneg hw₁, abs_of_pos hw₂_pos]; exact hlt)
    have hcube_le : w₁ ^ 3 ≤ w₂ ^ 3 := pow_le_pow_left₀ hw₁ (le_of_lt hlt) 3
    rw [h_poly w₁, h_poly w₂]
    have ha_lt : a * w₁ ^ 2 < a * w₂ ^ 2 := mul_lt_mul_of_pos_left hsq_lt ha_pos
    have hb_le : b * w₁ ^ 3 ≤ b * w₂ ^ 3 := mul_le_mul_of_nonneg_left hcube_le hb_nonneg
    linarith
  set W := max 1 (1 / a)
  have hW_pos : 0 < W := lt_max_of_lt_left zero_lt_one
  have hf0 : dipoleCubicPoly k cθ 0 = 0 := by simp [dipoleCubicPoly]
  have hfW : 1 ≤ dipoleCubicPoly k cθ W := by
    have hW1 : 1 ≤ W := le_max_left 1 (1 / a)
    have hWa : 1 / a ≤ W := le_max_right 1 (1 / a)
    have hW_sq : W ≤ W ^ 2 := by nlinarith
    have haW : 1 ≤ a * W := by
      have := (div_le_iff₀ ha_pos).1 hWa
      linarith
    have haW2 : 1 ≤ a * W ^ 2 := by
      have : a * W ≤ a * W ^ 2 := mul_le_mul_of_nonneg_left hW_sq (le_of_lt ha_pos)
      linarith
    have hbW3 : 0 ≤ b * W ^ 3 := mul_nonneg hb_nonneg (pow_nonneg (le_of_lt hW_pos) 3)
    rw [h_poly W]
    linarith
  have hcont : ContinuousOn (dipoleCubicPoly k cθ) (Icc 0 W) := by
    unfold dipoleCubicPoly
    fun_prop
  have h1_mem : (1 : ℝ) ∈ Icc (dipoleCubicPoly k cθ 0) (dipoleCubicPoly k cθ W) := by
    rw [hf0]
    exact ⟨zero_le_one, hfW⟩
  have hivt := intermediate_value_Icc (le_of_lt hW_pos) hcont h1_mem
  rcases hivt with ⟨w₀, hw₀_mem, hw₀_eq⟩
  have hw₀_pos : 0 < w₀ := by
    rcases eq_or_lt_of_le hw₀_mem.1 with rfl | hpos
    · rw [hf0] at hw₀_eq
      norm_num at hw₀_eq
    · exact hpos
  refine ⟨w₀⁻¹, ⟨inv_pos.2 hw₀_pos, ?_⟩, ?_⟩
  · simp [dipoleRadialEq, hw₀_eq]
  · rintro u ⟨hu_pos, hu_eq⟩
    rw [dipoleRadialEq] at hu_eq
    have hw_eq : u⁻¹ = w₀ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := h_strictMono (le_of_lt (inv_pos.2 hu_pos)) (le_of_lt hw₀_pos) hlt
        linarith
      · have := h_strictMono (le_of_lt hw₀_pos) (le_of_lt (inv_pos.2 hu_pos)) hgt
        linarith
    rw [← inv_inv u, hw_eq]

/-- Location $w_* = \frac{4 k c\theta}{3(1 - k)(1 - 3 c\theta^2)}$ of the local maximum of
`dipoleCubicPoly k cθ` on $(0, \infty)$ when $c\theta \in (0, 1/\sqrt{3})$. -/
noncomputable def dipolePeakArg (k cθ : ℝ) : ℝ :=
  (4 * k * cθ) / (3 * (1 - k) * (1 - 3 * cθ ^ 2))

/-- Maximum value $M(k, c\theta) = \frac{16 k^3 c\theta^3}{27(1 - k)^2 (1 - 3 c\theta^2)^2}$ of
`dipoleCubicPoly k cθ` on $(0, \infty)$ when $c\theta \in (0, 1/\sqrt{3})$. -/
noncomputable def dipolePeakValue (k cθ : ℝ) : ℝ :=
  (16 * k ^ 3 * cθ ^ 3) / (27 * (1 - k) ^ 2 * (1 - 3 * cθ ^ 2) ^ 2)

/-- Exact algebraic factorization of `dipolePeakValue k cθ - dipoleCubicPoly k cθ w`:
$M(k, c\theta) - f(w) = \beta (w - w_*)^2 (w + w_* / 2)$ where
$\beta = (1 - k)(1 - 3 c\theta^2) / 2 > 0$. -/
theorem dipolePeakValue_sub_dipoleCubicPoly {k cθ : ℝ}
    (hk₁ : k < 1) (hcθ_lt : cθ < cosThetaCrit) (hcθ_pos : 0 < cθ) (w : ℝ) :
    dipolePeakValue k cθ - dipoleCubicPoly k cθ w =
      ((1 - k) * ((1 - 3 * cθ ^ 2) / 2)) *
        (w - dipolePeakArg k cθ) ^ 2 * (w + dipolePeakArg k cθ / 2) := by
  set a := k * cθ
  set β := (1 - k) * ((1 - 3 * cθ ^ 2) / 2)
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h3_pos : 0 < 1 - 3 * cθ ^ 2 := by
    have hlt := ((quadrupole_angular_sign hcθ_pos).2.2).2 hcθ_lt
    linarith
  have hβ_pos : 0 < β := by
    dsimp [β]
    positivity
  have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
  have hβ2 : 27 * β ^ 2 = (27 * (1 - k) ^ 2 * (1 - 3 * cθ ^ 2) ^ 2) / 4 := by
    dsimp [β]
    ring
  have hβ1 : 3 * β = (3 * (1 - k) * (1 - 3 * cθ ^ 2)) / 2 := by
    dsimp [β]
    ring
  have h_peak : dipolePeakValue k cθ = (4 * a ^ 3) / (27 * β ^ 2) := by
    rw [dipolePeakValue, hβ2, div_div_eq_mul_div]
    dsimp [a]
    ring
  have h_arg : dipolePeakArg k cθ = (2 * a) / (3 * β) := by
    rw [dipolePeakArg, hβ1, div_div_eq_mul_div]
    dsimp [a]
    ring
  have h_poly : dipoleCubicPoly k cθ w = a * w ^ 2 - β * w ^ 3 := by
    dsimp [dipoleCubicPoly, a, β]
    ring
  rw [h_peak, h_arg, h_poly]
  field_simp
  ring

/-- At $w = w_*$, `dipoleCubicPoly k cθ` attains `dipolePeakValue k cθ`. -/
theorem dipoleCubicPoly_at_peakArg {k cθ : ℝ}
    (hk₁ : k < 1) (hcθ_lt : cθ < cosThetaCrit) (hcθ_pos : 0 < cθ) :
    dipoleCubicPoly k cθ (dipolePeakArg k cθ) = dipolePeakValue k cθ := by
  have h := dipolePeakValue_sub_dipoleCubicPoly hk₁ hcθ_lt hcθ_pos (dipolePeakArg k cθ)
  simp only [sub_self, sq, zero_mul, mul_zero] at h
  linarith

/-- For every $w > 0$ in the sub-critical regime $c\theta \in (0, 1/\sqrt{3})$,
`dipoleCubicPoly k cθ w ≤ dipolePeakValue k cθ`, with equality if and only if $w = w_*$. -/
theorem dipoleCubicPoly_le_peakValue {k cθ w : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hcθ_pos : 0 < cθ) (hcθ_lt : cθ < cosThetaCrit)
    (hw : 0 < w) :
    dipoleCubicPoly k cθ w ≤ dipolePeakValue k cθ ∧
      (dipoleCubicPoly k cθ w = dipolePeakValue k cθ ↔ w = dipolePeakArg k cθ) := by
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h3 : 0 < 1 - 3 * cθ ^ 2 := by
    have hlt := ((quadrupole_angular_sign hcθ_pos).2.2).2 hcθ_lt
    linarith
  have hw_star : 0 < dipolePeakArg k cθ := by
    rw [dipolePeakArg]
    positivity
  have h_fact := dipolePeakValue_sub_dipoleCubicPoly hk₁ hcθ_lt hcθ_pos w
  have hβ : 0 < (1 - k) * ((1 - 3 * cθ ^ 2) / 2) := by positivity
  have h_third : 0 < w + dipolePeakArg k cθ / 2 := by positivity
  constructor
  · have h_nonneg : 0 ≤ dipolePeakValue k cθ - dipoleCubicPoly k cθ w := by
      rw [h_fact]
      positivity
    linarith
  · rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, h_fact, mul_eq_zero, mul_eq_zero]
    simp [ne_of_gt hβ, ne_of_gt h_third, sub_eq_zero]

/-- Regime 3 (`Conductor-Repulsion.tex:278`): when `dipolePeakValue k cθ < 1` with
$c\theta \in (0, 1/\sqrt{3})$, the dipole radial equation has **zero** positive solutions for
$u = r / R > 0$. -/
theorem dipoleRadialEq_no_solution_of_peak_lt_one {k cθ : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hcθ_pos : 0 < cθ) (hcθ_lt : cθ < cosThetaCrit)
    (hpeak : dipolePeakValue k cθ < 1) :
    ¬∃ u : ℝ, 0 < u ∧ dipoleRadialEq k cθ u := by
  rintro ⟨u, hu_pos, hu_eq⟩
  rw [dipoleRadialEq] at hu_eq
  have hle := (dipoleCubicPoly_le_peakValue hk₀ hk₁ hcθ_pos hcθ_lt (inv_pos.2 hu_pos)).1
  linarith

/-- At the threshold angle $\theta = \theta_{\mathrm{max}}(k)$ (`dipolePeakValue k cθ = 1` with
$c\theta \in (0, 1/\sqrt{3})$), the dipole radial equation has a **unique** positive solution
$u = 1 / w_*$. -/
theorem dipoleRadialEq_unique_of_peak_eq_one {k cθ : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hcθ_pos : 0 < cθ) (hcθ_lt : cθ < cosThetaCrit)
    (hpeak : dipolePeakValue k cθ = 1) :
    ∃! u : ℝ, 0 < u ∧ dipoleRadialEq k cθ u := by
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h3 : 0 < 1 - 3 * cθ ^ 2 := by
    have hlt := ((quadrupole_angular_sign hcθ_pos).2.2).2 hcθ_lt
    linarith
  have hw_star : 0 < dipolePeakArg k cθ := by
    rw [dipolePeakArg]
    positivity
  refine ⟨(dipolePeakArg k cθ)⁻¹, ⟨inv_pos.2 hw_star, ?_⟩, ?_⟩
  · rw [dipoleRadialEq, inv_inv, dipoleCubicPoly_at_peakArg hk₁ hcθ_lt hcθ_pos, hpeak]
  · rintro u ⟨hu_pos, hu_eq⟩
    rw [dipoleRadialEq, ← hpeak] at hu_eq
    have hw_eq :=
      (dipoleCubicPoly_le_peakValue hk₀ hk₁ hcθ_pos hcθ_lt (inv_pos.2 hu_pos)).2.1 hu_eq
    rw [← inv_inv u, hw_eq]

/-- Regime 2 (`Conductor-Repulsion.tex:278`): when `1 < dipolePeakValue k cθ` with
$c\theta \in (0, 1/\sqrt{3})$, the dipole radial equation has **exactly two** distinct positive
solutions $0 < u_1 < (w_*)^{-1} < u_2$ (and every positive solution equals $u_1$ or $u_2$). -/
theorem dipoleRadialEq_two_solutions_of_peak_gt_one {k cθ : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1) (hcθ_pos : 0 < cθ) (hcθ_lt : cθ < cosThetaCrit)
    (hpeak : 1 < dipolePeakValue k cθ) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < (dipolePeakArg k cθ)⁻¹ ∧ (dipolePeakArg k cθ)⁻¹ < u₂ ∧
      dipoleRadialEq k cθ u₁ ∧ dipoleRadialEq k cθ u₂ ∧
      ∀ u : ℝ, (0 < u ∧ dipoleRadialEq k cθ u) ↔ (u = u₁ ∨ u = u₂) := by
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h3 : 0 < 1 - 3 * cθ ^ 2 := by
    have hlt := ((quadrupole_angular_sign hcθ_pos).2.2).2 hcθ_lt
    linarith
  set a := k * cθ
  set β := (1 - k) * ((1 - 3 * cθ ^ 2) / 2)
  set w_star := dipolePeakArg k cθ
  have ha_pos : 0 < a := mul_pos hk₀ hcθ_pos
  have hβ_pos : 0 < β := by
    dsimp [β]
    positivity
  have hβ1 : 3 * β = (3 * (1 - k) * (1 - 3 * cθ ^ 2)) / 2 := by
    dsimp [β]
    ring
  have hw_star_eq : w_star = (2 * a) / (3 * β) := by
    dsimp [w_star]
    rw [dipolePeakArg, hβ1, div_div_eq_mul_div]
    dsimp [a]
    ring
  have hw_star_pos : 0 < w_star := by
    rw [hw_star_eq]
    positivity
  have h_poly_eq : ∀ w : ℝ, dipoleCubicPoly k cθ w = a * w ^ 2 - β * w ^ 3 := by
    intro w
    dsimp [dipoleCubicPoly, a, β]
    ring
  have h_diff_factor : ∀ w₁ w₂ : ℝ,
      dipoleCubicPoly k cθ w₂ - dipoleCubicPoly k cθ w₁ =
        (w₂ - w₁) * ((3 * β / 2) * w_star * (w₁ + w₂) - β * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2)) := by
    intro w₁ w₂
    rw [h_poly_eq w₁, h_poly_eq w₂, hw_star_eq]
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    field_simp
    ring
  have h_mono_left : StrictMonoOn (dipoleCubicPoly k cθ) (Icc 0 w_star) := by
    intro w₁ hw₁ w₂ hw₂ hlt
    rw [← sub_pos, h_diff_factor w₁ w₂]
    have h1 : w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 < (3 / 2) * w_star * (w₁ + w₂) := by
      have hw₁_nonneg : 0 ≤ w₁ := hw₁.1
      have hw₂_le : w₂ ≤ w_star := hw₂.2
      have hw₁_lt : w₁ < w_star := lt_of_lt_of_le hlt hw₂_le
      nlinarith
    have h2 : 0 < (3 * β / 2) * w_star * (w₁ + w₂) - β * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) := by
      nlinarith
    exact mul_pos (sub_pos.2 hlt) h2
  have h_anti_right : StrictAntiOn (dipoleCubicPoly k cθ) (Ici w_star) := by
    intro w₁ hw₁ w₂ hw₂ hlt
    change w_star ≤ w₁ at hw₁
    change w_star ≤ w₂ at hw₂
    rw [← sub_neg, h_diff_factor w₁ w₂]
    have h1 : (3 / 2) * w_star * (w₁ + w₂) < w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2 := by nlinarith
    have h2 : (3 * β / 2) * w_star * (w₁ + w₂) - β * (w₁ ^ 2 + w₁ * w₂ + w₂ ^ 2) < 0 := by
      nlinarith
    exact mul_neg_of_pos_of_neg (sub_pos.2 hlt) h2
  set w_end := (3 / 2) * w_star
  have hw_end_gt : w_star < w_end := by
    dsimp [w_end]
    linarith
  have hf0 : dipoleCubicPoly k cθ 0 = 0 := by simp [dipoleCubicPoly]
  have hf_star : dipoleCubicPoly k cθ w_star = dipolePeakValue k cθ :=
    dipoleCubicPoly_at_peakArg hk₁ hcθ_lt hcθ_pos
  have hf_end : dipoleCubicPoly k cθ w_end = 0 := by
    rw [h_poly_eq w_end]
    dsimp [w_end]
    rw [hw_star_eq]
    have hβ_ne : β ≠ 0 := ne_of_gt hβ_pos
    field_simp
    ring
  have hcont_left : ContinuousOn (dipoleCubicPoly k cθ) (Icc 0 w_star) := by
    unfold dipoleCubicPoly
    fun_prop
  have hcont_right : ContinuousOn (dipoleCubicPoly k cθ) (Icc w_star w_end) := by
    unfold dipoleCubicPoly
    fun_prop
  have h1_left : (1 : ℝ) ∈ Icc (dipoleCubicPoly k cθ 0) (dipoleCubicPoly k cθ w_star) := by
    rw [hf0, hf_star]
    exact ⟨zero_le_one, le_of_lt hpeak⟩
  have h1_right : (1 : ℝ) ∈ Icc (dipoleCubicPoly k cθ w_end) (dipoleCubicPoly k cθ w_star) := by
    rw [hf_end, hf_star]
    exact ⟨zero_le_one, le_of_lt hpeak⟩
  rcases intermediate_value_Icc (le_of_lt hw_star_pos) hcont_left h1_left with
    ⟨w₁, hw₁_mem, hw₁_eq⟩
  rcases intermediate_value_Icc' (le_of_lt hw_end_gt) hcont_right h1_right with
    ⟨w₂, hw₂_mem, hw₂_eq⟩
  have hw₁_pos : 0 < w₁ := by
    rcases eq_or_lt_of_le hw₁_mem.1 with rfl | hpos
    · rw [hf0] at hw₁_eq
      norm_num at hw₁_eq
    · exact hpos
  have hw₁_lt_star : w₁ < w_star := by
    rcases eq_or_lt_of_le hw₁_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have hw₂_gt_star : w_star < w₂ := by
    rcases eq_or_lt_of_le hw₂_mem.1 with hEq | hgt
    · rw [← hEq] at hw₂_eq
      linarith
    · exact hgt
  have hw₂_pos : 0 < w₂ := lt_trans hw_star_pos hw₂_gt_star
  refine ⟨w₂⁻¹, w₁⁻¹, inv_pos.2 hw₂_pos, inv_lt_inv₀ hw₂_pos hw_star_pos |>.2 hw₂_gt_star,
    inv_lt_inv₀ hw_star_pos hw₁_pos |>.2 hw₁_lt_star, ?_, ?_, ?_⟩
  · simp [dipoleRadialEq, hw₂_eq]
  · simp [dipoleRadialEq, hw₁_eq]
  · intro u
    constructor
    · rintro ⟨hu_pos, hu_eq⟩
      rw [dipoleRadialEq] at hu_eq
      have hw_pos : 0 < u⁻¹ := inv_pos.2 hu_pos
      rcases le_or_gt u⁻¹ w_star with hw_le | hw_gt
      · apply Or.inr
        have hw_eq : u⁻¹ = w₁ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := h_mono_left ⟨le_of_lt hw_pos, hw_le⟩ hw₁_mem hlt
            linarith
          · have := h_mono_left hw₁_mem ⟨le_of_lt hw_pos, hw_le⟩ hgt
            linarith
        rw [← inv_inv u, hw_eq]
      · apply Or.inl
        have hw_eq : u⁻¹ = w₂ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have := h_anti_right (le_of_lt hw_gt) hw₂_mem.1 hlt
            linarith
          · have := h_anti_right hw₂_mem.1 (le_of_lt hw_gt) hgt
            linarith
        rw [← inv_inv u, hw_eq]
    · rintro (rfl | rfl)
      · exact ⟨inv_pos.2 hw₂_pos, by simp [dipoleRadialEq, hw₂_eq]⟩
      · exact ⟨inv_pos.2 hw₁_pos, by simp [dipoleRadialEq, hw₁_eq]⟩

/-- For $k \in (0, 1)$, `dipolePeakValue k` is strictly increasing on $(0, 1/\sqrt{3})$. -/
theorem dipolePeakValue_strictMonoOn {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    StrictMonoOn (dipolePeakValue k) (Ioo 0 cosThetaCrit) := by
  intro x₁ hx₁ x₂ hx₂ hlt
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h3₁ : 0 < 1 - 3 * x₁ ^ 2 := by
    have := ((quadrupole_angular_sign hx₁.1).2.2).2 hx₁.2
    linarith
  have h3₂ : 0 < 1 - 3 * x₂ ^ 2 := by
    have := ((quadrupole_angular_sign hx₂.1).2.2).2 hx₂.2
    linarith
  have hsq_lt : x₁ ^ 2 < x₂ ^ 2 :=
    sq_lt_sq.2 (by rw [abs_of_pos hx₁.1, abs_of_pos hx₂.1]; exact hlt)
  have hcube_lt : x₁ ^ 3 < x₂ ^ 3 := pow_lt_pow_left₀ hlt (le_of_lt hx₁.1) (by decide)
  have hnum_lt : 16 * k ^ 3 * x₁ ^ 3 < 16 * k ^ 3 * x₂ ^ 3 :=
    mul_lt_mul_of_pos_left hcube_lt (by positivity)
  have hden₂_pos : 0 < 27 * (1 - k) ^ 2 * (1 - 3 * x₂ ^ 2) ^ 2 := by positivity
  have hden_le : 27 * (1 - k) ^ 2 * (1 - 3 * x₂ ^ 2) ^ 2 ≤
      27 * (1 - k) ^ 2 * (1 - 3 * x₁ ^ 2) ^ 2 := by
    have hsq3 : (1 - 3 * x₂ ^ 2) ^ 2 ≤ (1 - 3 * x₁ ^ 2) ^ 2 :=
      pow_le_pow_left₀ (le_of_lt h3₂) (by linarith) 2
    exact mul_le_mul_of_nonneg_left hsq3 (by positivity)
  have hx₂_pos : 0 < x₂ := hx₂.1
  have hnum₂_nonneg : 0 ≤ 16 * k ^ 3 * x₂ ^ 3 := by positivity
  rw [dipolePeakValue, dipolePeakValue]
  exact lt_of_lt_of_le (div_lt_div_of_pos_right hnum_lt (lt_of_lt_of_le hden₂_pos hden_le))
    (div_le_div_of_nonneg_left hnum₂_nonneg hden₂_pos hden_le)

/-- For every $k \in (0, 1)$, there exists a unique threshold polar cosine
$c\theta_{\mathrm{max}}(k) \in (0, 1/\sqrt{3})$ such that
`dipolePeakValue k cθ_max = 1`, defining $\theta_{\mathrm{max}}(k) =
\arccos(c\theta_{\mathrm{max}}(k)) \in (\theta_{\mathrm{crit}}, \pi/2)$
(`Conductor-Repulsion.tex:278`). -/
theorem existsUnique_cosThetaMax {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    ∃! cθ : ℝ, 0 < cθ ∧ cθ < cosThetaCrit ∧ dipolePeakValue k cθ = 1 := by
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have hcrit_pos : 0 < cosThetaCrit := cosThetaCrit_pos
  have hcrit_sq : cosThetaCrit ^ 2 = 1 / 3 := cosThetaCrit_sq
  let g : ℝ → ℝ := fun x ↦ 16 * k ^ 3 * x ^ 3 - 27 * (1 - k) ^ 2 * (1 - 3 * x ^ 2) ^ 2
  have hg_mono : StrictMonoOn g (Icc 0 cosThetaCrit) := by
    intro x₁ hx₁ x₂ hx₂ hlt
    have hx₁_nonneg : 0 ≤ x₁ := hx₁.1
    have hx₂_pos : 0 < x₂ := lt_of_le_of_lt hx₁_nonneg hlt
    have hsq_lt : x₁ ^ 2 < x₂ ^ 2 :=
      sq_lt_sq.2 (by rw [abs_of_nonneg hx₁_nonneg, abs_of_pos hx₂_pos]; exact hlt)
    have hcube_lt : x₁ ^ 3 < x₂ ^ 3 := pow_lt_pow_left₀ hlt hx₁_nonneg (by decide)
    have h3_nonneg : 0 ≤ 1 - 3 * x₂ ^ 2 := by
      have : x₂ ^ 2 ≤ cosThetaCrit ^ 2 := pow_le_pow_left₀ (le_of_lt hx₂_pos) hx₂.2 2
      linarith
    have h3_le : (1 - 3 * x₂ ^ 2) ^ 2 ≤ (1 - 3 * x₁ ^ 2) ^ 2 :=
      pow_le_pow_left₀ h3_nonneg (by linarith) 2
    have hterm1 : 16 * k ^ 3 * x₁ ^ 3 < 16 * k ^ 3 * x₂ ^ 3 :=
      mul_lt_mul_of_pos_left hcube_lt (by positivity)
    have hterm2 :
        27 * (1 - k) ^ 2 * (1 - 3 * x₂ ^ 2) ^ 2 ≤ 27 * (1 - k) ^ 2 * (1 - 3 * x₁ ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_left h3_le (by positivity)
    dsimp [g]
    linarith
  have hg0 : g 0 < 0 := by
    dsimp [g]
    have : 0 < 27 * (1 - k) ^ 2 := by positivity
    linarith
  have hg_crit : 0 < g cosThetaCrit := by
    dsimp [g]
    rw [hcrit_sq]
    have : 0 < 16 * k ^ 3 * cosThetaCrit ^ 3 := by positivity
    linarith
  have hcont : ContinuousOn g (Icc 0 cosThetaCrit) := by
    dsimp [g]
    fun_prop
  have h0_mem : (0 : ℝ) ∈ Icc (g 0) (g cosThetaCrit) :=
    ⟨le_of_lt hg0, le_of_lt hg_crit⟩
  rcases intermediate_value_Icc (le_of_lt hcrit_pos) hcont h0_mem with ⟨c₀, hc₀_mem, hc₀_eq⟩
  have hc₀_pos : 0 < c₀ := by
    rcases eq_or_lt_of_le hc₀_mem.1 with rfl | hpos
    · linarith
    · exact hpos
  have hc₀_lt : c₀ < cosThetaCrit := by
    rcases eq_or_lt_of_le hc₀_mem.2 with rfl | hlt
    · linarith
    · exact hlt
  have h_iff : ∀ x : ℝ, 0 < x → x < cosThetaCrit → (dipolePeakValue k x = 1 ↔ g x = 0) := by
    intro x hx_pos hx_lt
    have h3 : 0 < 1 - 3 * x ^ 2 := by
      have := ((quadrupole_angular_sign hx_pos).2.2).2 hx_lt
      linarith
    have hden_ne : 27 * (1 - k) ^ 2 * (1 - 3 * x ^ 2) ^ 2 ≠ 0 := ne_of_gt (by positivity)
    rw [dipolePeakValue, div_eq_one_iff_eq hden_ne, ← sub_eq_zero]
  refine ⟨c₀, ⟨hc₀_pos, hc₀_lt, (h_iff c₀ hc₀_pos hc₀_lt).2 hc₀_eq⟩, ?_⟩
  rintro c' ⟨hc'_pos, hc'_lt, hc'_eq⟩
  have hc'_g : g c' = 0 := (h_iff c' hc'_pos hc'_lt).1 hc'_eq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hg_mono ⟨le_of_lt hc'_pos, le_of_lt hc'_lt⟩ hc₀_mem hlt
    linarith
  · have := hg_mono hc₀_mem ⟨le_of_lt hc'_pos, le_of_lt hc'_lt⟩ hgt
    linarith

/-- The unique threshold polar cosine $c\theta_{\mathrm{max}}(k) \in (0, 1/\sqrt{3})$ for
$k \in (0, 1)$ (`Conductor-Repulsion.tex:278`). -/
noncomputable def cosThetaMax (k : ℝ) : ℝ :=
  if h : 0 < k ∧ k < 1 then (existsUnique_cosThetaMax h.1 h.2).choose else 0

/-- The maximum polar angle $\theta_{\mathrm{max}}(k) = \arccos(c\theta_{\mathrm{max}}(k))$
for the dipole surface family (`Conductor-Repulsion.tex:278`). -/
noncomputable def thetaMax (k : ℝ) : ℝ :=
  Real.arccos (cosThetaMax k)

/-- Specification of `cosThetaMax k` for $k \in (0, 1)$. -/
theorem cosThetaMax_spec {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    0 < cosThetaMax k ∧ cosThetaMax k < cosThetaCrit ∧ dipolePeakValue k (cosThetaMax k) = 1 := by
  have h : 0 < k ∧ k < 1 := ⟨hk₀, hk₁⟩
  have hdef : cosThetaMax k = (existsUnique_cosThetaMax hk₀ hk₁).choose := by
    unfold cosThetaMax
    split_ifs
    rfl
  rw [hdef]
  exact (existsUnique_cosThetaMax hk₀ hk₁).choose_spec.1

/-- $\cos(\theta_{\mathrm{max}}(k)) = c\theta_{\mathrm{max}}(k)$ for $k \in (0, 1)$. -/
theorem cos_thetaMax {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    Real.cos (thetaMax k) = cosThetaMax k := by
  rcases cosThetaMax_spec hk₀ hk₁ with ⟨hpos, hlt, _⟩
  rw [thetaMax, Real.cos_arccos]
  · linarith
  · exact le_of_lt (lt_trans hlt cosThetaCrit_lt_one)

/-- Strict ordering $\theta_{\mathrm{crit}} < \theta_{\mathrm{max}}(k) < \pi / 2$ for every
$k \in (0, 1)$ (`Conductor-Repulsion.tex:278`). -/
theorem thetaMax_mem_Ioo {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    thetaCrit < thetaMax k ∧ thetaMax k < Real.pi / 2 := by
  rcases cosThetaMax_spec hk₀ hk₁ with ⟨hpos, hlt, _⟩
  constructor
  · rw [thetaCrit, thetaMax]
    exact Real.strictAntiOn_arccos ⟨by linarith, le_of_lt (lt_trans hlt cosThetaCrit_lt_one)⟩
      ⟨by linarith [cosThetaCrit_pos], le_of_lt cosThetaCrit_lt_one⟩ hlt
  · rw [thetaMax]
    exact Real.arccos_lt_pi_div_two.2 hpos

/-- Angle-form Regime 1 (`Conductor-Repulsion.tex:278`): for $k \in (0, 1)$ and
$\theta \in [0, \theta_{\mathrm{crit}}]$, the dipole radial equation has a unique positive
solution $u = r / R > 0$. -/
theorem dipoleRadialEq_unique_of_angle_le_crit {k θ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hθ₀ : 0 ≤ θ) (hθ₁ : θ ≤ thetaCrit) :
    ∃! u : ℝ, 0 < u ∧ dipoleRadialEq k (Real.cos θ) u := by
  have hcos_crit : Real.cos thetaCrit = cosThetaCrit := cos_thetaCrit
  have hcos : cosThetaCrit ≤ Real.cos θ := by
    rw [← hcos_crit]
    have hcrit_le_pi : thetaCrit ≤ Real.pi :=
      le_of_lt (lt_trans thetaCrit_mem_Ioo.2 (by linarith [Real.pi_pos]))
    exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₀, le_trans hθ₁ hcrit_le_pi⟩
      ⟨le_of_lt thetaCrit_mem_Ioo.1, hcrit_le_pi⟩ hθ₁
  exact dipoleRadialEq_unique_of_cos_ge hk₀ hk₁ hcos

/-- Angle-form Regime 2 (`Conductor-Repulsion.tex:278`): for $k \in (0, 1)$ and
$\theta \in (\theta_{\mathrm{crit}}, \theta_{\mathrm{max}}(k))$, the dipole radial equation has
exactly two distinct positive solutions $0 < u_1 < (w_*)^{-1} < u_2$. -/
theorem dipoleRadialEq_two_solutions_of_angle_between {k θ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hθ₁ : thetaCrit < θ) (hθ₂ : θ < thetaMax k) :
    ∃ u₁ u₂ : ℝ, 0 < u₁ ∧ u₁ < (dipolePeakArg k (Real.cos θ))⁻¹ ∧
      (dipolePeakArg k (Real.cos θ))⁻¹ < u₂ ∧
      dipoleRadialEq k (Real.cos θ) u₁ ∧ dipoleRadialEq k (Real.cos θ) u₂ ∧
      ∀ u : ℝ, (0 < u ∧ dipoleRadialEq k (Real.cos θ) u) ↔ (u = u₁ ∨ u = u₂) := by
  rcases thetaMax_mem_Ioo hk₀ hk₁ with ⟨_, hmax_lt⟩
  rcases cosThetaMax_spec hk₀ hk₁ with ⟨hcmax_pos, hcmax_lt, hcmax_eq⟩
  have hθ_lt_pi2 : θ < Real.pi / 2 := lt_trans hθ₂ hmax_lt
  have hθ_pos : 0 < θ := lt_trans thetaCrit_mem_Ioo.1 hθ₁
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ_lt_pi2⟩
  have hcos_crit : Real.cos thetaCrit = cosThetaCrit := cos_thetaCrit
  have hcos_lt_crit : Real.cos θ < cosThetaCrit := by
    rw [← hcos_crit]
    exact Real.strictAntiOn_cos
      ⟨le_of_lt thetaCrit_mem_Ioo.1, le_of_lt (lt_trans thetaCrit_mem_Ioo.2
        (by linarith [Real.pi_pos]))⟩
      ⟨le_of_lt hθ_pos, le_of_lt (lt_trans hθ_lt_pi2 (by linarith [Real.pi_pos]))⟩ hθ₁
  have hcos_gt_max : cosThetaMax k < Real.cos θ := by
    rw [← cos_thetaMax hk₀ hk₁]
    exact Real.strictAntiOn_cos
      ⟨le_of_lt hθ_pos, le_of_lt (lt_trans hθ_lt_pi2 (by linarith [Real.pi_pos]))⟩
      ⟨le_of_lt (lt_trans hθ_pos hθ₂), le_of_lt (lt_trans hmax_lt (by linarith [Real.pi_pos]))⟩ hθ₂
  have hpeak : 1 < dipolePeakValue k (Real.cos θ) := by
    rw [← hcmax_eq]
    exact dipolePeakValue_strictMonoOn hk₀ hk₁ ⟨hcmax_pos, hcmax_lt⟩ ⟨hcos_pos, hcos_lt_crit⟩
      hcos_gt_max
  exact dipoleRadialEq_two_solutions_of_peak_gt_one hk₀ hk₁ hcos_pos hcos_lt_crit hpeak

/-- Angle-form threshold (`Conductor-Repulsion.tex:278`): at $\theta = \theta_{\mathrm{max}}(k)$,
the dipole radial equation has a unique positive solution $u = 1 / w_*$. -/
theorem dipoleRadialEq_unique_of_angle_eq_max {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    ∃! u : ℝ, 0 < u ∧ dipoleRadialEq k (Real.cos (thetaMax k)) u := by
  rw [cos_thetaMax hk₀ hk₁]
  rcases cosThetaMax_spec hk₀ hk₁ with ⟨hpos, hlt, heq⟩
  exact dipoleRadialEq_unique_of_peak_eq_one hk₀ hk₁ hpos hlt heq

/-- Angle-form Regime 3 (`Conductor-Repulsion.tex:278`): for $k \in (0, 1)$ and
$\theta \in (\theta_{\mathrm{max}}(k), \pi/2)$, the dipole radial equation has zero positive
solutions. -/
theorem dipoleRadialEq_no_solution_of_angle_gt_max {k θ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hθ₁ : thetaMax k < θ) (hθ₂ : θ < Real.pi / 2) :
    ¬∃ u : ℝ, 0 < u ∧ dipoleRadialEq k (Real.cos θ) u := by
  rcases thetaMax_mem_Ioo hk₀ hk₁ with ⟨hcrit_lt, hmax_lt⟩
  rcases cosThetaMax_spec hk₀ hk₁ with ⟨hcmax_pos, hcmax_lt, hcmax_eq⟩
  have hmax_pos : 0 < thetaMax k := lt_trans thetaCrit_mem_Ioo.1 hcrit_lt
  have hθ_pos : 0 < θ := lt_trans hmax_pos hθ₁
  have hcos_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hθ₂⟩
  have hcos_lt_max : Real.cos θ < cosThetaMax k := by
    rw [← cos_thetaMax hk₀ hk₁]
    exact Real.strictAntiOn_cos
      ⟨le_of_lt hmax_pos, le_of_lt (lt_trans hmax_lt (by linarith [Real.pi_pos]))⟩
      ⟨le_of_lt hθ_pos, le_of_lt (lt_trans hθ₂ (by linarith [Real.pi_pos]))⟩ hθ₁
  have hcos_lt_crit : Real.cos θ < cosThetaCrit := lt_trans hcos_lt_max hcmax_lt
  have hpeak : dipolePeakValue k (Real.cos θ) < 1 := by
    rw [← hcmax_eq]
    exact dipolePeakValue_strictMonoOn hk₀ hk₁ ⟨hcos_pos, hcos_lt_crit⟩ ⟨hcmax_pos, hcmax_lt⟩
      hcos_lt_max
  exact dipoleRadialEq_no_solution_of_peak_lt_one hk₀ hk₁ hcos_pos hcos_lt_crit hpeak

/-- Quantitative asymptotic bounds for $c\theta_{\mathrm{max}}(k) = \cos(\theta_{\mathrm{max}}(k))$
(Footnote 7, `Conductor-Repulsion.tex:278`). -/
theorem cosThetaMax_asymptotic_bounds {k cθ : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hcθ_pos : 0 < cθ) (hcθ_lt : cθ < cosThetaCrit)
    (hpeak : dipolePeakValue k cθ = 1) :
    cθ ^ 3 ≤ (27 * (1 - k) ^ 2) / (16 * k ^ 3) ∧
      (1 - 3 * cθ ^ 2) ^ 2 ≤ (16 * k ^ 3) / (27 * (1 - k) ^ 2) := by
  have h1k : 0 < 1 - k := sub_pos.2 hk₁
  have h3_pos : 0 < 1 - 3 * cθ ^ 2 := by
    have := ((quadrupole_angular_sign hcθ_pos).2.2).2 hcθ_lt
    linarith
  have hden_pos : 0 < 27 * (1 - k) ^ 2 * (1 - 3 * cθ ^ 2) ^ 2 := by positivity
  have hEq : 16 * k ^ 3 * cθ ^ 3 = 27 * (1 - k) ^ 2 * (1 - 3 * cθ ^ 2) ^ 2 := by
    rw [dipolePeakValue, div_eq_one_iff_eq (ne_of_gt hden_pos)] at hpeak
    exact hpeak
  have h3_le_one : (1 - 3 * cθ ^ 2) ^ 2 ≤ 1 := by
    have h1 : 1 - 3 * cθ ^ 2 ≤ 1 := by nlinarith [sq_pos_of_pos hcθ_pos]
    nlinarith
  have hcθ_le_one : cθ ^ 3 ≤ 1 := by
    have hc1 : cθ ≤ 1 := le_of_lt (lt_trans hcθ_lt cosThetaCrit_lt_one)
    have : cθ ^ 3 ≤ (1 : ℝ) ^ 3 := pow_le_pow_left₀ (le_of_lt hcθ_pos) hc1 3
    linarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have : 27 * (1 - k) ^ 2 * (1 - 3 * cθ ^ 2) ^ 2 ≤ 27 * (1 - k) ^ 2 * 1 :=
      mul_le_mul_of_nonneg_left h3_le_one (by positivity)
    linarith
  · rw [le_div_iff₀ (by positivity)]
    have : 16 * k ^ 3 * cθ ^ 3 ≤ 16 * k ^ 3 * 1 :=
      mul_le_mul_of_nonneg_left hcθ_le_one (by positivity)
    linarith

/-- Footnote 7 limit as $k \to 1^-$ (`Conductor-Repulsion.tex:278`):
$\lim_{k \to 1^-} \cos(\theta_{\mathrm{max}}(k)) = 0$. -/
theorem tendsto_cosThetaMax_one :
    Tendsto cosThetaMax (𝓝[<] 1) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_upper : Tendsto (fun k : ℝ ↦ (27 * (1 - k) ^ 2) / (16 * k ^ 3)) (𝓝[<] 1) (𝓝 0) := by
    have hcont : ContinuousAt (fun k : ℝ ↦ (27 * (1 - k) ^ 2) / (16 * k ^ 3)) 1 := by
      fun_prop (disch := norm_num)
    have hval : (27 * (1 - (1 : ℝ)) ^ 2) / (16 * (1 : ℝ) ^ 3) = 0 := by norm_num
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have h_ev1 : ∀ᶠ k in 𝓝[<] (1 : ℝ), (27 * (1 - k) ^ 2) / (16 * k ^ 3) < ε ^ 3 :=
    h_upper.eventually (Iio_mem_nhds (pow_pos hε 3))
  have h_ev2 : ∀ᶠ k in 𝓝[<] (1 : ℝ), k ∈ Ioo (0 : ℝ) 1 := by
    have hpos : ∀ᶠ k in 𝓝[<] (1 : ℝ), (0 : ℝ) < k :=
      nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)
    have hlt : ∀ᶠ k in 𝓝[<] (1 : ℝ), k < (1 : ℝ) := self_mem_nhdsWithin
    filter_upwards [hpos, hlt] with k h1 h2 using ⟨h1, h2⟩
  filter_upwards [h_ev1, h_ev2] with k hk_bound hk_mem
  rcases cosThetaMax_spec hk_mem.1 hk_mem.2 with ⟨hpos, hlt, hpeak⟩
  have hcube := (cosThetaMax_asymptotic_bounds hk_mem.1 hk_mem.2 hpos hlt hpeak).1
  have hlt_cube : cosThetaMax k ^ 3 < ε ^ 3 := lt_of_le_of_lt hcube hk_bound
  have hlt_ε : cosThetaMax k < ε := by
    by_contra hge
    push Not at hge
    have : ε ^ 3 ≤ cosThetaMax k ^ 3 := pow_le_pow_left₀ (le_of_lt hε) hge 3
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
  exact hlt_ε

/-- Footnote 7 limit as $k \to 1^-$ (`Conductor-Repulsion.tex:278`):
$\lim_{k \to 1^-} \theta_{\mathrm{max}}(k) = \pi / 2$. -/
theorem tendsto_thetaMax_one :
    Tendsto thetaMax (𝓝[<] 1) (𝓝 (Real.pi / 2)) := by
  have h := (Real.continuous_arccos.tendsto 0).comp tendsto_cosThetaMax_one
  rw [Real.arccos_zero] at h
  exact h

/-- Footnote 7 limit as $k \to 0^+$ (`Conductor-Repulsion.tex:278`):
$\lim_{k \to 0^+} \cos(\theta_{\mathrm{max}}(k)) = 1 / \sqrt{3}$. -/
theorem tendsto_cosThetaMax_zero :
    Tendsto cosThetaMax (𝓝[>] 0) (𝓝 cosThetaCrit) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcrit_pos : 0 < cosThetaCrit := cosThetaCrit_pos
  have h_upper : Tendsto (fun k : ℝ ↦ (16 * k ^ 3) / (27 * (1 - k) ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun k : ℝ ↦ (16 * k ^ 3) / (27 * (1 - k) ^ 2)) 0 := by
      fun_prop (disch := norm_num)
    have hval : (16 * (0 : ℝ) ^ 3) / (27 * (1 - (0 : ℝ)) ^ 2) = 0 := by norm_num
    have h0 := hcont.tendsto
    rw [hval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h_ev1 : ∀ᶠ k in 𝓝[>] (0 : ℝ),
      (16 * k ^ 3) / (27 * (1 - k) ^ 2) < (3 * cosThetaCrit * ε) ^ 2 :=
    h_upper.eventually (Iio_mem_nhds (sq_pos_of_pos (mul_pos (mul_pos (by norm_num) hcrit_pos)
      hε)))
  have h_ev2 : ∀ᶠ k in 𝓝[>] (0 : ℝ), k ∈ Ioo (0 : ℝ) 1 := by
    have hpos : ∀ᶠ k in 𝓝[>] (0 : ℝ), (0 : ℝ) < k := self_mem_nhdsWithin
    have hlt : ∀ᶠ k in 𝓝[>] (0 : ℝ), k < (1 : ℝ) := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
    filter_upwards [hpos, hlt] with k h1 h2 using ⟨h1, h2⟩
  filter_upwards [h_ev1, h_ev2] with k hk_bound hk_mem
  rcases cosThetaMax_spec hk_mem.1 hk_mem.2 with ⟨hpos, hlt, hpeak⟩
  have hsq_bound := (cosThetaMax_asymptotic_bounds hk_mem.1 hk_mem.2 hpos hlt hpeak).2
  have hdiff_pos : 0 < cosThetaCrit - cosThetaMax k := sub_pos.2 hlt
  have h3_eq : 1 - 3 * cosThetaMax k ^ 2 =
      3 * (cosThetaCrit - cosThetaMax k) * (cosThetaCrit + cosThetaMax k) := by
    have hsq := cosThetaCrit_sq
    nlinarith
  have h3_ge : 3 * cosThetaCrit * (cosThetaCrit - cosThetaMax k) ≤ 1 - 3 * cosThetaMax k ^ 2 := by
    rw [h3_eq]
    nlinarith
  have hlt_ε : cosThetaCrit - cosThetaMax k < ε := by
    by_contra hge
    push Not at hge
    have h3c_nonneg : 0 ≤ 3 * cosThetaCrit := by positivity
    have h3cε_nonneg : 0 ≤ 3 * cosThetaCrit * ε := by positivity
    have h1 : 3 * cosThetaCrit * ε ≤ 1 - 3 * cosThetaMax k ^ 2 := by
      have : 3 * cosThetaCrit * ε ≤ 3 * cosThetaCrit * (cosThetaCrit - cosThetaMax k) :=
        mul_le_mul_of_nonneg_left hge h3c_nonneg
      linarith
    have h2 : (3 * cosThetaCrit * ε) ^ 2 ≤ (1 - 3 * cosThetaMax k ^ 2) ^ 2 :=
      pow_le_pow_left₀ h3cε_nonneg h1 2
    linarith
  rw [Real.dist_eq, abs_sub_comm, abs_of_pos hdiff_pos]
  exact hlt_ε

/-- Footnote 7 limit as $k \to 0^+$ (`Conductor-Repulsion.tex:278`):
$\lim_{k \to 0^+} \theta_{\mathrm{max}}(k) = \theta_{\mathrm{crit}}$. -/
theorem tendsto_thetaMax_zero :
    Tendsto thetaMax (𝓝[>] 0) (𝓝 thetaCrit) := by
  exact (Real.continuous_arccos.tendsto cosThetaCrit).comp tendsto_cosThetaMax_zero

/-- Cap extending to the origin (`Conductor-Repulsion.tex:279`): for every $k \in (0, 1)$, the
upper bound $(w_*(\theta))^{-1}$ on the smaller-radius branch $u_1(\theta) \in (0, (w_*)^{-1})$
converges to $0$ from above ($0^+$) as $\theta \to \theta_{\mathrm{crit}}^+$. -/
theorem tendsto_dipolePeakArg_inv_crit {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1) :
    Tendsto (fun θ : ℝ ↦ (dipolePeakArg k (Real.cos θ))⁻¹) (𝓝[>] thetaCrit) (𝓝[>] 0) := by
  have hfun : (fun θ : ℝ ↦ (dipolePeakArg k (Real.cos θ))⁻¹) =
      fun θ : ℝ ↦ (3 * (1 - k) * (1 - 3 * Real.cos θ ^ 2)) / (4 * k * Real.cos θ) := by
    ext θ
    rw [dipolePeakArg, inv_div]
  rw [hfun]
  have hden_ne : 4 * k * Real.cos thetaCrit ≠ 0 := by
    rw [cos_thetaCrit]
    exact ne_of_gt (by positivity)
  have hcont : ContinuousAt
      (fun θ : ℝ ↦ (3 * (1 - k) * (1 - 3 * Real.cos θ ^ 2)) / (4 * k * Real.cos θ)) thetaCrit := by
    fun_prop (disch := exact hden_ne)
  have hval : (3 * (1 - k) * (1 - 3 * Real.cos thetaCrit ^ 2)) /
      (4 * k * Real.cos thetaCrit) = 0 := by
    rw [cos_thetaCrit, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    ring
  have htend : Tendsto
      (fun θ : ℝ ↦ (3 * (1 - k) * (1 - 3 * Real.cos θ ^ 2)) / (4 * k * Real.cos θ))
      (𝓝[>] thetaCrit) (𝓝 0) := by
    rw [← hval]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ θ in 𝓝[>] thetaCrit,
      (3 * (1 - k) * (1 - 3 * Real.cos θ ^ 2)) / (4 * k * Real.cos θ) ∈ Ioi (0 : ℝ) := by
    have hgt : ∀ᶠ θ in 𝓝[>] thetaCrit, thetaCrit < θ := self_mem_nhdsWithin
    have hlt_pi2 : ∀ᶠ θ in 𝓝[>] thetaCrit, θ < Real.pi / 2 :=
      nhdsWithin_le_nhds (Iio_mem_nhds thetaCrit_mem_Ioo.2)
    filter_upwards [hgt, hlt_pi2] with θ hθ₁ hθ₂
    have hθ_pos : 0 < θ := lt_trans thetaCrit_mem_Ioo.1 hθ₁
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ_pos], hθ₂⟩
    have hcos_crit : Real.cos thetaCrit = cosThetaCrit := cos_thetaCrit
    have hcos_lt_crit : Real.cos θ < cosThetaCrit := by
      rw [← hcos_crit]
      exact Real.strictAntiOn_cos
        ⟨le_of_lt thetaCrit_mem_Ioo.1,
          le_of_lt (lt_trans thetaCrit_mem_Ioo.2 (by linarith [Real.pi_pos]))⟩
        ⟨le_of_lt hθ_pos, le_of_lt (lt_trans hθ₂ (by linarith [Real.pi_pos]))⟩ hθ₁
    have h3_pos : 0 < 1 - 3 * Real.cos θ ^ 2 := by
      have hquad := ((quadrupole_angular_sign hcos_pos).2.2).2 hcos_lt_crit
      linarith [hquad]
    have h1k : 0 < 1 - k := sub_pos.2 hk₁
    exact mem_Ioi.2 (div_pos (mul_pos (mul_pos (by norm_num) h1k) h3_pos)
      (mul_pos (mul_pos (by norm_num) hk₀) hcos_pos))
  exact tendsto_nhdsWithin_iff.2 ⟨htend, hev⟩

end Papers.arxiv_2308_11697
