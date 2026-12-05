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

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.HankelRay
public import Papers.arxiv_2302_10457.AxisymmetricOperators
public import Papers.arxiv_2302_10457.TubularGeometry

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.ComplexAsymptotics

/-!
# Radial Solutions, Kelvin--Bessel Non-Vanishing, and Uniqueness in Cylindrical Geometry

This module formalizes Section 4 (`Radial solutions in cylindrical geometry`) and Appendix B
(`Elements of proofs of the analytical solutions`) of `arXiv:2302.10457v1` for an infinite coaxial
ferromagnetic cylinder of radius $R_1 > 0$ surrounded by an annular dielectric region
$R_1 < r < R_2$ with outer Dirichlet trace $A^+(R_2) = k / R_2$.

## Main declarations

* Operators & ODE bases: `radialOpD`, `radialOpB`, `radialOpD_eq_divergenceForm`,
  `radialOpB_eq_divergenceForm`, `meridianOpD_comp_fst`, `meridianOpB_neg_one_zero_comp_fst`,
  `meridianOpB_interfaceNormal_cylinder`, `eq_and_eq_of_laurent_eqOn`,
  `radialOpD_eq_zero_iff_eq_laurent`, `radialConductorODE_and_bounded_iff_eq_mul_besselI`.
* Analytical constants, solutions & non-vanishing: `cylConstG1`, `cylConstG1_eq_mul_besselI_zero`,
  `cylConstG2`, `cylGlobalCoeffA`, `cylGlobalCoeffB`, `cylGlobalCoeffC`, `cylGlobalAplus`,
  `cylGlobalAminus`, `cylAsymptoticCoeffA0`, `cylAsymptoticCoeffB0`, `cylAsymptoticA0`,
  `cylAsymptoticCoeffA1`, `cylAsymptoticCoeffB1`, `cylAsymptoticA1`, `cylSecondOrderAsymptotic`,
  `cylImpedanceZeta`, `cylImpedanceCoeffA`, `cylImpedanceCoeffB`, `cylImpedanceSol`,
  `besselI_one_gammaWave_mul_ne_zero`, `besselI_zero_gammaWave_mul_ne_zero`, `cylConstG1_ne_zero`,
  `star_besselI_one_mul_cylConstG1`, `cylConstG2_ne_zero`, `cylImpedanceZeta_ne_zero`,
  `cylGlobalCoeffA_eq_besselRatio`.
* Radial BVPs, uniqueness & 2D/3D lifts: `SatisfiesRadialGlobalBVP`,
  `satisfiesRadialGlobalBVP_cylGlobal`, `satisfiesRadialGlobalBVP_iff_eq_cylGlobal`,
  `SatisfiesRadialA0BVP`, `satisfiesRadialA0BVP_cylAsymptoticA0`,
  `satisfiesRadialA0BVP_iff_eq_cylAsymptoticA0`, `SatisfiesRadialA1BVP`,
  `satisfiesRadialA1BVP_cylAsymptoticA1`, `satisfiesRadialA1BVP_iff_eq_cylAsymptoticA1`,
  `SatisfiesRadialImpedanceBVP`, `satisfiesRadialImpedanceBVP_cylImpedanceSol`,
  `satisfiesRadialImpedanceBVP_iff_eq_cylImpedanceSol`, `satisfiesMeridianGlobalBVP_cylGlobal`,
  `satisfiesAsymptoticA0BVP_cylAsymptoticA0`, `satisfiesAsymptoticA1BVP_cylAsymptoticA1`,
  `satisfiesImpedanceBVP_cylImpedanceSol`, `satisfiesMagPotBVPPlusNonHomog_cylGlobal`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2302.10457v1`), Section 4
(`\label{section 5}`, `main.tex:375--462`) and Appendix B (`\label{Appendix B}`,
`main.tex:695--848`):
* Appendix B, Eqs. (35)--(36) (`\label{operators D & B with hypothesis}`, `main.tex:697--762`):
  `radialOpD`, `radialOpB`, `radialOpD_eq_divergenceForm`, `radialOpB_eq_divergenceForm`,
  `radialOpD_eq_zero_iff_eq_laurent`, `radialConductorODE_and_bounded_iff_eq_mul_besselI`.
* Section 4.2 & Appendix B (`\label{Analytical global solutions}`, `main.tex:405--462, 763--848`):
  `cylConstG1`, `cylConstG2`, `cylGlobalCoeffA`, `cylGlobalCoeffB`, `cylGlobalCoeffC`,
  `cylGlobalAplus`, `cylGlobalAminus`, `cylAsymptoticA0`, `cylAsymptoticA1`,
  `cylSecondOrderAsymptotic`, `cylImpedanceZeta`, `cylImpedanceCoeffA`, `cylImpedanceCoeffB`,
  `cylImpedanceSol`, `besselI_one_gammaWave_mul_ne_zero`, `cylConstG1_ne_zero`,
  `star_besselI_one_mul_cylConstG1`, `cylConstG2_ne_zero`, `cylImpedanceZeta_ne_zero`,
  `cylGlobalCoeffA_eq_besselRatio`.
* Appendix B, Eqs. (37)--(49) (`\label{eqn1 Atheta}`--`\label{transmission condition 2}`,
  `main.tex:713--848`) and Section 3--4 2D/3D reductions (`main.tex:282--294, 364--462`):
  `SatisfiesRadialGlobalBVP`, `satisfiesRadialGlobalBVP_iff_eq_cylGlobal`, `SatisfiesRadialA0BVP`,
  `satisfiesRadialA0BVP_iff_eq_cylAsymptoticA0`, `SatisfiesRadialA1BVP`,
  `satisfiesRadialA1BVP_iff_eq_cylAsymptoticA1`, `SatisfiesRadialImpedanceBVP`,
  `satisfiesRadialImpedanceBVP_iff_eq_cylImpedanceSol`, `satisfiesMeridianGlobalBVP_cylGlobal`,
  `satisfiesAsymptoticA0BVP_cylAsymptoticA0`, `satisfiesAsymptoticA1BVP_cylAsymptoticA1`,
  `satisfiesImpedanceBVP_cylImpedanceSol`, `satisfiesMagPotBVPPlusNonHomog_cylGlobal`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Electromagnetism

open Filter MeasureTheory Set
open scoped Topology

/-! ### Radial Differential Operators and Complete Solution Classifications -/

section RadialOperatorsAndBases

/-- Radial second-order operator
$\mathrm{D}_{\mathrm{rad}} f(r) = f''(r) + \frac{1}{r} f'(r) - \frac{1}{r^2} f(r)$ for axially
invariant orthoradial potentials. -/
noncomputable def radialOpD (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  deriv (deriv f) r + (1 / (r : ℂ)) * deriv f r - (1 / (r : ℂ) ^ 2) * f r
lemma radialOpD_def (f : ℝ → ℂ) (r : ℝ) :
    radialOpD f r = deriv (deriv f) r + (1 / (r : ℂ)) * deriv f r - (1 / (r : ℂ) ^ 2) * f r := rfl
@[grind =] lemma radialOpD_apply (f : ℝ → ℂ) (r : ℝ) :
    radialOpD f r = deriv (deriv f) r + (1 / (r : ℂ)) * deriv f r - (1 / (r : ℂ) ^ 2) * f r := rfl

/-- Radial inward conormal operator
$\mathrm{B}_{\mathrm{rad}} f(r) = -f'(r) - \frac{1}{r} f(r)$ corresponding to the inward normal
$n = (-1, 0)$ on a coaxial cylinder. -/
noncomputable def radialOpB (f : ℝ → ℂ) (r : ℝ) : ℂ :=
  -deriv f r - (1 / (r : ℂ)) * f r
lemma radialOpB_def (f : ℝ → ℂ) (r : ℝ) :
    radialOpB f r = -deriv f r - (1 / (r : ℂ)) * f r := rfl
@[grind =] lemma radialOpB_apply (f : ℝ → ℂ) (r : ℝ) :
    radialOpB f r = -deriv f r - (1 / (r : ℂ)) * f r := rfl

private lemma hasDerivAt_ofReal_id_rad (r : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 r := by
  simpa using (hasDerivAt_id' r).ofReal_comp

private lemma hasDerivAt_one_div_ofReal (r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun ρ : ℝ ↦ (1 : ℂ) / (ρ : ℂ)) (-((1 : ℂ) / (r : ℂ) ^ 2)) r := by
  convert (hasDerivAt_inv hr).ofReal_comp using 1
  · ext ρ; simp [one_div]
  · push_cast; ring

private lemma one_div_mul_deriv_mul_self {f : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hr : r ≠ 0) :
    (1 / (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r = deriv f r + (1 / (r : ℂ)) * f r := by
  have hd : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * f s) (1 * f r + (r : ℂ) * deriv f r) r :=
    (hasDerivAt_ofReal_id_rad r).mul hf.hasDerivAt
  rw [hd.deriv]; field_simp [Complex.ofReal_ne_zero.mpr hr]; ring

/-- Divergence-form representation $\mathrm{B}_{\mathrm{rad}} f(r) = -\frac{1}{r}\partial_r(r f)(r)$
off the rotation axis ($r \ne 0$). -/
theorem radialOpB_eq_divergenceForm {f : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hr : r ≠ 0) :
    radialOpB f r = -(1 / (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) r := by
  rw [neg_mul, one_div_mul_deriv_mul_self hf hr, radialOpB_def]; ring

private lemma hasDerivAt_deriv_add_one_div_mul {f : ℝ → ℂ} {r : ℝ} (hr : r ≠ 0)
    (hf1 : DifferentiableAt ℝ f r) (hf2 : DifferentiableAt ℝ (deriv f) r) :
    HasDerivAt (fun ρ : ℝ ↦ deriv f ρ + (1 / (ρ : ℂ)) * f ρ) (radialOpD f r) r := by
  convert hf2.hasDerivAt.add ((hasDerivAt_one_div_ofReal r hr).mul hf1.hasDerivAt) using 1
  rw [radialOpD_def]; ring

/-- Divergence-form representation
$\mathrm{D}_{\mathrm{rad}} f(r) = \partial_r\bigl(\frac{1}{r}\partial_r(r f)\bigr)(r)$ for $C^2$
radial functions off the rotation axis ($r \ne 0$). -/
theorem radialOpD_eq_divergenceForm {f : ℝ → ℂ} {r : ℝ}
    (hf : ContDiffAt ℝ 2 f r) (hr : r ≠ 0) :
    radialOpD f r =
      deriv (fun ρ : ℝ ↦ (1 / (ρ : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) ρ) r := by
  have hdf : DifferentiableAt ℝ (deriv f) r :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp r
      ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hev : (fun ρ : ℝ ↦ (1 / (ρ : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f s) ρ) =ᶠ[𝓝 r]
      fun ρ : ℝ ↦ deriv f ρ + (1 / (ρ : ℂ)) * f ρ := by
    filter_upwards [hf.eventually (by simp), eventually_ne_nhds hr] with ρ hρ₁ hρ₂
    exact one_div_mul_deriv_mul_self (hρ₁.differentiableAt (by norm_num)) hρ₂
  rw [hev.deriv_eq, (hasDerivAt_deriv_add_one_div_mul hr (hf.differentiableAt (by norm_num))
    hdf).deriv]

/-- Exact bridge from the 2D meridian operator `meridianOpD` on an axially invariant potential
$(r, z) \mapsto f(r)$ to `radialOpD f r`. -/
@[simp]
theorem meridianOpD_comp_fst (f : ℝ → ℂ) (r z : ℝ) :
    meridianOpD (fun p : ℝ × ℝ ↦ f p.1) (r, z) = radialOpD f r := by
  have hz : deriv (fun ζ : ℝ ↦ deriv (fun _ : ℝ ↦ f r) ζ) z = 0 := by simp [deriv_const]
  rw [meridianOpD_def, meridianPartialR_def, radialOpD_def]; dsimp only; rw [hz, add_zero]

/-- Exact bridge from the 2D meridian conormal operator `meridianOpB` with inward normal
$(-1, 0)$ on an axially invariant potential $(r, z) \mapsto f(r)$ to `radialOpB f r`. -/
@[simp]
theorem meridianOpB_neg_one_zero_comp_fst (f : ℝ → ℂ) (r z : ℝ) :
    meridianOpB (fun _ ↦ -1) (fun _ ↦ 0) (fun p : ℝ × ℝ ↦ f p.1) (r, z) = radialOpB f r := by
  rw [meridianOpB_def, meridianPartialR_def, meridianPartialZ_def, radialOpB_def]; simp; ring

/-- Along the vertical cylindrical interface $\xi \mapsto (R_1, \xi)$ parameterized by
`cylinderInterfaceR` and `cylinderInterfaceZ`, `meridianOpB` with `interfaceNormal` reduces to
`radialOpB f R₁`. -/
theorem meridianOpB_interfaceNormal_cylinder (f : ℝ → ℂ) (R₁ ξ : ℝ) :
    meridianOpB
      (fun _ ↦ (interfaceNormal (cylinderInterfaceR R₁) cylinderInterfaceZ ξ).1)
      (fun _ ↦ (interfaceNormal (cylinderInterfaceR R₁) cylinderInterfaceZ ξ).2)
      (fun p : ℝ × ℝ ↦ f p.1) (cylinderInterfaceR R₁ ξ, cylinderInterfaceZ ξ) =
      radialOpB f R₁ := by
  rw [interfaceNormal_cylinder, cylinderInterfaceR_def, cylinderInterfaceZ_def]
  exact meridianOpB_neg_one_zero_comp_fst f R₁ ξ

/-- Every Laurent combination $r \mapsto \frac{r}{2} a + \frac{b}{r}$ is $C^n$ at $r \ne 0$. -/
theorem contDiffAt_laurent {n : WithTop ℕ∞} (a b : ℂ) {r : ℝ} (hr : r ≠ 0) :
    ContDiffAt ℝ n (fun s : ℝ ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)) r := by
  have hid : ContDiffAt ℝ n (fun s : ℝ ↦ (s : ℂ)) r := Complex.ofRealCLM.contDiff.contDiffAt
  have hinv : ContDiffAt ℝ n (fun s : ℝ ↦ ((s⁻¹ : ℝ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r (contDiffAt_id.inv hr)
  have heq : (fun s : ℝ ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)) =
      fun s : ℝ ↦ (a / 2) * (s : ℂ) + b * ((s⁻¹ : ℝ) : ℂ) := by ext s; simp [div_eq_mul_inv]; ring
  rw [heq]; exact (contDiffAt_const.mul hid).add (contDiffAt_const.mul hinv)

/-- Exact evaluation $\mathrm{D}_{\mathrm{rad}}\bigl(\frac{r}{2} a + \frac{b}{r}\bigr) = 0$ for
$r \ne 0$. -/
theorem radialOpD_laurent (a b : ℂ) {r : ℝ} (hr : r ≠ 0) :
    radialOpD (fun s : ℝ ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)) r = 0 := by
  rw [← meridianOpD_comp_fst _ r 0]
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    meridianOpD_mul_fst_add_div_fst (a / 2) b (p := (r, (0 : ℝ))) hr

/-- Exact evaluation $\mathrm{B}_{\mathrm{rad}}\bigl(\frac{r}{2} a + \frac{b}{r}\bigr) = -a$ for
$r \ne 0$. -/
theorem radialOpB_laurent (a b : ℂ) {r : ℝ} (hr : r ≠ 0) :
    radialOpB (fun s : ℝ ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)) r = -a := by
  rw [← meridianOpB_neg_one_zero_comp_fst _ r 0]
  have h := meridianOpB_mul_fst_add_div_fst (fun _ ↦ (-1 : ℝ)) (fun _ ↦ (0 : ℝ)) (a / 2) b
    (p := (r, (0 : ℝ))) hr
  have heq : (fun p : ℝ × ℝ ↦ ((p.1 : ℂ) / 2) * a + b / (p.1 : ℂ)) =
      fun q : ℝ × ℝ ↦ (a / 2) * (q.1 : ℂ) + b / (q.1 : ℂ) := by ext q; ring
  rw [heq, h]; push_cast; ring

/-- Coefficient uniqueness for radial Laurent combinations $\frac{r}{2} a + \frac{b}{r}$ on a
non-empty positive open interval $(R_1, R_2)$ with $0 < R_1 < R_2$. -/
theorem eq_and_eq_of_laurent_eqOn {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {a₁ b₁ a₂ b₂ : ℂ}
    (h : ∀ r ∈ Ioo R₁ R₂,
      ((r : ℂ) / 2) * a₁ + b₁ / (r : ℂ) = ((r : ℂ) / 2) * a₂ + b₂ / (r : ℂ)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  let r₀ : ℝ := (R₁ + R₂) / 2
  have hr₀_mem : r₀ ∈ Ioo R₁ R₂ := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
  have hr₀_pos : 0 < r₀ := hR₁.trans hr₀_mem.1
  have hr₀C : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  have hev : (fun s : ℝ ↦ ((s : ℂ) / 2) * a₁ + b₁ / (s : ℂ)) =ᶠ[𝓝 r₀]
      fun s : ℝ ↦ ((s : ℂ) / 2) * a₂ + b₂ / (s : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr₀_mem] with s hs using h s hs
  have hB : radialOpB (fun s : ℝ ↦ ((s : ℂ) / 2) * a₁ + b₁ / (s : ℂ)) r₀ =
      radialOpB (fun s : ℝ ↦ ((s : ℂ) / 2) * a₂ + b₂ / (s : ℂ)) r₀ := by
    rw [radialOpB_def, radialOpB_def, hev.deriv_eq, h r₀ hr₀_mem]
  rw [radialOpB_laurent a₁ b₁ hr₀_pos.ne', radialOpB_laurent a₂ b₂ hr₀_pos.ne', neg_inj] at hB
  refine ⟨hB, ?_⟩
  have hval := h r₀ hr₀_mem; rw [hB, add_right_inj] at hval; exact (div_left_inj₀ hr₀C).mp hval

/-- Complete $C^2$ radial dielectric kernel classification on $(R_1, R_2)$ ($0 < R_1 < R_2$):
a function $f : \mathbb{R} \to \mathbb{C}$ with $f$ and $f'$ differentiable on $(R_1, R_2)$
satisfies $\mathrm{D}_{\mathrm{rad}} f = 0$ on $(R_1, R_2)$ if and only if
$f(r) = \frac{r}{2} a + \frac{b}{r}$ on $(R_1, R_2)$ for some constants $a, b \in \mathbb{C}$. -/
theorem radialOpD_eq_zero_iff_eq_laurent {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {f : ℝ → ℂ} (hf1 : DifferentiableOn ℝ f (Ioo R₁ R₂))
    (hf2 : DifferentiableOn ℝ (deriv f) (Ioo R₁ R₂)) :
    (∀ r ∈ Ioo R₁ R₂, radialOpD f r = 0) ↔
      ∃ a b : ℂ, ∀ r ∈ Ioo R₁ R₂, f r = ((r : ℂ) / 2) * a + b / (r : ℂ) := by
  constructor
  · intro hD
    let g : ℝ → ℂ := fun ρ ↦ deriv f ρ + (1 / (ρ : ℂ)) * f ρ
    have hg_deriv : ∀ r ∈ Ioo R₁ R₂, HasDerivAt g 0 r := fun r hr ↦
      (hasDerivAt_deriv_add_one_div_mul (hR₁.trans hr.1).ne'
        (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr))
        (hf2.differentiableAt (isOpen_Ioo.mem_nhds hr))).congr_deriv (hD r hr)
    let r₀ : ℝ := (R₁ + R₂) / 2
    have hr₀ : r₀ ∈ Ioo R₁ R₂ := ⟨by dsimp [r₀]; linarith, by dsimp [r₀]; linarith⟩
    let a : ℂ := g r₀
    have hg_const : ∀ r ∈ Ioo R₁ R₂, g r = a := fun r hr ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hg_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hg_deriv s hs).deriv) hr hr₀
    let H : ℝ → ℂ := fun ρ ↦ (ρ : ℂ) * f ρ - ((ρ : ℂ) ^ 2 / 2) * a
    have hH_deriv : ∀ r ∈ Ioo R₁ R₂, HasDerivAt H 0 r := fun r hr ↦ by
      have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hr.1).ne'
      have h1 : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * f ρ) (1 * f r + (r : ℂ) * deriv f r) r :=
        (hasDerivAt_ofReal_id_rad r).mul (hf1.differentiableAt (isOpen_Ioo.mem_nhds hr)).hasDerivAt
      have h2 : HasDerivAt (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2 / 2) * a) ((r : ℂ) * a) r := by
        convert (((hasDerivAt_pow 2 r).ofReal_comp).div_const (2 : ℂ)).mul_const a using 1
        · ext ρ; push_cast; rfl
        · push_cast; ring
      refine (h1.sub h2).congr_deriv ?_
      rw [← hg_const r hr]; dsimp only [g]; field_simp [hr0]; ring
    let b : ℂ := H r₀
    have hH_const : ∀ r ∈ Ioo R₁ R₂, H r = b := fun r hr ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hH_deriv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hH_deriv s hs).deriv) hr hr₀
    refine ⟨a, b, fun r hr ↦ ?_⟩
    have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hr.1).ne'
    apply mul_left_cancel₀ hrC
    calc (r : ℂ) * f r = ((r : ℂ) ^ 2 / 2) * a + b := eq_add_of_sub_eq' (hH_const r hr)
      _ = (r : ℂ) * (((r : ℂ) / 2) * a + b / (r : ℂ)) := by field_simp [hrC]
  · rintro ⟨a, b, hab⟩ r hr
    have hev : f =ᶠ[𝓝 r] fun s : ℝ ↦ ((s : ℂ) / 2) * a + b / (s : ℂ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hr] with s hs using hab s hs
    rw [radialOpD_def, hev.deriv.deriv_eq, hev.deriv_eq, hab r hr, ← radialOpD_def]
    exact radialOpD_laurent a b (hR₁.trans hr.1).ne'

/-- Complete $C^2$ bounded-origin conductor ODE classification on $(0, R_1)$:
for $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$, a function $u : \mathbb{R} \to \mathbb{C}$ with $u$
and $u'$ differentiable on $(0, R_1)$ satisfies
$-\mathrm{D}_{\mathrm{rad}} u(r) + i \omega \sigma \mu_r \mu_0 u(r) = 0$ on $(0, R_1)$ and is
bounded in norm as $r \to 0^+$ if and only if $u(r) = c\,\mathcal{I}_1(\gamma r)$ on $(0, R_1)$
for some constant $c \in \mathbb{C}$. -/
theorem radialConductorODE_and_bounded_iff_eq_mul_besselI
    {ω σ μ_r μ₀ R₁ : ℝ} (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀)
    (hR₁ : 0 < R₁) {u : ℝ → ℂ}
    (hu1 : DifferentiableOn ℝ u (Ioo 0 R₁)) (hu2 : DifferentiableOn ℝ (deriv u) (Ioo 0 R₁)) :
    ((∀ r ∈ Ioo 0 R₁,
        -radialOpD u r + Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * u r = 0) ∧
      IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Ioi 0)) (fun r ↦ ‖u r‖)) ↔
      ∃ c : ℂ, ∀ r ∈ Ioo 0 R₁,
        u r = c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)) := by
  have hβ : 0 < (gammaWave ω σ μ_r μ₀).re := re_gammaWave_pos hω hσ hμr hμ₀
  have hγ_sq : gammaWave ω σ μ_r μ₀ ^ 2 = Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) :=
    gammaWave_sq hω hσ hμr hμ₀
  have hbessel := Complex.radialModifiedBesselODE_and_isBoundedUnder_iff_eq_mul_besselI
    (n := 1) le_rfl hβ hR₁ hu1 hu2
  simp only [Nat.cast_one] at hbessel
  refine Iff.trans (and_congr_left fun _ ↦ forall₂_congr fun r hr ↦ ?_) hbessel
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hr2C : (r : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hrC
  have heq : -radialOpD u r + Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * u r =
      -((r : ℂ) ^ 2 * deriv (deriv u) r + (r : ℂ) * deriv u r -
        (gammaWave ω σ μ_r μ₀ ^ 2 * (r : ℂ) ^ 2 + (1 : ℂ) ^ 2) * u r) / (r : ℂ) ^ 2 := by
    rw [radialOpD_def, hγ_sq]; field_simp [hrC]; ring
  rw [heq, div_eq_zero_iff, or_iff_left hr2C, neg_eq_zero]

end RadialOperatorsAndBases

/-! ### Analytical Constants, Closed-Form Solutions, and Unconditional Non-Vanishing -/

section AnalyticalSolutionsAndNonVanishing

/-- Analytical interface flux constant
$g_1 = \mathcal{I}_1(\gamma R_1) + \gamma R_1 \mathcal{I}_1'(\gamma R_1)$. -/
noncomputable def cylConstG1 (ω σ μ_r μ₀ R₁ : ℝ) : ℂ :=
  Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) +
    (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) *
      deriv (Complex.besselI 1) (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
lemma cylConstG1_def (ω σ μ_r μ₀ R₁ : ℝ) :
    cylConstG1 ω σ μ_r μ₀ R₁ =
      Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) +
        (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) *
          deriv (Complex.besselI 1) (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) := rfl

private lemma besselI_one_add_mul_deriv_eq_mul_besselI_zero (z : ℂ) :
    Complex.besselI 1 z + z * deriv (Complex.besselI 1) z = z * Complex.besselI 0 z := by
  have hd : deriv (Complex.besselI 1) z = (Complex.besselI 0 z + Complex.besselI 2 z) / 2 := by
    have h := Complex.deriv_besselI_int_eq_add_div 1 z; norm_num at h; exact h
  have hrec := Complex.two_mul_self_mul_besselI 1 z
  rw [show (1 : ℂ) - 1 = 0 by ring, show (1 : ℂ) + 1 = 2 by ring] at hrec
  rw [hd]; linear_combination hrec / 2

/-- Bessel recurrence reduction $g_1 = \gamma R_1\,\mathcal{I}_0(\gamma R_1)$. -/
theorem cylConstG1_eq_mul_besselI_zero (ω σ μ_r μ₀ R₁ : ℝ) :
    cylConstG1 ω σ μ_r μ₀ R₁ =
      (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) *
        Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) := by
  rw [cylConstG1_def]; exact besselI_one_add_mul_deriv_eq_mul_besselI_zero _

/-- Analytical transmission denominator constant
$g_2 = R_1 \mu_r\,\mathcal{I}_1(\gamma R_1) - g_1 \frac{R_1^2 - R_2^2}{2 R_1}$. -/
noncomputable def cylConstG2 (ω σ μ_r μ₀ R₁ R₂ : ℝ) : ℂ :=
  (R₁ : ℂ) * (μ_r : ℂ) * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) -
    cylConstG1 ω σ μ_r μ₀ R₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ)))
lemma cylConstG2_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) :
    cylConstG2 ω σ μ_r μ₀ R₁ R₂ =
      (R₁ : ℂ) * (μ_r : ℂ) * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) -
        cylConstG1 ω σ μ_r μ₀ R₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) := rfl

/-- Global dielectric linear-term coefficient $a = \frac{k}{R_1}\frac{g_1}{g_2}$. -/
noncomputable def cylGlobalCoeffA (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) : ℂ :=
  (k / (R₁ : ℂ)) * (cylConstG1 ω σ μ_r μ₀ R₁ / cylConstG2 ω σ μ_r μ₀ R₁ R₂)
lemma cylGlobalCoeffA_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) :
    cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k =
      (k / (R₁ : ℂ)) * (cylConstG1 ω σ μ_r μ₀ R₁ / cylConstG2 ω σ μ_r μ₀ R₁ R₂) := rfl

/-- Global dielectric singular-term coefficient $b = k - a \frac{R_2^2}{2}$. -/
noncomputable def cylGlobalCoeffB (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) : ℂ :=
  k - cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k * (((R₂ ^ 2 : ℝ) : ℂ) / 2)
lemma cylGlobalCoeffB_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) :
    cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k =
      k - cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k * (((R₂ ^ 2 : ℝ) : ℂ) / 2) := rfl

/-- Global ferromagnetic Bessel amplitude coefficient
$c = \mathcal{I}_1(\gamma R_1)^{-1}\frac{R_1^2 - R_2^2}{2 R_1} a +
\frac{k}{R_1}\mathcal{I}_1(\gamma R_1)^{-1}$. -/
noncomputable def cylGlobalCoeffC (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) : ℂ :=
  ((Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))⁻¹ *
    (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ)))) *
    cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
    (k / (R₁ : ℂ)) * (Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))⁻¹
lemma cylGlobalCoeffC_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) :
    cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k =
      ((Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))⁻¹ *
        (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ)))) *
        cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
        (k / (R₁ : ℂ)) * (Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))⁻¹ := rfl

/-- Analytical global dielectric radial potential $A^+(r) = \frac{r}{2} a + \frac{b}{r}$. -/
noncomputable def cylGlobalAplus (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ) / 2) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
    cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k / (r : ℂ)
lemma cylGlobalAplus_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r =
      ((r : ℂ) / 2) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
        cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k / (r : ℂ) := rfl
@[grind =] lemma cylGlobalAplus_apply (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r =
      ((r : ℂ) / 2) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
        cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k / (r : ℂ) := rfl

/-- Analytical global ferromagnetic radial potential $A^-(r) = \mathcal{I}_1(\gamma r)\,c$. -/
noncomputable def cylGlobalAminus (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)) * cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k
lemma cylGlobalAminus_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k r =
      Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)) *
        cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k := rfl
@[grind =] lemma cylGlobalAminus_apply (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k r =
      Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)) *
        cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k := rfl

/-- Leading-order asymptotic linear coefficient $a_0 = 0$. -/
def cylAsymptoticCoeffA0 : ℂ := 0
lemma cylAsymptoticCoeffA0_def : cylAsymptoticCoeffA0 = 0 := rfl
@[simp, grind =] lemma cylAsymptoticCoeffA0_eq_zero : cylAsymptoticCoeffA0 = 0 := rfl

/-- Leading-order asymptotic singular coefficient $b_0 = k$. -/
def cylAsymptoticCoeffB0 (k : ℂ) : ℂ := k
lemma cylAsymptoticCoeffB0_def (k : ℂ) : cylAsymptoticCoeffB0 k = k := rfl
@[simp, grind =] lemma cylAsymptoticCoeffB0_apply (k : ℂ) : cylAsymptoticCoeffB0 k = k := rfl

/-- Leading-order dielectric radial asymptotic solution $A_0^+(r) = \frac{k}{r}$. -/
noncomputable def cylAsymptoticA0 (k : ℂ) (r : ℝ) : ℂ := k / (r : ℂ)
lemma cylAsymptoticA0_def (k : ℂ) (r : ℝ) : cylAsymptoticA0 k r = k / (r : ℂ) := rfl
@[grind =] lemma cylAsymptoticA0_apply (k : ℂ) (r : ℝ) : cylAsymptoticA0 k r = k / (r : ℂ) := rfl

/-- Decomposition $A_0^+(r) = \frac{r}{2} a_0 + \frac{b_0}{r}$ with $a_0 = 0$ and $b_0 = k$. -/
theorem cylAsymptoticA0_eq_laurent (k : ℂ) (r : ℝ) :
    cylAsymptoticA0 k r =
      ((r : ℂ) / 2) * cylAsymptoticCoeffA0 + cylAsymptoticCoeffB0 k / (r : ℂ) := by
  simp [cylAsymptoticA0_def]

/-- First-order asymptotic linear coefficient $a_1 = \frac{k}{R_1}$. -/
noncomputable def cylAsymptoticCoeffA1 (R₁ : ℝ) (k : ℂ) : ℂ := k / (R₁ : ℂ)
lemma cylAsymptoticCoeffA1_def (R₁ : ℝ) (k : ℂ) : cylAsymptoticCoeffA1 R₁ k = k / (R₁ : ℂ) := rfl
@[grind =] lemma cylAsymptoticCoeffA1_apply (R₁ : ℝ) (k : ℂ) :
    cylAsymptoticCoeffA1 R₁ k = k / (R₁ : ℂ) := rfl

/-- First-order asymptotic singular coefficient $b_1 = -\frac{k R_2^2}{2 R_1}$. -/
noncomputable def cylAsymptoticCoeffB1 (R₁ R₂ : ℝ) (k : ℂ) : ℂ :=
  -(k * ((R₂ ^ 2 : ℝ) : ℂ)) / (2 * (R₁ : ℂ))
lemma cylAsymptoticCoeffB1_def (R₁ R₂ : ℝ) (k : ℂ) :
    cylAsymptoticCoeffB1 R₁ R₂ k = -(k * ((R₂ ^ 2 : ℝ) : ℂ)) / (2 * (R₁ : ℂ)) := rfl
@[grind =] lemma cylAsymptoticCoeffB1_apply (R₁ R₂ : ℝ) (k : ℂ) :
    cylAsymptoticCoeffB1 R₁ R₂ k = -(k * ((R₂ ^ 2 : ℝ) : ℂ)) / (2 * (R₁ : ℂ)) := rfl

/-- First-order dielectric radial corrector $A_1^+(r) = \frac{r}{2} a_1 + \frac{b_1}{r}$. -/
noncomputable def cylAsymptoticA1 (R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ) / 2) * cylAsymptoticCoeffA1 R₁ k + cylAsymptoticCoeffB1 R₁ R₂ k / (r : ℂ)
lemma cylAsymptoticA1_def (R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylAsymptoticA1 R₁ R₂ k r =
      ((r : ℂ) / 2) * cylAsymptoticCoeffA1 R₁ k + cylAsymptoticCoeffB1 R₁ R₂ k / (r : ℂ) := rfl
@[grind =] lemma cylAsymptoticA1_apply (R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylAsymptoticA1 R₁ R₂ k r =
      ((r : ℂ) / 2) * cylAsymptoticCoeffA1 R₁ k + cylAsymptoticCoeffB1 R₁ R₂ k / (r : ℂ) := rfl

/-- Second-order dielectric radial asymptotic approximation
$A_0^+(r) + \frac{\varepsilon}{\hat{\alpha}} A_1^+(r)$. -/
noncomputable def cylSecondOrderAsymptotic (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  cylAsymptoticA0 k r + ((ε : ℂ) / alphaHat) * cylAsymptoticA1 R₁ R₂ k r
lemma cylSecondOrderAsymptotic_def (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylSecondOrderAsymptotic ε R₁ R₂ k r =
      cylAsymptoticA0 k r + ((ε : ℂ) / alphaHat) * cylAsymptoticA1 R₁ R₂ k r := rfl
@[grind =] lemma cylSecondOrderAsymptotic_apply (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylSecondOrderAsymptotic ε R₁ R₂ k r =
      cylAsymptoticA0 k r + ((ε : ℂ) / alphaHat) * cylAsymptoticA1 R₁ R₂ k r := rfl

/-- Explicit closed form
$A_0^+(r) + \frac{\varepsilon}{\hat{\alpha}} A_1^+(r) =
\frac{k}{r} + \frac{\varepsilon}{\hat{\alpha}}\bigl(\frac{k}{R_1}\frac{r}{2} -
\frac{k R_2^2}{2 R_1}\frac{1}{r}\bigr)$. -/
theorem cylSecondOrderAsymptotic_eq_closedForm (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylSecondOrderAsymptotic ε R₁ R₂ k r =
      k / (r : ℂ) + ((ε : ℂ) / alphaHat) *
        ((k / (R₁ : ℂ)) * ((r : ℂ) / 2) -
          ((k * ((R₂ ^ 2 : ℝ) : ℂ)) / (2 * (R₁ : ℂ))) * (1 / (r : ℂ))) := by
  rw [cylSecondOrderAsymptotic_def, cylAsymptoticA0_def, cylAsymptoticA1_def,
    cylAsymptoticCoeffA1_def, cylAsymptoticCoeffB1_def]; ring

/-- Impedance denominator constant
$\zeta^\varepsilon = \frac{\varepsilon}{\hat{\alpha}}(R_2^2 - R_1^2) + 2 R_1$. -/
noncomputable def cylImpedanceZeta (ε R₁ R₂ : ℝ) : ℂ :=
  ((ε : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) + 2 * (R₁ : ℂ)
lemma cylImpedanceZeta_def (ε R₁ R₂ : ℝ) :
    cylImpedanceZeta ε R₁ R₂ =
      ((ε : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) + 2 * (R₁ : ℂ) := rfl

/-- Impedance linear-term coefficient
$a_2^\varepsilon = \frac{\varepsilon}{\hat{\alpha}}\frac{2 k}{\zeta^\varepsilon}$. -/
noncomputable def cylImpedanceCoeffA (ε R₁ R₂ : ℝ) (k : ℂ) : ℂ :=
  ((ε : ℂ) / alphaHat) * (2 * k / cylImpedanceZeta ε R₁ R₂)
lemma cylImpedanceCoeffA_def (ε R₁ R₂ : ℝ) (k : ℂ) :
    cylImpedanceCoeffA ε R₁ R₂ k =
      ((ε : ℂ) / alphaHat) * (2 * k / cylImpedanceZeta ε R₁ R₂) := rfl

/-- Impedance singular-term coefficient
$b_2^\varepsilon = k - a_2^\varepsilon \frac{R_2^2}{2}$. -/
noncomputable def cylImpedanceCoeffB (ε R₁ R₂ : ℝ) (k : ℂ) : ℂ :=
  k - cylImpedanceCoeffA ε R₁ R₂ k * (((R₂ ^ 2 : ℝ) : ℂ) / 2)
lemma cylImpedanceCoeffB_def (ε R₁ R₂ : ℝ) (k : ℂ) :
    cylImpedanceCoeffB ε R₁ R₂ k =
      k - cylImpedanceCoeffA ε R₁ R₂ k * (((R₂ ^ 2 : ℝ) : ℂ) / 2) := rfl

/-- Analytical radial Leontovich impedance solution
$A_1^\varepsilon(r) = \frac{r}{2} a_2^\varepsilon + \frac{b_2^\varepsilon}{r}$. -/
noncomputable def cylImpedanceSol (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) : ℂ :=
  ((r : ℂ) / 2) * cylImpedanceCoeffA ε R₁ R₂ k + cylImpedanceCoeffB ε R₁ R₂ k / (r : ℂ)
lemma cylImpedanceSol_def (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylImpedanceSol ε R₁ R₂ k r =
      ((r : ℂ) / 2) * cylImpedanceCoeffA ε R₁ R₂ k +
        cylImpedanceCoeffB ε R₁ R₂ k / (r : ℂ) := rfl
@[grind =] lemma cylImpedanceSol_apply (ε R₁ R₂ : ℝ) (k : ℂ) (r : ℝ) :
    cylImpedanceSol ε R₁ R₂ k r =
      ((r : ℂ) / 2) * cylImpedanceCoeffA ε R₁ R₂ k +
        cylImpedanceCoeffB ε R₁ R₂ k / (r : ℂ) := rfl

/-- Factored difference $A^+(r) - A_0^+(r) = \frac{r^2 - R_2^2}{2 r}\,a$ for $r \ne 0$. -/
theorem cylGlobalAplus_sub_cylAsymptoticA0 (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r - cylAsymptoticA0 k r =
      (((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ))) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [cylGlobalAplus_def, cylGlobalCoeffB_def, cylAsymptoticA0_def]; push_cast
  field_simp [hrC]; ring

/-- Factored difference $A_1^\varepsilon(r) - A_0^+(r) = \frac{r^2 - R_2^2}{2 r}\,a_2^\varepsilon$
for $r \ne 0$. -/
theorem cylImpedanceSol_sub_cylAsymptoticA0 (ε R₁ R₂ : ℝ) (k : ℂ) {r : ℝ} (hr : r ≠ 0) :
    cylImpedanceSol ε R₁ R₂ k r - cylAsymptoticA0 k r =
      (((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ))) * cylImpedanceCoeffA ε R₁ R₂ k := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  rw [cylImpedanceSol_def, cylImpedanceCoeffB_def, cylAsymptoticA0_def]; push_cast
  field_simp [hrC]; ring

/-- Factored form $A_1^+(r) = \frac{r^2 - R_2^2}{2 r}\,a_1$ for $r \ne 0$ and $R_1 \ne 0$. -/
theorem cylAsymptoticA1_eq_mul_coeffA1 {R₁ : ℝ} (hR₁ : R₁ ≠ 0) (R₂ : ℝ) (k : ℂ) {r : ℝ}
    (hr : r ≠ 0) :
    cylAsymptoticA1 R₁ R₂ k r =
      (((r ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (r : ℂ))) * cylAsymptoticCoeffA1 R₁ k := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁
  rw [cylAsymptoticA1_def, cylAsymptoticCoeffA1_def, cylAsymptoticCoeffB1_def]
  push_cast; field_simp [hrC, hR₁C]; ring

private lemma besselI_gammaWave_mul_ne_zero_aux {ν ω σ μ_r μ₀ R₁ : ℝ}
    (hν : -1 < ν) (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    Complex.besselI (ν : ℂ) (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) ≠ 0 := by
  let z : ℂ := gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)
  have hγ_re : 0 < (gammaWave ω σ μ_r μ₀).re := re_gammaWave_pos hω hσ hμr hμ₀
  have hz_ne : z ≠ 0 := mul_ne_zero (fun h0 ↦ by simp [h0] at hγ_re)
    (Complex.ofReal_ne_zero.mpr hR₁.ne')
  have hcpow_ne : (z / 2) ^ (ν : ℂ) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero (div_ne_zero hz_ne two_ne_zero)]; exact Complex.exp_ne_zero _
  have hsq : (z / 2) ^ 2 = Complex.I * ((ω * σ * μ_r * μ₀ * R₁ ^ 2 / 4 : ℝ) : ℂ) := by
    dsimp [z]
    calc (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ) / 2) ^ 2
        = gammaWave ω σ μ_r μ₀ ^ 2 * (R₁ : ℂ) ^ 2 / 4 := by ring
      _ = Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * (R₁ : ℂ) ^ 2 / 4 := by
          rw [gammaWave_sq hω hσ hμr hμ₀]
      _ = Complex.I * ((ω * σ * μ_r * μ₀ * R₁ ^ 2 / 4 : ℝ) : ℂ) := by push_cast; ring
  have him_ne : ((z / 2) ^ 2).im ≠ 0 := by
    have hpos : 0 < ω * σ * μ_r * μ₀ * R₁ ^ 2 / 4 := by positivity
    rw [hsq, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linarith
  rw [Complex.besselI_def]
  exact mul_ne_zero hcpow_ne (Complex.regularizedHGFun_zero_singleton_ne_zero_of_im_ne_zero hν
    him_ne)

/-- Unconditional non-vanishing $\mathcal{I}_1(\gamma R_1) \ne 0$ for all positive physical
parameters $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$. -/
theorem besselI_one_gammaWave_mul_ne_zero {ω σ μ_r μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) ≠ 0 := by
  simpa using besselI_gammaWave_mul_ne_zero_aux (ν := 1) (by norm_num) hω hσ hμr hμ₀ hR₁

/-- Unconditional non-vanishing $\mathcal{I}_0(\gamma R_1) \ne 0$ for all positive physical
parameters $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$. -/
theorem besselI_zero_gammaWave_mul_ne_zero {ω σ μ_r μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) ≠ 0 := by
  simpa using besselI_gammaWave_mul_ne_zero_aux (ν := 0) (by norm_num) hω hσ hμr hμ₀ hR₁

/-- Unconditional non-vanishing $g_1 \ne 0$ for all positive physical parameters
$\omega, \sigma, \mu_r, \mu_0, R_1 > 0$. -/
theorem cylConstG1_ne_zero {ω σ μ_r μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    cylConstG1 ω σ μ_r μ₀ R₁ ≠ 0 := by
  have hγ_re : 0 < (gammaWave ω σ μ_r μ₀).re := re_gammaWave_pos hω hσ hμr hμ₀
  have hγ_ne : gammaWave ω σ μ_r μ₀ ≠ 0 := fun h0 ↦ by simp [h0] at hγ_re
  rw [cylConstG1_eq_mul_besselI_zero]
  exact mul_ne_zero (mul_ne_zero hγ_ne (Complex.ofReal_ne_zero.mpr hR₁.ne'))
    (besselI_zero_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁)

private lemma hasDerivAt_besselI_int_comp_mul (n : ℤ) (β : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.besselI (n : ℂ) (β * (s : ℂ)))
      (β * deriv (Complex.besselI (n : ℂ)) (β * (r : ℂ))) r := by
  have hlin : HasDerivAt (fun s : ℝ ↦ β * (s : ℂ)) β r := by
    simpa using (hasDerivAt_ofReal_id_rad r).const_mul β
  exact (((Complex.hasDerivAt_besselI_int n (β * (r : ℂ))).congr_deriv
    (Complex.deriv_besselI_int_eq_add_div n (β * (r : ℂ))).symm).comp r hlin).congr_deriv
    (mul_comm _ _)

private lemma hasDerivAt_mul_besselI_one_mul (β : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.besselI 1 (β * (s : ℂ)))
      ((r : ℂ) * β * Complex.besselI 0 (β * (r : ℂ))) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ Complex.besselI 1 (β * (s : ℂ)))
      (β * deriv (Complex.besselI 1) (β * (r : ℂ))) r := by
    simpa using hasDerivAt_besselI_int_comp_mul 1 β r
  refine ((hasDerivAt_ofReal_id_rad r).mul h1).congr_deriv ?_
  calc 1 * Complex.besselI 1 (β * (r : ℂ)) +
        (r : ℂ) * (β * deriv (Complex.besselI 1) (β * (r : ℂ)))
      = Complex.besselI 1 (β * (r : ℂ)) +
          (β * (r : ℂ)) * deriv (Complex.besselI 1) (β * (r : ℂ)) := by ring
    _ = (β * (r : ℂ)) * Complex.besselI 0 (β * (r : ℂ)) :=
        besselI_one_add_mul_deriv_eq_mul_besselI_zero (β * (r : ℂ))
    _ = (r : ℂ) * β * Complex.besselI 0 (β * (r : ℂ)) := by ring

private lemma hasDerivAt_besselI_zero_mul (β : ℂ) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ β * Complex.besselI 0 (β * (s : ℂ)))
      (β ^ 2 * Complex.besselI 1 (β * (r : ℂ))) r := by
  have h0 : HasDerivAt (fun s : ℝ ↦ Complex.besselI 0 (β * (s : ℂ)))
      (β * deriv (Complex.besselI 0) (β * (r : ℂ))) r := by
    simpa using hasDerivAt_besselI_int_comp_mul 0 β r
  have hd0 : deriv (Complex.besselI 0) (β * (r : ℂ)) = Complex.besselI 1 (β * (r : ℂ)) := by
    have h := Complex.deriv_besselI_int_eq_add_div 0 (β * (r : ℂ))
    have hneg : Complex.besselI (-1 : ℂ) (β * (r : ℂ)) = Complex.besselI 1 (β * (r : ℂ)) := by
      simpa using Complex.besselI_neg_int 1 (β * (r : ℂ))
    simp only [Int.cast_zero, zero_sub, zero_add] at h
    rw [h, hneg]; ring
  refine (h0.const_mul β).congr_deriv ?_; rw [hd0]; ring

/-- **Kelvin--Bessel radial energy identity** on $[0, R_1]$: for $\omega, \sigma, \mu_r, \mu_0 > 0$
and $R_1 \in \mathbb{R}$, with $\varphi(r) = \mathcal{I}_1(\gamma r)$,
$$\overline{\varphi(R_1)}\, g_1 =
\int_0^{R_1} r\,\|\gamma \mathcal{I}_0(\gamma r)\|^2\,\mathrm{d}r +
i \omega \sigma \mu_r \mu_0 \int_0^{R_1} r\,\|\varphi(r)\|^2\,\mathrm{d}r.$$ -/
theorem star_besselI_one_mul_cylConstG1 {ω σ μ_r μ₀ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (R₁ : ℝ) :
    star (Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))) *
        cylConstG1 ω σ μ_r μ₀ R₁ =
      ((∫ r in (0 : ℝ)..R₁,
          r * ‖gammaWave ω σ μ_r μ₀ *
            Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (r : ℂ))‖ ^ 2 : ℝ) : ℂ) +
        Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) *
          ((∫ r in (0 : ℝ)..R₁,
              r * ‖Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ))‖ ^ 2 : ℝ) : ℂ) := by
  let γ : ℂ := gammaWave ω σ μ_r μ₀
  let φ : ℝ → ℂ := fun r ↦ Complex.besselI 1 (γ * (r : ℂ))
  let ψ : ℝ → ℂ := fun r ↦ γ * Complex.besselI 0 (γ * (r : ℂ))
  let W : ℝ → ℂ := fun r ↦ star ((r : ℂ) * φ r) * ψ r
  let f₀ : ℝ → ℝ := fun r ↦ r * ‖ψ r‖ ^ 2
  let f₁ : ℝ → ℝ := fun r ↦ r * ‖φ r‖ ^ 2
  have hφ_cont : Continuous φ := by
    rw [show φ = fun r : ℝ ↦ Complex.besselI ((1 : ℤ) : ℂ) (γ * (r : ℂ)) by simp [φ]]
    exact (Complex.differentiable_besselI_int 1).continuous.comp (by fun_prop)
  have hψ_cont : Continuous ψ := by
    rw [show ψ = fun r : ℝ ↦ γ * Complex.besselI ((0 : ℤ) : ℂ) (γ * (r : ℂ)) by simp [ψ]]
    exact continuous_const.mul
      ((Complex.differentiable_besselI_int 0).continuous.comp (by fun_prop))
  have hW_deriv : ∀ r : ℝ,
      HasDerivAt W ((f₀ r : ℂ) + Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * (f₁ r : ℂ)) r := by
    intro r
    have hdF : HasDerivAt (fun s : ℝ ↦ star ((s : ℂ) * φ s)) (star ((r : ℂ) * ψ r)) r :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt r
        (by simpa [φ, ψ, mul_assoc] using hasDerivAt_mul_besselI_one_mul γ r)
    refine (hdF.mul (hasDerivAt_besselI_zero_mul γ r)).congr_deriv ?_
    have hnorm : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hstar_r : ∀ z : ℂ, star ((r : ℂ) * z) = (r : ℂ) * star z := fun z ↦ by
      rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.star_def]
    dsimp only [f₀, f₁]
    rw [hstar_r (ψ r), hstar_r (φ r), gammaWave_sq hω hσ hμr hμ₀]
    calc (r : ℂ) * star (ψ r) * ψ r +
          (r : ℂ) * star (φ r) * (Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * φ r)
        = (r : ℂ) * (star (ψ r) * ψ r) +
            Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * ((r : ℂ) * (star (φ r) * φ r)) := by ring
      _ = ((r * ‖ψ r‖ ^ 2 : ℝ) : ℂ) +
            Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * ((r * ‖φ r‖ ^ 2 : ℝ) : ℂ) := by
          rw [hnorm, hnorm]; push_cast; ring
  have hint0 : IntervalIntegrable (fun r : ℝ ↦ (f₀ r : ℂ)) volume 0 R₁ :=
    (Complex.continuous_ofReal.comp
      (continuous_id.mul (hψ_cont.norm.pow 2))).intervalIntegrable 0 R₁
  have hint1 : IntervalIntegrable
      (fun r : ℝ ↦ Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * (f₁ r : ℂ)) volume 0 R₁ :=
    (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.mul (hφ_cont.norm.pow 2)))).intervalIntegrable 0 R₁
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hW_deriv r)
    (hint0.add hint1)
  have hWR1 : W R₁ = star (φ R₁) * cylConstG1 ω σ μ_r μ₀ R₁ := by
    dsimp only [W, ψ, φ, γ]
    rw [cylConstG1_eq_mul_besselI_zero, Complex.star_def, map_mul, Complex.conj_ofReal,
      ← Complex.star_def]; ring
  rw [show W 0 = 0 by simp [W, φ], sub_zero, hWR1, intervalIntegral.integral_add hint0 hint1,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal] at hftc
  exact hftc.symm

private lemma cylConstG2_mul_star_besselI_one_eq (ω σ μ_r μ₀ R₁ R₂ : ℝ) :
    let φ₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
    cylConstG2 ω σ μ_r μ₀ R₁ R₂ * star φ₁ =
      ((R₁ * μ_r * ‖φ₁‖ ^ 2 : ℝ) : ℂ) +
        (((R₂ ^ 2 - R₁ ^ 2) / (2 * R₁) : ℝ) : ℂ) * (star φ₁ * cylConstG1 ω σ μ_r μ₀ R₁) := by
  dsimp only; set φ₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
  have hnorm_φ₁ : φ₁ * star φ₁ = ((‖φ₁‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [cylConstG2_def]
  calc ((R₁ : ℂ) * (μ_r : ℂ) * φ₁ -
          cylConstG1 ω σ μ_r μ₀ R₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ)))) * star φ₁
      = (R₁ : ℂ) * (μ_r : ℂ) * (φ₁ * star φ₁) +
          ((-((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ)) / (2 * (R₁ : ℂ))) *
            (star φ₁ * cylConstG1 ω σ μ_r μ₀ R₁) := by ring
    _ = ((R₁ * μ_r * ‖φ₁‖ ^ 2 : ℝ) : ℂ) +
          (((R₂ ^ 2 - R₁ ^ 2) / (2 * R₁) : ℝ) : ℂ) * (star φ₁ * cylConstG1 ω σ μ_r μ₀ R₁) := by
        rw [hnorm_φ₁]; push_cast; ring

/-- Strict positivity $\mathrm{Re}\bigl(g_2\,\overline{\mathcal{I}_1(\gamma R_1)}\bigr) > 0$ for all
$\omega, \sigma, \mu_r, \mu_0, R_1 > 0$ and $R_1 < R_2$. -/
theorem re_cylConstG2_mul_star_besselI_one_pos {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    0 < (cylConstG2 ω σ μ_r μ₀ R₁ R₂ *
      star (Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))).re := by
  let γ : ℂ := gammaWave ω σ μ_r μ₀
  let φ₁ : ℂ := Complex.besselI 1 (γ * (R₁ : ℂ))
  have hφ₁_pos : 0 < ‖φ₁‖ ^ 2 :=
    sq_pos_of_pos (norm_pos_iff.mpr (besselI_one_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁))
  have hI₀_nonneg : 0 ≤ ∫ r in (0 : ℝ)..R₁, r * ‖γ * Complex.besselI 0 (γ * (r : ℂ))‖ ^ 2 :=
    intervalIntegral.integral_nonneg hR₁.le fun r hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  rw [cylConstG2_mul_star_besselI_one_eq, star_besselI_one_mul_cylConstG1 hω hσ hμr hμ₀ R₁]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, sub_zero, add_zero]
  have hgeom : 0 ≤ (R₂ ^ 2 - R₁ ^ 2) / (2 * R₁) :=
    div_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith) hR.le)) (by positivity)
  linarith [show 0 < R₁ * μ_r * ‖φ₁‖ ^ 2 by positivity, mul_nonneg hgeom hI₀_nonneg]

/-- Strict positivity $\mathrm{Im}\bigl(g_2\,\overline{\mathcal{I}_1(\gamma R_1)}\bigr) > 0$ (and
equivalently $\mathrm{Im}\bigl(\overline{g_2}\,\mathcal{I}_1(\gamma R_1)\bigr) < 0$) for all
$\omega, \sigma, \mu_r, \mu_0, R_1 > 0$ and $R_1 < R_2$. -/
theorem im_cylConstG2_mul_star_besselI_one_pos {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    0 < (cylConstG2 ω σ μ_r μ₀ R₁ R₂ *
      star (Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))).im := by
  let γ : ℂ := gammaWave ω σ μ_r μ₀
  let φ : ℝ → ℂ := fun r ↦ Complex.besselI 1 (γ * (r : ℂ))
  have hφ_cont : Continuous φ := by
    rw [show φ = fun r : ℝ ↦ Complex.besselI ((1 : ℤ) : ℂ) (γ * (r : ℂ)) by simp [φ]]
    exact (Complex.differentiable_besselI_int 1).continuous.comp (by fun_prop)
  have hφR₁_pos : 0 < ‖φ R₁‖ :=
    norm_pos_iff.mpr (besselI_one_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁)
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff.mp <|
    hφ_cont.norm.continuousAt.eventually (lt_mem_nhds (half_lt_self hφR₁_pos))
  let a : ℝ := max (R₁ / 2) (R₁ - δ / 2)
  have ha_pos : 0 < a := lt_of_lt_of_le (half_pos hR₁) (le_max_left _ _)
  have ha_lt : a < R₁ := max_lt (half_lt_self hR₁) (by linarith)
  have hf_cont : Continuous (fun r : ℝ ↦ r * ‖φ r‖ ^ 2) := continuous_id.mul (hφ_cont.norm.pow 2)
  have hnonneg_0a : 0 ≤ ∫ r in (0 : ℝ)..a, r * ‖φ r‖ ^ 2 :=
    intervalIntegral.integral_nonneg ha_pos.le fun r hr ↦ mul_nonneg hr.1 (sq_nonneg _)
  have hpos_aR₁ : 0 < ∫ r in a..R₁, r * ‖φ r‖ ^ 2 := by
    let c : ℝ := a * (‖φ R₁‖ / 2) ^ 2
    have hlow : ∀ r ∈ Icc a R₁, c ≤ r * ‖φ r‖ ^ 2 := fun r hr ↦ by
      have hdist : dist r R₁ < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hr.2)]
        linarith [hr.1, le_max_right (R₁ / 2) (R₁ - δ / 2)]
      have hsq : (‖φ R₁‖ / 2) ^ 2 ≤ ‖φ r‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (φ r)]) (hδ_ball hdist).le
      exact mul_le_mul hr.1 hsq (sq_nonneg _) (ha_pos.le.trans hr.1)
    have hmono := intervalIntegral.integral_mono_on ha_lt.le
      (intervalIntegrable_const (μ := volume) (c := c)) (hf_cont.intervalIntegrable a R₁) hlow
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    exact lt_of_lt_of_le (mul_pos (sub_pos.mpr ha_lt) (by dsimp [c]; positivity)) hmono
  have hI₁_pos : 0 < ∫ r in (0 : ℝ)..R₁, r * ‖φ r‖ ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable 0 a)
      (hf_cont.intervalIntegrable a R₁)]; linarith
  rw [cylConstG2_mul_star_besselI_one_eq, star_besselI_one_mul_cylConstG1 hω hσ hμr hμ₀ R₁]
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, zero_mul, mul_zero, one_mul, add_zero, zero_add]
  have hgeom : 0 < (R₂ ^ 2 - R₁ ^ 2) / (2 * R₁) :=
    div_pos (sub_pos.mpr (sq_lt_sq' (by linarith) hR)) (by positivity)
  positivity

/-- Unconditional non-vanishing $g_2 \ne 0$ for all $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$ and
$R_1 < R_2$. -/
theorem cylConstG2_ne_zero {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    cylConstG2 ω σ μ_r μ₀ R₁ R₂ ≠ 0 := fun h0 ↦ by
  have hpos := re_cylConstG2_mul_star_besselI_one_pos hω hσ hμr hμ₀ hR₁ hR
  rw [h0, zero_mul, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Real part of the impedance denominator:
$\mathrm{Re}\,\zeta^\varepsilon = 2 R_1 + \varepsilon (R_2^2 - R_1^2)$. -/
theorem re_cylImpedanceZeta (ε R₁ R₂ : ℝ) :
    (cylImpedanceZeta ε R₁ R₂).re = 2 * R₁ + ε * (R₂ ^ 2 - R₁ ^ 2) := by
  rw [cylImpedanceZeta_def, div_eq_mul_one_div (ε : ℂ) alphaHat, one_div_alphaHat,
    show (2 : ℂ) * (R₁ : ℂ) = ((2 * R₁ : ℝ) : ℂ) by push_cast; ring]
  simp only [Complex.add_re, Complex.mul_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im]; ring

/-- Unconditional non-vanishing $\zeta^\varepsilon \ne 0$ for $0 < R_1 < R_2$ and
$\varepsilon \ge 0$. -/
theorem cylImpedanceZeta_ne_zero {ε R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hε : 0 ≤ ε) :
    cylImpedanceZeta ε R₁ R₂ ≠ 0 := fun h0 ↦ by
  have hre := re_cylImpedanceZeta ε R₁ R₂; rw [h0, Complex.zero_re] at hre
  linarith [mul_nonneg hε (sub_nonneg.mpr (sq_le_sq' (by linarith) hR.le))]

private lemma cylConstG2_eq_mul_besselRatio_denom {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) :
    let I₀ : ℂ := Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
    let I₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
    cylConstG2 ω σ μ_r μ₀ R₁ R₂ =
      ((μ_r : ℂ) * I₁ / 2) *
        (2 * (R₁ : ℂ) + ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) *
          ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) * (I₀ / I₁)) := by
  dsimp only
  have hI₁ := besselI_one_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁
  have hμrC : (μ_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμr.ne'
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  rw [cylConstG2_def, cylConstG1_eq_mul_besselI_zero, ← gammaWave_div_mu_r hω hσ hμr hμ₀]
  set I₀ : ℂ := Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
  set I₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
  push_cast; field_simp [hI₁, hμrC, hR₁C]; ring

/-- Non-vanishing of the Bessel-ratio denominator
$2 R_1 + \frac{\varepsilon}{\hat{\alpha}}(R_2^2 - R_1^2)\frac{\mathcal{I}_0(\gamma R_1)}
{\mathcal{I}_1(\gamma R_1)}$ for all $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$ and $R_1 < R_2$. -/
theorem besselRatio_denom_ne_zero {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂) :
    let ρ : ℂ := Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) /
      Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
    let ε : ℝ := epsParam ω σ μ_r μ₀
    2 * (R₁ : ℂ) + ((ε : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) * ρ ≠ 0 := by
  dsimp only; intro h0; apply cylConstG2_ne_zero hω hσ hμr hμ₀ hR₁ hR
  rw [cylConstG2_eq_mul_besselRatio_denom hω hσ hμr hμ₀ hR₁, h0, mul_zero]

/-- **Bessel-ratio representation of `cylGlobalCoeffA`**: for $\omega, \sigma, \mu_r, \mu_0 > 0$,
$R_1 > 0$, $R_2 \in \mathbb{R}$, and $k \in \mathbb{C}$, with
$\rho = \mathcal{I}_0(\gamma R_1) / \mathcal{I}_1(\gamma R_1)$ and
$\varepsilon = (\mu_r \delta)^{-1}$,
$$a = \frac{2 k (\varepsilon / \hat{\alpha}) \rho}
{2 R_1 + (\varepsilon / \hat{\alpha})(R_2^2 - R_1^2) \rho}.$$ -/
theorem cylGlobalCoeffA_eq_besselRatio {ω σ μ_r μ₀ R₁ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (R₂ : ℝ) (k : ℂ) :
    let ρ : ℂ := Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) /
      Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
    let ε : ℝ := epsParam ω σ μ_r μ₀
    cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k =
      (2 * k * ((ε : ℂ) / alphaHat) * ρ) /
        (2 * (R₁ : ℂ) + ((ε : ℂ) / alphaHat) * ((R₂ ^ 2 - R₁ ^ 2 : ℝ) : ℂ) * ρ) := by
  dsimp only
  have hI₁ := besselI_one_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁
  have hμrC : (μ_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμr.ne'
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hg2_eq := cylConstG2_eq_mul_besselRatio_denom (R₂ := R₂) hω hσ hμr hμ₀ hR₁
  dsimp only at hg2_eq
  set I₀ : ℂ := Complex.besselI 0 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
  set I₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
  have hfac_ne : (μ_r : ℂ) * I₁ / 2 ≠ 0 := div_ne_zero (mul_ne_zero hμrC hI₁) two_ne_zero
  have hnum_eq : (k / (R₁ : ℂ)) * cylConstG1 ω σ μ_r μ₀ R₁ =
      ((μ_r : ℂ) * I₁ / 2) *
        (2 * k * ((epsParam ω σ μ_r μ₀ : ℂ) / alphaHat) * (I₀ / I₁)) := by
    rw [cylConstG1_eq_mul_besselI_zero, ← gammaWave_div_mu_r hω hσ hμr hμ₀]
    change (k / (R₁ : ℂ)) * ((gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) * I₀) =
      ((μ_r : ℂ) * I₁ / 2) * (2 * k * (gammaWave ω σ μ_r μ₀ / (μ_r : ℂ)) * (I₀ / I₁))
    field_simp [hI₁, hμrC, hR₁C]
  rw [cylGlobalCoeffA_def, mul_div_assoc', hnum_eq, hg2_eq, mul_div_mul_left _ _ hfac_ne]

end AnalyticalSolutionsAndNonVanishing

/-! ### Radial Boundary Value Problems, Unconditional Uniqueness, and 2D/3D Lifts -/

section RadialBVPsAndLifts

/-- Radial global coupled eddy-current BVP on $(0, R_1) \cup (R_1, R_2)$:
$\mathrm{D}_{\mathrm{rad}} A^+ = 0$ on $(R_1, R_2)$,
$-\mathrm{D}_{\mathrm{rad}} A^- + i \omega \sigma \mu_r \mu_0 A^- = 0$ on $(0, R_1)$,
$\|A^-\|$ bounded at $0^+$, $A^+(R_2) = k / R_2$, $A^-(R_1) = A^+(R_1)$, and
$\mathrm{B}_{\mathrm{rad}} A^-(R_1) = \mu_r\,\mathrm{B}_{\mathrm{rad}} A^+(R_1)$. -/
def SatisfiesRadialGlobalBVP (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (Aplus Aminus : ℝ → ℂ) : Prop :=
  (∀ r ∈ Ioo R₁ R₂, radialOpD Aplus r = 0) ∧
  (∀ r ∈ Ioo 0 R₁, -radialOpD Aminus r + Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * Aminus r = 0) ∧
  IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Ioi 0)) (fun r ↦ ‖Aminus r‖) ∧
  Aplus R₂ = k / (R₂ : ℂ) ∧ Aminus R₁ = Aplus R₁ ∧
  radialOpB Aminus R₁ = (μ_r : ℂ) * radialOpB Aplus R₁
lemma satisfiesRadialGlobalBVP_def (ω σ μ_r μ₀ R₁ R₂ : ℝ) (k : ℂ) (Aplus Aminus : ℝ → ℂ) :
    SatisfiesRadialGlobalBVP ω σ μ_r μ₀ R₁ R₂ k Aplus Aminus ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD Aplus r = 0) ∧
      (∀ r ∈ Ioo 0 R₁,
        -radialOpD Aminus r + Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * Aminus r = 0) ∧
      IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Ioi 0)) (fun r ↦ ‖Aminus r‖) ∧
      Aplus R₂ = k / (R₂ : ℂ) ∧ Aminus R₁ = Aplus R₁ ∧
      radialOpB Aminus R₁ = (μ_r : ℂ) * radialOpB Aplus R₁ := Iff.rfl
@[simp, grind =]
lemma satisfiesRadialGlobalBVP_iff {ω σ μ_r μ₀ R₁ R₂ : ℝ} {k : ℂ} {Aplus Aminus : ℝ → ℂ} :
    SatisfiesRadialGlobalBVP ω σ μ_r μ₀ R₁ R₂ k Aplus Aminus ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD Aplus r = 0) ∧
      (∀ r ∈ Ioo 0 R₁,
        -radialOpD Aminus r + Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) * Aminus r = 0) ∧
      IsBoundedUnder (· ≤ ·) (nhdsWithin 0 (Ioi 0)) (fun r ↦ ‖Aminus r‖) ∧
      Aplus R₂ = k / (R₂ : ℂ) ∧ Aminus R₁ = Aplus R₁ ∧
      radialOpB Aminus R₁ = (μ_r : ℂ) * radialOpB Aplus R₁ := Iff.rfl

/-- Leading-order radial exterior dielectric BVP for $A_0^+$ on $[R_1, R_2]$:
$\mathrm{D}_{\mathrm{rad}} A_0^+(r) = 0$ on $(R_1, R_2)$,
$\mathrm{B}_{\mathrm{rad}} A_0^+(R_1) = 0$, and $A_0^+(R_2) = k / R_2$. -/
def SatisfiesRadialA0BVP (R₁ R₂ : ℝ) (k : ℂ) (A0 : ℝ → ℂ) : Prop :=
  (∀ r ∈ Ioo R₁ R₂, radialOpD A0 r = 0) ∧ radialOpB A0 R₁ = 0 ∧ A0 R₂ = k / (R₂ : ℂ)
lemma satisfiesRadialA0BVP_def (R₁ R₂ : ℝ) (k : ℂ) (A0 : ℝ → ℂ) :
    SatisfiesRadialA0BVP R₁ R₂ k A0 ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD A0 r = 0) ∧
      radialOpB A0 R₁ = 0 ∧ A0 R₂ = k / (R₂ : ℂ) := Iff.rfl
@[simp, grind =]
lemma satisfiesRadialA0BVP_iff {R₁ R₂ : ℝ} {k : ℂ} {A0 : ℝ → ℂ} :
    SatisfiesRadialA0BVP R₁ R₂ k A0 ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD A0 r = 0) ∧
      radialOpB A0 R₁ = 0 ∧ A0 R₂ = k / (R₂ : ℂ) := Iff.rfl

/-- First-order radial exterior dielectric corrector BVP for $A_1^+$ on $[R_1, R_2]$:
$\mathrm{D}_{\mathrm{rad}} A_1^+(r) = 0$ on $(R_1, R_2)$,
$\mathrm{B}_{\mathrm{rad}} A_1^+(R_1) = -k / R_1$, and $A_1^+(R_2) = 0$. -/
def SatisfiesRadialA1BVP (R₁ R₂ : ℝ) (k : ℂ) (A1 : ℝ → ℂ) : Prop :=
  (∀ r ∈ Ioo R₁ R₂, radialOpD A1 r = 0) ∧ radialOpB A1 R₁ = -(k / (R₁ : ℂ)) ∧ A1 R₂ = 0
lemma satisfiesRadialA1BVP_def (R₁ R₂ : ℝ) (k : ℂ) (A1 : ℝ → ℂ) :
    SatisfiesRadialA1BVP R₁ R₂ k A1 ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD A1 r = 0) ∧
      radialOpB A1 R₁ = -(k / (R₁ : ℂ)) ∧ A1 R₂ = 0 := Iff.rfl
@[simp, grind =]
lemma satisfiesRadialA1BVP_iff {R₁ R₂ : ℝ} {k : ℂ} {A1 : ℝ → ℂ} :
    SatisfiesRadialA1BVP R₁ R₂ k A1 ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD A1 r = 0) ∧
      radialOpB A1 R₁ = -(k / (R₁ : ℂ)) ∧ A1 R₂ = 0 := Iff.rfl

/-- Radial Leontovich impedance BVP for $A_1^\varepsilon$ on $[R_1, R_2]$:
$\mathrm{D}_{\mathrm{rad}} A_1^\varepsilon(r) = 0$ on $(R_1, R_2)$,
$\mathrm{B}_{\mathrm{rad}} A_1^\varepsilon(R_1) +
\frac{\varepsilon}{\hat{\alpha}} A_1^\varepsilon(R_1) = 0$, and $A_1^\varepsilon(R_2) = k / R_2$. -/
def SatisfiesRadialImpedanceBVP (ε R₁ R₂ : ℝ) (k : ℂ) (Aimp : ℝ → ℂ) : Prop :=
  (∀ r ∈ Ioo R₁ R₂, radialOpD Aimp r = 0) ∧
  radialOpB Aimp R₁ + ((ε : ℂ) / alphaHat) * Aimp R₁ = 0 ∧ Aimp R₂ = k / (R₂ : ℂ)
lemma satisfiesRadialImpedanceBVP_def (ε R₁ R₂ : ℝ) (k : ℂ) (Aimp : ℝ → ℂ) :
    SatisfiesRadialImpedanceBVP ε R₁ R₂ k Aimp ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD Aimp r = 0) ∧
      radialOpB Aimp R₁ + ((ε : ℂ) / alphaHat) * Aimp R₁ = 0 ∧
      Aimp R₂ = k / (R₂ : ℂ) := Iff.rfl
@[simp, grind =]
lemma satisfiesRadialImpedanceBVP_iff {ε R₁ R₂ : ℝ} {k : ℂ} {Aimp : ℝ → ℂ} :
    SatisfiesRadialImpedanceBVP ε R₁ R₂ k Aimp ↔
      (∀ r ∈ Ioo R₁ R₂, radialOpD Aimp r = 0) ∧
      radialOpB Aimp R₁ + ((ε : ℂ) / alphaHat) * Aimp R₁ = 0 ∧
      Aimp R₂ = k / (R₂ : ℂ) := Iff.rfl

private lemma continuousAt_deriv_of_contDiffAt_two {g : ℝ → ℂ} {r : ℝ}
    (hg : ContDiffAt ℝ 2 g r) : ContinuousAt (deriv g) r :=
  ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp r
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)).continuousAt

private lemma contDiff_besselI_one_mul_const (β c : ℂ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun r : ℝ ↦ Complex.besselI 1 (β * (r : ℂ)) * c) := by
  have heq : (fun r : ℝ ↦ Complex.besselI 1 (β * (r : ℂ)) * c) =
      fun r : ℝ ↦ Complex.besselI ((1 : ℤ) : ℂ) (β * Complex.ofRealCLM r) * c := by ext r; simp
  rw [heq]
  exact (((Complex.analyticOnNhd_besselI_int 1).contDiff.restrict_scalars ℝ).comp
    (contDiff_const.mul Complex.ofRealCLM.contDiff)).mul contDiff_const

private lemma radialOpB_mul_besselI_one {ω σ μ_r μ₀ R₁ : ℝ} (hR₁ : R₁ ≠ 0) (c : ℂ) :
    radialOpB (fun r : ℝ ↦ c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ))) R₁ =
      -(c / (R₁ : ℂ)) * cylConstG1 ω σ μ_r μ₀ R₁ := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁
  have hd : HasDerivAt (fun r : ℝ ↦ c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)))
      (c * (gammaWave ω σ μ_r μ₀ *
        deriv (Complex.besselI 1) (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)))) R₁ := by
    simpa using (hasDerivAt_besselI_int_comp_mul 1 (gammaWave ω σ μ_r μ₀) R₁).const_mul c
  rw [radialOpB_def, hd.deriv, cylConstG1_def]; field_simp [hR₁C]; ring

private lemma eq_at_of_eqOn_subset {s t : Set ℝ} {x : ℝ} (hst : s ⊆ t)
    [hne : (𝓝[s] x).NeBot] {f g : ℝ → ℂ} (hfg : ∀ r ∈ s, f r = g r)
    (hf : ContinuousWithinAt f t x) (hg : ContinuousAt g x) : f x = g x :=
  tendsto_nhds_unique (hf.tendsto.mono_left (nhdsWithin_mono _ hst))
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun r hr ↦ (hfg r hr).symm))

private lemma eqOn_Icc_and_deriv_left_of_eqOn_Ioo {R₁ R₂ : ℝ} (hR : R₁ < R₂) {f g : ℝ → ℂ}
    (hfg : ∀ r ∈ Ioo R₁ R₂, f r = g r)
    (hf1 : ContinuousWithinAt f (Icc R₁ R₂) R₁) (hfd1 : ContinuousWithinAt (deriv f) (Icc R₁ R₂) R₁)
    (hf2 : ContinuousWithinAt f (Icc R₁ R₂) R₂)
    (hg1 : ContinuousAt g R₁) (hgd1 : ContinuousAt (deriv g) R₁) (hg2 : ContinuousAt g R₂) :
    (∀ r ∈ Icc R₁ R₂, f r = g r) ∧ deriv f R₁ = deriv g R₁ := by
  have hne1 : (𝓝[Ioo R₁ R₂] R₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hR.ne]; exact left_mem_Icc.mpr hR.le)
  have hne2 : (𝓝[Ioo R₁ R₂] R₂).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hR.ne]; exact right_mem_Icc.mpr hR.le)
  have hdfg : ∀ r ∈ Ioo R₁ R₂, deriv f r = deriv g r := fun r hr ↦ by
    have hev : f =ᶠ[𝓝 r] g := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hfg
    exact hev.deriv_eq
  refine ⟨fun r hr ↦ ?_, eq_at_of_eqOn_subset Ioo_subset_Icc_self hdfg hfd1 hgd1⟩
  rcases eq_or_lt_of_le hr.1 with rfl | hr1
  · exact eq_at_of_eqOn_subset Ioo_subset_Icc_self hfg hf1 hg1
  · rcases eq_or_lt_of_le hr.2 with rfl | hr2
    · exact eq_at_of_eqOn_subset Ioo_subset_Icc_self hfg hf2 hg2
    · exact hfg r ⟨hr1, hr2⟩

private lemma eqOn_Ioc_and_deriv_right_of_eqOn_Ioo {R₁ : ℝ} (hR₁ : 0 < R₁) {f g : ℝ → ℂ}
    (hfg : ∀ r ∈ Ioo 0 R₁, f r = g r)
    (hf1 : ContinuousWithinAt f (Ioc 0 R₁) R₁) (hfd1 : ContinuousWithinAt (deriv f) (Ioc 0 R₁) R₁)
    (hg1 : ContinuousAt g R₁) (hgd1 : ContinuousAt (deriv g) R₁) :
    (∀ r ∈ Ioc 0 R₁, f r = g r) ∧ deriv f R₁ = deriv g R₁ := by
  have hne1 : (𝓝[Ioo 0 R₁] R₁).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Ioo hR₁.ne]; exact right_mem_Icc.mpr hR₁.le)
  have hdfg : ∀ r ∈ Ioo 0 R₁, deriv f r = deriv g r := fun r hr ↦ by
    have hev : f =ᶠ[𝓝 r] g := Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) hfg
    exact hev.deriv_eq
  refine ⟨fun r hr ↦ ?_, eq_at_of_eqOn_subset Ioo_subset_Ioc_self hdfg hfd1 hgd1⟩
  rcases eq_or_lt_of_le hr.2 with rfl | hr2
  · exact eq_at_of_eqOn_subset Ioo_subset_Ioc_self hfg hf1 hg1
  · exact hfg r ⟨hr.1, hr2⟩

private lemma laurent_trace_of_radialOpD_eq_zero {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {f : ℝ → ℂ} (hf1 : DifferentiableOn ℝ f (Ioo R₁ R₂))
    (hf2 : DifferentiableOn ℝ (deriv f) (Ioo R₁ R₂))
    (hc1 : ContinuousWithinAt f (Icc R₁ R₂) R₁)
    (hcd1 : ContinuousWithinAt (deriv f) (Icc R₁ R₂) R₁)
    (hc2 : ContinuousWithinAt f (Icc R₁ R₂) R₂)
    (hD : ∀ r ∈ Ioo R₁ R₂, radialOpD f r = 0) :
    ∃ a b : ℂ,
      (∀ r ∈ Icc R₁ R₂, f r = ((r : ℂ) / 2) * a + b / (r : ℂ)) ∧ radialOpB f R₁ = -a := by
  obtain ⟨a, b, hab_Ioo⟩ := (radialOpD_eq_zero_iff_eq_laurent hR₁ hR hf1 hf2).mp hD
  let L : ℝ → ℂ := fun s ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)
  have hL_cd1 : ContDiffAt ℝ 2 L R₁ := contDiffAt_laurent a b hR₁.ne'
  have hL_cd2 : ContDiffAt ℝ 2 L R₂ := contDiffAt_laurent a b (hR₁.trans hR).ne'
  obtain ⟨hab_Icc, hd_R₁⟩ := eqOn_Icc_and_deriv_left_of_eqOn_Ioo hR hab_Ioo hc1 hcd1 hc2
    hL_cd1.continuousAt (continuousAt_deriv_of_contDiffAt_two hL_cd1) hL_cd2.continuousAt
  refine ⟨a, b, hab_Icc, ?_⟩
  rw [radialOpB_def, hd_R₁, hab_Icc R₁ (left_mem_Icc.mpr hR.le), ← radialOpB_def]
  exact radialOpB_laurent a b hR₁.ne'

private lemma radialOpD_and_radialOpB_of_eqOn_Icc_laurent {R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) {f : ℝ → ℂ} {a b : ℂ}
    (hc1 : ContinuousWithinAt f (Icc R₁ R₂) R₁)
    (hcd1 : ContinuousWithinAt (deriv f) (Icc R₁ R₂) R₁)
    (hc2 : ContinuousWithinAt f (Icc R₁ R₂) R₂)
    (heq : ∀ r ∈ Icc R₁ R₂, f r = ((r : ℂ) / 2) * a + b / (r : ℂ)) :
    (∀ r ∈ Ioo R₁ R₂, radialOpD f r = 0) ∧ radialOpB f R₁ = -a := by
  let L : ℝ → ℂ := fun s ↦ ((s : ℂ) / 2) * a + b / (s : ℂ)
  have hL_cd1 : ContDiffAt ℝ 2 L R₁ := contDiffAt_laurent a b hR₁.ne'
  have hL_cd2 : ContDiffAt ℝ 2 L R₂ := contDiffAt_laurent a b (hR₁.trans hR).ne'
  have hd_R₁ : deriv f R₁ = deriv L R₁ :=
    (eqOn_Icc_and_deriv_left_of_eqOn_Ioo hR (fun r hr ↦ heq r (Ioo_subset_Icc_self hr))
      hc1 hcd1 hc2 hL_cd1.continuousAt (continuousAt_deriv_of_contDiffAt_two hL_cd1)
      hL_cd2.continuousAt).2
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · have hev : f =ᶠ[𝓝 r] L :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦ heq s (Ioo_subset_Icc_self hs)
    rw [radialOpD_def, hev.deriv.deriv_eq, hev.deriv_eq, hev.eq_of_nhds, ← radialOpD_def]
    exact radialOpD_laurent a b (hR₁.trans hr.1).ne'
  · rw [radialOpB_def, hd_R₁, heq R₁ (left_mem_Icc.mpr hR.le), ← radialOpB_def]
    exact radialOpB_laurent a b hR₁.ne'

/-- The analytical pair `(cylGlobalAplus, cylGlobalAminus)` solves `SatisfiesRadialGlobalBVP`
unconditionally for all $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$, $R_1 < R_2$, and
$k \in \mathbb{C}$. -/
theorem satisfiesRadialGlobalBVP_cylGlobal {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) :
    SatisfiesRadialGlobalBVP ω σ μ_r μ₀ R₁ R₂ k
      (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k) (cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k) := by
  set a : ℂ := cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k
  set b : ℂ := cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k
  set c : ℂ := cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k
  set g₁ : ℂ := cylConstG1 ω σ μ_r μ₀ R₁
  set g₂ : ℂ := cylConstG2 ω σ μ_r μ₀ R₁ R₂
  set I₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  have hI₁ : I₁ ≠ 0 := besselI_one_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁
  have hg₂ : g₂ ≠ 0 := cylConstG2_ne_zero hω hσ hμr hμ₀ hR₁ hR
  have hcd_minus := contDiff_besselI_one_mul_const (gammaWave ω σ μ_r μ₀) c
  have hu1 : DifferentiableOn ℝ (cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k) (Ioo 0 R₁) :=
    (hcd_minus.differentiable (by simp)).differentiableOn
  have hu2 : DifferentiableOn ℝ (deriv (cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k)) (Ioo 0 R₁) :=
    ((ContDiff.deriv' (n := (⊤ : ℕ∞)) hcd_minus).differentiable (by simp)).differentiableOn
  obtain ⟨hode_minus, hbdd_minus⟩ :=
    (radialConductorODE_and_bounded_iff_eq_mul_besselI hω hσ hμr hμ₀ hR₁ hu1 hu2).mpr
      ⟨c, fun r _ ↦ by rw [cylGlobalAminus_def]; ring⟩
  rw [satisfiesRadialGlobalBVP_iff]
  refine ⟨fun _ hr ↦ radialOpD_laurent a b (hR₁.trans hr.1).ne', hode_minus, hbdd_minus, ?_, ?_, ?_⟩
  · rw [cylGlobalAplus_def, cylGlobalCoeffB_def]; push_cast; field_simp [hR₂C]; ring
  · rw [cylGlobalAminus_def, cylGlobalAplus_def, cylGlobalCoeffB_def, cylGlobalCoeffC_def]
    change I₁ * ((I₁⁻¹ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ)))) * a +
        (k / (R₁ : ℂ)) * I₁⁻¹) =
      ((R₁ : ℂ) / 2) * a + (k - a * (((R₂ ^ 2 : ℝ) : ℂ) / 2)) / (R₁ : ℂ)
    push_cast; field_simp [hR₁C, hI₁]; ring
  · have hB_plus : radialOpB (cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k) R₁ = -a :=
      radialOpB_laurent a b hR₁.ne'
    have hB_minus : radialOpB (cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k) R₁ = -(c / (R₁ : ℂ)) * g₁ := by
      have heq : cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k =
          fun r : ℝ ↦ c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (r : ℂ)) := by
        ext r; rw [cylGlobalAminus_def, mul_comm]
      rw [heq]; exact radialOpB_mul_besselI_one hR₁.ne' c
    rw [hB_minus, hB_plus]
    have hag₂ : a * g₂ = (k / (R₁ : ℂ)) * g₁ := by
      change ((k / (R₁ : ℂ)) * (g₁ / g₂)) * g₂ = (k / (R₁ : ℂ)) * g₁
      rw [mul_assoc, div_mul_cancel₀ _ hg₂]
    have hcg₁ : c * g₁ = (μ_r : ℂ) * (R₁ : ℂ) * a := by
      apply mul_left_cancel₀ hI₁
      have hIc : I₁ * c = (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) * a + k / (R₁ : ℂ) := by
        change I₁ * ((I₁⁻¹ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ)))) * a +
            (k / (R₁ : ℂ)) * I₁⁻¹) =
          (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) * a + k / (R₁ : ℂ)
        field_simp [hI₁, hR₁C]
      have hg₂_def : g₂ = (R₁ : ℂ) * (μ_r : ℂ) * I₁ -
          g₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) := rfl
      calc I₁ * (c * g₁) = (I₁ * c) * g₁ := by ring
        _ = ((((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) * a + k / (R₁ : ℂ)) * g₁ := by rw [hIc]
        _ = (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) * a * g₁ + a * g₂ := by
            linear_combination -hag₂
        _ = I₁ * ((μ_r : ℂ) * (R₁ : ℂ) * a) := by rw [hg₂_def]; ring
    calc -(c / (R₁ : ℂ)) * g₁ = -((c * g₁) / (R₁ : ℂ)) := by ring
      _ = -(((μ_r : ℂ) * (R₁ : ℂ) * a) / (R₁ : ℂ)) := by rw [hcg₁]
      _ = (μ_r : ℂ) * (-a) := by field_simp [hR₁C]

/-- **Unconditional existence and uniqueness (`↔`) for `SatisfiesRadialGlobalBVP`**:
for $\omega, \sigma, \mu_r, \mu_0, R_1 > 0$, $R_1 < R_2$, and $C^2$ interior potentials
$(A^+, A^-)$ with $C^1$ traces at $R_1$ and $C^0$ trace at $R_2$, $(A^+, A^-)$ solves
`SatisfiesRadialGlobalBVP` if and only if $A^+ = \mathrm{cylGlobalAplus}$ on $[R_1, R_2]$ and
$A^- = \mathrm{cylGlobalAminus}$ on $(0, R_1]$. -/
theorem satisfiesRadialGlobalBVP_iff_eq_cylGlobal {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) {Aplus Aminus : ℝ → ℂ}
    (hp1 : DifferentiableOn ℝ Aplus (Ioo R₁ R₂))
    (hp2 : DifferentiableOn ℝ (deriv Aplus) (Ioo R₁ R₂))
    (hpc1 : ContinuousWithinAt Aplus (Icc R₁ R₂) R₁)
    (hpcd1 : ContinuousWithinAt (deriv Aplus) (Icc R₁ R₂) R₁)
    (hpc2 : ContinuousWithinAt Aplus (Icc R₁ R₂) R₂)
    (hm1 : DifferentiableOn ℝ Aminus (Ioo 0 R₁))
    (hm2 : DifferentiableOn ℝ (deriv Aminus) (Ioo 0 R₁))
    (hmc1 : ContinuousWithinAt Aminus (Ioc 0 R₁) R₁)
    (hmcd1 : ContinuousWithinAt (deriv Aminus) (Ioc 0 R₁) R₁) :
    SatisfiesRadialGlobalBVP ω σ μ_r μ₀ R₁ R₂ k Aplus Aminus ↔
      (∀ r ∈ Icc R₁ R₂, Aplus r = cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k r) ∧
        (∀ r ∈ Ioc 0 R₁, Aminus r = cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k r) := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  constructor
  · rintro ⟨hD_plus, hode_minus, hbdd_minus, hbc_R₂, hcont_R₁, hflux_R₁⟩
    obtain ⟨a, b, hab_Icc, hB_plus⟩ :=
      laurent_trace_of_radialOpD_eq_zero hR₁ hR hp1 hp2 hpc1 hpcd1 hpc2 hD_plus
    obtain ⟨c, hc_Ioo⟩ :=
      (radialConductorODE_and_bounded_iff_eq_mul_besselI hω hσ hμr hμ₀ hR₁ hm1 hm2).mp
        ⟨hode_minus, hbdd_minus⟩
    let M : ℝ → ℂ := fun s ↦ c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (s : ℂ))
    have hM_cd : ContDiff ℝ (⊤ : ℕ∞) M := by
      simpa [M, mul_comm] using contDiff_besselI_one_mul_const (gammaWave ω σ μ_r μ₀) c
    obtain ⟨hc_Ioc, hd_minus_R₁⟩ := eqOn_Ioc_and_deriv_right_of_eqOn_Ioo hR₁ hc_Ioo hmc1 hmcd1
      hM_cd.continuous.continuousAt
      (continuousAt_deriv_of_contDiffAt_two (hM_cd.contDiffAt.of_le (by simp)))
    have hB_minus : radialOpB Aminus R₁ = -(c / (R₁ : ℂ)) * cylConstG1 ω σ μ_r μ₀ R₁ := by
      rw [radialOpB_def, hd_minus_R₁, hc_Ioc R₁ ⟨hR₁, le_rfl⟩, ← radialOpB_def]
      exact radialOpB_mul_besselI_one hR₁.ne' c
    have hb_eq : b = k - a * (((R₂ ^ 2 : ℝ) : ℂ) / 2) := by
      have hval := hab_Icc R₂ (right_mem_Icc.mpr hR.le)
      rw [hbc_R₂] at hval
      apply mul_left_cancel₀ (inv_ne_zero hR₂C)
      push_cast; field_simp [hR₂C] at hval ⊢; linear_combination -hval
    have hcI₁ : c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) =
        (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) * a + k / (R₁ : ℂ) := by
      have h1 := hcont_R₁
      rw [hc_Ioc R₁ ⟨hR₁, le_rfl⟩, hab_Icc R₁ (left_mem_Icc.mpr hR.le), hb_eq] at h1
      push_cast at h1 ⊢; field_simp [hR₁C] at h1 ⊢; linear_combination h1
    have hcg₁ : c * cylConstG1 ω σ μ_r μ₀ R₁ = (μ_r : ℂ) * (R₁ : ℂ) * a := by
      rw [hB_minus, hB_plus] at hflux_R₁; field_simp [hR₁C] at hflux_R₁
      linear_combination -hflux_R₁
    have hag₂ : a * cylConstG2 ω σ μ_r μ₀ R₁ R₂ = (k / (R₁ : ℂ)) * cylConstG1 ω σ μ_r μ₀ R₁ := by
      rw [cylConstG2_def]
      calc a * ((R₁ : ℂ) * (μ_r : ℂ) * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) -
            cylConstG1 ω σ μ_r μ₀ R₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))))
          = ((μ_r : ℂ) * (R₁ : ℂ) * a) * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ)) -
              a * cylConstG1 ω σ μ_r μ₀ R₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) := by
            ring
        _ = (c * Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))) *
              cylConstG1 ω σ μ_r μ₀ R₁ -
              a * cylConstG1 ω σ μ_r μ₀ R₁ * (((R₁ ^ 2 - R₂ ^ 2 : ℝ) : ℂ) / (2 * (R₁ : ℂ))) := by
            rw [← hcg₁]; ring
        _ = (k / (R₁ : ℂ)) * cylConstG1 ω σ μ_r μ₀ R₁ := by rw [hcI₁]; ring
    have hg₂_ne := cylConstG2_ne_zero hω hσ hμr hμ₀ hR₁ hR
    have hI₁_ne := besselI_one_gammaWave_mul_ne_zero hω hσ hμr hμ₀ hR₁
    have ha_eq : a = cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k := by
      rw [cylGlobalCoeffA_def, ← mul_div_assoc, ← hag₂, mul_div_cancel_right₀ _ hg₂_ne]
    have hb_coeff : b = cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k := by
      rw [hb_eq, ha_eq, cylGlobalCoeffB_def]
    have hc_coeff : c = cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k := by
      apply mul_right_cancel₀ hI₁_ne
      rw [hcI₁, ha_eq, cylGlobalCoeffC_def]
      set I₁ : ℂ := Complex.besselI 1 (gammaWave ω σ μ_r μ₀ * (R₁ : ℂ))
      field_simp [hI₁_ne, hR₁C]
    refine ⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩
    · rw [hab_Icc r hr, ha_eq, hb_coeff, ← cylGlobalAplus_def]
    · rw [hc_Ioc r hr, hc_coeff, mul_comm, ← cylGlobalAminus_def]
  · rintro ⟨hplus_eq, hminus_eq⟩
    have hsol := satisfiesRadialGlobalBVP_cylGlobal hω hσ hμr hμ₀ hR₁ hR k
    rw [satisfiesRadialGlobalBVP_iff] at hsol ⊢
    rcases hsol with ⟨_, h2, h3, h4, h5, h6⟩
    obtain ⟨hD_plus, hB_plus⟩ := radialOpD_and_radialOpB_of_eqOn_Icc_laurent hR₁ hR hpc1 hpcd1 hpc2
      (fun r hr ↦ (hplus_eq r hr).trans (cylGlobalAplus_def _ _ _ _ _ _ _ _))
    let Gminus := cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k
    have hGm_cd : ContDiff ℝ (⊤ : ℕ∞) Gminus := contDiff_besselI_one_mul_const _ _
    have hd_minus_R₁ : deriv Aminus R₁ = deriv Gminus R₁ :=
      (eqOn_Ioc_and_deriv_right_of_eqOn_Ioo hR₁ (fun r hr ↦ hminus_eq r (Ioo_subset_Ioc_self hr))
        hmc1 hmcd1 hGm_cd.continuous.continuousAt
        (continuousAt_deriv_of_contDiffAt_two (hGm_cd.contDiffAt.of_le (by simp)))).2
    refine ⟨hD_plus, ?_, ?_, ?_, ?_, ?_⟩
    · intro r hr
      have hev : Aminus =ᶠ[𝓝 r] Gminus :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun s hs ↦
          hminus_eq s (Ioo_subset_Ioc_self hs)
      rw [radialOpD_def, hev.deriv.deriv_eq, hev.deriv_eq, hev.eq_of_nhds, ← radialOpD_def]
      exact h2 r hr
    · obtain ⟨B, hB⟩ := h3
      refine ⟨B, eventually_map.mpr ?_⟩
      filter_upwards [Ioo_mem_nhdsGT hR₁, eventually_map.mp hB] with r hr hBr
      rwa [hminus_eq r (Ioo_subset_Ioc_self hr)]
    · rw [hplus_eq R₂ (right_mem_Icc.mpr hR.le), h4]
    · rw [hminus_eq R₁ ⟨hR₁, le_rfl⟩, hplus_eq R₁ (left_mem_Icc.mpr hR.le), h5]
    · rw [radialOpB_def, hd_minus_R₁, hminus_eq R₁ ⟨hR₁, le_rfl⟩, ← radialOpB_def, hB_plus, h6,
        show cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k = fun s : ℝ ↦
          ((s : ℂ) / 2) * cylGlobalCoeffA ω σ μ_r μ₀ R₁ R₂ k +
            cylGlobalCoeffB ω σ μ_r μ₀ R₁ R₂ k / (s : ℂ) from rfl,
        radialOpB_laurent _ _ hR₁.ne']

/-- `cylAsymptoticA0 k` solves `SatisfiesRadialA0BVP` for $R_1 > 0$ and $R_2 \in \mathbb{R}$. -/
theorem satisfiesRadialA0BVP_cylAsymptoticA0 {R₁ : ℝ} (hR₁ : 0 < R₁) (R₂ : ℝ) (k : ℂ) :
    SatisfiesRadialA0BVP R₁ R₂ k (cylAsymptoticA0 k) := by
  have heq : cylAsymptoticA0 k = fun s : ℝ ↦ ((s : ℂ) / 2) * 0 + k / (s : ℂ) := by
    ext s; simp [cylAsymptoticA0_def]
  rw [satisfiesRadialA0BVP_iff]
  refine ⟨fun r hr ↦ ?_, ?_, by rw [cylAsymptoticA0_def]⟩
  · rw [heq]; exact radialOpD_laurent 0 k (hR₁.trans hr.1).ne'
  · rw [heq, radialOpB_laurent 0 k hR₁.ne', neg_zero]

/-- **Existence and uniqueness (`↔`) for `SatisfiesRadialA0BVP`** on $[R_1, R_2]$ ($0 < R_1 < R_2$).
-/
theorem satisfiesRadialA0BVP_iff_eq_cylAsymptoticA0 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) {A0 : ℝ → ℂ} (hf1 : DifferentiableOn ℝ A0 (Ioo R₁ R₂))
    (hf2 : DifferentiableOn ℝ (deriv A0) (Ioo R₁ R₂))
    (hc1 : ContinuousWithinAt A0 (Icc R₁ R₂) R₁)
    (hcd1 : ContinuousWithinAt (deriv A0) (Icc R₁ R₂) R₁)
    (hc2 : ContinuousWithinAt A0 (Icc R₁ R₂) R₂) :
    SatisfiesRadialA0BVP R₁ R₂ k A0 ↔ ∀ r ∈ Icc R₁ R₂, A0 r = cylAsymptoticA0 k r := by
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  constructor
  · rintro ⟨hD, hB, hbc⟩
    obtain ⟨a, b, hab_Icc, hB_eq⟩ :=
      laurent_trace_of_radialOpD_eq_zero hR₁ hR hf1 hf2 hc1 hcd1 hc2 hD
    have ha0 : a = 0 := neg_eq_zero.mp (hB_eq.symm.trans hB)
    have hbk : b = k := by
      have hval := hab_Icc R₂ (right_mem_Icc.mpr hR.le)
      rw [ha0, mul_zero, zero_add, hbc] at hval; exact (div_left_inj₀ hR₂C).mp hval.symm
    intro r hr; rw [hab_Icc r hr, ha0, hbk, mul_zero, zero_add, cylAsymptoticA0_def]
  · intro heq
    obtain ⟨hD, hB⟩ := radialOpD_and_radialOpB_of_eqOn_Icc_laurent (a := 0) (b := k)
      hR₁ hR hc1 hcd1 hc2 (fun r hr ↦ by rw [heq r hr, cylAsymptoticA0_def]; simp)
    rw [neg_zero] at hB; rw [satisfiesRadialA0BVP_iff]
    exact ⟨hD, hB, by rw [heq R₂ (right_mem_Icc.mpr hR.le), cylAsymptoticA0_def]⟩

/-- `cylAsymptoticA1 R₁ R₂ k` solves `SatisfiesRadialA1BVP` for $0 < R_1 < R_2$. -/
theorem satisfiesRadialA1BVP_cylAsymptoticA1 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂) (k : ℂ) :
    SatisfiesRadialA1BVP R₁ R₂ k (cylAsymptoticA1 R₁ R₂ k) := by
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  rw [satisfiesRadialA1BVP_iff]
  refine ⟨fun r hr ↦ radialOpD_laurent _ _ (hR₁.trans hr.1).ne', ?_, ?_⟩
  · rw [show cylAsymptoticA1 R₁ R₂ k = fun s : ℝ ↦
        ((s : ℂ) / 2) * cylAsymptoticCoeffA1 R₁ k + cylAsymptoticCoeffB1 R₁ R₂ k / (s : ℂ) from rfl,
      radialOpB_laurent _ _ hR₁.ne', cylAsymptoticCoeffA1_def]
  · rw [cylAsymptoticA1_def, cylAsymptoticCoeffA1_def, cylAsymptoticCoeffB1_def]
    push_cast; field_simp [hR₁C, hR₂C]; ring

/-- **Existence and uniqueness (`↔`) for `SatisfiesRadialA1BVP`** on $[R_1, R_2]$ ($0 < R_1 < R_2$).
-/
theorem satisfiesRadialA1BVP_iff_eq_cylAsymptoticA1 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) {A1 : ℝ → ℂ} (hf1 : DifferentiableOn ℝ A1 (Ioo R₁ R₂))
    (hf2 : DifferentiableOn ℝ (deriv A1) (Ioo R₁ R₂))
    (hc1 : ContinuousWithinAt A1 (Icc R₁ R₂) R₁)
    (hcd1 : ContinuousWithinAt (deriv A1) (Icc R₁ R₂) R₁)
    (hc2 : ContinuousWithinAt A1 (Icc R₁ R₂) R₂) :
    SatisfiesRadialA1BVP R₁ R₂ k A1 ↔ ∀ r ∈ Icc R₁ R₂, A1 r = cylAsymptoticA1 R₁ R₂ k r := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  constructor
  · rintro ⟨hD, hB, hbc⟩
    obtain ⟨a, b, hab_Icc, hB_eq⟩ :=
      laurent_trace_of_radialOpD_eq_zero hR₁ hR hf1 hf2 hc1 hcd1 hc2 hD
    have ha1 : a = cylAsymptoticCoeffA1 R₁ k := by
      rw [hB, neg_inj] at hB_eq; rw [cylAsymptoticCoeffA1_def, ← hB_eq]
    have hb1 : b = cylAsymptoticCoeffB1 R₁ R₂ k := by
      have hval := hab_Icc R₂ (right_mem_Icc.mpr hR.le)
      rw [ha1, cylAsymptoticCoeffA1_def, hbc] at hval; rw [cylAsymptoticCoeffB1_def]
      apply mul_left_cancel₀ (inv_ne_zero hR₂C)
      push_cast; field_simp [hR₂C, hR₁C] at hval ⊢; linear_combination -hval
    intro r hr; rw [hab_Icc r hr, ha1, hb1, ← cylAsymptoticA1_def]
  · intro heq
    have hsol := satisfiesRadialA1BVP_cylAsymptoticA1 hR₁ hR k
    rw [satisfiesRadialA1BVP_iff] at hsol ⊢
    obtain ⟨hD, hB⟩ := radialOpD_and_radialOpB_of_eqOn_Icc_laurent hR₁ hR hc1 hcd1 hc2
      (fun r hr ↦ (heq r hr).trans (cylAsymptoticA1_def _ _ _ _))
    exact ⟨hD, hB.trans (by rw [cylAsymptoticCoeffA1_def]),
      by rw [heq R₂ (right_mem_Icc.mpr hR.le), hsol.2.2]⟩

/-- `cylImpedanceSol ε R₁ R₂ k` solves `SatisfiesRadialImpedanceBVP` unconditionally for
$0 < R_1 < R_2$ and $\varepsilon \ge 0$. -/
theorem satisfiesRadialImpedanceBVP_cylImpedanceSol {ε R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hε : 0 ≤ ε) (k : ℂ) :
    SatisfiesRadialImpedanceBVP ε R₁ R₂ k (cylImpedanceSol ε R₁ R₂ k) := by
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hζ : cylImpedanceZeta ε R₁ R₂ ≠ 0 := cylImpedanceZeta_ne_zero hR₁ hR hε
  rw [satisfiesRadialImpedanceBVP_iff]
  refine ⟨fun r hr ↦ radialOpD_laurent _ _ (hR₁.trans hr.1).ne', ?_, ?_⟩
  · have hB : radialOpB (cylImpedanceSol ε R₁ R₂ k) R₁ = -cylImpedanceCoeffA ε R₁ R₂ k :=
      radialOpB_laurent _ _ hR₁.ne'
    have hA_ζ : cylImpedanceCoeffA ε R₁ R₂ k * cylImpedanceZeta ε R₁ R₂ =
        ((ε : ℂ) / alphaHat) * (2 * k) := by
      rw [cylImpedanceCoeffA_def, mul_assoc, div_mul_cancel₀ _ hζ]
    rw [hB, cylImpedanceSol_def, cylImpedanceCoeffB_def]
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero hR₁C); rw [mul_zero]
    have hζ_def := cylImpedanceZeta_def ε R₁ R₂
    push_cast at hζ_def ⊢; field_simp [hR₁C]
    linear_combination -hA_ζ + cylImpedanceCoeffA ε R₁ R₂ k * hζ_def
  · rw [cylImpedanceSol_def, cylImpedanceCoeffB_def]; push_cast; field_simp [hR₂C]; ring

/-- **Unconditional existence and uniqueness (`↔`) for `SatisfiesRadialImpedanceBVP`** on
$[R_1, R_2]$ for $0 < R_1 < R_2$ and $\varepsilon \ge 0$. -/
theorem satisfiesRadialImpedanceBVP_iff_eq_cylImpedanceSol {ε R₁ R₂ : ℝ}
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (hε : 0 ≤ ε) (k : ℂ) {Aimp : ℝ → ℂ}
    (hf1 : DifferentiableOn ℝ Aimp (Ioo R₁ R₂))
    (hf2 : DifferentiableOn ℝ (deriv Aimp) (Ioo R₁ R₂))
    (hc1 : ContinuousWithinAt Aimp (Icc R₁ R₂) R₁)
    (hcd1 : ContinuousWithinAt (deriv Aimp) (Icc R₁ R₂) R₁)
    (hc2 : ContinuousWithinAt Aimp (Icc R₁ R₂) R₂) :
    SatisfiesRadialImpedanceBVP ε R₁ R₂ k Aimp ↔
      ∀ r ∈ Icc R₁ R₂, Aimp r = cylImpedanceSol ε R₁ R₂ k r := by
  have hR₁C : (R₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR₁.ne'
  have hR₂C : (R₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hR₁.trans hR).ne'
  have hζ : cylImpedanceZeta ε R₁ R₂ ≠ 0 := cylImpedanceZeta_ne_zero hR₁ hR hε
  constructor
  · rintro ⟨hD, hB, hbc⟩
    obtain ⟨a, b, hab_Icc, hB_R₁⟩ :=
      laurent_trace_of_radialOpD_eq_zero hR₁ hR hf1 hf2 hc1 hcd1 hc2 hD
    have hb_eq : b = k - a * (((R₂ ^ 2 : ℝ) : ℂ) / 2) := by
      have hval := hab_Icc R₂ (right_mem_Icc.mpr hR.le)
      rw [hbc] at hval; apply mul_left_cancel₀ (inv_ne_zero hR₂C)
      push_cast; field_simp [hR₂C] at hval ⊢; linear_combination -hval
    have ha_ζ : a * cylImpedanceZeta ε R₁ R₂ = ((ε : ℂ) / alphaHat) * (2 * k) := by
      have h1 := hB
      rw [hB_R₁, hab_Icc R₁ (left_mem_Icc.mpr hR.le), hb_eq] at h1
      have hmul : 2 * (R₁ : ℂ) * (-a + ((ε : ℂ) / alphaHat) *
          (((R₁ : ℂ) / 2) * a + (k - a * (((R₂ ^ 2 : ℝ) : ℂ) / 2)) / (R₁ : ℂ))) = 0 := by
        rw [h1, mul_zero]
      rw [cylImpedanceZeta_def]; push_cast at hmul ⊢; field_simp [hR₁C] at hmul
      linear_combination -hmul
    have ha_eq : a = cylImpedanceCoeffA ε R₁ R₂ k := by
      rw [cylImpedanceCoeffA_def, ← mul_div_assoc, ← ha_ζ, mul_div_cancel_right₀ _ hζ]
    have hb_coeff : b = cylImpedanceCoeffB ε R₁ R₂ k := by
      rw [hb_eq, ha_eq, cylImpedanceCoeffB_def]
    intro r hr; rw [hab_Icc r hr, ha_eq, hb_coeff, ← cylImpedanceSol_def]
  · intro heq
    have hsol := satisfiesRadialImpedanceBVP_cylImpedanceSol hR₁ hR hε k
    rw [satisfiesRadialImpedanceBVP_iff] at hsol ⊢
    obtain ⟨hD, hB⟩ := radialOpD_and_radialOpB_of_eqOn_Icc_laurent hR₁ hR hc1 hcd1 hc2
      (fun r hr ↦ (heq r hr).trans (cylImpedanceSol_def _ _ _ _ _))
    refine ⟨hD, ?_, by rw [heq R₂ (right_mem_Icc.mpr hR.le), hsol.2.2]⟩
    rw [hB, heq R₁ (left_mem_Icc.mpr hR.le),
      ← radialOpB_laurent (cylImpedanceCoeffA ε R₁ R₂ k) (cylImpedanceCoeffB ε R₁ R₂ k) hR₁.ne']
    exact hsol.2.1

/-- Two-dimensional meridian global BVP lift for `(cylGlobalAplus, cylGlobalAminus)` on the
infinite coaxial meridian domains $\Omega_0^m = \{(r, z) \mid R_1 < r < R_2\}$ and
$\Omega_-^m = \{(r, z) \mid 0 < r < R_1\}$ with inward normal $(-1, 0)$. -/
theorem satisfiesMeridianGlobalBVP_cylGlobal {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) :
    SatisfiesMeridianGlobalBVP {p : ℝ × ℝ | R₁ < p.1 ∧ p.1 < R₂}
      {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < R₁} {p : ℝ × ℝ | p.1 = R₁} {p : ℝ × ℝ | p.1 = R₂}
      (fun _ ↦ -1) (fun _ ↦ 0) (skinDepth ω σ μ_r μ₀) (epsParam ω σ μ_r μ₀)
      (fun p ↦ k / (p.1 : ℂ)) (fun p ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k p.1)
      (fun p ↦ cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k p.1) := by
  have hrad := satisfiesRadialGlobalBVP_cylGlobal hω hσ hμr hμ₀ hR₁ hR k
  rw [satisfiesRadialGlobalBVP_iff] at hrad
  rcases hrad with ⟨hD_plus, hode_minus, _, hbc_R₂, hcont_R₁, hflux_R₁⟩
  rw [satisfiesMeridianGlobalBVP_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, z⟩ hr; rw [meridianOpD_comp_fst]; exact hD_plus r hr
  · rintro ⟨r, z⟩ hr
    rw [meridianOpD_comp_fst]
    have hcoeff : 2 * Complex.I * (((skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ) : ℂ) =
        Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) := by
      have h2 := two_mul_skinDepth_inv_sq hω hσ hμr hμ₀
      calc 2 * Complex.I * (((skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ) : ℂ)
          = Complex.I * (((2 * (skinDepth ω σ μ_r μ₀)⁻¹ ^ 2 : ℝ)) : ℂ) := by push_cast; ring
        _ = Complex.I * ((ω * σ * μ_r * μ₀ : ℝ) : ℂ) := by rw [h2]
    rw [hcoeff]; linear_combination -(hode_minus r hr)
  · rintro ⟨r, z⟩ (hr : r = R₁)
    subst hr
    rw [meridianOpB_neg_one_zero_comp_fst, meridianOpB_neg_one_zero_comp_fst,
      mul_comm (epsParam ω σ μ_r μ₀) (skinDepth ω σ μ_r μ₀),
      skinDepth_mul_epsParam hω hσ hμr hμ₀, hflux_R₁]
    have hμrC : (μ_r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hμr.ne'
    push_cast; field_simp [hμrC]
  · rintro ⟨r, z⟩ (hr : r = R₁); subst hr; exact hcont_R₁.symm
  · rintro ⟨r, z⟩ (hr : r = R₂); subst hr; exact hbc_R₂

/-- Two-dimensional meridian lift of `cylAsymptoticA0` solving `SatisfiesAsymptoticA0BVP` on the
infinite coaxial annulus $\{(r, z) \mid R_1 < r < R_2\}$. -/
theorem satisfiesAsymptoticA0BVP_cylAsymptoticA0 {R₁ : ℝ} (hR₁ : 0 < R₁) (R₂ : ℝ) (k : ℂ) :
    SatisfiesAsymptoticA0BVP {p : ℝ × ℝ | R₁ < p.1 ∧ p.1 < R₂}
      {p : ℝ × ℝ | p.1 = R₁} {p : ℝ × ℝ | p.1 = R₂} (fun _ ↦ -1) (fun _ ↦ 0)
      (fun p ↦ k / (p.1 : ℂ)) (fun p ↦ cylAsymptoticA0 k p.1) := by
  have hrad := satisfiesRadialA0BVP_cylAsymptoticA0 hR₁ R₂ k
  rw [satisfiesRadialA0BVP_iff] at hrad; rw [satisfiesAsymptoticA0BVP_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, z⟩ hr; rw [meridianOpD_comp_fst]; exact hrad.1 r hr
  · rintro ⟨r, z⟩ (hr : r = R₁); subst hr; rw [meridianOpB_neg_one_zero_comp_fst]; exact hrad.2.1
  · rintro ⟨r, z⟩ (hr : r = R₂); subst hr; exact hrad.2.2

/-- Two-dimensional meridian lift of `cylAsymptoticA1` solving `SatisfiesAsymptoticA1BVP` on the
infinite coaxial annulus $\{(r, z) \mid R_1 < r < R_2\}$. -/
theorem satisfiesAsymptoticA1BVP_cylAsymptoticA1 {R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (k : ℂ) :
    SatisfiesAsymptoticA1BVP {p : ℝ × ℝ | R₁ < p.1 ∧ p.1 < R₂}
      {p : ℝ × ℝ | p.1 = R₁} {p : ℝ × ℝ | p.1 = R₂} (fun _ ↦ -1) (fun _ ↦ 0)
      (fun p ↦ cylAsymptoticA0 k p.1) (fun p ↦ cylAsymptoticA1 R₁ R₂ k p.1) := by
  have hrad := satisfiesRadialA1BVP_cylAsymptoticA1 hR₁ hR k
  rw [satisfiesRadialA1BVP_iff] at hrad; rw [satisfiesAsymptoticA1BVP_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, z⟩ hr; rw [meridianOpD_comp_fst]; exact hrad.1 r hr
  · rintro ⟨r, z⟩ (hr : r = R₁)
    subst hr; rw [meridianOpB_neg_one_zero_comp_fst, cylAsymptoticA0_def]; exact hrad.2.1
  · rintro ⟨r, z⟩ (hr : r = R₂); subst hr; exact hrad.2.2

/-- Two-dimensional meridian lift of `cylImpedanceSol` solving `SatisfiesImpedanceBVP` on the
infinite coaxial annulus $\{(r, z) \mid R_1 < r < R_2\}$ for $0 < R_1 < R_2$ and
$\varepsilon \ge 0$. -/
theorem satisfiesImpedanceBVP_cylImpedanceSol {ε R₁ R₂ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (hε : 0 ≤ ε) (k : ℂ) :
    SatisfiesImpedanceBVP {p : ℝ × ℝ | R₁ < p.1 ∧ p.1 < R₂}
      {p : ℝ × ℝ | p.1 = R₁} {p : ℝ × ℝ | p.1 = R₂} (fun _ ↦ -1) (fun _ ↦ 0) ε
      (fun p ↦ k / (p.1 : ℂ)) (fun p ↦ cylImpedanceSol ε R₁ R₂ k p.1) := by
  have hrad := satisfiesRadialImpedanceBVP_cylImpedanceSol hR₁ hR hε k
  rw [satisfiesRadialImpedanceBVP_iff] at hrad; rw [satisfiesImpedanceBVP_iff]
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨r, z⟩ hr; rw [meridianOpD_comp_fst]; exact hrad.1 r hr
  · rintro ⟨r, z⟩ (hr : r = R₁); subst hr; rw [meridianOpB_neg_one_zero_comp_fst]; exact hrad.2.1
  · rintro ⟨r, z⟩ (hr : r = R₂); subst hr; exact hrad.2.2

/-- **Three-dimensional global BVP and Coulomb gauge satisfaction** for the axisymmetric
orthoradial lift of `(cylGlobalAplus, cylGlobalAminus)` on the coaxial cylindrical conductor and
dielectric annulus in $\mathbb{R}^3$. -/
theorem satisfiesMagPotBVPPlusNonHomog_cylGlobal {ω σ μ_r μ₀ R₁ R₂ : ℝ}
    (hω : 0 < ω) (hσ : 0 < σ) (hμr : 0 < μ_r) (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    (nrG nzG : ℝ × ℝ → ℝ) (μS : Measure Vec3R) (k : ℂ) :
    SatisfiesMagPotBVPPlusNonHomog
        (axisymmetricDomain {p : ℝ × ℝ | R₁ < p.1 ∧ p.1 < R₂})
        (axisymmetricDomain {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < R₁})
        (axisymmetricDomain {p : ℝ × ℝ | p.1 = R₁})
        (axisymmetricDomain {p : ℝ × ℝ | p.1 = R₂})
        (meridianNormalLift (fun _ ↦ -1) (fun _ ↦ 0)) (meridianNormalLift nrG nzG)
        (skinDepth ω σ μ_r μ₀) (epsParam ω σ μ_r μ₀)
        (orthoradialLift (fun p ↦ k / (p.1 : ℂ)))
        (orthoradialLift (fun p ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k p.1))
        (orthoradialLift (fun p ↦ cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k p.1)) ∧
      SatisfiesDielectricGauge
        (axisymmetricDomain {p : ℝ × ℝ | R₁ < p.1 ∧ p.1 < R₂}) μS
        (meridianNormalLift (fun _ ↦ -1) (fun _ ↦ 0))
        (orthoradialLift (fun p ↦ cylGlobalAplus ω σ μ_r μ₀ R₁ R₂ k p.1)) := by
  have hcd_minus : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ cylGlobalAminus ω σ μ_r μ₀ R₁ R₂ k p.1) :=
    (contDiff_besselI_one_mul_const (gammaWave ω σ μ_r μ₀)
      (cylGlobalCoeffC ω σ μ_r μ₀ R₁ R₂ k)).comp contDiff_fst
  refine satisfiesMagPotBVPPlusNonHomog_of_meridianGlobalBVP
    (fun _ ↦ -1) (fun _ ↦ 0) nrG nzG μS (skinDepth ω σ μ_r μ₀) (epsParam ω σ μ_r μ₀)
    ?_ ?_ ?_ ?_ (satisfiesMeridianGlobalBVP_cylGlobal hω hσ hμr hμ₀ hR₁ hR k)
  · intro p hp; exact (contDiffAt_laurent _ _ (hR₁.trans hp.1).ne').comp p contDiff_fst.contDiffAt
  · exact fun _ _ ↦ hcd_minus.contDiffAt.of_le (by simp)
  · intro p (hp : p.1 = R₁)
    exact (contDiffAt_laurent _ _ (hp ▸ hR₁.ne')).comp p contDiff_fst.contDiffAt
  · exact fun _ _ ↦ hcd_minus.contDiffAt.of_le (by simp)

end RadialBVPsAndLifts

end Papers.arxiv_2302_10457
