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

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Papers.arxiv_2302_10457.ProblemSetting

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Axisymmetric Domains, Cylindrical Differential Operators, and Meridian Eddy Current BVPs

This module formalizes Section 3 (Subsections 3.1, 3.2.1, 3.2.3, and the exterior dielectric BVPs of
Subsections 3.3.1--3.3.2) of `arXiv:2302.10457v1`:
axisymmetric domains over $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$ and meridian axis traces;
cylindrical basis vectors, field components, and off-axis $\mathrm{curl}$ and $\mathrm{div}$
formulas; axisymmetric orthoradial lifts, automatic Coulomb gauge satisfaction, meridian operators
$\mathrm{D}$ and $\mathrm{B}$, 3D-to-2D reductions, smooth counterexamples for two formula
discrepancies in Section 3, and strong meridian BVPs with 3D-to-2D equivalence.

## Main declarations

* `Tor1`, `cylToVec3`, `cylToVec3Tor`,
  `cylRadiusVec3`, `meridianCoords`,
  `axisymmetricDomain`, `mem_axisymmetricDomain_iff_tor1`,
  `axisymmetricDomain_eq_preimage_meridianCoords`,
  `rotationAxis2D`, `meridianAxisGamma0`.
* `cylBasisR`, `cylBasisTheta`, `cylBasisZVec`,
  `cylCompR`, `cylCompTheta`, `cylCompZ`,
  `cylFieldHat`, `cylToVec3_field_reconstruction`,
  `cylCompR_curl3DC`, `cylCompTheta_curl3DC`,
  `cylCompZ_curl3DC`, `cylFieldHat_curl3DC`,
  `div3DC_cylToVec3`, `erratum_cylindrical_curl_z_counterexample`.
* `IsAxisymmetricField`, `IsOrthoradialField`,
  `orthoradialLift`, `meridianNormalLift`,
  `div3DC_orthoradialLift`,
  `orthoradialLift_dot_normal_eq_zero`,
  `satisfiesDielectricGauge_orthoradialLift`,
  `meridianPartialR`, `meridianPartialZ`,
  `meridianOpD`, `meridianOpD_eq_divergenceForm`,
  `meridianOpB`, `curl3DC_orthoradialLift`,
  `curlCurl3DC_orthoradialLift`,
  `cylCompTheta_curlCurl3DC_orthoradialLift`,
  `erratum_orthoradial_curlCurl_sign_counterexample`,
  `curl3DC_orthoradialLift_cross_normal`,
  `SatisfiesMeridianGlobalBVP`,
  `satisfiesMagPotBVPPlusNonHomog_of_meridianGlobalBVP`,
  `satisfiesMagPotBVPPlusNonHomog_orthoradialLift_iff`,
  `SatisfiesAsymptoticA0BVP`, `SatisfiesAsymptoticA1BVP`,
  `SatisfiesImpedanceBVP`, `meridianOpD_mul_fst_add_div_fst`,
  `meridianOpB_mul_fst_add_div_fst`.

## Source correspondence (`main.tex`, `arXiv:2302.10457v1`)

* Section 3, Eq. (7) (`main.tex:166--186`): `Tor1`, `cylToVec3`, `cylToVec3Tor`, `cylRadiusVec3`,
  `meridianCoords`, `axisymmetricDomain`, `rotationAxis2D`, `meridianAxisGamma0`.
* Section 3.1, Eqs. (8)--(9) (`\label{curl operator in cylindrical coordinates}`,
  `main.tex:188--212`): `cylBasisR`, `cylBasisTheta`, `cylBasisZVec`, `cylCompR`, `cylCompTheta`,
  `cylCompZ`, `cylFieldHat`, `cylCompR_curl3DC`, `cylCompTheta_curl3DC`, `cylCompZ_curl3DC`,
  `div3DC_cylToVec3`.
* Section 3.2.1, Eqs. (10)--(12) & Notation 4 (`\label{Assumption G}`, `main.tex:214--251`):
  `IsAxisymmetricField`, `IsOrthoradialField`, `orthoradialLift`, `meridianNormalLift`,
  `div3DC_orthoradialLift`, `satisfiesDielectricGauge_orthoradialLift`, `meridianOpD`,
  `meridianOpB`, `curl3DC_orthoradialLift`, `curlCurl3DC_orthoradialLift`,
  `curl3DC_orthoradialLift_cross_normal`.
* Section 3.2.3 & 3.3.1--3.3.2, Eqs. (14), (17), (19), (21) (`\label{problem Atheta general}`,
  `main.tex:282--294, 324--371`): `SatisfiesMeridianGlobalBVP`,
  `satisfiesMagPotBVPPlusNonHomog_orthoradialLift_iff`, `SatisfiesAsymptoticA0BVP`,
  `SatisfiesAsymptoticA1BVP`, `SatisfiesImpedanceBVP`.

## Formalization Notes

1. Section 3.1, Eq. (8) (`\label{curl operator in cylindrical coordinates}`, `main.tex:205`) prints
   $(\mathrm{curl}\,\mathcal{A})_z = \frac{1}{z}\partial_r(r A_\theta)$ with $\frac{1}{z}$ instead
   of $\frac{1}{r}$ and omitting $-\frac{1}{r}\partial_\theta A_r$; see `cylCompZ_curl3DC` and
   `erratum_cylindrical_curl_z_counterexample`.
2. Section 3.2.1, Notation 4 (`\label{notation 4}`, Eq. (12), `main.tex:242--246`) describes
   $\mathrm{D}$ as the orthoradial component of $\mathrm{curl}\,\mathrm{curl}$, whereas
   $(\mathrm{curl}\,\mathrm{curl}(A e_\theta))_\theta = -\mathrm{D} A$ (matching `\label{problem
   Atheta general}` and `\label{eqn2 Atheta}` with `SatisfiesMagPotBVPPlusNonHomog`); see
   `cylCompTheta_curlCurl3DC_orthoradialLift` and
   `erratum_orthoradial_curlCurl_sign_counterexample`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10457

open Electromagnetism

open Filter Matrix MeasureTheory Set
open scoped ContDiff Matrix Topology

/-! ### Axisymmetric Domains, Cylindrical Coordinates, and Rotation Axis -/

section AxisymmetricDomains

/-- One-dimensional angular torus $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$. -/
abbrev Tor1 : Type := AddCircle (2 * Real.pi)

/-- Cylindrical-to-Cartesian embedding $(r, \theta, z) \mapsto (r\cos\theta, r\sin\theta, z)$. -/
noncomputable def cylToVec3 (r θ z : ℝ) : Vec3R := ![r * Real.cos θ, r * Real.sin θ, z]
lemma cylToVec3_def (r θ z : ℝ) : cylToVec3 r θ z = ![r * Real.cos θ, r * Real.sin θ, z] := rfl
@[simp, grind =] lemma cylToVec3_apply_zero (r θ z : ℝ) : cylToVec3 r θ z 0 = r * Real.cos θ := rfl
@[simp, grind =] lemma cylToVec3_apply_one (r θ z : ℝ) : cylToVec3 r θ z 1 = r * Real.sin θ := rfl
@[simp, grind =] lemma cylToVec3_apply_two (r θ z : ℝ) : cylToVec3 r θ z 2 = z := rfl
@[simp] lemma cylToVec3_zero_radius (θ z : ℝ) : cylToVec3 0 θ z = ![0, 0, z] := by
  ext i; fin_cases i <;> simp

/-- Angular $2\pi$-periodicity of `cylToVec3` for fixed $(r, z)$. -/
theorem cylToVec3_periodic (r z : ℝ) :
    Function.Periodic (fun θ ↦ cylToVec3 r θ z) (2 * Real.pi) := fun θ ↦ by
  ext i; fin_cases i <;> simp [Real.cos_periodic θ, Real.sin_periodic θ]

/-- Quotient factorization of `cylToVec3` through $\mathbb{T} = \mathbb{R} / (2\pi\mathbb{Z})$. -/
noncomputable def cylToVec3Tor (r : ℝ) (θ : Tor1) (z : ℝ) : Vec3R :=
  (cylToVec3_periodic r z).lift θ
lemma cylToVec3Tor_def (r : ℝ) (θ : Tor1) (z : ℝ) :
    cylToVec3Tor r θ z = (cylToVec3_periodic r z).lift θ := rfl
@[simp, grind =] lemma cylToVec3Tor_coe (r θ z : ℝ) :
    cylToVec3Tor r (θ : Tor1) z = cylToVec3 r θ z := rfl

/-- Continuity of $\theta \mapsto \mathrm{cylToVec3Tor}(r, \theta, z)$ on $\mathbb{T}$. -/
theorem continuous_cylToVec3Tor (r z : ℝ) : Continuous (fun θ : Tor1 ↦ cylToVec3Tor r θ z) :=
  (continuous_pi fun i ↦ by fin_cases i <;> dsimp <;> fun_prop).quotient_liftOn' _

/-- Cylindrical distance $r(x) = \sqrt{x_0^2 + x_1^2}$ from the $z$-axis in $\mathbb{R}^3$. -/
noncomputable def cylRadiusVec3 (x : Vec3R) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)
lemma cylRadiusVec3_def (x : Vec3R) : cylRadiusVec3 x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl
@[grind =] lemma cylRadiusVec3_apply (x : Vec3R) :
    cylRadiusVec3 x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := rfl
theorem cylRadiusVec3_nonneg (x : Vec3R) : 0 ≤ cylRadiusVec3 x := Real.sqrt_nonneg _
@[simp] lemma cylRadiusVec3_zero : cylRadiusVec3 0 = 0 := by simp [cylRadiusVec3_def]
@[simp] lemma cylRadiusVec3_zero_zero (z : ℝ) : cylRadiusVec3 ![0, 0, z] = 0 := by
  simp [cylRadiusVec3_def]
@[simp] lemma cylRadiusVec3_sq (x : Vec3R) : cylRadiusVec3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Vanishing characterization: $r(x) = 0 \iff x_0 = 0 \land x_1 = 0$. -/
theorem cylRadiusVec3_eq_zero_iff (x : Vec3R) : cylRadiusVec3 x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [cylRadiusVec3_def, Real.sqrt_eq_zero (by positivity)]
  exact ⟨fun h ↦ ⟨by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)],
    by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]⟩, fun ⟨h0, h1⟩ ↦ by simp [h0, h1]⟩

/-- Strict positivity characterization: $r(x) > 0 \iff x_0 \ne 0 \lor x_1 \ne 0$. -/
theorem cylRadiusVec3_pos_iff (x : Vec3R) : 0 < cylRadiusVec3 x ↔ x 0 ≠ 0 ∨ x 1 ≠ 0 := by
  rw [cylRadiusVec3_def, Real.sqrt_pos]
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with h | h <;> positivity⟩
  by_contra h0; push Not at h0; rw [h0.1, h0.2] at h; norm_num at h

theorem cylRadiusVec3_ne_zero_iff (x : Vec3R) : cylRadiusVec3 x ≠ 0 ↔ 0 < cylRadiusVec3 x :=
  ⟨fun h ↦ (cylRadiusVec3_nonneg x).lt_of_ne' h, ne_of_gt⟩

@[simp, grind =] lemma cylRadiusVec3_cylToVec3_abs (r θ z : ℝ) :
    cylRadiusVec3 (cylToVec3 r θ z) = |r| := by
  rw [cylRadiusVec3_def]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    linear_combination r ^ 2 * Real.cos_sq_add_sin_sq θ
  simp only [cylToVec3_apply_zero, cylToVec3_apply_one, hsq, Real.sqrt_sq_eq_abs]

/-- Evaluation `cylRadiusVec3 (cylToVec3 r θ z) = r` for $r \ge 0$. -/
theorem cylRadiusVec3_cylToVec3 {r : ℝ} (hr : 0 ≤ r) (θ z : ℝ) :
    cylRadiusVec3 (cylToVec3 r θ z) = r := by rw [cylRadiusVec3_cylToVec3_abs, abs_of_nonneg hr]

/-- Meridian coordinate projection $x \mapsto (r(x), x_2) \in \mathbb{R}^2$. -/
noncomputable def meridianCoords (x : Vec3R) : ℝ × ℝ := (cylRadiusVec3 x, x 2)
lemma meridianCoords_def (x : Vec3R) : meridianCoords x = (cylRadiusVec3 x, x 2) := rfl
@[simp, grind =] lemma meridianCoords_fst (x : Vec3R) :
    (meridianCoords x).1 = cylRadiusVec3 x := rfl
@[simp, grind =] lemma meridianCoords_snd (x : Vec3R) : (meridianCoords x).2 = x 2 := rfl

/-- Meridian coordinates of `cylToVec3 r θ z` equal $(r, z)$ whenever $r \ge 0$. -/
theorem meridianCoords_cylToVec3 {r : ℝ} (hr : 0 ≤ r) (θ z : ℝ) :
    meridianCoords (cylToVec3 r θ z) = (r, z) := by ext <;> simp [cylRadiusVec3_cylToVec3 hr]

/-- Polar angle representation $x = \mathrm{cylToVec3}(r(x), \theta, x_2)$ for all $x \in
\mathbb{R}^3$. -/
theorem exists_angle_cylToVec3 (x : Vec3R) :
    ∃ θ : ℝ, x = cylToVec3 (cylRadiusVec3 x) θ (x 2) := by
  let ζ : ℂ := ⟨x 0, x 1⟩
  have hnorm : ‖ζ‖ = cylRadiusVec3 x := by
    rw [Complex.norm_def, Complex.normSq_mk, cylRadiusVec3_def]; ring_nf
  refine ⟨Complex.arg ζ, ?_⟩; ext i; fin_cases i
  · simpa [ζ, hnorm] using (Complex.norm_mul_cos_arg ζ).symm
  · simpa [ζ, hnorm] using (Complex.norm_mul_sin_arg ζ).symm
  · rfl

/-- Three-dimensional axisymmetric domain generated by rotating $\Omega^m \subseteq \mathbb{R}^2$
around the $z$-axis ($r > 0$). -/
def axisymmetricDomain (Ωm : Set (ℝ × ℝ)) : Set Vec3R :=
  {x : Vec3R | ∃ r > 0, ∃ θ : ℝ, ∃ z : ℝ, (r, z) ∈ Ωm ∧ x = cylToVec3 r θ z}
lemma axisymmetricDomain_def (Ωm : Set (ℝ × ℝ)) : axisymmetricDomain Ωm =
    {x : Vec3R | ∃ r > 0, ∃ θ : ℝ, ∃ z : ℝ, (r, z) ∈ Ωm ∧ x = cylToVec3 r θ z} := rfl
@[simp, grind =] lemma mem_axisymmetricDomain_iff {Ωm : Set (ℝ × ℝ)} {x : Vec3R} :
    x ∈ axisymmetricDomain Ωm ↔
      ∃ r > 0, ∃ θ : ℝ, ∃ z : ℝ, (r, z) ∈ Ωm ∧ x = cylToVec3 r θ z := Iff.rfl

/-- Characterization of `axisymmetricDomain` with $\theta \in \mathbb{T} = \mathbb{R}/(2\pi
\mathbb{Z})$. -/
theorem mem_axisymmetricDomain_iff_tor1 {Ωm : Set (ℝ × ℝ)} {x : Vec3R} :
    x ∈ axisymmetricDomain Ωm ↔
      ∃ r > 0, ∃ θ : Tor1, ∃ z : ℝ, (r, z) ∈ Ωm ∧ x = cylToVec3Tor r θ z := by
  refine ⟨fun ⟨r, hr, θ, z, hmem, hx⟩ ↦ ⟨r, hr, (θ : Tor1), z, hmem, hx⟩, ?_⟩
  rintro ⟨r, hr, θ, z, hmem, hx⟩
  induction θ using Quotient.inductionOn' with
  | h φ => exact ⟨r, hr, φ, z, hmem, hx⟩

/-- Characterization of `axisymmetricDomain Ωm` via `cylRadiusVec3` and `meridianCoords`. -/
theorem axisymmetricDomain_eq_meridianCoords_inter (Ωm : Set (ℝ × ℝ)) :
    axisymmetricDomain Ωm = {x : Vec3R | 0 < cylRadiusVec3 x ∧ meridianCoords x ∈ Ωm} := by
  ext x; constructor
  · rintro ⟨r, hr, θ, z, hmem, rfl⟩
    simp only [Set.mem_ofPred_eq, cylRadiusVec3_cylToVec3 hr.le, meridianCoords_cylToVec3 hr.le]
    exact ⟨hr, hmem⟩
  · rintro ⟨hr, hmem⟩; obtain ⟨θ, hx⟩ := exists_angle_cylToVec3 x
    exact ⟨cylRadiusVec3 x, hr, θ, x 2, hmem, hx⟩

/-- For $\Omega^m \subseteq \{(r, z) \mid r > 0\}$, `axisymmetricDomain Ωm` equals
$\{x \in \mathbb{R}^3 \mid \mathrm{meridianCoords}(x) \in \Omega^m\}$. -/
theorem axisymmetricDomain_eq_preimage_meridianCoords {Ωm : Set (ℝ × ℝ)}
    (hΩm : Ωm ⊆ {p : ℝ × ℝ | 0 < p.1}) :
    axisymmetricDomain Ωm = {x : Vec3R | meridianCoords x ∈ Ωm} := by
  rw [axisymmetricDomain_eq_meridianCoords_inter]
  ext x; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hΩm h, h⟩⟩

/-- Two-dimensional meridian rotation axis $\mathrm{E}_0 = \{(r, z) \in \mathbb{R}^2 \mid
r = 0\}$. -/
def rotationAxis2D : Set (ℝ × ℝ) := {p | p.1 = 0}
lemma rotationAxis2D_def : rotationAxis2D = {p : ℝ × ℝ | p.1 = 0} := rfl
@[simp, grind =] lemma mem_rotationAxis2D_iff {p : ℝ × ℝ} : p ∈ rotationAxis2D ↔ p.1 = 0 := Iff.rfl

/-- Meridian axis boundary portion $\Gamma_0(\Omega^m) = \mathrm{E}_0 \cap \overline{\Omega^m}$. -/
def meridianAxisGamma0 (Ωm : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := rotationAxis2D ∩ closure Ωm
lemma meridianAxisGamma0_def (Ωm : Set (ℝ × ℝ)) :
    meridianAxisGamma0 Ωm = rotationAxis2D ∩ closure Ωm := rfl
@[simp, grind =] lemma mem_meridianAxisGamma0_iff {Ωm : Set (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ meridianAxisGamma0 Ωm ↔ p.1 = 0 ∧ p ∈ closure Ωm := Iff.rfl

end AxisymmetricDomains

/-! ### Cylindrical Frame, Vector Components, `curl`, and `div` -/

section CylindricalCalculus

/-- Radial cylindrical unit basis vector $e_r(\theta) = (\cos\theta, \sin\theta, 0)$. -/
noncomputable def cylBasisR (θ : ℝ) : Vec3R := ![Real.cos θ, Real.sin θ, 0]
/-- Orthoradial cylindrical unit basis vector $e_\theta(\theta) = (-\sin\theta, \cos\theta, 0)$. -/
noncomputable def cylBasisTheta (θ : ℝ) : Vec3R := ![-Real.sin θ, Real.cos θ, 0]
/-- Axial cylindrical unit basis vector $e_z = (0, 0, 1)$. -/
def cylBasisZVec : Vec3R := ![0, 0, 1]

lemma cylBasisR_def (θ : ℝ) : cylBasisR θ = ![Real.cos θ, Real.sin θ, 0] := rfl
lemma cylBasisTheta_def (θ : ℝ) : cylBasisTheta θ = ![-Real.sin θ, Real.cos θ, 0] := rfl
lemma cylBasisZVec_def : cylBasisZVec = ![0, 0, 1] := rfl
@[simp, grind =] lemma cylBasisR_apply_zero (θ : ℝ) : cylBasisR θ 0 = Real.cos θ := rfl
@[simp, grind =] lemma cylBasisR_apply_one (θ : ℝ) : cylBasisR θ 1 = Real.sin θ := rfl
@[simp, grind =] lemma cylBasisR_apply_two (θ : ℝ) : cylBasisR θ 2 = 0 := rfl
@[simp, grind =] lemma cylBasisTheta_apply_zero (θ : ℝ) : cylBasisTheta θ 0 = -Real.sin θ := rfl
@[simp, grind =] lemma cylBasisTheta_apply_one (θ : ℝ) : cylBasisTheta θ 1 = Real.cos θ := rfl
@[simp, grind =] lemma cylBasisTheta_apply_two (θ : ℝ) : cylBasisTheta θ 2 = 0 := rfl
@[simp, grind =] lemma cylBasisZVec_apply_zero : cylBasisZVec 0 = 0 := rfl
@[simp, grind =] lemma cylBasisZVec_apply_one : cylBasisZVec 1 = 0 := rfl
@[simp, grind =] lemma cylBasisZVec_apply_two : cylBasisZVec 2 = 1 := rfl

@[simp] lemma cylBasisR_dot_self (θ : ℝ) : cylBasisR θ ⬝ᵥ cylBasisR θ = 1 := by
  simp [dotProduct, Fin.sum_univ_three, ← sq, Real.cos_sq_add_sin_sq]
@[simp] lemma cylBasisTheta_dot_self (θ : ℝ) : cylBasisTheta θ ⬝ᵥ cylBasisTheta θ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three, cylBasisTheta_apply_zero, cylBasisTheta_apply_one,
    cylBasisTheta_apply_two]; linarith [Real.sin_sq_add_cos_sq θ]
@[simp] lemma cylBasisZVec_dot_self : cylBasisZVec ⬝ᵥ cylBasisZVec = 1 := by
  simp [dotProduct, Fin.sum_univ_three]
@[simp] lemma cylBasisR_dot_cylBasisTheta (θ : ℝ) : cylBasisR θ ⬝ᵥ cylBasisTheta θ = 0 := by
  simp [dotProduct, Fin.sum_univ_three]; ring
@[simp] lemma cylBasisTheta_dot_cylBasisR (θ : ℝ) : cylBasisTheta θ ⬝ᵥ cylBasisR θ = 0 := by
  rw [dotProduct_comm, cylBasisR_dot_cylBasisTheta]
@[simp] lemma cylBasisR_dot_cylBasisZVec (θ : ℝ) : cylBasisR θ ⬝ᵥ cylBasisZVec = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
@[simp] lemma cylBasisZVec_dot_cylBasisR (θ : ℝ) : cylBasisZVec ⬝ᵥ cylBasisR θ = 0 := by
  rw [dotProduct_comm, cylBasisR_dot_cylBasisZVec]
@[simp] lemma cylBasisTheta_dot_cylBasisZVec (θ : ℝ) : cylBasisTheta θ ⬝ᵥ cylBasisZVec = 0 := by
  simp [dotProduct, Fin.sum_univ_three]
@[simp] lemma cylBasisZVec_dot_cylBasisTheta (θ : ℝ) : cylBasisZVec ⬝ᵥ cylBasisTheta θ = 0 := by
  rw [dotProduct_comm, cylBasisTheta_dot_cylBasisZVec]

/-- Right-handed cross product $e_r(\theta) \times e_\theta(\theta) = e_z$. -/
@[simp] theorem cylBasisR_cross_cylBasisTheta (θ : ℝ) :
    cylBasisR θ ⨯₃ cylBasisTheta θ = cylBasisZVec := by
  ext i; fin_cases i <;> simp [cross_apply]; linarith [Real.cos_sq_add_sin_sq θ]

/-- Right-handed cross product $e_\theta(\theta) \times e_z = e_r(\theta)$. -/
@[simp] theorem cylBasisTheta_cross_cylBasisZVec (θ : ℝ) :
    cylBasisTheta θ ⨯₃ cylBasisZVec = cylBasisR θ := by ext i; fin_cases i <;> simp [cross_apply]

/-- Right-handed cross product $e_z \times e_r(\theta) = e_\theta(\theta)$. -/
@[simp] theorem cylBasisZVec_cross_cylBasisR (θ : ℝ) :
    cylBasisZVec ⨯₃ cylBasisR θ = cylBasisTheta θ := by ext i; fin_cases i <;> simp [cross_apply]

@[simp] lemma cylBasisR_cross_cylBasisZVec (θ : ℝ) :
    cylBasisR θ ⨯₃ cylBasisZVec = -cylBasisTheta θ := by
  rw [← neg_cross, cylBasisZVec_cross_cylBasisR]

/-- Radial cylindrical component $A_r(r, \theta, z) = \mathcal{A}_0(x)\cos\theta +
\mathcal{A}_1(x)\sin\theta$. -/
noncomputable def cylCompR (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : ℂ :=
  𝒜 (cylToVec3 r θ z) 0 * Real.cos θ + 𝒜 (cylToVec3 r θ z) 1 * Real.sin θ
/-- Orthoradial cylindrical component $A_\theta(r, \theta, z) = -\mathcal{A}_0(x)\sin\theta +
\mathcal{A}_1(x)\cos\theta$. -/
noncomputable def cylCompTheta (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : ℂ :=
  -𝒜 (cylToVec3 r θ z) 0 * Real.sin θ + 𝒜 (cylToVec3 r θ z) 1 * Real.cos θ
/-- Axial cylindrical component $A_z(r, \theta, z) = \mathcal{A}_2(x)$. -/
noncomputable def cylCompZ (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : ℂ := 𝒜 (cylToVec3 r θ z) 2
/-- Bundled cylindrical component vector $\hat{\mathcal{A}} = (A_r, A_\theta, A_z)$. -/
noncomputable def cylFieldHat (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : Vec3C :=
  ![cylCompR 𝒜 r θ z, cylCompTheta 𝒜 r θ z, cylCompZ 𝒜 r θ z]

lemma cylCompR_def (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : cylCompR 𝒜 r θ z =
    𝒜 (cylToVec3 r θ z) 0 * Real.cos θ + 𝒜 (cylToVec3 r θ z) 1 * Real.sin θ := rfl
lemma cylCompTheta_def (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : cylCompTheta 𝒜 r θ z =
    -𝒜 (cylToVec3 r θ z) 0 * Real.sin θ + 𝒜 (cylToVec3 r θ z) 1 * Real.cos θ := rfl
lemma cylCompZ_def (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylCompZ 𝒜 r θ z = 𝒜 (cylToVec3 r θ z) 2 := rfl
lemma cylFieldHat_def (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylFieldHat 𝒜 r θ z = ![cylCompR 𝒜 r θ z, cylCompTheta 𝒜 r θ z, cylCompZ 𝒜 r θ z] := rfl
@[grind =] lemma cylCompR_apply (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : cylCompR 𝒜 r θ z =
    𝒜 (cylToVec3 r θ z) 0 * Real.cos θ + 𝒜 (cylToVec3 r θ z) 1 * Real.sin θ := rfl
@[grind =] lemma cylCompTheta_apply (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) : cylCompTheta 𝒜 r θ z =
    -𝒜 (cylToVec3 r θ z) 0 * Real.sin θ + 𝒜 (cylToVec3 r θ z) 1 * Real.cos θ := rfl
@[grind =] lemma cylCompZ_apply (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylCompZ 𝒜 r θ z = 𝒜 (cylToVec3 r θ z) 2 := rfl
@[simp, grind =] lemma cylFieldHat_apply_zero (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylFieldHat 𝒜 r θ z 0 = cylCompR 𝒜 r θ z := rfl
@[simp, grind =] lemma cylFieldHat_apply_one (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylFieldHat 𝒜 r θ z 1 = cylCompTheta 𝒜 r θ z := rfl
@[simp, grind =] lemma cylFieldHat_apply_two (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylFieldHat 𝒜 r θ z 2 = cylCompZ 𝒜 r θ z := rfl

lemma cylCompR_eq_dotProduct (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylCompR 𝒜 r θ z = 𝒜 (cylToVec3 r θ z) ⬝ᵥ realToComplexVec (cylBasisR θ) := by
  simp [cylCompR_def, dotProduct, Fin.sum_univ_three]
lemma cylCompTheta_eq_dotProduct (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylCompTheta 𝒜 r θ z = 𝒜 (cylToVec3 r θ z) ⬝ᵥ realToComplexVec (cylBasisTheta θ) := by
  simp [cylCompTheta_def, dotProduct, Fin.sum_univ_three]
lemma cylCompZ_eq_dotProduct (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    cylCompZ 𝒜 r θ z = 𝒜 (cylToVec3 r θ z) ⬝ᵥ realToComplexVec cylBasisZVec := by
  simp [cylCompZ_def, dotProduct, Fin.sum_univ_three]

/-- Exact reconstruction of $\mathcal{A}(\mathrm{cylToVec3}(r, \theta, z))$ in the cylindrical
frame $(e_r(\theta), e_\theta(\theta), e_z)$. -/
theorem cylToVec3_field_reconstruction (𝒜 : Vec3R → Vec3C) (r θ z : ℝ) :
    𝒜 (cylToVec3 r θ z) =
      cylCompR 𝒜 r θ z • realToComplexVec (cylBasisR θ) +
        cylCompTheta 𝒜 r θ z • realToComplexVec (cylBasisTheta θ) +
        cylCompZ 𝒜 r θ z • realToComplexVec cylBasisZVec := by
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq θ
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply,
      cylBasisR_apply_zero, cylBasisTheta_apply_zero, cylBasisZVec_apply_zero, Complex.ofReal_neg,
      Complex.ofReal_zero, mul_zero, add_zero, cylCompR_def, cylCompTheta_def]
    linear_combination 𝒜 (cylToVec3 r θ z) 0 * (-hsc)
  · simp only [Fin.mk_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul, realToComplexVec_apply,
      cylBasisR_apply_one, cylBasisTheta_apply_one, cylBasisZVec_apply_one, Complex.ofReal_zero,
      mul_zero, add_zero, cylCompR_def, cylCompTheta_def]
    linear_combination 𝒜 (cylToVec3 r θ z) 1 * (-hsc)
  · simp [cylCompZ_def]

private lemma hasDerivAt_comp_cylToVec3_slice {𝒜 : Vec3R → Vec3C} {γ : ℝ → Vec3R} {t : ℝ}
    {v : Vec3R} (hγ : HasDerivAt γ v t) (h𝒜 : DifferentiableAt ℝ 𝒜 (γ t)) (j : Fin 3) :
    HasDerivAt (fun s ↦ 𝒜 (γ s) j)
      ((v 0 : ℂ) * partialDerivC 0 (fun y ↦ 𝒜 y j) (γ t) +
        (v 1 : ℂ) * partialDerivC 1 (fun y ↦ 𝒜 y j) (γ t) +
        (v 2 : ℂ) * partialDerivC 2 (fun y ↦ 𝒜 y j) (γ t)) t := by
  have hcomp : HasDerivAt (fun s ↦ 𝒜 (γ s) j) (fderiv ℝ 𝒜 (γ t) v j) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp_hasDerivAt t
      (h𝒜.hasFDerivAt.comp_hasDerivAt t hγ)
  convert hcomp using 1
  have hv : v = ∑ i : Fin 3, v i • stdBasisR i := by ext k; simp
  conv_rhs => rw [hv]
  rw [map_sum, Fin.sum_univ_three]
  simp only [Pi.add_apply, map_smul, Pi.smul_apply, Complex.real_smul, ← partialDerivC_def,
    partialDerivC_pi_apply h𝒜]

private lemma hasDerivAt_comp_cylToVec3_r {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (j : Fin 3) :
    HasDerivAt (fun ρ ↦ 𝒜 (cylToVec3 ρ θ z) j)
      ((Real.cos θ : ℂ) * partialDerivC 0 (fun y ↦ 𝒜 y j) (cylToVec3 r θ z) +
        (Real.sin θ : ℂ) * partialDerivC 1 (fun y ↦ 𝒜 y j) (cylToVec3 r θ z)) r := by
  have hγ : HasDerivAt (fun ρ ↦ cylToVec3 ρ θ z) (cylBasisR θ) r := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
    · simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
    · exact hasDerivAt_const r z
  simpa using hasDerivAt_comp_cylToVec3_slice hγ h𝒜 j

private lemma hasDerivAt_comp_cylToVec3_theta {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (j : Fin 3) :
    HasDerivAt (fun φ ↦ 𝒜 (cylToVec3 r φ z) j)
      ((r : ℂ) * (-(Real.sin θ : ℂ) * partialDerivC 0 (fun y ↦ 𝒜 y j) (cylToVec3 r θ z) +
        (Real.cos θ : ℂ) * partialDerivC 1 (fun y ↦ 𝒜 y j) (cylToVec3 r θ z))) θ := by
  have hγ : HasDerivAt (fun φ ↦ cylToVec3 r φ z) (r • cylBasisTheta θ) θ := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [mul_neg] using (Real.hasDerivAt_cos θ).const_mul r
    · simpa using (Real.hasDerivAt_sin θ).const_mul r
    · simpa using hasDerivAt_const θ z
  convert hasDerivAt_comp_cylToVec3_slice hγ h𝒜 j using 1; simp; ring

private lemma hasDerivAt_comp_cylToVec3_z {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (j : Fin 3) :
    HasDerivAt (fun ζ ↦ 𝒜 (cylToVec3 r θ ζ) j)
      (partialDerivC 2 (fun y ↦ 𝒜 y j) (cylToVec3 r θ z)) z := by
  have hγ : HasDerivAt (fun ζ ↦ cylToVec3 r θ ζ) cylBasisZVec z := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · exact hasDerivAt_const z (r * Real.cos θ)
    · exact hasDerivAt_const z (r * Real.sin θ)
    · exact hasDerivAt_id z
  simpa using hasDerivAt_comp_cylToVec3_slice hγ h𝒜 j

private lemma hasDerivAt_ofReal_id (r : ℝ) : HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ)) 1 r := by
  have h := (hasDerivAt_id' r).ofReal_comp; rwa [Complex.ofReal_one] at h
private lemma hasDerivAt_ofReal_cos (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ (Real.cos φ : ℂ)) (-(Real.sin θ : ℂ)) θ := by
  simpa only [Complex.ofReal_neg] using (Real.hasDerivAt_cos θ).ofReal_comp
private lemma hasDerivAt_ofReal_sin (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦ (Real.sin φ : ℂ)) (Real.cos θ : ℂ) θ :=
  (Real.hasDerivAt_sin θ).ofReal_comp

/-- Radial cylindrical component of the curl off the rotation axis ($r \ne 0$):
$(\mathrm{curl}\,\mathcal{A})_r = \frac{1}{r}\partial_\theta A_z - \partial_z A_\theta$. -/
theorem cylCompR_curl3DC {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (hr : r ≠ 0) :
    cylCompR (curl3DC 𝒜) r θ z =
      (1 / (r : ℂ)) * deriv (fun φ ↦ cylCompZ 𝒜 r φ z) θ -
        deriv (fun ζ ↦ cylCompTheta 𝒜 r θ ζ) z := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hd_φ := hasDerivAt_comp_cylToVec3_theta h𝒜 2
  have hd_z := ((hasDerivAt_comp_cylToVec3_z h𝒜 0).neg.mul_const (Real.sin θ : ℂ)).add
    ((hasDerivAt_comp_cylToVec3_z h𝒜 1).mul_const (Real.cos θ : ℂ))
  change HasDerivAt (fun φ ↦ cylCompZ 𝒜 r φ z) _ θ at hd_φ
  change HasDerivAt (fun ζ ↦ cylCompTheta 𝒜 r θ ζ) _ z at hd_z
  rw [hd_φ.deriv, hd_z.deriv, cylCompR_def, curl3DC_apply_zero, curl3DC_apply_one]
  field_simp [hrC]; ring

/-- Orthoradial cylindrical component of the curl:
$(\mathrm{curl}\,\mathcal{A})_\theta = \partial_z A_r - \partial_r A_z$. -/
theorem cylCompTheta_curl3DC {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) :
    cylCompTheta (curl3DC 𝒜) r θ z =
      deriv (fun ζ ↦ cylCompR 𝒜 r θ ζ) z - deriv (fun ρ ↦ cylCompZ 𝒜 ρ θ z) r := by
  have hd_z := ((hasDerivAt_comp_cylToVec3_z h𝒜 0).mul_const (Real.cos θ : ℂ)).add
    ((hasDerivAt_comp_cylToVec3_z h𝒜 1).mul_const (Real.sin θ : ℂ))
  have hd_r := hasDerivAt_comp_cylToVec3_r h𝒜 2
  change HasDerivAt (fun ζ ↦ cylCompR 𝒜 r θ ζ) _ z at hd_z
  change HasDerivAt (fun ρ ↦ cylCompZ 𝒜 ρ θ z) _ r at hd_r
  rw [hd_z.deriv, hd_r.deriv, cylCompTheta_def, curl3DC_apply_zero, curl3DC_apply_one]; ring

/-- Axial cylindrical component of the curl off the rotation axis ($r \ne 0$):
$(\mathrm{curl}\,\mathcal{A})_z = \frac{1}{r}(\partial_r(r A_\theta) - \partial_\theta A_r)$. -/
theorem cylCompZ_curl3DC {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (hr : r ≠ 0) :
    cylCompZ (curl3DC 𝒜) r θ z =
      (1 / (r : ℂ)) * (deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ θ z) r -
        deriv (fun φ ↦ cylCompR 𝒜 r φ z) θ) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq θ
  have hd_Aθ_r := ((hasDerivAt_comp_cylToVec3_r h𝒜 0).neg.mul_const (Real.sin θ : ℂ)).add
    ((hasDerivAt_comp_cylToVec3_r h𝒜 1).mul_const (Real.cos θ : ℂ))
  change HasDerivAt (fun ρ ↦ cylCompTheta 𝒜 ρ θ z) _ r at hd_Aθ_r
  have hd_ρAθ := (hasDerivAt_ofReal_id r).mul hd_Aθ_r
  change HasDerivAt (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ θ z) _ r at hd_ρAθ
  have hd_Ar_φ := ((hasDerivAt_comp_cylToVec3_theta h𝒜 0).mul (hasDerivAt_ofReal_cos θ)).add
    ((hasDerivAt_comp_cylToVec3_theta h𝒜 1).mul (hasDerivAt_ofReal_sin θ))
  change HasDerivAt (fun φ ↦ cylCompR 𝒜 r φ z) _ θ at hd_Ar_φ
  rw [hd_ρAθ.deriv, hd_Ar_φ.deriv, cylCompTheta_def, cylCompZ_def, curl3DC_apply_two]
  field_simp [hrC]
  linear_combination (r : ℂ) * (partialDerivC 0 (fun y ↦ 𝒜 y 1) (cylToVec3 r θ z) -
    partialDerivC 1 (fun y ↦ 𝒜 y 0) (cylToVec3 r θ z)) * (-hsc)

/-- Complete cylindrical component vector $\widehat{\mathrm{curl}\,\mathcal{A}}(r, \theta, z)$ off
the rotation axis ($r \ne 0$). -/
theorem cylFieldHat_curl3DC {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (hr : r ≠ 0) :
    cylFieldHat (curl3DC 𝒜) r θ z =
      ![(1 / (r : ℂ)) * deriv (fun φ ↦ cylCompZ 𝒜 r φ z) θ -
          deriv (fun ζ ↦ cylCompTheta 𝒜 r θ ζ) z,
        deriv (fun ζ ↦ cylCompR 𝒜 r θ ζ) z - deriv (fun ρ ↦ cylCompZ 𝒜 ρ θ z) r,
        (1 / (r : ℂ)) * (deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ θ z) r -
          deriv (fun φ ↦ cylCompR 𝒜 r φ z) θ)] := by
  ext i; fin_cases i
  · exact cylCompR_curl3DC h𝒜 hr
  · exact cylCompTheta_curl3DC h𝒜
  · exact cylCompZ_curl3DC h𝒜 hr

/-- Cylindrical divergence formula off the rotation axis ($r \ne 0$):
$\mathrm{div}\,\mathcal{A} = \partial_r A_r + \frac{1}{r} A_r + \frac{1}{r}\partial_\theta A_\theta
+ \partial_z A_z$. -/
theorem div3DC_cylToVec3 {𝒜 : Vec3R → Vec3C} {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (hr : r ≠ 0) :
    div3DC 𝒜 (cylToVec3 r θ z) =
      deriv (fun ρ ↦ cylCompR 𝒜 ρ θ z) r + (1 / (r : ℂ)) * cylCompR 𝒜 r θ z +
        (1 / (r : ℂ)) * deriv (fun φ ↦ cylCompTheta 𝒜 r φ z) θ +
        deriv (fun ζ ↦ cylCompZ 𝒜 r θ ζ) z := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    norm_cast; exact Real.cos_sq_add_sin_sq θ
  have hd_Ar_r := ((hasDerivAt_comp_cylToVec3_r h𝒜 0).mul_const (Real.cos θ : ℂ)).add
    ((hasDerivAt_comp_cylToVec3_r h𝒜 1).mul_const (Real.sin θ : ℂ))
  change HasDerivAt (fun ρ ↦ cylCompR 𝒜 ρ θ z) _ r at hd_Ar_r
  have hd_Aθ_φ := ((hasDerivAt_comp_cylToVec3_theta h𝒜 0).neg.mul (hasDerivAt_ofReal_sin θ)).add
    ((hasDerivAt_comp_cylToVec3_theta h𝒜 1).mul (hasDerivAt_ofReal_cos θ))
  change HasDerivAt (fun φ ↦ cylCompTheta 𝒜 r φ z) _ θ at hd_Aθ_φ
  have hd_Az_z := hasDerivAt_comp_cylToVec3_z h𝒜 2
  change HasDerivAt (fun ζ ↦ cylCompZ 𝒜 r θ ζ) _ z at hd_Az_z
  rw [div3DC_def, Fin.sum_univ_three, hd_Ar_r.deriv, hd_Aθ_φ.deriv, hd_Az_z.deriv, cylCompR_def]
  rw [show (-fun φ ↦ 𝒜 (cylToVec3 r φ z) 0) θ = -𝒜 (cylToVec3 r θ z) 0 from rfl]; field_simp [hrC]
  linear_combination (r : ℂ) * (partialDerivC 0 (fun y ↦ 𝒜 y 0) (cylToVec3 r θ z) +
    partialDerivC 1 (fun y ↦ 𝒜 y 1) (cylToVec3 r θ z)) * (-hsc)

end CylindricalCalculus

/-! ### Axisymmetric Orthoradial Fields, Meridian Operators `D` and `B`, and Errata Witnesses -/

section AxisymmetricOrthoradial

/-- A complex vector field $\mathcal{A} : \mathbb{R}^3 \to \mathbb{C}^3$ is axisymmetric if
$\hat{\mathcal{A}}(r, \theta, z)$ is independent of $\theta$. -/
def IsAxisymmetricField (𝒜 : Vec3R → Vec3C) : Prop :=
  ∀ r θ₁ θ₂ z : ℝ, cylFieldHat 𝒜 r θ₁ z = cylFieldHat 𝒜 r θ₂ z
lemma isAxisymmetricField_def (𝒜 : Vec3R → Vec3C) :
    IsAxisymmetricField 𝒜 ↔ ∀ r θ₁ θ₂ z : ℝ, cylFieldHat 𝒜 r θ₁ z = cylFieldHat 𝒜 r θ₂ z :=
  Iff.rfl
@[simp, grind =] lemma isAxisymmetricField_iff {𝒜 : Vec3R → Vec3C} :
    IsAxisymmetricField 𝒜 ↔ ∀ r θ₁ θ₂ z : ℝ, cylFieldHat 𝒜 r θ₁ z = cylFieldHat 𝒜 r θ₂ z :=
  Iff.rfl

/-- Axial curl component for an axisymmetric vector field ($r \ne 0$):
$(\mathrm{curl}\,\mathcal{A})_z = \frac{1}{r}\partial_r(r A_\theta)$. -/
theorem cylCompZ_curl3DC_of_isAxisymmetricField {𝒜 : Vec3R → Vec3C}
    (hax : IsAxisymmetricField 𝒜) {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (hr : r ≠ 0) :
    cylCompZ (curl3DC 𝒜) r θ z =
      (1 / (r : ℂ)) * deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ θ z) r := by
  have hconst : (fun φ ↦ cylCompR 𝒜 r φ z) = fun _ ↦ cylCompR 𝒜 r θ z :=
    funext fun φ ↦ congr_fun (hax r φ θ z) 0
  rw [cylCompZ_curl3DC h𝒜 hr, hconst, deriv_const, sub_zero]

/-- Cylindrical divergence for an axisymmetric vector field ($r \ne 0$):
$\mathrm{div}\,\mathcal{A} = \partial_r A_r + \frac{1}{r} A_r + \partial_z A_z$. -/
theorem div3DC_cylToVec3_of_isAxisymmetricField {𝒜 : Vec3R → Vec3C}
    (hax : IsAxisymmetricField 𝒜) {r θ z : ℝ}
    (h𝒜 : DifferentiableAt ℝ 𝒜 (cylToVec3 r θ z)) (hr : r ≠ 0) :
    div3DC 𝒜 (cylToVec3 r θ z) =
      deriv (fun ρ ↦ cylCompR 𝒜 ρ θ z) r + (1 / (r : ℂ)) * cylCompR 𝒜 r θ z +
        deriv (fun ζ ↦ cylCompZ 𝒜 r θ ζ) z := by
  have hconst : (fun φ ↦ cylCompTheta 𝒜 r φ z) = fun _ ↦ cylCompTheta 𝒜 r θ z :=
    funext fun φ ↦ congr_fun (hax r φ θ z) 1
  rw [div3DC_cylToVec3 h𝒜 hr, hconst, deriv_const, mul_zero, add_zero]

/-- A complex vector field $\mathcal{A} : \mathbb{R}^3 \to \mathbb{C}^3$ is orthoradial if
$A_r = 0$ and $A_z = 0$ everywhere. -/
def IsOrthoradialField (𝒜 : Vec3R → Vec3C) : Prop :=
  ∀ r θ z : ℝ, cylCompR 𝒜 r θ z = 0 ∧ cylCompZ 𝒜 r θ z = 0
lemma isOrthoradialField_def (𝒜 : Vec3R → Vec3C) :
    IsOrthoradialField 𝒜 ↔ ∀ r θ z : ℝ, cylCompR 𝒜 r θ z = 0 ∧ cylCompZ 𝒜 r θ z = 0 := Iff.rfl
@[simp, grind =] lemma isOrthoradialField_iff {𝒜 : Vec3R → Vec3C} :
    IsOrthoradialField 𝒜 ↔ ∀ r θ z : ℝ, cylCompR 𝒜 r θ z = 0 ∧ cylCompZ 𝒜 r θ z = 0 := Iff.rfl

/-- Canonical 3D lift of a scalar meridian potential $A : \mathbb{R}^2 \to \mathbb{C}$ to an
axisymmetric orthoradial field $\mathcal{A}(x) = A(r(x), x_2)\, e_\theta(x)$ (zero on $r(x) = 0$).
-/
noncomputable def orthoradialLift (A : ℝ × ℝ → ℂ) (x : Vec3R) : Vec3C :=
  if cylRadiusVec3 x = 0 then 0
  else A (meridianCoords x) •
    ![-((x 1 / cylRadiusVec3 x : ℝ) : ℂ), ((x 0 / cylRadiusVec3 x : ℝ) : ℂ), 0]
lemma orthoradialLift_def (A : ℝ × ℝ → ℂ) (x : Vec3R) :
    orthoradialLift A x =
      if cylRadiusVec3 x = 0 then 0
      else A (meridianCoords x) •
        ![-((x 1 / cylRadiusVec3 x : ℝ) : ℂ), ((x 0 / cylRadiusVec3 x : ℝ) : ℂ), 0] := rfl
@[simp] lemma orthoradialLift_of_cylRadiusVec3_eq_zero (A : ℝ × ℝ → ℂ) {x : Vec3R}
    (hx : cylRadiusVec3 x = 0) : orthoradialLift A x = 0 := by simp [orthoradialLift_def, hx]

/-- For $r > 0$, `orthoradialLift A (cylToVec3 r θ z) = A(r, z) • e_θ(θ)`. -/
theorem orthoradialLift_cylToVec3 (A : ℝ × ℝ → ℂ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    orthoradialLift A (cylToVec3 r θ z) = A (r, z) • realToComplexVec (cylBasisTheta θ) := by
  rw [orthoradialLift_def, cylRadiusVec3_cylToVec3 hr.le, meridianCoords_cylToVec3 hr.le,
    ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne']
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hr.ne']

@[simp, grind =] lemma cylCompR_orthoradialLift (A : ℝ × ℝ → ℂ) (r θ z : ℝ) :
    cylCompR (orthoradialLift A) r θ z = 0 := by
  by_cases hr : r = 0
  · subst hr; simp [cylCompR_def]
  · have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
    simp only [cylCompR_def, orthoradialLift_def, cylRadiusVec3_cylToVec3_abs, habs, ↓reduceIte,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, cylToVec3_apply_zero,
      cylToVec3_apply_one, Complex.ofReal_div, Complex.ofReal_mul]; ring

@[simp, grind =] lemma cylCompZ_orthoradialLift (A : ℝ × ℝ → ℂ) (r θ z : ℝ) :
    cylCompZ (orthoradialLift A) r θ z = 0 := by
  by_cases hr : r = 0
  · subst hr; simp [cylCompZ_def]
  · simp [cylCompZ_def, orthoradialLift_def, abs_ne_zero.mpr hr]

/-- For $r > 0$, the orthoradial component of `orthoradialLift A` recovers $A(r, z)$. -/
theorem cylCompTheta_orthoradialLift (A : ℝ × ℝ → ℂ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylCompTheta (orthoradialLift A) r θ z = A (r, z) := by
  rw [cylCompTheta_eq_dotProduct, orthoradialLift_cylToVec3 A hr, smul_dotProduct,
    realToComplexVec_dotProduct, cylBasisTheta_dot_self, Complex.ofReal_one, smul_eq_mul, mul_one]

/-- For $r > 0$, $\widehat{\mathrm{orthoradialLift}\,A}(r, \theta, z) = (0, A(r, z), 0)$. -/
theorem cylFieldHat_orthoradialLift (A : ℝ × ℝ → ℂ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    cylFieldHat (orthoradialLift A) r θ z = ![0, A (r, z), 0] := by
  ext i; fin_cases i <;> simp [cylCompTheta_orthoradialLift A hr]

theorem isOrthoradialField_orthoradialLift (A : ℝ × ℝ → ℂ) :
    IsOrthoradialField (orthoradialLift A) :=
  fun r θ z ↦ ⟨cylCompR_orthoradialLift A r θ z, cylCompZ_orthoradialLift A r θ z⟩

theorem isAxisymmetricField_orthoradialLift (A : ℝ × ℝ → ℂ) :
    IsAxisymmetricField (orthoradialLift A) := by
  intro r θ₁ θ₂ z
  have hcompT : ∀ φ : ℝ, cylCompTheta (orthoradialLift A) r φ z =
      if r = 0 then 0 else ((r / |r| : ℝ) : ℂ) * A (|r|, z) := fun φ ↦ by
    by_cases hr : r = 0
    · subst hr; simp [cylCompTheta_def]
    · have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
      have habsC : ((|r| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs
      have hsc : (Real.sin φ : ℂ) ^ 2 + (Real.cos φ : ℂ) ^ 2 = 1 := by
        norm_cast; exact Real.sin_sq_add_cos_sq φ
      simp only [hr, ↓reduceIte, cylCompTheta_def, orthoradialLift_def, cylRadiusVec3_cylToVec3_abs,
        habs, meridianCoords_def, cylToVec3_apply_zero, cylToVec3_apply_one, cylToVec3_apply_two,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div,
        Complex.ofReal_mul]
      field_simp [habsC]; linear_combination ((r : ℂ) * A (|r|, z)) * hsc
  ext i; fin_cases i <;> simp [hcompT θ₁, hcompT θ₂]

/-- Counterexample to the typographical $\frac{1}{z}\partial_r(r A_\theta)$ axial curl formula: on
the smooth, divergence-free, axisymmetric, orthoradial field $\mathcal{A}(x) = (-x_1, x_0, 0)$, at
$(r, \theta, z) = (1, 0, 2)$ one has $(\mathrm{curl}\,\mathcal{A})_z(1, 0, 2) = 2$, whereas
$\frac{1}{z}\partial_r(r A_\theta)$ evaluates to $1 \ne 2$. -/
theorem erratum_cylindrical_curl_z_counterexample :
    let 𝒜 : Vec3R → Vec3C := fun x ↦ ![-(x 1 : ℂ), (x 0 : ℂ), 0]
    ContDiff ℝ ∞ 𝒜 ∧ (∀ x : Vec3R, div3DC 𝒜 x = 0) ∧
      IsAxisymmetricField 𝒜 ∧ IsOrthoradialField 𝒜 ∧
      cylCompZ (curl3DC 𝒜) 1 0 2 = 2 ∧
      (1 / ((2 : ℝ) : ℂ)) * deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ 0 2) 1 = 1 ∧
      cylCompZ (curl3DC 𝒜) 1 0 2 ≠
        (1 / ((2 : ℝ) : ℂ)) * deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ 0 2) 1 := by
  dsimp only
  let 𝒜 : Vec3R → Vec3C := fun x ↦ ![-(x 1 : ℂ), (x 0 : ℂ), 0]
  have h𝒜_eq : 𝒜 = orthoradialLift (fun p ↦ (p.1 : ℂ)) := by
    ext x i; by_cases hr : cylRadiusVec3 x = 0
    · obtain ⟨hx0, hx1⟩ := (cylRadiusVec3_eq_zero_iff x).mp hr
      fin_cases i <;> simp [𝒜, hr, hx0, hx1]
    · have hrC : (cylRadiusVec3 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      fin_cases i <;> simp [𝒜, orthoradialLift_def, hr] <;> field_simp [hrC]
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Vec3R ↦ (x j : ℂ)) := fun j ↦
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
  have hcd : ContDiff ℝ ∞ 𝒜 := contDiff_pi.mpr fun i ↦ by
    fin_cases i; exacts [(hp 1).neg, hp 0, contDiff_const]
  have hpderiv : ∀ i j : Fin 3, ∀ x : Vec3R,
      partialDerivC i (fun y : Vec3R ↦ (y j : ℂ)) x = if i = j then 1 else 0 := fun i j x ↦ by
    have hfd : HasFDerivAt (fun y : Vec3R ↦ (y j : ℂ))
        (Complex.ofRealCLM.comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt
    rw [partialDerivC_def, hfd.fderiv]; fin_cases i <;> fin_cases j <;> simp
  have hdiv : ∀ x : Vec3R, div3DC 𝒜 x = 0 := fun x ↦ by
    rw [div3DC_def, Fin.sum_univ_three]
    simp [𝒜, partialDerivC_neg, hpderiv 0 1 x, hpderiv 1 0 x]
  have hax : IsAxisymmetricField 𝒜 := h𝒜_eq ▸ isAxisymmetricField_orthoradialLift _
  have hortho : IsOrthoradialField 𝒜 := h𝒜_eq ▸ isOrthoradialField_orthoradialLift _
  have hderiv_sq : deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ 0 2) 1 = 2 := by
    have hev : (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ 0 2) =ᶠ[𝓝 1]
        fun ρ : ℝ ↦ ((ρ ^ 2 : ℝ) : ℂ) := by
      filter_upwards [lt_mem_nhds zero_lt_one] with ρ hρ
      rw [h𝒜_eq, cylCompTheta_orthoradialLift _ hρ]; push_cast; ring
    rw [hev.deriv_eq, ((hasDerivAt_pow 2 (1 : ℝ)).ofReal_comp).deriv]; norm_num
  have hcurlZ : cylCompZ (curl3DC 𝒜) 1 0 2 = 2 := by
    rw [cylCompZ_curl3DC_of_isAxisymmetricField hax
      (hcd.contDiffAt.differentiableAt (by simp)) one_ne_zero, hderiv_sq]; norm_num
  have herr : (1 / ((2 : ℝ) : ℂ)) * deriv (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta 𝒜 ρ 0 2) 1 = 1 := by
    rw [hderiv_sq]; norm_num
  exact ⟨hcd, hdiv, hax, hortho, hcurlZ, herr, by rw [hcurlZ, herr]; norm_num⟩

/-- Canonical 3D lift of a meridian normal field $(n_r, n_z) : \mathbb{R}^2 \to \mathbb{R}^2$ to an
axisymmetric normal vector field $n(x) = n_r(r, z)\, e_r(\theta) + n_z(r, z)\, e_z$. -/
noncomputable def meridianNormalLift (nr nz : ℝ × ℝ → ℝ) (x : Vec3R) : Vec3R :=
  if cylRadiusVec3 x = 0 then ![0, 0, nz (0, x 2)]
  else nr (meridianCoords x) • ![x 0 / cylRadiusVec3 x, x 1 / cylRadiusVec3 x, 0] +
    nz (meridianCoords x) • cylBasisZVec
lemma meridianNormalLift_def (nr nz : ℝ × ℝ → ℝ) (x : Vec3R) :
    meridianNormalLift nr nz x =
      if cylRadiusVec3 x = 0 then ![0, 0, nz (0, x 2)]
      else nr (meridianCoords x) • ![x 0 / cylRadiusVec3 x, x 1 / cylRadiusVec3 x, 0] +
        nz (meridianCoords x) • cylBasisZVec := rfl

/-- For $r > 0$, `meridianNormalLift nr nz (cylToVec3 r θ z) = nr(r, z) • e_r(θ) + nz(r, z) • e_z`.
-/
theorem meridianNormalLift_cylToVec3 (nr nz : ℝ × ℝ → ℝ) {r : ℝ} (hr : 0 < r) (θ z : ℝ) :
    meridianNormalLift nr nz (cylToVec3 r θ z) =
      nr (r, z) • cylBasisR θ + nz (r, z) • cylBasisZVec := by
  rw [meridianNormalLift_def, cylRadiusVec3_cylToVec3 hr.le, meridianCoords_cylToVec3 hr.le,
    ite_eq_right_iff.mpr fun h ↦ absurd h hr.ne']
  ext i; fin_cases i <;> simp [mul_div_cancel_left₀ _ hr.ne']

@[simp, grind =] lemma cylCompTheta_meridianNormalLift (nr nz : ℝ × ℝ → ℝ) (r θ z : ℝ) :
    cylCompTheta (realToComplexVec ∘ meridianNormalLift nr nz) r θ z = 0 := by
  by_cases hr : r = 0
  · subst hr; simp [cylCompTheta_def, meridianNormalLift_def]
  · have habs : |r| ≠ 0 := abs_ne_zero.mpr hr
    simp only [Function.comp_apply, cylCompTheta_def, meridianNormalLift_def,
      cylRadiusVec3_cylToVec3_abs, habs, ↓reduceIte, realToComplexVec_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      cylBasisZVec_apply_zero, cylBasisZVec_apply_one, cylToVec3_apply_zero, cylToVec3_apply_one,
      mul_zero, add_zero, Complex.ofReal_mul, Complex.ofReal_div]; ring

private lemma contDiffAt_cylRadiusVec3 {n : ℕ∞ω} {x : Vec3R} (hx : cylRadiusVec3 x ≠ 0) :
    ContDiffAt ℝ n cylRadiusVec3 x := by
  have hsum : x 0 ^ 2 + x 1 ^ 2 ≠ 0 := fun h0 ↦ hx (by rw [cylRadiusVec3_def, h0, Real.sqrt_zero])
  have hp0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff (n := n)
  have hp1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff (n := n)
  exact (Real.contDiffAt_sqrt hsum).comp x ((hp0.pow 2).add (hp1.pow 2)).contDiffAt

private lemma contDiffAt_meridianCoords {n : ℕ∞ω} {x : Vec3R} (hx : cylRadiusVec3 x ≠ 0) :
    ContDiffAt ℝ n meridianCoords x :=
  (contDiffAt_cylRadiusVec3 hx).prodMk
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).contDiff.contDiffAt

private lemma contDiffAt_unitThetaVec {n : ℕ∞ω} {x : Vec3R} (hx : cylRadiusVec3 x ≠ 0) :
    ContDiffAt ℝ n
      (fun y : Vec3R ↦
        ![-((y 1 / cylRadiusVec3 y : ℝ) : ℂ), ((y 0 / cylRadiusVec3 y : ℝ) : ℂ), 0]) x := by
  have hp0 : ContDiffAt ℝ n (fun y : Vec3R ↦ y 0) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).contDiff.contDiffAt
  have hp1 : ContDiffAt ℝ n (fun y : Vec3R ↦ y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).contDiff.contDiffAt
  have hr : ContDiffAt ℝ n cylRadiusVec3 x := contDiffAt_cylRadiusVec3 hx
  rw [contDiffAt_pi]; intro i; fin_cases i
  · exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x (hp1.div hr hx)).neg
  · exact Complex.ofRealCLM.contDiff.contDiffAt.comp x (hp0.div hr hx)
  · exact contDiffAt_const

/-- Off the rotation axis ($r(x) \ne 0$), `orthoradialLift A` is differentiable at $x$ whenever $A$
is differentiable at `meridianCoords x`. -/
theorem differentiableAt_orthoradialLift {A : ℝ × ℝ → ℂ} {x : Vec3R}
    (hA : DifferentiableAt ℝ A (meridianCoords x)) (hx : cylRadiusVec3 x ≠ 0) :
    DifferentiableAt ℝ (orthoradialLift A) x := by
  have hev : orthoradialLift A =ᶠ[𝓝 x]
      fun y ↦ A (meridianCoords y) •
        ![-((y 1 / cylRadiusVec3 y : ℝ) : ℂ), ((y 0 / cylRadiusVec3 y : ℝ) : ℂ), 0] := by
    filter_upwards [(contDiffAt_cylRadiusVec3 (n := 1) hx).continuousAt.eventually_ne hx] with y hy
    simp [orthoradialLift_def, hy]
  exact ((hA.comp x ((contDiffAt_meridianCoords (n := 1) hx).differentiableAt one_ne_zero)).smul
    ((contDiffAt_unitThetaVec (n := 1) hx).differentiableAt one_ne_zero)).congr_of_eventuallyEq hev

/-- Off the rotation axis ($r(x) \ne 0$), `orthoradialLift A` is $C^n$ at $x$ whenever $A$ is $C^n$
at `meridianCoords x`. -/
theorem contDiffAt_orthoradialLift {n : ℕ∞ω} {A : ℝ × ℝ → ℂ} {x : Vec3R}
    (hA : ContDiffAt ℝ n A (meridianCoords x)) (hx : cylRadiusVec3 x ≠ 0) :
    ContDiffAt ℝ n (orthoradialLift A) x := by
  have hev : orthoradialLift A =ᶠ[𝓝 x]
      fun y ↦ A (meridianCoords y) •
        ![-((y 1 / cylRadiusVec3 y : ℝ) : ℂ), ((y 0 / cylRadiusVec3 y : ℝ) : ℂ), 0] := by
    filter_upwards [(contDiffAt_cylRadiusVec3 (n := 1) hx).continuousAt.eventually_ne hx] with y hy
    simp [orthoradialLift_def, hy]
  exact ((hA.comp x (contDiffAt_meridianCoords hx)).smul
    (contDiffAt_unitThetaVec hx)).congr_of_eventuallyEq hev

/-- Automatic divergence-free property of `orthoradialLift A` at `cylToVec3 r θ z` for $r > 0$. -/
theorem div3DC_orthoradialLift {A : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hA : DifferentiableAt ℝ A (r, z)) :
    div3DC (orthoradialLift A) (cylToVec3 r θ z) = 0 := by
  have hdiff : DifferentiableAt ℝ (orthoradialLift A) (cylToVec3 r θ z) := by
    apply differentiableAt_orthoradialLift
    · rwa [meridianCoords_cylToVec3 hr.le]
    · rw [cylRadiusVec3_cylToVec3 hr.le]; exact hr.ne'
  rw [div3DC_cylToVec3_of_isAxisymmetricField (isAxisymmetricField_orthoradialLift A) hdiff hr.ne']
  simp

/-- Pointwise orthogonality $\mathrm{orthoradialLift}\,A(x) \cdot n_\Sigma(x) = 0$ for every normal
field $n_\Sigma$ with zero orthoradial component. -/
theorem orthoradialLift_dot_normal_eq_zero (A : ℝ × ℝ → ℂ) {nS : Vec3R → Vec3R}
    (hn : ∀ r θ z : ℝ, cylCompTheta (realToComplexVec ∘ nS) r θ z = 0) (x : Vec3R) :
    orthoradialLift A x ⬝ᵥ realToComplexVec (nS x) = 0 := by
  by_cases hr0 : cylRadiusVec3 x = 0
  · simp [orthoradialLift_of_cylRadiusVec3_eq_zero A hr0]
  · have hr : 0 < cylRadiusVec3 x := (cylRadiusVec3_ne_zero_iff x).mp hr0
    obtain ⟨θ, hx⟩ := exists_angle_cylToVec3 x
    rw [hx, orthoradialLift_cylToVec3 A hr θ (x 2), smul_dotProduct, dotProduct_comm]
    have hdot : (realToComplexVec ∘ nS) (cylToVec3 (cylRadiusVec3 x) θ (x 2)) ⬝ᵥ
        realToComplexVec (cylBasisTheta θ) = 0 := by rw [← cylCompTheta_eq_dotProduct, hn]
    simpa using congr_arg (A (cylRadiusVec3 x, x 2) • ·) hdot

/-- Automatic satisfaction of `SatisfiesDielectricGauge` for `orthoradialLift A` on
`axisymmetricDomain Ω₀m` whenever $A$ is differentiable on $\Omega_0^m$ and $n_\Sigma$ has zero
orthoradial component. -/
theorem satisfiesDielectricGauge_orthoradialLift {Ω₀m : Set (ℝ × ℝ)} (μS : Measure Vec3R)
    {nS : Vec3R → Vec3R} {A : ℝ × ℝ → ℂ}
    (hA : ∀ p ∈ Ω₀m, DifferentiableAt ℝ A p)
    (hn : ∀ r θ z : ℝ, cylCompTheta (realToComplexVec ∘ nS) r θ z = 0) :
    SatisfiesDielectricGauge (axisymmetricDomain Ω₀m) μS nS (orthoradialLift A) := by
  rw [satisfiesDielectricGauge_iff]
  refine ⟨?_, by simp [orthoradialLift_dot_normal_eq_zero A hn]⟩
  rintro _ ⟨r, hr, θ, z, hp, rfl⟩; exact div3DC_orthoradialLift hr θ z (hA (r, z) hp)

/-- Radial partial derivative $\partial_r A(r, z)$ of a meridian scalar field. -/
noncomputable def meridianPartialR (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun r ↦ A (r, p.2)) p.1
/-- Axial partial derivative $\partial_z A(r, z)$ of a meridian scalar field. -/
noncomputable def meridianPartialZ (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun z ↦ A (p.1, z)) p.2
lemma meridianPartialR_def (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianPartialR A p = deriv (fun r ↦ A (r, p.2)) p.1 := rfl
lemma meridianPartialZ_def (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianPartialZ A p = deriv (fun z ↦ A (p.1, z)) p.2 := rfl
@[grind =] lemma meridianPartialR_apply (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianPartialR A p = deriv (fun r ↦ A (r, p.2)) p.1 := rfl
@[grind =] lemma meridianPartialZ_apply (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianPartialZ A p = deriv (fun z ↦ A (p.1, z)) p.2 := rfl

/-- Meridian second-order elliptic operator
$\mathrm{D} A(r, z) = \partial_r^2 A + \frac{1}{r}\partial_r A + \partial_z^2 A - \frac{1}{r^2} A$.
-/
noncomputable def meridianOpD (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  deriv (fun r ↦ deriv (fun ρ ↦ A (ρ, p.2)) r) p.1 + (1 / (p.1 : ℂ)) * meridianPartialR A p +
    deriv (fun z ↦ deriv (fun ζ ↦ A (p.1, ζ)) z) p.2 - (1 / (p.1 : ℂ) ^ 2) * A p
lemma meridianOpD_def (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : meridianOpD A p =
    deriv (fun r ↦ deriv (fun ρ ↦ A (ρ, p.2)) r) p.1 + (1 / (p.1 : ℂ)) * meridianPartialR A p +
      deriv (fun z ↦ deriv (fun ζ ↦ A (p.1, ζ)) z) p.2 - (1 / (p.1 : ℂ) ^ 2) * A p := rfl
@[grind =] lemma meridianOpD_apply (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : meridianOpD A p =
    deriv (fun r ↦ deriv (fun ρ ↦ A (ρ, p.2)) r) p.1 + (1 / (p.1 : ℂ)) * meridianPartialR A p +
      deriv (fun z ↦ deriv (fun ζ ↦ A (p.1, ζ)) z) p.2 - (1 / (p.1 : ℂ) ^ 2) * A p := rfl

/-- Meridian interface conormal operator
$\mathrm{B}_{n_r, n_z} A(r, z) = n_r(r, z)\big(\partial_r A + \frac{1}{r} A\big) +
n_z(r, z)\,\partial_z A$. -/
noncomputable def meridianOpB (nr nz : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  (nr p : ℂ) * (meridianPartialR A p + (1 / (p.1 : ℂ)) * A p) + (nz p : ℂ) * meridianPartialZ A p
lemma meridianOpB_def (nr nz : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : meridianOpB nr nz A p =
    (nr p : ℂ) * (meridianPartialR A p + (1 / (p.1 : ℂ)) * A p) +
      (nz p : ℂ) * meridianPartialZ A p := rfl
@[grind =] lemma meridianOpB_apply (nr nz : ℝ × ℝ → ℝ) (A : ℝ × ℝ → ℂ) (p : ℝ × ℝ) :
    meridianOpB nr nz A p =
      (nr p : ℂ) * (meridianPartialR A p + (1 / (p.1 : ℂ)) * A p) +
        (nz p : ℂ) * meridianPartialZ A p := rfl

private lemma hasDerivAt_meridianPartialR_slice {A : ℝ × ℝ → ℂ} {p : ℝ × ℝ}
    (hA : DifferentiableAt ℝ A p) :
    HasDerivAt (fun r ↦ A (r, p.2)) (meridianPartialR A p) p.1 :=
  (hA.comp p.1 (differentiableAt_id.prodMk (differentiableAt_const p.2))).hasDerivAt

private lemma one_div_deriv_mul_radius {A : ℝ × ℝ → ℂ} {r z : ℝ}
    (hA : DifferentiableAt ℝ A (r, z)) (hr : r ≠ 0) :
    (1 / (r : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * A (s, z)) r =
      meridianPartialR A (r, z) + (1 / (r : ℂ)) * A (r, z) := by
  have hd := (hasDerivAt_ofReal_id r).mul (hasDerivAt_meridianPartialR_slice hA)
  change HasDerivAt (fun s : ℝ ↦ (s : ℂ) * A (s, z)) _ r at hd
  rw [hd.deriv]; field_simp [Complex.ofReal_ne_zero.mpr hr]; ring

private lemma deriv_radial_flux_term {A : ℝ × ℝ → ℂ} {r z : ℝ}
    (hA : ContDiffAt ℝ 2 A (r, z)) (hr : r ≠ 0) :
    deriv (fun ρ ↦ meridianPartialR A (ρ, z) + (1 / (ρ : ℂ)) * A (ρ, z)) r =
      deriv (fun ρ ↦ deriv (fun s ↦ A (s, z)) ρ) r +
        (1 / (r : ℂ)) * meridianPartialR A (r, z) - (1 / (r : ℂ) ^ 2) * A (r, z) := by
  have hslice : ContDiffAt ℝ 2 (fun s ↦ A (s, z)) r :=
    hA.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hdf : DifferentiableAt ℝ (deriv (fun s ↦ A (s, z))) r :=
    (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp r
      ((hslice.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
  have hd_inv : HasDerivAt (fun ρ : ℝ ↦ (1 / (ρ : ℂ))) (-((1 : ℂ) / (r : ℂ) ^ 2)) r := by
    convert (hasDerivAt_inv hr).ofReal_comp using 1
    · ext ρ; simp [one_div]
    · push_cast; ring
  have hsum := hdf.hasDerivAt.add
    (hd_inv.mul (hasDerivAt_meridianPartialR_slice (hA.differentiableAt (by norm_num))))
  change HasDerivAt (fun ρ ↦ meridianPartialR A (ρ, z) + (1 / (ρ : ℂ)) * A (ρ, z)) _ r at hsum
  rw [hsum.deriv]; ring

/-- Divergence-form identity for `meridianOpD` off the rotation axis ($r \ne 0$) for $C^2$ fields:
$\mathrm{D} A(r, z) = \partial_r\big(\frac{1}{r}\partial_r(r A)\big) + \partial_z^2 A$. -/
theorem meridianOpD_eq_divergenceForm {A : ℝ × ℝ → ℂ} {r z : ℝ}
    (hA : ContDiffAt ℝ 2 A (r, z)) (hr : r ≠ 0) :
    meridianOpD A (r, z) =
      deriv (fun ρ : ℝ ↦ (1 / (ρ : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * A (s, z)) ρ) r +
        deriv (deriv (fun ζ ↦ A (r, ζ))) z := by
  have hev_eq : (fun ρ : ℝ ↦ (1 / (ρ : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * A (s, z)) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ meridianPartialR A (ρ, z) + (1 / (ρ : ℂ)) * A (ρ, z) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (hA.eventually (by simp : (2 : ℕ∞ω) ≠ ∞)), eventually_ne_nhds hr] with ρ hρ₁ hρ₂
    exact one_div_deriv_mul_radius (hρ₁.differentiableAt (by norm_num)) hρ₂
  rw [hev_eq.deriv_eq, deriv_radial_flux_term hA hr, meridianOpD_def]; ring

private lemma curl3DC_orthoradialLift_of_differentiableAt {A : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r)
    (θ z : ℝ) (hA : DifferentiableAt ℝ A (r, z)) :
    curl3DC (orthoradialLift A) (cylToVec3 r θ z) =
      (-meridianPartialZ A (r, z)) • realToComplexVec (cylBasisR θ) +
        (meridianPartialR A (r, z) + (1 / (r : ℂ)) * A (r, z)) •
          realToComplexVec cylBasisZVec := by
  have hdiff : DifferentiableAt ℝ (orthoradialLift A) (cylToVec3 r θ z) := by
    apply differentiableAt_orthoradialLift
    · rwa [meridianCoords_cylToVec3 hr.le]
    · rw [cylRadiusVec3_cylToVec3 hr.le]; exact hr.ne'
  rw [cylToVec3_field_reconstruction (curl3DC (orthoradialLift A)) r θ z,
    cylCompR_curl3DC hdiff hr.ne', cylCompTheta_curl3DC hdiff,
    cylCompZ_curl3DC_of_isAxisymmetricField (isAxisymmetricField_orthoradialLift A) hdiff hr.ne']
  have hρ_eq : (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta (orthoradialLift A) ρ θ z) =ᶠ[𝓝 r]
      fun ρ : ℝ ↦ (ρ : ℂ) * A (ρ, z) := by
    filter_upwards [lt_mem_nhds hr] with ρ hρ; rw [cylCompTheta_orthoradialLift A hρ θ z]
  rw [show (fun ζ ↦ cylCompTheta (orthoradialLift A) r θ ζ) = fun ζ ↦ A (r, ζ) from
      funext fun ζ ↦ cylCompTheta_orthoradialLift A hr θ ζ,
    hρ_eq.deriv_eq, one_div_deriv_mul_radius hA hr.ne']
  simp [meridianPartialZ_def]

/-- Exact 3D-to-2D curl reduction for a $C^1$ scalar meridian potential ($r > 0$):
$\mathrm{curl}(\mathrm{orthoradialLift}\,A)(r, \theta, z) =
(-\partial_z A)\,e_r(\theta) + \big(\partial_r A + \frac{1}{r} A\big) e_z$. -/
theorem curl3DC_orthoradialLift {A : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hA : ContDiffAt ℝ 1 A (r, z)) :
    curl3DC (orthoradialLift A) (cylToVec3 r θ z) =
      (-meridianPartialZ A (r, z)) • realToComplexVec (cylBasisR θ) +
        (meridianPartialR A (r, z) + (1 / (r : ℂ)) * A (r, z)) •
          realToComplexVec cylBasisZVec :=
  curl3DC_orthoradialLift_of_differentiableAt hr θ z (hA.differentiableAt one_ne_zero)

private lemma differentiableAt_curl3DC {u : Vec3R → Vec3C} {x : Vec3R} (hu : ContDiffAt ℝ 2 u x) :
    DifferentiableAt ℝ (curl3DC u) x := by
  have hcomp : ∀ j : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).contDiff.contDiffAt.comp x hu
  have hd : ∀ i j : Fin 3, DifferentiableAt ℝ (partialDerivC i (fun y ↦ u y j)) x := fun i j ↦
    (ContinuousLinearMap.apply ℝ ℂ (stdBasisR i)).differentiableAt.comp x
      (((hcomp j).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero)
  rw [differentiableAt_pi]; intro i; fin_cases i
  · exact (hd 1 2).sub (hd 2 1)
  · exact (hd 2 0).sub (hd 0 2)
  · exact (hd 0 1).sub (hd 1 0)

/-- Exact 3D-to-2D double-curl reduction for a $C^2$ scalar meridian potential ($r > 0$):
$\mathrm{curl}\,\mathrm{curl}(\mathrm{orthoradialLift}\,A)(r, \theta, z) =
(-\mathrm{D} A(r, z))\, e_\theta(\theta)$. -/
theorem curlCurl3DC_orthoradialLift {A : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hA : ContDiffAt ℝ 2 A (r, z)) :
    curlCurl3DC (orthoradialLift A) (cylToVec3 r θ z) =
      (-meridianOpD A (r, z)) • realToComplexVec (cylBasisTheta θ) := by
  have hcd_lift : ContDiffAt ℝ 2 (orthoradialLift A) (cylToVec3 r θ z) := by
    apply contDiffAt_orthoradialLift
    · rwa [meridianCoords_cylToVec3 hr.le]
    · rw [cylRadiusVec3_cylToVec3 hr.le]; exact hr.ne'
  have hdiff_B := differentiableAt_curl3DC hcd_lift
  have hB_comps : ∀ {ρ : ℝ} (hρ : 0 < ρ) (φ ζ : ℝ) (hA' : DifferentiableAt ℝ A (ρ, ζ)),
      cylCompR (curl3DC (orthoradialLift A)) ρ φ ζ = -meridianPartialZ A (ρ, ζ) ∧
        cylCompTheta (curl3DC (orthoradialLift A)) ρ φ ζ = 0 ∧
        cylCompZ (curl3DC (orthoradialLift A)) ρ φ ζ =
          meridianPartialR A (ρ, ζ) + (1 / (ρ : ℂ)) * A (ρ, ζ) := fun hρ φ ζ hA' ↦ by
    have hc := curl3DC_orthoradialLift_of_differentiableAt hρ φ ζ hA'
    refine ⟨?_, ?_, ?_⟩ <;>
      simp [cylCompR_eq_dotProduct, cylCompTheta_eq_dotProduct, cylCompZ_eq_dotProduct, hc,
        add_dotProduct, smul_dotProduct, realToComplexVec_dotProduct]
  have hArz_diff : DifferentiableAt ℝ A (r, z) := hA.differentiableAt (by norm_num)
  have hev_z : ∀ᶠ ζ in 𝓝 z, DifferentiableAt ℝ A (r, ζ) :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually
      (hA.eventually (by simp : (2 : ℕ∞ω) ≠ ∞))).mono fun _ hq ↦
        hq.differentiableAt (by norm_num)
  have hev_r : ∀ᶠ ρ in 𝓝 r, 0 < ρ ∧ DifferentiableAt ℝ A (ρ, z) := by
    filter_upwards [lt_mem_nhds hr, (continuousAt_id.prodMk continuousAt_const).tendsto.eventually
      (hA.eventually (by simp : (2 : ℕ∞ω) ≠ ∞))] with ρ hρ₁ hρ₂
    exact ⟨hρ₁, hρ₂.differentiableAt (by norm_num)⟩
  have hR : cylCompR (curl3DC (curl3DC (orthoradialLift A))) r θ z = 0 := by
    have hζ0 : (fun ζ ↦ cylCompTheta (curl3DC (orthoradialLift A)) r θ ζ) =ᶠ[𝓝 z]
        fun _ ↦ (0 : ℂ) := hev_z.mono fun ζ hζ ↦ (hB_comps hr θ ζ hζ).2.1
    rw [cylCompR_curl3DC hdiff_B hr.ne', hζ0.deriv_eq,
      show (fun φ ↦ cylCompZ (curl3DC (orthoradialLift A)) r φ z) =
        fun _ ↦ meridianPartialR A (r, z) + (1 / (r : ℂ)) * A (r, z) from
          funext fun φ ↦ (hB_comps hr φ z hArz_diff).2.2]
    simp
  have hZ : cylCompZ (curl3DC (curl3DC (orthoradialLift A))) r θ z = 0 := by
    have hρ : (fun ρ : ℝ ↦ (ρ : ℂ) * cylCompTheta (curl3DC (orthoradialLift A)) ρ θ z) =ᶠ[𝓝 r]
        fun _ ↦ (0 : ℂ) :=
      hev_r.mono fun ρ ⟨hρ₁, hρ₂⟩ ↦ by dsimp only; rw [(hB_comps hρ₁ θ z hρ₂).2.1, mul_zero]
    rw [cylCompZ_curl3DC hdiff_B hr.ne', hρ.deriv_eq,
      show (fun φ ↦ cylCompR (curl3DC (orthoradialLift A)) r φ z) =
        fun _ ↦ -meridianPartialZ A (r, z) from funext fun φ ↦ (hB_comps hr φ z hArz_diff).1]
    simp
  have hT : cylCompTheta (curl3DC (curl3DC (orthoradialLift A))) r θ z = -meridianOpD A (r, z) := by
    have hζ : (fun ζ ↦ cylCompR (curl3DC (orthoradialLift A)) r θ ζ) =ᶠ[𝓝 z]
        -(fun ζ ↦ deriv (fun s ↦ A (r, s)) ζ) := hev_z.mono fun ζ hζ ↦ (hB_comps hr θ ζ hζ).1
    have hρ : (fun ρ ↦ cylCompZ (curl3DC (orthoradialLift A)) ρ θ z) =ᶠ[𝓝 r]
        fun ρ ↦ meridianPartialR A (ρ, z) + (1 / (ρ : ℂ)) * A (ρ, z) :=
      hev_r.mono fun ρ ⟨hρ₁, hρ₂⟩ ↦ (hB_comps hρ₁ θ z hρ₂).2.2
    rw [cylCompTheta_curl3DC hdiff_B, hζ.deriv_eq, deriv.neg, hρ.deriv_eq,
      deriv_radial_flux_term hA hr.ne', meridianOpD_def]; ring
  rw [curlCurl3DC_def, cylToVec3_field_reconstruction (curl3DC (curl3DC (orthoradialLift A))) r θ z,
    hR, hT, hZ]; simp

/-- Orthoradial component of $\mathrm{curl}\,\mathrm{curl}(\mathrm{orthoradialLift}\,A)$ equals
$-\mathrm{D} A(r, z)$ for $C^2$ meridian potentials ($r > 0$). -/
theorem cylCompTheta_curlCurl3DC_orthoradialLift {A : ℝ × ℝ → ℂ} {r : ℝ} (hr : 0 < r) (θ z : ℝ)
    (hA : ContDiffAt ℝ 2 A (r, z)) :
    cylCompTheta (curlCurl3DC (orthoradialLift A)) r θ z = -meridianOpD A (r, z) := by
  rw [cylCompTheta_eq_dotProduct, curlCurl3DC_orthoradialLift hr θ z hA, smul_dotProduct,
    realToComplexVec_dotProduct, cylBasisTheta_dot_self]; simp

/-- Sign discrepancy witness between $(\mathrm{curl}\,\mathrm{curl}\,\mathcal{A})_\theta$ and
$\mathrm{D} A$: for $A(r, z) = r z^2$ ($\mathcal{A}(x) = (-x_1 x_2^2, x_0 x_2^2, 0) \in C^\infty$),
at $(r, \theta, z) = (1, 0, 1)$ one has $(\mathrm{curl}\,\mathrm{curl}\,\mathcal{A})_\theta(1, 0, 1)
= -2$ whereas $\mathrm{D} A(1, 1) = 2 \ne -2$. -/
theorem erratum_orthoradial_curlCurl_sign_counterexample :
    let A : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (p.2 : ℂ) ^ 2
    ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ (orthoradialLift A) ∧ (∀ z : ℝ, A (0, z) = 0) ∧
      cylCompTheta (curlCurl3DC (orthoradialLift A)) 1 0 1 = -2 ∧
      meridianOpD A (1, 1) = 2 ∧
      cylCompTheta (curlCurl3DC (orthoradialLift A)) 1 0 1 ≠ meridianOpD A (1, 1) := by
  dsimp only
  let A : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (p.2 : ℂ) ^ 2
  have hcdA : ∀ n : ℕ∞ω, ContDiff ℝ n A := fun _ ↦
    (Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
      ((Complex.ofRealCLM.contDiff.comp contDiff_snd).pow 2)
  have hlift_eq : orthoradialLift A =
      fun x : Vec3R ↦ ![-(x 1 : ℂ) * (x 2 : ℂ) ^ 2, (x 0 : ℂ) * (x 2 : ℂ) ^ 2, 0] := by
    ext x i; by_cases hr : cylRadiusVec3 x = 0
    · obtain ⟨hx0, hx1⟩ := (cylRadiusVec3_eq_zero_iff x).mp hr
      fin_cases i <;> simp [hr, hx0, hx1]
    · have hrC : (cylRadiusVec3 x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
      fin_cases i <;> simp [orthoradialLift_def, hr, A] <;> field_simp [hrC]
  have hp : ∀ j : Fin 3, ContDiff ℝ ∞ (fun x : Vec3R ↦ (x j : ℂ)) := fun j ↦
    Complex.ofRealCLM.contDiff.comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).contDiff
  have hcdLift : ContDiff ℝ ∞ (orthoradialLift A) := by
    rw [hlift_eq]; exact contDiff_pi.mpr fun i ↦ by
      fin_cases i; exacts [(hp 1).neg.mul ((hp 2).pow 2), (hp 0).mul ((hp 2).pow 2), contDiff_const]
  have hDA : meridianOpD A (1, 1) = 2 := by
    have hdr1 : (fun r : ℝ ↦ deriv (fun ρ : ℝ ↦ A (ρ, 1)) r) = fun _ ↦ (1 : ℂ) := funext fun r ↦ by
      rw [show (fun ρ : ℝ ↦ A (ρ, 1)) = fun ρ : ℝ ↦ (ρ : ℂ) by ext ρ; simp [A],
        (hasDerivAt_ofReal_id r).deriv]
    have hdz1 : (fun z : ℝ ↦ deriv (fun ζ : ℝ ↦ A (1, ζ)) z) = fun z ↦ ((2 * z : ℝ) : ℂ) :=
      funext fun z ↦ by
        rw [show (fun ζ : ℝ ↦ A (1, ζ)) = fun ζ : ℝ ↦ ((ζ ^ 2 : ℝ) : ℂ) by ext ζ; simp [A],
          ((hasDerivAt_pow 2 z).ofReal_comp).deriv]; push_cast; ring
    have hdz2 : deriv (fun z : ℝ ↦ ((2 * z : ℝ) : ℂ)) 1 = 2 := by
      simpa using (((hasDerivAt_id' (1 : ℝ)).const_mul (2 : ℝ)).ofReal_comp).deriv
    rw [meridianOpD_def, meridianPartialR_def, hdr1, deriv_const, congr_fun hdr1 1, hdz1, hdz2]
    simp [A]
  have hcurlT : cylCompTheta (curlCurl3DC (orthoradialLift A)) 1 0 1 = -2 := by
    rw [cylCompTheta_curlCurl3DC_orthoradialLift zero_lt_one 0 1 (hcdA 2).contDiffAt, hDA]
  exact ⟨hcdA ∞, hcdLift, fun z ↦ by simp, hcurlT, hDA, by rw [hcurlT, hDA]; norm_num⟩

/-- Exact 3D-to-2D conormal trace reduction ($r > 0$): for $n = n_r(r, z)\,e_r(\theta) +
n_z(r, z)\,e_z$ and a $C^1$ scalar meridian potential $A$,
$(\mathrm{curl}(\mathrm{orthoradialLift}\,A))(r, \theta, z) \times n =
(\mathrm{B}_{n_r, n_z} A(r, z))\, e_\theta(\theta)$. -/
theorem curl3DC_orthoradialLift_cross_normal (nr nz : ℝ × ℝ → ℝ) {A : ℝ × ℝ → ℂ}
    {r : ℝ} (hr : 0 < r) (θ z : ℝ) (hA : ContDiffAt ℝ 1 A (r, z)) :
    curl3DC (orthoradialLift A) (cylToVec3 r θ z) ⨯₃
        realToComplexVec (nr (r, z) • cylBasisR θ + nz (r, z) • cylBasisZVec) =
      meridianOpB nr nz A (r, z) • realToComplexVec (cylBasisTheta θ) := by
  have hcRZ : realToComplexVec (cylBasisR θ) ⨯₃ realToComplexVec cylBasisZVec =
      -realToComplexVec (cylBasisTheta θ) := by
    rw [← realToComplexVec_crossProduct, cylBasisR_cross_cylBasisZVec, realToComplexVec_neg]
  have hcZR : realToComplexVec cylBasisZVec ⨯₃ realToComplexVec (cylBasisR θ) =
      realToComplexVec (cylBasisTheta θ) := by
    rw [← realToComplexVec_crossProduct, cylBasisZVec_cross_cylBasisR]
  rw [curl3DC_orthoradialLift hr θ z hA, realToComplexVec_add, realToComplexVec_smul,
    realToComplexVec_smul]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, cross_self, smul_zero,
    hcRZ, hcZR, meridianOpB_def]
  ext i; simp; ring

end AxisymmetricOrthoradial

/-! ### Strong Meridian Boundary Value Problems, 3D-to-2D Equivalence, and Witnesses -/

section MeridianBVPs

/-- Strong two-dimensional meridian eddy-current transmission BVP for $(A^+, A^-)$:
$\mathrm{D} A^+ = 0$ in $\Omega_0^m$, $\mathrm{D} A^- - 2 i \delta^{-2} A^- = 0$ in $\Omega_-^m$,
$\mathrm{B}_{n_r, n_z} A^+ = \varepsilon \delta\, \mathrm{B}_{n_r, n_z} A^-$ and $A^+ = A^-$ on
$\Sigma^m$, and $A^+ = g_\theta$ on $\Gamma^m$. -/
def SatisfiesMeridianGlobalBVP (Ω₀m Ωm Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (δ ε : ℝ) (gθ Aplus Aminus : ℝ × ℝ → ℂ) : Prop :=
  (∀ p ∈ Ω₀m, meridianOpD Aplus p = 0) ∧
  (∀ p ∈ Ωm, meridianOpD Aminus p - 2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) * Aminus p = 0) ∧
  (∀ p ∈ Sm, meridianOpB nr nz Aplus p = ((ε * δ : ℝ) : ℂ) * meridianOpB nr nz Aminus p) ∧
  (∀ p ∈ Sm, Aplus p = Aminus p) ∧ (∀ p ∈ Γm, Aplus p = gθ p)
lemma satisfiesMeridianGlobalBVP_def (Ω₀m Ωm Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (δ ε : ℝ) (gθ Aplus Aminus : ℝ × ℝ → ℂ) :
    SatisfiesMeridianGlobalBVP Ω₀m Ωm Sm Γm nr nz δ ε gθ Aplus Aminus ↔
      (∀ p ∈ Ω₀m, meridianOpD Aplus p = 0) ∧
      (∀ p ∈ Ωm, meridianOpD Aminus p - 2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) * Aminus p = 0) ∧
      (∀ p ∈ Sm, meridianOpB nr nz Aplus p = ((ε * δ : ℝ) : ℂ) * meridianOpB nr nz Aminus p) ∧
      (∀ p ∈ Sm, Aplus p = Aminus p) ∧ (∀ p ∈ Γm, Aplus p = gθ p) := Iff.rfl
@[simp, grind =] lemma satisfiesMeridianGlobalBVP_iff {Ω₀m Ωm Sm Γm : Set (ℝ × ℝ)}
    {nr nz : ℝ × ℝ → ℝ} {δ ε : ℝ} {gθ Aplus Aminus : ℝ × ℝ → ℂ} :
    SatisfiesMeridianGlobalBVP Ω₀m Ωm Sm Γm nr nz δ ε gθ Aplus Aminus ↔
      (∀ p ∈ Ω₀m, meridianOpD Aplus p = 0) ∧
      (∀ p ∈ Ωm, meridianOpD Aminus p - 2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) * Aminus p = 0) ∧
      (∀ p ∈ Sm, meridianOpB nr nz Aplus p = ((ε * δ : ℝ) : ℂ) * meridianOpB nr nz Aminus p) ∧
      (∀ p ∈ Sm, Aplus p = Aminus p) ∧ (∀ p ∈ Γm, Aplus p = gθ p) := Iff.rfl

private lemma eq_of_orthoradialLift_cross_angle_zero {nr nz : ℝ × ℝ → ℝ} {A₁ A₂ : ℝ × ℝ → ℂ}
    {r z : ℝ} (hr : 0 < r) (hn : nr (r, z) ≠ 0 ∨ nz (r, z) ≠ 0)
    (heq : orthoradialLift A₁ (cylToVec3 r 0 z) ⨯₃
        realToComplexVec (meridianNormalLift nr nz (cylToVec3 r 0 z)) =
      orthoradialLift A₂ (cylToVec3 r 0 z) ⨯₃
        realToComplexVec (meridianNormalLift nr nz (cylToVec3 r 0 z))) :
    A₁ (r, z) = A₂ (r, z) := by
  rw [orthoradialLift_cylToVec3 A₁ hr, orthoradialLift_cylToVec3 A₂ hr,
    meridianNormalLift_cylToVec3 nr nz hr] at heq
  rcases hn with hnr | hnz
  · have h2 := congr_fun heq 2
    simp only [cross_apply, Pi.smul_apply, Pi.add_apply, realToComplexVec_apply,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, cylBasisTheta_apply_zero,
      cylBasisTheta_apply_one, cylBasisR_apply_zero, cylBasisR_apply_one,
      cylBasisZVec_apply_zero, cylBasisZVec_apply_one, Real.sin_zero, Real.cos_zero,
      smul_eq_mul, neg_zero, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_add,
      Complex.ofReal_mul, mul_zero, mul_one, zero_mul, add_zero, zero_sub] at h2
    have hsub : (A₁ (r, z) - A₂ (r, z)) * (nr (r, z) : ℂ) = 0 := by linear_combination -h2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (Complex.ofReal_ne_zero.mpr hnr))
  · have h0 := congr_fun heq 0
    simp only [cross_apply, Pi.smul_apply, Pi.add_apply, realToComplexVec_apply,
      Matrix.cons_val_zero, cylBasisTheta_apply_one, cylBasisTheta_apply_two,
      cylBasisR_apply_two, cylBasisZVec_apply_one, cylBasisZVec_apply_two, Real.cos_zero,
      smul_eq_mul, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_add,
      Complex.ofReal_mul, mul_zero, mul_one, zero_mul, zero_add, sub_zero] at h0
    have hsub : (A₁ (r, z) - A₂ (r, z)) * (nz (r, z) : ℂ) = 0 := by linear_combination h0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right (Complex.ofReal_ne_zero.mpr hnz))

/-- Forward 3D lift of `SatisfiesMeridianGlobalBVP` to `SatisfiesMagPotBVPPlusNonHomog` and
`SatisfiesDielectricGauge`. -/
theorem satisfiesMagPotBVPPlusNonHomog_of_meridianGlobalBVP
    {Ω₀m Ωm Sm Γm : Set (ℝ × ℝ)} (nrS nzS nrG nzG : ℝ × ℝ → ℝ)
    (μS : Measure Vec3R) (δ ε : ℝ) {gθ Aplus Aminus : ℝ × ℝ → ℂ}
    (hplus_Ω₀ : ∀ p ∈ Ω₀m, ContDiffAt ℝ 2 Aplus p)
    (hminus_Ωm : ∀ p ∈ Ωm, ContDiffAt ℝ 2 Aminus p)
    (hplus_S : ∀ p ∈ Sm, ContDiffAt ℝ 1 Aplus p) (hminus_S : ∀ p ∈ Sm, ContDiffAt ℝ 1 Aminus p)
    (hBVP : SatisfiesMeridianGlobalBVP Ω₀m Ωm Sm Γm nrS nzS δ ε gθ Aplus Aminus) :
    SatisfiesMagPotBVPPlusNonHomog
        (axisymmetricDomain Ω₀m) (axisymmetricDomain Ωm)
        (axisymmetricDomain Sm) (axisymmetricDomain Γm)
        (meridianNormalLift nrS nzS) (meridianNormalLift nrG nzG)
        δ ε (orthoradialLift gθ) (orthoradialLift Aplus) (orthoradialLift Aminus) ∧
      SatisfiesDielectricGauge (axisymmetricDomain Ω₀m) μS
        (meridianNormalLift nrS nzS) (orthoradialLift Aplus) := by
  rcases hBVP with ⟨hD_plus, hD_minus, hB_S, hcont_S, hdir_Γ⟩
  refine ⟨?_, satisfiesDielectricGauge_orthoradialLift μS
    (fun p hp ↦ (hplus_Ω₀ p hp).differentiableAt (by norm_num))
    (cylCompTheta_meridianNormalLift nrS nzS)⟩
  rw [satisfiesMagPotBVPPlusNonHomog_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨r, hr, θ, z, hp, rfl⟩
    rw [curlCurl3DC_orthoradialLift hr θ z (hplus_Ω₀ (r, z) hp), hD_plus (r, z) hp]; simp
  · rintro _ ⟨r, hr, θ, z, hp, rfl⟩
    rw [curlCurl3DC_orthoradialLift hr θ z (hminus_Ωm (r, z) hp),
      orthoradialLift_cylToVec3 Aminus hr θ z, smul_smul, ← add_smul]
    have hsc : -meridianOpD Aminus (r, z) +
        2 * Complex.I * ((δ⁻¹ ^ 2 : ℝ) : ℂ) * Aminus (r, z) = 0 := by
      linear_combination -(hD_minus (r, z) hp)
    rw [hsc, zero_smul]
  · rintro _ ⟨r, hr, θ, z, hp, rfl⟩
    exact div3DC_orthoradialLift hr θ z ((hminus_Ωm (r, z) hp).differentiableAt (by norm_num))
  · rintro _ ⟨r, hr, θ, z, hp, rfl⟩
    rw [orthoradialLift_cylToVec3 Aplus hr, orthoradialLift_cylToVec3 Aminus hr, hcont_S (r, z) hp]
  · rintro _ ⟨r, hr, θ, z, hp, rfl⟩
    rw [meridianNormalLift_cylToVec3 nrS nzS hr,
      curl3DC_orthoradialLift_cross_normal nrS nzS hr θ z (hplus_S (r, z) hp),
      curl3DC_orthoradialLift_cross_normal nrS nzS hr θ z (hminus_S (r, z) hp),
      smul_smul, hB_S (r, z) hp, mul_comm ε δ]
  · intro x _
    exact orthoradialLift_dot_normal_eq_zero Aminus (cylCompTheta_meridianNormalLift nrS nzS) x
  · rintro _ ⟨r, hr, θ, z, hp, rfl⟩
    rw [orthoradialLift_cylToVec3 Aplus hr, orthoradialLift_cylToVec3 gθ hr, hdir_Γ (r, z) hp]

/-- Exact 3D-to-2D equivalence between `SatisfiesMagPotBVPPlusNonHomog` on `orthoradialLift` and
`SatisfiesMeridianGlobalBVP` on off-axis meridian sets $\Omega_0^m, \Omega_-^m, \Sigma^m, \Gamma^m
\subseteq \{(r, z) \mid r > 0\}$ with non-vanishing normals on $\Sigma^m$ and $\Gamma^m$. -/
theorem satisfiesMagPotBVPPlusNonHomog_orthoradialLift_iff
    {Ω₀m Ωm Sm Γm : Set (ℝ × ℝ)} {nrS nzS nrG nzG : ℝ × ℝ → ℝ}
    (δ ε : ℝ) {gθ Aplus Aminus : ℝ × ℝ → ℂ}
    (hΩ₀_pos : Ω₀m ⊆ {p : ℝ × ℝ | 0 < p.1}) (hΩm_pos : Ωm ⊆ {p : ℝ × ℝ | 0 < p.1})
    (hS_pos : Sm ⊆ {p : ℝ × ℝ | 0 < p.1}) (hΓ_pos : Γm ⊆ {p : ℝ × ℝ | 0 < p.1})
    (hplus_Ω₀ : ∀ p ∈ Ω₀m, ContDiffAt ℝ 2 Aplus p) (hminus_Ωm : ∀ p ∈ Ωm, ContDiffAt ℝ 2 Aminus p)
    (hplus_S : ∀ p ∈ Sm, ContDiffAt ℝ 1 Aplus p) (hminus_S : ∀ p ∈ Sm, ContDiffAt ℝ 1 Aminus p)
    (hnS : ∀ p ∈ Sm, nrS p ≠ 0 ∨ nzS p ≠ 0) (hnG : ∀ p ∈ Γm, nrG p ≠ 0 ∨ nzG p ≠ 0) :
    SatisfiesMagPotBVPPlusNonHomog
        (axisymmetricDomain Ω₀m) (axisymmetricDomain Ωm)
        (axisymmetricDomain Sm) (axisymmetricDomain Γm)
        (meridianNormalLift nrS nzS) (meridianNormalLift nrG nzG)
        δ ε (orthoradialLift gθ) (orthoradialLift Aplus) (orthoradialLift Aminus) ↔
      SatisfiesMeridianGlobalBVP Ω₀m Ωm Sm Γm nrS nzS δ ε gθ Aplus Aminus := by
  have heTheta_ne : realToComplexVec (cylBasisTheta 0) ≠ 0 := fun h0 ↦ by
    have h1 := congr_fun h0 1; simp at h1
  refine ⟨fun h3D ↦ ?_, fun h2D ↦
    (satisfiesMagPotBVPPlusNonHomog_of_meridianGlobalBVP nrS nzS nrG nzG 0 δ ε
      hplus_Ω₀ hminus_Ωm hplus_S hminus_S h2D).1⟩
  rw [satisfiesMagPotBVPPlusNonHomog_iff] at h3D
  rcases h3D with ⟨h1, h2, _, h4, h5, _, h7⟩
  rw [satisfiesMeridianGlobalBVP_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨r, z⟩ hp
    have hr : 0 < r := hΩ₀_pos hp
    have heq := h1 _ ⟨r, hr, 0, z, hp, rfl⟩
    rwa [curlCurl3DC_orthoradialLift hr 0 z (hplus_Ω₀ (r, z) hp),
      smul_eq_zero_iff_left heTheta_ne, neg_eq_zero] at heq
  · rintro ⟨r, z⟩ hp
    have hr : 0 < r := hΩm_pos hp
    have heq := h2 _ ⟨r, hr, 0, z, hp, rfl⟩
    rw [curlCurl3DC_orthoradialLift hr 0 z (hminus_Ωm (r, z) hp),
      orthoradialLift_cylToVec3 Aminus hr 0 z, smul_smul, ← add_smul,
      smul_eq_zero_iff_left heTheta_ne] at heq
    linear_combination -heq
  · rintro ⟨r, z⟩ hp
    have hr : 0 < r := hS_pos hp
    have heq := h5 _ ⟨r, hr, 0, z, hp, rfl⟩
    rw [meridianNormalLift_cylToVec3 nrS nzS hr,
      curl3DC_orthoradialLift_cross_normal nrS nzS hr 0 z (hplus_S (r, z) hp),
      curl3DC_orthoradialLift_cross_normal nrS nzS hr 0 z (hminus_S (r, z) hp),
      smul_smul, mul_comm δ ε] at heq
    have hsub : (meridianOpB nrS nzS Aplus (r, z) -
        ((ε * δ : ℝ) : ℂ) * meridianOpB nrS nzS Aminus (r, z)) •
        realToComplexVec (cylBasisTheta 0) = 0 := by rw [sub_smul, heq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero_iff_left heTheta_ne).mp hsub)
  · rintro ⟨r, z⟩ hp
    exact eq_of_orthoradialLift_cross_angle_zero (hS_pos hp) (hnS (r, z) hp)
      (h4 _ ⟨r, hS_pos hp, 0, z, hp, rfl⟩)
  · rintro ⟨r, z⟩ hp
    exact eq_of_orthoradialLift_cross_angle_zero (hΓ_pos hp) (hnG (r, z) hp)
      (h7 _ ⟨r, hΓ_pos hp, 0, z, hp, rfl⟩)

/-- Leading-order exterior dielectric asymptotic BVP for $A_0^+$ in $\Omega_0^m$:
$\mathrm{D} A_0^+ = 0$ in $\Omega_0^m$, $\mathrm{B}_{n_r, n_z} A_0^+ = 0$ on $\Sigma^m$, and
$A_0^+ = g_\theta$ on $\Gamma^m$. -/
def SatisfiesAsymptoticA0BVP (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (gθ A0 : ℝ × ℝ → ℂ) : Prop :=
  (∀ p ∈ Ω₀m, meridianOpD A0 p = 0) ∧ (∀ p ∈ Sm, meridianOpB nr nz A0 p = 0) ∧
    (∀ p ∈ Γm, A0 p = gθ p)
lemma satisfiesAsymptoticA0BVP_def (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (gθ A0 : ℝ × ℝ → ℂ) : SatisfiesAsymptoticA0BVP Ω₀m Sm Γm nr nz gθ A0 ↔
      (∀ p ∈ Ω₀m, meridianOpD A0 p = 0) ∧ (∀ p ∈ Sm, meridianOpB nr nz A0 p = 0) ∧
        (∀ p ∈ Γm, A0 p = gθ p) := Iff.rfl
@[simp, grind =] lemma satisfiesAsymptoticA0BVP_iff {Ω₀m Sm Γm : Set (ℝ × ℝ)}
    {nr nz : ℝ × ℝ → ℝ} {gθ A0 : ℝ × ℝ → ℂ} :
    SatisfiesAsymptoticA0BVP Ω₀m Sm Γm nr nz gθ A0 ↔
      (∀ p ∈ Ω₀m, meridianOpD A0 p = 0) ∧ (∀ p ∈ Sm, meridianOpB nr nz A0 p = 0) ∧
        (∀ p ∈ Γm, A0 p = gθ p) := Iff.rfl

/-- First-order exterior dielectric asymptotic corrector BVP for $A_1^+$ in $\Omega_0^m$:
$\mathrm{D} A_1^+ = 0$ in $\Omega_0^m$, $\mathrm{B}_{n_r, n_z} A_1^+ = -A_0^+$ on $\Sigma^m$, and
$A_1^+ = 0$ on $\Gamma^m$. -/
def SatisfiesAsymptoticA1BVP (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (A0 A1 : ℝ × ℝ → ℂ) : Prop :=
  (∀ p ∈ Ω₀m, meridianOpD A1 p = 0) ∧ (∀ p ∈ Sm, meridianOpB nr nz A1 p = -A0 p) ∧
    (∀ p ∈ Γm, A1 p = 0)
lemma satisfiesAsymptoticA1BVP_def (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (A0 A1 : ℝ × ℝ → ℂ) : SatisfiesAsymptoticA1BVP Ω₀m Sm Γm nr nz A0 A1 ↔
      (∀ p ∈ Ω₀m, meridianOpD A1 p = 0) ∧ (∀ p ∈ Sm, meridianOpB nr nz A1 p = -A0 p) ∧
        (∀ p ∈ Γm, A1 p = 0) := Iff.rfl
@[simp, grind =] lemma satisfiesAsymptoticA1BVP_iff {Ω₀m Sm Γm : Set (ℝ × ℝ)}
    {nr nz : ℝ × ℝ → ℝ} {A0 A1 : ℝ × ℝ → ℂ} :
    SatisfiesAsymptoticA1BVP Ω₀m Sm Γm nr nz A0 A1 ↔
      (∀ p ∈ Ω₀m, meridianOpD A1 p = 0) ∧ (∀ p ∈ Sm, meridianOpB nr nz A1 p = -A0 p) ∧
        (∀ p ∈ Γm, A1 p = 0) := Iff.rfl

/-- Leontovich exterior impedance BVP for $A_1^\varepsilon$ in $\Omega_0^m$:
$\mathrm{D} A_1^\varepsilon = 0$ in $\Omega_0^m$,
$\mathrm{B}_{n_r, n_z} A_1^\varepsilon + \frac{\varepsilon}{\hat{\alpha}} A_1^\varepsilon = 0$ on
$\Sigma^m$, and $A_1^\varepsilon = g_\theta$ on $\Gamma^m$. -/
def SatisfiesImpedanceBVP (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (ε : ℝ) (gθ Aimp : ℝ × ℝ → ℂ) : Prop :=
  (∀ p ∈ Ω₀m, meridianOpD Aimp p = 0) ∧
    (∀ p ∈ Sm, meridianOpB nr nz Aimp p + ((ε : ℂ) / alphaHat) * Aimp p = 0) ∧
    (∀ p ∈ Γm, Aimp p = gθ p)
lemma satisfiesImpedanceBVP_def (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ)
    (ε : ℝ) (gθ Aimp : ℝ × ℝ → ℂ) :
    SatisfiesImpedanceBVP Ω₀m Sm Γm nr nz ε gθ Aimp ↔
      (∀ p ∈ Ω₀m, meridianOpD Aimp p = 0) ∧
        (∀ p ∈ Sm, meridianOpB nr nz Aimp p + ((ε : ℂ) / alphaHat) * Aimp p = 0) ∧
        (∀ p ∈ Γm, Aimp p = gθ p) := Iff.rfl
@[simp, grind =] lemma satisfiesImpedanceBVP_iff {Ω₀m Sm Γm : Set (ℝ × ℝ)}
    {nr nz : ℝ × ℝ → ℝ} {ε : ℝ} {gθ Aimp : ℝ × ℝ → ℂ} :
    SatisfiesImpedanceBVP Ω₀m Sm Γm nr nz ε gθ Aimp ↔
      (∀ p ∈ Ω₀m, meridianOpD Aimp p = 0) ∧
        (∀ p ∈ Sm, meridianOpB nr nz Aimp p + ((ε : ℂ) / alphaHat) * Aimp p = 0) ∧
        (∀ p ∈ Γm, Aimp p = gθ p) := Iff.rfl

private lemma deriv_mul_radial_laurent (c₁ c₂ : ℂ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    deriv (fun s : ℝ ↦ (s : ℂ) * (c₁ * (s : ℂ) + c₂ / (s : ℂ))) ρ = 2 * c₁ * (ρ : ℂ) := by
  have hloc : (fun s : ℝ ↦ (s : ℂ) * (c₁ * (s : ℂ) + c₂ / (s : ℂ))) =ᶠ[𝓝 ρ]
      fun s : ℝ ↦ c₁ * ((s ^ 2 : ℝ) : ℂ) + c₂ := by
    filter_upwards [eventually_ne_nhds hρ] with s hs
    push_cast; field_simp [Complex.ofReal_ne_zero.mpr hs]
  have hd := (((hasDerivAt_pow 2 ρ).ofReal_comp).const_mul c₁).add (hasDerivAt_const ρ c₂)
  change HasDerivAt (fun s : ℝ ↦ c₁ * ((s ^ 2 : ℝ) : ℂ) + c₂) _ ρ at hd
  rw [hloc.deriv_eq, hd.deriv]; push_cast; ring

/-- Every axially invariant combination $A(r, z) = c_1 r + c_2 / r$ lies in the kernel of
`meridianOpD` off the rotation axis ($r \ne 0$). -/
theorem meridianOpD_mul_fst_add_div_fst (c₁ c₂ : ℂ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    meridianOpD (fun q : ℝ × ℝ ↦ c₁ * (q.1 : ℂ) + c₂ / (q.1 : ℂ)) p = 0 := by
  rcases p with ⟨r, z⟩; dsimp only at hp ⊢
  let f : ℝ × ℝ → ℂ := fun q ↦ c₁ * (q.1 : ℂ) + c₂ / (q.1 : ℂ)
  have hcd : ContDiffAt ℝ 2 f (r, z) := by
    have hr_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 : ℂ)) (r, z) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (r, z) contDiff_fst.contDiffAt
    have hinv_cd : ContDiffAt ℝ 2 (fun q : ℝ × ℝ ↦ ((q.1⁻¹ : ℝ) : ℂ)) (r, z) :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp (r, z) (contDiff_fst.contDiffAt.inv hp)
    rw [show f = fun q : ℝ × ℝ ↦ c₁ * (q.1 : ℂ) + c₂ * ((q.1⁻¹ : ℝ) : ℂ) by
      ext q; simp [f, div_eq_mul_inv]]
    exact (contDiffAt_const.mul hr_cd).add (contDiffAt_const.mul hinv_cd)
  rw [meridianOpD_eq_divergenceForm hcd hp]
  have hev2 : (fun ρ : ℝ ↦ (1 / (ρ : ℂ)) * deriv (fun s : ℝ ↦ (s : ℂ) * f (s, z)) ρ) =ᶠ[𝓝 r]
      fun _ : ℝ ↦ 2 * c₁ := by
    filter_upwards [eventually_ne_nhds hp] with ρ hρ
    rw [show (fun s : ℝ ↦ (s : ℂ) * f (s, z)) =
        fun s : ℝ ↦ (s : ℂ) * (c₁ * (s : ℂ) + c₂ / (s : ℂ)) from rfl,
      deriv_mul_radial_laurent c₁ c₂ hρ]
    field_simp [Complex.ofReal_ne_zero.mpr hρ]
  have hz_d : deriv (fun _ : ℝ ↦ c₁ * (r : ℂ) + c₂ / (r : ℂ)) = fun _ : ℝ ↦ 0 :=
    funext fun _ ↦ deriv_const _ _
  rw [hev2.deriv_eq, show (fun ζ : ℝ ↦ f (r, ζ)) = fun _ : ℝ ↦ c₁ * (r : ℂ) + c₂ / (r : ℂ) from rfl,
    hz_d, deriv_const, deriv_const, add_zero]

/-- Conormal evaluation $\mathrm{B}_{n_r, n_z}(c_1 r + c_2 / r) = 2 c_1 n_r(r, z)$ for $r \ne 0$. -/
theorem meridianOpB_mul_fst_add_div_fst (nr nz : ℝ × ℝ → ℝ) (c₁ c₂ : ℂ) {p : ℝ × ℝ}
    (hp : p.1 ≠ 0) :
    meridianOpB nr nz (fun q : ℝ × ℝ ↦ c₁ * (q.1 : ℂ) + c₂ / (q.1 : ℂ)) p =
      2 * c₁ * (nr p : ℂ) := by
  rcases p with ⟨r, z⟩; dsimp only at hp ⊢
  let f : ℝ × ℝ → ℂ := fun q ↦ c₁ * (q.1 : ℂ) + c₂ / (q.1 : ℂ)
  have hf_diff : DifferentiableAt ℝ f (r, z) := by
    have hr_d := Complex.ofRealCLM.differentiableAt.comp (r, z) differentiableAt_fst
    have hinv_d := Complex.ofRealCLM.differentiableAt.comp (r, z) (differentiableAt_fst.inv hp)
    rw [show f = fun q : ℝ × ℝ ↦ c₁ * (q.1 : ℂ) + c₂ * ((q.1⁻¹ : ℝ) : ℂ) by
      ext q; simp [f, div_eq_mul_inv]]
    exact (hr_d.const_mul c₁).add (hinv_d.const_mul c₂)
  rw [meridianOpB_def, ← one_div_deriv_mul_radius hf_diff hp,
    show (fun s : ℝ ↦ (s : ℂ) * f (s, z)) =
      fun s : ℝ ↦ (s : ℂ) * (c₁ * (s : ℂ) + c₂ / (s : ℂ)) from rfl,
    deriv_mul_radial_laurent c₁ c₂ hp,
    show meridianPartialZ f (r, z) = 0 from deriv_const z (c₁ * (r : ℂ) + c₂ / (r : ℂ))]
  field_simp [Complex.ofReal_ne_zero.mpr hp]; ring

/-- Coaxial cylindrical annulus non-vacuity witness on $\Omega_0^m = \{(r, z) \mid 1 < r < 2\}$ for
`SatisfiesAsymptoticA0BVP` and `SatisfiesAsymptoticA1BVP`. -/
theorem exists_satisfiesAsymptoticA0BVP_and_A1BVP_annulus :
    let Ω₀m : Set (ℝ × ℝ) := {p | 1 < p.1 ∧ p.1 < 2}
    let Sm : Set (ℝ × ℝ) := {p | p.1 = 1}
    let Γm : Set (ℝ × ℝ) := {p | p.1 = 2}
    ∃ A0 A1 : ℝ × ℝ → ℂ, A0 ≠ 0 ∧ A1 ≠ 0 ∧
      SatisfiesAsymptoticA0BVP Ω₀m Sm Γm (fun _ ↦ -1) (fun _ ↦ 0) (fun p ↦ 1 / (p.1 : ℂ)) A0 ∧
      SatisfiesAsymptoticA1BVP Ω₀m Sm Γm (fun _ ↦ -1) (fun _ ↦ 0) A0 A1 := by
  dsimp only
  let A0 : ℝ × ℝ → ℂ := fun p ↦ 0 * (p.1 : ℂ) + 1 / (p.1 : ℂ)
  let A1 : ℝ × ℝ → ℂ := fun p ↦ (1 / 2 : ℂ) * (p.1 : ℂ) + (-2 : ℂ) / (p.1 : ℂ)
  refine ⟨A0, A1, fun h0 ↦ ?_, fun h0 ↦ ?_, ?_, ?_⟩
  · have h := congr_fun h0 (1, 0); norm_num [A0] at h
  · have h := congr_fun h0 (1, 0); norm_num [A1] at h
  · refine ⟨fun p hp ↦ meridianOpD_mul_fst_add_div_fst 0 1 (by linarith [hp.1]), fun p hp ↦ ?_,
      fun _ _ ↦ by simp [A0]⟩
    have hp1 : p.1 = 1 := hp
    simpa [A0] using
      meridianOpB_mul_fst_add_div_fst (fun _ ↦ -1) (fun _ ↦ 0) 0 1 (by rw [hp1]; norm_num)
  · refine ⟨fun p hp ↦ meridianOpD_mul_fst_add_div_fst (1 / 2) (-2) (by linarith [hp.1]),
      fun p hp ↦ ?_, fun p hp ↦ by have hp2 : p.1 = 2 := hp; dsimp [A1]; rw [hp2]; norm_num⟩
    have hp1 : p.1 = 1 := hp
    rw [meridianOpB_mul_fst_add_div_fst (fun _ ↦ -1) (fun _ ↦ 0) (1 / 2) (-2)
      (by rw [hp1]; norm_num)]
    dsimp [A0]; rw [hp1]; norm_num

/-- Non-tautology witness for `SatisfiesAsymptoticA0BVP` on a coaxial cylindrical annulus. -/
theorem exists_not_satisfiesAsymptoticA0BVP :
    ∃ (Ω₀m Sm Γm : Set (ℝ × ℝ)) (nr nz : ℝ × ℝ → ℝ) (gθ A0 : ℝ × ℝ → ℂ),
      Ω₀m.Nonempty ∧ ¬ SatisfiesAsymptoticA0BVP Ω₀m Sm Γm nr nz gθ A0 :=
  ⟨{p | 1 < p.1 ∧ p.1 < 2}, {p | p.1 = 1}, {p | p.1 = 2}, fun _ ↦ -1, fun _ ↦ 0, fun _ ↦ 1, 0,
    ⟨(3 / 2, 0), by norm_num⟩, fun h ↦ by have h2 := h.2.2 (2, 0) rfl; simp at h2⟩

end MeridianBVPs

end Papers.arxiv_2302_10457
