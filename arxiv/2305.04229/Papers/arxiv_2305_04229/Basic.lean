module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2305_04229/README.md. -/

public import PaperLib.Analysis.PDE.ConvectiveCurl
public import PaperLib.Dynamics.Kepler.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce
public import TauCeti.Geometry.Symplectic.Hamiltonian.CentralForce.Radial

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Prolegomena and Alternative View on the Kepler Laplace–Runge–Lenz Vector

Formalization of Sections 2–3 of Batic, Nowakowski, and Abdelhaq, *"New vistas on the
Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms: energy and angular
momentum conservation, polar kinematics, orthogonal velocity `rPerp` and
`TauCeti.effectivePotential`, standard Kepler LRL (`TauCeti.rungeLenz`, orbit, eccentricity,
planar bridge to `Dynamics.eccentricityVec`), alternative LRL `altLRL`, radial Laplace
equivalence, `lrlFromDeriv`, and a 3D circular Kepler witness.

Source correspondence (`Marek_main5.tex`): `\label{NL}`, `\label{finale}`. Source discrepancies:
None. -/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Topology
open TauCeti TauCeti.PDE

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: 3D Cross Product and Radial Calculus Helpers -/

private theorem vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption
private theorem accel_eq_of_NL {m f : ℝ} (hm : m ≠ 0) {r'' r : Vec3} {R : ℝ}
    (hNL : m • r'' = (f / R) • r) : r'' = (f / (m * R)) • r := by
  have h := congrArg (m⁻¹ • ·) hNL
  rw [inv_smul_smul₀ hm, smul_smul] at h; rw [h]; congr 1; field_simp [hm]
private theorem hasDerivAt_div_sq (a : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    HasDerivAt (fun s ↦ a / s ^ 2) (-2 * a / ρ ^ 3) ρ :=
  ((((hasDerivAt_pow 2 ρ).inv (pow_ne_zero 2 hρ)).const_mul a).congr_of_eventuallyEq
    (.of_forall fun s ↦ (div_eq_mul_inv a (s ^ 2)).symm)).congr_deriv (by field_simp [hρ]; ring)
private theorem eq_of_hasDerivAt_zero_preconnected {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {I : Set ℝ} (hI : IsPreconnected I)
    (hg : ∀ t ∈ I, HasDerivAt g 0 t) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) : g t = g t₀ :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <| by
    simpa using (Real.convex_iff_isPreconnected.2 hI).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ ↦ 0) (C := 0) (fun s hs ↦ (hg s hs).hasDerivWithinAt)
      (fun _ _ ↦ by simp) ht₀ ht
private theorem eq_one_Ioi {g : ℝ → ℝ} (hg : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt g 0 ρ)
    {ρ : ℝ} (hρ : ρ ∈ Set.Ioi (0 : ℝ)) : g ρ = g 1 :=
  eq_of_hasDerivAt_zero_preconnected isPreconnected_Ioi hg hρ (Set.mem_Ioi.2 zero_lt_one)
/-- Left BAC–CAB identity: `u × (v × w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w`. -/
theorem crossVec3_crossVec3_left (u v w : Vec3) :
    crossVec3 u (crossVec3 v w) = ⟪u, w⟫_ℝ • v - ⟪u, v⟫_ℝ • w := by
  apply vec3_ext <;> simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial] <;> ring
/-- Product rule for the 3D Euclidean cross product along differentiable curves. -/
theorem hasDerivAt_crossVec3 {u v : ℝ → Vec3} {u' v' : Vec3} {t : ℝ}
    (hu : HasDerivAt u u' t) (hv : HasDerivAt v v' t) :
    HasDerivAt (fun s ↦ crossVec3 (u s) (v s)) (crossVec3 u' (v t) + crossVec3 (u t) v') t := by
  have hc : ∀ {w : ℝ → Vec3} {w'}, HasDerivAt w w' t → ∀ i, HasDerivAt (w · i) (w' i) t :=
    fun hw i ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hw
  have hpi : HasDerivAt (fun s ↦ WithLp.ofLp (crossVec3 (u s) (v s)))
      (WithLp.ofLp (crossVec3 u' (v t) + crossVec3 (u t) v')) t := by
    rw [hasDerivAt_pi]; intro i; fin_cases i
    · simpa [crossVec3_apply_zero, add_sub_add_comm] using
        ((hc hu 1).fun_mul (hc hv 2)).fun_sub ((hc hu 2).fun_mul (hc hv 1))
    · simpa [crossVec3_apply_one, add_sub_add_comm] using
        ((hc hu 2).fun_mul (hc hv 0)).fun_sub ((hc hu 0).fun_mul (hc hv 2))
    · simpa [crossVec3_apply_two, add_sub_add_comm] using
        ((hc hu 0).fun_mul (hc hv 1)).fun_sub ((hc hu 1).fun_mul (hc hv 0))
  exact (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.hasFDerivAt
    |>.comp_hasDerivAt t hpi
theorem hasDerivAt_radial_unit {r : ℝ → Vec3} {r' : Vec3} {t : ℝ} (hr : HasDerivAt r r' t)
    (hrt : r t ≠ 0) : HasDerivAt (fun s ↦ ‖r s‖⁻¹ • r s)
      ((1 / ‖r t‖) • r' - (⟪r t, r'⟫_ℝ / ‖r t‖ ^ 3) • r t) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  refine (((Dynamics.hasDerivAt_norm_of_ne_zero hr hrt).inv hn).smul hr).congr_deriv ?_
  rw [Pi.inv_apply, one_div, show -(⟪r t, r'⟫_ℝ / ‖r t‖) / ‖r t‖ ^ 2 =
    -(⟪r t, r'⟫_ℝ / ‖r t‖ ^ 3) by field_simp [hn]]; module

/-! ### Section 2: Energy, Angular Momentum, and Motion in a Plane -/

/-- Specific (mass-rescaled) mechanical energy `‖r'‖² / 2 + V ‖r‖`. -/
noncomputable def specEnergy (V : ℝ → ℝ) (r r' : Vec3) : ℝ := ‖r'‖ ^ 2 / 2 + V ‖r‖
theorem specEnergy_def : specEnergy = fun V r r' ↦ ‖r'‖ ^ 2 / 2 + V ‖r‖ := by rfl
@[simp, grind =] theorem specEnergy_apply (V : ℝ → ℝ) (r r' : Vec3) :
    specEnergy V r r' = ‖r'‖ ^ 2 / 2 + V ‖r‖ := by rfl
/-- Angular momentum vector `r × (m • r')`. -/
noncomputable def angMomVec (m : ℝ) (r r' : Vec3) : Vec3 := crossVec3 r (m • r')
theorem angMomVec_def : angMomVec = fun m r r' ↦ crossVec3 r (m • r') := by rfl
@[simp, grind =] theorem angMomVec_apply (m : ℝ) (r r' : Vec3) :
    angMomVec m r r' = crossVec3 r (m • r') := by rfl
/-- Specific angular momentum vector `r × r'`. -/
noncomputable def specAngMomVec (r r' : Vec3) : Vec3 := crossVec3 r r'
theorem specAngMomVec_def : specAngMomVec = fun r r' ↦ crossVec3 r r' := by rfl
@[simp, grind =] theorem specAngMomVec_apply (r r' : Vec3) :
    specAngMomVec r r' = crossVec3 r r' := by rfl
theorem angMomVec_eq_smul_specAngMomVec (m : ℝ) (r r' : Vec3) :
    angMomVec m r r' = m • specAngMomVec r r' := by
  rw [angMomVec_apply, specAngMomVec_apply, crossVec3_smul_right]
theorem centralForceHamiltonian_momentum_eq {m : ℝ} (hm : m ≠ 0) (U : ℝ → ℝ) (r r' : Vec3) :
    centralForceHamiltonian m U (r, m • r') = m * ‖r'‖ ^ 2 / 2 + U ‖r‖ := by
  rw [centralForceHamiltonian_apply, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; field_simp [hm]
theorem centralForceHamiltonian_div_mass_eq_specEnergy {m : ℝ} (hm : m ≠ 0) (U : ℝ → ℝ)
    (r r' : Vec3) : centralForceHamiltonian m U (r, m • r') / m =
      specEnergy (fun ρ ↦ U ρ / m) r r' := by
  rw [centralForceHamiltonian_momentum_eq hm, specEnergy_apply]; field_simp [hm]
/-- Specific angular momentum is orthogonal to both position `r` and velocity `r'`. -/
theorem inner_specAngMomVec (r r' : Vec3) :
    ⟪specAngMomVec r r', r⟫_ℝ = 0 ∧ ⟪specAngMomVec r r', r'⟫_ℝ = 0 :=
  ⟨by rw [specAngMomVec_apply, real_inner_comm, inner_left_crossVec3],
   by rw [specAngMomVec_apply, real_inner_comm, inner_right_crossVec3]⟩
theorem inner_angMomVec (m : ℝ) (r r' : Vec3) :
    ⟪angMomVec m r r', r⟫_ℝ = 0 ∧ ⟪angMomVec m r r', r'⟫_ℝ = 0 := by
  simp only [angMomVec_eq_smul_specAngMomVec, real_inner_smul_left, inner_specAngMomVec,
    mul_zero, and_self]
/-- Conservation of angular momentum along Newton's central-force law. -/
theorem hasDerivAt_angMomVec_zero {m : ℝ} {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ angMomVec m (r s) (r' s)) 0 t := by
  refine (hasDerivAt_crossVec3 hr (hr'.const_smul m)).congr_deriv ?_
  dsimp only [Pi.smul_apply]; rw [hNL]
  simp only [crossVec3_smul_right, crossVec3_self, smul_zero, add_zero]
theorem hasDerivAt_specAngMomVec_zero {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3}
    {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ specAngMomVec (r s) (r' s)) 0 t :=
  ((hasDerivAt_angMomVec_zero hr hr' hNL).const_smul m⁻¹).congr_of_eventuallyEq (.of_forall
    fun _ ↦ by simp only [Pi.smul_apply, angMomVec_eq_smul_specAngMomVec, inv_smul_smul₀ hm])
    |>.congr_deriv (smul_zero m⁻¹)
theorem angMomVec_eq_const {m : ℝ} {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {I : Set ℝ}
    (hI : IsPreconnected I) (hr : ∀ t ∈ I, HasDerivAt r (r' t) t)
    (hr' : ∀ t ∈ I, HasDerivAt r' (r'' t) t) (hNL : ∀ t ∈ I, m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    angMomVec m (r t) (r' t) = angMomVec m (r t₀) (r' t₀) := eq_of_hasDerivAt_zero_preconnected hI
  (fun s hs ↦ hasDerivAt_angMomVec_zero (hr s hs) (hr' s hs) (hNL s hs)) ht ht₀
theorem specAngMomVec_eq_const {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {I : Set ℝ}
    (hI : IsPreconnected I) (hr : ∀ t ∈ I, HasDerivAt r (r' t) t)
    (hr' : ∀ t ∈ I, HasDerivAt r' (r'' t) t) (hNL : ∀ t ∈ I, m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    specAngMomVec (r t) (r' t) = specAngMomVec (r t₀) (r' t₀) :=
  eq_of_hasDerivAt_zero_preconnected hI
    (fun s hs ↦ hasDerivAt_specAngMomVec_zero hm (hr s hs) (hr' s hs) (hNL s hs)) ht ht₀
/-- Direct 3D conservation of specific mechanical energy along conservative central forces. -/
theorem hasDerivAt_specEnergy_zero {m : ℝ} (hm : m ≠ 0) {f V : ℝ → ℝ} {V' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) (hV : HasDerivAt V V' ‖r t‖)
    (hf : f ‖r t‖ = -m * V') : HasDerivAt (fun s ↦ specEnergy V (r s) (r' s)) 0 t := by
  refine ((hr'.norm_sq).div_const 2 |>.add
    (hV.comp t (Dynamics.hasDerivAt_norm_of_ne_zero hr hrt))).congr_deriv ?_
  rw [accel_eq_of_NL hm hNL, hf, real_inner_smul_right, real_inner_comm (r t) (r' t)]
  field_simp [norm_ne_zero_iff.mpr hrt, hm]; ring
theorem specEnergy_eq_const {m : ℝ} (hm : m ≠ 0) {f V V' : ℝ → ℝ} {r r' r'' : ℝ → Vec3}
    {I : Set ℝ} (hI : IsPreconnected I) (hr : ∀ t ∈ I, HasDerivAt r (r' t) t)
    (hr' : ∀ t ∈ I, HasDerivAt r' (r'' t) t) (hrt : ∀ t ∈ I, r t ≠ 0)
    (hNL : ∀ t ∈ I, m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hV : ∀ t ∈ I, HasDerivAt V (V' ‖r t‖) ‖r t‖) (hf : ∀ t ∈ I, f ‖r t‖ = -m * V' ‖r t‖)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    specEnergy V (r t) (r' t) = specEnergy V (r t₀) (r' t₀) :=
  eq_of_hasDerivAt_zero_preconnected hI (fun s hs ↦ hasDerivAt_specEnergy_zero hm (hr s hs)
    (hr' s hs) (hrt s hs) (hNL s hs) (hV s hs) (hf s hs)) ht ht₀

/-! ### Section 3: Polar Kinematics and Equations of Motion -/

/-- Radial unit vector `cos φ • e₁ + sin φ • e₂` in the plane spanned by `e₁` and `e₂`. -/
noncomputable def rHat (e₁ e₂ : Vec3) (φ : ℝ) : Vec3 := Real.cos φ • e₁ + Real.sin φ • e₂
theorem rHat_def : rHat = fun e₁ e₂ φ ↦ Real.cos φ • e₁ + Real.sin φ • e₂ := by rfl
@[simp, grind =] theorem rHat_apply (e₁ e₂ : Vec3) (φ : ℝ) :
    rHat e₁ e₂ φ = Real.cos φ • e₁ + Real.sin φ • e₂ := by rfl
/-- Angular unit vector `-sin φ • e₁ + cos φ • e₂` in the plane spanned by `e₁` and `e₂`. -/
noncomputable def phiHat (e₁ e₂ : Vec3) (φ : ℝ) : Vec3 := -Real.sin φ • e₁ + Real.cos φ • e₂
theorem phiHat_def : phiHat = fun e₁ e₂ φ ↦ -Real.sin φ • e₁ + Real.cos φ • e₂ := by rfl
@[simp, grind =] theorem phiHat_apply (e₁ e₂ : Vec3) (φ : ℝ) :
    phiHat e₁ e₂ φ = -Real.sin φ • e₁ + Real.cos φ • e₂ := by rfl
private theorem inner_lin2 {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (a b c d : ℝ) :
    ⟪a • e₁ + b • e₂, c • e₁ + d • e₂⟫_ℝ = a * c + b * d := by
  have h21 : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, he₁, he₂, he₁₂, h21]; ring
private theorem norm_lin2 {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {a b : ℝ} (h : a ^ 2 + b ^ 2 = 1) : ‖a • e₁ + b • e₂‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
    inner_lin2 he₁ he₂ he₁₂]; nlinarith
theorem norm_rHat {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (φ : ℝ) : ‖rHat e₁ e₂ φ‖ = 1 := by
  rw [rHat_apply]; exact norm_lin2 he₁ he₂ he₁₂ (Real.cos_sq_add_sin_sq φ)
theorem norm_phiHat {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0)
    (φ : ℝ) : ‖phiHat e₁ e₂ φ‖ = 1 := by
  rw [phiHat_apply]; exact norm_lin2 he₁ he₂ he₁₂ (by linear_combination Real.cos_sq_add_sin_sq φ)
theorem inner_rHat_phiHat {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (φ : ℝ) : ⟪rHat e₁ e₂ φ, phiHat e₁ e₂ φ⟫_ℝ = 0 := by
  rw [rHat_apply, phiHat_apply, inner_lin2 he₁ he₂ he₁₂]; ring
theorem hasDerivAt_rHat (e₁ e₂ : Vec3) {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ rHat e₁ e₂ (φ s)) (φ' • phiHat e₁ e₂ (φ t)) t :=
  ((((Real.hasDerivAt_cos (φ t)).comp t hφ).smul_const e₁).add
    (((Real.hasDerivAt_sin (φ t)).comp t hφ).smul_const e₂)).congr_deriv
      (by rw [phiHat_apply]; module)
theorem hasDerivAt_phiHat (e₁ e₂ : Vec3) {φ : ℝ → ℝ} {φ' t : ℝ} (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ phiHat e₁ e₂ (φ s)) ((-φ') • rHat e₁ e₂ (φ t)) t :=
  (((((Real.hasDerivAt_sin (φ t)).comp t hφ).neg).smul_const e₁).add
    (((Real.hasDerivAt_cos (φ t)).comp t hφ).smul_const e₂)).congr_deriv
      (by rw [rHat_apply]; module)
theorem hasDerivAt_polar_vel (e₁ e₂ : Vec3) {rad φ : ℝ → ℝ} {rad' φ' t : ℝ}
    (hrad : HasDerivAt rad rad' t) (hφ : HasDerivAt φ φ' t) :
    HasDerivAt (fun s ↦ rad s • rHat e₁ e₂ (φ s))
      (rad' • rHat e₁ e₂ (φ t) + (rad t * φ') • phiHat e₁ e₂ (φ t)) t :=
  (hrad.smul (hasDerivAt_rHat e₁ e₂ hφ)).congr_deriv (by rw [smul_smul, add_comm])
theorem hasDerivAt_polar_accel (e₁ e₂ : Vec3) {rad rad' φ φ' : ℝ → ℝ} {rad'' φ'' t : ℝ}
    (hrad : HasDerivAt rad (rad' t) t) (hrad' : HasDerivAt rad' rad'' t)
    (hφ : HasDerivAt φ (φ' t) t) (hφ' : HasDerivAt φ' φ'' t) :
    HasDerivAt (fun s ↦ rad' s • rHat e₁ e₂ (φ s) + (rad s * φ' s) • phiHat e₁ e₂ (φ s))
      ((rad'' - rad t * φ' t ^ 2) • rHat e₁ e₂ (φ t) +
        (rad t * φ'' + 2 * rad' t * φ' t) • phiHat e₁ e₂ (φ t)) t :=
  ((hrad'.smul (hasDerivAt_rHat e₁ e₂ hφ)).add ((hrad.mul hφ').smul
    (hasDerivAt_phiHat e₁ e₂ hφ))).congr_deriv (by simp only [Pi.mul_apply, smul_smul]; module)
/-- Radial and angular polar equations of motion for a central force (`rad > 0`, `m ≠ 0`). -/
theorem polar_eom_of_centralForce {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {rad rad'' φ φ' φ'' : ℝ}
    (hrad : 0 < rad) {rad' : ℝ} (hNL : m • ((rad'' - rad * φ' ^ 2) • rHat e₁ e₂ φ +
        (rad * φ'' + 2 * rad' * φ') • phiHat e₁ e₂ φ) =
      (f ‖rad • rHat e₁ e₂ φ‖ / ‖rad • rHat e₁ e₂ φ‖) • (rad • rHat e₁ e₂ φ)) :
    rad'' - rad * φ' ^ 2 = f rad / m ∧ rad * φ'' + 2 * rad' * φ' = 0 := by
  rw [show ‖rad • rHat e₁ e₂ φ‖ = rad by rw [norm_smul, Real.norm_of_nonneg hrad.le,
    norm_rHat he₁ he₂ he₁₂, mul_one], smul_smul, div_mul_cancel₀ _ hrad.ne'] at hNL
  have hrp := inner_rHat_phiHat he₁ he₂ he₁₂ φ
  have hpr : ⟪phiHat e₁ e₂ φ, rHat e₁ e₂ φ⟫_ℝ = 0 := by rw [real_inner_comm, hrp]
  have hi1 := congrArg (⟪·, rHat e₁ e₂ φ⟫_ℝ) hNL; have hi2 := congrArg (⟪·, phiHat e₁ e₂ φ⟫_ℝ) hNL
  simp only [real_inner_smul_left, inner_add_left, real_inner_self_eq_norm_sq, norm_rHat he₁ he₂
    he₁₂, norm_phiHat he₁ he₂ he₁₂, one_pow, hrp, hpr, mul_zero, add_zero, zero_add,
    mul_one] at hi1 hi2
  exact ⟨(eq_div_iff hm).mpr (by linarith), (mul_eq_zero.mp hi2).resolve_left hm⟩
theorem hasDerivAt_polar_half_norm_sq {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {rad rad' φ φ' : ℝ → ℝ} {rad'' φ'' t : ℝ}
    (hrad : HasDerivAt rad (rad' t) t) (hrad' : HasDerivAt rad' rad'' t)
    (hφ' : HasDerivAt φ' φ'' t) (hang : rad t * φ'' + 2 * rad' t * φ' t = 0) :
    HasDerivAt (fun s ↦ ‖rad' s • rHat e₁ e₂ (φ s) + (rad s * φ' s) •
        phiHat e₁ e₂ (φ s)‖ ^ 2 / 2) (rad' t * rad'' - rad t * rad' t * φ' t ^ 2) t := by
  refine ((((hrad'.pow 2).add ((hrad.mul hφ').pow 2)).div_const 2).congr_of_eventuallyEq
    (.of_forall fun s ↦ ?_)).congr_deriv
      (by simp only [Pi.mul_apply]; linear_combination (rad t * φ' t) * hang)
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, inner_rHat_phiHat he₁ he₂
    he₁₂, norm_smul, norm_smul, norm_rHat he₁ he₂ he₁₂, norm_phiHat he₁ he₂ he₁₂]
  simp [mul_pow, sq_abs]
/-- Energy conservation deduced from the radial and angular polar equations of motion. -/
theorem hasDerivAt_polar_specEnergy_zero {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {V : ℝ → ℝ} {V' : ℝ} {rad rad' φ φ' : ℝ → ℝ} {rad'' φ'' t : ℝ}
    (hrad : HasDerivAt rad (rad' t) t) (hrad' : HasDerivAt rad' rad'' t)
    (hφ' : HasDerivAt φ' φ'' t) (hV : HasDerivAt V V' (rad t))
    (hr_eq : rad'' - rad t * φ' t ^ 2 = -V') (hang : rad t * φ'' + 2 * rad' t * φ' t = 0) :
    HasDerivAt (fun s ↦ ‖rad' s • rHat e₁ e₂ (φ s) +
      (rad s * φ' s) • phiHat e₁ e₂ (φ s)‖ ^ 2 / 2 + V (rad s)) 0 t :=
  ((hasDerivAt_polar_half_norm_sq (φ := φ) he₁ he₂ he₁₂ hrad hrad' hφ' hang).add
    (hV.comp t hrad)).congr_deriv (by linear_combination rad' t * hr_eq)

/-! ### Section 4: Orthogonal Velocity Decomposition and Effective Potential -/

/-- Scalar radial speed `⟪r, r'⟫ / ‖r‖`, agreeing with `TauCeti.radialMomentum`. -/
noncomputable def radialSpeed (r r' : Vec3) : ℝ := ⟪r, r'⟫_ℝ / ‖r‖
theorem radialSpeed_def : radialSpeed = fun r r' ↦ ⟪r, r'⟫_ℝ / ‖r‖ := by rfl
@[simp, grind =] theorem radialSpeed_apply (r r' : Vec3) :
    radialSpeed r r' = ⟪r, r'⟫_ℝ / ‖r‖ := by rfl
theorem radialSpeed_eq_radialMomentum (r r' : Vec3) : radialSpeed r r' = radialMomentum (r, r') :=
  by rw [radialSpeed_apply, radialMomentum_apply]
theorem hasDerivAt_norm_eq_radialSpeed {r : ℝ → Vec3} {r' : Vec3} {t : ℝ}
    (hr : HasDerivAt r r' t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ ‖r s‖) (radialSpeed (r t) r') t :=
  Dynamics.hasDerivAt_norm_of_ne_zero hr hrt
/-- Velocity component orthogonal to position: `r' - (radialSpeed r r' / ‖r‖) • r`. -/
noncomputable def rPerp (r r' : Vec3) : Vec3 := r' - (radialSpeed r r' / ‖r‖) • r
theorem rPerp_def : rPerp = fun r r' ↦ r' - (radialSpeed r r' / ‖r‖) • r := by rfl
@[simp, grind =] theorem rPerp_apply (r r' : Vec3) :
    rPerp r r' = r' - (radialSpeed r r' / ‖r‖) • r := by rfl
theorem inner_self_rPerp (r r' : Vec3) : ⟪r, rPerp r r'⟫_ℝ = 0 := by
  by_cases hr : r = 0; · simp [hr]
  rw [rPerp_apply, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    radialSpeed_apply]; field_simp [norm_ne_zero_iff.mpr hr]; ring
theorem vel_eq_rPerp_add_radial (r r' : Vec3) : r' = rPerp r r' + (radialSpeed r r' / ‖r‖) • r :=
  by rw [rPerp_apply, sub_add_cancel]
theorem norm_sq_vel_eq_rPerp_add_radialSpeed (r r' : Vec3) :
    ‖r'‖ ^ 2 = ‖rPerp r r'‖ ^ 2 + radialSpeed r r' ^ 2 := by
  by_cases hr : r = 0; · simp [hr]
  have hp : ⟪rPerp r r', (radialSpeed r r' / ‖r‖) • r⟫_ℝ = 0 := by
    rw [real_inner_smul_right, real_inner_comm, inner_self_rPerp, mul_zero]
  conv_lhs => rw [vel_eq_rPerp_add_radial r r']
  rw [norm_add_sq_real, hp, mul_zero, add_zero, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  congr 1; field_simp [norm_ne_zero_iff.mpr hr]
theorem angMomVec_eq_smul_cross_rPerp (m : ℝ) (r r' : Vec3) :
    angMomVec m r r' = m • crossVec3 r (rPerp r r') := by
  rw [angMomVec_apply, rPerp_apply, crossVec3_sub_right]
  simp only [crossVec3_smul_right, crossVec3_self, smul_zero, sub_zero]
theorem norm_angMomVec_eq (m : ℝ) (r r' : Vec3) :
    ‖angMomVec m r r'‖ = |m| * ‖r‖ * ‖rPerp r r'‖ := by
  rw [angMomVec_eq_smul_cross_rPerp, norm_smul, Real.norm_eq_abs, mul_assoc]; congr 1
  rw [← sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg r) (norm_nonneg _)), mul_pow]
  have h := norm_crossVec3_sq_add_inner_sq r (rPerp r r')
  rw [inner_self_rPerp, zero_pow two_ne_zero, add_zero] at h; exact h
theorem norm_specAngMomVec_eq (r r' : Vec3) : ‖specAngMomVec r r'‖ = ‖r‖ * ‖rPerp r r'‖ := by
  simpa [angMomVec_eq_smul_specAngMomVec] using norm_angMomVec_eq 1 r r'
theorem norm_rPerp_eq_div {r : Vec3} (hr : r ≠ 0) (r' : Vec3) :
    ‖rPerp r r'‖ = ‖specAngMomVec r r'‖ / ‖r‖ := by
  rw [norm_specAngMomVec_eq, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hr)]
theorem norm_sq_vel_eq_angMom_div_add_radialSpeed {r : Vec3} (hr : r ≠ 0) (r' : Vec3) :
    ‖r'‖ ^ 2 = ‖specAngMomVec r r'‖ ^ 2 / ‖r‖ ^ 2 + radialSpeed r r' ^ 2 := by
  rw [norm_sq_vel_eq_rPerp_add_radialSpeed, norm_rPerp_eq_div hr, div_pow]
/-- Reduced 1D energy form via `TauCeti.effectivePotential` when `r ≠ 0`. -/
theorem specEnergy_eq_effectivePotential {r : Vec3} (hr : r ≠ 0) (V : ℝ → ℝ) (r' : Vec3) :
    specEnergy V r r' =
      radialSpeed r r' ^ 2 / 2 + effectivePotential 1 ‖specAngMomVec r r'‖ V ‖r‖ := by
  rw [specEnergy_apply, effectivePotential_apply, norm_sq_vel_eq_angMom_div_add_radialSpeed hr]
  ring_nf
theorem centralForceHamiltonian_div_mass_eq_effectivePotential {m : ℝ} (hm : m ≠ 0)
    {r : Vec3} (hr : r ≠ 0) (U : ℝ → ℝ) (r' : Vec3) :
    centralForceHamiltonian m U (r, m • r') / m = radialSpeed r r' ^ 2 / 2 +
      effectivePotential 1 ‖specAngMomVec r r'‖ (fun ρ ↦ U ρ / m) ‖r‖ := by
  rw [centralForceHamiltonian_div_mass_eq_specEnergy hm, specEnergy_eq_effectivePotential hr]

/-! ### Section 5: Standard Kepler LRL Vector, Orbit Equation, and Planar Bridge -/

theorem hasDerivAt_cross_momentum_angMomVec {m : ℝ} {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ crossVec3 (m • r' s) (angMomVec m (r s) (r' s)))
      (-(m * ‖r t‖ ^ 2 * f ‖r t‖) •
        ((1 / ‖r t‖) • r' t - (⟪r t, r' t⟫_ℝ / ‖r t‖ ^ 3) • r t)) t := by
  refine (hasDerivAt_crossVec3 (hr'.const_smul m)
    (hasDerivAt_angMomVec_zero hr hr' hNL)).congr_deriv ?_
  rw [crossVec3_zero_right, add_zero, hNL, angMomVec_apply]
  simp only [crossVec3_smul_right, crossVec3_crossVec3_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, smul_sub, smul_smul, neg_smul, neg_mul]
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  rw [show m * (f ‖r t‖ / ‖r t‖ * ‖r t‖ ^ 2) = (m * ‖r t‖ ^ 2 * f ‖r t‖) * (1 / ‖r t‖) by
      field_simp [hn], show m * (f ‖r t‖ / ‖r t‖ * ⟪r t, r' t⟫_ℝ) =
      (m * ‖r t‖ ^ 2 * f ‖r t‖) * (⟪r t, r' t⟫_ℝ / ‖r t‖ ^ 3) by field_simp [hn]]; module
theorem hasDerivAt_cross_momentum_angMomVec_kepler {m k_N : ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (-(k_N * m / ‖r t‖ ^ 2) / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ crossVec3 (m • r' s) (angMomVec m (r s) (r' s)))
      ((k_N * m ^ 2) • ((1 / ‖r t‖) • r' t - (⟪r t, r' t⟫_ℝ / ‖r t‖ ^ 3) • r t)) t :=
  (hasDerivAt_cross_momentum_angMomVec (f := fun ρ ↦ -(k_N * m / ρ ^ 2))
    hr hr' hrt hNL).congr_deriv (by congr 1; field_simp [norm_ne_zero_iff.mpr hrt])
/-- Standard Kepler Laplace–Runge–Lenz vector `(m • r') × L - (k_N * m² / ‖r‖) • r`. -/
noncomputable def keplerLRL (m k_N : ℝ) (r r' : Vec3) : Vec3 :=
  crossVec3 (m • r') (angMomVec m r r') - (k_N * m ^ 2 / ‖r‖) • r
theorem keplerLRL_def : keplerLRL = fun m k_N r r' ↦
    crossVec3 (m • r') (angMomVec m r r') - (k_N * m ^ 2 / ‖r‖) • r := by rfl
@[simp, grind =] theorem keplerLRL_apply (m k_N : ℝ) (r r' : Vec3) : keplerLRL m k_N r r' =
    crossVec3 (m • r') (angMomVec m r r') - (k_N * m ^ 2 / ‖r‖) • r := by rfl
/-- Mass-rescaled Kepler Laplace–Runge–Lenz vector `r' × ℓ - (k_N / ‖r‖) • r`. -/
noncomputable def specKeplerLRL (k_N : ℝ) (r r' : Vec3) : Vec3 :=
  crossVec3 r' (specAngMomVec r r') - (k_N / ‖r‖) • r
theorem specKeplerLRL_def : specKeplerLRL = fun k_N r r' ↦
    crossVec3 r' (specAngMomVec r r') - (k_N / ‖r‖) • r := by rfl
@[simp, grind =] theorem specKeplerLRL_apply (k_N : ℝ) (r r' : Vec3) :
    specKeplerLRL k_N r r' = crossVec3 r' (specAngMomVec r r') - (k_N / ‖r‖) • r := by rfl
theorem keplerLRL_eq_sq_smul_specKeplerLRL (m k_N : ℝ) (r r' : Vec3) :
    keplerLRL m k_N r r' = (m ^ 2) • specKeplerLRL k_N r r' := by
  rw [keplerLRL_apply, specKeplerLRL_apply, angMomVec_eq_smul_specAngMomVec,
    crossVec3_smul_left, crossVec3_smul_right, smul_sub, smul_smul, smul_smul]; congr 2 <;> ring
theorem rungeLenz_eq_keplerLRL (m k_N : ℝ) (r r' : Vec3) :
    rungeLenz m (k_N * m) (r, m • r') = keplerLRL m k_N r r' := by
  rw [rungeLenz_apply, keplerLRL_apply, angMomVec_apply, crossVec3_crossVec3_left,
    real_inner_self_eq_norm_sq, real_inner_comm (m • r') r]; congr 1; congr 1; ring
theorem rungeLenz_one_eq_specKeplerLRL (k_N : ℝ) (r r' : Vec3) : rungeLenz 1 k_N (r, r') =
    specKeplerLRL k_N r r' := by simpa using rungeLenz_eq_keplerLRL 1 k_N r r'
/-- Conservation of `keplerLRL` along Keplerian central-force motion. -/
theorem hasDerivAt_keplerLRL_zero {m k_N t : ℝ} {r r' r'' : ℝ → Vec3}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (-(k_N * m / ‖r t‖ ^ 2) / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ keplerLRL m k_N (r s) (r' s)) 0 t :=
  ((hasDerivAt_cross_momentum_angMomVec_kepler hr hr' hrt hNL).sub
    ((hasDerivAt_radial_unit hr hrt).const_smul (k_N * m ^ 2))).congr_of_eventuallyEq (.of_forall
      fun _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, keplerLRL_apply, smul_smul,
        div_eq_mul_inv]) |>.congr_deriv (sub_self _)
theorem hasDerivAt_specKeplerLRL_zero {m k_N : ℝ} (hm : m ≠ 0) {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (-(k_N * m / ‖r t‖ ^ 2) / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ specKeplerLRL k_N (r s) (r' s)) 0 t :=
  ((hasDerivAt_keplerLRL_zero hr hr' hrt hNL).const_smul (m ^ 2)⁻¹).congr_of_eventuallyEq
    (.of_forall fun _ ↦ by simp only [Pi.smul_apply, keplerLRL_eq_sq_smul_specKeplerLRL,
      inv_smul_smul₀ (pow_ne_zero 2 hm)]) |>.congr_deriv (smul_zero _)
theorem specKeplerLRL_eq_const {m k_N : ℝ} (hm : m ≠ 0) {r r' r'' : ℝ → Vec3} {I : Set ℝ}
    (hI : IsPreconnected I) (hr : ∀ t ∈ I, HasDerivAt r (r' t) t)
    (hr' : ∀ t ∈ I, HasDerivAt r' (r'' t) t) (hrt : ∀ t ∈ I, r t ≠ 0)
    (hNL : ∀ t ∈ I, m • r'' t = (-(k_N * m / ‖r t‖ ^ 2) / ‖r t‖) • r t)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    specKeplerLRL k_N (r t) (r' t) = specKeplerLRL k_N (r t₀) (r' t₀) :=
  eq_of_hasDerivAt_zero_preconnected hI (fun s hs ↦
    hasDerivAt_specKeplerLRL_zero hm (hr s hs) (hr' s hs) (hrt s hs) (hNL s hs)) ht ht₀
theorem inner_specKeplerLRL_specAngMomVec (k_N : ℝ) (r r' : Vec3) :
    ⟪specKeplerLRL k_N r r', specAngMomVec r r'⟫_ℝ = 0 := by
  rw [specKeplerLRL_apply, inner_sub_left, real_inner_smul_left]
  nth_rw 1 [real_inner_comm]; rw [inner_right_crossVec3]
  nth_rw 1 [real_inner_comm]; rw [(inner_specAngMomVec r r').1, mul_zero, sub_self]
/-- Inner product of `specKeplerLRL` with position `r`: `⟪𝒜, r⟫ = ‖ℓ‖² - k_N * ‖r‖`. -/
theorem inner_specKeplerLRL_pos (k_N : ℝ) (r r' : Vec3) :
    ⟪specKeplerLRL k_N r r', r⟫_ℝ = ‖specAngMomVec r r'‖ ^ 2 - k_N * ‖r‖ := by
  rw [← rungeLenz_one_eq_specKeplerLRL, inner_rungeLenz_fst, one_mul, specAngMomVec_apply]
  linarith [norm_crossVec3_sq_add_inner_sq r r']
/-- Kepler conic orbit equation in terms of the angle parameter `φ`. -/
theorem kepler_orbit_inv_radius {k_N φ : ℝ} {r r' : Vec3} (hr : r ≠ 0) (hk : k_N ≠ 0)
    (hℓ : ‖specAngMomVec r r'‖ ≠ 0)
    (hφ : ⟪specKeplerLRL k_N r r', r⟫_ℝ = ‖specKeplerLRL k_N r r'‖ * ‖r‖ * Real.cos φ) :
    1 / ‖r‖ = (k_N / ‖specAngMomVec r r'‖ ^ 2) *
      (1 + (‖specKeplerLRL k_N r r'‖ / k_N) * Real.cos φ) := by
  have hid := (inner_specKeplerLRL_pos k_N r r').symm.trans hφ
  field_simp [norm_ne_zero_iff.mpr hr, hk, hℓ]; linear_combination hid
theorem kepler_orbit_inv_radius_angle {k_N : ℝ} {r r' : Vec3} (hr : r ≠ 0) (hk : k_N ≠ 0)
    (hℓ : ‖specAngMomVec r r'‖ ≠ 0) :
    1 / ‖r‖ = (k_N / ‖specAngMomVec r r'‖ ^ 2) * (1 + (‖specKeplerLRL k_N r r'‖ / k_N) *
      Real.cos (InnerProductGeometry.angle (specKeplerLRL k_N r r') r)) :=
  kepler_orbit_inv_radius hr hk hℓ (by
    rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]; ring)
/-- Magnitude identity for `specKeplerLRL`: `‖𝒜‖² = k_N² + 2 * ℰ * ℓ²`. -/
theorem norm_sq_specKeplerLRL {k_N : ℝ} {r : Vec3} (hr : r ≠ 0) (r' : Vec3) :
    ‖specKeplerLRL k_N r r'‖ ^ 2 =
      k_N ^ 2 + 2 * specEnergy (fun ρ ↦ -k_N / ρ) r r' * ‖specAngMomVec r r'‖ ^ 2 := by
  rw [← rungeLenz_one_eq_specKeplerLRL, norm_rungeLenz_sq one_ne_zero k_N hr]
  dsimp only; simp only [one_mul, mul_one, centralForceHamiltonian_apply, specEnergy_apply,
    specAngMomVec_apply]; rw [show ‖r‖ ^ 2 * ‖r'‖ ^ 2 - ⟪r, r'⟫_ℝ ^ 2 = ‖crossVec3 r r'‖ ^ 2 by
      linarith [norm_crossVec3_sq_add_inner_sq r r']]
theorem eccentricity_sq_specKeplerLRL {k_N : ℝ} (hk : k_N ≠ 0) {r : Vec3} (hr : r ≠ 0)
    (r' : Vec3) : (‖specKeplerLRL k_N r r'‖ / k_N) ^ 2 =
      1 + 2 * specEnergy (fun ρ ↦ -k_N / ρ) r r' * ‖specAngMomVec r r'‖ ^ 2 / k_N ^ 2 := by
  rw [div_pow, norm_sq_specKeplerLRL hr]; field_simp [hk]
theorem kepler_orbit_inv_radius_energy {k_N φ : ℝ} {r r' : Vec3} (hr : r ≠ 0) (hk : 0 < k_N)
    (hℓ : ‖specAngMomVec r r'‖ ≠ 0)
    (hφ : ⟪specKeplerLRL k_N r r', r⟫_ℝ = ‖specKeplerLRL k_N r r'‖ * ‖r‖ * Real.cos φ) :
    1 / ‖r‖ = (k_N / ‖specAngMomVec r r'‖ ^ 2) * (1 + Real.sqrt (1 + 2 *
      specEnergy (fun ρ ↦ -k_N / ρ) r r' * ‖specAngMomVec r r'‖ ^ 2 / k_N ^ 2) * Real.cos φ) := by
  rw [kepler_orbit_inv_radius hr hk.ne' hℓ hφ, ← eccentricity_sq_specKeplerLRL hk.ne' hr,
    Real.sqrt_sq (div_nonneg (norm_nonneg _) hk.le)]
theorem specAngMomVec_planar_bridge (e₁ e₂ : Vec3) (x₀ x₁ v₀ v₁ : ℝ) :
    specAngMomVec (x₀ • e₁ + x₁ • e₂) (v₀ • e₁ + v₁ • e₂) =
      Dynamics.specificAngMom !₂[x₀, x₁] !₂[v₀, v₁] • crossVec3 e₁ e₂ := by
  rw [specAngMomVec_apply, crossVec3_add_left, crossVec3_add_right, crossVec3_add_right]
  simp only [crossVec3_smul_left, crossVec3_smul_right, crossVec3_self, smul_zero, zero_add,
    add_zero, crossVec3_comm e₂ e₁, smul_neg, Dynamics.specificAngMom_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]; module
/-- Planar bridge connecting `specKeplerLRL` in frame `e₁, e₂` to `Dynamics.eccentricityVec`. -/
theorem specKeplerLRL_planar_bridge {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {k_N : ℝ} (hk : k_N ≠ 0) (x₀ x₁ v₀ v₁ : ℝ) :
    let r₂ : EuclideanSpace ℝ (Fin 2) := !₂[x₀, x₁]
    let v₂ : EuclideanSpace ℝ (Fin 2) := !₂[v₀, v₁]
    specKeplerLRL k_N (x₀ • e₁ + x₁ • e₂) (v₀ • e₁ + v₁ • e₂) = k_N •
      (Dynamics.eccentricityVec k_N r₂ v₂ 0 • e₁ +
        Dynamics.eccentricityVec k_N r₂ v₂ 1 • e₂) := by
  intro r₂ v₂
  have hn : ‖x₀ • e₁ + x₁ • e₂‖ = ‖r₂‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, inner_lin2 he₁ he₂ he₁₂]
    simp only [r₂, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hc1 : crossVec3 e₁ (crossVec3 e₁ e₂) = -e₂ := by
    rw [crossVec3_crossVec3_left, he₁₂, real_inner_self_eq_norm_sq, he₁, one_pow]; module
  have hc2 : crossVec3 e₂ (crossVec3 e₁ e₂) = e₁ := by
    rw [crossVec3_crossVec3_left, real_inner_self_eq_norm_sq, he₂, one_pow, real_inner_comm,
      he₁₂]; module
  rw [specKeplerLRL_apply, specAngMomVec_planar_bridge, crossVec3_smul_right, crossVec3_add_left,
    crossVec3_smul_left, crossVec3_smul_left, hc1, hc2, hn, Dynamics.eccentricityVec_def]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, PiLp.neg_apply,
    Dynamics.rot90_apply_zero, Dynamics.rot90_apply_one, r₂, v₂, Matrix.cons_val_zero,
    Matrix.cons_val_one, smul_add, smul_smul, neg_neg]
  set L := Dynamics.specificAngMom !₂[x₀, x₁] !₂[v₀, v₁]; set R := ‖!₂[x₀, x₁]‖
  rw [show k_N * (L / k_N * v₁ - R⁻¹ * x₀) = L * v₁ - k_N / R * x₀ by field_simp [hk],
    show k_N * (L / k_N * (-v₀) - R⁻¹ * x₁) = -(L * v₀) - k_N / R * x₁ by field_simp [hk]]; module

/-! ### Section 6: Alternative View on Kepler LRL and Radial Laplace Equation -/

theorem cross_vel_specAngMomVec_eq_rPerp (r r' : Vec3) : crossVec3 r' (specAngMomVec r r') =
    (‖specAngMomVec r r'‖ ^ 2 / ‖r‖ ^ 2) • r - (‖r‖ * radialSpeed r r') • rPerp r r' := by
  by_cases hr : r = 0; · simp [hr]
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [specAngMomVec_apply, crossVec3_crossVec3_left, real_inner_self_eq_norm_sq, rPerp_apply,
    norm_sq_vel_eq_angMom_div_add_radialSpeed hr, specAngMomVec_apply]
  simp only [radialSpeed_apply, smul_sub, smul_smul, add_smul]
  rw [show ‖r‖ * (⟪r, r'⟫_ℝ / ‖r‖) * (⟪r, r'⟫_ℝ / ‖r‖ / ‖r‖) = (⟪r, r'⟫_ℝ / ‖r‖) ^ 2 by
    field_simp [hn], show ⟪r', r⟫_ℝ = ‖r‖ * (⟪r, r'⟫_ℝ / ‖r‖) by
    rw [real_inner_comm]; field_simp [hn]]; module
/-- Alternative LRL-type vector parameterized by an effective potential `V_eff`. -/
noncomputable def altLRL (V_eff : ℝ → ℝ) (ℓ : ℝ) (r r' : Vec3) : Vec3 :=
  (ℓ ^ 2 / (2 * ‖r‖ ^ 2) + V_eff ‖r‖) • r - (‖r‖ * radialSpeed r r') • rPerp r r'
theorem altLRL_def : altLRL = fun V_eff ℓ r r' ↦
    (ℓ ^ 2 / (2 * ‖r‖ ^ 2) + V_eff ‖r‖) • r - (‖r‖ * radialSpeed r r') • rPerp r r' := by rfl
@[simp, grind =] theorem altLRL_apply (V_eff : ℝ → ℝ) (ℓ : ℝ) (r r' : Vec3) :
    altLRL V_eff ℓ r r' =
      (ℓ ^ 2 / (2 * ‖r‖ ^ 2) + V_eff ‖r‖) • r - (‖r‖ * radialSpeed r r') • rPerp r r' := by rfl
theorem specKeplerLRL_eq_altLRL_kepler (k_N : ℝ) (r r' : Vec3) : specKeplerLRL k_N r r' =
    altLRL (effectivePotential 1 ‖specAngMomVec r r'‖ (fun ρ ↦ -k_N / ρ))
      ‖specAngMomVec r r'‖ r r' := by
  rw [specKeplerLRL_apply, cross_vel_specAngMomVec_eq_rPerp, altLRL_apply,
    effectivePotential_apply]; by_cases hr : r = 0; · simp [hr]
  rw [sub_right_comm, ← sub_smul, show ‖specAngMomVec r r'‖ ^ 2 / ‖r‖ ^ 2 - k_N / ‖r‖ =
    ‖specAngMomVec r r'‖ ^ 2 / (2 * ‖r‖ ^ 2) + (‖specAngMomVec r r'‖ ^ 2 / (2 * 1 * ‖r‖ ^ 2) +
      -k_N / ‖r‖) by field_simp [norm_ne_zero_iff.mpr hr]; ring]
/-- Radial acceleration in central-force motion: `d/dt r_dot = f ‖r‖ / m + ℓ² / ‖r‖³`. -/
theorem hasDerivAt_radialSpeed_of_centralForce {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ radialSpeed (r s) (r' s))
      (f ‖r t‖ / m + ‖specAngMomVec (r t) (r' t)‖ ^ 2 / ‖r t‖ ^ 3) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  refine ((hr.inner ℝ hr').div (hasDerivAt_norm_eq_radialSpeed hr hrt) hn).congr_deriv ?_
  rw [accel_eq_of_NL hm hNL, real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, radialSpeed_apply,
    norm_sq_vel_eq_angMom_div_add_radialSpeed hrt (r' t), radialSpeed_apply]
  field_simp [hn, hm]; ring
theorem hasDerivAt_radialSpeed_eff {m ℓ : ℝ} (hm : m ≠ 0) {f V V_eff : ℝ → ℝ} {V' V_eff' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖) (hV : HasDerivAt V V' ‖r t‖)
    (hf : f ‖r t‖ = -m * V') (hVeff : V_eff = effectivePotential 1 ℓ V)
    (hVeff' : HasDerivAt V_eff V_eff' ‖r t‖) :
    HasDerivAt (fun s ↦ radialSpeed (r s) (r' s)) (-V_eff') t := by
  have hd := hVeff ▸ hasDerivAt_effectivePotential hV (norm_ne_zero_iff.mpr hrt)
  refine (hasDerivAt_radialSpeed_of_centralForce hm hr hr' hrt hNL).congr_deriv ?_
  rw [hf, hVeff'.unique hd, hℓ, one_mul]; field_simp [hm]; ring
theorem hasDerivAt_rPerp {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) :
    HasDerivAt (fun s ↦ rPerp (r s) (r' s)) (-(radialSpeed (r t) (r' t) / ‖r t‖) •
      rPerp (r t) (r' t) - (‖specAngMomVec (r t) (r' t)‖ ^ 2 / ‖r t‖ ^ 4) • r t) t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  refine (hr'.sub (((hasDerivAt_radialSpeed_of_centralForce hm hr hr' hrt hNL).div
    (hasDerivAt_norm_eq_radialSpeed hr hrt) hn).smul hr)).congr_deriv ?_
  dsimp only [Pi.div_apply]; rw [accel_eq_of_NL hm hNL, rPerp_apply]
  set R := ‖r t‖; set rd := radialSpeed (r t) (r' t); set ℓ := ‖specAngMomVec (r t) (r' t)‖
  refine (show _ = (f R / (m * R) - ((f R / m + ℓ ^ 2 / R ^ 3) * R - rd * rd) / R ^ 2) • r t -
    (rd / R) • r' t by module).trans ?_
  rw [show f R / (m * R) - ((f R / m + ℓ ^ 2 / R ^ 3) * R - rd * rd) / R ^ 2 =
    (rd / R) ^ 2 - ℓ ^ 2 / R ^ 4 by field_simp [hn, hm]; ring, sq]; module
private theorem hasDerivAt_radial_perp_combo {m : ℝ} (hm : m ≠ 0) {f c : ℝ → ℝ} {c' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) (hc : HasDerivAt c c' ‖r t‖) :
    let R := ‖r t‖; let rd := radialSpeed (r t) (r' t); let ℓ := ‖specAngMomVec (r t) (r' t)‖
    HasDerivAt (fun s ↦ c ‖r s‖ • r s - (‖r s‖ * radialSpeed (r s) (r' s)) • rPerp (r s) (r' s))
      ((rd * (c' + c R / R + ℓ ^ 2 / R ^ 3)) • r t +
        (c R - R * (f R / m + ℓ ^ 2 / R ^ 3)) • rPerp (r t) (r' t)) t := by
  intro R rd ℓ; have hn : R ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hnorm := hasDerivAt_norm_eq_radialSpeed hr hrt
  refine (((hc.comp t hnorm).smul hr).sub ((hnorm.mul
    (hasDerivAt_radialSpeed_of_centralForce hm hr hr' hrt hNL)).smul
    (hasDerivAt_rPerp hm hr hr' hrt hNL))).congr_deriv ?_
  dsimp only [Pi.mul_apply, Function.comp_apply]
  have hlhs := congrArg (c R • ·) (vel_eq_rPerp_add_radial (r t) (r' t))
  refine (show _ = (c R * (rd / R) + c' * rd + R * rd * (ℓ ^ 2 / R ^ 4)) • r t +
    (c R + R * rd * (rd / R) - (rd * rd + R * (f R / m + ℓ ^ 2 / R ^ 3))) •
      rPerp (r t) (r' t) by rw [hlhs]; module).trans ?_
  rw [show c R * (rd / R) + c' * rd + R * rd * (ℓ ^ 2 / R ^ 4) =
      rd * (c' + c R / R + ℓ ^ 2 / R ^ 3) by field_simp [hn]; ring,
    show c R + R * rd * (rd / R) - (rd * rd + R * (f R / m + ℓ ^ 2 / R ^ 3)) =
      c R - R * (f R / m + ℓ ^ 2 / R ^ 3) by field_simp [hn]; ring]
/-- Time derivative of `altLRL` proportional to `rd • r + ‖r‖ • rPerp`. -/
theorem hasDerivAt_altLRL {m ℓ : ℝ} (hm : m ≠ 0) {f V_eff : ℝ → ℝ} {V_eff' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖) (hVeff : HasDerivAt V_eff V_eff' ‖r t‖)
    (hf : f ‖r t‖ = -m * (V_eff' + ℓ ^ 2 / ‖r t‖ ^ 3)) :
    HasDerivAt (fun s ↦ altLRL V_eff ℓ (r s) (r' s))
      ((V_eff' + V_eff ‖r t‖ / ‖r t‖ + ℓ ^ 2 / (2 * ‖r t‖ ^ 3)) •
        (radialSpeed (r t) (r' t) • r t + ‖r t‖ • rPerp (r t) (r' t))) t := by
  set R := ‖r t‖; set rd := radialSpeed (r t) (r' t); have hn : R ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hc : HasDerivAt (fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) + V_eff ρ) (-ℓ ^ 2 / R ^ 3 + V_eff') R :=
    ((hasDerivAt_div_sq (ℓ ^ 2 / 2) hn).add hVeff).congr_of_eventuallyEq (.of_forall fun ρ ↦ by
      simp only [Pi.add_apply]; ring) |>.congr_deriv (by ring)
  refine ((hasDerivAt_radial_perp_combo hm hr hr' hrt hNL hc).congr_of_eventuallyEq
    (.of_forall fun s ↦ (altLRL_apply V_eff ℓ (r s) (r' s)).symm)).congr_deriv ?_
  rw [← hℓ, hf, show rd * (-ℓ ^ 2 / R ^ 3 + V_eff' + (ℓ ^ 2 / (2 * R ^ 2) + V_eff R) / R +
      ℓ ^ 2 / R ^ 3) = (V_eff' + V_eff R / R + ℓ ^ 2 / (2 * R ^ 3)) * rd by field_simp [hn]; ring,
    show ℓ ^ 2 / (2 * R ^ 2) + V_eff R - R * (-m * (V_eff' + ℓ ^ 2 / R ^ 3) / m +
      ℓ ^ 2 / R ^ 3) = (V_eff' + V_eff R / R + ℓ ^ 2 / (2 * R ^ 3)) * R by
      field_simp [hn, hm]; ring]; module
theorem effectivePotential_eq1_iff {ℓ ρ V' V_eff' : ℝ} {V V_eff : ℝ → ℝ} (hρ : ρ ≠ 0)
    (hV : HasDerivAt V V' ρ) (hVeff : V_eff = effectivePotential 1 ℓ V)
    (hVeff' : HasDerivAt V_eff V_eff' ρ) :
    V_eff' + V_eff ρ / ρ = -(ℓ ^ 2 / (2 * ρ ^ 3)) ↔ V' + V ρ / ρ = 0 := by
  have hd := hVeff ▸ hasDerivAt_effectivePotential hV hρ
  rw [hVeff'.unique hd, hVeff, effectivePotential_apply]
  have hid : V' - ℓ ^ 2 / (1 * ρ ^ 3) + (ℓ ^ 2 / (2 * 1 * ρ ^ 2) + V ρ) / ρ +
      ℓ ^ 2 / (2 * ρ ^ 3) = V' + V ρ / ρ := by field_simp [hρ]; ring
  constructor <;> intro h <;> linarith
/-- General solution on `(0, ∞)` of `V' ρ + V ρ / ρ = 0` is `V ρ = -k / ρ`. -/
theorem firstOrderRadial_eq_iff_neg_div {V V' : ℝ → ℝ}
    (hV : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt V (V' ρ) ρ) :
    (∀ ρ ∈ Set.Ioi (0 : ℝ), V' ρ + V ρ / ρ = 0) ↔
      ∃ k : ℝ, ∀ ρ ∈ Set.Ioi (0 : ℝ), V ρ = -k / ρ := by
  refine ⟨fun heq ↦ ⟨-V 1, fun ρ hρ ↦ ?_⟩, ?_⟩
  · have hc : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ s * V s) 0 ρ := fun ρ hρ ↦
      ((hasDerivAt_id ρ).mul (hV ρ hρ)).congr_deriv (by
        have h := heq ρ hρ; simp only [id_eq]; field_simp [ne_of_gt hρ] at h ⊢; linarith)
    have h := eq_one_Ioi hc hρ; field_simp [ne_of_gt hρ]; linarith
  · rintro ⟨k, hk⟩ ρ hρ
    have hd := (hasDerivAt_kepler_potential k (ne_of_gt hρ)).congr_of_eventuallyEq
      (Filter.Eventually.mono (isOpen_Ioi.mem_nhds hρ) hk)
    rw [(hV ρ hρ).unique hd, hk ρ hρ]; field_simp [ne_of_gt hρ]; ring
theorem radialLaplace_kepler (k c : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    let V : ℝ → ℝ := fun s ↦ -k / s + c; let V' : ℝ → ℝ := fun s ↦ k / s ^ 2
    let V'' : ℝ → ℝ := fun s ↦ -2 * k / s ^ 3
    HasDerivAt V (V' ρ) ρ ∧ HasDerivAt V' (V'' ρ) ρ ∧ V'' ρ + (2 / ρ) * V' ρ = 0 :=
  ⟨by simpa using (hasDerivAt_kepler_potential k hρ).add_const c,
   hasDerivAt_div_sq k hρ, by field_simp [hρ]; ring⟩
/-- General solution on `(0, ∞)` of `V'' + (2 / ρ) * V' = 0` is `V ρ = -k / ρ + c`. -/
theorem radialLaplace_iff_neg_div_add_const {V V' V'' : ℝ → ℝ}
    (hV : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt V (V' ρ) ρ)
    (hV' : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt V' (V'' ρ) ρ) :
    (∀ ρ ∈ Set.Ioi (0 : ℝ), V'' ρ + (2 / ρ) * V' ρ = 0) ↔
      ∃ k c : ℝ, ∀ ρ ∈ Set.Ioi (0 : ℝ), V ρ = -k / ρ + c := by
  refine ⟨fun hlap ↦ ?_, ?_⟩
  · have hc1 : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ s ^ 2 * V' s) 0 ρ := fun ρ hρ ↦
      ((hasDerivAt_pow 2 ρ).mul (hV' ρ hρ)).congr_deriv (by
        have h := hlap ρ hρ; simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
        field_simp [ne_of_gt hρ] at h ⊢; linear_combination ρ * h)
    have hv' : ∀ ρ ∈ Set.Ioi (0 : ℝ), V' ρ = V' 1 / ρ ^ 2 := fun ρ hρ ↦ by
      have h := eq_one_Ioi hc1 hρ; field_simp [ne_of_gt hρ]; linarith
    have hc2 : ∀ ρ ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun s ↦ V s + V' 1 * s⁻¹) 0 ρ := fun ρ hρ ↦
      ((hV ρ hρ).add ((hasDerivAt_inv (ne_of_gt hρ)).const_mul _)).congr_deriv
        (by rw [hv' ρ hρ]; ring)
    refine ⟨V' 1, V 1 + V' 1, fun ρ hρ ↦ ?_⟩
    have h := eq_one_Ioi hc2 hρ; rw [inv_one, mul_one] at h; rw [neg_div]
    linarith [show V' 1 * ρ⁻¹ = V' 1 / ρ by ring]
  · rintro ⟨k, c, hkc⟩ ρ hρ; obtain ⟨hdV, hdV', hlap⟩ := radialLaplace_kepler k c (ne_of_gt hρ)
    have hev : ∀ s ∈ Set.Ioi (0 : ℝ), V =ᶠ[nhds s] fun u ↦ -k / u + c :=
      fun s hs ↦ Filter.Eventually.mono (isOpen_Ioi.mem_nhds hs) hkc
    have hev' : V' =ᶠ[nhds ρ] fun s ↦ k / s ^ 2 := Filter.Eventually.mono
      (isOpen_Ioi.mem_nhds hρ) fun s hs ↦ (hV s hs).unique
        ((radialLaplace_kepler k c (ne_of_gt hs)).1.congr_of_eventuallyEq (hev s hs))
    rw [(hV' ρ hρ).unique (hdV'.congr_of_eventuallyEq hev'),
      (hV ρ hρ).unique (hdV.congr_of_eventuallyEq (hev ρ hρ))]; exact hlap
/-- Derivative-rewritten LRL vector `((ℓ² / ‖r‖²) - ‖r‖ * V' ‖r‖) • r - (‖r‖ * r_dot) • rPerp`. -/
noncomputable def lrlFromDeriv (V' : ℝ → ℝ) (ℓ : ℝ) (r r' : Vec3) : Vec3 :=
  (ℓ ^ 2 / ‖r‖ ^ 2 - ‖r‖ * V' ‖r‖) • r - (‖r‖ * radialSpeed r r') • rPerp r r'
theorem lrlFromDeriv_def : lrlFromDeriv = fun V' ℓ r r' ↦
    (ℓ ^ 2 / ‖r‖ ^ 2 - ‖r‖ * V' ‖r‖) • r - (‖r‖ * radialSpeed r r') • rPerp r r' := by rfl
@[simp, grind =] theorem lrlFromDeriv_apply (V' : ℝ → ℝ) (ℓ : ℝ) (r r' : Vec3) :
    lrlFromDeriv V' ℓ r r' =
      (ℓ ^ 2 / ‖r‖ ^ 2 - ‖r‖ * V' ‖r‖) • r - (‖r‖ * radialSpeed r r') • rPerp r r' := by rfl
theorem lrlFromDeriv_eq_altLRL {V V' : ℝ → ℝ} {ℓ : ℝ} {r r' : Vec3}
    (hr : r ≠ 0) (heq : V' ‖r‖ + V ‖r‖ / ‖r‖ = 0) :
    lrlFromDeriv V' ℓ r r' = altLRL (effectivePotential 1 ℓ V) ℓ r r' := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  rw [lrlFromDeriv_apply, altLRL_apply, effectivePotential_apply]; congr 2
  have hV : V ‖r‖ = -(‖r‖ * V' ‖r‖) := by
    have h := congrArg (‖r‖ * ·) heq; rw [mul_add, mul_div_cancel₀ _ hn, mul_zero] at h; linarith
  rw [hV]; field_simp [hn]; ring
theorem lrlFromDeriv_kepler_eq_specKeplerLRL (k_N : ℝ) (r r' : Vec3) :
    lrlFromDeriv (fun ρ ↦ k_N / ρ ^ 2) ‖specAngMomVec r r'‖ r r' = specKeplerLRL k_N r r' := by
  by_cases hr : r = 0; · simp [hr]
  rw [lrlFromDeriv_apply, specKeplerLRL_apply, cross_vel_specAngMomVec_eq_rPerp,
    show ‖specAngMomVec r r'‖ ^ 2 / ‖r‖ ^ 2 - ‖r‖ * (k_N / ‖r‖ ^ 2) =
      ‖specAngMomVec r r'‖ ^ 2 / ‖r‖ ^ 2 - k_N / ‖r‖ by
      congr 1; field_simp [norm_ne_zero_iff.mpr hr], sub_smul, sub_right_comm]
/-- Time derivative of `lrlFromDeriv` in terms of `V'' + (2 / ‖r‖) * V'`. -/
theorem hasDerivAt_lrlFromDeriv {m ℓ : ℝ} (hm : m ≠ 0) {f V' : ℝ → ℝ} {V'' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖) (hV' : HasDerivAt V' V'' ‖r t‖)
    (hf : f ‖r t‖ = -m * V' ‖r t‖) : HasDerivAt (fun s ↦ lrlFromDeriv V' ℓ (r s) (r' s))
      (-(‖r t‖ * radialSpeed (r t) (r' t) * (V'' + (2 / ‖r t‖) * V' ‖r t‖)) • r t) t := by
  set R := ‖r t‖; set rd := radialSpeed (r t) (r' t); have hn : R ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hc : HasDerivAt (fun ρ ↦ ℓ ^ 2 / ρ ^ 2 - ρ * V' ρ)
      (-2 * ℓ ^ 2 / R ^ 3 - (V' R + R * V'')) R :=
    ((hasDerivAt_div_sq (ℓ ^ 2) hn).sub ((hasDerivAt_id R).mul hV')).congr_deriv (by simp)
  refine ((hasDerivAt_radial_perp_combo hm hr hr' hrt hNL hc).congr_of_eventuallyEq
    (.of_forall fun s ↦ (lrlFromDeriv_apply V' ℓ (r s) (r' s)).symm)).congr_deriv ?_
  rw [← hℓ, hf, show rd * (-2 * ℓ ^ 2 / R ^ 3 - (V' R + R * V'') + (ℓ ^ 2 / R ^ 2 - R * V' R) / R
      + ℓ ^ 2 / R ^ 3) = -(R * rd * (V'' + (2 / R) * V' R)) by field_simp [hn]; ring,
    show ℓ ^ 2 / R ^ 2 - R * V' R - R * (-m * V' R / m + ℓ ^ 2 / R ^ 3) = 0 by
      field_simp [hn, hm]; ring, zero_smul, add_zero]
theorem hasDerivAt_lrlFromDeriv_zero_of_laplace {m ℓ : ℝ} (hm : m ≠ 0) {f V' : ℝ → ℝ} {V'' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖) (hV' : HasDerivAt V' V'' ‖r t‖)
    (hf : f ‖r t‖ = -m * V' ‖r t‖) (hlap : V'' + (2 / ‖r t‖) * V' ‖r t‖ = 0) :
    HasDerivAt (fun s ↦ lrlFromDeriv V' ℓ (r s) (r' s)) 0 t := by
  simpa [hlap] using hasDerivAt_lrlFromDeriv hm hr hr' hrt hNL hℓ hV' hf

/-! ### Section 7: Concrete 3D Circular Kepler Witness -/

/-- Concrete 3D circular Kepler orbit witness (`R > 0`, `k_N > 0`, `m > 0`). -/
theorem circularKepler3D_witness {m R k_N : ℝ} (hm : 0 < m) (hR : 0 < R) (hk : 0 < k_N) :
    let e₁ : Vec3 := EuclideanSpace.single 0 1; let e₂ : Vec3 := EuclideanSpace.single 1 1
    let Ω : ℝ := Real.sqrt (k_N / R ^ 3); let r : ℝ → Vec3 := fun t ↦ R • rHat e₁ e₂ (Ω * t)
    let r' : ℝ → Vec3 := fun t ↦ (R * Ω) • phiHat e₁ e₂ (Ω * t)
    let r'' : ℝ → Vec3 := fun t ↦ (-(R * Ω ^ 2)) • rHat e₁ e₂ (Ω * t)
    ∀ t : ℝ, HasDerivAt r (r' t) t ∧ HasDerivAt r' (r'' t) t ∧ r t ≠ 0 ∧
      m • r'' t = (-(k_N * m / ‖r t‖ ^ 2) / ‖r t‖) • r t ∧
      radialSpeed (r t) (r' t) = 0 ∧ ‖specAngMomVec (r t) (r' t)‖ = R ^ 2 * Ω ∧
      specKeplerLRL k_N (r t) (r' t) = 0 ∧
      lrlFromDeriv (fun ρ ↦ k_N / ρ ^ 2) (R ^ 2 * Ω) (r t) (r' t) = 0 := by
  intro e₁ e₂ Ω r r' r'' t
  obtain ⟨he₁, he₂, he₁₂⟩ : ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 := by
    simp [e₁, e₂, PiLp.inner_apply]
  have hΩ2 : Ω ^ 2 = k_N / R ^ 3 := Real.sq_sqrt (div_pos hk (pow_pos hR 3)).le
  have hn : ‖r t‖ = R := by
    dsimp only [r]; rw [norm_smul, Real.norm_of_nonneg hR.le, norm_rHat he₁ he₂ he₁₂, mul_one]
  have hlin : HasDerivAt (fun s ↦ Ω * s) Ω t := by simpa using (hasDerivAt_id t).const_mul Ω
  have hrad : radialSpeed (r t) (r' t) = 0 := by
    dsimp only [r, r']; rw [radialSpeed_apply, real_inner_smul_left, real_inner_smul_right,
      inner_rHat_phiHat he₁ he₂ he₁₂]; simp
  have hℓ : ‖specAngMomVec (r t) (r' t)‖ = R ^ 2 * Ω := by
    rw [norm_specAngMomVec_eq, hn, rPerp_apply, hrad, zero_div, zero_smul, sub_zero]
    dsimp only [r']; rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hR.le (Real.sqrt_nonneg _)),
      norm_phiHat he₁ he₂ he₁₂, mul_one]; ring
  have hA : specKeplerLRL k_N (r t) (r' t) = 0 := by
    rw [specKeplerLRL_eq_altLRL_kepler, hℓ, altLRL_apply, hrad, hn, effectivePotential_apply,
      mul_zero, zero_smul, sub_zero, show (R ^ 2 * Ω) ^ 2 / (2 * R ^ 2) +
        ((R ^ 2 * Ω) ^ 2 / (2 * 1 * R ^ 2) + -k_N / R) = 0 by
          rw [mul_pow, ← pow_mul, hΩ2]; field_simp [hR.ne']; ring, zero_smul]
  refine ⟨((hasDerivAt_rHat e₁ e₂ hlin).const_smul R).congr_deriv (by dsimp [r']; rw [smul_smul]),
    ((hasDerivAt_phiHat e₁ e₂ hlin).const_smul (R * Ω)).congr_deriv (by
      dsimp [r'']; rw [smul_smul]; congr 1; ring), norm_ne_zero_iff.mp (hn.symm ▸ hR.ne'), by
      dsimp only [r'', r]; rw [hn, smul_smul, smul_smul]; congr 1; rw [hΩ2]
      field_simp [hR.ne', hm.ne'], hrad, hℓ, hA, by
        rw [← hℓ, lrlFromDeriv_kepler_eq_specKeplerLRL, hA]⟩

end

end Papers.arxiv_2305_04229
