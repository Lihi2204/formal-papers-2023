module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Batic, Marek Nowakowski, Aya
   Mohammad Abdelhaq, "New vistas on the Laplace-Runge-Lenz vector", arXiv:2305.04229,
   https://arxiv.org/abs/2305.04229, DOI: https://doi.org/10.1016/j.revip.2023.100084. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Basic
public import PaperLib.Analysis.SpecialFunctions.SineIntegral
public import Papers.arxiv_2305_04229.Basic
public import Papers.arxiv_2305_04229.EllipticIntegrals

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Newtonian Gravity with Friction and Velocity-Dependent LRL Vector

Formalization of Section 4.7 of Batic, Nowakowski, and Abdelhaq, *"New vistas on the
Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms: conservation of the
unit angular momentum direction under `L' + h • L = 0`, damped central dynamics `r'' + f • r' +
g • r = 0` and linear drag exponential decay, the conserved Hamiltonian vector `K` and repaired
friction LRL vector `𝒜 = K × ℓ̂`, angular parametrization `z(φ)` and orbit formula, quadratic
inverse-square drag `f = α / r²`, `g = μ / r³`, exact `Si`/`Ci` evaluation, and finite-angle
crash limit `r(φ) → 0` as `φ → (β / α)⁻`.

Source correspondence (`Marek_main5.tex`): `\label{Mf1}`, `(1817)`, and Fig. 8 (`L1882`).

Source discrepancies formalized here:
- `(1817)`: printed `u × ℓVec` (with `ℓVec = ℓ • ℓ̂`) is not conserved when `ℓ' ≠ 0`; repaired
  `u × ℓ̂` is conserved (`erratum_frictionLRL_paper_not_conserved`).
- `\label{f21}` (`L1865`): printed integrand omits the factor `μ` (`erratum_quadDragZ_missing_mu`).
-/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Topology
open Filter MeasureTheory Set TauCeti.PDE

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

private theorem eq_of_hasDerivAt_zero_preconn {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {g : ℝ → F} {I : Set ℝ} (hI : IsPreconnected I)
    (hg : ∀ t ∈ I, HasDerivAt g 0 t) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) : g t = g t₀ :=
  sub_eq_zero.1 <| norm_le_zero_iff.1 <| by
    simpa using (Real.convex_iff_isPreconnected.2 hI).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := fun _ ↦ 0) (C := 0) (fun s hs ↦ (hg s hs).hasDerivWithinAt)
      (fun _ _ ↦ by simp) ht₀ ht

private theorem vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

private theorem crossVec3_add_left (u v w : Vec3) :
    crossVec3 (u + v) w = crossVec3 u w + crossVec3 v w := by
  apply vec3_ext <;> simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.add_apply] <;> ring

private theorem crossVec3_add_right (u v w : Vec3) :
    crossVec3 u (v + w) = crossVec3 u v + crossVec3 u w := by
  apply vec3_ext <;> simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.add_apply] <;> ring

private theorem crossVec3_smul_left (c : ℝ) (u v : Vec3) :
    crossVec3 (c • u) v = c • crossVec3 u v := by
  apply vec3_ext <;> simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem crossVec3_smul_right (c : ℝ) (u v : Vec3) :
    crossVec3 u (c • v) = c • crossVec3 u v := by
  apply vec3_ext <;> simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem crossVec3_self (u : Vec3) : crossVec3 u u = 0 := by
  apply vec3_ext <;> simp only [crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two,
    PiLp.zero_apply] <;> ring

private theorem inner_crossVec3_right (u v : Vec3) : ⟪crossVec3 u v, v⟫_ℝ = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial,
    crossVec3_apply_zero, crossVec3_apply_one, crossVec3_apply_two]; ring

/-! ### Section 1: Conservation of the Unit Angular Momentum Direction `(1755)-(1771)` -/

/-- Differentiating a unit-norm curve yields orthogonality `⟪u t, u'⟫ = 0`. -/
theorem inner_unit_deriv_eq_zero {u : ℝ → Vec3} {u' : Vec3} {t : ℝ}
    (hu : HasDerivAt u u' t) (hnorm : ∀ s, ‖u s‖ = 1) : ⟪u t, u'⟫_ℝ = 0 := by
  have h1 : HasDerivAt (fun s ↦ ⟪u s, u s⟫_ℝ) (⟪u t, u'⟫_ℝ + ⟪u', u t⟫_ℝ) t :=
    hu.inner ℝ hu
  have h2 : HasDerivAt (fun s ↦ ⟪u s, u s⟫_ℝ) 0 t := by
    have heq : (fun s ↦ ⟪u s, u s⟫_ℝ) = fun _ ↦ (1 : ℝ) := by
      ext s; rw [real_inner_self_eq_norm_sq, hnorm s, one_pow]
    rw [heq]; exact hasDerivAt_const t (1 : ℝ)
  have h3 := h1.unique h2
  rw [real_inner_comm (u t) u'] at h3; linarith

/-- Under the damping law `L' + h • L = 0` with `L t ≠ 0`, the norm satisfies
`‖L‖' = -h * ‖L‖`. -/
theorem hasDerivAt_norm_of_damped {L : ℝ → Vec3} {L' : Vec3} {h t : ℝ}
    (hL : HasDerivAt L L' t) (hLt : L t ≠ 0) (hdamp : L' + h • L t = 0) :
    HasDerivAt (fun s ↦ ‖L s‖) (-h * ‖L t‖) t := by
  have hL' : L' = -h • L t := by
    have := eq_neg_of_add_eq_zero_left hdamp; rw [this, neg_smul]
  have hn : ‖L t‖ ≠ 0 := norm_ne_zero_iff.mpr hLt
  refine (Dynamics.hasDerivAt_norm_of_ne_zero hL hLt).congr_deriv ?_
  rw [hL', real_inner_smul_right, real_inner_self_eq_norm_sq]; field_simp [hn]

/-- Under `L' + h • L = 0` with `L t ≠ 0`, the unit vector `‖L‖⁻¹ • L` has zero derivative. -/
theorem hasDerivAt_unit_of_damped {L : ℝ → Vec3} {L' : Vec3} {h t : ℝ}
    (hL : HasDerivAt L L' t) (hLt : L t ≠ 0) (hdamp : L' + h • L t = 0) :
    HasDerivAt (fun s ↦ ‖L s‖⁻¹ • L s) 0 t := by
  have hL' : L' = -h • L t := by
    have := eq_neg_of_add_eq_zero_left hdamp; rw [this, neg_smul]
  have hn : ‖L t‖ ≠ 0 := norm_ne_zero_iff.mpr hLt
  refine (hasDerivAt_radial_unit hL hLt).congr_deriv ?_
  rw [hL', real_inner_smul_right, real_inner_self_eq_norm_sq, smul_smul,
    show 1 / ‖L t‖ * -h = -(h / ‖L t‖) by ring,
    show -h * ‖L t‖ ^ 2 / ‖L t‖ ^ 3 = -(h / ‖L t‖) by field_simp [hn]]
  exact sub_self _

/-- Constancy of the unit vector `‖L‖⁻¹ • L` on a preconnected interval under `L' + h • L = 0`. -/
theorem unit_eq_const_of_damped {L L' : ℝ → Vec3} {h : ℝ → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I) (hL : ∀ s ∈ I, HasDerivAt L (L' s) s)
    (hL0 : ∀ s ∈ I, L s ≠ 0) (hdamp : ∀ s ∈ I, L' s + h s • L s = 0)
    {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    ‖L t‖⁻¹ • L t = ‖L t₀‖⁻¹ • L t₀ :=
  eq_of_hasDerivAt_zero_preconn hI
    (fun s hs ↦ hasDerivAt_unit_of_damped (hL s hs) (hL0 s hs) (hdamp s hs)) ht ht₀

/-! ### Section 2: Damped Central Equation and Linear Drag `(1777)-(1802)` -/

/-- Along any solution of `r'' + f • r' + g • r = 0`, the specific angular momentum
`ℓVec = r × r'` obeys `ℓVec' + f • ℓVec = 0`, its norm obeys `‖ℓVec‖' = -f * ‖ℓVec‖`, and its
unit direction has zero derivative. -/
theorem hasDerivAt_specAngMomVec_damped {f g : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hode : r'' t + f t • r' t + g t • r t = 0) :
    HasDerivAt (fun s ↦ specAngMomVec (r s) (r' s))
      (-(f t) • specAngMomVec (r t) (r' t)) t := by
  have hr'' : r'' t = -(f t) • r' t + -(g t) • r t := by
    have h1 := eq_neg_of_add_eq_zero_left hode
    have h2 := eq_sub_of_add_eq h1
    rw [h2, sub_eq_add_neg, neg_smul, neg_smul, add_comm]
  have hd : HasDerivAt (fun s ↦ specAngMomVec (r s) (r' s))
      (crossVec3 (r' t) (r' t) + crossVec3 (r t) (r'' t)) t := by
    simpa only [specAngMomVec_apply] using hasDerivAt_crossVec3 hr hr'
  refine hd.congr_deriv ?_
  rw [crossVec3_self, zero_add, hr'', crossVec3_add_right, crossVec3_smul_right,
    crossVec3_smul_right, crossVec3_self, smul_zero, add_zero, specAngMomVec_apply]

/-- Unit specific angular momentum direction conservation for `r'' + f • r' + g • r = 0`. -/
theorem hasDerivAt_specAngMomUnit_damped {f g : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hode : r'' t + f t • r' t + g t • r t = 0) (hℓ : specAngMomVec (r t) (r' t) ≠ 0) :
    HasDerivAt (fun s ↦ ‖specAngMomVec (r s) (r' s)‖⁻¹ • specAngMomVec (r s) (r' s)) 0 t ∧
    HasDerivAt (fun s ↦ ‖specAngMomVec (r s) (r' s)‖)
      (-(f t) * ‖specAngMomVec (r t) (r' t)‖) t := by
  have hd := hasDerivAt_specAngMomVec_damped hr hr' hode
  have hdamp : -(f t) • specAngMomVec (r t) (r' t) + f t • specAngMomVec (r t) (r' t) = 0 := by
    rw [neg_smul, neg_add_cancel]
  exact ⟨hasDerivAt_unit_of_damped hd hℓ hdamp, hasDerivAt_norm_of_damped hd hℓ hdamp⟩

/-- Polar equations of motion `(1795)-(1796)` for central force plus linear drag
`m • r'' = (k(r)/r) • r - λ • r'`. -/
theorem polar_eom_linearDrag {e₁ e₂ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {m lam rad rad' rad'' φ φ' φ'' : ℝ} {k : ℝ → ℝ}
    (hrad : 0 < rad)
    (hNL : m • ((rad'' - rad * φ' ^ 2) • rHat e₁ e₂ φ +
        (rad * φ'' + 2 * rad' * φ') • phiHat e₁ e₂ φ) =
      (k rad / rad) • (rad • rHat e₁ e₂ φ) -
        lam • (rad' • rHat e₁ e₂ φ + (rad * φ') • phiHat e₁ e₂ φ)) :
    m * (rad'' - rad * φ' ^ 2) = k rad - lam * rad' ∧
    m * (2 * rad' * φ' + rad * φ'') = -lam * rad * φ' := by
  have hrp := inner_rHat_phiHat he₁ he₂ he₁₂ φ
  have hpr : ⟪phiHat e₁ e₂ φ, rHat e₁ e₂ φ⟫_ℝ = 0 := by rw [real_inner_comm, hrp]
  have hi1 := congrArg (⟪·, rHat e₁ e₂ φ⟫_ℝ) hNL
  have hi2 := congrArg (⟪·, phiHat e₁ e₂ φ⟫_ℝ) hNL
  simp only [inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    norm_rHat he₁ he₂ he₁₂, norm_phiHat he₁ he₂ he₁₂, one_pow, hrp, hpr, mul_zero, add_zero,
    zero_add, mul_one] at hi1 hi2
  rw [div_mul_cancel₀ _ hrad.ne'] at hi1
  exact ⟨by linarith, by linarith⟩

/-- Angular momentum ODE `L' = -(λ / m) * L` `(1800)` from the polar azimuthal equation. -/
theorem hasDerivAt_angMom_linearDrag {m lam : ℝ} (hm : m ≠ 0) {rad rad' φ' : ℝ → ℝ} {φ'' t : ℝ}
    (hrad : HasDerivAt rad (rad' t) t) (hφ' : HasDerivAt φ' φ'' t)
    (haz : m * (2 * rad' t * φ' t + rad t * φ'') = -lam * rad t * φ' t) :
    HasDerivAt (fun s ↦ m * rad s ^ 2 * φ' s) (-(lam / m) * (m * rad t ^ 2 * φ' t)) t := by
  have hd : HasDerivAt (fun s ↦ m * rad s ^ 2 * φ' s)
      (m * (2 * rad t * rad' t) * φ' t + m * rad t ^ 2 * φ'') t := by
    refine (((hrad.fun_pow 2).const_mul m).fun_mul hφ').congr_deriv ?_; ring
  refine hd.congr_deriv ?_
  have h2 : m * (2 * rad t * rad' t) * φ' t + m * rad t ^ 2 * φ'' =
      rad t * (m * (2 * rad' t * φ' t + rad t * φ'')) := by ring
  rw [h2, haz]; field_simp [hm]

/-- Exponential decay `L(t) = L(t₀) * exp(-(λ/m)(t - t₀))` `(L1802)` for linear drag. -/
theorem angMom_linearDrag_exp {m lam : ℝ} {L : ℝ → ℝ} {I : Set ℝ} (hI : IsPreconnected I)
    (hL : ∀ s ∈ I, HasDerivAt L (-(lam / m) * L s) s) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    L t = L t₀ * Real.exp (-(lam / m) * (t - t₀)) := by
  have hconst : ∀ s ∈ I, HasDerivAt (fun u ↦ L u * Real.exp ((lam / m) * (u - t₀))) 0 s := by
    intro s hs
    have hexp : HasDerivAt (fun u ↦ Real.exp ((lam / m) * (u - t₀)))
        (Real.exp ((lam / m) * (s - t₀)) * (lam / m)) s := by
      have hlin : HasDerivAt (fun u ↦ (lam / m) * (u - t₀)) (lam / m) s := by
        simpa using ((hasDerivAt_id s).sub_const t₀).const_mul (lam / m)
      exact hlin.exp
    refine ((hL s hs).mul hexp).congr_deriv ?_; ring
  have heq := eq_of_hasDerivAt_zero_preconn hI hconst ht ht₀
  simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at heq
  calc L t = L t * Real.exp ((lam / m) * (t - t₀)) * Real.exp (-(lam / m) * (t - t₀)) := by
        rw [mul_assoc, ← Real.exp_add]; ring_nf; rw [Real.exp_zero, mul_one]
    _ = L t₀ * Real.exp (-(lam / m) * (t - t₀)) := by rw [heq]

/-! ### Section 3: Hamiltonian Vector `K`, Repaired LRL Vector `𝒜`, and Erratum `(1817)` -/

/-- Hamiltonian vector `K = ℓ⁻¹ • r' + u` for a damped central system. -/
noncomputable def frictionHamiltonianVec (r' : Vec3) (ℓ : ℝ) (u : Vec3) : Vec3 :=
  ℓ⁻¹ • r' + u
theorem frictionHamiltonianVec_def :
    frictionHamiltonianVec = fun r' ℓ u ↦ ℓ⁻¹ • r' + u := by rfl
@[simp, grind =] theorem frictionHamiltonianVec_apply (r' : Vec3) (ℓ : ℝ) (u : Vec3) :
    frictionHamiltonianVec r' ℓ u = ℓ⁻¹ • r' + u := by rfl

/-- Repaired friction Laplace–Runge–Lenz vector `𝒜 = K × ℓ̂ = (ℓ⁻¹ • r' + u) × ℓ̂`. -/
noncomputable def frictionLRL (r' : Vec3) (ℓ : ℝ) (u ℓHat : Vec3) : Vec3 :=
  crossVec3 (frictionHamiltonianVec r' ℓ u) ℓHat
theorem frictionLRL_def :
    frictionLRL = fun r' ℓ u ℓHat ↦ crossVec3 (frictionHamiltonianVec r' ℓ u) ℓHat := by rfl
@[simp, grind =] theorem frictionLRL_apply (r' : Vec3) (ℓ : ℝ) (u ℓHat : Vec3) :
    frictionLRL r' ℓ u ℓHat = crossVec3 (frictionHamiltonianVec r' ℓ u) ℓHat := by rfl

/-- Printed formula `(1817)` with `u × (ℓ • ℓ̂)` instead of `u × ℓ̂`. -/
noncomputable def frictionLRL_paper (r' : Vec3) (ℓ : ℝ) (u ℓHat : Vec3) : Vec3 :=
  ℓ⁻¹ • crossVec3 r' ℓHat + crossVec3 u (ℓ • ℓHat)
theorem frictionLRL_paper_def :
    frictionLRL_paper = fun r' ℓ u ℓHat ↦
      ℓ⁻¹ • crossVec3 r' ℓHat + crossVec3 u (ℓ • ℓHat) := by rfl
@[simp, grind =] theorem frictionLRL_paper_apply (r' : Vec3) (ℓ : ℝ) (u ℓHat : Vec3) :
    frictionLRL_paper r' ℓ u ℓHat = ℓ⁻¹ • crossVec3 r' ℓHat + crossVec3 u (ℓ • ℓHat) := by rfl

/-- Expansion `𝒜 = ℓ⁻¹ • (r' × ℓ̂) + u × ℓ̂` of the repaired friction LRL vector. -/
theorem frictionLRL_eq_cross_sum (r' : Vec3) (ℓ : ℝ) (u ℓHat : Vec3) :
    frictionLRL r' ℓ u ℓHat = ℓ⁻¹ • crossVec3 r' ℓHat + crossVec3 u ℓHat := by
  rw [frictionLRL_apply, frictionHamiltonianVec_apply, crossVec3_add_left, crossVec3_smul_left]

/-- Rewritten damped equation `(1808)`: `d/dt (r' / ℓ) = -(g / ℓ) • r`. -/
theorem hasDerivAt_vel_div_angMom {f g ℓ : ℝ → ℝ} {ℓ' t : ℝ} {r r' r'' : ℝ → Vec3}
    (hr' : HasDerivAt r' (r'' t) t) (hℓ : HasDerivAt ℓ ℓ' t) (hℓ0 : ℓ t ≠ 0)
    (hode : r'' t + f t • r' t + g t • r t = 0) (hℓd : ℓ' + f t * ℓ t = 0) :
    HasDerivAt (fun s ↦ (ℓ s)⁻¹ • r' s) (-((g t / ℓ t) • r t)) t := by
  have hr'' : r'' t = -(f t) • r' t + -(g t) • r t := by
    have h1 := eq_neg_of_add_eq_zero_left hode
    have h2 := eq_sub_of_add_eq h1
    rw [h2, sub_eq_add_neg, neg_smul, neg_smul, add_comm]
  have hℓ' : ℓ' = -(f t * ℓ t) := eq_neg_of_add_eq_zero_left hℓd
  refine ((hℓ.inv hℓ0).smul hr').congr_deriv ?_
  rw [Pi.inv_apply, hr'', hℓ', smul_add, smul_smul, smul_smul,
    show -(-(f t * ℓ t)) / ℓ t ^ 2 = f t / ℓ t by field_simp [hℓ0],
    show (ℓ t)⁻¹ * -(f t) = -(f t / ℓ t) by field_simp [hℓ0],
    show (ℓ t)⁻¹ * -(g t) = -(g t / ℓ t) by field_simp [hℓ0]]
  module

/-- Conservation of the Hamiltonian vector `K` `(1812)` and repaired LRL vector `𝒜 = K × ℓ̂`,
together with orthogonality to `ℓ̂`. -/
theorem hasDerivAt_frictionHamiltonianVec_and_LRL_zero {f g ℓ : ℝ → ℝ} {ℓ' t : ℝ}
    {r r' r'' u ℓHat : ℝ → Vec3} (hr' : HasDerivAt r' (r'' t) t)
    (hℓ : HasDerivAt ℓ ℓ' t) (hℓ0 : ℓ t ≠ 0)
    (hode : r'' t + f t • r' t + g t • r t = 0) (hℓd : ℓ' + f t * ℓ t = 0)
    (hu : HasDerivAt u ((g t / ℓ t) • r t) t) (hℓHat : HasDerivAt ℓHat 0 t) :
    HasDerivAt (fun s ↦ frictionHamiltonianVec (r' s) (ℓ s) (u s)) 0 t ∧
    HasDerivAt (fun s ↦ frictionLRL (r' s) (ℓ s) (u s) (ℓHat s)) 0 t ∧
    ⟪frictionLRL (r' t) (ℓ t) (u t) (ℓHat t), ℓHat t⟫_ℝ = 0 := by
  have hK : HasDerivAt (fun s ↦ frictionHamiltonianVec (r' s) (ℓ s) (u s)) 0 t := by
    refine ((hasDerivAt_vel_div_angMom hr' hℓ hℓ0 hode hℓd).add hu).congr_deriv ?_
    exact neg_add_cancel _
  have hA : HasDerivAt (fun s ↦ frictionLRL (r' s) (ℓ s) (u s) (ℓHat s)) 0 t := by
    refine (hasDerivAt_crossVec3 hK hℓHat).congr_deriv ?_
    have h0l : crossVec3 0 (ℓHat t) = 0 := by
      simpa only [zero_smul] using crossVec3_smul_left 0 (0 : Vec3) (ℓHat t)
    have h0r : crossVec3 (frictionHamiltonianVec (r' t) (ℓ t) (u t)) 0 = 0 := by
      simpa only [zero_smul] using
        crossVec3_smul_right 0 (frictionHamiltonianVec (r' t) (ℓ t) (u t)) (0 : Vec3)
    rw [h0l, h0r, add_zero]
  exact ⟨hK, hA, inner_crossVec3_right _ _⟩

/-- Integral form of `K` `(1812)` and orthogonality `⟪K, ℓ̂⟫ = 0` when `r` and `r'` lie in the
plane orthogonal to the constant unit vector `ℓ̂`. -/
theorem hasDerivAt_frictionHamiltonianVec_integral {f g ℓ : ℝ → ℝ} {ℓ' t₀ t : ℝ}
    {r r' r'' : ℝ → Vec3} {ℓHat : Vec3} (hr' : HasDerivAt r' (r'' t) t)
    (hℓ : HasDerivAt ℓ ℓ' t) (hℓ0 : ℓ t ≠ 0)
    (hode : r'' t + f t • r' t + g t • r t = 0) (hℓd : ℓ' + f t * ℓ t = 0)
    (hint : IntervalIntegrable (fun s ↦ (g s / ℓ s) • r s) volume t₀ t)
    (hcont : ContinuousAt (fun s ↦ (g s / ℓ s) • r s) t)
    (hmeas : StronglyMeasurableAtFilter (fun s ↦ (g s / ℓ s) • r s) (𝓝 t) volume)
    (horth_r : ∀ s, ⟪r s, ℓHat⟫_ℝ = 0) (horth_v : ⟪r' t, ℓHat⟫_ℝ = 0) :
    let u : ℝ → Vec3 := fun s ↦ ∫ τ in t₀..s, (g τ / ℓ τ) • r τ
    HasDerivAt (fun s ↦ frictionHamiltonianVec (r' s) (ℓ s) (u s)) 0 t ∧
    ⟪frictionHamiltonianVec (r' t) (ℓ t) (u t), ℓHat⟫_ℝ = 0 := by
  intro u
  have hu : HasDerivAt u ((g t / ℓ t) • r t) t :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcont
  have hK := (hasDerivAt_frictionHamiltonianVec_and_LRL_zero hr' hℓ hℓ0 hode hℓd hu
    (hasDerivAt_const t ℓHat)).1
  refine ⟨hK, ?_⟩
  rw [frictionHamiltonianVec_apply, inner_add_left, real_inner_smul_left, horth_v, mul_zero,
    zero_add, real_inner_comm]
  have hlin : ⟪ℓHat, u t⟫_ℝ = ∫ τ in t₀..t, g τ / ℓ τ * ⟪ℓHat, r τ⟫_ℝ := by
    simpa [u] using ((innerSL ℝ ℓHat).intervalIntegral_comp_comm hint).symm
  rw [hlin]
  have hzero : (fun τ ↦ g τ / ℓ τ * ⟪ℓHat, r τ⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
    ext τ; rw [real_inner_comm, horth_r, mul_zero]
  rw [hzero, intervalIntegral.integral_zero]

/-- Erratum `(1817)`: on a concrete damped central trajectory `r(t) = (cos(e⁻ᵗ), sin(e⁻ᵗ), 0)`
solving `r'' + r' + e⁻²ᵗ r = 0` with `ℓ(t) = e⁻ᵗ` and `ℓ̂ = -e₃`, the repaired LRL vector
`frictionLRL` is constant (`t = 1` equals `t = 0`), whereas the printed `frictionLRL_paper` with
`u × ℓVec` is NOT conserved (`t = 1` differs from `t = 0`). -/
theorem erratum_frictionLRL_paper_not_conserved :
    ∃ (f g ℓ : ℝ → ℝ) (r r' r'' u : ℝ → Vec3) (ℓHat : Vec3),
      (∀ t, HasDerivAt r (r' t) t) ∧
      (∀ t, HasDerivAt r' (r'' t) t) ∧
      (∀ t, r'' t + f t • r' t + g t • r t = 0) ∧
      (∀ t, specAngMomVec (r t) (r' t) = ℓ t • ℓHat ∧ 0 < ℓ t ∧ ‖ℓHat‖ = 1) ∧
      (∀ t, HasDerivAt u ((g t / ℓ t) • r t) t) ∧
      frictionLRL (r' 1) (ℓ 1) (u 1) ℓHat = frictionLRL (r' 0) (ℓ 0) (u 0) ℓHat ∧
      frictionLRL_paper (r' 1) (ℓ 1) (u 1) ℓHat ≠ frictionLRL_paper (r' 0) (ℓ 0) (u 0) ℓHat := by
  let e₁ : Vec3 := WithLp.toLp 2 ![1, 0, 0]
  let e₂ : Vec3 := WithLp.toLp 2 ![0, 1, 0]
  let e₃ : Vec3 := WithLp.toLp 2 ![0, 0, 1]
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let f : ℝ → ℝ := fun _ ↦ 1
  let g : ℝ → ℝ := fun t ↦ Real.exp (-2 * t)
  let ℓ : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let r : ℝ → Vec3 := fun t ↦ Real.cos (φ t) • e₁ + Real.sin (φ t) • e₂
  let r' : ℝ → Vec3 := fun t ↦ (φ t * Real.sin (φ t)) • e₁ + (-(φ t * Real.cos (φ t))) • e₂
  let r'' : ℝ → Vec3 := fun t ↦ -(r' t) - g t • r t
  let u : ℝ → Vec3 := fun t ↦
    (Real.sin 1 - Real.sin (φ t)) • e₁ + (Real.cos (φ t) - Real.cos 1) • e₂
  let ℓHat : Vec3 := -e₃
  have hφ : ∀ t, HasDerivAt φ (-φ t) t := fun t ↦ by
    simpa [φ] using (hasDerivAt_neg t).exp
  have hr : ∀ t, HasDerivAt r (r' t) t := fun t ↦ by
    refine ((((Real.hasDerivAt_cos (φ t)).comp t (hφ t)).smul_const e₁).add
      (((Real.hasDerivAt_sin (φ t)).comp t (hφ t)).smul_const e₂)).congr_deriv ?_
    dsimp [r']; ring_nf
  have hr' : ∀ t, HasDerivAt r' (r'' t) t := fun t ↦ by
    have h1 : HasDerivAt (fun s ↦ φ s * Real.sin (φ s))
        (-φ t * Real.sin (φ t) - φ t ^ 2 * Real.cos (φ t)) t := by
      refine ((hφ t).mul ((Real.hasDerivAt_sin (φ t)).comp t (hφ t))).congr_deriv ?_
      simp only [Function.comp_def]; ring
    have h2 : HasDerivAt (fun s ↦ -(φ s * Real.cos (φ s)))
        (φ t * Real.cos (φ t) - φ t ^ 2 * Real.sin (φ t)) t := by
      refine (((hφ t).mul ((Real.hasDerivAt_cos (φ t)).comp t (hφ t))).neg).congr_deriv ?_
      simp only [Function.comp_def]; ring
    refine ((h1.smul_const e₁).add (h2.smul_const e₂)).congr_deriv ?_
    have hgsq : g t = φ t ^ 2 := by
      dsimp [g, φ]; rw [sq, ← Real.exp_add]; congr 1; ring
    dsimp [r'', r', r]; rw [hgsq]
    apply vec3_ext <;> simp [e₁, e₂]
  have hode : ∀ t, r'' t + f t • r' t + g t • r t = 0 := fun t ↦ by
    dsimp [r'', f]; rw [one_smul]; abel
  have hℓ : ∀ t, specAngMomVec (r t) (r' t) = ℓ t • ℓHat ∧ 0 < ℓ t ∧ ‖ℓHat‖ = 1 := fun t ↦ by
    refine ⟨?_, Real.exp_pos (-t), ?_⟩
    · apply vec3_ext <;>
        simp [specAngMomVec_apply, crossVec3_apply_zero, crossVec3_apply_one,
          crossVec3_apply_two, r, r', ℓ, ℓHat, e₁, e₂, e₃]
      linear_combination -(φ t) * Real.cos_sq_add_sin_sq (φ t)
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, Fin.sum_univ_three]
      simp [ℓHat, e₃]
  have hu : ∀ t, HasDerivAt u ((g t / ℓ t) • r t) t := fun t ↦ by
    have hgl : g t / ℓ t = φ t := by
      dsimp [g, ℓ, φ]; rw [← Real.exp_sub]; congr 1; ring
    have h1 : HasDerivAt (fun s ↦ Real.sin 1 - Real.sin (φ s)) (φ t * Real.cos (φ t)) t := by
      refine ((hasDerivAt_const t (Real.sin 1)).sub
        ((Real.hasDerivAt_sin (φ t)).comp t (hφ t))).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun s ↦ Real.cos (φ s) - Real.cos 1) (φ t * Real.sin (φ t)) t := by
      refine (((Real.hasDerivAt_cos (φ t)).comp t (hφ t)).sub_const (Real.cos 1)).congr_deriv ?_
      ring
    refine ((h1.smul_const e₁).add (h2.smul_const e₂)).congr_deriv ?_
    rw [hgl]; dsimp [r]; rw [smul_add, smul_smul, smul_smul]
  have hAeq : frictionLRL (r' 1) (ℓ 1) (u 1) ℓHat = frictionLRL (r' 0) (ℓ 0) (u 0) ℓHat := by
    have hKeq : ∀ t, frictionHamiltonianVec (r' t) (ℓ t) (u t) =
        Real.sin 1 • e₁ + (-Real.cos 1) • e₂ := fun t ↦ by
      have hpos : φ t ≠ 0 := (Real.exp_pos (-t)).ne'
      apply vec3_ext <;>
        simp only [frictionHamiltonianVec_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          r', u, ℓ, e₁, e₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
        field_simp [hpos] <;> ring
    rw [frictionLRL_apply, frictionLRL_apply, hKeq 1, hKeq 0]
  have hApaper :
      frictionLRL_paper (r' 1) (ℓ 1) (u 1) ℓHat ≠ frictionLRL_paper (r' 0) (ℓ 0) (u 0) ℓHat := by
    intro hEq
    have h0 := congrArg (fun v : Vec3 ↦ v 0) hEq
    simp only [frictionLRL_paper_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.neg_apply, crossVec3_apply_zero, r', u, ℓ, ℓHat, e₁, e₂, e₃, φ, neg_zero,
      Real.exp_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0
    have hexp_ne : Real.exp (-1) ≠ 0 := (Real.exp_pos _).ne'
    have hsimp : (Real.exp (-1) - 1) * (Real.cos 1 - Real.cos (Real.exp (-1))) = 0 := by
      have h0' : (Real.exp (-1))⁻¹ * (Real.exp (-1) * Real.cos (Real.exp (-1))) -
          (Real.cos (Real.exp (-1)) - Real.cos 1) * Real.exp (-1) = Real.cos 1 := by
        linarith
      field_simp [hexp_ne] at h0'
      linarith
    have hlt1 : Real.exp (-1) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by norm_num)
    have hcos_lt : Real.cos 1 < Real.cos (Real.exp (-1)) :=
      Real.strictAntiOn_cos (⟨(Real.exp_pos _).le, hlt1.le.trans (by linarith [Real.pi_gt_three])⟩)
        (⟨zero_le_one, by linarith [Real.pi_gt_three]⟩) hlt1
    have : (Real.exp (-1) - 1) * (Real.cos 1 - Real.cos (Real.exp (-1))) > 0 :=
      mul_pos_of_neg_of_neg (by linarith) (by linarith)
    linarith
  exact ⟨f, g, ℓ, r, r', r'', u, ℓHat, hr, hr', hode, hℓ, hu, hAeq, hApaper⟩

/-! ### Section 4: Angular Parametrization and Orbit Equation `(1825)-(1842)` -/

/-- Angular integral `z(φ) = ∫_{φ₀}^φ v(η) sin(φ - η) dη` `(1834)`. -/
noncomputable def frictionZ (v : ℝ → ℝ) (φ₀ φ : ℝ) : ℝ :=
  ∫ η in φ₀..φ, v η * Real.sin (φ - η)
theorem frictionZ_def :
    frictionZ = fun v φ₀ φ ↦ ∫ η in φ₀..φ, v η * Real.sin (φ - η) := by rfl
@[simp, grind =] theorem frictionZ_apply (v : ℝ → ℝ) (φ₀ φ : ℝ) :
    frictionZ v φ₀ φ = ∫ η in φ₀..φ, v η * Real.sin (φ - η) := by rfl

/-- Angular representation `(1829)` of `u`:
`u(φ) = (∫_{φ₀}^φ v(η) cos η dη) e₁ + (∫_{φ₀}^φ v(η) sin η dη) e₂`. -/
noncomputable def frictionUAng (e₁ e₂ : Vec3) (v : ℝ → ℝ) (φ₀ φ : ℝ) : Vec3 :=
  (∫ η in φ₀..φ, v η * Real.cos η) • e₁ + (∫ η in φ₀..φ, v η * Real.sin η) • e₂
theorem frictionUAng_def :
    frictionUAng = fun e₁ e₂ v φ₀ φ ↦
      (∫ η in φ₀..φ, v η * Real.cos η) • e₁ + (∫ η in φ₀..φ, v η * Real.sin η) • e₂ := by rfl
@[simp, grind =] theorem frictionUAng_apply (e₁ e₂ : Vec3) (v : ℝ → ℝ) (φ₀ φ : ℝ) :
    frictionUAng e₁ e₂ v φ₀ φ =
      (∫ η in φ₀..φ, v η * Real.cos η) • e₁ + (∫ η in φ₀..φ, v η * Real.sin η) • e₂ := by rfl

/-- Trigonometric expansion of `frictionZ`. -/
theorem frictionZ_eq_sin_cos {v : ℝ → ℝ} {φ₀ φ : ℝ}
    (hc : IntervalIntegrable (fun η ↦ v η * Real.cos η) volume φ₀ φ)
    (hs : IntervalIntegrable (fun η ↦ v η * Real.sin η) volume φ₀ φ) :
    frictionZ v φ₀ φ = Real.sin φ * (∫ η in φ₀..φ, v η * Real.cos η) -
      Real.cos φ * (∫ η in φ₀..φ, v η * Real.sin η) := by
  rw [frictionZ_apply]
  have hrew : (fun η ↦ v η * Real.sin (φ - η)) =
      fun η ↦ Real.sin φ * (v η * Real.cos η) - Real.cos φ * (v η * Real.sin η) := by
    ext η; rw [Real.sin_sub]; ring
  rw [hrew, intervalIntegral.integral_sub (hc.const_mul _) (hs.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

/-- Derivative `z'(φ) = ∫_{φ₀}^φ v(η) cos(φ - η) dη` of `frictionZ` `(1834)`. -/
theorem hasDerivAt_frictionZ {v : ℝ → ℝ} {φ₀ φ : ℝ} {s : Set ℝ} (hs : IsOpen s) (hφ : φ ∈ s)
    (hcont : ContinuousOn v s)
    (hint : ∀ x ∈ s, IntervalIntegrable v volume φ₀ x) :
    HasDerivAt (frictionZ v φ₀) (∫ η in φ₀..φ, v η * Real.cos (φ - η)) φ := by
  have hint_c : ∀ x ∈ s, IntervalIntegrable (fun η ↦ v η * Real.cos η) volume φ₀ x :=
    fun x hx ↦ (hint x hx).mul_continuousOn Real.continuous_cos.continuousOn
  have hint_s : ∀ x ∈ s, IntervalIntegrable (fun η ↦ v η * Real.sin η) volume φ₀ x :=
    fun x hx ↦ (hint x hx).mul_continuousOn Real.continuous_sin.continuousOn
  have heq : frictionZ v φ₀ =ᶠ[𝓝 φ] fun x ↦
      Real.sin x * (∫ η in φ₀..x, v η * Real.cos η) -
        Real.cos x * (∫ η in φ₀..x, v η * Real.sin η) := by
    filter_upwards [hs.mem_nhds hφ] with x hx
    exact frictionZ_eq_sin_cos (hint_c x hx) (hint_s x hx)
  have hcc : ContinuousOn (fun η ↦ v η * Real.cos η) s := hcont.mul Real.continuous_cos.continuousOn
  have hcs : ContinuousOn (fun η ↦ v η * Real.sin η) s := hcont.mul Real.continuous_sin.continuousOn
  have hmc : StronglyMeasurableAtFilter (fun η ↦ v η * Real.cos η) (𝓝 φ) volume :=
    hcc.stronglyMeasurableAtFilter hs φ hφ
  have hms : StronglyMeasurableAtFilter (fun η ↦ v η * Real.sin η) (𝓝 φ) volume :=
    hcs.stronglyMeasurableAtFilter hs φ hφ
  have hdc : HasDerivAt (fun x ↦ ∫ η in φ₀..x, v η * Real.cos η) (v φ * Real.cos φ) φ :=
    intervalIntegral.integral_hasDerivAt_right (hint_c φ hφ) hmc (hcc.continuousAt (hs.mem_nhds hφ))
  have hds : HasDerivAt (fun x ↦ ∫ η in φ₀..x, v η * Real.sin η) (v φ * Real.sin φ) φ :=
    intervalIntegral.integral_hasDerivAt_right (hint_s φ hφ) hms (hcs.continuousAt (hs.mem_nhds hφ))
  have hd := (((Real.hasDerivAt_sin φ).mul hdc).sub ((Real.hasDerivAt_cos φ).mul hds))
  refine (hd.congr_of_eventuallyEq heq).congr_deriv ?_
  have hrew : (fun η ↦ v η * Real.cos (φ - η)) =
      fun η ↦ Real.cos φ * (v η * Real.cos η) + Real.sin φ * (v η * Real.sin η) := by
    ext η; rw [Real.cos_sub]; ring
  rw [hrew, intervalIntegral.integral_add ((hint_c φ hφ).const_mul _)
    ((hint_s φ hφ).const_mul _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  ring

/-- Polar decomposition `(1834)`: `u = (∫ v cos(φ - η)) r̂ - z(φ) φ̂`. -/
theorem frictionUAng_eq_polar (e₁ e₂ : Vec3) {v : ℝ → ℝ} {φ₀ φ : ℝ}
    (hc : IntervalIntegrable (fun η ↦ v η * Real.cos η) volume φ₀ φ)
    (hs : IntervalIntegrable (fun η ↦ v η * Real.sin η) volume φ₀ φ) :
    frictionUAng e₁ e₂ v φ₀ φ =
      (∫ η in φ₀..φ, v η * Real.cos (φ - η)) • rHat e₁ e₂ φ -
        frictionZ v φ₀ φ • phiHat e₁ e₂ φ := by
  have hcos : ∫ η in φ₀..φ, v η * Real.cos (φ - η) =
      Real.cos φ * (∫ η in φ₀..φ, v η * Real.cos η) +
        Real.sin φ * (∫ η in φ₀..φ, v η * Real.sin η) := by
    have hrew : (fun η ↦ v η * Real.cos (φ - η)) =
        fun η ↦ Real.cos φ * (v η * Real.cos η) + Real.sin φ * (v η * Real.sin η) := by
      ext η; rw [Real.cos_sub]; ring
    rw [hrew, intervalIntegral.integral_add (hc.const_mul _) (hs.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  rw [frictionUAng_apply, hcos, frictionZ_eq_sin_cos hc hs, rHat_apply, phiHat_apply]
  set Ic := ∫ η in φ₀..φ, v η * Real.cos η
  set Is := ∫ η in φ₀..φ, v η * Real.sin η
  have h1 : (Real.cos φ * Ic + Real.sin φ * Is) * Real.cos φ -
      (Real.sin φ * Ic - Real.cos φ * Is) * (-Real.sin φ) = Ic := by
    linear_combination Ic * Real.cos_sq_add_sin_sq φ
  have h2 : (Real.cos φ * Ic + Real.sin φ * Is) * Real.sin φ -
      (Real.sin φ * Ic - Real.cos φ * Is) * Real.cos φ = Is := by
    linear_combination Is * Real.cos_sq_add_sin_sq φ
  apply vec3_ext <;> simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] <;>
    linear_combination e₁ _ * h1.symm + e₂ _ * h2.symm

/-- Change of variables `(1825) → (1829)`: under `(g * rad / ℓ) = v(φ) * φ'`, the time integral
`∫_{t₀}^t (g/ℓ) • r` equals `frictionUAng e₁ e₂ v (φ t₀) (φ t)`. -/
theorem integral_damped_eq_frictionUAng (e₁ e₂ : Vec3) {g ℓ rad φ φ' v : ℝ → ℝ} {t₀ t : ℝ}
    (hφ : ∀ s ∈ uIcc t₀ t, HasDerivWithinAt φ (φ' s) (uIcc t₀ t) s)
    (hφ' : ContinuousOn φ' (uIcc t₀ t))
    (hv : ContinuousOn v (φ '' uIcc t₀ t))
    (hcond : ∀ s ∈ uIcc t₀ t, g s / ℓ s * rad s = v (φ s) * φ' s) :
    ∫ s in t₀..t, (g s / ℓ s) • (rad s • rHat e₁ e₂ (φ s)) =
      frictionUAng e₁ e₂ v (φ t₀) (φ t) := by
  have hφ_cont : ContinuousOn φ (uIcc t₀ t) :=
    fun s hs ↦ (hφ s hs).continuousWithinAt
  have hφ_ioi : ∀ s ∈ Ioo (min t₀ t) (max t₀ t), HasDerivWithinAt φ (φ' s) (Ioi s) s :=
    fun s hs ↦ (hφ s (Ioo_subset_Icc_self hs)).mono_of_mem_nhdsWithin <|
      nhdsWithin_le_nhds <| Filter.mem_of_superset (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self
  have hvc : ContinuousOn (fun η ↦ v η * Real.cos η) (φ '' uIcc t₀ t) :=
    hv.mul Real.continuous_cos.continuousOn
  have hvs : ContinuousOn (fun η ↦ v η * Real.sin η) (φ '' uIcc t₀ t) :=
    hv.mul Real.continuous_sin.continuousOn
  have hic := intervalIntegral.integral_comp_mul_deriv'' hφ_cont hφ_ioi hφ' hvc
  have his := intervalIntegral.integral_comp_mul_deriv'' hφ_cont hφ_ioi hφ' hvs
  have hrew : EqOn (fun s ↦ (g s / ℓ s) • (rad s • rHat e₁ e₂ (φ s)))
      (fun s ↦ ((v (φ s) * Real.cos (φ s)) * φ' s) • e₁ +
        ((v (φ s) * Real.sin (φ s)) * φ' s) • e₂) (uIcc t₀ t) := by
    intro s hs
    dsimp only
    rw [smul_smul, hcond s hs, rHat_apply, smul_add, smul_smul, smul_smul]
    congr 2 <;> ring
  have hint1 : IntervalIntegrable (fun s ↦ ((v (φ s) * Real.cos (φ s)) * φ' s) • e₁)
      volume t₀ t :=
    (((hvc.comp hφ_cont (mapsTo_image φ _)).mul hφ').smul continuousOn_const).intervalIntegrable
  have hint2 : IntervalIntegrable (fun s ↦ ((v (φ s) * Real.sin (φ s)) * φ' s) • e₂)
      volume t₀ t :=
    (((hvs.comp hφ_cont (mapsTo_image φ _)).mul hφ').smul continuousOn_const).intervalIntegrable
  rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
    show (fun s ↦ v (φ s) * Real.cos (φ s) * φ' s) =
      (fun s ↦ ((fun η ↦ v η * Real.cos η) ∘ φ) s * φ' s) by rfl,
    show (fun s ↦ v (φ s) * Real.sin (φ s) * φ' s) =
      (fun s ↦ ((fun η ↦ v η * Real.sin η) ∘ φ) s * φ' s) by rfl,
    hic, his, frictionUAng_apply]

/-- Scalar product `(1838)` and trajectory equation `(1842)`: in a right-handed orthonormal frame
`(e₁, e₂, e₃)` with `r = rad • rHat`, `r' = rad' • rHat + (rad * φ') • phiHat`, `ℓ = rad² φ' > 0`,
and `u = z' • rHat - z • phiHat`, we have `⟪r, 𝒜⟫ = 1 - z * rad`; hence if
`⟪r, 𝒜⟫ = rad * ‖𝒜‖ * cos(φ - φ_A)` then `rad = (z + ‖𝒜‖ * cos(φ - φ_A))⁻¹`. -/
theorem friction_inner_and_orbit {e₁ e₂ e₃ : Vec3} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (hc13 : crossVec3 e₁ e₃ = -e₂) (hc23 : crossVec3 e₂ e₃ = e₁)
    {rad rad' φ φ' z z' : ℝ} (hrad : 0 < rad) (hφ' : 0 < φ') :
    let r : Vec3 := rad • rHat e₁ e₂ φ
    let r' : Vec3 := rad' • rHat e₁ e₂ φ + (rad * φ') • phiHat e₁ e₂ φ
    let ℓ : ℝ := rad ^ 2 * φ'
    let u : Vec3 := z' • rHat e₁ e₂ φ - z • phiHat e₁ e₂ φ
    ⟪r, frictionLRL r' ℓ u e₃⟫_ℝ = 1 - z * rad := by
  intro r r' ℓ u
  have hrc : crossVec3 (rHat e₁ e₂ φ) e₃ = -phiHat e₁ e₂ φ := by
    rw [rHat_apply, phiHat_apply, crossVec3_add_left, crossVec3_smul_left, crossVec3_smul_left,
      hc13, hc23]; module
  have hpc : crossVec3 (phiHat e₁ e₂ φ) e₃ = rHat e₁ e₂ φ := by
    rw [rHat_apply, phiHat_apply, crossVec3_add_left, crossVec3_smul_left, crossVec3_smul_left,
      hc13, hc23]; module
  have hrp := inner_rHat_phiHat he₁ he₂ he₁₂ φ
  have hpr : ⟪phiHat e₁ e₂ φ, rHat e₁ e₂ φ⟫_ℝ = 0 := by rw [real_inner_comm, hrp]
  have hA : frictionLRL r' ℓ u e₃ =
      (rad⁻¹ - z) • rHat e₁ e₂ φ - (rad' / ℓ + z') • phiHat e₁ e₂ φ := by
    rw [frictionLRL_eq_cross_sum]
    dsimp [r', u]
    rw [sub_eq_add_neg, crossVec3_add_left, crossVec3_add_left, crossVec3_smul_left,
      crossVec3_smul_left, crossVec3_smul_left, ← neg_smul, crossVec3_smul_left, hrc, hpc,
      smul_add, smul_smul, smul_smul]
    have hcoeff : ℓ⁻¹ * (rad * φ') = rad⁻¹ := by
      dsimp [ℓ]; field_simp [hrad.ne', hφ'.ne']
    rw [hcoeff, show ℓ⁻¹ * rad' = rad' / ℓ by ring]
    module
  rw [hA]
  dsimp [r]
  simp only [inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq, norm_rHat he₁ he₂ he₁₂, one_pow, hrp, mul_zero, sub_zero, mul_one]
  field_simp [hrad.ne']

/-- Algebraic trajectory inversion `(1842)`: from `rad * A * cos(φ - φ_A) = 1 - z * rad`,
deduce `rad = (z + A * cos(φ - φ_A))⁻¹`. -/
theorem friction_orbit_radius {rad z A φ φ_A : ℝ}
    (h : rad * A * Real.cos (φ - φ_A) = 1 - z * rad) :
    rad = (z + A * Real.cos (φ - φ_A))⁻¹ :=
  eq_inv_of_mul_eq_one_left (by linarith)

/-! ### Section 5: Quadratic Drag Example, Erratum `(1865)`, Exact `Si`/`Ci`, and Crash Limit -/

/-- Under quadratic drag `f = α / r²` and `ℓ = r² φ'`, the angular momentum obeys
`ℓ(t) + α φ(t) = β` `(1853)-(1857)`. -/
theorem quadDrag_angMom_affine {α : ℝ} {ℓ rad φ φ' : ℝ → ℝ} {I : Set ℝ}
    (hI : IsPreconnected I)
    (hℓd : ∀ s ∈ I, HasDerivAt ℓ (-(α / rad s ^ 2) * ℓ s) s)
    (hφ : ∀ s ∈ I, HasDerivAt φ (φ' s) s)
    (hrel : ∀ s ∈ I, ℓ s = rad s ^ 2 * φ' s)
    (hrad : ∀ s ∈ I, rad s ≠ 0) {t t₀ : ℝ} (ht : t ∈ I) (ht₀ : t₀ ∈ I) :
    ℓ t = (ℓ t₀ + α * φ t₀) - α * φ t := by
  have hc : ∀ s ∈ I, HasDerivAt (fun u ↦ ℓ u + α * φ u) 0 s := fun s hs ↦ by
    refine ((hℓd s hs).add ((hφ s hs).const_mul α)).congr_deriv ?_
    rw [hrel s hs]; field_simp [hrad s hs]; ring
  have heq := eq_of_hasDerivAt_zero_preconn hI hc ht ht₀
  linarith

/-- Reduction `(1861)` for quadratic drag `g = μ / r³` with `ℓ = β - α φ = r² φ'`:
`(g * r / ℓ) = (μ / (β - α φ)²) * φ'`. -/
theorem quadDrag_v_eq {α β μ rad φ φ' : ℝ} (hrad : rad ≠ 0) (hℓ : β - α * φ ≠ 0)
    (hrel : β - α * φ = rad ^ 2 * φ') :
    (μ / rad ^ 3) / (β - α * φ) * rad = (μ / (β - α * φ) ^ 2) * φ' := by
  have hφ' : φ' = (β - α * φ) / rad ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hrad)]; linarith
  rw [hφ']; field_simp [hrad, hℓ]

/-- Repaired quadratic-drag integral `z(φ) = ∫_{φ₀}^φ (μ / (β - α η)²) sin(φ - η) dη`. -/
noncomputable def quadDragZ (α β μ φ₀ φ : ℝ) : ℝ :=
  frictionZ (fun η ↦ μ / (β - α * η) ^ 2) φ₀ φ
theorem quadDragZ_def :
    quadDragZ = fun α β μ φ₀ φ ↦ frictionZ (fun η ↦ μ / (β - α * η) ^ 2) φ₀ φ := by rfl
@[simp, grind =] theorem quadDragZ_apply (α β μ φ₀ φ : ℝ) :
    quadDragZ α β μ φ₀ φ = frictionZ (fun η ↦ μ / (β - α * η) ^ 2) φ₀ φ := by rfl

/-- Printed quadratic-drag integral `(1865)` omitting the factor `μ`. -/
noncomputable def quadDragZ_paper (α β φ₀ φ : ℝ) : ℝ :=
  ∫ η in φ₀..φ, Real.sin (φ - η) / (β - α * η) ^ 2
theorem quadDragZ_paper_def :
    quadDragZ_paper = fun α β φ₀ φ ↦ ∫ η in φ₀..φ, Real.sin (φ - η) / (β - α * η) ^ 2 := by rfl
@[simp, grind =] theorem quadDragZ_paper_apply (α β φ₀ φ : ℝ) :
    quadDragZ_paper α β φ₀ φ = ∫ η in φ₀..φ, Real.sin (φ - η) / (β - α * η) ^ 2 := by rfl

/-- Closed-form `Si`/`Ci` evaluation `(1873)` of `z(φ)` for quadratic drag. -/
noncomputable def quadDragZClosed (α β μ φ₀ φ : ℝ) : ℝ :=
  (μ / α ^ 2) * (Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
    (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) * Real.sin (β / α - φ) -
    (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) * Real.cos (β / α - φ))
theorem quadDragZClosed_def :
    quadDragZClosed = fun α β μ φ₀ φ ↦
      (μ / α ^ 2) * (Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
        (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
          Real.sin (β / α - φ) -
        (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
          Real.cos (β / α - φ)) := by rfl
@[simp, grind =] theorem quadDragZClosed_apply (α β μ φ₀ φ : ℝ) :
    quadDragZClosed α β μ φ₀ φ =
      (μ / α ^ 2) * (Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
        (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
          Real.sin (β / α - φ) -
        (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
          Real.cos (β / α - φ)) := by rfl

/-- Trajectory radius `r(φ) = (z(φ) + 𝒜 cos(φ - φ_A))⁻¹` `(1842)` with closed-form `z`. -/
noncomputable def quadDragRadius (α β μ φ₀ A φ_A φ : ℝ) : ℝ :=
  (quadDragZClosed α β μ φ₀ φ + A * Real.cos (φ - φ_A))⁻¹
theorem quadDragRadius_def :
    quadDragRadius = fun α β μ φ₀ A φ_A φ ↦
      (quadDragZClosed α β μ φ₀ φ + A * Real.cos (φ - φ_A))⁻¹ := by rfl
@[simp, grind =] theorem quadDragRadius_apply (α β μ φ₀ A φ_A φ : ℝ) :
    quadDragRadius α β μ φ₀ A φ_A φ =
      (quadDragZClosed α β μ φ₀ φ + A * Real.cos (φ - φ_A))⁻¹ := by rfl

/-- Proportionality `quadDragZ = μ * quadDragZ_paper` and erratum `(1865)`: the printed
integrand omits `μ` and disagrees with `z(φ)` whenever `μ ≠ 1` and the integral is nonzero
(witnessed concretely at `α = 1, β = 2, μ = 2, φ₀ = 0, φ = 1`). -/
theorem erratum_quadDragZ_missing_mu :
    (∀ α β μ φ₀ φ, quadDragZ α β μ φ₀ φ = μ * quadDragZ_paper α β φ₀ φ) ∧
    quadDragZ_paper 1 2 0 1 ≠ quadDragZ 1 2 2 0 1 := by
  have hmul : ∀ α β μ φ₀ φ, quadDragZ α β μ φ₀ φ = μ * quadDragZ_paper α β φ₀ φ := by
    intro α β μ φ₀ φ
    rw [quadDragZ_apply, frictionZ_apply, quadDragZ_paper_apply,
      ← intervalIntegral.integral_const_mul]
    congr 1; ext η; ring
  refine ⟨hmul, ?_⟩
  rw [hmul 1 2 2 0 1]
  have hpos : 0 < quadDragZ_paper 1 2 0 1 := by
    rw [quadDragZ_paper_apply]
    refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
    · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun η hη ↦ ?_
      have : (0 : ℝ) < 2 - 1 * η := by linarith [hη.1, hη.2]
      exact pow_ne_zero 2 this.ne'
    · intro η hη
      have hsin : 0 ≤ Real.sin (1 - η) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hη.2])
          (by linarith [hη.1, Real.pi_gt_three])
      exact div_nonneg hsin (sq_nonneg _)
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have hsin : 0 < Real.sin (1 - (1 / 2 : ℝ)) :=
        Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])
      exact div_pos hsin (by norm_num)
  linarith

/-- Exact `Si`/`Ci` evaluation `(1873)` of the repaired quadratic-drag integral `quadDragZ`. -/
theorem quadDragZ_eq_closed {α β μ φ₀ φ : ℝ} (hα : α ≠ 0)
    (hξ₀ : 0 < β / α - φ₀) (hξ : 0 < β / α - φ) :
    quadDragZ α β μ φ₀ φ = quadDragZClosed α β μ φ₀ φ := by
  rw [erratum_quadDragZ_missing_mu.1, quadDragZ_paper_apply, quadDragZClosed_apply]
  exact integral_sin_sub_div_sq_drag hα hξ₀ hξ

/-- Logarithmic divergence `z(φ) → +∞` as `φ → (β / α)⁻` for `α > 0`, `μ > 0`. -/
theorem tendsto_quadDragZClosed_atTop {α β μ φ₀ : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    Tendsto (quadDragZClosed α β μ φ₀) (𝓝[<] (β / α)) atTop := by
  have hξ_gt : Tendsto (fun φ : ℝ ↦ β / α - φ) (𝓝[<] (β / α)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_nhdsWithin_of_forall fun φ hφ ↦ sub_pos.mpr hφ⟩
    have hcont : ContinuousAt (fun φ : ℝ ↦ β / α - φ) (β / α) :=
      continuousAt_const.sub continuousAt_id
    simpa only [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hξ_nhds : Tendsto (fun φ : ℝ ↦ β / α - φ) (𝓝[<] (β / α)) (𝓝 0) :=
    hξ_gt.mono_right nhdsWithin_le_nhds
  have h1 : Tendsto (fun φ : ℝ ↦ Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀))
      (𝓝[<] (β / α)) (𝓝 (Real.sin (-(β / α - φ₀)) / (β / α - φ₀))) := by
    have ht := ((Real.continuous_sin.tendsto (0 - (β / α - φ₀))).comp
      (hξ_nhds.sub tendsto_const_nhds)).div_const (β / α - φ₀)
    simpa only [Function.comp_def, zero_sub] using ht
  have h2 : Tendsto (fun φ : ℝ ↦ (Real.sineIntegral (β / α - φ) -
      Real.sineIntegral (β / α - φ₀)) * Real.sin (β / α - φ)) (𝓝[<] (β / α)) (𝓝 0) := by
    have hsi : Tendsto (fun φ : ℝ ↦ Real.sineIntegral (β / α - φ) -
        Real.sineIntegral (β / α - φ₀)) (𝓝[<] (β / α))
        (𝓝 (Real.sineIntegral 0 - Real.sineIntegral (β / α - φ₀))) :=
      ((Real.continuous_sineIntegral.tendsto 0).comp hξ_nhds).sub tendsto_const_nhds
    have hsin : Tendsto (fun φ : ℝ ↦ Real.sin (β / α - φ)) (𝓝[<] (β / α)) (𝓝 0) := by
      simpa only [Function.comp_def, Real.sin_zero] using
        (Real.continuous_sin.tendsto 0).comp hξ_nhds
    simpa only [mul_zero] using hsi.mul hsin
  have h12 : Tendsto (fun φ : ℝ ↦ Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
      (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
        Real.sin (β / α - φ)) (𝓝[<] (β / α))
      (𝓝 (Real.sin (-(β / α - φ₀)) / (β / α - φ₀))) := by
    simpa only [sub_zero] using h1.sub h2
  have hci : Tendsto (fun φ : ℝ ↦ -(Real.cosineIntegral (β / α - φ) -
      Real.cosineIntegral (β / α - φ₀))) (𝓝[<] (β / α)) atTop := by
    have hci_bot : Tendsto (fun φ : ℝ ↦ Real.cosineIntegral (β / α - φ)) (𝓝[<] (β / α)) atBot :=
      Real.tendsto_cosineIntegral_nhdsGT_zero.comp hξ_gt
    have hneg_top : Tendsto (fun φ : ℝ ↦ -Real.cosineIntegral (β / α - φ))
        (𝓝[<] (β / α)) atTop := tendsto_neg_atBot_atTop.comp hci_bot
    have hrew : (fun φ : ℝ ↦ -(Real.cosineIntegral (β / α - φ) -
        Real.cosineIntegral (β / α - φ₀))) =
        fun φ ↦ -Real.cosineIntegral (β / α - φ) + Real.cosineIntegral (β / α - φ₀) := by
      ext φ; ring
    rw [hrew]
    exact hneg_top.atTop_add tendsto_const_nhds
  have hcos : Tendsto (fun φ : ℝ ↦ Real.cos (β / α - φ)) (𝓝[<] (β / α)) (𝓝 1) := by
    simpa only [Function.comp_def, Real.cos_zero] using (Real.continuous_cos.tendsto 0).comp hξ_nhds
  have h3 : Tendsto (fun φ : ℝ ↦ -(Real.cosineIntegral (β / α - φ) -
      Real.cosineIntegral (β / α - φ₀)) * Real.cos (β / α - φ)) (𝓝[<] (β / α)) atTop := by
    have hhalf : Tendsto (fun φ : ℝ ↦ -(Real.cosineIntegral (β / α - φ) -
        Real.cosineIntegral (β / α - φ₀)) * (1 / 2 : ℝ)) (𝓝[<] (β / α)) atTop :=
      hci.atTop_mul_const (by norm_num)
    refine tendsto_atTop_mono' _ ?_ hhalf
    have hcos_ge : ∀ᶠ φ in 𝓝[<] (β / α), (1 / 2 : ℝ) ≤ Real.cos (β / α - φ) :=
      hcos.eventually (Ici_mem_nhds (by norm_num))
    have hci_nonneg : ∀ᶠ φ in 𝓝[<] (β / α),
        0 ≤ -(Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) :=
      hci.eventually (eventually_ge_atTop 0)
    filter_upwards [hcos_ge, hci_nonneg] with φ h1 h2
    exact mul_le_mul_of_nonneg_left h1 h2
  have hsum : Tendsto (fun φ : ℝ ↦
      Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
        (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
          Real.sin (β / α - φ) -
        (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
          Real.cos (β / α - φ)) (𝓝[<] (β / α)) atTop := by
    have hrew : (fun φ : ℝ ↦
        Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
          (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
            Real.sin (β / α - φ) -
          (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
            Real.cos (β / α - φ)) =
        fun φ ↦ (Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
          (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
            Real.sin (β / α - φ)) +
          (-(Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
            Real.cos (β / α - φ)) := by ext φ; ring
    rw [hrew]
    exact h12.add_atTop h3
  have hcpos : 0 < μ / α ^ 2 := div_pos hμ (sq_pos_of_pos hα)
  have hfin := hsum.const_mul_atTop hcpos
  have heq : quadDragZClosed α β μ φ₀ = fun φ ↦ μ / α ^ 2 *
      (Real.sin ((β / α - φ) - (β / α - φ₀)) / (β / α - φ₀) -
        (Real.sineIntegral (β / α - φ) - Real.sineIntegral (β / α - φ₀)) *
          Real.sin (β / α - φ) -
        (Real.cosineIntegral (β / α - φ) - Real.cosineIntegral (β / α - φ₀)) *
          Real.cos (β / α - φ)) := by ext φ; exact quadDragZClosed_apply α β μ φ₀ φ
  rw [heq]; exact hfin

/-- Finite-angle crash limit `(L1876)`: the quadratic-drag radius `r(φ)` tends to `0` as
`φ → (β / α)⁻`. -/
theorem tendsto_quadDragRadius_crash {α β μ φ₀ A φ_A : ℝ} (hα : 0 < α) (hμ : 0 < μ) :
    Tendsto (quadDragRadius α β μ φ₀ A φ_A) (𝓝[<] (β / α)) (𝓝 0) := by
  have hcos : Tendsto (fun φ : ℝ ↦ A * Real.cos (φ - φ_A)) (𝓝[<] (β / α))
      (𝓝 (A * Real.cos (β / α - φ_A))) :=
    ((Real.continuous_cos.tendsto _).comp
      ((continuousAt_id.sub continuousAt_const).tendsto.mono_left nhdsWithin_le_nhds)).const_mul A
  have hden : Tendsto (fun φ : ℝ ↦ quadDragZClosed α β μ φ₀ φ + A * Real.cos (φ - φ_A))
      (𝓝[<] (β / α)) atTop :=
    (tendsto_quadDragZClosed_atTop hα hμ).atTop_add hcos
  have hinv : Tendsto (fun φ : ℝ ↦ (quadDragZClosed α β μ φ₀ φ + A * Real.cos (φ - φ_A))⁻¹)
      (𝓝[<] (β / α)) (𝓝 0) := tendsto_inv_atTop_zero.comp hden
  have heq : quadDragRadius α β μ φ₀ A φ_A =
      fun φ ↦ (quadDragZClosed α β μ φ₀ φ + A * Real.cos (φ - φ_A))⁻¹ := by
    ext φ; exact quadDragRadius_apply α β μ φ₀ A φ_A φ
  rw [heq]; exact hinv

/-- Concrete Figure 8 parameter witnesses (`L1882`): both left (`α = 1, μ = 1, 𝒜 = 1, ξ₀ = 10⁻²`)
and right (`α = 10, μ = 10⁻², 𝒜 = 1, ξ₀ = 10⁻²`) parameter sets crash to `r → 0` at the finite
angle `β / α`. -/
theorem quadDrag_fig8_witnesses (φ₀ φ_A : ℝ) :
    Tendsto (quadDragRadius 1 (φ₀ + 1 / 100) 1 φ₀ 1 φ_A) (𝓝[<] ((φ₀ + 1 / 100) / 1)) (𝓝 0) ∧
    Tendsto (quadDragRadius 10 (10 * (φ₀ + 1 / 100)) (1 / 100) φ₀ 1 φ_A)
      (𝓝[<] ((10 * (φ₀ + 1 / 100)) / 10)) (𝓝 0) :=
  ⟨tendsto_quadDragRadius_crash (by norm_num) (by norm_num),
   tendsto_quadDragRadius_crash (by norm_num) (by norm_num)⟩

end
end Papers.arxiv_2305_04229
