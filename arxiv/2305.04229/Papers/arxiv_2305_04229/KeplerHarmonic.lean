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

public import Papers.arxiv_2305_04229.GeneralAnsatz

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Kepler and Isotropic Harmonic Oscillator Generalized LRL Vectors

Formalization of Sections 4.1–4.2 of Batic, Nowakowski, and Abdelhaq, *"New vistas on the
Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms: effective
potentials, turning-point factorizations, decoupled ODEs `(equah)`, two linearly independent
generalized LRL branches, conserved magnitudes, polar conic trajectories, Figure 1 and Figure 3
numeric values, and errata with sharp repairs for the Kepler circular-radius factor, the
second-branch signs of `g₂`, and the harmonic boxed `g(r)` expression.

Source correspondence (`Marek_main5.tex`): Sections 4.1
(`L520–596`) and 4.2 (`L599–666`), including `\label{Amodulus}`, `\label{figure3}`.

Source discrepancies formalized in this module:
- Kepler circular radius (`L529`): `k / |ℰ| = 2 ℓ² / k ≠ ℓ² / k` at `ℰ = -k² / (2 ℓ²)`; sharp
  repair is `k / (2 |ℰ|) = ℓ² / k` (`erratum_kepler_circular_radius`).
- Kepler second-branch `g₂` (`L569`, boxed `L593`): printed `+c₂ ℓ² √(2ℰr² + 2kr - ℓ²) / r²`
  violates `(e1)` and `(e2)`; sharp repair carries a leading minus sign
  (`erratum_kepler_g2_sign`).
- Harmonic second-branch `g₂` (`L630`): printed `+(2ℰ - 2kr₂²) √(r₂² - r²) / r²` violates `(e1)`
  and `(e2)`; sharp repair carries a leading minus sign (`erratum_harmonic_g2_sign`).
- Harmonic boxed `g(r)` (`L657`): printed expression omits `1 / r` (and flips `c₂` sign); sharp
  combination `c₁ g₁ + c₂ g₂` satisfies `(e1)` and `(e2)`
  (`erratum_harmonic_boxed_missing_inv_r`).
-/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Topology
open TauCeti

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

private theorem rpow_three_halves_eq {x : ℝ} (hx : 0 ≤ x) :
    x ^ ((3 : ℝ) / 2) = x * Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hpos
  · norm_num
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hpos, Real.rpow_one,
      Real.sqrt_eq_rpow]

private theorem hasDerivAt_const_div_pow_kh (c : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ c / ρ ^ n) (-(n : ℝ) * c / r ^ (n + 1)) r := by
  refine ((((hasDerivAt_pow n r).inv (pow_ne_zero n hr)).const_mul c).congr_of_eventuallyEq
    (.of_forall fun ρ ↦ (div_eq_mul_inv c (ρ ^ n)).symm)).congr_deriv ?_
  cases n with
  | zero => simp
  | succ k =>
    have hk : r ^ k ≠ 0 := pow_ne_zero k hr
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp [hr, hk]

/-! ### Section 4.1: The Kepler Potential `V(r) = -k / r` (`k > 0`) -/

/-- Attractive Kepler central potential `V(r) = -k / r`. -/
noncomputable def V_kepler (k r : ℝ) : ℝ := -k / r
theorem V_kepler_def : V_kepler = fun k r ↦ -k / r := by rfl
@[simp, grind =] theorem V_kepler_apply (k r : ℝ) : V_kepler k r = -k / r := by rfl

/-- Kepler effective potential `V_eff(r) = ℓ² / (2 r²) - k / r`. -/
noncomputable def V_eff_kepler (ℓ k r : ℝ) : ℝ := ℓ ^ 2 / (2 * r ^ 2) - k / r
theorem V_eff_kepler_def : V_eff_kepler = fun ℓ k r ↦ ℓ ^ 2 / (2 * r ^ 2) - k / r := by rfl
@[simp, grind =] theorem V_eff_kepler_apply (ℓ k r : ℝ) :
    V_eff_kepler ℓ k r = ℓ ^ 2 / (2 * r ^ 2) - k / r := by rfl

theorem V_eff_kepler_eq_effectivePotential (ℓ k r : ℝ) :
    V_eff_kepler ℓ k r = effectivePotential 1 ℓ (V_kepler k) r := by
  rw [V_eff_kepler_apply, effectivePotential_apply, V_kepler_apply]; ring

theorem hasDerivAt_V_kepler (k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_kepler k) (k / r ^ 2) r :=
  (hasDerivAt_kepler_potential k hr).congr_of_eventuallyEq
    (.of_forall fun ρ ↦ (V_kepler_apply k ρ).symm)

theorem hasDerivAt_V_eff_kepler (ℓ k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_kepler ℓ k) (k / r ^ 2 - ℓ ^ 2 / r ^ 3) r := by
  have h1 := hasDerivAt_const_div_pow_kh (ℓ ^ 2 / 2) 2 hr
  refine ((h1.add (hasDerivAt_V_kepler k hr)).congr_of_eventuallyEq
    (.of_forall fun ρ ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, V_eff_kepler_apply, V_kepler_apply]; ring

theorem hasDerivAt_V_eff_kepler' (ℓ k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3) (-2 * k / r ^ 3 + 3 * ℓ ^ 2 / r ^ 4) r :=
  ((hasDerivAt_const_div_pow_kh k 2 hr).sub
    (hasDerivAt_const_div_pow_kh (ℓ ^ 2) 3 hr)).congr_deriv (by ring)

/-- Kepler effective potential minimum at `r_min = ℓ² / k` (`0 < k`, `ℓ ≠ 0`). -/
theorem V_eff_kepler_min {ℓ k r : ℝ} (hk : 0 < k) (hℓ : ℓ ≠ 0) (hr : r ≠ 0) :
    k / (ℓ ^ 2 / k) ^ 2 - ℓ ^ 2 / (ℓ ^ 2 / k) ^ 3 = 0 ∧
      V_eff_kepler ℓ k (ℓ ^ 2 / k) = -k ^ 2 / (2 * ℓ ^ 2) ∧
      V_eff_kepler ℓ k r - (-k ^ 2 / (2 * ℓ ^ 2)) =
        (k * r - ℓ ^ 2) ^ 2 / (2 * r ^ 2 * ℓ ^ 2) ∧
      V_eff_kepler ℓ k (ℓ ^ 2 / k) ≤ V_eff_kepler ℓ k r := by
  have h2 : V_eff_kepler ℓ k (ℓ ^ 2 / k) = -k ^ 2 / (2 * ℓ ^ 2) := by
    rw [V_eff_kepler_apply]; field_simp [hk.ne', hℓ]; ring
  have h3 : V_eff_kepler ℓ k r - (-k ^ 2 / (2 * ℓ ^ 2)) =
      (k * r - ℓ ^ 2) ^ 2 / (2 * r ^ 2 * ℓ ^ 2) := by
    rw [V_eff_kepler_apply]; field_simp [hr, hℓ]; ring
  refine ⟨by field_simp [hk.ne', hℓ]; ring, h2, h3, ?_⟩
  rw [h2, ← sub_nonneg, h3]; exact div_nonneg (sq_nonneg _) (by positivity)

/-- Kepler motion reality identity: `ℰ - V_eff = (2 ℰ r² + 2 k r - ℓ²) / (2 r²)`. -/
theorem kepler_energy_sub_V_eff (ℓ k ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ℰ - V_eff_kepler ℓ k r = (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) / (2 * r ^ 2) := by
  rw [V_eff_kepler_apply]; field_simp [hr]; ring

-- Source line 529 writes circular radius r = k / |ℰ|; sharp repair is k / (2 |ℰ|).
/-- Erratum: at `ℰ = -k² / (2 ℓ²)`, `k / |ℰ| = 2 ℓ² / k ≠ ℓ² / k`, whereas the true circular
radius is `k / (2 |ℰ|) = ℓ² / k`, and `ℰ - V_eff ≥ 0 ↔ r = ℓ² / k`. -/
theorem erratum_kepler_circular_radius {ℓ k : ℝ} (hk : 0 < k) (hℓ : ℓ ≠ 0) :
    let ℰ := -k ^ 2 / (2 * ℓ ^ 2)
    k / |ℰ| = 2 * ℓ ^ 2 / k ∧ k / |ℰ| ≠ ℓ ^ 2 / k ∧ k / (2 * |ℰ|) = ℓ ^ 2 / k ∧
      ∀ {r : ℝ}, 0 < r → (0 ≤ ℰ - V_eff_kepler ℓ k r ↔ r = ℓ ^ 2 / k) := by
  intro ℰ
  have hℰ : ℰ < 0 := by
    dsimp only [ℰ]; exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (pow_pos hk 2)) (by positivity)
  have habs : |ℰ| = k ^ 2 / (2 * ℓ ^ 2) := by rw [abs_of_neg hℰ]; dsimp only [ℰ]; ring
  refine ⟨by rw [habs]; field_simp [hk.ne', hℓ], ?_,
    by rw [habs]; field_simp [hk.ne', hℓ], fun {r} hr ↦ ?_⟩
  · rw [habs]; intro heq
    have hmul : 2 * ℓ ^ 2 / k = ℓ ^ 2 / k := by
      calc 2 * ℓ ^ 2 / k = k / (k ^ 2 / (2 * ℓ ^ 2)) := by field_simp [hk.ne', hℓ]
        _ = ℓ ^ 2 / k := heq
    field_simp [hk.ne'] at hmul; exact hℓ (sq_eq_zero_iff.mp (by linarith))
  · rw [show ℰ - V_eff_kepler ℓ k r = -((k * r - ℓ ^ 2) ^ 2 / (2 * r ^ 2 * ℓ ^ 2)) by
      have hsub := (V_eff_kepler_min hk hℓ hr.ne').2.2.1; dsimp only [ℰ]; linarith]
    rw [neg_nonneg, div_nonpos_iff]; constructor
    · rintro (⟨_, h2⟩ | ⟨h1, _⟩)
      · exact absurd h2 (not_le.mpr (by positivity))
      · have hlin : k * r - ℓ ^ 2 = 0 := sq_eq_zero_iff.mp (le_antisymm h1 (sq_nonneg _))
        field_simp [hk.ne']; linarith
    · intro hreq; right; exact ⟨by rw [hreq]; field_simp [hk.ne']; ring_nf; rfl, by positivity⟩

/-- Inner Kepler turning point `(k - √(k² + 2 ℰ ℓ²)) / (2 |ℰ|)`. -/
noncomputable def keplerTurningMinus (ℓ k ℰ : ℝ) : ℝ :=
  (k - Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)) / (2 * |ℰ|)
theorem keplerTurningMinus_def : keplerTurningMinus = fun ℓ k ℰ ↦
    (k - Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)) / (2 * |ℰ|) := by rfl
@[simp, grind =] theorem keplerTurningMinus_apply (ℓ k ℰ : ℝ) :
    keplerTurningMinus ℓ k ℰ = (k - Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)) / (2 * |ℰ|) := by rfl

/-- Outer Kepler turning point `(k + √(k² + 2 ℰ ℓ²)) / (2 |ℰ|)`. -/
noncomputable def keplerTurningPlus (ℓ k ℰ : ℝ) : ℝ :=
  (k + Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)) / (2 * |ℰ|)
theorem keplerTurningPlus_def : keplerTurningPlus = fun ℓ k ℰ ↦
    (k + Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)) / (2 * |ℰ|) := by rfl
@[simp, grind =] theorem keplerTurningPlus_apply (ℓ k ℰ : ℝ) :
    keplerTurningPlus ℓ k ℰ = (k + Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)) / (2 * |ℰ|) := by rfl

/-- Kepler turning points for `-k² / (2 ℓ²) < ℰ < 0`: ordering and quadratic factorization. -/
theorem kepler_turningPoints {ℓ k ℰ : ℝ} (hk : 0 < k) (hℓ : ℓ ≠ 0)
    (hEmin : -k ^ 2 / (2 * ℓ ^ 2) < ℰ) (hEneg : ℰ < 0) :
    0 < k ^ 2 + 2 * ℰ * ℓ ^ 2 ∧
      0 < keplerTurningMinus ℓ k ℰ ∧
      keplerTurningMinus ℓ k ℰ < ℓ ^ 2 / k ∧
      ℓ ^ 2 / k < keplerTurningPlus ℓ k ℰ ∧
      ∀ r : ℝ, 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 =
        -2 * |ℰ| * (r - keplerTurningMinus ℓ k ℰ) * (r - keplerTurningPlus ℓ k ℰ) := by
  have hℓ2 : 0 < ℓ ^ 2 := sq_pos_of_ne_zero hℓ
  have hdisc : 0 < k ^ 2 + 2 * ℰ * ℓ ^ 2 := by rw [div_lt_iff₀ (by positivity)] at hEmin; linarith
  have hsqrt_lt : Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) < k := by
    rw [Real.sqrt_lt' hk]; nlinarith
  have hsqrt_pos : 0 < Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) := Real.sqrt_pos.mpr hdisc
  have habs : |ℰ| = -ℰ := abs_of_neg hEneg
  have h2E : 0 < 2 * |ℰ| := by rw [habs]; linarith
  have hrm : 0 < keplerTurningMinus ℓ k ℰ := by
    rw [keplerTurningMinus_apply]; exact div_pos (sub_pos.mpr hsqrt_lt) h2E
  have hm_lt : keplerTurningMinus ℓ k ℰ < ℓ ^ 2 / k := by
    rw [keplerTurningMinus_apply, habs, div_lt_div_iff₀ (by linarith) hk]
    have h1 : k * Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) > k ^ 2 + 2 * ℰ * ℓ ^ 2 := by
      calc k * Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2)
          > Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) :=
            mul_lt_mul_of_pos_right hsqrt_lt hsqrt_pos
        _ = k ^ 2 + 2 * ℰ * ℓ ^ 2 := Real.mul_self_sqrt hdisc.le
    linarith
  have hlt_p : ℓ ^ 2 / k < keplerTurningPlus ℓ k ℰ := by
    rw [keplerTurningPlus_apply, habs, div_lt_div_iff₀ hk (by linarith)]
    nlinarith [Real.sqrt_nonneg (k ^ 2 + 2 * ℰ * ℓ ^ 2)]
  refine ⟨hdisc, hrm, hm_lt, hlt_p, fun r ↦ ?_⟩
  rw [keplerTurningMinus_apply, keplerTurningPlus_apply, habs]
  have hsq : Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) ^ 2 = k ^ 2 + 2 * ℰ * ℓ ^ 2 :=
    Real.sq_sqrt hdisc.le
  generalize Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) = s at hsq ⊢
  field_simp [hEneg.ne]; ring_nf; rw [hsq]; ring

/-- ODE coefficients `P₁` and `P₂` for the Kepler potential. -/
theorem odeP1_P2_kepler {ℓ k ℰ r : ℝ} (hr : r ≠ 0)
    (hD : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 ≠ 0) :
    odeP1 (V_eff_kepler ℓ k) (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3) ℰ r =
        (4 * ℰ * r ^ 2 + k * r + ℓ ^ 2) / (r * (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2)) ∧
      odeP2 (V_eff_kepler ℓ k) (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3)
        (fun ρ ↦ -2 * k / ρ ^ 3 + 3 * ℓ ^ 2 / ρ ^ 4) ℰ ℓ r = 0 := by
  rw [odeP1_apply, odeP2_apply, kepler_energy_sub_V_eff ℓ k ℰ hr]
  have hden1 : 2 * r * ((2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) / (2 * r ^ 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hr)
      (div_ne_zero hD (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)))
  refine ⟨(div_eq_div_iff hden1 (mul_ne_zero hr hD)).mpr ?_, ?_⟩ <;> { field_simp [hr]; ring }

/-- Second particular Kepler solution `h₂(r) = (k r - ℓ²) / √(2 ℰ r² + 2 k r - ℓ²)`. -/
noncomputable def h2_kepler (ℓ k ℰ r : ℝ) : ℝ :=
  (k * r - ℓ ^ 2) / Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2)
theorem h2_kepler_def : h2_kepler = fun ℓ k ℰ r ↦
    (k * r - ℓ ^ 2) / Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) := by rfl
@[simp, grind =] theorem h2_kepler_apply (ℓ k ℰ r : ℝ) : h2_kepler ℓ k ℰ r =
    (k * r - ℓ ^ 2) / Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) := by rfl

/-- Integrating factor `Φ(r) = r / (2 ℰ r² + 2 k r - ℓ²)^(3/2)`. -/
noncomputable def Phi_kepler (ℓ k ℰ r : ℝ) : ℝ :=
  r / (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ^ ((3 : ℝ) / 2)
theorem Phi_kepler_def : Phi_kepler = fun ℓ k ℰ r ↦
    r / (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ^ ((3 : ℝ) / 2) := by rfl
@[simp, grind =] theorem Phi_kepler_apply (ℓ k ℰ r : ℝ) :
    Phi_kepler ℓ k ℰ r = r / (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ^ ((3 : ℝ) / 2) := by rfl

private theorem hasDerivAt_D_kepler (ℓ k ℰ r : ℝ) :
    HasDerivAt (fun ρ ↦ 2 * ℰ * ρ ^ 2 + 2 * k * ρ - ℓ ^ 2) (4 * ℰ * r + 2 * k) r :=
  ((((hasDerivAt_pow 2 r).const_mul (2 * ℰ)).add
    ((hasDerivAt_id r).const_mul (2 * k))).sub_const (ℓ ^ 2)).congr_deriv (by simp; ring)

private theorem hasDerivAt_sqrt_D_kepler {ℓ k ℰ r : ℝ}
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    HasDerivAt (fun ρ ↦ Real.sqrt (2 * ℰ * ρ ^ 2 + 2 * k * ρ - ℓ ^ 2))
      ((2 * ℰ * r + k) / Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2)) r :=
  ((Real.hasDerivAt_sqrt hD.ne').comp r (hasDerivAt_D_kepler ℓ k ℰ r)).congr_deriv (by ring)

/-- Derivative of `Φ(r)` satisfies `Φ'(r) + P₁(r) Φ(r) = 0`, and `h₂'(r) = (k² + 2 ℰ ℓ²) Φ(r)`. -/
theorem hasDerivAt_Phi_and_h2_kepler {ℓ k ℰ r : ℝ} (hr : r ≠ 0)
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    HasDerivAt (Phi_kepler ℓ k ℰ)
        (-odeP1 (V_eff_kepler ℓ k) (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3) ℰ r *
          Phi_kepler ℓ k ℰ r) r ∧
      HasDerivAt (h2_kepler ℓ k ℰ) ((k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ r) r := by
  let D : ℝ → ℝ := fun ρ ↦ 2 * ℰ * ρ ^ 2 + 2 * k * ρ - ℓ ^ 2
  have hsD : Real.sqrt (D r) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hDsq : Real.sqrt (D r) ^ 2 = D r := Real.sq_sqrt hD.le
  have hDrpow : D r ^ ((3 : ℝ) / 2) = D r * Real.sqrt (D r) := rpow_three_halves_eq hD.le
  have hD_ev : ∀ᶠ ρ in nhds r, 0 < D ρ :=
    (hasDerivAt_D_kepler ℓ k ℰ r).continuousAt.eventually (isOpen_Ioi.mem_nhds hD)
  have hPhi : HasDerivAt (Phi_kepler ℓ k ℰ)
      (-((4 * ℰ * r ^ 2 + k * r + ℓ ^ 2) / (r * D r)) * Phi_kepler ℓ k ℰ r) r := by
    have hev : Phi_kepler ℓ k ℰ =ᶠ[nhds r] fun ρ ↦ ρ / (D ρ * Real.sqrt (D ρ)) :=
      Filter.Eventually.mono hD_ev fun ρ hρ ↦ by
        rw [Phi_kepler_apply, rpow_three_halves_eq hρ.le]
    have hden := (hasDerivAt_D_kepler ℓ k ℰ r).mul (hasDerivAt_sqrt_D_kepler hD)
    refine (((hasDerivAt_id r).div hden (mul_ne_zero hD.ne' hsD)).congr_of_eventuallyEq
      hev).congr_deriv ?_
    rw [Phi_kepler_apply, hDrpow]; simp only [Pi.mul_apply, id_eq]; dsimp only [D] at hsD hDsq ⊢
    have hDne : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 ≠ 0 := hD.ne'
    generalize hseq : Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) = s at hsD hDsq ⊢
    generalize hdeq : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 = d at hDne hDsq ⊢
    field_simp [hr, hDne, hsD]; rw [hDsq, ← hdeq]; ring
  have hh2 : HasDerivAt (h2_kepler ℓ k ℰ) ((k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ r) r := by
    have hnum : HasDerivAt (fun ρ ↦ k * ρ - ℓ ^ 2) k r := by
      simpa using ((hasDerivAt_id r).const_mul k).sub_const (ℓ ^ 2)
    refine (hnum.div (hasDerivAt_sqrt_D_kepler hD) hsD).congr_deriv ?_
    rw [Phi_kepler_apply, hDrpow]; dsimp only [D] at hsD hDsq ⊢
    have hDne : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 ≠ 0 := hD.ne'
    generalize Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) = s at hsD hDsq ⊢
    generalize hdeq : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 = d at hDne hDsq ⊢
    field_simp [hDne, hsD]; rw [hDsq, ← hdeq]; ring
  rw [(odeP1_P2_kepler hr hD.ne').1]; exact ⟨hPhi, hh2⟩

/-- General solution `h(r) = c₁ + c₂ h₂(r)` solves the decoupled second-order ODE `(equah)` and
gives `(e1)` and `(e2)` with `g = gFromH`. -/
theorem kepler_h_general_solves_equah (c₁ c₂ : ℝ) {ℓ k ℰ r : ℝ} (hr : r ≠ 0)
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    let V_eff := V_eff_kepler ℓ k
    let V_eff' : ℝ → ℝ := fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3
    let V_eff'' : ℝ → ℝ := fun ρ ↦ -2 * k / ρ ^ 3 + 3 * ℓ ^ 2 / ρ ^ 4
    let h : ℝ → ℝ := fun ρ ↦ c₁ + c₂ * h2_kepler ℓ k ℰ ρ
    let h' : ℝ → ℝ := fun ρ ↦ c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ ρ
    let h'' : ℝ := -odeP1 V_eff V_eff' ℰ r * h' r
    HasDerivAt h (h' r) r ∧ HasDerivAt h' h'' r ∧
      h'' + odeP1 V_eff V_eff' ℰ r * h' r + odeP2 V_eff V_eff' V_eff'' ℰ ℓ r * h r = 0 := by
  intro V_eff V_eff' V_eff'' h h' h''
  obtain ⟨hPhi, hh2⟩ := hasDerivAt_Phi_and_h2_kepler hr hD
  refine ⟨((hh2.const_mul c₂).const_add c₁).congr_deriv (by dsimp only [h']; ring),
    ((hPhi.const_mul (c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2))).congr_of_eventuallyEq
      (.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [h'', h']; ring), ?_⟩
  rw [(odeP1_P2_kepler hr hD.ne').2]; dsimp only [h'']; ring

/-- First-branch Kepler radial function `g₁(r) = c₁ (k / r - ℓ² / r²)`. -/
noncomputable def g1_kepler (c₁ ℓ k r : ℝ) : ℝ := c₁ * (k / r - ℓ ^ 2 / r ^ 2)
theorem g1_kepler_def : g1_kepler = fun c₁ ℓ k r ↦ c₁ * (k / r - ℓ ^ 2 / r ^ 2) := by rfl
@[simp, grind =] theorem g1_kepler_apply (c₁ ℓ k r : ℝ) :
    g1_kepler c₁ ℓ k r = c₁ * (k / r - ℓ ^ 2 / r ^ 2) := by rfl

theorem gFromH_const_eq_g1_kepler (c₁ ℓ k ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    gFromH (V_eff_kepler ℓ k) (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3) ℰ (fun _ ↦ c₁)
      (fun _ ↦ 0) r = g1_kepler c₁ ℓ k r := by
  rw [gFromH_apply, g1_kepler_apply]; field_simp [hr]; ring

theorem g1_kepler_e1_e2 (c₁ ℓ k ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    let V_eff := V_eff_kepler ℓ k
    let V_eff' : ℝ := k / r ^ 2 - ℓ ^ 2 / r ^ 3
    let g' : ℝ := c₁ * (2 * ℓ ^ 2 / r ^ 3 - k / r ^ 2)
    HasDerivAt (g1_kepler c₁ ℓ k) g' r ∧
      HasDerivAt (fun ρ ↦ ρ * g1_kepler c₁ ℓ k ρ) (ℓ ^ 2 / r ^ 2 * c₁) r ∧
      (2 * (ℰ - V_eff r) * 0 - V_eff' * c₁ + g1_kepler c₁ ℓ k r / r = 0) ∧
      ((g1_kepler c₁ ℓ k r + r * g') - ℓ ^ 2 / r ^ 2 * c₁ = 0) := by
  intro V_eff V_eff' g'
  have hg : HasDerivAt (g1_kepler c₁ ℓ k) g' r := by
    have h1 := hasDerivAt_const_div_pow_kh (c₁ * k) 1 hr
    have h2 := hasDerivAt_const_div_pow_kh (c₁ * ℓ ^ 2) 2 hr
    refine ((h1.sub h2).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, g1_kepler_apply]; ring
    · dsimp only [g']; ring
  have hrg : HasDerivAt (fun ρ ↦ ρ * g1_kepler c₁ ℓ k ρ) (ℓ ^ 2 / r ^ 2 * c₁) r := by
    refine ((hasDerivAt_id r).mul hg).congr_deriv ?_
    simp only [id_eq, g1_kepler_apply, g']; field_simp [hr]; ring
  refine ⟨hg, hrg, ?_, ?_⟩ <;>
    · dsimp only [V_eff', g']; rw [g1_kepler_apply]; field_simp [hr]; ring

/-- Conservation of the first Kepler branch `genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁)` along any
Kepler orbit (valid across turning points). -/
theorem hasDerivAt_genLRL_kepler1_zero {m c₁ ℓ k ℰ : ℝ} (hm : m ≠ 0) {r r' r'' : ℝ → Vec3}
    {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (-(k * m / ‖r t‖ ^ 2) / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_kepler ℓ k ‖r t‖ = ℰ) :
    HasDerivAt (fun s ↦ genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) (r s) (r' s)) 0 t := by
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hcd := g1_kepler_e1_e2 c₁ ℓ k ℰ hn
  exact hasDerivAt_genLRL_zero (f := fun ρ ↦ -(k * m / ρ ^ 2)) hm hr hr' hrt hNL hℓ
    (by field_simp [hn, hm]; ring) hE hcd.1 (hasDerivAt_const ‖r t‖ c₁) hcd.2.2.1 hcd.2.2.2

/-- Squared modulus of the first Kepler LRL branch: `c₁² (k² + 2 ℰ ℓ²)`. -/
theorem norm_sq_genLRL_kepler1 (c₁ ℓ k ℰ : ℝ) {r r' : Vec3} (hr : r ≠ 0)
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_kepler ℓ k ‖r‖ = ℰ) :
    ‖genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) r r'‖ ^ 2 = c₁ ^ 2 * (k ^ 2 + 2 * ℰ * ℓ ^ 2) := by
  rw [norm_sq_genLRL_energy (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) (V_eff_kepler ℓ k) hℓ hE,
    g1_kepler_apply, V_eff_kepler_apply]
  field_simp [norm_ne_zero_iff.mpr hr]; ring

/-- Polar trajectory for the first Kepler branch (`c₁ > 0` or `c₁ < 0`). -/
theorem kepler1_trajectory {c₁ ℓ k ℰ φ : ℝ} {r r' : Vec3} (hr : r ≠ 0) (hk : 0 < k)
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_kepler ℓ k ‖r‖ = ℰ)
    (hφ : ⟪genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) r r', r⟫_ℝ =
      ‖genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) r r'‖ * ‖r‖ * Real.cos φ) :
    let e := Real.sqrt (1 + 2 * ℰ * ℓ ^ 2 / k ^ 2)
    0 ≤ k ^ 2 + 2 * ℰ * ℓ ^ 2 ∧
      ‖genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) r r'‖ = |c₁| * k * e ∧
      (0 < c₁ → 1 - e * Real.cos φ ≠ 0 →
        ‖r‖ = (ℓ ^ 2 / k) / (1 - e * Real.cos φ)) ∧
      (c₁ < 0 → 1 + e * Real.cos φ ≠ 0 →
        ‖r‖ = (ℓ ^ 2 / k) / (1 + e * Real.cos φ)) := by
  intro e
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hD : 0 ≤ 2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2 := by
    have h0 : 0 ≤ ℰ - V_eff_kepler ℓ k ‖r‖ := by
      have : ℰ - V_eff_kepler ℓ k ‖r‖ = radialSpeed r r' ^ 2 / 2 := by linarith
      rw [this]; positivity
    rw [kepler_energy_sub_V_eff ℓ k ℰ hn] at h0
    exact (div_nonneg_iff.mp h0).elim (fun h ↦ h.1)
      (fun h ↦ absurd h.2 (not_le.mpr (by positivity [sq_pos_of_ne_zero hn])))
  have hnonneg : 0 ≤ k ^ 2 + 2 * ℰ * ℓ ^ 2 := by
    have hid : ‖r‖ ^ 2 * (k ^ 2 + 2 * ℰ * ℓ ^ 2) =
        (k * ‖r‖ - ℓ ^ 2) ^ 2 + ℓ ^ 2 * (2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2) := by ring
    exact nonneg_of_mul_nonneg_right
      (hid ▸ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hD)) (sq_pos_of_ne_zero hn)
  have hnorm : ‖genLRL (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) r r'‖ = |c₁| * k * e := by
    have hsq := norm_sq_genLRL_kepler1 c₁ ℓ k ℰ hr hℓ hE
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), hsq, mul_pow, mul_pow, sq_abs]
    have he2 : e ^ 2 = 1 + 2 * ℰ * ℓ ^ 2 / k ^ 2 := Real.sq_sqrt
      (by rw [show 1 + 2 * ℰ * ℓ ^ 2 / k ^ 2 = (k ^ 2 + 2 * ℰ * ℓ ^ 2) / k ^ 2 by
        field_simp [hk.ne']]; positivity)
    rw [he2]; field_simp [hk.ne']
  have horb := genLRL_orbit_eq (g1_kepler c₁ ℓ k) (fun _ ↦ c₁) hr hφ
  rw [hnorm, g1_kepler_apply] at horb
  refine ⟨hnonneg, hnorm, fun hc hden ↦ ?_, fun hc hden ↦ ?_⟩
  · rw [abs_of_pos hc] at horb; field_simp [hc.ne', hk.ne', hn, hden] at horb ⊢; linarith
  · rw [abs_of_neg hc] at horb; field_simp [hn] at horb
    have hcancel : -(k * e * Real.cos φ * ‖r‖) = k * ‖r‖ - ℓ ^ 2 :=
      mul_left_cancel₀ hc.ne (show c₁ * -(k * e * Real.cos φ * ‖r‖) =
        c₁ * (k * ‖r‖ - ℓ ^ 2) by linarith)
    field_simp [hk.ne', hden]; linarith

/-- Numerical Kepler eccentricity `e = 1 / 2` at `ℰ = -1, k = 1, ℓ = √(3 / 8)`. -/
theorem kepler_figure1_eccentricity :
    Real.sqrt (1 + 2 * (-1 : ℝ) * (Real.sqrt (3 / 8)) ^ 2 / (1 : ℝ) ^ 2) = 1 / 2 := by
  rw [Real.sq_sqrt (by norm_num),
    show (1 : ℝ) + 2 * (-1) * (3 / 8) / 1 ^ 2 = (1 / 2) ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]

-- Repaired second Kepler branch (source lines 569 and 593 omit the leading minus sign).
/-- Second-branch Kepler radial function (repaired sign):
`g₂(r) = -c₂ ℓ² √(2 ℰ r² + 2 k r - ℓ²) / r²`. -/
noncomputable def g2_kepler (c₂ ℓ k ℰ r : ℝ) : ℝ :=
  -c₂ * ℓ ^ 2 * Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) / r ^ 2
theorem g2_kepler_def : g2_kepler = fun c₂ ℓ k ℰ r ↦
    -c₂ * ℓ ^ 2 * Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) / r ^ 2 := by rfl
@[simp, grind =] theorem g2_kepler_apply (c₂ ℓ k ℰ r : ℝ) : g2_kepler c₂ ℓ k ℰ r =
    -c₂ * ℓ ^ 2 * Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) / r ^ 2 := by rfl

theorem gFromH_h2_eq_g2_kepler (c₂ : ℝ) {ℓ k ℰ r : ℝ} (hr : 0 < r)
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    let h : ℝ → ℝ := fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ
    let h' : ℝ → ℝ := fun ρ ↦ c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ ρ
    gFromH (V_eff_kepler ℓ k) (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3) ℰ h h' r =
      g2_kepler c₂ ℓ k ℰ r := by
  intro h h'
  have hsD : Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hDsq : Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ^ 2 =
      2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 := Real.sq_sqrt hD.le
  have hDrpow : (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ^ ((3 : ℝ) / 2) =
      (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) * Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :=
    rpow_three_halves_eq hD.le
  rw [gFromH_apply, g2_kepler_apply, V_eff_kepler_apply]
  dsimp only [h, h']; rw [h2_kepler_apply, Phi_kepler_apply, hDrpow]
  have hDne : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 ≠ 0 := hD.ne'
  generalize Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) = s at hsD hDsq ⊢
  generalize hdeq : 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 = d at hDne hDsq ⊢
  field_simp [hr.ne', hDne, hsD]; rw [hDsq, ← hdeq]; ring

theorem g2_kepler_e1_e2 (c₂ : ℝ) {ℓ k ℰ r : ℝ} (hr : 0 < r)
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    let V_eff := V_eff_kepler ℓ k
    let V_eff' : ℝ := k / r ^ 2 - ℓ ^ 2 / r ^ 3
    let h : ℝ → ℝ := fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ
    let h' : ℝ := c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ r
    let g' : ℝ := (-c₂ * ℓ ^ 2 * ((2 * ℰ * r + k) /
        Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2)) * r ^ 2 -
        (-c₂ * ℓ ^ 2 * Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2)) * (2 * r)) / r ^ 4
    HasDerivAt (g2_kepler c₂ ℓ k ℰ) g' r ∧
      HasDerivAt (fun ρ ↦ ρ * g2_kepler c₂ ℓ k ℰ ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      (2 * (ℰ - V_eff r) * h' - V_eff' * h r + g2_kepler c₂ ℓ k ℰ r / r = 0) ∧
      ((g2_kepler c₂ ℓ k ℰ r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro V_eff V_eff' h h' g'
  have hsD : Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hDsq : Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) ^ 2 =
      2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2 := Real.sq_sqrt hD.le
  have hg : HasDerivAt (g2_kepler c₂ ℓ k ℰ) g' r := by
    have hnum := (hasDerivAt_sqrt_D_kepler hD).const_mul (-c₂ * ℓ ^ 2)
    refine ((hnum.div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ (g2_kepler_apply c₂ ℓ k ℰ ρ).symm)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, g']
    generalize Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) = s at hsD hDsq ⊢
    field_simp [hr.ne', hsD]
  have hrg : HasDerivAt (fun ρ ↦ ρ * g2_kepler c₂ ℓ k ℰ ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    refine ((hasDerivAt_id r).mul hg).congr_deriv ?_
    simp only [id_eq, one_mul, g2_kepler_apply, g', h, h2_kepler_apply]
    generalize Real.sqrt (2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) = s at hsD hDsq ⊢
    field_simp [hr.ne', hsD]; rw [hDsq]; ring
  have he1 : 2 * (ℰ - V_eff r) * h' - V_eff' * h r + g2_kepler c₂ ℓ k ℰ r / r = 0 := by
    rw [← gFromH_h2_eq_g2_kepler c₂ hr hD]
    exact e1_gFromH (V_eff_kepler ℓ k) (fun ρ ↦ k / ρ ^ 2 - ℓ ^ 2 / ρ ^ 3) h
      (fun ρ ↦ c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ ρ) ℰ hr.ne'
  have he2 : (g2_kepler c₂ ℓ k ℰ r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0 := by
    have heq := hrg.unique ((hasDerivAt_id r).mul hg); simp only [id_eq] at heq; linarith
  exact ⟨hg, hrg, he1, he2⟩

-- Source lines 569 and 593 print positive sign in g₂; sharp repair is g2_kepler.
/-- Erratum: the paper's positive-sign second Kepler branch `g₂_paper` fails `(e1)` for all
`c₂ ≠ 0, ℓ ≠ 0`, and fails `(e2)` whenever `k r - ℓ² ≠ 0`. -/
theorem erratum_kepler_g2_sign {c₂ ℓ k ℰ r : ℝ} (hc₂ : c₂ ≠ 0) (hℓ : ℓ ≠ 0) (hr : 0 < r)
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    let V_eff := V_eff_kepler ℓ k
    let V_eff' : ℝ := k / r ^ 2 - ℓ ^ 2 / r ^ 3
    let h : ℝ → ℝ := fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ
    let h' : ℝ := c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ r
    let g_paper : ℝ → ℝ := fun ρ ↦
      c₂ * ℓ ^ 2 * Real.sqrt (2 * ℰ * ρ ^ 2 + 2 * k * ρ - ℓ ^ 2) / ρ ^ 2
    2 * (ℰ - V_eff r) * h' - V_eff' * h r + g_paper r / r ≠ 0 ∧
      HasDerivAt (fun ρ ↦ ρ * g_paper ρ) (-(ℓ ^ 2 / r ^ 2 * h r)) r ∧
      (k * r - ℓ ^ 2 ≠ 0 → -(ℓ ^ 2 / r ^ 2 * h r) - ℓ ^ 2 / r ^ 2 * h r ≠ 0) := by
  intro V_eff V_eff' h h' g_paper
  have hrep := g2_kepler_e1_e2 c₂ hr hD
  have hgp : ∀ ρ, g_paper ρ = -g2_kepler c₂ ℓ k ℰ ρ := fun ρ ↦ by
    dsimp only [g_paper]; rw [g2_kepler_apply]; ring
  refine ⟨?_, ?_, fun hkr heq ↦ ?_⟩
  · have he1 := hrep.2.2.1; rw [hgp r]; intro heq
    have hg0 : g2_kepler c₂ ℓ k ℰ r = 0 := by
      have h2 : 2 * (g2_kepler c₂ ℓ k ℰ r / r) = 0 := by
        dsimp only [V_eff, V_eff', h, h'] at he1 heq; linear_combination he1 - heq
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right hr.ne'
    rw [g2_kepler_apply] at hg0
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc₂) (pow_ne_zero 2 hℓ))
      (Real.sqrt_pos.mpr hD).ne' ((div_eq_zero_iff.mp hg0).resolve_right (pow_ne_zero 2 hr.ne'))
  · refine (hrep.2.1.neg).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)
    simp only [Pi.neg_apply, hgp ρ]; ring
  · have hh0 : h r = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
      (div_ne_zero (pow_ne_zero 2 hℓ) (pow_ne_zero 2 hr.ne'))
    dsimp only [h] at hh0; rw [h2_kepler_apply] at hh0
    exact hkr ((div_eq_zero_iff.mp ((mul_eq_zero.mp hh0).resolve_left hc₂)).resolve_right
      (Real.sqrt_pos.mpr hD).ne')

/-- Conservation of the repaired second Kepler branch `genLRL (g2_kepler c₂ ℓ k ℰ) (c₂ * h₂)`. -/
theorem hasDerivAt_genLRL_kepler2_zero {m c₂ ℓ k ℰ : ℝ} (hm : m ≠ 0) {r r' r'' : ℝ → Vec3}
    {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t) (hrt : r t ≠ 0)
    (hNL : m • r'' t = (-(k * m / ‖r t‖ ^ 2) / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_kepler ℓ k ‖r t‖ = ℰ)
    (hD : 0 < 2 * ℰ * ‖r t‖ ^ 2 + 2 * k * ‖r t‖ - ℓ ^ 2) :
    HasDerivAt (fun s ↦ genLRL (g2_kepler c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ)
      (r s) (r' s)) 0 t := by
  have hpos : 0 < ‖r t‖ := norm_pos_iff.mpr hrt
  have hcd := g2_kepler_e1_e2 c₂ hpos hD
  have hh := (hasDerivAt_Phi_and_h2_kepler hpos.ne' hD).2.const_mul c₂
  exact hasDerivAt_genLRL_zero (f := fun ρ ↦ -(k * m / ρ ^ 2)) hm hr hr' hrt hNL hℓ
    (by field_simp [hpos.ne', hm]; ring) hE hcd.1 (hh.congr_deriv (by ring)) hcd.2.2.1 hcd.2.2.2

/-- Squared modulus of the second Kepler LRL branch: `c₂² ℓ² (k² + 2 ℰ ℓ²)`. -/
theorem norm_sq_genLRL_kepler2 (c₂ ℓ k ℰ : ℝ) {r r' : Vec3} (hr : r ≠ 0)
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_kepler ℓ k ‖r‖ = ℰ)
    (hD : 0 < 2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2) :
    ‖genLRL (g2_kepler c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ) r r'‖ ^ 2 =
      c₂ ^ 2 * ℓ ^ 2 * (k ^ 2 + 2 * ℰ * ℓ ^ 2) := by
  have hsD : Real.sqrt (2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq : Real.sqrt (2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2) ^ 2 =
      2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2 := Real.sq_sqrt hD.le
  rw [norm_sq_genLRL_energy _ _ (V_eff_kepler ℓ k) hℓ hE, g2_kepler_apply, h2_kepler_apply,
    kepler_energy_sub_V_eff ℓ k ℰ (norm_ne_zero_iff.mpr hr)]
  generalize Real.sqrt (2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2) = s at hsD hsq ⊢
  field_simp [norm_ne_zero_iff.mpr hr, hsD]; rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hsq]; ring

/-- Trajectory algebraic equivalence for the second Kepler branch. -/
theorem kepler2_trajectory_equiv {ℓ k ℰ φ : ℝ} (hk : 0 < k)
    (hdisc : 0 ≤ k ^ 2 + 2 * ℰ * ℓ ^ 2) :
    let e := Real.sqrt (1 + 2 * ℰ * ℓ ^ 2 / k ^ 2)
    let den := (2 * ℰ * ℓ ^ 2 + k ^ 2) * Real.cos φ ^ 2 - 2 * ℰ * ℓ ^ 2
    den = k ^ 2 * (1 - e * Real.sin φ) * (1 + e * Real.sin φ) ∧
      (1 - e * Real.sin φ ≠ 0 → 1 + e * Real.sin φ ≠ 0 →
        ℓ ^ 2 * (k + Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Real.sin φ) / den =
          (ℓ ^ 2 / k) / (1 - e * Real.sin φ) ∧
        ℓ ^ 2 * (k - Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Real.sin φ) / den =
          (ℓ ^ 2 / k) / (1 + e * Real.sin φ)) := by
  intro e den
  have he2 : e ^ 2 = 1 + 2 * ℰ * ℓ ^ 2 / k ^ 2 := Real.sq_sqrt
    (by rw [show 1 + 2 * ℰ * ℓ ^ 2 / k ^ 2 = (k ^ 2 + 2 * ℰ * ℓ ^ 2) / k ^ 2 by
      field_simp [hk.ne']]; positivity)
  have hke : k * e = Real.sqrt (k ^ 2 + 2 * ℰ * ℓ ^ 2) := by
    rw [← sq_eq_sq₀ (mul_nonneg hk.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hdisc, he2]; field_simp [hk.ne']
  have hden : den = k ^ 2 * (1 - e * Real.sin φ) * (1 + e * Real.sin φ) := by
    have hcs : Real.cos φ ^ 2 = 1 - Real.sin φ ^ 2 := by linarith [Real.cos_sq_add_sin_sq φ]
    dsimp only [den]; rw [hcs]
    calc (2 * ℰ * ℓ ^ 2 + k ^ 2) * (1 - Real.sin φ ^ 2) - 2 * ℰ * ℓ ^ 2
        = k ^ 2 * (1 - (1 + 2 * ℰ * ℓ ^ 2 / k ^ 2) * Real.sin φ ^ 2) := by
          field_simp [hk.ne']; ring
      _ = k ^ 2 * (1 - e * Real.sin φ) * (1 + e * Real.sin φ) := by rw [← he2]; ring
  refine ⟨hden, fun hm hp ↦ ⟨?_, ?_⟩⟩ <;> { rw [hden, ← hke]; field_simp [hk.ne', hm, hp] }

theorem kepler2_orbit_quadratic {c₂ ℓ k ℰ φ : ℝ} {r r' : Vec3} (hr : r ≠ 0) (hc₂ : c₂ ≠ 0)
    (hℓ0 : ℓ ≠ 0) (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_kepler ℓ k ‖r‖ = ℰ)
    (hD : 0 < 2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2)
    (hφ : ⟪genLRL (g2_kepler c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ) r r', r⟫_ℝ =
      ‖genLRL (g2_kepler c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ) r r'‖ *
        ‖r‖ * Real.cos φ) :
    ((2 * ℰ * ℓ ^ 2 + k ^ 2) * Real.cos φ ^ 2 - 2 * ℰ * ℓ ^ 2) * ‖r‖ ^ 2 -
      2 * k * ℓ ^ 2 * ‖r‖ + ℓ ^ 4 = 0 := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hsq_eq := congrArg (· ^ 2) (genLRL_orbit_eq (g2_kepler c₂ ℓ k ℰ)
    (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ) hr hφ)
  rw [div_pow, mul_pow, norm_sq_genLRL_kepler2 c₂ ℓ k ℰ hr hℓ hE hD, g2_kepler_apply,
    div_pow, mul_pow, mul_pow, Real.sq_sqrt hD.le] at hsq_eq
  field_simp [hn, hc₂, hℓ0] at hsq_eq; linear_combination hsq_eq

/-- Solving the trajectory equation for the repaired second Kepler branch yields the polar conic
roots `(ℓ² / k) / (1 ∓ e sin φ)`. -/
theorem kepler2_trajectory {c₂ ℓ k ℰ φ : ℝ} {r r' : Vec3} (hr : r ≠ 0) (hk : 0 < k)
    (hc₂ : c₂ ≠ 0) (hℓ0 : ℓ ≠ 0) (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_kepler ℓ k ‖r‖ = ℰ)
    (hD : 0 < 2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2)
    (hφ : ⟪genLRL (g2_kepler c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ) r r', r⟫_ℝ =
      ‖genLRL (g2_kepler c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_kepler ℓ k ℰ ρ) r r'‖ *
        ‖r‖ * Real.cos φ) :
    let e := Real.sqrt (1 + 2 * ℰ * ℓ ^ 2 / k ^ 2)
    0 ≤ k ^ 2 + 2 * ℰ * ℓ ^ 2 ∧
      (1 - e * Real.sin φ ≠ 0 → 1 + e * Real.sin φ ≠ 0 →
        ‖r‖ = (ℓ ^ 2 / k) / (1 - e * Real.sin φ) ∨
        ‖r‖ = (ℓ ^ 2 / k) / (1 + e * Real.sin φ)) := by
  intro e
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hnonneg : 0 ≤ k ^ 2 + 2 * ℰ * ℓ ^ 2 := by
    have hid : ‖r‖ ^ 2 * (k ^ 2 + 2 * ℰ * ℓ ^ 2) =
        (k * ‖r‖ - ℓ ^ 2) ^ 2 + ℓ ^ 2 * (2 * ℰ * ‖r‖ ^ 2 + 2 * k * ‖r‖ - ℓ ^ 2) := by ring
    exact nonneg_of_mul_nonneg_right
      (hid ▸ add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hD.le)) (sq_pos_of_ne_zero hn)
  have hquad := kepler2_orbit_quadratic hr hc₂ hℓ0 hℓ hE hD hφ
  rw [(kepler2_trajectory_equiv hk hnonneg (φ := φ)).1] at hquad
  have hfac : (k * (1 - e * Real.sin φ) * ‖r‖ - ℓ ^ 2) *
      (k * (1 + e * Real.sin φ) * ‖r‖ - ℓ ^ 2) = 0 := by linear_combination hquad
  refine ⟨hnonneg, fun hm hp ↦ ?_⟩
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; field_simp [hk.ne', hm]; linarith
  · right; field_simp [hk.ne', hp]; linarith

/-- General repaired Kepler linear combination `(g, h) = c₁ (g₁, h₁) + c₂ (g₂, h₂)` satisfies
`(e1)` and `(e2)`. -/
theorem kepler_combo_e1_e2 (c₁ c₂ : ℝ) {ℓ k ℰ r : ℝ} (hr : 0 < r)
    (hD : 0 < 2 * ℰ * r ^ 2 + 2 * k * r - ℓ ^ 2) :
    let g : ℝ → ℝ := fun ρ ↦ g1_kepler c₁ ℓ k ρ + g2_kepler c₂ ℓ k ℰ ρ
    let h : ℝ → ℝ := fun ρ ↦ c₁ + c₂ * h2_kepler ℓ k ℰ ρ
    let h' : ℝ := c₂ * (k ^ 2 + 2 * ℰ * ℓ ^ 2) * Phi_kepler ℓ k ℰ r
    let V_eff' : ℝ := k / r ^ 2 - ℓ ^ 2 / r ^ 3
    ∃ g' : ℝ, HasDerivAt g g' r ∧
      (2 * (ℰ - V_eff_kepler ℓ k r) * h' - V_eff' * h r + g r / r = 0) ∧
      ((g r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro g h h' V_eff'
  obtain ⟨hg1, _, h1e1, h1e2⟩ := g1_kepler_e1_e2 c₁ ℓ k ℰ hr.ne'
  obtain ⟨hg2, _, h2e1, h2e2⟩ := g2_kepler_e1_e2 c₂ hr hD
  refine ⟨_, hg1.add hg2, ?_, ?_⟩
  · dsimp only [g, h, h', V_eff']; linear_combination h1e1 + h2e1
  · dsimp only [g, h]; linear_combination h1e2 + h2e2

/-! ### Section 4.2: The Isotropic Harmonic Potential `V(r) = k r²` (`k > 0`) -/

/-- Isotropic harmonic central potential `V(r) = k r²`. -/
noncomputable def V_harmonic (k r : ℝ) : ℝ := k * r ^ 2
theorem V_harmonic_def : V_harmonic = fun k r ↦ k * r ^ 2 := by rfl
@[simp, grind =] theorem V_harmonic_apply (k r : ℝ) : V_harmonic k r = k * r ^ 2 := by rfl

/-- Harmonic effective potential `V_eff(r) = ℓ² / (2 r²) + k r²`. -/
noncomputable def V_eff_harmonic (ℓ k r : ℝ) : ℝ := ℓ ^ 2 / (2 * r ^ 2) + k * r ^ 2
theorem V_eff_harmonic_def :
    V_eff_harmonic = fun ℓ k r ↦ ℓ ^ 2 / (2 * r ^ 2) + k * r ^ 2 := by rfl
@[simp, grind =] theorem V_eff_harmonic_apply (ℓ k r : ℝ) :
    V_eff_harmonic ℓ k r = ℓ ^ 2 / (2 * r ^ 2) + k * r ^ 2 := by rfl

theorem V_eff_harmonic_eq_effectivePotential (ℓ k r : ℝ) :
    V_eff_harmonic ℓ k r = effectivePotential 1 ℓ (V_harmonic k) r := by
  rw [V_eff_harmonic_apply, effectivePotential_apply, V_harmonic_apply]; ring

theorem hasDerivAt_V_harmonic (k r : ℝ) : HasDerivAt (V_harmonic k) (2 * k * r) r := by
  refine (((hasDerivAt_pow 2 r).const_mul k).congr_of_eventuallyEq
    (.of_forall fun ρ ↦ (V_harmonic_apply k ρ).symm)).congr_deriv ?_
  simp; ring

theorem hasDerivAt_V_eff_harmonic (ℓ k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (V_eff_harmonic ℓ k) (2 * k * r - ℓ ^ 2 / r ^ 3) r := by
  have h1 := hasDerivAt_const_div_pow_kh (ℓ ^ 2 / 2) 2 hr
  have h2 := hasDerivAt_V_harmonic k r
  refine ((h1.add h2).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.add_apply, V_eff_harmonic_apply, V_harmonic_apply]; ring

theorem hasDerivAt_V_eff_harmonic' (ℓ k : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3) (2 * k + 3 * ℓ ^ 2 / r ^ 4) r := by
  have h1 := (hasDerivAt_id r).const_mul (2 * k)
  have h2 := hasDerivAt_const_div_pow_kh (ℓ ^ 2) 3 hr
  exact (h1.sub h2).congr_deriv (by simp; ring)

/-- Harmonic effective potential global minimum at `r_min = √(ℓ / √(2 k))` (`0 < k`, `0 < ℓ`). -/
theorem V_eff_harmonic_min {ℓ k r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ) (hr : r ≠ 0) :
    let r_min := Real.sqrt (ℓ / Real.sqrt (2 * k))
    0 < r_min ∧
      2 * k * r_min - ℓ ^ 2 / r_min ^ 3 = 0 ∧
      V_eff_harmonic ℓ k r_min = Real.sqrt (2 * k) * ℓ ∧
      V_eff_harmonic ℓ k r - Real.sqrt (2 * k) * ℓ =
        (Real.sqrt (2 * k) * r ^ 2 - ℓ) ^ 2 / (2 * r ^ 2) ∧
      V_eff_harmonic ℓ k r_min ≤ V_eff_harmonic ℓ k r := by
  intro r_min
  have hs : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have hrm_pos : 0 < r_min := Real.sqrt_pos.mpr (div_pos hℓ hs)
  have hrm2 : r_min ^ 2 = ℓ / Real.sqrt (2 * k) := Real.sq_sqrt (div_pos hℓ hs).le
  have hderiv : 2 * k * r_min - ℓ ^ 2 / r_min ^ 3 = 0 := by
    rw [show 2 * k * r_min - ℓ ^ 2 / r_min ^ 3 =
        (2 * k * (r_min ^ 2) ^ 2 - ℓ ^ 2) / r_min ^ 3 by field_simp [hrm_pos.ne'], hrm2]
    generalize Real.sqrt (2 * k) = s at hs hs2 ⊢
    have hk2 : k = s ^ 2 / 2 := by rw [hs2]; ring
    rw [hk2]; field_simp [hs.ne']; ring
  have hval : V_eff_harmonic ℓ k r_min = Real.sqrt (2 * k) * ℓ := by
    rw [V_eff_harmonic_apply, hrm2]
    generalize Real.sqrt (2 * k) = s at hs hs2 ⊢
    have hk2 : k = s ^ 2 / 2 := by rw [hs2]; ring
    rw [hk2]; field_simp [hℓ.ne', hs.ne']; ring
  have hsub : V_eff_harmonic ℓ k r - Real.sqrt (2 * k) * ℓ =
      (Real.sqrt (2 * k) * r ^ 2 - ℓ) ^ 2 / (2 * r ^ 2) := by
    rw [V_eff_harmonic_apply]
    generalize Real.sqrt (2 * k) = s at hs2 ⊢
    have hk2 : k = s ^ 2 / 2 := by rw [hs2]; ring
    rw [hk2]; field_simp [hr]; ring
  have hle : V_eff_harmonic ℓ k r_min ≤ V_eff_harmonic ℓ k r := by
    rw [hval, ← sub_nonneg, hsub]; exact div_nonneg (sq_nonneg _) (by positivity)
  exact ⟨hrm_pos, hderiv, hval, hsub, hle⟩

/-- Harmonic motion reality identity: `ℰ - V_eff = -(2 k r⁴ - 2 ℰ r² + ℓ²) / (2 r²)`. -/
theorem harmonic_energy_sub_V_eff (ℓ k ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ℰ - V_eff_harmonic ℓ k r = -(2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2) / (2 * r ^ 2) := by
  rw [V_eff_harmonic_apply]; field_simp [hr]; ring

/-- Inner harmonic turning point `r₁ = √((ℰ - √(ℰ² - 2 k ℓ²)) / (2 k))`. -/
noncomputable def r1_harmonic (ℓ k ℰ : ℝ) : ℝ :=
  Real.sqrt ((ℰ - Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2)) / (2 * k))
theorem r1_harmonic_def : r1_harmonic = fun ℓ k ℰ ↦
    Real.sqrt ((ℰ - Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2)) / (2 * k)) := by rfl
@[simp, grind =] theorem r1_harmonic_apply (ℓ k ℰ : ℝ) : r1_harmonic ℓ k ℰ =
    Real.sqrt ((ℰ - Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2)) / (2 * k)) := by rfl

/-- Outer harmonic turning point `r₂ = √((ℰ + √(ℰ² - 2 k ℓ²)) / (2 k))`. -/
noncomputable def r2_harmonic (ℓ k ℰ : ℝ) : ℝ :=
  Real.sqrt ((ℰ + Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2)) / (2 * k))
theorem r2_harmonic_def : r2_harmonic = fun ℓ k ℰ ↦
    Real.sqrt ((ℰ + Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2)) / (2 * k)) := by rfl
@[simp, grind =] theorem r2_harmonic_apply (ℓ k ℰ : ℝ) : r2_harmonic ℓ k ℰ =
    Real.sqrt ((ℰ + Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2)) / (2 * k)) := by rfl

private theorem harmonic_Icc_Ioo_aux {a r₁ r₂ r : ℝ} (ha : 0 < a) (h12 : r₁ < r₂) :
    (0 ≤ a * (r - r₁) * (r₂ - r) ↔ r ∈ Set.Icc r₁ r₂) ∧
      (0 < a * (r - r₁) * (r₂ - r) ↔ r ∈ Set.Ioo r₁ r₂) := by
  rw [mul_assoc, mul_nonneg_iff_of_pos_left ha, mul_pos_iff_of_pos_left ha,
    Set.mem_Icc, Set.mem_Ioo, mul_nonneg_iff, mul_pos_iff]
  refine ⟨⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_nonneg.mpr h1, sub_nonneg.mpr h2⟩⟩,
    ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ Or.inl ⟨sub_pos.mpr h1, sub_pos.mpr h2⟩⟩⟩ <;>
    · rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- Harmonic turning points for `√(2 k) ℓ < ℰ`: ordering, Vieta identities, quartic roots
`±r₁, ±r₂`, effective-potential factorization, and `Icc`/`Ioo` equivalences. -/
theorem harmonic_turningPoints {ℓ k ℰ : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) :
    let r₁ := r1_harmonic ℓ k ℰ
    let r₂ := r2_harmonic ℓ k ℰ
    let r_min := Real.sqrt (ℓ / Real.sqrt (2 * k))
    let Δ := ℰ ^ 2 - 2 * k * ℓ ^ 2
    0 < Δ ∧ 0 < r₁ ∧ r₁ < r_min ∧ r_min < r₂ ∧
      2 * k * r₁ ^ 2 = ℰ - Real.sqrt Δ ∧ 2 * k * r₂ ^ 2 = ℰ + Real.sqrt Δ ∧
      r₁ ^ 2 * r₂ ^ 2 = ℓ ^ 2 / (2 * k) ∧ r₁ ^ 2 + r₂ ^ 2 = ℰ / k ∧
      r₂ ^ 2 - r₁ ^ 2 = Real.sqrt Δ / k ∧
      (∀ r : ℝ, 2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2 =
        2 * k * (r - r₁) * (r + r₁) * (r - r₂) * (r + r₂)) ∧
      (∀ {r : ℝ}, r ≠ 0 →
        ℰ - V_eff_harmonic ℓ k r = (k / r ^ 2) * (r ^ 2 - r₁ ^ 2) * (r₂ ^ 2 - r ^ 2)) ∧
      (∀ {r : ℝ}, 0 < r → (0 ≤ ℰ - V_eff_harmonic ℓ k r ↔ r ∈ Set.Icc r₁ r₂)) ∧
      (∀ {r : ℝ}, 0 < r → (0 < ℰ - V_eff_harmonic ℓ k r ↔ r ∈ Set.Ioo r₁ r₂)) := by
  intro r₁ r₂ r_min Δ
  have hs : 0 < Real.sqrt (2 * k) := Real.sqrt_pos.mpr (by positivity)
  have hs2 : Real.sqrt (2 * k) ^ 2 = 2 * k := Real.sq_sqrt (by positivity)
  have hm_pos : 0 < Real.sqrt (2 * k) * ℓ := mul_pos hs hℓ
  have hEpos : 0 < ℰ := hm_pos.trans hE
  have hm2 : (Real.sqrt (2 * k) * ℓ) ^ 2 = 2 * k * ℓ ^ 2 := by rw [mul_pow, hs2]
  have hΔ : 0 < Δ := by
    have hlt : (Real.sqrt (2 * k) * ℓ) ^ 2 < ℰ ^ 2 := sq_lt_sq' (by linarith) hE
    dsimp only [Δ]; linarith
  have hsqrt_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hsqrt_lt : Real.sqrt Δ < ℰ := by
    rw [Real.sqrt_lt' hEpos]; dsimp only [Δ]; linarith [mul_pos hk (pow_pos hℓ 2)]
  have h1sq : r₁ ^ 2 = (ℰ - Real.sqrt Δ) / (2 * k) :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hsqrt_lt.le) (by positivity))
  have h2sq : r₂ ^ 2 = (ℰ + Real.sqrt Δ) / (2 * k) :=
    Real.sq_sqrt (div_nonneg (by linarith) (by positivity))
  have hr1_pos : 0 < r₁ := Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hsqrt_lt) (by positivity))
  have hr2_pos : 0 < r₂ := Real.sqrt_pos.mpr (div_pos (by linarith) (by positivity))
  have hrm_pos : 0 < r_min := Real.sqrt_pos.mpr (div_pos hℓ hs)
  have hrm2 : r_min ^ 2 = ℓ / Real.sqrt (2 * k) := Real.sq_sqrt (div_pos hℓ hs).le
  have h2k_rmin : 2 * k * r_min ^ 2 = Real.sqrt (2 * k) * ℓ := by
    rw [hrm2]; field_simp [hs.ne']; rw [hs2]
  have h2kr1 : 2 * k * r₁ ^ 2 = ℰ - Real.sqrt Δ := by rw [h1sq]; field_simp [hk.ne']
  have h2kr2 : 2 * k * r₂ ^ 2 = ℰ + Real.sqrt Δ := by rw [h2sq]; field_simp [hk.ne']
  have hlt1 : r₁ < r_min := by
    rw [← sq_lt_sq₀ hr1_pos.le hrm_pos.le]
    have hlt_sq : ℰ - Real.sqrt (2 * k) * ℓ < Real.sqrt Δ := by
      rw [← sq_lt_sq₀ (sub_nonneg.mpr hE.le) hsqrt_pos.le, Real.sq_sqrt hΔ.le]
      dsimp only [Δ]; nlinarith [hm2, hm_pos]
    nlinarith
  have hlt2 : r_min < r₂ := by rw [← sq_lt_sq₀ hrm_pos.le hr2_pos.le]; nlinarith
  have hprod : r₁ ^ 2 * r₂ ^ 2 = ℓ ^ 2 / (2 * k) := by
    rw [h1sq, h2sq]; field_simp [hk.ne']
    calc (ℰ - Real.sqrt Δ) * (ℰ + Real.sqrt Δ) = ℰ ^ 2 - Real.sqrt Δ ^ 2 := by ring
      _ = 2 * k * ℓ ^ 2 := by rw [Real.sq_sqrt hΔ.le]; dsimp only [Δ]; ring
  have hsum : r₁ ^ 2 + r₂ ^ 2 = ℰ / k := by rw [h1sq, h2sq]; field_simp [hk.ne']; ring
  have hdiff : r₂ ^ 2 - r₁ ^ 2 = Real.sqrt Δ / k := by rw [h1sq, h2sq]; field_simp [hk.ne']; ring
  have hpoly : ∀ r : ℝ, 2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2 =
      2 * k * (r - r₁) * (r + r₁) * (r - r₂) * (r + r₂) := fun r ↦ by
    have hfac : 2 * k * (r - r₁) * (r + r₁) * (r - r₂) * (r + r₂) =
        2 * k * r ^ 4 - 2 * k * (r₁ ^ 2 + r₂ ^ 2) * r ^ 2 + 2 * k * (r₁ ^ 2 * r₂ ^ 2) := by ring
    rw [hfac, hsum, hprod]; field_simp [hk.ne']
  have hEV : ∀ {r : ℝ}, r ≠ 0 →
      ℰ - V_eff_harmonic ℓ k r = (k / r ^ 2) * (r ^ 2 - r₁ ^ 2) * (r₂ ^ 2 - r ^ 2) :=
    fun {r} hr ↦ by rw [harmonic_energy_sub_V_eff ℓ k ℰ hr, hpoly r]; field_simp [hr]; ring
  refine ⟨hΔ, hr1_pos, hlt1, hlt2, h2kr1, h2kr2, hprod, hsum, hdiff, hpoly, hEV,
    fun {r} hr ↦ ?_, fun {r} hr ↦ ?_⟩ <;>
    · rw [hEV hr.ne', show (k / r ^ 2) * (r ^ 2 - r₁ ^ 2) * (r₂ ^ 2 - r ^ 2) =
        (k * (r + r₁) * (r₂ + r) / r ^ 2) * (r - r₁) * (r₂ - r) by ring]
      first
      | exact (harmonic_Icc_Ioo_aux (by positivity) (hlt1.trans hlt2)).1
      | exact (harmonic_Icc_Ioo_aux (by positivity) (hlt1.trans hlt2)).2

private theorem harmonic_rel {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ)
    (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    0 < r1_harmonic ℓ k ℰ ∧ 0 < r2_harmonic ℓ k ℰ ∧ 0 < r ∧
      r1_harmonic ℓ k ℰ ^ 2 < r ^ 2 ∧ r ^ 2 < r2_harmonic ℓ k ℰ ^ 2 ∧
      2 * ℰ - 2 * k * r1_harmonic ℓ k ℰ ^ 2 = 2 * k * r2_harmonic ℓ k ℰ ^ 2 ∧
      2 * ℰ - 2 * k * r2_harmonic ℓ k ℰ ^ 2 = 2 * k * r1_harmonic ℓ k ℰ ^ 2 ∧
      ℓ ^ 2 = 2 * k * r1_harmonic ℓ k ℰ ^ 2 * r2_harmonic ℓ k ℰ ^ 2 ∧
      Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) =
        k * (r2_harmonic ℓ k ℰ ^ 2 - r1_harmonic ℓ k ℰ ^ 2) := by
  obtain ⟨_, hr1, hlt1, hlt2, _, _, hprod, hsum, hdiff, _⟩ := harmonic_turningPoints hk hℓ hE
  have hr_pos : 0 < r := hr1.trans hr.1
  have hr2 : 0 < r2_harmonic ℓ k ℰ := (hr1.trans hlt1).trans hlt2
  field_simp [hk.ne'] at hsum hprod hdiff
  exact ⟨hr1, hr2, hr_pos, (sq_lt_sq₀ hr1.le hr_pos.le).mpr hr.1,
    (sq_lt_sq₀ hr_pos.le hr2.le).mpr hr.2, by linarith, by linarith, by linarith, by linarith⟩

/-- ODE coefficients `P₁` and `P₂` for the isotropic harmonic oscillator. -/
theorem odeP1_P2_harmonic {ℓ k ℰ r : ℝ} (hr : r ≠ 0)
    (hQ : 2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2 ≠ 0) :
    odeP1 (V_eff_harmonic ℓ k) (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3) ℰ r =
        -1 / r + 6 * r * (2 * k * r ^ 2 - ℰ) / (2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2) ∧
      odeP2 (V_eff_harmonic ℓ k) (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3)
        (fun ρ ↦ 2 * k + 3 * ℓ ^ 2 / ρ ^ 4) ℰ ℓ r =
        6 * k * r ^ 2 / (2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2) := by
  rw [odeP1_apply, odeP2_apply, harmonic_energy_sub_V_eff ℓ k ℰ hr, div_add_div _ _ hr hQ]
  have hEV : -(2 * k * r ^ 4 - 2 * ℰ * r ^ 2 + ℓ ^ 2) / (2 * r ^ 2) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr hQ) (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))
  refine ⟨(div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero hr) hEV)
      (mul_ne_zero hr hQ)).mpr ?_,
    (div_eq_div_iff (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 4 hr)) hEV) hQ).mpr
      ?_⟩ <;> { field_simp [hr]; ring }

/-- First particular harmonic solution `h₁(r) = 1 / √(r² - r₁²)`. -/
noncomputable def h1_harmonic (r₁ r : ℝ) : ℝ := 1 / Real.sqrt (r ^ 2 - r₁ ^ 2)
theorem h1_harmonic_def : h1_harmonic = fun r₁ r ↦ 1 / Real.sqrt (r ^ 2 - r₁ ^ 2) := by rfl
@[simp, grind =] theorem h1_harmonic_apply (r₁ r : ℝ) :
    h1_harmonic r₁ r = 1 / Real.sqrt (r ^ 2 - r₁ ^ 2) := by rfl

/-- Second particular harmonic solution `h₂(r) = 1 / √(r₂² - r²)`. -/
noncomputable def h2_harmonic (r₂ r : ℝ) : ℝ := 1 / Real.sqrt (r₂ ^ 2 - r ^ 2)
theorem h2_harmonic_def : h2_harmonic = fun r₂ r ↦ 1 / Real.sqrt (r₂ ^ 2 - r ^ 2) := by rfl
@[simp, grind =] theorem h2_harmonic_apply (r₂ r : ℝ) :
    h2_harmonic r₂ r = 1 / Real.sqrt (r₂ ^ 2 - r ^ 2) := by rfl

private theorem hasDerivAt_h1_harmonic {r₁ r : ℝ} (hrr : r₁ ^ 2 < r ^ 2) :
    let h' : ℝ → ℝ := fun ρ ↦ -ρ / ((ρ ^ 2 - r₁ ^ 2) * Real.sqrt (ρ ^ 2 - r₁ ^ 2))
    let h'' : ℝ := (2 * r ^ 2 + r₁ ^ 2) / ((r ^ 2 - r₁ ^ 2) ^ 2 * Real.sqrt (r ^ 2 - r₁ ^ 2))
    HasDerivAt (h1_harmonic r₁) (h' r) r ∧ HasDerivAt h' h'' r := by
  intro h' h''
  have hsub : 0 < r ^ 2 - r₁ ^ 2 := sub_pos.mpr hrr
  have hs : Real.sqrt (r ^ 2 - r₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hsq : Real.sqrt (r ^ 2 - r₁ ^ 2) ^ 2 = r ^ 2 - r₁ ^ 2 := Real.sq_sqrt hsub.le
  have hd_in : HasDerivAt (fun ρ ↦ ρ ^ 2 - r₁ ^ 2) (2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).sub_const (r₁ ^ 2)
  have hd_rt : HasDerivAt (fun ρ ↦ Real.sqrt (ρ ^ 2 - r₁ ^ 2))
      (r / Real.sqrt (r ^ 2 - r₁ ^ 2)) r :=
    ((Real.hasDerivAt_sqrt hsub.ne').comp r hd_in).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · refine (((hasDerivAt_const r (1 : ℝ)).div hd_rt hs).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ (h1_harmonic_apply r₁ ρ).symm)).congr_deriv ?_
    dsimp only [h']; generalize Real.sqrt (r ^ 2 - r₁ ^ 2) = s at hs hsq ⊢
    field_simp [hs]; rw [hsq]; ring
  · refine (((hasDerivAt_id r).neg).div (hd_in.mul hd_rt)
      (mul_ne_zero hsub.ne' hs)).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, Pi.neg_apply, h'']
    have hdne : r ^ 2 - r₁ ^ 2 ≠ 0 := hsub.ne'
    generalize Real.sqrt (r ^ 2 - r₁ ^ 2) = s at hs hsq ⊢
    generalize hdeq : r ^ 2 - r₁ ^ 2 = d at hdne hsq ⊢
    field_simp [hdne, hs]; rw [hsq, ← hdeq]; ring

private theorem hasDerivAt_h2_harmonic {r₂ r : ℝ} (hrr : r ^ 2 < r₂ ^ 2) :
    let h' : ℝ → ℝ := fun ρ ↦ ρ / ((r₂ ^ 2 - ρ ^ 2) * Real.sqrt (r₂ ^ 2 - ρ ^ 2))
    let h'' : ℝ := (2 * r ^ 2 + r₂ ^ 2) / ((r₂ ^ 2 - r ^ 2) ^ 2 * Real.sqrt (r₂ ^ 2 - r ^ 2))
    HasDerivAt (h2_harmonic r₂) (h' r) r ∧ HasDerivAt h' h'' r := by
  intro h' h''
  have hsub : 0 < r₂ ^ 2 - r ^ 2 := sub_pos.mpr hrr
  have hs : Real.sqrt (r₂ ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
  have hsq : Real.sqrt (r₂ ^ 2 - r ^ 2) ^ 2 = r₂ ^ 2 - r ^ 2 := Real.sq_sqrt hsub.le
  have hd_in : HasDerivAt (fun ρ ↦ r₂ ^ 2 - ρ ^ 2) (-2 * r) r := by
    simpa using (hasDerivAt_pow 2 r).const_sub (r₂ ^ 2)
  have hd_rt : HasDerivAt (fun ρ ↦ Real.sqrt (r₂ ^ 2 - ρ ^ 2))
      (-r / Real.sqrt (r₂ ^ 2 - r ^ 2)) r :=
    ((Real.hasDerivAt_sqrt hsub.ne').comp r hd_in).congr_deriv (by ring)
  refine ⟨?_, ?_⟩
  · refine (((hasDerivAt_const r (1 : ℝ)).div hd_rt hs).congr_of_eventuallyEq
      (.of_forall fun ρ ↦ (h2_harmonic_apply r₂ ρ).symm)).congr_deriv ?_
    dsimp only [h']; generalize Real.sqrt (r₂ ^ 2 - r ^ 2) = s at hs hsq ⊢
    field_simp [hs]; rw [hsq]; ring
  · refine ((hasDerivAt_id r).div (hd_in.mul hd_rt) (mul_ne_zero hsub.ne' hs)).congr_deriv ?_
    simp only [Pi.mul_apply, id_eq, h'']
    have hdne : r₂ ^ 2 - r ^ 2 ≠ 0 := hsub.ne'
    generalize Real.sqrt (r₂ ^ 2 - r ^ 2) = s at hs hsq ⊢
    generalize hdeq : r₂ ^ 2 - r ^ 2 = d at hdne hsq ⊢
    field_simp [hdne, hs]; rw [hsq, ← hdeq]; ring

/-- First-branch harmonic radial function `g₁(r) = c₁ (2 ℰ - 2 k r₁²) √(r² - r₁²) / r²`. -/
noncomputable def g1_harmonic (c₁ ℓ k ℰ r : ℝ) : ℝ :=
  c₁ * (2 * ℰ - 2 * k * r1_harmonic ℓ k ℰ ^ 2) * Real.sqrt (r ^ 2 - r1_harmonic ℓ k ℰ ^ 2) / r ^ 2
theorem g1_harmonic_def : g1_harmonic = fun c₁ ℓ k ℰ r ↦
    c₁ * (2 * ℰ - 2 * k * r1_harmonic ℓ k ℰ ^ 2) *
      Real.sqrt (r ^ 2 - r1_harmonic ℓ k ℰ ^ 2) / r ^ 2 := by rfl
@[simp, grind =] theorem g1_harmonic_apply (c₁ ℓ k ℰ r : ℝ) : g1_harmonic c₁ ℓ k ℰ r =
    c₁ * (2 * ℰ - 2 * k * r1_harmonic ℓ k ℰ ^ 2) *
      Real.sqrt (r ^ 2 - r1_harmonic ℓ k ℰ ^ 2) / r ^ 2 := by rfl

theorem gFromH_h1_eq_g1_harmonic (c₁ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₁ := r1_harmonic ℓ k ℰ
    gFromH (V_eff_harmonic ℓ k) (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3) ℰ
      (fun ρ ↦ c₁ * h1_harmonic r₁ ρ)
      (fun ρ ↦ c₁ * (-ρ / ((ρ ^ 2 - r₁ ^ 2) * Real.sqrt (ρ ^ 2 - r₁ ^ 2)))) r =
      g1_harmonic c₁ ℓ k ℰ r := by
  intro r₁
  obtain ⟨_, _, hr_pos, hrr, _, h2kr2, _, hℓ2, _⟩ := harmonic_rel hk hℓ hE hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEV, _⟩ := harmonic_turningPoints hk hℓ hE
  have hd : 0 < r ^ 2 - r₁ ^ 2 := sub_pos.mpr hrr
  have hs : Real.sqrt (r ^ 2 - r₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsq : Real.sqrt (r ^ 2 - r₁ ^ 2) ^ 2 = r ^ 2 - r₁ ^ 2 := Real.sq_sqrt hd.le
  rw [gFromH_apply, g1_harmonic_apply, h1_harmonic_apply, hEV hr_pos.ne', h2kr2, hℓ2]
  have hdne : r ^ 2 - r₁ ^ 2 ≠ 0 := hd.ne'
  generalize Real.sqrt (r ^ 2 - r₁ ^ 2) = s at hs hsq ⊢
  generalize hdeq : r ^ 2 - r₁ ^ 2 = d at hdne hsq ⊢
  field_simp [hr_pos.ne', hs, hdne]; rw [hsq, ← hdeq]; ring

theorem g1_harmonic_e1_e2 (c₁ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₁ := r1_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ := 2 * k * r - ℓ ^ 2 / r ^ 3
    let h : ℝ → ℝ := fun ρ ↦ c₁ * h1_harmonic r₁ ρ
    let h' : ℝ := c₁ * (-r / ((r ^ 2 - r₁ ^ 2) * Real.sqrt (r ^ 2 - r₁ ^ 2)))
    let g' : ℝ := c₁ * (2 * ℰ - 2 * k * r₁ ^ 2) *
      ((r / Real.sqrt (r ^ 2 - r₁ ^ 2)) * r ^ 2 - Real.sqrt (r ^ 2 - r₁ ^ 2) * (2 * r)) / r ^ 4
    HasDerivAt (g1_harmonic c₁ ℓ k ℰ) g' r ∧
      HasDerivAt (fun ρ ↦ ρ * g1_harmonic c₁ ℓ k ℰ ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      (2 * (ℰ - V_eff r) * h' - V_eff' * h r + g1_harmonic c₁ ℓ k ℰ r / r = 0) ∧
      ((g1_harmonic c₁ ℓ k ℰ r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro r₁ V_eff V_eff' h h' g'
  obtain ⟨_, _, hr_pos, hrr, _, h2kr2, _, hℓ2, _⟩ := harmonic_rel hk hℓ hE hr
  have hd : 0 < r ^ 2 - r₁ ^ 2 := sub_pos.mpr hrr
  have hs : Real.sqrt (r ^ 2 - r₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsq : Real.sqrt (r ^ 2 - r₁ ^ 2) ^ 2 = r ^ 2 - r₁ ^ 2 := Real.sq_sqrt hd.le
  have hd_rt : HasDerivAt (fun ρ ↦ Real.sqrt (ρ ^ 2 - r₁ ^ 2))
      (r / Real.sqrt (r ^ 2 - r₁ ^ 2)) r :=
    ((Real.hasDerivAt_sqrt hd.ne').comp r
      (by simpa using (hasDerivAt_pow 2 r).sub_const (r₁ ^ 2))).congr_deriv (by ring)
  have hg : HasDerivAt (g1_harmonic c₁ ℓ k ℰ) g' r := by
    refine (((hd_rt.const_mul (c₁ * (2 * ℰ - 2 * k * r₁ ^ 2))).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr_pos.ne')).congr_of_eventuallyEq
        (.of_forall fun ρ ↦ (g1_harmonic_apply c₁ ℓ k ℰ ρ).symm)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, g']
    generalize Real.sqrt (r ^ 2 - r₁ ^ 2) = s at hs hsq ⊢; field_simp [hr_pos.ne', hs]
  have hrg : HasDerivAt (fun ρ ↦ ρ * g1_harmonic c₁ ℓ k ℰ ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    refine ((hasDerivAt_id r).mul hg).congr_deriv ?_
    simp only [id_eq, one_mul, g1_harmonic_apply, g', h, h1_harmonic_apply]
    rw [h2kr2, hℓ2]; generalize Real.sqrt (r ^ 2 - r₁ ^ 2) = s at hs hsq ⊢
    field_simp [hr_pos.ne', hs]; rw [hsq]; ring
  have he1 : 2 * (ℰ - V_eff r) * h' - V_eff' * h r + g1_harmonic c₁ ℓ k ℰ r / r = 0 := by
    rw [← gFromH_h1_eq_g1_harmonic c₁ hk hℓ hE hr]
    exact e1_gFromH (V_eff_harmonic ℓ k) (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3) h
      (fun ρ ↦ c₁ * (-ρ / ((ρ ^ 2 - r₁ ^ 2) * Real.sqrt (ρ ^ 2 - r₁ ^ 2)))) ℰ hr_pos.ne'
  have he2 : (g1_harmonic c₁ ℓ k ℰ r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0 := by
    have heq := hrg.unique ((hasDerivAt_id r).mul hg); simp only [id_eq] at heq; linarith
  exact ⟨hg, hrg, he1, he2⟩

/-- First harmonic solution `h₁(r)` solves `(equah)` on `(r₁, r₂)`. -/
theorem harmonic_h1_solves_equah {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ)
    (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₁ := r1_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ → ℝ := fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3
    let V_eff'' : ℝ → ℝ := fun ρ ↦ 2 * k + 3 * ℓ ^ 2 / ρ ^ 4
    let h' : ℝ → ℝ := fun ρ ↦ -ρ / ((ρ ^ 2 - r₁ ^ 2) * Real.sqrt (ρ ^ 2 - r₁ ^ 2))
    let h'' : ℝ := (2 * r ^ 2 + r₁ ^ 2) / ((r ^ 2 - r₁ ^ 2) ^ 2 * Real.sqrt (r ^ 2 - r₁ ^ 2))
    h'' + odeP1 V_eff V_eff' ℰ r * h' r +
      odeP2 V_eff V_eff' V_eff'' ℰ ℓ r * h1_harmonic r₁ r = 0 := by
  intro r₁ V_eff V_eff' V_eff'' h' h''
  obtain ⟨_, _, hr_pos, hrr, _⟩ := harmonic_rel hk hℓ hE hr
  have hEV : ℰ - V_eff r ≠ 0 :=
    ((harmonic_turningPoints hk hℓ hE).2.2.2.2.2.2.2.2.2.2.2.2 hr_pos).mpr hr |>.ne'
  obtain ⟨hh, hh'⟩ := hasDerivAt_h1_harmonic hrr
  obtain ⟨_, hrg, _⟩ := g1_harmonic_e1_e2 1 hk hℓ hE hr
  have hev : (fun ρ ↦ ρ * gFromH V_eff V_eff' ℰ (h1_harmonic r₁) h' ρ) =ᶠ[nhds r]
      (fun ρ ↦ ρ * g1_harmonic 1 ℓ k ℰ ρ) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
      have hEq := gFromH_h1_eq_g1_harmonic 1 hk hℓ hE hρ
      simp only [one_mul] at hEq
      exact congrArg (ρ * ·) hEq
  have hrg' : HasDerivAt (fun ρ ↦ ρ * gFromH V_eff V_eff' ℰ (h1_harmonic r₁) h' ρ)
      (ℓ ^ 2 / r ^ 2 * h1_harmonic r₁ r) r :=
    (hrg.congr_of_eventuallyEq hev).congr_deriv (by simp only [one_mul]; dsimp only [r₁])
  exact (equah_iff_e1_e2 (h'' := fun _ ↦ h'') hr_pos.ne' hEV
    (hasDerivAt_V_eff_harmonic ℓ k hr_pos.ne') (hasDerivAt_V_eff_harmonic' ℓ k hr_pos.ne')
    (by dsimp only [r₁, h']; exact hh) (by dsimp only [r₁, h', h'']; exact hh') hrg').mp
    ⟨e1_gFromH V_eff V_eff' (h1_harmonic r₁) h' ℰ hr_pos.ne', by ring⟩

/-- Conservation of the first harmonic LRL branch along an isotropic harmonic orbit. -/
theorem hasDerivAt_genLRL_harmonic1_zero {m c₁ ℓ k ℰ : ℝ} (hm : m ≠ 0) (hk : 0 < k)
    (hℓ0 : 0 < ℓ) (hE_bound : Real.sqrt (2 * k) * ℓ < ℰ) {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt_mem : ‖r t‖ ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ))
    (hNL : m • r'' t = (-2 * k * m) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_harmonic ℓ k ‖r t‖ = ℰ) :
    HasDerivAt (fun s ↦ genLRL (g1_harmonic c₁ ℓ k ℰ)
      (fun ρ ↦ c₁ * h1_harmonic (r1_harmonic ℓ k ℰ) ρ) (r s) (r' s)) 0 t := by
  obtain ⟨_, _, hpos, hrr, _⟩ := harmonic_rel hk hℓ0 hE_bound hrt_mem
  have hrt : r t ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hh := (hasDerivAt_h1_harmonic hrr).1.const_mul c₁
  have hcd := g1_harmonic_e1_e2 c₁ hk hℓ0 hE_bound hrt_mem
  refine hasDerivAt_genLRL_zero (f := fun ρ ↦ -2 * k * m * ρ) hm hr hr' hrt ?_ hℓ
    (by field_simp [hpos.ne', hm]; ring) hE hcd.1 (hh.congr_deriv (by ring)) hcd.2.2.1 hcd.2.2.2
  rw [hNL]; congr 1; field_simp [hpos.ne']

/-- Squared modulus of the first harmonic LRL branch: `4 k c₁² r₂² √(ℰ² - 2 k ℓ²)`. -/
theorem norm_sq_genLRL_harmonic1 (c₁ : ℝ) {ℓ k ℰ : ℝ} (hk : 0 < k) (hℓ0 : 0 < ℓ)
    (hE_bound : Real.sqrt (2 * k) * ℓ < ℰ) {r r' : Vec3}
    (hrt_mem : ‖r‖ ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ))
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_harmonic ℓ k ‖r‖ = ℰ) :
    ‖genLRL (g1_harmonic c₁ ℓ k ℰ) (fun ρ ↦ c₁ * h1_harmonic (r1_harmonic ℓ k ℰ) ρ) r r'‖ ^ 2 =
      4 * k * c₁ ^ 2 * r2_harmonic ℓ k ℰ ^ 2 * Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) := by
  obtain ⟨_, _, hn, hrr, _, h2kr2, _, hℓ2, hrt⟩ := harmonic_rel hk hℓ0 hE_bound hrt_mem
  have hEV := (harmonic_turningPoints hk hℓ0 hE_bound).2.2.2.2.2.2.2.2.2.2.1 hn.ne'
  have hd : 0 < ‖r‖ ^ 2 - r1_harmonic ℓ k ℰ ^ 2 := sub_pos.mpr hrr
  rw [norm_sq_genLRL_energy _ _ (V_eff_harmonic ℓ k) hℓ hE, g1_harmonic_apply, h1_harmonic_apply,
    hEV, hrt, h2kr2, hℓ2]
  simp only [div_pow, mul_pow, one_pow, Real.sq_sqrt hd.le]
  field_simp [hn.ne', hd.ne']; ring

/-- Polar trajectory for the first harmonic branch:
`‖r‖ = r₁ / √(1 - B₁ cos² φ)` with `B₁ = 2 √(ℰ² - 2 k ℓ²) / (ℰ + √(ℰ² - 2 k ℓ²))`. -/
theorem harmonic1_trajectory {c₁ ℓ k ℰ φ : ℝ} {r r' : Vec3} (hc₁ : c₁ ≠ 0) (hk : 0 < k)
    (hℓ0 : 0 < ℓ) (hE_bound : Real.sqrt (2 * k) * ℓ < ℰ)
    (hrt_mem : ‖r‖ ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ))
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_harmonic ℓ k ‖r‖ = ℰ)
    (hφ : ⟪genLRL (g1_harmonic c₁ ℓ k ℰ)
        (fun ρ ↦ c₁ * h1_harmonic (r1_harmonic ℓ k ℰ) ρ) r r', r⟫_ℝ =
      ‖genLRL (g1_harmonic c₁ ℓ k ℰ)
        (fun ρ ↦ c₁ * h1_harmonic (r1_harmonic ℓ k ℰ) ρ) r r'‖ * ‖r‖ * Real.cos φ) :
    let r₁ := r1_harmonic ℓ k ℰ
    let Δ := ℰ ^ 2 - 2 * k * ℓ ^ 2
    let B₁ := 2 * Real.sqrt Δ / (ℰ + Real.sqrt Δ)
    0 < B₁ ∧ B₁ < 1 ∧ 0 < 1 - B₁ * Real.cos φ ^ 2 ∧
      ‖r‖ = r₁ / Real.sqrt (1 - B₁ * Real.cos φ ^ 2) := by
  intro r₁ Δ B₁
  obtain ⟨hr1, hr2, hn, hrr, _, h2kr2_eq, _⟩ := harmonic_rel hk hℓ0 hE_bound hrt_mem
  obtain ⟨hΔ, _, _, _, _, h2kr2, _⟩ := harmonic_turningPoints hk hℓ0 hE_bound
  have hs_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hEpos : 0 < ℰ := (mul_pos (Real.sqrt_pos.mpr (by positivity)) hℓ0).trans hE_bound
  have hs_lt : Real.sqrt Δ < ℰ := by
    rw [Real.sqrt_lt' hEpos]; dsimp only [Δ]; nlinarith [pow_pos hℓ0 2]
  have hB1_pos : 0 < B₁ := div_pos (by positivity) (by linarith)
  have hB1_lt : B₁ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have hden_pos : 0 < 1 - B₁ * Real.cos φ ^ 2 := by
    have := mul_le_mul_of_nonneg_left (Real.cos_sq_le_one φ) hB1_pos.le; linarith
  have horb := genLRL_orbit_eq (g1_harmonic c₁ ℓ k ℰ) (fun ρ ↦ c₁ * h1_harmonic r₁ ρ)
    (norm_ne_zero_iff.mp hn.ne') hφ
  have hsq_eq := congrArg (· ^ 2) horb
  rw [div_pow, mul_pow, norm_sq_genLRL_harmonic1 c₁ hk hℓ0 hE_bound hrt_mem hℓ hE,
    g1_harmonic_apply, div_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_pos.mpr hrr).le,
    h2kr2_eq] at hsq_eq
  have hB1_r2 : B₁ = Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) / (k * r2_harmonic ℓ k ℰ ^ 2) := by
    dsimp only [B₁, Δ]; rw [← h2kr2]; field_simp [hk.ne', hr2.ne']
  have hsq_id : ‖r‖ ^ 2 * (1 - B₁ * Real.cos φ ^ 2) = r₁ ^ 2 := by
    rw [hB1_r2]
    have h4 : 4 * (‖r‖ ^ 2 * (1 - Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) /
        (k * r2_harmonic ℓ k ℰ ^ 2) * Real.cos φ ^ 2) - r₁ ^ 2) = 0 := by
      field_simp [hn.ne', hc₁, hk.ne', hr2.ne'] at hsq_eq ⊢; linear_combination -hsq_eq
    linarith
  have hsq_norm : ‖r‖ ^ 2 = (r₁ / Real.sqrt (1 - B₁ * Real.cos φ ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hden_pos.le, ← hsq_id]; field_simp [hden_pos.ne']
  exact ⟨hB1_pos, hB1_lt, hden_pos,
    (sq_eq_sq₀ hn.le (div_nonneg hr1.le (Real.sqrt_nonneg _))).mp hsq_norm⟩

-- Repaired second harmonic branch (source line 630 has a missing leading minus sign).
/-- Second-branch harmonic radial function (repaired sign):
`g₂(r) = -c₂ (2 ℰ - 2 k r₂²) √(r₂² - r²) / r²`. -/
noncomputable def g2_harmonic (c₂ ℓ k ℰ r : ℝ) : ℝ :=
  -c₂ * (2 * ℰ - 2 * k * r2_harmonic ℓ k ℰ ^ 2) *
    Real.sqrt (r2_harmonic ℓ k ℰ ^ 2 - r ^ 2) / r ^ 2
theorem g2_harmonic_def : g2_harmonic = fun c₂ ℓ k ℰ r ↦
    -c₂ * (2 * ℰ - 2 * k * r2_harmonic ℓ k ℰ ^ 2) *
      Real.sqrt (r2_harmonic ℓ k ℰ ^ 2 - r ^ 2) / r ^ 2 := by rfl
@[simp, grind =] theorem g2_harmonic_apply (c₂ ℓ k ℰ r : ℝ) : g2_harmonic c₂ ℓ k ℰ r =
    -c₂ * (2 * ℰ - 2 * k * r2_harmonic ℓ k ℰ ^ 2) *
      Real.sqrt (r2_harmonic ℓ k ℰ ^ 2 - r ^ 2) / r ^ 2 := by rfl

theorem gFromH_h2_eq_g2_harmonic (c₂ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₂ := r2_harmonic ℓ k ℰ
    gFromH (V_eff_harmonic ℓ k) (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3) ℰ
      (fun ρ ↦ c₂ * h2_harmonic r₂ ρ)
      (fun ρ ↦ c₂ * (ρ / ((r₂ ^ 2 - ρ ^ 2) * Real.sqrt (r₂ ^ 2 - ρ ^ 2)))) r =
      g2_harmonic c₂ ℓ k ℰ r := by
  intro r₂
  obtain ⟨_, _, hr_pos, _, hrr, _, h2kr1, hℓ2, _⟩ := harmonic_rel hk hℓ hE hr
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hEV, _⟩ := harmonic_turningPoints hk hℓ hE
  have hd : 0 < r₂ ^ 2 - r ^ 2 := sub_pos.mpr hrr
  have hs : Real.sqrt (r₂ ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsq : Real.sqrt (r₂ ^ 2 - r ^ 2) ^ 2 = r₂ ^ 2 - r ^ 2 := Real.sq_sqrt hd.le
  rw [gFromH_apply, g2_harmonic_apply, h2_harmonic_apply, hEV hr_pos.ne', h2kr1, hℓ2]
  have hdne : r₂ ^ 2 - r ^ 2 ≠ 0 := hd.ne'
  generalize Real.sqrt (r₂ ^ 2 - r ^ 2) = s at hs hsq ⊢
  generalize hdeq : r₂ ^ 2 - r ^ 2 = d at hdne hsq ⊢
  field_simp [hr_pos.ne', hs, hdne]; rw [hsq, ← hdeq]; ring

theorem g2_harmonic_e1_e2 (c₂ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₂ := r2_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ := 2 * k * r - ℓ ^ 2 / r ^ 3
    let h : ℝ → ℝ := fun ρ ↦ c₂ * h2_harmonic r₂ ρ
    let h' : ℝ := c₂ * (r / ((r₂ ^ 2 - r ^ 2) * Real.sqrt (r₂ ^ 2 - r ^ 2)))
    let g' : ℝ := -c₂ * (2 * ℰ - 2 * k * r₂ ^ 2) *
      ((-r / Real.sqrt (r₂ ^ 2 - r ^ 2)) * r ^ 2 - Real.sqrt (r₂ ^ 2 - r ^ 2) * (2 * r)) / r ^ 4
    HasDerivAt (g2_harmonic c₂ ℓ k ℰ) g' r ∧
      HasDerivAt (fun ρ ↦ ρ * g2_harmonic c₂ ℓ k ℰ ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      (2 * (ℰ - V_eff r) * h' - V_eff' * h r + g2_harmonic c₂ ℓ k ℰ r / r = 0) ∧
      ((g2_harmonic c₂ ℓ k ℰ r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro r₂ V_eff V_eff' h h' g'
  obtain ⟨_, _, hr_pos, _, hrr, _, h2kr1, hℓ2, _⟩ := harmonic_rel hk hℓ hE hr
  have hd : 0 < r₂ ^ 2 - r ^ 2 := sub_pos.mpr hrr
  have hs : Real.sqrt (r₂ ^ 2 - r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hsq : Real.sqrt (r₂ ^ 2 - r ^ 2) ^ 2 = r₂ ^ 2 - r ^ 2 := Real.sq_sqrt hd.le
  have hd_rt : HasDerivAt (fun ρ ↦ Real.sqrt (r₂ ^ 2 - ρ ^ 2))
      (-r / Real.sqrt (r₂ ^ 2 - r ^ 2)) r :=
    ((Real.hasDerivAt_sqrt hd.ne').comp r
      (by simpa using (hasDerivAt_pow 2 r).const_sub (r₂ ^ 2))).congr_deriv (by ring)
  have hg : HasDerivAt (g2_harmonic c₂ ℓ k ℰ) g' r := by
    refine (((hd_rt.const_mul (-c₂ * (2 * ℰ - 2 * k * r₂ ^ 2))).div (hasDerivAt_pow 2 r)
      (pow_ne_zero 2 hr_pos.ne')).congr_of_eventuallyEq
        (.of_forall fun ρ ↦ (g2_harmonic_apply c₂ ℓ k ℰ ρ).symm)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, g']
    generalize Real.sqrt (r₂ ^ 2 - r ^ 2) = s at hs hsq ⊢; field_simp [hr_pos.ne', hs]; ring
  have hrg : HasDerivAt (fun ρ ↦ ρ * g2_harmonic c₂ ℓ k ℰ ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    refine ((hasDerivAt_id r).mul hg).congr_deriv ?_
    simp only [id_eq, one_mul, g2_harmonic_apply, g', h, h2_harmonic_apply]
    rw [h2kr1, hℓ2]; generalize Real.sqrt (r₂ ^ 2 - r ^ 2) = s at hs hsq ⊢
    field_simp [hr_pos.ne', hs]; rw [hsq]; ring
  have he1 : 2 * (ℰ - V_eff r) * h' - V_eff' * h r + g2_harmonic c₂ ℓ k ℰ r / r = 0 := by
    rw [← gFromH_h2_eq_g2_harmonic c₂ hk hℓ hE hr]
    exact e1_gFromH (V_eff_harmonic ℓ k) (fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3) h
      (fun ρ ↦ c₂ * (ρ / ((r₂ ^ 2 - ρ ^ 2) * Real.sqrt (r₂ ^ 2 - ρ ^ 2)))) ℰ hr_pos.ne'
  have he2 : (g2_harmonic c₂ ℓ k ℰ r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0 := by
    have heq := hrg.unique ((hasDerivAt_id r).mul hg); simp only [id_eq] at heq; linarith
  exact ⟨hg, hrg, he1, he2⟩

/-- Second harmonic solution `h₂(r)` solves `(equah)` on `(r₁, r₂)`. -/
theorem harmonic_h2_solves_equah {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ)
    (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₂ := r2_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ → ℝ := fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3
    let V_eff'' : ℝ → ℝ := fun ρ ↦ 2 * k + 3 * ℓ ^ 2 / ρ ^ 4
    let h' : ℝ → ℝ := fun ρ ↦ ρ / ((r₂ ^ 2 - ρ ^ 2) * Real.sqrt (r₂ ^ 2 - ρ ^ 2))
    let h'' : ℝ := (2 * r ^ 2 + r₂ ^ 2) / ((r₂ ^ 2 - r ^ 2) ^ 2 * Real.sqrt (r₂ ^ 2 - r ^ 2))
    h'' + odeP1 V_eff V_eff' ℰ r * h' r +
      odeP2 V_eff V_eff' V_eff'' ℰ ℓ r * h2_harmonic r₂ r = 0 := by
  intro r₂ V_eff V_eff' V_eff'' h' h''
  obtain ⟨_, _, hr_pos, _, hrr, _⟩ := harmonic_rel hk hℓ hE hr
  have hEV : ℰ - V_eff r ≠ 0 :=
    ((harmonic_turningPoints hk hℓ hE).2.2.2.2.2.2.2.2.2.2.2.2 hr_pos).mpr hr |>.ne'
  obtain ⟨hh, hh'⟩ := hasDerivAt_h2_harmonic hrr
  obtain ⟨_, hrg, _⟩ := g2_harmonic_e1_e2 1 hk hℓ hE hr
  have hev : (fun ρ ↦ ρ * gFromH V_eff V_eff' ℰ (h2_harmonic r₂) h' ρ) =ᶠ[nhds r]
      (fun ρ ↦ ρ * g2_harmonic 1 ℓ k ℰ ρ) :=
    Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
      have hEq := gFromH_h2_eq_g2_harmonic 1 hk hℓ hE hρ
      simp only [one_mul] at hEq
      exact congrArg (ρ * ·) hEq
  have hrg' : HasDerivAt (fun ρ ↦ ρ * gFromH V_eff V_eff' ℰ (h2_harmonic r₂) h' ρ)
      (ℓ ^ 2 / r ^ 2 * h2_harmonic r₂ r) r :=
    (hrg.congr_of_eventuallyEq hev).congr_deriv (by simp only [one_mul]; dsimp only [r₂])
  exact (equah_iff_e1_e2 (h'' := fun _ ↦ h'') hr_pos.ne' hEV
    (hasDerivAt_V_eff_harmonic ℓ k hr_pos.ne') (hasDerivAt_V_eff_harmonic' ℓ k hr_pos.ne')
    (by dsimp only [r₂, h']; exact hh) (by dsimp only [r₂, h', h'']; exact hh') hrg').mp
    ⟨e1_gFromH V_eff V_eff' (h2_harmonic r₂) h' ℰ hr_pos.ne', by ring⟩

/-- General harmonic solution `h(r) = c₁ h₁(r) + c₂ h₂(r)` solves `(equah)` on `(r₁, r₂)`. -/
theorem harmonic_h_general_solves_equah (c₁ c₂ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₁ := r1_harmonic ℓ k ℰ
    let r₂ := r2_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ → ℝ := fun ρ ↦ 2 * k * ρ - ℓ ^ 2 / ρ ^ 3
    let V_eff'' : ℝ → ℝ := fun ρ ↦ 2 * k + 3 * ℓ ^ 2 / ρ ^ 4
    let h : ℝ → ℝ := fun ρ ↦ c₁ * h1_harmonic r₁ ρ + c₂ * h2_harmonic r₂ ρ
    let h' : ℝ → ℝ := fun ρ ↦
      c₁ * (-ρ / ((ρ ^ 2 - r₁ ^ 2) * Real.sqrt (ρ ^ 2 - r₁ ^ 2))) +
      c₂ * (ρ / ((r₂ ^ 2 - ρ ^ 2) * Real.sqrt (r₂ ^ 2 - ρ ^ 2)))
    let h'' : ℝ :=
      c₁ * ((2 * r ^ 2 + r₁ ^ 2) / ((r ^ 2 - r₁ ^ 2) ^ 2 * Real.sqrt (r ^ 2 - r₁ ^ 2))) +
      c₂ * ((2 * r ^ 2 + r₂ ^ 2) / ((r₂ ^ 2 - r ^ 2) ^ 2 * Real.sqrt (r₂ ^ 2 - r ^ 2)))
    HasDerivAt h (h' r) r ∧ HasDerivAt h' h'' r ∧
      h'' + odeP1 V_eff V_eff' ℰ r * h' r + odeP2 V_eff V_eff' V_eff'' ℰ ℓ r * h r = 0 := by
  intro r₁ r₂ V_eff V_eff' V_eff'' h h' h''
  obtain ⟨_, _, _, hrr1, hrr2, _⟩ := harmonic_rel hk hℓ hE hr
  have h1 := hasDerivAt_h1_harmonic hrr1
  have h2 := hasDerivAt_h2_harmonic hrr2
  refine ⟨(h1.1.const_mul c₁).add (h2.1.const_mul c₂),
    (h1.2.const_mul c₁).add (h2.2.const_mul c₂), ?_⟩
  have he1 := harmonic_h1_solves_equah hk hℓ hE hr
  have he2 := harmonic_h2_solves_equah hk hℓ hE hr
  dsimp only [h, h', h'']; linear_combination c₁ * he1 + c₂ * he2

-- Source line 630 prints positive sign in g₂; sharp repair is g2_harmonic.
/-- Erratum: the paper's positive-sign second harmonic branch
`+c₂ (2 ℰ - 2 k r₂²) √(r₂² - r²) / r²` fails both `(e1)` and `(e2)` for every `r ∈ (r₁, r₂)`
and `c₂ ≠ 0`. -/
theorem erratum_harmonic_g2_sign {c₂ ℓ k ℰ r : ℝ} (hc₂ : c₂ ≠ 0) (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₂ := r2_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ := 2 * k * r - ℓ ^ 2 / r ^ 3
    let h : ℝ → ℝ := fun ρ ↦ c₂ * h2_harmonic r₂ ρ
    let h' : ℝ := c₂ * (r / ((r₂ ^ 2 - r ^ 2) * Real.sqrt (r₂ ^ 2 - r ^ 2)))
    let g_paper : ℝ → ℝ := fun ρ ↦
      c₂ * (2 * ℰ - 2 * k * r₂ ^ 2) * Real.sqrt (r₂ ^ 2 - ρ ^ 2) / ρ ^ 2
    2 * (ℰ - V_eff r) * h' - V_eff' * h r + g_paper r / r ≠ 0 ∧
      HasDerivAt (fun ρ ↦ ρ * g_paper ρ) (-(ℓ ^ 2 / r ^ 2 * h r)) r ∧
      (-(ℓ ^ 2 / r ^ 2 * h r) - ℓ ^ 2 / r ^ 2 * h r ≠ 0) := by
  intro r₂ V_eff V_eff' h h' g_paper
  obtain ⟨_, _, hr_pos, _, hrr, _, h2kr1, _⟩ := harmonic_rel hk hℓ hE hr
  have hrep := g2_harmonic_e1_e2 c₂ hk hℓ hE hr
  have hgp : ∀ ρ, g_paper ρ = -g2_harmonic c₂ ℓ k ℰ ρ := fun ρ ↦ by
    dsimp only [g_paper]; rw [g2_harmonic_apply]; ring
  refine ⟨?_, ?_, ?_⟩
  · have he1 := hrep.2.2.1; rw [hgp r]; intro heq
    have hg0 : g2_harmonic c₂ ℓ k ℰ r = 0 := by
      have h2 : 2 * (g2_harmonic c₂ ℓ k ℰ r / r) = 0 := by
        dsimp only [V_eff, V_eff', h, h'] at he1 heq; linear_combination he1 - heq
      exact (div_eq_zero_iff.mp (by linarith)).resolve_right hr_pos.ne'
    rw [g2_harmonic_apply, h2kr1] at hg0
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc₂) (by positivity))
      (Real.sqrt_pos.mpr (sub_pos.mpr hrr)).ne'
      ((div_eq_zero_iff.mp hg0).resolve_right (pow_ne_zero 2 hr_pos.ne'))
  · refine (hrep.2.1.neg).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)
    simp only [Pi.neg_apply, hgp ρ]; ring
  · intro heq
    have hh0 : h r = 0 := (mul_eq_zero.mp (by linarith)).resolve_left
      (div_ne_zero (pow_ne_zero 2 hℓ.ne') (pow_ne_zero 2 hr_pos.ne'))
    dsimp only [h] at hh0; rw [h2_harmonic_apply] at hh0
    exact one_ne_zero ((div_eq_zero_iff.mp ((mul_eq_zero.mp hh0).resolve_left hc₂)).resolve_right
      (Real.sqrt_pos.mpr (sub_pos.mpr hrr)).ne')

/-- Conservation of the repaired second harmonic LRL branch along an isotropic harmonic orbit. -/
theorem hasDerivAt_genLRL_harmonic2_zero {m c₂ ℓ k ℰ : ℝ} (hm : m ≠ 0) (hk : 0 < k)
    (hℓ0 : 0 < ℓ) (hE_bound : Real.sqrt (2 * k) * ℓ < ℰ) {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt_mem : ‖r t‖ ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ))
    (hNL : m • r'' t = (-2 * k * m) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff_harmonic ℓ k ‖r t‖ = ℰ) :
    HasDerivAt (fun s ↦ genLRL (g2_harmonic c₂ ℓ k ℰ)
      (fun ρ ↦ c₂ * h2_harmonic (r2_harmonic ℓ k ℰ) ρ) (r s) (r' s)) 0 t := by
  obtain ⟨_, _, hpos, _, hrr, _⟩ := harmonic_rel hk hℓ0 hE_bound hrt_mem
  have hrt : r t ≠ 0 := norm_ne_zero_iff.mp hpos.ne'
  have hh := (hasDerivAt_h2_harmonic hrr).1.const_mul c₂
  have hcd := g2_harmonic_e1_e2 c₂ hk hℓ0 hE_bound hrt_mem
  refine hasDerivAt_genLRL_zero (f := fun ρ ↦ -2 * k * m * ρ) hm hr hr' hrt ?_ hℓ
    (by field_simp [hpos.ne', hm]; ring) hE hcd.1 (hh.congr_deriv (by ring)) hcd.2.2.1 hcd.2.2.2
  rw [hNL]; congr 1; field_simp [hpos.ne']

/-- Squared modulus of the second harmonic LRL branch: `4 k c₂² r₁² √(ℰ² - 2 k ℓ²)`. -/
theorem norm_sq_genLRL_harmonic2 (c₂ : ℝ) {ℓ k ℰ : ℝ} (hk : 0 < k) (hℓ0 : 0 < ℓ)
    (hE_bound : Real.sqrt (2 * k) * ℓ < ℰ) {r r' : Vec3}
    (hrt_mem : ‖r‖ ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ))
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_harmonic ℓ k ‖r‖ = ℰ) :
    ‖genLRL (g2_harmonic c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_harmonic (r2_harmonic ℓ k ℰ) ρ) r r'‖ ^ 2 =
      4 * k * c₂ ^ 2 * r1_harmonic ℓ k ℰ ^ 2 * Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) := by
  obtain ⟨_, _, hpos, _, hrr, _, h2kr1, hℓ2, hrt⟩ := harmonic_rel hk hℓ0 hE_bound hrt_mem
  have hEV := (harmonic_turningPoints hk hℓ0 hE_bound).2.2.2.2.2.2.2.2.2.2.1 hpos.ne'
  have hd : 0 < r2_harmonic ℓ k ℰ ^ 2 - ‖r‖ ^ 2 := sub_pos.mpr hrr
  rw [norm_sq_genLRL_energy _ _ (V_eff_harmonic ℓ k) hℓ hE, g2_harmonic_apply, h2_harmonic_apply,
    hEV, hrt, h2kr1, hℓ2]
  simp only [div_pow, mul_pow, one_pow, Real.sq_sqrt hd.le]
  field_simp [hpos.ne', hd.ne']; ring

/-- Polar trajectory for the repaired second harmonic branch:
`‖r‖ = r₂ / √(1 + B₂ cos² φ)` with `B₂ = 2 √(ℰ² - 2 k ℓ²) / (ℰ - √(ℰ² - 2 k ℓ²))`. -/
theorem harmonic2_trajectory {c₂ ℓ k ℰ φ : ℝ} {r r' : Vec3} (hc₂ : c₂ ≠ 0) (hk : 0 < k)
    (hℓ0 : 0 < ℓ) (hE_bound : Real.sqrt (2 * k) * ℓ < ℰ)
    (hrt_mem : ‖r‖ ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ))
    (hℓ : ℓ = ‖specAngMomVec r r'‖)
    (hE : radialSpeed r r' ^ 2 / 2 + V_eff_harmonic ℓ k ‖r‖ = ℰ)
    (hφ : ⟪genLRL (g2_harmonic c₂ ℓ k ℰ)
        (fun ρ ↦ c₂ * h2_harmonic (r2_harmonic ℓ k ℰ) ρ) r r', r⟫_ℝ =
      ‖genLRL (g2_harmonic c₂ ℓ k ℰ)
        (fun ρ ↦ c₂ * h2_harmonic (r2_harmonic ℓ k ℰ) ρ) r r'‖ * ‖r‖ * Real.cos φ) :
    let r₂ := r2_harmonic ℓ k ℰ
    let Δ := ℰ ^ 2 - 2 * k * ℓ ^ 2
    let B₂ := 2 * Real.sqrt Δ / (ℰ - Real.sqrt Δ)
    0 < B₂ ∧ 0 < 1 + B₂ * Real.cos φ ^ 2 ∧
      ‖r‖ = r₂ / Real.sqrt (1 + B₂ * Real.cos φ ^ 2) := by
  intro r₂ Δ B₂
  obtain ⟨hr1, hr2, hn, _, hrr, _, h2kr1_eq, _⟩ := harmonic_rel hk hℓ0 hE_bound hrt_mem
  obtain ⟨hΔ, _, _, _, h2kr1, _⟩ := harmonic_turningPoints hk hℓ0 hE_bound
  have hs_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  have hEsub : 0 < ℰ - Real.sqrt Δ := by
    have : 0 < 2 * k * r1_harmonic ℓ k ℰ ^ 2 := by positivity
    dsimp only [Δ]; linarith
  have hB2_pos : 0 < B₂ := div_pos (by positivity) hEsub
  have hden_pos : 0 < 1 + B₂ * Real.cos φ ^ 2 := by positivity
  have horb := genLRL_orbit_eq (g2_harmonic c₂ ℓ k ℰ) (fun ρ ↦ c₂ * h2_harmonic r₂ ρ)
    (norm_ne_zero_iff.mp hn.ne') hφ
  have hsq_eq := congrArg (· ^ 2) horb
  rw [div_pow, mul_pow, norm_sq_genLRL_harmonic2 c₂ hk hℓ0 hE_bound hrt_mem hℓ hE,
    g2_harmonic_apply, div_pow, mul_pow, mul_pow, Real.sq_sqrt (sub_pos.mpr hrr).le,
    h2kr1_eq] at hsq_eq
  have hB2_r1 : B₂ = Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) / (k * r1_harmonic ℓ k ℰ ^ 2) := by
    dsimp only [B₂, Δ]; rw [← h2kr1]; field_simp [hk.ne', hr1.ne']
  have hsq_id : ‖r‖ ^ 2 * (1 + B₂ * Real.cos φ ^ 2) = r₂ ^ 2 := by
    rw [hB2_r1]; dsimp only [r₂]
    have h4 : 4 * (‖r‖ ^ 2 * (1 + Real.sqrt (ℰ ^ 2 - 2 * k * ℓ ^ 2) /
        (k * r1_harmonic ℓ k ℰ ^ 2) * Real.cos φ ^ 2) - r2_harmonic ℓ k ℰ ^ 2) = 0 := by
      field_simp [hn.ne', hc₂, hk.ne', hr1.ne'] at hsq_eq ⊢; linear_combination hsq_eq
    linarith
  have hsq_norm : ‖r‖ ^ 2 = (r₂ / Real.sqrt (1 + B₂ * Real.cos φ ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt hden_pos.le, ← hsq_id]; field_simp [hden_pos.ne']
  exact ⟨hB2_pos, hden_pos,
    (sq_eq_sq₀ hn.le (div_nonneg hr2.le (Real.sqrt_nonneg _))).mp hsq_norm⟩

-- Source line 657 prints r * (c₁ g₁ - c₂ g₂), omitting 1 / r and flipping the c₂ sign.
/-- Erratum: the boxed harmonic `g` formula equals `r (c₁ g₁ - c₂ g₂)` (omitting `1 / r` and
flipping the `c₂` sign), so equality and `(e1)/(e2)` fail on `(r₁, r₂)`. -/
theorem erratum_harmonic_boxed_missing_inv_r (c₁ c₂ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k)
    (hℓ : 0 < ℓ) (hE : Real.sqrt (2 * k) * ℓ < ℰ)
    (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₁ := r1_harmonic ℓ k ℰ
    let r₂ := r2_harmonic ℓ k ℰ
    let V_eff := V_eff_harmonic ℓ k
    let V_eff' : ℝ := 2 * k * r - ℓ ^ 2 / r ^ 3
    let h : ℝ → ℝ := fun ρ ↦ c₁ * h1_harmonic r₁ ρ + c₂ * h2_harmonic r₂ ρ
    let h' : ℝ :=
      c₁ * (-r / ((r ^ 2 - r₁ ^ 2) * Real.sqrt (r ^ 2 - r₁ ^ 2))) +
      c₂ * (r / ((r₂ ^ 2 - r ^ 2) * Real.sqrt (r₂ ^ 2 - r ^ 2)))
    let g_boxed : ℝ → ℝ := fun ρ ↦
      c₁ * (2 * ℰ - 2 * k * r₁ ^ 2) * Real.sqrt (1 - (r₁ / ρ) ^ 2) +
      c₂ * (2 * ℰ - 2 * k * r₂ ^ 2) * Real.sqrt ((r₂ / ρ) ^ 2 - 1)
    g_boxed r = r * (g1_harmonic c₁ ℓ k ℰ r - g2_harmonic c₂ ℓ k ℰ r) ∧
      (c₂ = 0 → c₁ ≠ 0 →
        (r ≠ 1 → g_boxed r ≠ g1_harmonic c₁ ℓ k ℰ r + g2_harmonic c₂ ℓ k ℰ r ∧
          2 * (ℰ - V_eff r) * h' - V_eff' * h r + g_boxed r / r ≠ 0) ∧
        (r ^ 3 ≠ r₁ ^ 2 →
          ∃ rg' : ℝ, HasDerivAt (fun ρ ↦ ρ * g_boxed ρ) rg' r ∧ rg' - ℓ ^ 2 / r ^ 2 * h r ≠ 0)) ∧
      (c₁ = 0 → c₂ ≠ 0 →
        g_boxed r ≠ g1_harmonic c₁ ℓ k ℰ r + g2_harmonic c₂ ℓ k ℰ r ∧
          2 * (ℰ - V_eff r) * h' - V_eff' * h r + g_boxed r / r ≠ 0) := by
  intro r₁ r₂ V_eff V_eff' h h' g_boxed
  obtain ⟨hr1, hr2, hr_pos, hrr1, hrr2, h2kr2, h2kr1, hℓ2, _⟩ := harmonic_rel hk hℓ hE hr
  have hrt_sub : ∀ {ρ : ℝ}, ρ ∈ Set.Ioo r₁ r₂ →
      Real.sqrt (1 - (r₁ / ρ) ^ 2) = Real.sqrt (ρ ^ 2 - r₁ ^ 2) / ρ ∧
      Real.sqrt ((r₂ / ρ) ^ 2 - 1) = Real.sqrt (r₂ ^ 2 - ρ ^ 2) / ρ := fun {ρ} hρ ↦ by
    have hρp : 0 < ρ := hr1.trans hρ.1
    refine ⟨?_, ?_⟩
    · rw [show 1 - (r₁ / ρ) ^ 2 = (ρ ^ 2 - r₁ ^ 2) / ρ ^ 2 by field_simp [hρp.ne'],
        Real.sqrt_div (sub_pos.mpr (sq_lt_sq' (by linarith [hρ.1]) hρ.1)).le, Real.sqrt_sq hρp.le]
    · rw [show (r₂ / ρ) ^ 2 - 1 = (r₂ ^ 2 - ρ ^ 2) / ρ ^ 2 by field_simp [hρp.ne'],
        Real.sqrt_div (sub_pos.mpr (sq_lt_sq' (by linarith [hρ.2]) hρ.2)).le, Real.sqrt_sq hρp.le]
  have hbox_eq : ∀ {ρ : ℝ}, ρ ∈ Set.Ioo r₁ r₂ →
      g_boxed ρ = ρ * (g1_harmonic c₁ ℓ k ℰ ρ - g2_harmonic c₂ ℓ k ℰ ρ) := fun {ρ} hρ ↦ by
    obtain ⟨hs1, hs2⟩ := hrt_sub hρ; have hρp : 0 < ρ := hr1.trans hρ.1
    dsimp only [g_boxed]; rw [hs1, hs2, g1_harmonic_apply, g2_harmonic_apply]
    field_simp [hρp.ne']; ring
  obtain ⟨_, _, h1e1, _⟩ := g1_harmonic_e1_e2 c₁ hk hℓ hE hr
  obtain ⟨_, _, h2e1, _⟩ := g2_harmonic_e1_e2 c₂ hk hℓ hE hr
  have hg1_ne : c₁ ≠ 0 → g1_harmonic c₁ ℓ k ℰ r ≠ 0 := fun hc ↦ by
    rw [g1_harmonic_apply, h2kr2]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero hc (by positivity))
      (Real.sqrt_pos.mpr (sub_pos.mpr hrr1)).ne') (pow_ne_zero 2 hr_pos.ne')
  have hg2_ne : c₂ ≠ 0 → g2_harmonic c₂ ℓ k ℰ r ≠ 0 := fun hc ↦ by
    rw [g2_harmonic_apply, h2kr1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) (by positivity))
      (Real.sqrt_pos.mpr (sub_pos.mpr hrr2)).ne') (pow_ne_zero 2 hr_pos.ne')
  refine ⟨hbox_eq hr, fun hc2 hc1 ↦ ⟨fun hr1_ne ↦ ⟨?_, ?_⟩, fun hr3_ne ↦ ?_⟩,
    fun hc1 hc2 ↦ ⟨?_, ?_⟩⟩
  · rw [hbox_eq hr]
    simp only [g2_harmonic_apply, hc2, neg_zero, zero_mul, zero_div, sub_zero, add_zero]
    intro heq
    exact (mul_eq_zero.mp (by linear_combination heq : (r - 1) * g1_harmonic c₁ ℓ k ℰ r = 0)).elim
      (fun h0 ↦ hr1_ne (by linarith)) (hg1_ne hc1)
  · rw [hbox_eq hr]; simp only [g2_harmonic_apply, hc2, neg_zero, zero_mul, zero_div, sub_zero]
    dsimp only [h, h']; rw [hc2, zero_mul, add_zero, zero_mul, add_zero]; intro heq
    have hg0 : (r - 1) * g1_harmonic c₁ ℓ k ℰ r = 0 := by
      dsimp only [V_eff, V_eff'] at h1e1 heq
      have hd : r * g1_harmonic c₁ ℓ k ℰ r / r - g1_harmonic c₁ ℓ k ℰ r / r = 0 := by
        linear_combination heq - h1e1
      field_simp [hr_pos.ne'] at hd; linarith
    exact (mul_eq_zero.mp hg0).elim (fun h0 ↦ hr1_ne (by linarith)) (hg1_ne hc1)
  · have hev : (fun ρ ↦ ρ * g_boxed ρ) =ᶠ[nhds r]
        (fun ρ ↦ c₁ * (2 * ℰ - 2 * k * r₁ ^ 2) * Real.sqrt (ρ ^ 2 - r₁ ^ 2)) :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds hr) fun ρ hρ ↦ by
        obtain ⟨hs1, _⟩ := hrt_sub hρ; have hρp : 0 < ρ := hr1.trans hρ.1
        dsimp only [g_boxed]; rw [hc2, zero_mul, zero_mul, add_zero, hs1]; field_simp [hρp.ne']
    have hd_rt : HasDerivAt (fun ρ ↦ Real.sqrt (ρ ^ 2 - r₁ ^ 2))
        (r / Real.sqrt (r ^ 2 - r₁ ^ 2)) r :=
      ((Real.hasDerivAt_sqrt (sub_pos.mpr hrr1).ne').comp r
        (by simpa using (hasDerivAt_pow 2 r).sub_const (r₁ ^ 2))).congr_deriv (by ring)
    refine ⟨_, (hd_rt.const_mul (c₁ * (2 * ℰ - 2 * k * r₁ ^ 2))).congr_of_eventuallyEq hev, ?_⟩
    rw [h2kr2]; intro heq
    have hh2 : h r = c₁ * h1_harmonic r₁ r := by dsimp only [h]; rw [hc2]; ring
    rw [hh2, h1_harmonic_apply, hℓ2] at heq
    have hs : Real.sqrt (r ^ 2 - r₁ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hrr1)).ne'
    have hnum : 2 * c₁ * k * r₂ ^ 2 * (r ^ 3 - r₁ ^ 2) = 0 := by
      generalize Real.sqrt (r ^ 2 - r₁ ^ 2) = s at hs heq
      field_simp [hr_pos.ne', hs] at heq; linear_combination heq
    exact hr3_ne (sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left (mul_ne_zero
      (mul_ne_zero (mul_ne_zero two_ne_zero hc1) hk.ne') (pow_ne_zero 2 hr2.ne'))))
  · rw [hbox_eq hr]; simp only [g1_harmonic_apply, hc1, zero_mul, zero_div, zero_sub, zero_add]
    intro heq
    exact (mul_eq_zero.mp
      (by linear_combination -heq : (r + 1) * g2_harmonic c₂ ℓ k ℰ r = 0)).elim
      (fun h0 ↦ by linarith) (hg2_ne hc2)
  · rw [hbox_eq hr]; simp only [g1_harmonic_apply, hc1, zero_mul, zero_div, zero_sub]
    dsimp only [h, h']; rw [hc1, zero_mul, zero_add, zero_mul, zero_add]; intro heq
    have hg0 : (r + 1) * g2_harmonic c₂ ℓ k ℰ r = 0 := by
      dsimp only [V_eff, V_eff'] at h2e1 heq
      have hd : r * -g2_harmonic c₂ ℓ k ℰ r / r - g2_harmonic c₂ ℓ k ℰ r / r = 0 := by
        linear_combination heq - h2e1
      field_simp [hr_pos.ne'] at hd; linarith
    exact (mul_eq_zero.mp hg0).elim (fun h0 ↦ by linarith) (hg2_ne hc2)

/-- General repaired harmonic linear combination `(g, h) = c₁ (g₁, h₁) + c₂ (g₂, h₂)` satisfies
`(e1)` and `(e2)` on `(r₁, r₂)`. -/
theorem harmonic_combo_e1_e2 (c₁ c₂ : ℝ) {ℓ k ℰ r : ℝ} (hk : 0 < k) (hℓ : 0 < ℓ)
    (hE : Real.sqrt (2 * k) * ℓ < ℰ) (hr : r ∈ Set.Ioo (r1_harmonic ℓ k ℰ) (r2_harmonic ℓ k ℰ)) :
    let r₁ := r1_harmonic ℓ k ℰ
    let r₂ := r2_harmonic ℓ k ℰ
    let g : ℝ → ℝ := fun ρ ↦ g1_harmonic c₁ ℓ k ℰ ρ + g2_harmonic c₂ ℓ k ℰ ρ
    let h : ℝ → ℝ := fun ρ ↦ c₁ * h1_harmonic r₁ ρ + c₂ * h2_harmonic r₂ ρ
    let h' : ℝ :=
      c₁ * (-r / ((r ^ 2 - r₁ ^ 2) * Real.sqrt (r ^ 2 - r₁ ^ 2))) +
      c₂ * (r / ((r₂ ^ 2 - r ^ 2) * Real.sqrt (r₂ ^ 2 - r ^ 2)))
    let V_eff' : ℝ := 2 * k * r - ℓ ^ 2 / r ^ 3
    ∃ g' : ℝ, HasDerivAt g g' r ∧
      (2 * (ℰ - V_eff_harmonic ℓ k r) * h' - V_eff' * h r + g r / r = 0) ∧
      ((g r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) := by
  intro r₁ r₂ g h h' V_eff'
  obtain ⟨hg1, _, h1e1, h1e2⟩ := g1_harmonic_e1_e2 c₁ hk hℓ hE hr
  obtain ⟨hg2, _, h2e1, h2e2⟩ := g2_harmonic_e1_e2 c₂ hk hℓ hE hr
  refine ⟨_, hg1.add hg2, ?_, ?_⟩
  · dsimp only [g, h, h', V_eff']; linear_combination h1e1 + h2e1
  · dsimp only [g, h]; linear_combination h1e2 + h2e2

/-- Closed-form harmonic parameters at `k = 1, ℓ = 1, ℰ = 2`: `r₁² = (2 - √2) / 2`,
`r₂² = (2 + √2) / 2`, `B₁ = 2 √2 / (2 + √2)`, and `B₂ = 2 √2 / (2 - √2)`. -/
theorem harmonic_figure3_params :
    let Δ := (2 : ℝ) ^ 2 - 2 * 1 * 1 ^ 2
    r1_harmonic 1 1 2 ^ 2 = (2 - Real.sqrt 2) / 2 ∧
      r2_harmonic 1 1 2 ^ 2 = (2 + Real.sqrt 2) / 2 ∧
      2 * Real.sqrt Δ / (2 + Real.sqrt Δ) = 2 * Real.sqrt 2 / (2 + Real.sqrt 2) ∧
      2 * Real.sqrt Δ / (2 - Real.sqrt Δ) = 2 * Real.sqrt 2 / (2 - Real.sqrt 2) := by
  intro Δ
  have hΔ : Δ = 2 := by dsimp only [Δ]; norm_num
  have h1 : 0 ≤ (2 - Real.sqrt 2) / 2 := by
    have : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have h2 : 0 ≤ (2 + Real.sqrt 2) / 2 := by positivity
  rw [r1_harmonic_apply, r2_harmonic_apply, show (2 : ℝ) ^ 2 - 2 * 1 * 1 ^ 2 = 2 by norm_num,
    show (2 : ℝ) * 1 = 2 by norm_num, Real.sq_sqrt h1, Real.sq_sqrt h2, hΔ]
  exact ⟨rfl, rfl, rfl, rfl⟩

end

end Papers.arxiv_2305_04229
