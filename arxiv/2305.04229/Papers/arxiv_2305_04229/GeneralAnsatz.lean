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

public import Papers.arxiv_2305_04229.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# General Ansatz for a Generalized Laplace–Runge–Lenz Vector

Formalization of Section 4 (general ansatz, decoupling ODE, constant-`h` consistency check,
Table 1, and general modulus/trajectory equations) of Batic, Nowakowski, and Abdelhaq,
*"New vistas on the Laplace–Runge–Lenz vector"* (`arXiv:2305.04229`), using standard Lean axioms:
the `(S, P)` ansatz `genLRL_SP`, the reduced `(g, h)` ansatz `genLRL` conserved across turning
points, the algebraic/differential reduction `(e1)`–`(e6)`, the decoupled second-order ODE
`(equah)` with `odeP1`, `odeP2`, and `gFromH`, the square-root derivative identity
`gFromH_eq_deriv_sqrt`, the general modulus and trajectory identities, the constant-`h` Kepler
check, and Table 1.

Source correspondence (`Marek_main5.tex`): `\label{GenAn}`, `\label{equag}`.

Source discrepancies formalized in this module:
- Line 546 (and boxed LRL expressions): unit-vector rewrite of `genLRL` has an extraneous factor
  `r` in the `rPerp` unit-vector coefficient (`erratum_boxed_LRL_extra_r`).
- Table 1, row 4 (`h(r) = a √r`, line 507): printed `g(r)` misses a factor `r⁻¹` in its second
  term and printed `V_eff(r)` carries a stray `m` (`erratum_table1_row4_g_and_Veff`, sharp repair
  in `table1_row4_repaired`). -/

public section

namespace Papers.arxiv_2305_04229

open scoped InnerProductSpace Topology
open TauCeti

section
local notation "Vec3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: General `(S, P)` Ansatz -/

/-- General `(S, P)` LRL ansatz `S ‖r‖ • r̂ + P ‖r‖ • r̂_⊥`. -/
noncomputable def genLRL_SP (S P : ℝ → ℝ) (r r' : Vec3) : Vec3 :=
  S ‖r‖ • (‖r‖⁻¹ • r) + P ‖r‖ • (‖rPerp r r'‖⁻¹ • rPerp r r')

theorem genLRL_SP_def : genLRL_SP = fun S P r r' ↦
    S ‖r‖ • (‖r‖⁻¹ • r) + P ‖r‖ • (‖rPerp r r'‖⁻¹ • rPerp r r') := by rfl

@[simp, grind =] theorem genLRL_SP_apply (S P : ℝ → ℝ) (r r' : Vec3) : genLRL_SP S P r r' =
    S ‖r‖ • (‖r‖⁻¹ • r) + P ‖r‖ • (‖rPerp r r'‖⁻¹ • rPerp r r') := by rfl

private theorem rPerp_ne_zero_of_angMom {r r' : Vec3} (hℓ : ‖specAngMomVec r r'‖ ≠ 0) :
    rPerp r r' ≠ 0 := by
  intro h; apply hℓ; rw [norm_specAngMomVec_eq, h, norm_zero, mul_zero]

private theorem pos_ne_zero_of_angMom {r r' : Vec3} (hℓ : ‖specAngMomVec r r'‖ ≠ 0) : r ≠ 0 := by
  intro h; apply hℓ; rw [norm_specAngMomVec_eq, h, norm_zero, zero_mul]

private theorem orth_lin_indep {u v : Vec3} (hu : u ≠ 0) (hv : v ≠ 0) (huv : ⟪u, v⟫_ℝ = 0)
    {a b : ℝ} : a • u + b • v = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨ha, hb⟩ ↦ by rw [ha, hb, zero_smul, zero_smul, add_zero]⟩
  have h1 := congrArg (⟪·, u⟫_ℝ) h
  have h2 := congrArg (⟪·, v⟫_ℝ) h
  have hvu : ⟪v, u⟫_ℝ = 0 := by rw [real_inner_comm, huv]
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    hvu, inner_zero_left, mul_zero, add_zero] at h1
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    huv, inner_zero_left, mul_zero, zero_add] at h2
  exact ⟨(mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)),
    (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))⟩

/-- Squared norm of the `(S, P)` ansatz equals `S ‖r‖ ^ 2 + P ‖r‖ ^ 2` when `r, rPerp ≠ 0`. -/
theorem norm_sq_genLRL_SP (S P : ℝ → ℝ) {r r' : Vec3} (hr : r ≠ 0) (hp : rPerp r r' ≠ 0) :
    ‖genLRL_SP S P r r'‖ ^ 2 = S ‖r‖ ^ 2 + P ‖r‖ ^ 2 := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr hr
  have hnp : ‖rPerp r r'‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have horth : ⟪S ‖r‖ • (‖r‖⁻¹ • r), P ‖r‖ • (‖rPerp r r'‖⁻¹ • rPerp r r')⟫_ℝ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_self_rPerp, mul_zero]
  rw [genLRL_SP_apply, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hr)),
    abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr hp)), inv_mul_cancel₀ hn, inv_mul_cancel₀ hnp,
    mul_one, mul_one, sq_abs, sq_abs]

/-- Time derivative of `‖rPerp (r s) (r' s)‖` along central-force motion. -/
theorem hasDerivAt_norm_rPerp {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) (hℓ : ‖specAngMomVec (r t) (r' t)‖ ≠ 0) :
    HasDerivAt (fun s ↦ ‖rPerp (r s) (r' s)‖)
      (-(‖specAngMomVec (r t) (r' t)‖ / ‖r t‖ ^ 2) * radialSpeed (r t) (r' t)) t := by
  have hrt : r t ≠ 0 := pos_ne_zero_of_angMom hℓ
  have hL : HasDerivAt (fun s ↦ ‖specAngMomVec (r s) (r' s)‖) 0 t := by
    have hd := Dynamics.hasDerivAt_norm_of_ne_zero (hasDerivAt_specAngMomVec_zero hm hr hr' hNL)
      (norm_ne_zero_iff.mp hℓ)
    simpa [inner_zero_right] using hd
  have hev : (fun s ↦ ‖rPerp (r s) (r' s)‖) =ᶠ[nhds t]
      (fun s ↦ ‖specAngMomVec (r s) (r' s)‖ / ‖r s‖) :=
    Filter.Eventually.mono (hr.continuousAt.eventually_ne hrt) fun s hs ↦
      norm_rPerp_eq_div hs (r' s)
  refine ((hL.div (hasDerivAt_norm_eq_radialSpeed hr hrt)
    (norm_ne_zero_iff.mpr hrt)).congr_of_eventuallyEq hev).congr_deriv ?_
  ring

/-- Time derivative of the orthogonal unit vector `‖rPerp‖⁻¹ • rPerp` along central-force
motion. -/
theorem hasDerivAt_rPerp_unit {m : ℝ} (hm : m ≠ 0) {f : ℝ → ℝ} {r r' r'' : ℝ → Vec3} {t : ℝ}
    (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) (hℓ : ‖specAngMomVec (r t) (r' t)‖ ≠ 0) :
    HasDerivAt (fun s ↦ ‖rPerp (r s) (r' s)‖⁻¹ • rPerp (r s) (r' s))
      (-(‖rPerp (r t) (r' t)‖ / ‖r t‖ ^ 2) • r t) t := by
  have hrt : r t ≠ 0 := pos_ne_zero_of_angMom hℓ
  have hp : rPerp (r t) (r' t) ≠ 0 := rPerp_ne_zero_of_angMom hℓ
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hnp : ‖rPerp (r t) (r' t)‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  refine (hasDerivAt_radial_unit (hasDerivAt_rPerp hm hr hr' hrt hNL) hp).congr_deriv ?_
  have horth : ⟪rPerp (r t) (r' t), r t⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact inner_self_rPerp _ _
  have hin : ⟪rPerp (r t) (r' t),
      -(radialSpeed (r t) (r' t) / ‖r t‖) • rPerp (r t) (r' t) -
        (‖specAngMomVec (r t) (r' t)‖ ^ 2 / ‖r t‖ ^ 4) • r t⟫_ℝ =
      -(radialSpeed (r t) (r' t) / ‖r t‖) * ‖rPerp (r t) (r' t)‖ ^ 2 := by
    rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      horth, mul_zero, sub_zero]
  rw [hin, smul_sub, smul_smul, smul_smul, norm_specAngMomVec_eq]
  rw [show 1 / ‖rPerp (r t) (r' t)‖ * -(radialSpeed (r t) (r' t) / ‖r t‖) =
      -(radialSpeed (r t) (r' t) / ‖r t‖) * ‖rPerp (r t) (r' t)‖ ^ 2 / ‖rPerp (r t) (r' t)‖ ^ 3 by
        field_simp [hn, hnp],
    show 1 / ‖rPerp (r t) (r' t)‖ * ((‖r t‖ * ‖rPerp (r t) (r' t)‖) ^ 2 / ‖r t‖ ^ 4) =
      ‖rPerp (r t) (r' t)‖ / ‖r t‖ ^ 2 by field_simp [hn, hnp]]
  module

/-- Time derivative of `genLRL_SP` expressed in the orthogonal frame `{r, rPerp}`. -/
theorem hasDerivAt_genLRL_SP {m : ℝ} (hm : m ≠ 0) {f S P : ℝ → ℝ} {S' P' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) (hℓ : ‖specAngMomVec (r t) (r' t)‖ ≠ 0)
    (hS : HasDerivAt S S' ‖r t‖) (hP : HasDerivAt P P' ‖r t‖) :
    HasDerivAt (fun s ↦ genLRL_SP S P (r s) (r' s))
      ((radialSpeed (r t) (r' t) / ‖r t‖ * S' -
          ‖rPerp (r t) (r' t)‖ / ‖r t‖ ^ 2 * P ‖r t‖) • r t +
        (radialSpeed (r t) (r' t) / ‖rPerp (r t) (r' t)‖ * P' +
          S ‖r t‖ / ‖r t‖) • rPerp (r t) (r' t)) t := by
  have hrt : r t ≠ 0 := pos_ne_zero_of_angMom hℓ
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hnorm := hasDerivAt_norm_eq_radialSpeed hr hrt
  have hru : HasDerivAt (fun s ↦ ‖r s‖⁻¹ • r s) ((1 / ‖r t‖) • rPerp (r t) (r' t)) t := by
    refine (hasDerivAt_radial_unit hr hrt).congr_deriv ?_
    rw [rPerp_apply, radialSpeed_apply, smul_sub, smul_smul]
    congr 2; field_simp [hn]
  refine (((hS.comp t hnorm).smul hru).add
    ((hP.comp t hnorm).smul (hasDerivAt_rPerp_unit hm hr hr' hNL hℓ))).congr_deriv ?_
  dsimp only [Function.comp_apply]
  simp only [smul_smul, neg_smul, smul_neg]
  rw [show S' * radialSpeed (r t) (r' t) * ‖r t‖⁻¹ =
      radialSpeed (r t) (r' t) / ‖r t‖ * S' by ring,
    show S ‖r t‖ * (1 / ‖r t‖) = S ‖r t‖ / ‖r t‖ by ring,
    show P' * radialSpeed (r t) (r' t) * ‖rPerp (r t) (r' t)‖⁻¹ =
      radialSpeed (r t) (r' t) / ‖rPerp (r t) (r' t)‖ * P' by ring,
    show P ‖r t‖ * (‖rPerp (r t) (r' t)‖ / ‖r t‖ ^ 2) =
      ‖rPerp (r t) (r' t)‖ / ‖r t‖ ^ 2 * P ‖r t‖ by ring]
  module

/-- Conservation of `genLRL_SP` at `radialSpeed ≠ 0` is equivalent to the `(S', P')` system. -/
theorem hasDerivAt_genLRL_SP_zero_iff {m : ℝ} (hm : m ≠ 0) {f S P : ℝ → ℝ} {S' P' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t) (hℓ : ‖specAngMomVec (r t) (r' t)‖ ≠ 0)
    (hrd : radialSpeed (r t) (r' t) ≠ 0) (hS : HasDerivAt S S' ‖r t‖)
    (hP : HasDerivAt P P' ‖r t‖) :
    HasDerivAt (fun s ↦ genLRL_SP S P (r s) (r' s)) 0 t ↔
      S' = ‖specAngMomVec (r t) (r' t)‖ / (‖r t‖ ^ 2 * radialSpeed (r t) (r' t)) * P ‖r t‖ ∧
      P' = -(‖specAngMomVec (r t) (r' t)‖ /
        (‖r t‖ ^ 2 * radialSpeed (r t) (r' t))) * S ‖r t‖ := by
  have hrt : r t ≠ 0 := pos_ne_zero_of_angMom hℓ
  have hp : rPerp (r t) (r' t) ≠ 0 := rPerp_ne_zero_of_angMom hℓ
  have hn : ‖r t‖ ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hnp : ‖rPerp (r t) (r' t)‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  have hd := hasDerivAt_genLRL_SP hm hr hr' hNL hℓ hS hP
  refine ⟨fun h0 ↦ ?_, fun ⟨h1, h2⟩ ↦ hd.congr_deriv ?_⟩
  · have heq := hd.unique h0
    obtain ⟨hc1, hc2⟩ := (orth_lin_indep hrt hp (inner_self_rPerp (r t) (r' t))).mp heq
    rw [norm_specAngMomVec_eq]
    constructor
    · field_simp [hn, hrd] at hc1 ⊢; linarith
    · field_simp [hn, hnp, hrd] at hc2 ⊢; linarith
  · rw [h1, h2, norm_specAngMomVec_eq,
      show radialSpeed (r t) (r' t) / ‖r t‖ *
        (‖r t‖ * ‖rPerp (r t) (r' t)‖ / (‖r t‖ ^ 2 * radialSpeed (r t) (r' t)) * P ‖r t‖) -
        ‖rPerp (r t) (r' t)‖ / ‖r t‖ ^ 2 * P ‖r t‖ = 0 by field_simp [hn, hrd]; ring,
      show radialSpeed (r t) (r' t) / ‖rPerp (r t) (r' t)‖ *
        (-(‖r t‖ * ‖rPerp (r t) (r' t)‖ / (‖r t‖ ^ 2 * radialSpeed (r t) (r' t))) * S ‖r t‖) +
        S ‖r t‖ / ‖r t‖ = 0 by field_simp [hn, hnp, hrd]; ring,
      zero_smul, zero_smul, add_zero]

/-- The `(S', P')` system implies `S' * S + P' * P = 0` and `(S² + P²)' = 0`. -/
theorem sp_constraint_deriv_zero {S P : ℝ → ℝ} {S' P' c ρ : ℝ} (hS : HasDerivAt S S' ρ)
    (hP : HasDerivAt P P' ρ) (heqS : S' = c * P ρ) (heqP : P' = -c * S ρ) :
    S' * S ρ + P' * P ρ = 0 ∧ HasDerivAt (fun s ↦ S s ^ 2 + P s ^ 2) 0 ρ := by
  have hsum : S' * S ρ + P' * P ρ = 0 := by rw [heqS, heqP]; ring
  exact ⟨hsum, ((hS.pow 2).add (hP.pow 2)).congr_deriv (by linear_combination 2 * hsum)⟩

/-! ### Section 2: Reduced `(g, h)` Ansatz, Turning-Point Conservation, and Identities -/

/-- Reduced `(g, h)` generalized LRL vector `g ‖r‖ • r + (‖r‖ * r_dot * h ‖r‖) • rPerp`. -/
noncomputable def genLRL (g h : ℝ → ℝ) (r r' : Vec3) : Vec3 :=
  g ‖r‖ • r + (‖r‖ * radialSpeed r r' * h ‖r‖) • rPerp r r'

theorem genLRL_def : genLRL = fun g h r r' ↦
    g ‖r‖ • r + (‖r‖ * radialSpeed r r' * h ‖r‖) • rPerp r r' := by rfl

@[simp, grind =] theorem genLRL_apply (g h : ℝ → ℝ) (r r' : Vec3) : genLRL g h r r' =
    g ‖r‖ • r + (‖r‖ * radialSpeed r r' * h ‖r‖) • rPerp r r' := by rfl

/-- Exact unit-vector rewrite of `genLRL` matching the educated guess
`(S, P) = (r g, ℓ r_dot h)`. -/
theorem genLRL_eq_unit_form (g h : ℝ → ℝ) {r r' : Vec3} (hℓ : ‖specAngMomVec r r'‖ ≠ 0) :
    genLRL g h r r' = (‖r‖ * g ‖r‖) • (‖r‖⁻¹ • r) +
      (‖specAngMomVec r r'‖ * radialSpeed r r' * h ‖r‖) • (‖rPerp r r'‖⁻¹ • rPerp r r') := by
  have hn : ‖r‖ ≠ 0 := norm_ne_zero_iff.mpr (pos_ne_zero_of_angMom hℓ)
  have hnp : ‖rPerp r r'‖ ≠ 0 := norm_ne_zero_iff.mpr (rPerp_ne_zero_of_angMom hℓ)
  rw [genLRL_apply, smul_smul, smul_smul, norm_specAngMomVec_eq]
  congr 1
  · congr 1; field_simp [hn]
  · congr 1; field_simp [hnp]

/-- Counterexample to the boxed unit-vector formula (source line 546 et al.), which includes an
extraneous factor `‖r‖` in the `rPerp` unit-vector term whenever `‖r‖ ≠ 1`. -/
theorem erratum_boxed_LRL_extra_r (g h : ℝ → ℝ) {r r' : Vec3} (hnorm : ‖r‖ ≠ 1)
    (hrd : radialSpeed r r' ≠ 0) (hh : h ‖r‖ ≠ 0) (hℓ : ‖specAngMomVec r r'‖ ≠ 0) :
    (‖r‖ * g ‖r‖) • (‖r‖⁻¹ • r) + (‖specAngMomVec r r'‖ * ‖r‖ * radialSpeed r r' * h ‖r‖) •
      (‖rPerp r r'‖⁻¹ • rPerp r r') ≠ genLRL g h r r' := by
  rw [genLRL_eq_unit_form g h hℓ]
  intro heq
  have hdiff : ((‖specAngMomVec r r'‖ * (‖r‖ - 1) * radialSpeed r r' * h ‖r‖) *
      ‖rPerp r r'‖⁻¹) • rPerp r r' = 0 := by
    have hsub := sub_eq_zero.mpr (add_left_cancel heq)
    rw [smul_smul, smul_smul, ← sub_smul] at hsub
    rwa [show ‖specAngMomVec r r'‖ * ‖r‖ * radialSpeed r r' * h ‖r‖ * ‖rPerp r r'‖⁻¹ -
        ‖specAngMomVec r r'‖ * radialSpeed r r' * h ‖r‖ * ‖rPerp r r'‖⁻¹ =
      ‖specAngMomVec r r'‖ * (‖r‖ - 1) * radialSpeed r r' * h ‖r‖ * ‖rPerp r r'‖⁻¹ by
        ring] at hsub
  rcases smul_eq_zero.mp hdiff with hscal | hvec
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hℓ (sub_ne_zero.mpr hnorm)) hrd) hh)
      (inv_ne_zero (norm_ne_zero_iff.mpr (rPerp_ne_zero_of_angMom hℓ))) hscal
  · exact rPerp_ne_zero_of_angMom hℓ hvec

/-- Squared modulus of `genLRL` in terms of `radialSpeed`. -/
theorem norm_sq_genLRL (g h : ℝ → ℝ) (r r' : Vec3) :
    ‖genLRL g h r r'‖ ^ 2 =
      ‖r‖ ^ 2 * g ‖r‖ ^ 2 + ‖specAngMomVec r r'‖ ^ 2 * radialSpeed r r' ^ 2 * h ‖r‖ ^ 2 := by
  have horth : ⟪g ‖r‖ • r, (‖r‖ * radialSpeed r r' * h ‖r‖) • rPerp r r'⟫_ℝ = 0 := by
    simp only [real_inner_smul_left, real_inner_smul_right, inner_self_rPerp, mul_zero]
  rw [genLRL_apply, norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, norm_specAngMomVec_eq]
  ring

/-- General modulus identity `‖𝒜‖² = r² g(r)² + 2 ℓ² h(r)² (ℰ - V_eff(r))`. -/
theorem norm_sq_genLRL_energy (g h V_eff : ℝ → ℝ) {ℓ ℰ : ℝ} {r r' : Vec3}
    (hℓ : ℓ = ‖specAngMomVec r r'‖) (hE : radialSpeed r r' ^ 2 / 2 + V_eff ‖r‖ = ℰ) :
    ‖genLRL g h r r'‖ ^ 2 =
      ‖r‖ ^ 2 * g ‖r‖ ^ 2 + 2 * ℓ ^ 2 * h ‖r‖ ^ 2 * (ℰ - V_eff ‖r‖) := by
  rw [norm_sq_genLRL, ← hℓ, show radialSpeed r r' ^ 2 = 2 * (ℰ - V_eff ‖r‖) by linarith]; ring

/-- Inner product of `genLRL` with position `r`: `⟪𝒜, r⟫ = ‖r‖² g ‖r‖`. -/
theorem inner_genLRL_pos (g h : ℝ → ℝ) (r r' : Vec3) :
    ⟪genLRL g h r r', r⟫_ℝ = ‖r‖ ^ 2 * g ‖r‖ := by
  have horth : ⟪rPerp r r', r⟫_ℝ = 0 := by rw [real_inner_comm]; exact inner_self_rPerp _ _
  rw [genLRL_apply, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, horth, mul_zero, add_zero]
  ring

/-- General trajectory equation `‖𝒜‖ * cos φ / ‖r‖ = g ‖r‖`. -/
theorem genLRL_orbit_eq (g h : ℝ → ℝ) {φ : ℝ} {r r' : Vec3} (hr : r ≠ 0)
    (hφ : ⟪genLRL g h r r', r⟫_ℝ = ‖genLRL g h r r'‖ * ‖r‖ * Real.cos φ) :
    ‖genLRL g h r r'‖ * Real.cos φ / ‖r‖ = g ‖r‖ := by
  have hid := (inner_genLRL_pos g h r r').symm.trans hφ
  field_simp [norm_ne_zero_iff.mpr hr]
  exact mul_left_cancel₀ (norm_ne_zero_iff.mpr hr) (by linear_combination -hid)

theorem genLRL_orbit_eq_angle (g h : ℝ → ℝ) {r r' : Vec3} (hr : r ≠ 0) :
    ‖genLRL g h r r'‖ * Real.cos (InnerProductGeometry.angle (genLRL g h r r') r) / ‖r‖ =
      g ‖r‖ :=
  genLRL_orbit_eq g h hr (by rw [← InnerProductGeometry.cos_angle_mul_norm_mul_norm]; ring)

/-- Time derivative of `genLRL` along a central-force orbit, valid across turning points. -/
theorem hasDerivAt_genLRL {m ℓ ℰ : ℝ} (hm : m ≠ 0) {f V_eff g h : ℝ → ℝ} {V_eff' g' h' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hf : f ‖r t‖ = -m * (V_eff' + ℓ ^ 2 / ‖r t‖ ^ 3))
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff ‖r t‖ = ℰ)
    (hg : HasDerivAt g g' ‖r t‖) (hh : HasDerivAt h h' ‖r t‖) :
    HasDerivAt (fun s ↦ genLRL g h (r s) (r' s))
      (((radialSpeed (r t) (r' t) / ‖r t‖) *
          ((g ‖r t‖ + ‖r t‖ * g') - ℓ ^ 2 / ‖r t‖ ^ 2 * h ‖r t‖)) • r t +
        (‖r t‖ * (2 * (ℰ - V_eff ‖r t‖) * h' - V_eff' * h ‖r t‖ +
          g ‖r t‖ / ‖r t‖)) • rPerp (r t) (r' t)) t := by
  set R := ‖r t‖; set rd := radialSpeed (r t) (r' t)
  have hn : R ≠ 0 := norm_ne_zero_iff.mpr hrt
  have hnorm := hasDerivAt_norm_eq_radialSpeed hr hrt
  have hrd : HasDerivAt (fun s ↦ radialSpeed (r s) (r' s)) (-V_eff') t := by
    refine (hasDerivAt_radialSpeed_of_centralForce hm hr hr' hrt hNL).congr_deriv ?_
    rw [← hℓ, hf]; field_simp [hm]; ring
  have hterm1 := (hg.comp t hnorm).smul hr
  have hterm2 := ((hnorm.mul hrd).mul (hh.comp t hnorm)).smul (hasDerivAt_rPerp hm hr hr' hrt hNL)
  refine ((hterm1.add hterm2).congr_of_eventuallyEq
    (.of_forall fun s ↦ (genLRL_apply g h (r s) (r' s)).symm)).congr_deriv ?_
  dsimp only [Pi.mul_apply, Function.comp_apply]
  have hvel := congrArg (g R • ·) (vel_eq_rPerp_add_radial (r t) (r' t))
  have hrd2 : rd ^ 2 = 2 * (ℰ - V_eff R) := by linarith
  refine (show _ = (g' * rd + g R * (rd / R) - (R * rd * h R) * (ℓ ^ 2 / R ^ 4)) • r t +
      (g R + (rd * rd * h R + R * (-V_eff') * h R + R * rd * (h' * rd)) -
        (R * rd * h R) * (rd / R)) • rPerp (r t) (r' t) by
      rw [hvel, ← hℓ]; module).trans ?_
  rw [show g' * rd + g R * (rd / R) - R * rd * h R * (ℓ ^ 2 / R ^ 4) =
      rd / R * (g R + R * g' - ℓ ^ 2 / R ^ 2 * h R) by field_simp [hn]; ring,
    show g R + (rd * rd * h R + R * -V_eff' * h R + R * rd * (h' * rd)) -
      R * rd * h R * (rd / R) =
      R * (2 * (ℰ - V_eff R) * h' - V_eff' * h R + g R / R) by
      have h1 : rd * rd = 2 * (ℰ - V_eff R) := by rw [← sq, hrd2]
      field_simp [hn]; linear_combination (R * h') * h1]

/-- Conservation of `genLRL` under `(e1)` and `(e2)` without requiring `radialSpeed ≠ 0`. -/
theorem hasDerivAt_genLRL_zero {m ℓ ℰ : ℝ} (hm : m ≠ 0) {f V_eff g h : ℝ → ℝ} {V_eff' g' h' : ℝ}
    {r r' r'' : ℝ → Vec3} {t : ℝ} (hr : HasDerivAt r (r' t) t) (hr' : HasDerivAt r' (r'' t) t)
    (hrt : r t ≠ 0) (hNL : m • r'' t = (f ‖r t‖ / ‖r t‖) • r t)
    (hℓ : ℓ = ‖specAngMomVec (r t) (r' t)‖)
    (hf : f ‖r t‖ = -m * (V_eff' + ℓ ^ 2 / ‖r t‖ ^ 3))
    (hE : radialSpeed (r t) (r' t) ^ 2 / 2 + V_eff ‖r t‖ = ℰ)
    (hg : HasDerivAt g g' ‖r t‖) (hh : HasDerivAt h h' ‖r t‖)
    (he1 : 2 * (ℰ - V_eff ‖r t‖) * h' - V_eff' * h ‖r t‖ + g ‖r t‖ / ‖r t‖ = 0)
    (he2 : (g ‖r t‖ + ‖r t‖ * g') - ℓ ^ 2 / ‖r t‖ ^ 2 * h ‖r t‖ = 0) :
    HasDerivAt (fun s ↦ genLRL g h (r s) (r' s)) 0 t := by
  simpa [he1, he2] using hasDerivAt_genLRL hm hr hr' hrt hNL hℓ hf hE hg hh

/-- Radial derivative of the modulus combination `r² g(r)² + 2 ℓ² h(r)² (ℰ - V_eff(r))`. -/
theorem hasDerivAt_genLRL_modulus_sq {V_eff g h : ℝ → ℝ} {V_eff' g' h' ℓ ℰ r : ℝ}
    (hV : HasDerivAt V_eff V_eff' r) (hg : HasDerivAt g g' r) (hh : HasDerivAt h h' r) :
    HasDerivAt (fun ρ ↦ ρ ^ 2 * g ρ ^ 2 + 2 * ℓ ^ 2 * h ρ ^ 2 * (ℰ - V_eff ρ))
      (2 * r * g r * (g r + r * g') + 4 * ℓ ^ 2 * h r * h' * (ℰ - V_eff r) -
        2 * ℓ ^ 2 * h r ^ 2 * V_eff') r := by
  have h1 : HasDerivAt (fun ρ ↦ ρ ^ 2 * g ρ ^ 2) (2 * r * g r * (g r + r * g')) r :=
    ((hasDerivAt_pow 2 r).mul (hg.pow 2)).congr_deriv (by simp only [Pi.pow_apply]; ring)
  have h2 : HasDerivAt (fun ρ ↦ 2 * ℓ ^ 2 * h ρ ^ 2 * (ℰ - V_eff ρ))
      (4 * ℓ ^ 2 * h r * h' * (ℰ - V_eff r) - 2 * ℓ ^ 2 * h r ^ 2 * V_eff') r :=
    (((hh.pow 2).const_mul (2 * ℓ ^ 2)).mul (hV.const_sub ℰ)).congr_deriv
      (by simp only [Pi.pow_apply]; ring)
  exact (h1.add h2).congr_deriv (by ring)

/-- Equivalence of `(aiuto)` with vanishing radial derivative of the modulus combination,
and its derivation from `(e1)` and `(e2)`. -/
theorem aiuto_iff_modulus_deriv_zero {V_eff g h : ℝ → ℝ} {V_eff' g' h' ℓ ℰ r : ℝ} (hℓ : ℓ ≠ 0) :
    2 * h r * h' * (ℰ - V_eff r) - V_eff' * h r ^ 2 =
      -(1 / (2 * ℓ ^ 2)) * (2 * r * g r * (g r + r * g')) ↔
      2 * r * g r * (g r + r * g') + 4 * ℓ ^ 2 * h r * h' * (ℰ - V_eff r) -
        2 * ℓ ^ 2 * h r ^ 2 * V_eff' = 0 := by
  constructor <;> intro h
  · field_simp [hℓ] at h; linarith
  · field_simp [hℓ]; linarith

theorem aiuto_of_e1_e2 {V_eff g h : ℝ → ℝ} {V_eff' g' h' ℓ ℰ r : ℝ} (hr : r ≠ 0) (hℓ : ℓ ≠ 0)
    (he1 : 2 * (ℰ - V_eff r) * h' - V_eff' * h r + g r / r = 0)
    (he2 : (g r + r * g') - ℓ ^ 2 / r ^ 2 * h r = 0) :
    2 * h r * h' * (ℰ - V_eff r) - V_eff' * h r ^ 2 =
      -(1 / (2 * ℓ ^ 2)) * (2 * r * g r * (g r + r * g')) := by
  rw [aiuto_iff_modulus_deriv_zero hℓ]
  have h1 : 2 * (ℰ - V_eff r) * h' - V_eff' * h r = -(g r / r) := by linarith
  have h2 : g r + r * g' = ℓ ^ 2 / r ^ 2 * h r := by linarith
  rw [h2]; field_simp [hr] at h1 ⊢; linear_combination (2 * ℓ ^ 2 * h r) * h1

/-- Linear dependence of `(e3)` and `(e4)`: `(ℓ² / (r g)) * e3 + e4 = 0`. -/
theorem e3_e4_dependent {g h : ℝ → ℝ} {g' ℓ r : ℝ} (hr : r ≠ 0) (hg : g r ≠ 0) (hℓ : ℓ ≠ 0) :
    (ℓ ^ 2 / (r * g r)) * (h r * g r / r - (1 / (2 * ℓ ^ 2)) * (2 * r * g r * (g r + r * g'))) +
      ((g r + r * g') - ℓ ^ 2 / r ^ 2 * h r) = 0 := by
  field_simp [hr, hg, hℓ]; ring

/-- Equivalence of `(e6)` with `(aiuto)` and, given `(e5)`, with `(e1)`. -/
theorem e6_iff_aiuto {V_eff g h : ℝ → ℝ} {V_eff' g' h' ℓ ℰ r : ℝ} (hh : h r ≠ 0) (hℓ : ℓ ≠ 0) :
    V_eff' + (1 / h r ^ 2) * (2 * h r * h') * V_eff r =
      (ℰ / h r ^ 2) * (2 * h r * h') +
        (1 / (2 * ℓ ^ 2 * h r ^ 2)) * (2 * r * g r * (g r + r * g')) ↔
      2 * h r * h' * (ℰ - V_eff r) - V_eff' * h r ^ 2 =
        -(1 / (2 * ℓ ^ 2)) * (2 * r * g r * (g r + r * g')) := by
  constructor <;> intro h <;> field_simp [hh, hℓ] at h ⊢ <;> linarith

theorem e1_iff_e6_of_e5 {V_eff g h : ℝ → ℝ} {V_eff' g' h' ℓ ℰ r : ℝ} (hr : r ≠ 0) (hh : h r ≠ 0)
    (hℓ : ℓ ≠ 0) (he5 : g r + r * g' = ℓ ^ 2 / r ^ 2 * h r) :
    2 * (ℰ - V_eff r) * h' - V_eff' * h r + g r / r = 0 ↔
      V_eff' + (1 / h r ^ 2) * (2 * h r * h') * V_eff r =
        (ℰ / h r ^ 2) * (2 * h r * h') +
          (1 / (2 * ℓ ^ 2 * h r ^ 2)) * (2 * r * g r * (g r + r * g')) := by
  rw [e6_iff_aiuto hh hℓ, he5]
  constructor <;> intro heq <;> field_simp [hr, hh, hℓ] at heq ⊢ <;> linarith

/-! ### Section 3: Decoupled Second-Order ODE `(equah)` and `(equaG)` -/

/-- First-order coefficient `P₁(r)` in the decoupled ODE `(equah)`. -/
noncomputable def odeP1 (V_eff V_eff' : ℝ → ℝ) (ℰ r : ℝ) : ℝ :=
  (4 * (ℰ - V_eff r) - 3 * r * V_eff' r) / (2 * r * (ℰ - V_eff r))

theorem odeP1_def : odeP1 = fun V_eff V_eff' ℰ r ↦
    (4 * (ℰ - V_eff r) - 3 * r * V_eff' r) / (2 * r * (ℰ - V_eff r)) := by rfl

@[simp, grind =] theorem odeP1_apply (V_eff V_eff' : ℝ → ℝ) (ℰ r : ℝ) :
    odeP1 V_eff V_eff' ℰ r =
      (4 * (ℰ - V_eff r) - 3 * r * V_eff' r) / (2 * r * (ℰ - V_eff r)) := by rfl

/-- Zeroth-order coefficient `P₂(r)` in the decoupled ODE `(equah)`. -/
noncomputable def odeP2 (V_eff V_eff' V_eff'' : ℝ → ℝ) (ℰ ℓ r : ℝ) : ℝ :=
  -(r ^ 4 * (V_eff'' r + (2 / r) * V_eff' r) - ℓ ^ 2) / (2 * r ^ 4 * (ℰ - V_eff r))

theorem odeP2_def : odeP2 = fun V_eff V_eff' V_eff'' ℰ ℓ r ↦
    -(r ^ 4 * (V_eff'' r + (2 / r) * V_eff' r) - ℓ ^ 2) / (2 * r ^ 4 * (ℰ - V_eff r)) := by rfl

@[simp, grind =] theorem odeP2_apply (V_eff V_eff' V_eff'' : ℝ → ℝ) (ℰ ℓ r : ℝ) :
    odeP2 V_eff V_eff' V_eff'' ℰ ℓ r =
      -(r ^ 4 * (V_eff'' r + (2 / r) * V_eff' r) - ℓ ^ 2) / (2 * r ^ 4 * (ℰ - V_eff r)) := by rfl

/-- Reconstruction `(equaG)` of `g(r)` from `h(r)` and `h'(r)`. -/
noncomputable def gFromH (V_eff V_eff' : ℝ → ℝ) (ℰ : ℝ) (h h' : ℝ → ℝ) (r : ℝ) : ℝ :=
  r * h r * V_eff' r - 2 * r * h' r * (ℰ - V_eff r)

theorem gFromH_def : gFromH = fun V_eff V_eff' ℰ h h' r ↦
    r * h r * V_eff' r - 2 * r * h' r * (ℰ - V_eff r) := by rfl

@[simp, grind =] theorem gFromH_apply (V_eff V_eff' : ℝ → ℝ) (ℰ : ℝ) (h h' : ℝ → ℝ) (r : ℝ) :
    gFromH V_eff V_eff' ℰ h h' r = r * h r * V_eff' r - 2 * r * h' r * (ℰ - V_eff r) := by rfl

/-- `gFromH` satisfies `(e1)` identically whenever `r ≠ 0`. -/
theorem e1_gFromH (V_eff V_eff' h h' : ℝ → ℝ) (ℰ : ℝ) {r : ℝ} (hr : r ≠ 0) :
    2 * (ℰ - V_eff r) * h' r - V_eff' r * h r + gFromH V_eff V_eff' ℰ h h' r / r = 0 := by
  rw [gFromH_apply]; field_simp [hr]; ring

/-- Derivative of `ρ ↦ ρ * gFromH V_eff V_eff' ℰ h h' ρ`. -/
theorem hasDerivAt_mul_gFromH {V_eff V_eff' V_eff'' h h' h'' : ℝ → ℝ} {ℰ r : ℝ}
    (hV : HasDerivAt V_eff (V_eff' r) r) (hV' : HasDerivAt V_eff' (V_eff'' r) r)
    (hh : HasDerivAt h (h' r) r) (hh' : HasDerivAt h' (h'' r) r) :
    HasDerivAt (fun ρ ↦ ρ * gFromH V_eff V_eff' ℰ h h' ρ)
      (-2 * r ^ 2 * (ℰ - V_eff r) * h'' r +
        (3 * r ^ 2 * V_eff' r - 4 * r * (ℰ - V_eff r)) * h' r +
        (r ^ 2 * V_eff'' r + 2 * r * V_eff' r) * h r) r := by
  have ht1 : HasDerivAt (fun ρ ↦ ρ ^ 2 * h ρ * V_eff' ρ)
      (2 * r * h r * V_eff' r + r ^ 2 * h' r * V_eff' r + r ^ 2 * h r * V_eff'' r) r :=
    (((hasDerivAt_pow 2 r).mul hh).mul hV').congr_deriv (by simp only [Pi.mul_apply]; ring)
  have ht2 : HasDerivAt (fun ρ ↦ 2 * ρ ^ 2 * h' ρ * (ℰ - V_eff ρ))
      (4 * r * h' r * (ℰ - V_eff r) + 2 * r ^ 2 * h'' r * (ℰ - V_eff r) -
        2 * r ^ 2 * h' r * V_eff' r) r :=
    ((((hasDerivAt_pow 2 r).const_mul 2).mul hh').mul (hV.const_sub ℰ)).congr_deriv
      (by simp only [Pi.mul_apply]; ring)
  refine ((ht1.sub ht2).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)).congr_deriv (by ring)
  simp only [Pi.sub_apply, gFromH_apply]; ring

/-- Decoupling equivalence: with `g = gFromH ...`, `(e1) ∧ (e2)` holds iff `h` solves
`(equah)`. -/
theorem equah_iff_e1_e2 {V_eff V_eff' V_eff'' h h' h'' : ℝ → ℝ} {ℰ ℓ r rg' : ℝ}
    (hr : r ≠ 0) (hEV : ℰ - V_eff r ≠ 0) (hV : HasDerivAt V_eff (V_eff' r) r)
    (hV' : HasDerivAt V_eff' (V_eff'' r) r) (hh : HasDerivAt h (h' r) r)
    (hh' : HasDerivAt h' (h'' r) r)
    (hrg : HasDerivAt (fun ρ ↦ ρ * gFromH V_eff V_eff' ℰ h h' ρ) rg' r) :
    (2 * (ℰ - V_eff r) * h' r - V_eff' r * h r + gFromH V_eff V_eff' ℰ h h' r / r = 0 ∧
        rg' - ℓ ^ 2 / r ^ 2 * h r = 0) ↔
      h'' r + odeP1 V_eff V_eff' ℰ r * h' r + odeP2 V_eff V_eff' V_eff'' ℰ ℓ r * h r = 0 := by
  have heq := hrg.unique (hasDerivAt_mul_gFromH hV hV' hh hh')
  rw [heq, odeP1_apply, odeP2_apply]
  refine ⟨fun ⟨_, h2⟩ ↦ ?_, fun hode ↦ ⟨e1_gFromH V_eff V_eff' h h' ℰ hr, ?_⟩⟩
  · field_simp [hr, hEV] at h2 ⊢; linarith
  · field_simp [hr, hEV] at hode ⊢; linarith

/-- Derivative of `ρ ↦ √(2 (ℰ - V_eff ρ)) * h ρ` when `0 < ℰ - V_eff r`. -/
theorem hasDerivAt_sqrt_mul_h {V_eff V_eff' h h' : ℝ → ℝ} {ℰ r : ℝ}
    (hpos : 0 < ℰ - V_eff r) (hV : HasDerivAt V_eff (V_eff' r) r)
    (hh : HasDerivAt h (h' r) r) :
    HasDerivAt (fun ρ ↦ Real.sqrt (2 * (ℰ - V_eff ρ)) * h ρ)
      (Real.sqrt (2 * (ℰ - V_eff r)) * h' r -
        V_eff' r * h r / Real.sqrt (2 * (ℰ - V_eff r))) r := by
  have h2pos : 0 < 2 * (ℰ - V_eff r) := by linarith
  have hsq : HasDerivAt (fun ρ ↦ Real.sqrt (2 * (ℰ - V_eff ρ)))
      (-V_eff' r / Real.sqrt (2 * (ℰ - V_eff r))) r := by
    refine ((Real.hasDerivAt_sqrt h2pos.ne').comp r
      ((hV.const_sub ℰ).const_mul 2)).congr_deriv ?_
    have hs : Real.sqrt (2 * (ℰ - V_eff r)) ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
    field_simp [hs]
  exact (hsq.mul hh).congr_deriv (by ring)

/-- Square-root derivative identity for `gFromH`:
`gFromH = -r √(2(ℰ - V_eff)) d/dr(√(2(ℰ - V_eff)) h)`. -/
theorem gFromH_eq_deriv_sqrt {V_eff V_eff' h h' : ℝ → ℝ} {ℰ r d : ℝ}
    (hpos : 0 < ℰ - V_eff r) (hV : HasDerivAt V_eff (V_eff' r) r)
    (hh : HasDerivAt h (h' r) r)
    (hd : HasDerivAt (fun ρ ↦ Real.sqrt (2 * (ℰ - V_eff ρ)) * h ρ) d r) :
    gFromH V_eff V_eff' ℰ h h' r = -r * Real.sqrt (2 * (ℰ - V_eff r)) * d := by
  have h2pos : 0 < 2 * (ℰ - V_eff r) := by linarith
  have hs : Real.sqrt (2 * (ℰ - V_eff r)) ≠ 0 := (Real.sqrt_pos.mpr h2pos).ne'
  rw [hd.unique (hasDerivAt_sqrt_mul_h hpos hV hh), gFromH_apply]
  field_simp [hs]; rw [Real.sq_sqrt h2pos.le]; ring

/-! ### Section 4: Constant `h = a` Consistency Check and Table 1 -/

private theorem hasDerivAt_const_div_pow (c : ℝ) (n : ℕ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (fun ρ ↦ c / ρ ^ n) (-(n : ℝ) * c / r ^ (n + 1)) r := by
  refine ((((hasDerivAt_pow n r).inv (pow_ne_zero n hr)).const_mul c).congr_of_eventuallyEq
    (.of_forall fun ρ ↦ (div_eq_mul_inv c (ρ ^ n)).symm)).congr_deriv ?_
  cases n with
  | zero => simp
  | succ k =>
    have hk : r ^ k ≠ 0 := pow_ne_zero k hr
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, pow_succ]
    field_simp [hr, hk]

/-- Consistency check for constant `h(r) = a`: `(e5)`, `(e6)`, `(e1)`, and modulus constant. -/
theorem const_h_check {a b ℓ ℰ r : ℝ} (ha : a ≠ 0) (hℓ : ℓ ≠ 0) (hr : r ≠ 0) :
    let h : ℝ → ℝ := fun _ ↦ a
    let g : ℝ → ℝ := fun ρ ↦ -a * ℓ ^ 2 / ρ ^ 2 + b / ρ
    let V_eff : ℝ → ℝ := fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) - b / (a * ρ)
    let g' : ℝ := 2 * a * ℓ ^ 2 / r ^ 3 - b / r ^ 2
    let V_eff' : ℝ := b / (a * r ^ 2) - ℓ ^ 2 / r ^ 3
    HasDerivAt g g' r ∧ HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      HasDerivAt V_eff V_eff' r ∧
      (g r + r * g' = ℓ ^ 2 / r ^ 2 * h r) ∧
      (2 * (ℰ - V_eff r) * 0 - V_eff' * h r + g r / r = 0) ∧
      (V_eff' + (1 / h r ^ 2) * (2 * h r * 0) * V_eff r =
        (ℰ / h r ^ 2) * (2 * h r * 0) +
          (1 / (2 * ℓ ^ 2 * h r ^ 2)) * (2 * r * g r * (g r + r * g'))) ∧
      r ^ 2 * g r ^ 2 + 2 * ℓ ^ 2 * h r ^ 2 * (ℰ - V_eff r) = b ^ 2 + 2 * ℰ * a ^ 2 * ℓ ^ 2 := by
  intro h g V_eff g' V_eff'
  have hg : HasDerivAt g g' r :=
    ((hasDerivAt_const_div_pow (-a * ℓ ^ 2) 2 hr).add
      ((hasDerivAt_inv hr).const_mul b |>.congr_of_eventuallyEq
        (.of_forall fun ρ ↦ (div_eq_mul_inv b ρ).symm))).congr_deriv (by
          dsimp only [g']; field_simp [hr]; ring)
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r :=
    ((hasDerivAt_id r).mul hg).congr_deriv (by
      dsimp only [h, g, g', id_eq]; field_simp [hr]; ring)
  have hV : HasDerivAt V_eff V_eff' r := by
    have h1 := hasDerivAt_const_div_pow (ℓ ^ 2 / 2) 2 hr
    have h2 := (hasDerivAt_inv hr).const_mul (b / a)
    refine ((h1.sub h2).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.sub_apply, V_eff]; ring
    · dsimp only [V_eff']; field_simp [hr, ha]; ring
  refine ⟨hg, hrg, hV, by dsimp only [h, g, g']; field_simp [hr]; ring,
    by dsimp only [h, g, V_eff']; field_simp [hr, ha]; ring,
    by dsimp only [h, g, g', V_eff']; field_simp [hr, ha, hℓ]; ring,
    by dsimp only [h, g, V_eff]; field_simp [hr, ha]; ring⟩

/-- Constant `h = -1`, `b = -k_N` reproduces the standard Kepler LRL vector `specKeplerLRL`. -/
theorem const_h_matches_kepler (k_N : ℝ) (r r' : Vec3) :
    let ℓ := ‖specAngMomVec r r'‖
    genLRL (fun ρ ↦ -(-1 : ℝ) * ℓ ^ 2 / ρ ^ 2 + (-k_N) / ρ) (fun _ ↦ -1) r r' =
      specKeplerLRL k_N r r' := by
  intro ℓ
  rw [genLRL_apply, specKeplerLRL_apply, cross_vel_specAngMomVec_eq_rPerp]
  by_cases hr : r = 0
  · simp [hr]
  · rw [show -(-1 : ℝ) * ℓ ^ 2 / ‖r‖ ^ 2 + -k_N / ‖r‖ = ℓ ^ 2 / ‖r‖ ^ 2 - k_N / ‖r‖ by ring,
      sub_smul, show ‖r‖ * radialSpeed r r' * -1 = -(‖r‖ * radialSpeed r r') by ring, neg_smul]
    module

/-- Table 1, row 1 (`h(r) = a r`, `ℰ = 0`, `r > 0`, `a ≠ 0`): satisfies `(e5)` and `(e1)`. -/
theorem table1_row1 {a c₁ c₂ ℓ r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    let h : ℝ → ℝ := fun ρ ↦ a * ρ
    let g : ℝ → ℝ := fun ρ ↦ c₁ / ρ + a * ℓ ^ 2 * Real.log ρ / ρ
    let V_eff : ℝ → ℝ := fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) +
      (ℓ ^ 2 / 2) * Real.log ρ ^ 2 / ρ ^ 2 + (c₁ / a) * Real.log ρ / ρ ^ 2 + c₂ / ρ ^ 2
    let V_eff' : ℝ := -ℓ ^ 2 / r ^ 3 + ℓ ^ 2 * Real.log r / r ^ 3 -
      ℓ ^ 2 * Real.log r ^ 2 / r ^ 3 + c₁ / (a * r ^ 3) -
      2 * c₁ * Real.log r / (a * r ^ 3) - 2 * c₂ / r ^ 3
    HasDerivAt h a r ∧ HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      HasDerivAt V_eff V_eff' r ∧
      2 * (0 - V_eff r) * a - V_eff' * h r + g r / r = 0 := by
  intro h g V_eff V_eff'
  have hr0 : r ≠ 0 := hr.ne'
  have hh : HasDerivAt h a r := by simpa using (hasDerivAt_id r).const_mul a
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    have hev : (fun ρ ↦ ρ * g ρ) =ᶠ[nhds r] (fun ρ ↦ c₁ + a * ℓ ^ 2 * Real.log ρ) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun ρ hρ ↦ by
        dsimp only [g]; field_simp [ne_of_gt hρ]
    refine ((((Real.hasDerivAt_log hr0).const_mul (a * ℓ ^ 2)).const_add
      c₁).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [h]; field_simp [hr0]
  have hV : HasDerivAt V_eff V_eff' r := by
    have hlog := Real.hasDerivAt_log hr0
    have h1 := hasDerivAt_const_div_pow (ℓ ^ 2 / 2) 2 hr0
    have h2 : HasDerivAt (fun ρ ↦ (ℓ ^ 2 / 2) * Real.log ρ ^ 2 / ρ ^ 2)
        (ℓ ^ 2 * Real.log r / r ^ 3 - ℓ ^ 2 * Real.log r ^ 2 / r ^ 3) r :=
      (((hlog.pow 2).const_mul (ℓ ^ 2 / 2)).div (hasDerivAt_pow 2 r)
        (pow_ne_zero 2 hr0)).congr_deriv (by simp only [Pi.pow_apply]; field_simp [hr0]; ring)
    have h3 : HasDerivAt (fun ρ ↦ (c₁ / a) * Real.log ρ / ρ ^ 2)
        (c₁ / (a * r ^ 3) - 2 * c₁ * Real.log r / (a * r ^ 3)) r :=
      ((hlog.const_mul (c₁ / a)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr0)).congr_deriv
        (by field_simp [hr0, ha]; ring)
    have h4 := hasDerivAt_const_div_pow c₂ 2 hr0
    refine (((h1.add h2).add h3).add h4).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)
      |>.congr_deriv ?_
    · simp only [Pi.add_apply, V_eff]; ring
    · dsimp only [V_eff']; field_simp [hr0, ha]; ring
  exact ⟨hh, hrg, hV, by dsimp only [h, g, V_eff, V_eff']; field_simp [hr0, ha]; ring⟩

/-- Table 1, row 2 (`h(r) = a r²`, `ℰ = 0`, `r ≠ 0`, `a ≠ 0`): satisfies `(e5)` and `(e1)`. -/
theorem table1_row2 {a c₁ c₂ ℓ r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) :
    let h : ℝ → ℝ := fun ρ ↦ a * ρ ^ 2
    let g : ℝ → ℝ := fun ρ ↦ a * ℓ ^ 2 + c₁ / ρ
    let V_eff : ℝ → ℝ := fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) + c₁ / (a * ρ ^ 3) + c₂ / ρ ^ 4
    let V_eff' : ℝ := -ℓ ^ 2 / r ^ 3 - 3 * c₁ / (a * r ^ 4) - 4 * c₂ / r ^ 5
    HasDerivAt h (2 * a * r) r ∧ HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      HasDerivAt V_eff V_eff' r ∧
      2 * (0 - V_eff r) * (2 * a * r) - V_eff' * h r + g r / r = 0 := by
  intro h g V_eff V_eff'
  have hh : HasDerivAt h (2 * a * r) r :=
    ((hasDerivAt_pow 2 r).const_mul a).congr_deriv (by ring)
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    have hev : (fun ρ ↦ ρ * g ρ) =ᶠ[nhds r] (fun ρ ↦ a * ℓ ^ 2 * ρ + c₁) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hr) fun ρ hρ ↦ by
        dsimp only [g]; field_simp [hρ]
    exact ((((hasDerivAt_id r).const_mul (a * ℓ ^ 2)).add_const c₁).congr_of_eventuallyEq
      hev).congr_deriv (by dsimp only [h]; field_simp [hr])
  have hV : HasDerivAt V_eff V_eff' r := by
    have h1 := hasDerivAt_const_div_pow (ℓ ^ 2 / 2) 2 hr
    have h2 := hasDerivAt_const_div_pow (c₁ / a) 3 hr
    have h3 := hasDerivAt_const_div_pow c₂ 4 hr
    refine (((h1.add h2).add h3).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, V_eff]; ring
    · dsimp only [V_eff']; field_simp [hr, ha]; ring
  exact ⟨hh, hrg, hV, by dsimp only [h, g, V_eff, V_eff']; field_simp [hr, ha]; ring⟩

/-- Table 1, row 3 (`h(r) = a r³`, `ℰ = 0`, `r ≠ 0`, `a ≠ 0`): satisfies `(e5)` and `(e1)`. -/
theorem table1_row3 {a c₁ c₂ ℓ r : ℝ} (ha : a ≠ 0) (hr : r ≠ 0) :
    let h : ℝ → ℝ := fun ρ ↦ a * ρ ^ 3
    let g : ℝ → ℝ := fun ρ ↦ a * ℓ ^ 2 / 2 * ρ + c₁ / ρ
    let V_eff : ℝ → ℝ := fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) - 3 * ℓ ^ 2 / (8 * ρ ^ 2) +
      c₁ / (2 * a * ρ ^ 4) + c₂ / ρ ^ 6
    let V_eff' : ℝ := -ℓ ^ 2 / (4 * r ^ 3) - 2 * c₁ / (a * r ^ 5) - 6 * c₂ / r ^ 7
    HasDerivAt h (3 * a * r ^ 2) r ∧ HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      HasDerivAt V_eff V_eff' r ∧
      2 * (0 - V_eff r) * (3 * a * r ^ 2) - V_eff' * h r + g r / r = 0 := by
  intro h g V_eff V_eff'
  have hh : HasDerivAt h (3 * a * r ^ 2) r :=
    ((hasDerivAt_pow 3 r).const_mul a).congr_deriv (by ring)
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    have hev : (fun ρ ↦ ρ * g ρ) =ᶠ[nhds r] (fun ρ ↦ a * ℓ ^ 2 / 2 * ρ ^ 2 + c₁) :=
      Filter.Eventually.mono (isOpen_ne.mem_nhds hr) fun ρ hρ ↦ by
        dsimp only [g]; field_simp [hρ]
    exact ((((hasDerivAt_pow 2 r).const_mul (a * ℓ ^ 2 / 2)).add_const
      c₁).congr_of_eventuallyEq hev).congr_deriv (by dsimp only [h]; field_simp [hr]; ring)
  have hV : HasDerivAt V_eff V_eff' r := by
    have h1 := hasDerivAt_const_div_pow (ℓ ^ 2 / 8) 2 hr
    have h2 := hasDerivAt_const_div_pow (c₁ / (2 * a)) 4 hr
    have h3 := hasDerivAt_const_div_pow c₂ 6 hr
    refine (((h1.add h2).add h3).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_)).congr_deriv ?_
    · simp only [Pi.add_apply, V_eff]; ring
    · dsimp only [V_eff']; field_simp [hr, ha]; ring
  exact ⟨hh, hrg, hV, by dsimp only [h, g, V_eff, V_eff']; field_simp [hr, ha]; ring⟩

private theorem rpow_neg_three_halves_eq {r : ℝ} (hr : 0 < r) :
    r ^ (-(3 : ℝ) / 2) = (r * Real.sqrt r)⁻¹ := by
  rw [show (-(3 : ℝ) / 2) = -((1 : ℝ) + 1 / 2) by norm_num, Real.rpow_neg hr.le,
    Real.rpow_add hr, Real.rpow_one, Real.sqrt_eq_rpow]

private theorem hasDerivAt_inv_mul_sqrt {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun ρ ↦ (ρ * Real.sqrt ρ)⁻¹) (-(3 / 2) / (r ^ 2 * Real.sqrt r)) r := by
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hprod : HasDerivAt (fun ρ ↦ ρ * Real.sqrt ρ) ((3 / 2) * Real.sqrt r) r := by
    refine ((hasDerivAt_id r).mul (Real.hasDerivAt_sqrt hr.ne')).congr_deriv ?_
    simp only [id_eq]; field_simp [hs]; rw [Real.sq_sqrt hr.le]; ring
  refine (hprod.inv (mul_ne_zero hr.ne' hs)).congr_deriv ?_
  field_simp [hr.ne', hs]

/-- Counterexample for Table 1, row 4 (`h(r) = a √r`, source line 507): printed `g(r)` violates
`(e5)` for all `r > 0, a ≠ 0, ℓ ≠ 0`, and printed `V_eff(r)` with stray `m ≠ 1` violates `(e1)`
at `ℰ = 0`. -/
theorem erratum_table1_row4_g_and_Veff {a c₁ c₂ ℓ m r : ℝ} (ha : a ≠ 0) (hℓ : ℓ ≠ 0)
    (hm0 : m ≠ 0) (hm1 : m ≠ 1) (hr : 0 < r) :
    let h : ℝ → ℝ := fun ρ ↦ a * Real.sqrt ρ
    let g_paper : ℝ → ℝ := fun ρ ↦ c₁ / ρ - 2 * a * ℓ ^ 2 / Real.sqrt ρ
    let g_rep : ℝ → ℝ := fun ρ ↦ c₁ / ρ - 2 * a * ℓ ^ 2 * ρ ^ (-(3 : ℝ) / 2)
    let V_paper : ℝ → ℝ := fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) + 3 * ℓ ^ 2 / (2 * m * ρ ^ 2) -
      2 * c₁ / (a * ρ * Real.sqrt ρ) + c₂ / ρ
    let V_paper' : ℝ := -ℓ ^ 2 / r ^ 3 - 3 * ℓ ^ 2 / (m * r ^ 3) +
      3 * c₁ / (a * r ^ 2 * Real.sqrt r) - c₂ / r ^ 2
    HasDerivAt (fun ρ ↦ ρ * g_paper ρ) (-a * ℓ ^ 2 / Real.sqrt r) r ∧
      -a * ℓ ^ 2 / Real.sqrt r ≠ ℓ ^ 2 / r ^ 2 * h r ∧
      HasDerivAt V_paper V_paper' r ∧
      2 * (0 - V_paper r) * (a / (2 * Real.sqrt r)) - V_paper' * h r + g_rep r / r ≠ 0 := by
  intro h g_paper g_rep V_paper V_paper'
  have hr0 : r ≠ 0 := hr.ne'
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hrg_paper : HasDerivAt (fun ρ ↦ ρ * g_paper ρ) (-a * ℓ ^ 2 / Real.sqrt r) r := by
    have hev : (fun ρ ↦ ρ * g_paper ρ) =ᶠ[nhds r] (fun ρ ↦ c₁ - 2 * a * ℓ ^ 2 * Real.sqrt ρ) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun ρ hρ ↦ by
        dsimp only [g_paper]
        have hsρ : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
        field_simp [ne_of_gt hρ, hsρ]
        ring_nf; rw [Real.sq_sqrt hρ.le]
    exact ((((Real.hasDerivAt_sqrt hr0).const_mul (2 * a * ℓ ^ 2)).const_sub
      c₁).congr_of_eventuallyEq hev).congr_deriv (by field_simp [hs])
  have hfail_e5 : -a * ℓ ^ 2 / Real.sqrt r ≠ ℓ ^ 2 / r ^ 2 * h r := by
    intro heq; dsimp only [h] at heq
    field_simp [hr0, hs] at heq
    rw [Real.sq_sqrt hr.le] at heq
    nlinarith
  have hVp : HasDerivAt V_paper V_paper' r := by
    have h1 := hasDerivAt_const_div_pow (ℓ ^ 2 / 2 + 3 * ℓ ^ 2 / (2 * m)) 2 hr0
    have h2 := (hasDerivAt_inv_mul_sqrt hr).const_mul (2 * c₁ / a)
    have h3 := (hasDerivAt_inv hr0).const_mul c₂
    refine ((h1.sub h2).add h3).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_) |>.congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, V_paper]; ring
    · dsimp only [V_paper']; field_simp [hr0, ha, hm0, hs]; ring
  have hfail_e1 :
      2 * (0 - V_paper r) * (a / (2 * Real.sqrt r)) - V_paper' * h r + g_rep r / r ≠ 0 := by
    intro heq
    dsimp only [h, g_rep, V_paper, V_paper'] at heq
    rw [rpow_neg_three_halves_eq hr] at heq
    have hval : 3 * r * Real.sqrt r * a * ℓ ^ 2 * (1 - m) = 0 := by
      field_simp [hr0, ha, hm0, hs] at heq
      have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
      have hcube : Real.sqrt r ^ 3 = r * Real.sqrt r := by rw [pow_succ, hsq]
      ring_nf at heq
      rw [hsq, hcube] at heq
      linear_combination heq
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero three_ne_zero hr0) hs)
      ha) (pow_ne_zero 2 hℓ)) (sub_ne_zero.mpr hm1.symm) hval
  exact ⟨hrg_paper, hfail_e5, hVp, hfail_e1⟩

/-- Sharp repair for Table 1, row 4 (`h(r) = a √r`, `ℰ = 0`, `r > 0`, `a ≠ 0`):
`g(r) = c₁/r - 2 a ℓ² r^(-3/2)` and `V_eff(r) = ℓ²/(2r²) + 3ℓ²/(2r²) - 2c₁/(a r √r) + c₂/r`
satisfy `(e5)` and `(e1)`. -/
theorem table1_row4_repaired {a c₁ c₂ ℓ r : ℝ} (ha : a ≠ 0) (hr : 0 < r) :
    let h : ℝ → ℝ := fun ρ ↦ a * Real.sqrt ρ
    let g : ℝ → ℝ := fun ρ ↦ c₁ / ρ - 2 * a * ℓ ^ 2 * ρ ^ (-(3 : ℝ) / 2)
    let V_eff : ℝ → ℝ := fun ρ ↦ ℓ ^ 2 / (2 * ρ ^ 2) + 3 * ℓ ^ 2 / (2 * ρ ^ 2) -
      2 * c₁ / (a * ρ * Real.sqrt ρ) + c₂ / ρ
    let V_eff' : ℝ := -4 * ℓ ^ 2 / r ^ 3 + 3 * c₁ / (a * r ^ 2 * Real.sqrt r) - c₂ / r ^ 2
    HasDerivAt h (a / (2 * Real.sqrt r)) r ∧
      HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r ∧
      HasDerivAt V_eff V_eff' r ∧
      2 * (0 - V_eff r) * (a / (2 * Real.sqrt r)) - V_eff' * h r + g r / r = 0 := by
  intro h g V_eff V_eff'
  have hr0 : r ≠ 0 := hr.ne'
  have hs : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hh : HasDerivAt h (a / (2 * Real.sqrt r)) r :=
    ((Real.hasDerivAt_sqrt hr0).const_mul a).congr_deriv (by ring)
  have hrg : HasDerivAt (fun ρ ↦ ρ * g ρ) (ℓ ^ 2 / r ^ 2 * h r) r := by
    have hev : (fun ρ ↦ ρ * g ρ) =ᶠ[nhds r] (fun ρ ↦ c₁ - 2 * a * ℓ ^ 2 * (Real.sqrt ρ)⁻¹) :=
      Filter.Eventually.mono (isOpen_Ioi.mem_nhds hr) fun ρ hρ ↦ by
        dsimp only [g]; rw [rpow_neg_three_halves_eq hρ]
        have hsρ : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.mpr hρ).ne'
        field_simp [ne_of_gt hρ, hsρ]
    refine ((((Real.hasDerivAt_sqrt hr0).inv hs).const_mul (2 * a * ℓ ^ 2)).const_sub
      c₁).congr_of_eventuallyEq hev |>.congr_deriv ?_
    dsimp only [h]; field_simp [hr0, hs]
    rw [show Real.sqrt r ^ 4 = (Real.sqrt r ^ 2) ^ 2 by ring, Real.sq_sqrt hr.le]
  have hV : HasDerivAt V_eff V_eff' r := by
    have h1 := hasDerivAt_const_div_pow (2 * ℓ ^ 2) 2 hr0
    have h2 := (hasDerivAt_inv_mul_sqrt hr).const_mul (2 * c₁ / a)
    have h3 := (hasDerivAt_inv hr0).const_mul c₂
    refine ((h1.sub h2).add h3).congr_of_eventuallyEq (.of_forall fun ρ ↦ ?_) |>.congr_deriv ?_
    · simp only [Pi.add_apply, Pi.sub_apply, V_eff]; ring
    · dsimp only [V_eff']; field_simp [hr0, ha, hs]; ring
  refine ⟨hh, hrg, hV, ?_⟩
  dsimp only [h, g, V_eff, V_eff']
  rw [rpow_neg_three_halves_eq hr]
  have hsq : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr.le
  have hcube : Real.sqrt r ^ 3 = r * Real.sqrt r := by rw [pow_succ, hsq]
  field_simp [hr0, ha, hs]; ring_nf; rw [hsq, hcube]; ring

end

end Papers.arxiv_2305_04229
