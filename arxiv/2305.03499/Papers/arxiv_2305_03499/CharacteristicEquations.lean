module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Ancourt, Jacques Peter, Olivier
   Atinault, "Adjoint and direct characteristic equations for two-dimensional compressible Euler
   flows", arXiv:2305.03499 (v1), https://arxiv.org/abs/2305.03499v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_03499.Defs
public import Papers.arxiv_2305_03499.CauchySystem
public import Papers.arxiv_2305_03499.CofactorFormulas
public import Papers.arxiv_2305_03499.StreamtraceEquations
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Acoustic Characteristic Equations & Conservative-to-Primitive Equivalence

Characteristic slopes `t±` (`etapb`, `eteps`), quadratic dispersion relation (`e_deg2`), direct
characteristic equations along `C⁺` and `C⁻` in conservative variables (`e_dcpcm`, §3.4), and
equivalence with primitive characteristic equations (`ebase`, §3.1 and Appendix B) for
`arXiv:2305.03499v1`.

## Main declarations

- Characteristic slopes & dispersion (§3.4, `etapb`, `eteps`, `e_deg2`):
  `charQuadResidual_charSlopePlus`, `charQuadResidual_charSlopeMinus`,
  `charQuadResidual_eq_zero_iff`, `charSlopePlus_eq_tan_add`, `charSlopeMinus_eq_tan_sub`,
  `u_add_charSlopePlus_mul_v_ne_zero`, `u_add_charSlopeMinus_mul_v_ne_zero`.
- Conservative `C±` characteristic equation (§3.4, `e_dcpcm`):
  `normCompatDensityX_eq_neg_mul_conservativeCharForm`, `sum_minorY_euler_0_eq`,
  `conservativeCharForm_eq_zero_of_compat`.
- Conservative-to-primitive equivalence (§3.1, `ebase`, Appendix B):
  `conservativeCharForm_eq_mul_primitiveCharForm_plus`,
  `conservativeCharForm_eq_mul_primitiveCharForm_minus`,
  `conservativeCharForm_eq_tan_mul_primitiveCharForm_plus`,
  `primitiveCharForm_plus_eq_zero_of_compat`, `primitiveCharForm_minus_eq_zero_of_compat`,
  `hasDerivAt_flowAngle`, `hasDerivAt_flowSpeed`, `hasDerivAt_entropy`,
  `ebase_eq_primitiveCharForm`, `hasDerivAt_soundSpeed`, `hasDerivAt_machNumber`,
  `ebase_const_enthalpy_eq`, `ebase_isentropic_isoenergetic_eq`.

## Source correspondence

- `article_arxiv_v3.tex` §3.1 (lines 529–542, eqs. `ebase`, `esim`): primitive characteristic
  equations and isoenergetic/isentropic reductions.
- `article_arxiv_v3.tex` §3.4 (lines 897–924, eqs. `etapb`, `eteps`, `e_deg2`, `e_dcpcm`):
  characteristic slopes and direct characteristic differential form in conservative variables.
- `article_arxiv_v3.tex` Appendix B (lines 1241–1266): proportionality between conservative and
  primitive `C±` differential forms.
-/

public section

namespace Papers.arxiv_2305_03499

open Matrix

noncomputable section

/-! ### 1. Acoustic Characteristic Slopes `t⁺`, `t⁻` & Quadratic Dispersion (`e_deg2`) -/

private lemma charQuadResidual_eq_sub {γ u v H c t : ℝ}
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v)) :
    charQuadResidual γ u v H t = c ^ 2 * (1 + t ^ 2) - (t * u - v) ^ 2 := by
  rw [charQuadResidual_def, hc]
  ring

/-- The `C⁺` characteristic slope `t⁺` solves the dispersion quadratic `e_deg2`. -/
theorem charQuadResidual_charSlopePlus {γ u v H c : ℝ}
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hu : u ^ 2 ≠ c ^ 2) (hsup : c ^ 2 ≤ u ^ 2 + v ^ 2) :
    charQuadResidual γ u v H (charSlopePlus u v c) = 0 := by
  rw [charQuadResidual_eq_sub hc, charSlopePlus_def]
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hu
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup)
  field_simp [hden]
  linear_combination -c ^ 2 * (u ^ 2 - c ^ 2) * hsq

/-- The `C⁻` characteristic slope `t⁻` solves the dispersion quadratic `e_deg2`. -/
theorem charQuadResidual_charSlopeMinus {γ u v H c : ℝ}
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hu : u ^ 2 ≠ c ^ 2) (hsup : c ^ 2 ≤ u ^ 2 + v ^ 2) :
    charQuadResidual γ u v H (charSlopeMinus u v c) = 0 := by
  rw [charQuadResidual_eq_sub hc, charSlopeMinus_def]
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hu
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup)
  field_simp [hden]
  linear_combination -c ^ 2 * (u ^ 2 - c ^ 2) * hsq

/-- Complete root characterization of the dispersion quadratic `e_deg2` (`u² ≠ c²`):
`charQuadResidual γ u v H t = 0 ↔ t = t⁺ ∨ t = t⁻`. -/
theorem charQuadResidual_eq_zero_iff {γ u v H c t : ℝ}
    (hc : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hu : u ^ 2 ≠ c ^ 2) (hsup : c ^ 2 ≤ u ^ 2 + v ^ 2) :
    charQuadResidual γ u v H t = 0 ↔
      t = charSlopePlus u v c ∨ t = charSlopeMinus u v c := by
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr hu
  have hsq : Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hsup)
  rw [charQuadResidual_eq_sub hc, charSlopePlus_def, charSlopeMinus_def]
  have hmul_sq : (c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) ^ 2 =
      c ^ 2 * (u ^ 2 + v ^ 2 - c ^ 2) := by
    rw [mul_pow, hsq]
  have hfac : -(u ^ 2 - c ^ 2) * (c ^ 2 * (1 + t ^ 2) - (t * u - v) ^ 2) =
      ((u ^ 2 - c ^ 2) * t - (u * v + c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2))) *
      ((u ^ 2 - c ^ 2) * t - (u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2))) := by
    linear_combination hmul_sq
  constructor
  · intro h0
    have hprod : ((u ^ 2 - c ^ 2) * t - (u * v + c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2))) *
        ((u ^ 2 - c ^ 2) * t - (u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2))) = 0 := by
      rw [← hfac, h0, mul_zero]
    rcases mul_eq_zero.mp hprod with h1 | h2
    · left
      exact eq_div_of_mul_eq hden (by linear_combination h1)
    · right
      exact eq_div_of_mul_eq hden (by linear_combination h2)
  · rintro (rfl | rfl)
    · have hprod : -(u ^ 2 - c ^ 2) * (c ^ 2 * (1 +
          ((u * v + c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)) ^ 2) -
          (((u * v + c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)) * u - v) ^ 2) =
          0 := by
        rw [hfac, mul_div_cancel₀ _ hden, sub_self, zero_mul]
      exact (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr hden)
    · have hprod : -(u ^ 2 - c ^ 2) * (c ^ 2 * (1 +
          ((u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)) ^ 2) -
          (((u * v - c * Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)) / (u ^ 2 - c ^ 2)) * u - v) ^ 2) =
          0 := by
        rw [hfac, mul_div_cancel₀ _ hden, sub_self, mul_zero]
      exact (mul_eq_zero.mp hprod).resolve_left (neg_ne_zero.mpr hden)

private lemma tan_machAngle_eq {u v c : ℝ} (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) :
    Real.tan (Real.arcsin (1 / (Real.sqrt (u ^ 2 + v ^ 2) / c))) =
      c / Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) := by
  have huv_pos : 0 < u ^ 2 + v ^ 2 := lt_trans (sq_pos_of_pos hc) hsup
  have hnorm_pos : 0 < Real.sqrt (u ^ 2 + v ^ 2) := Real.sqrt_pos.mpr huv_pos
  have hinv : 1 / (Real.sqrt (u ^ 2 + v ^ 2) / c) = c / Real.sqrt (u ^ 2 + v ^ 2) :=
    one_div_div _ _
  rw [hinv, Real.tan_arcsin]
  have hsq1 : (c / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 = c ^ 2 / (u ^ 2 + v ^ 2) := by
    rw [div_pow, Real.sq_sqrt huv_pos.le]
  have hsub : 1 - (c / Real.sqrt (u ^ 2 + v ^ 2)) ^ 2 =
      (u ^ 2 + v ^ 2 - c ^ 2) / (u ^ 2 + v ^ 2) := by
    rw [hsq1, one_sub_div huv_pos.ne']
  rw [hsub, Real.sqrt_div (sub_nonneg.mpr hsup.le), div_div_div_cancel_right₀ hnorm_pos.ne']

private lemma ne_odd_pi_div_two_of_cos_ne_zero {x : ℝ} (hx : Real.cos x ≠ 0) :
    ∀ k : ℤ, x ≠ (2 * ↑k + 1) * Real.pi / 2 :=
  fun k hk ↦ hx (Real.cos_eq_zero_iff.mpr ⟨k, hk⟩)

private lemma cos_machAngle_ne_zero {u v c : ℝ} (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) :
    Real.cos (Real.arcsin (1 / (Real.sqrt (u ^ 2 + v ^ 2) / c))) ≠ 0 := by
  rw [Real.cos_arcsin]
  have huv_pos : 0 < u ^ 2 + v ^ 2 := lt_trans (sq_pos_of_pos hc) hsup
  have hinv : (1 / (Real.sqrt (u ^ 2 + v ^ 2) / c)) ^ 2 = c ^ 2 / (u ^ 2 + v ^ 2) := by
    rw [one_div_div, div_pow, Real.sq_sqrt huv_pos.le]
  rw [hinv]
  exact (Real.sqrt_pos.mpr (sub_pos.mpr ((div_lt_one huv_pos).mpr hsup))).ne'

/-- Trigonometric formula `t⁺ = tan(φ + β)` with `tan φ = v / u` and `sin β = 1 / M`
(`etapb`, §3.4 line 897). -/
theorem charSlopePlus_eq_tan_add {u v c : ℝ}
    (hu : u ≠ 0) (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    let φ := flowAngle u v
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    let β := Real.arcsin (1 / M)
    charSlopePlus u v c = Real.tan (φ + β) := by
  intro φ M β
  have htanφ : Real.tan φ = v / u := by
    dsimp only [φ]
    rw [flowAngle_def, Real.tan_arctan]
  have htanβ : Real.tan β = c / Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) :=
    tan_machAngle_eq hc hsup
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := (lt_trans (sq_pos_of_pos hc) hsup).ne'
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne'
  have hcosφ : Real.cos φ ≠ 0 := by
    dsimp only [φ]
    rw [flowAngle_def, Real.cos_arctan]
    positivity
  have hcosβ : Real.cos β ≠ 0 := cos_machAngle_ne_zero hc hsup
  have hden1' : u * s - v * c ≠ 0 := by
    intro h0
    have hmul : u * s = v * c := sub_eq_zero.mp h0
    have hsq_eq : (u * s) ^ 2 = (v * c) ^ 2 := congrArg (· ^ 2) hmul
    have hid : (u * s) ^ 2 = u ^ 2 * (u ^ 2 + v ^ 2 - c ^ 2) := by rw [mul_pow, hsq]
    have hcontr : (u ^ 2 + v ^ 2) * (u ^ 2 - c ^ 2) = 0 := by
      linear_combination -hid + hsq_eq
    rcases mul_eq_zero.mp hcontr with h1 | h2
    · exact huv_ne h1
    · exact sub_ne_zero.mpr huc h2
  have hden1 : 1 - v / u * (c / s) ≠ 0 := by
    intro h0
    apply hden1'
    have h1 : (u * s - v * c) / (u * s) = 0 := by
      convert h0 using 1
      field_simp [hu, hs_ne]
    exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hu hs_ne)
  rw [Real.tan_add' ⟨ne_odd_pi_div_two_of_cos_ne_zero hcosφ,
    ne_odd_pi_div_two_of_cos_ne_zero hcosβ⟩, htanφ, htanβ, charSlopePlus_def]
  change (u * v + c * s) / (u ^ 2 - c ^ 2) = (v / u + c / s) / (1 - v / u * (c / s))
  have hden2 : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  field_simp [hu, hs_ne, hden2, hden1, hden1']
  linear_combination c * u * hsq

/-- Trigonometric formula `t⁻ = tan(φ - β)` with `tan φ = v / u` and `sin β = 1 / M`
(`etapb`, §3.4 line 897). -/
theorem charSlopeMinus_eq_tan_sub {u v c : ℝ}
    (hu : u ≠ 0) (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    let φ := flowAngle u v
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    let β := Real.arcsin (1 / M)
    charSlopeMinus u v c = Real.tan (φ - β) := by
  intro φ M β
  have htanφ : Real.tan φ = v / u := by
    dsimp only [φ]
    rw [flowAngle_def, Real.tan_arctan]
  have htanβ : Real.tan β = c / Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) :=
    tan_machAngle_eq hc hsup
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := (lt_trans (sq_pos_of_pos hc) hsup).ne'
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne'
  have hcosφ : Real.cos φ ≠ 0 := by
    dsimp only [φ]
    rw [flowAngle_def, Real.cos_arctan]
    positivity
  have hcosβ : Real.cos β ≠ 0 := cos_machAngle_ne_zero hc hsup
  have hden1' : u * s + v * c ≠ 0 := by
    intro h0
    have hmul : u * s = -(v * c) := eq_neg_of_add_eq_zero_left h0
    have hsq_eq : (u * s) ^ 2 = (v * c) ^ 2 := by rw [hmul]; ring
    have hid : (u * s) ^ 2 = u ^ 2 * (u ^ 2 + v ^ 2 - c ^ 2) := by rw [mul_pow, hsq]
    have hcontr : (u ^ 2 + v ^ 2) * (u ^ 2 - c ^ 2) = 0 := by
      linear_combination -hid + hsq_eq
    rcases mul_eq_zero.mp hcontr with h1 | h2
    · exact huv_ne h1
    · exact sub_ne_zero.mpr huc h2
  have hden1 : 1 + v / u * (c / s) ≠ 0 := by
    intro h0
    apply hden1'
    have h1 : (u * s + v * c) / (u * s) = 0 := by
      convert h0 using 1
      field_simp [hu, hs_ne]
    exact (div_eq_zero_iff.mp h1).resolve_right (mul_ne_zero hu hs_ne)
  rw [Real.tan_sub' ⟨ne_odd_pi_div_two_of_cos_ne_zero hcosφ,
    ne_odd_pi_div_two_of_cos_ne_zero hcosβ⟩, htanφ, htanβ, charSlopeMinus_def]
  change (u * v - c * s) / (u ^ 2 - c ^ 2) = (v / u - c / s) / (1 + v / u * (c / s))
  have hden2 : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  field_simp [hu, hs_ne, hden2, hden1, hden1']
  linear_combination -c * u * hsq

/-- Non-vanishing of the proportionality factor `u + t⁺ v` in supersonic flow (`u² ≠ c²`). -/
theorem u_add_charSlopePlus_mul_v_ne_zero {u v c : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    u + charSlopePlus u v c * v ≠ 0 := by
  intro h0
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne'
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  have hnum : s * (u * s + c * v) = 0 := by
    rw [charSlopePlus_def] at h0
    have h1 : (u + (u * v + c * s) / (u ^ 2 - c ^ 2) * v) * (u ^ 2 - c ^ 2) = 0 := by
      rw [h0, zero_mul]
    field_simp [hden] at h1
    linear_combination h1 + u * hsq
  have hus : u * s + c * v = 0 := (mul_eq_zero.mp hnum).resolve_left hs_ne
  have hcontr : (u ^ 2 - c ^ 2) * (u ^ 2 + v ^ 2) = 0 := by
    have hprod : (u * s + c * v) * (u * s - c * v) = 0 := by rw [hus, zero_mul]
    linear_combination hprod - u ^ 2 * hsq
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := (lt_trans (sq_pos_of_pos hc) hsup).ne'
  rcases mul_eq_zero.mp hcontr with h1 | h2
  · exact hden h1
  · exact huv_ne h2

/-- Non-vanishing of the proportionality factor `u + t⁻ v` in supersonic flow (`u² ≠ c²`). -/
theorem u_add_charSlopeMinus_mul_v_ne_zero {u v c : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2) :
    u + charSlopeMinus u v c * v ≠ 0 := by
  intro h0
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hs_ne : s ≠ 0 := (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne'
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  have hnum : s * (u * s - c * v) = 0 := by
    rw [charSlopeMinus_def] at h0
    have h1 : (u + (u * v - c * s) / (u ^ 2 - c ^ 2) * v) * (u ^ 2 - c ^ 2) = 0 := by
      rw [h0, zero_mul]
    field_simp [hden] at h1
    linear_combination h1 + u * hsq
  have hus : u * s - c * v = 0 := (mul_eq_zero.mp hnum).resolve_left hs_ne
  have hcontr : (u ^ 2 - c ^ 2) * (u ^ 2 + v ^ 2) = 0 := by
    have hprod : (u * s + c * v) * (u * s - c * v) = 0 := by rw [hus, mul_zero]
    linear_combination hprod - u ^ 2 * hsq
  have huv_ne : u ^ 2 + v ^ 2 ≠ 0 := (lt_trans (sq_pos_of_pos hc) hsup).ne'
  rcases mul_eq_zero.mp hcontr with h1 | h2
  · exact hden h1
  · exact huv_ne h2

/-! ### 2. Direct Characteristic Equation in Conservative Variables (`e_dcpcm`, §3.4) -/

/-- Substitution of the dispersion quadratic `charQuadResidual γ u v H t = 0` (`e_deg2`) into
`normCompatDensityX` (`e_drhodx2`) yields `-t * conservativeCharForm` (`e_dcpcm`, §3.4). -/
theorem normCompatDensityX_eq_neg_mul_conservativeCharForm {γ u v H t : ℝ}
    (hchar : charQuadResidual γ u v H t = 0) (dW : Fin 4 → ℝ) :
    normCompatDensityX γ u v H t dW = -t * conservativeCharForm γ u v t dW := by
  have hκ2 : (u * t - v) ^ 2 = (γ - 1) * (1 + t ^ 2) * (H - kineticEnergy u v) := by
    have h0 := hchar
    rw [charQuadResidual_def] at h0
    linear_combination -h0
  rw [normCompatDensityX_def, conservativeCharForm_def]
  calc
    -(v * (u * t - v) ^ 2 - (γ - 1) * v * (1 + t ^ 2) * H +
        (γ - 1) * (u * t + v) * kineticEnergy u v +
        2 * (γ - 1) * t ^ 2 * v * kineticEnergy u v) * dW 0 +
      t * (γ * (u * t - v) * v + 2 * (γ - 1) * kineticEnergy u v) * dW 1 +
      t * (-2 * t * kineticEnergy u v + γ * v * (t * v + u)) * dW 2 -
      t * (γ - 1) * (t * v + u) * dW 3
      = -(v * ((γ - 1) * (1 + t ^ 2) * (H - kineticEnergy u v)) -
          (γ - 1) * v * (1 + t ^ 2) * H +
          (γ - 1) * (u * t + v) * kineticEnergy u v +
          2 * (γ - 1) * t ^ 2 * v * kineticEnergy u v) * dW 0 +
        t * (γ * (u * t - v) * v + 2 * (γ - 1) * kineticEnergy u v) * dW 1 +
        t * (-2 * t * kineticEnergy u v + γ * v * (t * v + u)) * dW 2 -
        t * (γ - 1) * (t * v + u) * dW 3 := by rw [hκ2]
    _ = -t * ((γ - 1) * kineticEnergy u v * (u + t * v) * dW 0 -
          (γ * u * (u + t * v) - 2 * kineticEnergy u v) * dW 1 -
          (γ * v * (u + t * v) - 2 * kineticEnergy u v * t) * dW 2 +
          (γ - 1) * (u + t * v) * dW 3) := by
        rw [kineticEnergy_def]
        ring

/-- Exact factorization of the `∂ρ/∂y` compatibility sum (`e_dcpcm`) showing that along any
dispersion root `charQuadResidual γ u v H t = 0`, it equals
`dx³ (u t - v) conservativeCharForm γ u v t dW` without any `t ≠ 0` restriction. -/
theorem sum_minorY_euler_0_eq (γ u v H dx t : ℝ) (dW : Fin 4 → ℝ) :
    (∑ l : Fin 4, (-1 : ℝ) ^ (l.val + (0 : Fin 4).val) *
      cauchyMinorY dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) l 0 * dW l) =
      dx ^ 3 * (u * t - v) *
        (conservativeCharForm γ u v t dW - u * charQuadResidual γ u v H t * dW 0) := by
  rw [Fin.sum_univ_four, cauchyMinorY_euler_0_0, cauchyMinorY_euler_0_1,
    cauchyMinorY_euler_0_2, cauchyMinorY_euler_0_3, conservativeCharForm_def,
    charQuadResidual_def, kineticEnergy_def]
  norm_num
  ring

/-- Direct characteristic compatibility equation (`e_dcpcm`) along any acoustic characteristic
(`dx ≠ 0`, `u t - v ≠ 0`, `charQuadResidual γ u v H t = 0`), valid for all slopes including `t = 0`.
-/
theorem conservativeCharForm_eq_zero_of_compat {γ u v H dx t : ℝ}
    (hdx : dx ≠ 0) (hκ : u * t - v ≠ 0)
    (hchar : charQuadResidual γ u v H t = 0)
    (dW : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)) *ᵥ sol =
      Sum.elim dW 0)
    (hdet : (cauchyMatrix dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)).det = 0) :
    conservativeCharForm γ u v t dW = 0 := by
  have hfac : dx ^ 3 * (u * t - v) ≠ 0 := mul_ne_zero (pow_ne_zero 3 hdx) hκ
  have hc := cauchyMatrix_compat_y_of_det_eq_zero dx (t * dx)
    (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H) dW sol hsol hdet 0
  rw [sum_minorY_euler_0_eq, hchar, mul_zero, zero_mul, sub_zero] at hc
  exact (mul_eq_zero.mp hc).resolve_left hfac

/-! ### 3. Equivalence Between Conservative and Primitive `C±` Forms (§3.1 & Appendix B) -/

/-- Exact identity `√(M² - 1) = √(u² + v² - c²) / c` relating Mach number `M` and sound speed `c`.
-/
theorem sqrt_mach_sub_one_eq {u v c : ℝ} (hc : 0 < c) (hsup : c ^ 2 ≤ u ^ 2 + v ^ 2) :
    Real.sqrt ((Real.sqrt (u ^ 2 + v ^ 2) / c) ^ 2 - 1) =
      Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) / c := by
  have huv_nonneg : 0 ≤ u ^ 2 + v ^ 2 := add_nonneg (sq_nonneg u) (sq_nonneg v)
  rw [div_pow, Real.sq_sqrt huv_nonneg, div_sub_one (pow_ne_zero 2 hc.ne'),
    Real.sqrt_div (sub_nonneg.mpr hsup), Real.sqrt_sq hc.le]

/-- Exact proportionality between the conservative `C⁺` characteristic form (`e_dcpcm`) and the
primitive `C⁺` characteristic form (`ebase`, `ε = +1`) (Appendix B, eq. 1264). -/
theorem conservativeCharForm_eq_mul_primitiveCharForm_plus {γ u v c : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2)
    (dW : Fin 4 → ℝ) :
    let t := charSlopePlus u v c
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    conservativeCharForm γ u v t dW =
      ((u + t * v) / Real.sqrt (M ^ 2 - 1)) * primitiveCharForm γ u v M 1 dW := by
  intro t M
  have hsqrtM : Real.sqrt (M ^ 2 - 1) = Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) / c :=
    sqrt_mach_sub_one_eq hc hsup.le
  have hs_ne : Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne'
  have hsq : Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  rw [conservativeCharForm_def, primitiveCharForm_def, hsqrtM]
  dsimp only [t]
  rw [charSlopePlus_def, kineticEnergy_def]
  field_simp [hc.ne', hs_ne, hden]
  set s := Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2)
  have hsq' : s ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 := hsq
  linear_combination (-2 * u * v * c * dW 1 + 2 * u ^ 2 * c * dW 2) * hsq'

/-- Exact proportionality between the conservative `C⁻` characteristic form (`e_dcpcm`) and the
primitive `C⁻` characteristic form (`ebase`, `ε = -1`) (Appendix B). -/
theorem conservativeCharForm_eq_mul_primitiveCharForm_minus {γ u v c : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2)
    (dW : Fin 4 → ℝ) :
    let t := charSlopeMinus u v c
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    conservativeCharForm γ u v t dW =
      ((u + t * v) / Real.sqrt (M ^ 2 - 1)) * primitiveCharForm γ u v M (-1) dW := by
  intro t M
  have hsqrtM : Real.sqrt (M ^ 2 - 1) = Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) / c :=
    sqrt_mach_sub_one_eq hc hsup.le
  have hs_ne : Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne'
  have hsq : Real.sqrt (u ^ 2 + v ^ 2 - c ^ 2) ^ 2 = u ^ 2 + v ^ 2 - c ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hsup.le)
  have hden : u ^ 2 - c ^ 2 ≠ 0 := sub_ne_zero.mpr huc
  rw [conservativeCharForm_def, primitiveCharForm_def, hsqrtM]
  dsimp only [t]
  rw [charSlopeMinus_def, kineticEnergy_def]
  field_simp [hc.ne', hs_ne, hden]
  linear_combination (2 * u * v * c * dW 1 - 2 * u ^ 2 * c * dW 2) * hsq

/-- Mach-angle form `(u + t⁺ v) tan β` of the Appendix B proportionality constant (eq. 1264). -/
theorem conservativeCharForm_eq_tan_mul_primitiveCharForm_plus {γ u v c : ℝ}
    (hc : 0 < c) (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2)
    (dW : Fin 4 → ℝ) :
    let t := charSlopePlus u v c
    let M := Real.sqrt (u ^ 2 + v ^ 2) / c
    let β := Real.arcsin (1 / M)
    conservativeCharForm γ u v t dW =
      (u + t * v) * Real.tan β * primitiveCharForm γ u v M 1 dW := by
  intro t M β
  rw [conservativeCharForm_eq_mul_primitiveCharForm_plus hc hsup huc dW,
    sqrt_mach_sub_one_eq hc hsup.le, tan_machAngle_eq hc hsup,
    div_div_eq_mul_div, mul_div_assoc]

/-- Direct-to-primitive `C⁺` implication: the Euler Cauchy compatibility condition along `t⁺`
forces `primitiveCharForm γ u v M 1 dW = 0` (`ebase`, `ε = +1`) (Appendix B). -/
theorem primitiveCharForm_plus_eq_zero_of_compat {γ u v H c dx : ℝ}
    (hdx : dx ≠ 0) (hc : 0 < c)
    (hc2 : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2)
    (dW : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx (charSlopePlus u v c * dx)
      (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)) *ᵥ sol = Sum.elim dW 0) :
    primitiveCharForm γ u v (Real.sqrt (u ^ 2 + v ^ 2) / c) 1 dW = 0 := by
  set t := charSlopePlus u v c
  have hchar : charQuadResidual γ u v H t = 0 := charQuadResidual_charSlopePlus hc2 huc hsup.le
  have hκ : u * t - v ≠ 0 := by
    intro h0
    have hq := hchar
    rw [charQuadResidual_eq_sub hc2, mul_comm t u, h0] at hq
    have hpos : 0 < c ^ 2 * (1 + t ^ 2) := by positivity
    linarith
  have hdet :
      (cauchyMatrix dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)).det = 0 := by
    rw [cauchyMatrix_det, det_eulerFluxJac_char γ u v H c dx (t * dx) hc2]
    have hq : (-v * dx + u * (t * dx)) ^ 2 - c ^ 2 * (dx ^ 2 + (t * dx) ^ 2) = 0 := by
      have hsub := hchar
      rw [charQuadResidual_eq_sub hc2] at hsub
      linear_combination -dx ^ 2 * hsub
    rw [hq, mul_zero]
  have hcons := conservativeCharForm_eq_zero_of_compat hdx hκ hchar dW sol hsol hdet
  rw [conservativeCharForm_eq_mul_primitiveCharForm_plus hc hsup huc dW] at hcons
  have hnum : u + t * v ≠ 0 := u_add_charSlopePlus_mul_v_ne_zero hc hsup huc
  have hden : Real.sqrt ((Real.sqrt (u ^ 2 + v ^ 2) / c) ^ 2 - 1) ≠ 0 := by
    rw [sqrt_mach_sub_one_eq hc hsup.le]
    exact div_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne' hc.ne'
  exact (mul_eq_zero.mp hcons).resolve_left (div_ne_zero hnum hden)

/-- Direct-to-primitive `C⁻` implication: the Euler Cauchy compatibility condition along `t⁻`
forces `primitiveCharForm γ u v M (-1) dW = 0` (`ebase`, `ε = -1`) (Appendix B). -/
theorem primitiveCharForm_minus_eq_zero_of_compat {γ u v H c dx : ℝ}
    (hdx : dx ≠ 0) (hc : 0 < c)
    (hc2 : c ^ 2 = (γ - 1) * (H - kineticEnergy u v))
    (hsup : c ^ 2 < u ^ 2 + v ^ 2) (huc : u ^ 2 ≠ c ^ 2)
    (dW : Fin 4 → ℝ) (sol : Fin 4 ⊕ Fin 4 → ℝ)
    (hsol : (cauchyMatrix dx (charSlopeMinus u v c * dx)
      (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)) *ᵥ sol = Sum.elim dW 0) :
    primitiveCharForm γ u v (Real.sqrt (u ^ 2 + v ^ 2) / c) (-1) dW = 0 := by
  set t := charSlopeMinus u v c
  have hchar : charQuadResidual γ u v H t = 0 := charQuadResidual_charSlopeMinus hc2 huc hsup.le
  have hκ : u * t - v ≠ 0 := by
    intro h0
    have hq := hchar
    rw [charQuadResidual_eq_sub hc2, mul_comm t u, h0] at hq
    have hpos : 0 < c ^ 2 * (1 + t ^ 2) := by positivity
    linarith
  have hdet :
      (cauchyMatrix dx (t * dx) (eulerFluxJacX γ u v H) (eulerFluxJacY γ u v H)).det = 0 := by
    rw [cauchyMatrix_det, det_eulerFluxJac_char γ u v H c dx (t * dx) hc2]
    have hq : (-v * dx + u * (t * dx)) ^ 2 - c ^ 2 * (dx ^ 2 + (t * dx) ^ 2) = 0 := by
      have hsub := hchar
      rw [charQuadResidual_eq_sub hc2] at hsub
      linear_combination -dx ^ 2 * hsub
    rw [hq, mul_zero]
  have hcons := conservativeCharForm_eq_zero_of_compat hdx hκ hchar dW sol hsol hdet
  rw [conservativeCharForm_eq_mul_primitiveCharForm_minus hc hsup huc dW] at hcons
  have hnum : u + t * v ≠ 0 := u_add_charSlopeMinus_mul_v_ne_zero hc hsup huc
  have hden : Real.sqrt ((Real.sqrt (u ^ 2 + v ^ 2) / c) ^ 2 - 1) ≠ 0 := by
    rw [sqrt_mach_sub_one_eq hc hsup.le]
    exact div_ne_zero (Real.sqrt_pos.mpr (sub_pos.mpr hsup)).ne' hc.ne'
  exact (mul_eq_zero.mp hcons).resolve_left (div_ne_zero hnum hden)

/-- Exact chain-rule derivative of the flow angle `φ = arctan(v / u)` along `W` (Appendix B). -/
theorem hasDerivAt_flowAngle {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) (hu : velocityX (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ flowAngle (velocityX (W s')) (velocityY (W s')))
      ((velocityX (W s) * dW 2 - velocityY (W s) * dW 1) /
        (density (W s) * (velocityX (W s) ^ 2 + velocityY (W s) ^ 2))) s := by
  have hux := hasDerivAt_velocityX hW hρ
  have hvy := hasDerivAt_velocityY hW hρ
  have htan := (hvy.fun_div hux hu).arctan
  simp only [flowAngle_def]
  refine htan.congr_deriv ?_
  simp only [velocityX_def, velocityY_def, density_def] at hρ hu ⊢
  have hW1 : W s 1 ≠ 0 := fun h ↦ hu (by rw [h, zero_div])
  have hW12 : W s 1 ^ 2 + W s 2 ^ 2 ≠ 0 := by positivity
  field_simp [hρ, hW1, hW12]
  ring

/-- Exact chain-rule derivative of flow speed `‖U‖ = √(u² + v²)` along `W` (§3.1, `ebase`). -/
theorem hasDerivAt_flowSpeed {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : density (W s) ≠ 0) (hvel : velocityX (W s) ≠ 0 ∨ velocityY (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ Real.sqrt (velocityX (W s') ^ 2 + velocityY (W s') ^ 2))
      ((velocityX (W s) * dW 1 + velocityY (W s) * dW 2 -
        2 * kineticEnergy (velocityX (W s)) (velocityY (W s)) * dW 0) /
        (density (W s) * Real.sqrt (velocityX (W s) ^ 2 + velocityY (W s) ^ 2))) s := by
  have hux := hasDerivAt_velocityX hW hρ
  have hvy := hasDerivAt_velocityY hW hρ
  have huv_pos : 0 < velocityX (W s) ^ 2 + velocityY (W s) ^ 2 := by
    rcases hvel with hu | hv
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  have hsqrt := HasDerivAt.sqrt (HasDerivAt.fun_add (hux.fun_pow 2) (hvy.fun_pow 2)) huv_pos.ne'
  refine hsqrt.congr_deriv ?_
  have hs_ne : Real.sqrt (velocityX (W s) ^ 2 + velocityY (W s) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr huv_pos).ne'
  simp only [velocityX_def, velocityY_def, density_def, kineticEnergy_def] at hρ hs_ne ⊢
  norm_num
  field_simp [hρ, hs_ne]
  ring

/-- Exact chain-rule derivative of specific entropy `S = c_v log(p / ρ^γ)` along `W`
(§2.1, Appendix B line 1248). -/
theorem hasDerivAt_entropy {γ cv : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hρ : 0 < density (W s)) (hp : pressure γ (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ entropy γ cv (W s'))
      (cv * (γ - 1) / pressure γ (W s) *
        streamtraceForm1 (velocityX (W s)) (velocityY (W s)) (totalEnthalpy γ (W s)) dW) s := by
  have hpr := hasDerivAt_pressure_div_rpow_density (γ := γ) hW hρ
  have hpow_ne : density (W s) ^ γ ≠ 0 := (Real.rpow_pos_of_pos hρ γ).ne'
  have harg_ne : pressure γ (W s) / density (W s) ^ γ ≠ 0 := div_ne_zero hp hpow_ne
  have hS := (hpr.log harg_ne).const_mul cv
  simp only [entropy_def]
  refine hS.congr_deriv ?_
  field_simp [hp, hpow_ne]

/-- Exact equivalence between the primitive characteristic differential expression `ebase`
(§3.1 eq. 530, Appendix B lines 1241–1255) and `primitiveCharForm / (ρ (u² + v²))`. -/
theorem ebase_eq_primitiveCharForm {γ cv : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (ε : ℝ) (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hphys : IsPhysicalState2D γ (W s)) (hcv : cv ≠ 0) (hu : velocityX (W s) ≠ 0) :
    let u := velocityX (W s)
    let v := velocityY (W s)
    let ρ := density (W s)
    let p := pressure γ (W s)
    let U := Real.sqrt (u ^ 2 + v ^ 2)
    let M := machNumber γ (W s)
    let r := (γ - 1) * cv
    let T := p / (ρ * r)
    let φ' := deriv (fun s' ↦ flowAngle (velocityX (W s')) (velocityY (W s'))) s
    let U' := deriv (fun s' ↦ Real.sqrt (velocityX (W s') ^ 2 + velocityY (W s') ^ 2)) s
    let S' := deriv (fun s' ↦ entropy γ cv (W s')) s
    let H' := deriv (fun s' ↦ totalEnthalpy γ (W s')) s
    ε * φ' - Real.sqrt (M ^ 2 - 1) * (U' / U) -
        Real.sqrt (M ^ 2 - 1) * ((T * S' - H') / U ^ 2) =
      primitiveCharForm γ u v M ε dW / (ρ * (u ^ 2 + v ^ 2)) := by
  intro u v ρ p U M r T φ' U' S' H'
  obtain ⟨hγ, hρ, hp⟩ := isPhysicalState2D_iff.mp hphys
  have hφ' : φ' = (u * dW 2 - v * dW 1) / (ρ * (u ^ 2 + v ^ 2)) :=
    (hasDerivAt_flowAngle hW hρ.ne' hu).deriv
  have hU' : U' = (u * dW 1 + v * dW 2 - 2 * kineticEnergy u v * dW 0) / (ρ * U) :=
    (hasDerivAt_flowSpeed hW hρ.ne' (Or.inl hu)).deriv
  have hS' : S' = cv * (γ - 1) / p * streamtraceForm1 u v (totalEnthalpy γ (W s)) dW :=
    (hasDerivAt_entropy (cv := cv) hW hρ hp.ne').deriv
  have hH' : H' = ((-γ * totalEnergy (W s) + 2 * (γ - 1) * kineticEnergy u v) * dW 0 -
      (γ - 1) * u * dW 1 - (γ - 1) * v * dW 2 + γ * dW 3) / ρ :=
    (hasDerivAt_totalEnthalpy (γ := γ) hW hρ.ne').deriv
  have huv_pos : 0 < u ^ 2 + v ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
  have hU_ne : U ≠ 0 := (Real.sqrt_pos.mpr huv_pos).ne'
  have hU2 : U ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv_pos.le
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  rw [hφ', hU', hS', hH', streamtraceForm1_def, totalEnthalpy_eq_gamma_totalEnergy_sub hρ.ne',
    primitiveCharForm_def, kineticEnergy_def]
  dsimp only [T, r]
  field_simp [hρ_ne, hp_ne, hcv, hγ1, hU_ne, huv_pos.ne']
  rw [hU2]
  ring

/-- Exact chain-rule derivative of the speed of sound `c = √(γ p / ρ)` along `W` (§2.3, §3.1). -/
theorem hasDerivAt_soundSpeed {γ : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hphys : IsPhysicalState2D γ (W s)) :
    HasDerivAt (fun s' ↦ soundSpeed γ (W s'))
      (γ * (γ - 1) * ((2 * kineticEnergy (velocityX (W s)) (velocityY (W s)) -
          totalEnergy (W s)) * dW 0 -
          velocityX (W s) * dW 1 - velocityY (W s) * dW 2 + dW 3) /
        (2 * density (W s) * soundSpeed γ (W s))) s := by
  obtain ⟨hγ, hρ, hp⟩ := isPhysicalState2D_iff.mp hphys
  have hW0 : W s 0 ≠ 0 := by simpa only [density_def] using hρ.ne'
  have hpr := hasDerivAt_pressure (γ := γ) hW hρ.ne'
  have hf := (hpr.const_mul γ).fun_div (hW 0) hW0
  have hf_pos : 0 < γ * pressure γ (W s) / W s 0 := by
    simpa only [density_def] using div_pos (mul_pos (by linarith) hp) hρ
  have hc := HasDerivAt.sqrt hf hf_pos.ne'
  simp only [soundSpeed_def, density_def]
  refine hc.congr_deriv ?_
  have hs_ne : Real.sqrt (γ * pressure γ (W s) / W s 0) ≠ 0 :=
    (Real.sqrt_pos.mpr hf_pos).ne'
  simp only [totalEnergy_def, pressure_def, velocityX_def, velocityY_def, density_def,
    kineticEnergy_def] at hρ hs_ne ⊢
  field_simp [hρ.ne', hs_ne]
  ring

/-- Exact chain-rule derivative of the local Mach number `M = √(u² + v²) / c` along `W` (§3.1). -/
theorem hasDerivAt_machNumber {γ : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hphys : IsPhysicalState2D γ (W s))
    (hvel : velocityX (W s) ≠ 0 ∨ velocityY (W s) ≠ 0) :
    HasDerivAt (fun s' ↦ machNumber γ (W s'))
      (machNumber γ (W s) *
        ((velocityX (W s) * dW 1 + velocityY (W s) * dW 2 -
            2 * kineticEnergy (velocityX (W s)) (velocityY (W s)) * dW 0) /
            (density (W s) * (velocityX (W s) ^ 2 + velocityY (W s) ^ 2)) -
          (γ - 1) * ((2 * kineticEnergy (velocityX (W s)) (velocityY (W s)) -
              totalEnergy (W s)) * dW 0 -
              velocityX (W s) * dW 1 - velocityY (W s) * dW 2 + dW 3) /
            (2 * pressure γ (W s)))) s := by
  obtain ⟨hγ, hρ, hp⟩ := isPhysicalState2D_iff.mp hphys
  have hU := hasDerivAt_flowSpeed hW hρ.ne' hvel
  have hc := hasDerivAt_soundSpeed hW hphys
  have hc_pos := soundSpeed_pos hphys
  have hc2 := soundSpeed_sq_eq_gamma_pressure_div_density hphys
  have huv_pos : 0 < velocityX (W s) ^ 2 + velocityY (W s) ^ 2 := by
    rcases hvel with hu | hv
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hv)
  have hU_ne : Real.sqrt (velocityX (W s) ^ 2 + velocityY (W s) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr huv_pos).ne'
  have hγ_ne : γ ≠ 0 := by linarith
  have hp_eq : pressure γ (W s) = density (W s) * soundSpeed γ (W s) ^ 2 / γ := by
    rw [hc2]
    field_simp [hγ_ne, hρ.ne']
  have hU2 : Real.sqrt (velocityX (W s) ^ 2 + velocityY (W s) ^ 2) ^ 2 =
      velocityX (W s) ^ 2 + velocityY (W s) ^ 2 := Real.sq_sqrt huv_pos.le
  simp only [machNumber_def]
  refine (hU.fun_div hc hc_pos.ne').congr_deriv ?_
  rw [hp_eq]
  field_simp [hρ.ne', hU_ne, hc_pos.ne', huv_pos.ne', hγ_ne]
  rw [hU2]

/-- Isoenergetic primitive characteristic ODE (§3.1, eq. 537): when `dH / ds = 0`, `ebase`
rewrites in `(φ, M, S)` as
`ε dφ/ds - √(M² - 1) / (1 + ((γ - 1)/2) M²) * (dM/ds) / M - √(M² - 1) / (γ r M²) * dS/ds`. -/
theorem ebase_const_enthalpy_eq {γ cv : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (ε : ℝ) (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hphys : IsPhysicalState2D γ (W s)) (hcv : cv ≠ 0) (hu : velocityX (W s) ≠ 0)
    (hH' : deriv (fun s' ↦ totalEnthalpy γ (W s')) s = 0) :
    let u := velocityX (W s)
    let v := velocityY (W s)
    let M := machNumber γ (W s)
    let r := (γ - 1) * cv
    let φ' := deriv (fun s' ↦ flowAngle (velocityX (W s')) (velocityY (W s'))) s
    let M' := deriv (fun s' ↦ machNumber γ (W s')) s
    let S' := deriv (fun s' ↦ entropy γ cv (W s')) s
    ε * φ' - Real.sqrt (M ^ 2 - 1) / (1 + (γ - 1) / 2 * M ^ 2) * (M' / M) -
        Real.sqrt (M ^ 2 - 1) / (γ * r * M ^ 2) * S' =
      primitiveCharForm γ u v M ε dW / (density (W s) * (u ^ 2 + v ^ 2)) := by
  intro u v M r φ' M' S'
  obtain ⟨hγ, hρ, hp⟩ := isPhysicalState2D_iff.mp hphys
  set U := Real.sqrt (u ^ 2 + v ^ 2)
  set U' := deriv (fun s' ↦ Real.sqrt (velocityX (W s') ^ 2 + velocityY (W s') ^ 2)) s
  set T := pressure γ (W s) / (density (W s) * r)
  have hebase := ebase_eq_primitiveCharForm ε hW hphys hcv hu
  change ε * φ' - Real.sqrt (M ^ 2 - 1) * (U' / U) -
      Real.sqrt (M ^ 2 - 1) * ((T * S' -
        deriv (fun s' ↦ totalEnthalpy γ (W s')) s) / U ^ 2) = _ at hebase
  rw [hH', sub_zero] at hebase
  rw [← hebase]
  have huv_pos : 0 < u ^ 2 + v ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v)
  have hU_pos : 0 < U := Real.sqrt_pos.mpr huv_pos
  have hU2 : U ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt huv_pos.le
  have hc_pos := soundSpeed_pos hphys
  have hc2 := soundSpeed_sq_eq_gamma_pressure_div_density hphys
  have hM_pos : 0 < M := by
    change 0 < machNumber γ (W s)
    rw [machNumber_def]
    exact div_pos hU_pos hc_pos
  have hM2_eq : M ^ 2 = density (W s) * (u ^ 2 + v ^ 2) / (γ * pressure γ (W s)) := by
    change machNumber γ (W s) ^ 2 = _
    rw [machNumber_def, div_pow, hU2, hc2]
    have hγ_ne : γ ≠ 0 := by linarith
    field_simp [hρ.ne', hγ_ne, hp.ne']
  have hU' : U' = (u * dW 1 + v * dW 2 - 2 * kineticEnergy u v * dW 0) / (density (W s) * U) :=
    (hasDerivAt_flowSpeed hW hρ.ne' (Or.inl hu)).deriv
  have hM' : M' = M * ((u * dW 1 + v * dW 2 - 2 * kineticEnergy u v * dW 0) /
      (density (W s) * (u ^ 2 + v ^ 2)) -
      (γ - 1) * ((2 * kineticEnergy u v - totalEnergy (W s)) * dW 0 -
        u * dW 1 - v * dW 2 + dW 3) / (2 * pressure γ (W s))) :=
    (hasDerivAt_machNumber hW hphys (Or.inl hu)).deriv
  have hH_val : deriv (fun s' ↦ totalEnthalpy γ (W s')) s =
      ((-γ * totalEnergy (W s) + 2 * (γ - 1) * kineticEnergy u v) * dW 0 -
        (γ - 1) * u * dW 1 - (γ - 1) * v * dW 2 + γ * dW 3) / density (W s) :=
    (hasDerivAt_totalEnthalpy (γ := γ) hW hρ.ne').deriv
  rw [hH'] at hH_val
  have hH_num : (-γ * totalEnergy (W s) + 2 * (γ - 1) * kineticEnergy u v) * dW 0 -
      (γ - 1) * u * dW 1 - (γ - 1) * v * dW 2 + γ * dW 3 = 0 :=
    (div_eq_zero_iff.mp hH_val.symm).resolve_right hρ.ne'
  have hγ_ne : γ ≠ 0 := by linarith
  have hγ1_ne : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hr_ne : r ≠ 0 := mul_ne_zero hγ1_ne hcv
  have hden_M : 1 + (γ - 1) / 2 * M ^ 2 ≠ 0 := by positivity
  have hT_eq : T / U ^ 2 = 1 / (γ * r * M ^ 2) := by
    dsimp only [T]
    rw [hU2, hM2_eq]
    field_simp [hρ.ne', hp.ne', hr_ne, hγ_ne, huv_pos.ne']
  have hMU_eq : M' / M / (1 + (γ - 1) / 2 * M ^ 2) = U' / U := by
    rw [div_eq_iff hden_M, hM', hU', hM2_eq, mul_div_cancel_left₀ _ hM_pos.ne']
    have hUU : density (W s) * U * U = density (W s) * (u ^ 2 + v ^ 2) := by
      rw [mul_assoc, ← sq, hU2]
    have hdiff : ((u * dW 1 + v * dW 2 - 2 * kineticEnergy u v * dW 0) /
          (density (W s) * (u ^ 2 + v ^ 2)) -
        (γ - 1) * ((2 * kineticEnergy u v - totalEnergy (W s)) * dW 0 -
          u * dW 1 - v * dW 2 + dW 3) / (2 * pressure γ (W s))) -
        ((u * dW 1 + v * dW 2 - 2 * kineticEnergy u v * dW 0) / (density (W s) * U) / U *
          (1 + (γ - 1) / 2 * (density (W s) * (u ^ 2 + v ^ 2) / (γ * pressure γ (W s))))) =
        -(γ - 1) * ((-γ * totalEnergy (W s) + 2 * (γ - 1) * kineticEnergy u v) * dW 0 -
          (γ - 1) * u * dW 1 - (γ - 1) * v * dW 2 + γ * dW 3) / (2 * γ * pressure γ (W s)) := by
      rw [div_div, hUU]
      have hp_expr := pressure_def γ (W s)
      have h_id : pressure γ (W s) / (density (W s) * (γ - 1)) =
          totalEnergy (W s) - kineticEnergy u v := by
        rw [hp_expr, totalEnergy_def, density_def]
        change (γ - 1) * (W s 3 - W s 0 * kineticEnergy u v) / (W s 0 * (γ - 1)) =
          W s 3 / W s 0 - kineticEnergy u v
        field_simp [show W s 0 ≠ 0 from by simpa only [density_def] using hρ.ne', hγ1_ne]
      have hW0_ne : density (W s) ≠ 0 := hρ.ne'
      field_simp [hW0_ne, hp.ne', hγ_ne, huv_pos.ne']
      have h_p_poly : pressure γ (W s) =
          (γ - 1) * density (W s) * (totalEnergy (W s) - kineticEnergy u v) := by
        rw [← h_id]
        field_simp [hW0_ne, hγ1_ne]
      rw [h_p_poly, kineticEnergy_def]
      ring
    rw [hH_num, mul_zero, zero_div] at hdiff
    exact sub_eq_zero.mp hdiff
  calc
    ε * φ' - Real.sqrt (M ^ 2 - 1) / (1 + (γ - 1) / 2 * M ^ 2) * (M' / M) -
        Real.sqrt (M ^ 2 - 1) / (γ * r * M ^ 2) * S'
      = ε * φ' - Real.sqrt (M ^ 2 - 1) * (M' / M / (1 + (γ - 1) / 2 * M ^ 2)) -
          Real.sqrt (M ^ 2 - 1) * ((T / U ^ 2) * S') := by
        rw [hT_eq]; ring
    _ = ε * φ' - Real.sqrt (M ^ 2 - 1) * (U' / U) - Real.sqrt (M ^ 2 - 1) * (T * S' / U ^ 2) := by
        rw [hMU_eq]; ring

/-- Irrotational isentropic/isoenergetic Prandtl–Meyer ODE `esim` (§3.1, eq. 541): when
`dH / ds = 0` and `dS / ds = 0`, `ebase` specializes to
`ε dφ/ds - √(M² - 1) / (1 + ((γ - 1)/2) M²) * (dM/ds) / M`. -/
theorem ebase_isentropic_isoenergetic_eq {γ cv : ℝ} {W : ℝ → Fin 4 → ℝ} {dW : Fin 4 → ℝ} {s : ℝ}
    (ε : ℝ) (hW : ∀ i : Fin 4, HasDerivAt (fun s' ↦ W s' i) (dW i) s)
    (hphys : IsPhysicalState2D γ (W s)) (hcv : cv ≠ 0) (hu : velocityX (W s) ≠ 0)
    (hH' : deriv (fun s' ↦ totalEnthalpy γ (W s')) s = 0)
    (hS' : deriv (fun s' ↦ entropy γ cv (W s')) s = 0) :
    let u := velocityX (W s)
    let v := velocityY (W s)
    let M := machNumber γ (W s)
    let φ' := deriv (fun s' ↦ flowAngle (velocityX (W s')) (velocityY (W s'))) s
    let M' := deriv (fun s' ↦ machNumber γ (W s')) s
    ε * φ' - Real.sqrt (M ^ 2 - 1) / (1 + (γ - 1) / 2 * M ^ 2) * (M' / M) =
      primitiveCharForm γ u v M ε dW / (density (W s) * (u ^ 2 + v ^ 2)) := by
  have h := ebase_const_enthalpy_eq ε hW hphys hcv hu hH'
  dsimp only at h ⊢
  rwa [hS', mul_zero, sub_zero] at h

end

end Papers.arxiv_2305_03499
