module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dirk Hennig, Nikos I. Karachalios, Jesús
   Cuevas-Maraver, "Dissipative localised structures for the complex Discrete Ginzburg-Landau
   equation", arXiv:2303.02383 (v1), https://arxiv.org/abs/2303.02383v1, DOI:
   https://doi.org/10.1007/s00332-023-09904-2. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2303_02383.Closeness

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Exp.LatticeSum
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Exact Discrete Solitons of the Ablowitz–Ladik Lattice and DGL Closeness Witness

Exact discrete bright, dark, and Peregrine soliton solutions of the integrable Ablowitz–Ladik
(AL) lattice `\eqref{eq:AL}` on `ℤ`, `ℓ²(ℤ, ℂ)` global solution verification for the bright
soliton, quantitative `ℓ²` amplitude scaling at `t = 0`, and the resulting finite-time `O(ε)`
DGL–AL closeness witness from Section 3.2 of `arXiv:2303.02383v1`:

1. **Pointwise AL right-hand side (`alPointwiseRhs`)**: unified lattice ODE expression matching
   `alField` on `ℓ²(ℤ, ℂ)` and supporting pointwise verification for non-`ℓ²` backgrounds
   (dark soliton and Peregrine soliton).
2. **Discrete bright soliton (`alBrightSoliton`)**: focusing regime (`κ < 0`), `ℓ²(ℤ, ℂ)`
   membership (`memℓp_alBrightSolitonCoord`), coordinatewise and `ℓ²(ℤ, ℂ)` ODE verification
   (`alBrightSolitonCoord_hasDerivAt`, `alBrightSoliton_hasDerivAt`,
   `alBrightSoliton_isGlobalALSol`), `t = 0` norm bound `‖ψ(0)‖ ≤ √(20 / (-κ)) √β`
   (`alBrightSoliton_norm_zero_le`), and DGL–AL closeness witness for `β = ε^2`
   (`brightSoliton_dgl_closeness_witness`).
3. **Discrete dark soliton (`alDarkSoliton`)**: defocusing regime (`κ > 0`), exact pointwise
   AL ODE verification (`alDarkSoliton_hasDerivAt`).
4. **Discrete Peregrine soliton (`alPeregrineSoliton`)**: focusing regime (`κ = -1`), strict
   positivity of the rational denominator (`alPeregrineDenom_pos`), and exact pointwise AL ODE
   verification (`alPeregrineSoliton_hasDerivAt`).

## Main declarations

* `Papers.arxiv_2303_02383.alPointwiseRhs`,
  `Papers.arxiv_2303_02383.alField_apply_eq_alPointwiseRhs`
* `Papers.arxiv_2303_02383.alBrightSolitonCoord`,
  `Papers.arxiv_2303_02383.memℓp_alBrightSolitonCoord`,
  `Papers.arxiv_2303_02383.alBrightSoliton`,
  `Papers.arxiv_2303_02383.alBrightSolitonCoord_hasDerivAt`,
  `Papers.arxiv_2303_02383.alBrightSoliton_hasDerivAt`,
  `Papers.arxiv_2303_02383.alBrightSoliton_isGlobalALSol`,
  `Papers.arxiv_2303_02383.alBrightSoliton_norm_zero_le`,
  `Papers.arxiv_2303_02383.brightSoliton_dgl_closeness_witness`
* `Papers.arxiv_2303_02383.alDarkSoliton`,
  `Papers.arxiv_2303_02383.alDarkSoliton_hasDerivAt`
* `Papers.arxiv_2303_02383.alPeregrineDenom`,
  `Papers.arxiv_2303_02383.alPeregrineDenom_pos`,
  `Papers.arxiv_2303_02383.alPeregrineSoliton`,
  `Papers.arxiv_2303_02383.alPeregrineSoliton_hasDerivAt`

## Source correspondence

- `DGL_Solitons_V27_ARXIV.tex` Section 3.2, Eqs. `\eqref{eq:dark-soliton}` (L685–692, L711),
  `\eqref{eq:one-soliton}` (L722–729), and `\eqref{prw_exact}` (L761–764).

## Formalization Notes

In `\eqref{eq:one-soliton}` (L725), the bright soliton frequency is written as `-2 cos α cosh β`;
the exact AL frequency (arising from the `2 i ψ_n` term in the discrete Laplacian) is
`2 - 2 cos α cosh β`. Similarly, in `\eqref{eq:dark-soliton}` (L688–689), the dark soliton
frequency and speed are written as `cos α sech β` and `-β⁻¹ sin α tanh β`, whereas the exact AL
frequency is `2 - 2 cos α sech² β` and the exact speed is `2 β⁻¹ sin α tanh β` (as printed in
L711). Both equations also carry the amplitude factor `1 / √|κ|` for general `κ ≠ 0` (`|κ| = 1`
in the numerical experiments of Section 3.2).
-/

noncomputable section

open Complex Filter Metric Set
open scoped ComplexConjugate ENNReal InnerProductSpace lp NNReal Topology

namespace Papers.arxiv_2303_02383

public section

/-! ## 1. Pointwise Ablowitz–Ladik Lattice RHS -/

/-- Pointwise right-hand side of the Ablowitz–Ladik lattice `\eqref{eq:AL}` on `ℤ → ℂ`:
`(alPointwiseRhs κ ψ)_n = i (ψ_{n+1} - 2 ψ_n + ψ_{n-1}) - i κ (ψ_{n+1} + ψ_{n-1}) |ψ_n|^2`. -/
def alPointwiseRhs (κ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) : ℂ :=
  I * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) -
    I * (κ : ℂ) * ((ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ))

theorem alPointwiseRhs_def (κ : ℝ) (ψ : ℤ → ℂ) (n : ℤ) :
    alPointwiseRhs κ ψ n =
      I * (ψ (n + 1) - 2 * ψ n + ψ (n - 1)) -
        I * (κ : ℂ) * ((ψ (n + 1) + ψ (n - 1)) * ((‖ψ n‖ ^ 2 : ℝ) : ℂ)) := by rfl

theorem alField_apply_eq_alPointwiseRhs (κ : ℝ) (ψ : ℓ²(ℤ, ℂ)) (n : ℤ) :
    alField κ ψ n = alPointwiseRhs κ ψ n := by
  rw [alField_apply, alPointwiseRhs_def]

/-! ## 2. Discrete Bright Soliton (`κ < 0`) -/

section BrightSoliton

/-- Amplitude `A = sinh β / √(-κ)` of the discrete bright soliton for focusing `κ < 0`. -/
def alBrightAmp (κ β : ℝ) : ℝ := Real.sinh β / Real.sqrt (-κ)

theorem alBrightAmp_def (κ β : ℝ) :
    alBrightAmp κ β = Real.sinh β / Real.sqrt (-κ) := by rfl

/-- Frequency `ω = 2 - 2 cos α cosh β` of the discrete bright soliton. -/
def alBrightOmega (α β : ℝ) : ℝ := 2 - 2 * Real.cos α * Real.cosh β

theorem alBrightOmega_def (α β : ℝ) :
    alBrightOmega α β = 2 - 2 * Real.cos α * Real.cosh β := by rfl

/-- Velocity `c = 2 sin α sinh β / β` of the discrete bright soliton. -/
def alBrightSpeed (α β : ℝ) : ℝ := 2 * Real.sin α * Real.sinh β / β

theorem alBrightSpeed_def (α β : ℝ) :
    alBrightSpeed α β = 2 * Real.sin α * Real.sinh β / β := by rfl

/-- Coordinate profile of the discrete bright soliton `\eqref{eq:one-soliton}` of the
Ablowitz–Ladik lattice on `ℤ`. -/
def alBrightSolitonCoord (κ α β t : ℝ) (n : ℤ) : ℂ :=
  ((alBrightAmp κ β / Real.cosh (β * ((n : ℝ) - alBrightSpeed α β * t)) : ℝ) : ℂ) *
    Complex.exp (I * ((α * (n : ℝ) - alBrightOmega α β * t : ℝ) : ℂ))

theorem alBrightSolitonCoord_def (κ α β t : ℝ) (n : ℤ) :
    alBrightSolitonCoord κ α β t n =
      ((alBrightAmp κ β / Real.cosh (β * ((n : ℝ) - alBrightSpeed α β * t)) : ℝ) : ℂ) *
        Complex.exp (I * ((α * (n : ℝ) - alBrightOmega α β * t : ℝ) : ℂ)) := by rfl

private lemma exp_abs_div_two_le_cosh (x : ℝ) : Real.exp |x| / 2 ≤ Real.cosh x :=
  (div_le_div_of_nonneg_right (Real.exp_abs_le x) (by norm_num)).trans_eq (Real.cosh_eq x).symm

private lemma inv_cosh_le_two_exp_neg_abs (x : ℝ) :
    (Real.cosh x)⁻¹ ≤ 2 * Real.exp (-|x|) := by
  have h1 : Real.exp |x| / 2 ≤ Real.cosh x := exp_abs_div_two_le_cosh x
  have h2 : (Real.cosh x)⁻¹ ≤ (Real.exp |x| / 2)⁻¹ :=
    inv_anti₀ (by positivity) h1
  rwa [inv_div, div_eq_mul_inv, ← Real.exp_neg] at h2

private lemma norm_alBrightSolitonCoord_le (κ α : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ)
    (n : ℤ) :
    ‖alBrightSolitonCoord κ α β t n‖ ≤
      (2 * |alBrightAmp κ β| * Real.exp (β * |alBrightSpeed α β * t|)) *
        Real.exp (-(β * |(n : ℝ)|)) := by
  rw [alBrightSolitonCoord_def, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal,
    mul_one, Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_inv,
    abs_of_pos (Real.cosh_pos _)]
  have hinv := inv_cosh_le_two_exp_neg_abs (β * ((n : ℝ) - alBrightSpeed α β * t))
  have habs : β * |(n : ℝ)| - β * |alBrightSpeed α β * t| ≤
      |β * ((n : ℝ) - alBrightSpeed α β * t)| := by
    rw [abs_mul β, abs_of_pos hβ]
    have htri : |(n : ℝ)| ≤ |(n : ℝ) - alBrightSpeed α β * t| + |alBrightSpeed α β * t| := by
      simpa only [sub_add_cancel] using abs_add_le ((n : ℝ) - alBrightSpeed α β * t)
        (alBrightSpeed α β * t)
    nlinarith [hβ.le]
  have hexp : Real.exp (-|β * ((n : ℝ) - alBrightSpeed α β * t)|) ≤
      Real.exp (β * |alBrightSpeed α β * t|) * Real.exp (-(β * |(n : ℝ)|)) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  calc |alBrightAmp κ β| * (Real.cosh (β * ((n : ℝ) - alBrightSpeed α β * t)))⁻¹
    _ ≤ |alBrightAmp κ β| * (2 * Real.exp (-|β * ((n : ℝ) - alBrightSpeed α β * t)|)) := by
        gcongr
    _ ≤ |alBrightAmp κ β| * (2 * (Real.exp (β * |alBrightSpeed α β * t|) *
          Real.exp (-(β * |(n : ℝ)|)))) := by
        gcongr
    _ = (2 * |alBrightAmp κ β| * Real.exp (β * |alBrightSpeed α β * t|)) *
          Real.exp (-(β * |(n : ℝ)|)) := by ring

/-- The discrete bright soliton lies in `ℓ²(ℤ, ℂ)` for every `β > 0` and `t : ℝ`. -/
theorem memℓp_alBrightSolitonCoord (κ α : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    Memℓp (alBrightSolitonCoord κ α β t) 2 := by
  refine memℓp_gen ?_
  have h2 : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  simp_rw [h2, Real.rpow_natCast]
  let C : ℝ := 2 * |alBrightAmp κ β| * Real.exp (β * |alBrightSpeed α β * t|)
  have hsum_exp : Summable (fun n : ℤ ↦ Real.exp (-(2 * β * |(n : ℝ)|))) :=
    TauCeti.summable_exp_neg_mul_abs_int (by positivity)
  refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
    (hsum_exp.mul_left (C ^ 2))
  have hpt : ‖alBrightSolitonCoord κ α β t n‖ ≤ C * Real.exp (-(β * |(n : ℝ)|)) :=
    norm_alBrightSolitonCoord_le κ α hβ t n
  have hsq : ‖alBrightSolitonCoord κ α β t n‖ ^ 2 ≤ (C * Real.exp (-(β * |(n : ℝ)|))) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hpt 2
  calc ‖alBrightSolitonCoord κ α β t n‖ ^ 2
    _ ≤ C ^ 2 * (Real.exp (-(β * |(n : ℝ)|))) ^ 2 := by
        simpa only [mul_pow] using hsq
    _ = C ^ 2 * Real.exp (-(2 * β * |(n : ℝ)|)) := by
        rw [← Real.exp_nat_mul]
        congr 2
        push_cast
        ring

/-- Discrete bright soliton of the Ablowitz–Ladik lattice as an `ℓ²(ℤ, ℂ)`-valued curve. -/
def alBrightSoliton (κ α β : ℝ) (hβ : 0 < β) (t : ℝ) : ℓ²(ℤ, ℂ) :=
  ⟨alBrightSolitonCoord κ α β t, memℓp_alBrightSolitonCoord κ α hβ t⟩

@[simp]
theorem alBrightSoliton_apply (κ α β : ℝ) (hβ : 0 < β) (t : ℝ) (n : ℤ) :
    alBrightSoliton κ α β hβ t n = alBrightSolitonCoord κ α β t n := by rfl

private lemma cosh_add_mul_cosh_sub (u β : ℝ) :
    Real.cosh (u + β) * Real.cosh (u - β) = Real.cosh u ^ 2 + Real.sinh β ^ 2 := by
  rw [Real.cosh_add, Real.cosh_sub]
  have hu := Real.cosh_sq_sub_sinh_sq u
  have hβ := Real.cosh_sq_sub_sinh_sq β
  nlinarith [sq (Real.cosh u), sq (Real.sinh u), sq (Real.cosh β), sq (Real.sinh β)]

/-- Pointwise Ablowitz–Ladik ODE verification for the discrete bright soliton
`\eqref{eq:one-soliton}` in the focusing regime `κ < 0` with exact frequency
`ω = 2 - 2 cos α cosh β`. -/
theorem alBrightSolitonCoord_hasDerivAt {κ : ℝ} (hκ : κ < 0) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) (n : ℤ) :
    HasDerivAt (fun τ ↦ alBrightSolitonCoord κ α β τ n)
      (alPointwiseRhs κ (alBrightSolitonCoord κ α β t) n) t := by
  let A : ℝ := alBrightAmp κ β
  let ω : ℝ := alBrightOmega α β
  let c : ℝ := alBrightSpeed α β
  let u : ℝ → ℝ := fun τ ↦ β * ((n : ℝ) - c * τ)
  let θ : ℝ → ℝ := fun τ ↦ α * (n : ℝ) - ω * τ
  have hβc : β * c = 2 * Real.sin α * Real.sinh β := by
    dsimp only [c, alBrightSpeed]
    field_simp [hβ]
  have hu : HasDerivAt u (-(2 * Real.sin α * Real.sinh β)) t := by
    have hlin : HasDerivAt (fun τ ↦ (n : ℝ) - c * τ) (-c) t :=
      ((hasDerivAt_id' t).const_mul c |>.congr_deriv (mul_one c)).const_sub (n : ℝ)
    have hmul := hlin.const_mul β
    refine hmul.congr_deriv ?_
    calc β * (-c) = -(β * c) := by ring
      _ = -(2 * Real.sin α * Real.sinh β) := by rw [hβc]
  have hθ : HasDerivAt θ (-ω) t :=
    ((hasDerivAt_id' t).const_mul ω |>.congr_deriv (mul_one ω)).const_sub (α * (n : ℝ))
  have hcosh_inv : HasDerivAt (fun τ ↦ (Real.cosh (u τ))⁻¹)
      (-Real.sinh (u t) / Real.cosh (u t) ^ 2 * (-(2 * Real.sin α * Real.sinh β))) t := by
    have hc : HasDerivAt (fun τ ↦ Real.cosh (u τ))
        (Real.sinh (u t) * -(2 * Real.sin α * Real.sinh β)) t :=
      (Real.hasDerivAt_cosh (u t)).comp t hu
    refine (hc.inv (Real.cosh_pos (u t)).ne').congr_deriv ?_
    ring
  have hamp : HasDerivAt (fun τ ↦ ((A / Real.cosh (u τ) : ℝ) : ℂ))
      ((A * (2 * Real.sin α * Real.sinh β * Real.sinh (u t) / Real.cosh (u t) ^ 2) : ℝ) : ℂ)
      t := by
    have h1 : HasDerivAt (fun τ ↦ A / Real.cosh (u τ))
        (A * (2 * Real.sin α * Real.sinh β * Real.sinh (u t) / Real.cosh (u t) ^ 2)) t := by
      refine (hcosh_inv.const_mul A).congr_deriv ?_
      ring
    exact h1.ofReal_comp
  have hexp : HasDerivAt (fun τ ↦ Complex.exp (I * ((θ τ : ℝ) : ℂ)))
      (Complex.exp (I * ((θ t : ℝ) : ℂ)) * (I * ((-ω : ℝ) : ℂ))) t := by
    have harg : HasDerivAt (fun τ ↦ I * ((θ τ : ℝ) : ℂ)) (I * ((-ω : ℝ) : ℂ)) t :=
      hθ.ofReal_comp.const_mul I
    exact (Complex.hasDerivAt_exp (I * ((θ t : ℝ) : ℂ))).comp t harg
  have hprod : HasDerivAt (fun τ ↦ alBrightSolitonCoord κ α β τ n)
      (((A * (2 * Real.sin α * Real.sinh β * Real.sinh (u t) / Real.cosh (u t) ^ 2) : ℝ) : ℂ) *
        Complex.exp (I * ((θ t : ℝ) : ℂ)) +
        ((A / Real.cosh (u t) : ℝ) : ℂ) *
          (Complex.exp (I * ((θ t : ℝ) : ℂ)) * (I * ((-ω : ℝ) : ℂ)))) t := by
    simpa only [Pi.mul_def, alBrightSolitonCoord_def] using hamp.mul hexp
  refine hprod.congr_deriv ?_
  let ut : ℝ := u t
  let θt : ℝ := θ t
  have hu_p : β * (((n + 1 : ℤ) : ℝ) - c * t) = ut + β := by
    dsimp only [ut, u]; push_cast; ring
  have hu_m : β * (((n - 1 : ℤ) : ℝ) - c * t) = ut - β := by
    dsimp only [ut, u]; push_cast; ring
  have hθ_p : α * ((n + 1 : ℤ) : ℝ) - ω * t = θt + α := by
    dsimp only [θt, θ]; push_cast; ring
  have hθ_m : α * ((n - 1 : ℤ) : ℝ) - ω * t = θt - α := by
    dsimp only [θt, θ]; push_cast; ring
  have hnorm : ‖alBrightSolitonCoord κ α β t n‖ ^ 2 = A ^ 2 / Real.cosh ut ^ 2 := by
    rw [alBrightSolitonCoord_def, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal,
      mul_one, Real.norm_eq_abs, sq_abs]
    change (A / Real.cosh ut) ^ 2 = A ^ 2 / Real.cosh ut ^ 2
    ring
  have hκA : (κ : ℂ) * (A : ℂ) ^ 2 = -((Real.sinh β : ℂ) ^ 2) := by
    have hneg : 0 < -κ := neg_pos.mpr hκ
    have hsq : Real.sqrt (-κ) ^ 2 = -κ := Real.sq_sqrt hneg.le
    have hreal : κ * A ^ 2 = -(Real.sinh β ^ 2) := by
      dsimp only [A, alBrightAmp]
      calc κ * (Real.sinh β / Real.sqrt (-κ)) ^ 2
        _ = κ * (Real.sinh β ^ 2 / (-κ)) := by rw [div_pow, hsq]
        _ = -((-κ) * (Real.sinh β ^ 2 / (-κ))) := by ring
        _ = -(Real.sinh β ^ 2) := by rw [mul_div_cancel₀ _ hneg.ne']
    exact_mod_cast hreal
  have hc_ut : Real.cosh ut ≠ 0 := (Real.cosh_pos ut).ne'
  have hc_up : Real.cosh (ut + β) ≠ 0 := (Real.cosh_pos _).ne'
  have hc_um : Real.cosh (ut - β) ≠ 0 := (Real.cosh_pos _).ne'
  have hc_utC : (Real.cosh ut : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_ut
  have hc_upC : (Real.cosh (ut + β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_up
  have hc_umC : (Real.cosh (ut - β) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_um
  have hcosh_prod : (Real.cosh (ut + β) : ℂ) * (Real.cosh (ut - β) : ℂ) =
      (Real.cosh ut : ℂ) ^ 2 + (Real.sinh β : ℂ) ^ 2 := by
    exact_mod_cast cosh_add_mul_cosh_sub ut β
  have hden_ne : (Real.cosh ut : ℂ) ^ 2 + (Real.sinh β : ℂ) ^ 2 ≠ 0 := by
    rw [← hcosh_prod]
    exact mul_ne_zero hc_upC hc_umC
  have hcosh_p : (Real.cosh (ut + β) : ℂ) =
      (Real.cosh ut : ℂ) * (Real.cosh β : ℂ) + (Real.sinh ut : ℂ) * (Real.sinh β : ℂ) := by
    exact_mod_cast Real.cosh_add ut β
  have hcosh_m : (Real.cosh (ut - β) : ℂ) =
      (Real.cosh ut : ℂ) * (Real.cosh β : ℂ) - (Real.sinh ut : ℂ) * (Real.sinh β : ℂ) := by
    exact_mod_cast Real.cosh_sub ut β
  have hexp_p : Complex.exp (I * ((θt + α : ℝ) : ℂ)) =
      Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) := by
    rw [show I * ((θt + α : ℝ) : ℂ) = I * (θt : ℂ) + (α : ℂ) * I by
      simp only [Complex.ofReal_add]; ring]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_m : Complex.exp (I * ((θt - α : ℝ) : ℂ)) =
      Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) := by
    rw [show I * ((θt - α : ℝ) : ℂ) = I * (θt : ℂ) + ((-α : ℝ) : ℂ) * I by
      simp only [Complex.ofReal_sub, Complex.ofReal_neg]; ring]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsum_frac :
      ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) / (Real.cosh (ut + β) : ℂ) +
        ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) / (Real.cosh (ut - β) : ℂ) =
        (2 * (Real.cos α : ℂ) * (Real.cosh ut : ℂ) * (Real.cosh β : ℂ) -
          2 * I * (Real.sin α : ℂ) * (Real.sinh ut : ℂ) * (Real.sinh β : ℂ)) /
          ((Real.cosh ut : ℂ) ^ 2 + (Real.sinh β : ℂ) ^ 2) := by
    rw [div_add_div _ _ hc_upC hc_umC, hcosh_prod, hcosh_p, hcosh_m]
    congr 1
    ring
  rw [alPointwiseRhs_def, hnorm, alBrightSolitonCoord_def, alBrightSolitonCoord_def,
    alBrightSolitonCoord_def]
  change _ = I * (((A / Real.cosh (β * (((n + 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n + 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ)) -
      2 * (((A / Real.cosh ut : ℝ) : ℂ) * Complex.exp (I * (θt : ℂ))) +
      ((A / Real.cosh (β * (((n - 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n - 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ))) -
    I * (κ : ℂ) * ((((A / Real.cosh (β * (((n + 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n + 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ)) +
      ((A / Real.cosh (β * (((n - 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n - 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ))) *
      ((A ^ 2 / Real.cosh ut ^ 2 : ℝ) : ℂ))
  rw [hu_p, hu_m, hθ_p, hθ_m, hexp_p, hexp_m]
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
    Complex.ofReal_ofNat]
  let S : ℂ := ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) / (Real.cosh (ut + β) : ℂ) +
    ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) / (Real.cosh (ut - β) : ℂ)
  have hrhs :
      I * ((A : ℂ) / (Real.cosh (ut + β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I)) -
          2 * ((A : ℂ) / (Real.cosh ut : ℂ) * Complex.exp (I * (θt : ℂ))) +
          (A : ℂ) / (Real.cosh (ut - β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I))) -
        I * (κ : ℂ) * (((A : ℂ) / (Real.cosh (ut + β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I)) +
          (A : ℂ) / (Real.cosh (ut - β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I))) *
          ((A : ℂ) ^ 2 / (Real.cosh ut : ℂ) ^ 2)) =
      (A : ℂ) * Complex.exp (I * (θt : ℂ)) *
        (I * (S * (1 - (κ : ℂ) * (A : ℂ) ^ 2 / (Real.cosh ut : ℂ) ^ 2) -
          2 / (Real.cosh ut : ℂ))) := by
    dsimp only [S]
    ring
  rw [hrhs, hκA]
  dsimp only [S]
  rw [hsum_frac]
  have hlhs :
      ((A : ℂ) * (2 * (Real.sin α : ℂ) * (Real.sinh β : ℂ) * (Real.sinh ut : ℂ) /
          (Real.cosh ut : ℂ) ^ 2)) * Complex.exp (I * (θt : ℂ)) +
        (A : ℂ) / (Real.cosh ut : ℂ) *
          (Complex.exp (I * (θt : ℂ)) * (I * -(ω : ℂ))) =
      (A : ℂ) * Complex.exp (I * (θt : ℂ)) *
        (2 * (Real.sin α : ℂ) * (Real.sinh β : ℂ) * (Real.sinh ut : ℂ) /
          (Real.cosh ut : ℂ) ^ 2 - I * (ω : ℂ) / (Real.cosh ut : ℂ)) := by
    ring
  rw [hlhs]
  congr 1
  dsimp only [ω, alBrightOmega]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  field_simp [hc_utC, hden_ne]
  ring_nf
  simp only [Complex.I_sq]
  ring

private lemma alBrightSolitonCoord_norm_bound_on_Icc (κ α : ℝ) {β : ℝ} (hβ : 0 < β) (t : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (t - 1) (t + 1), ∀ m : ℤ,
      ‖alBrightSolitonCoord κ α β s m‖ ≤ B * Real.exp (-(β * |(m : ℝ)|)) := by
  let B : ℝ := 2 * (|alBrightAmp κ β| + 1) * Real.exp (β * |alBrightSpeed α β| * (|t| + 1))
  refine ⟨B, by positivity, fun s hs m ↦ ?_⟩
  have hs_abs : |s| ≤ |t| + 1 := by
    rw [abs_le]
    have h1 := neg_abs_le t
    have h2 := le_abs_self t
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsp : |alBrightSpeed α β * s| ≤ |alBrightSpeed α β| * (|t| + 1) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hs_abs (abs_nonneg _)
  have h1 := norm_alBrightSolitonCoord_le κ α hβ s m
  have h2 : 2 * |alBrightAmp κ β| * Real.exp (β * |alBrightSpeed α β * s|) ≤ B := by
    dsimp only [B]
    have hexp : Real.exp (β * |alBrightSpeed α β * s|) ≤
        Real.exp (β * |alBrightSpeed α β| * (|t| + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hamp : |alBrightAmp κ β| ≤ |alBrightAmp κ β| + 1 := by linarith
    gcongr
  exact h1.trans (mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le)

/-- `ℓ²(ℤ, ℂ)` differentiability of the discrete bright soliton along the AL vector field. -/
theorem alBrightSoliton_hasDerivAt {κ : ℝ} (hκ : κ < 0) (α : ℝ) {β : ℝ} (hβ : 0 < β)
    (t : ℝ) :
    HasDerivAt (alBrightSoliton κ α β hβ) (alField κ (alBrightSoliton κ α β hβ t)) t := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  let ψ := alBrightSoliton κ α β hβ
  let v := alField κ (ψ t)
  change Tendsto (fun h : ℝ ↦ h⁻¹ • (ψ (t + h) - ψ t)) (𝓝[≠] 0) (𝓝 v)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tend : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (ψ (t + h) - ψ t) - v‖ ^ 2) (𝓝[≠] 0) (𝓝 0) := by
    obtain ⟨B, hB_pos, hB⟩ := alBrightSolitonCoord_norm_bound_on_Icc κ α hβ t
    let CM : ℝ := (4 + 2 * |κ| * B ^ 2) * B * Real.exp β
    have hCM_pos : 0 < CM := by positivity
    let M : ℤ → ℝ := fun n ↦ CM * Real.exp (-(β * |(n : ℝ)|))
    have hM_bound : ∀ s ∈ Icc (t - 1) (t + 1), ∀ n : ℤ,
        ‖alPointwiseRhs κ (alBrightSolitonCoord κ α β s) n‖ ≤ M n := fun s hs n ↦ by
      have hn0 := hB s hs n
      have hnp := hB s hs (n + 1)
      have hnm := hB s hs (n - 1)
      have habs_p : |(n : ℝ)| - 1 ≤ |((n + 1 : ℤ) : ℝ)| := by
        push_cast
        have := abs_sub_abs_le_abs_sub (n : ℝ) (-1 : ℝ)
        simpa only [sub_neg_eq_add, abs_neg, abs_one] using this
      have habs_m : |(n : ℝ)| - 1 ≤ |((n - 1 : ℤ) : ℝ)| := by
        push_cast
        have := abs_sub_abs_le_abs_sub (n : ℝ) (1 : ℝ)
        simpa only [abs_one] using this
      have hexp_p : Real.exp (-(β * |((n + 1 : ℤ) : ℝ)|)) ≤
          Real.exp β * Real.exp (-(β * |(n : ℝ)|)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hexp_m : Real.exp (-(β * |((n - 1 : ℤ) : ℝ)|)) ≤
          Real.exp β * Real.exp (-(β * |(n : ℝ)|)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith)
      have hexp_0 : Real.exp (-(β * |(n : ℝ)|)) ≤ Real.exp β * Real.exp (-(β * |(n : ℝ)|)) :=
        le_mul_of_one_le_left (Real.exp_pos _).le (Real.one_le_exp hβ.le)
      have hbn : ‖alBrightSolitonCoord κ α β s n‖ ≤ B := by
        refine hn0.trans (mul_le_of_le_one_right hB_pos.le ?_)
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hn0' : ‖alBrightSolitonCoord κ α β s n‖ ≤
          B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) :=
        hn0.trans (by calc B * Real.exp (-(β * |(n : ℝ)|))
          _ ≤ B * (Real.exp β * Real.exp (-(β * |(n : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hexp_0 hB_pos.le
          _ = B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) := by ring)
      have hnp' : ‖alBrightSolitonCoord κ α β s (n + 1)‖ ≤
          B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) :=
        hnp.trans (by calc B * Real.exp (-(β * |((n + 1 : ℤ) : ℝ)|))
          _ ≤ B * (Real.exp β * Real.exp (-(β * |(n : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hexp_p hB_pos.le
          _ = B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) := by ring)
      have hnm' : ‖alBrightSolitonCoord κ α β s (n - 1)‖ ≤
          B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) :=
        hnm.trans (by calc B * Real.exp (-(β * |((n - 1 : ℤ) : ℝ)|))
          _ ≤ B * (Real.exp β * Real.exp (-(β * |(n : ℝ)|))) :=
              mul_le_mul_of_nonneg_left hexp_m hB_pos.le
          _ = B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) := by ring)
      rw [alPointwiseRhs_def]
      calc ‖I * (alBrightSolitonCoord κ α β s (n + 1) - 2 * alBrightSolitonCoord κ α β s n +
              alBrightSolitonCoord κ α β s (n - 1)) -
            I * (κ : ℂ) * ((alBrightSolitonCoord κ α β s (n + 1) +
              alBrightSolitonCoord κ α β s (n - 1)) *
              ((‖alBrightSolitonCoord κ α β s n‖ ^ 2 : ℝ) : ℂ))‖
        _ ≤ ‖I * (alBrightSolitonCoord κ α β s (n + 1) - 2 * alBrightSolitonCoord κ α β s n +
              alBrightSolitonCoord κ α β s (n - 1))‖ +
            ‖I * (κ : ℂ) * ((alBrightSolitonCoord κ α β s (n + 1) +
              alBrightSolitonCoord κ α β s (n - 1)) *
              ((‖alBrightSolitonCoord κ α β s n‖ ^ 2 : ℝ) : ℂ))‖ := norm_sub_le _ _
        _ ≤ (‖alBrightSolitonCoord κ α β s (n + 1)‖ + 2 * ‖alBrightSolitonCoord κ α β s n‖ +
              ‖alBrightSolitonCoord κ α β s (n - 1)‖) +
            |κ| * ((‖alBrightSolitonCoord κ α β s (n + 1)‖ +
              ‖alBrightSolitonCoord κ α β s (n - 1)‖) *
              ‖alBrightSolitonCoord κ α β s n‖ ^ 2) := by
          simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
            Real.norm_of_nonneg (sq_nonneg _)]
          gcongr
          · exact (norm_add_le _ _).trans (add_le_add
              ((norm_sub_le _ _).trans (by simp)) le_rfl)
          · exact norm_add_le _ _
        _ ≤ (B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) +
              2 * (B * Real.exp β * Real.exp (-(β * |(n : ℝ)|))) +
              B * Real.exp β * Real.exp (-(β * |(n : ℝ)|))) +
            |κ| * ((B * Real.exp β * Real.exp (-(β * |(n : ℝ)|)) +
              B * Real.exp β * Real.exp (-(β * |(n : ℝ)|))) * B ^ 2) := by gcongr
        _ = M n := by dsimp only [M, CM]; ring
    let f : ℝ → ℤ → ℝ := fun h n ↦
      if |h| ≤ 1 ∧ h ≠ 0 then ‖h⁻¹ • (ψ (t + h) n - ψ t n) - v n‖ ^ 2 else 0
    let bound : ℤ → ℝ := fun n ↦ (2 * M n) ^ 2
    have h_sum : Summable bound := by
      have hbase : Summable (fun n : ℤ ↦ Real.exp (-(2 * β * |(n : ℝ)|))) :=
        TauCeti.summable_exp_neg_mul_abs_int (by positivity)
      have hbd : bound = fun n : ℤ ↦ (2 * CM) ^ 2 * Real.exp (-(2 * β * |(n : ℝ)|)) := by
        ext n
        calc bound n = (2 * (CM * Real.exp (-(β * |(n : ℝ)|)))) ^ 2 := rfl
          _ = (2 * CM) ^ 2 * (Real.exp (-(β * |(n : ℝ)|))) ^ 2 := by ring
          _ = (2 * CM) ^ 2 * Real.exp (-(2 * β * |(n : ℝ)|)) := by
              rw [← Real.exp_nat_mul,
                show ((2 : ℕ) : ℝ) * -(β * |(n : ℝ)|) = -(2 * β * |(n : ℝ)|) by
                  push_cast; ring]
      rw [hbd]
      exact hbase.mul_left _
    have hψ_coe : (ψ t : ℤ → ℂ) = alBrightSolitonCoord κ α β t :=
      funext fun m ↦ alBrightSoliton_apply κ α β hβ t m
    have h_le : ∀ (n : ℤ) (h : ℝ), ‖f h n‖ ≤ bound n := fun n h ↦ by
      dsimp only [f]
      split_ifs with hh
      · rw [Real.norm_of_nonneg (sq_nonneg _)]
        have ht_mem : t ∈ Icc (t - 1) (t + 1) := ⟨by linarith, by linarith⟩
        have hth_mem : t + h ∈ Icc (t - 1) (t + 1) := by
          have := abs_le.mp hh.1
          exact ⟨by linarith, by linarith⟩
        have hmvt := (convex_Icc (t - 1) (t + 1)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := fun τ ↦ alBrightSolitonCoord κ α β τ n)
          (f' := fun τ ↦ alPointwiseRhs κ (alBrightSolitonCoord κ α β τ) n)
          (fun τ _ ↦ (alBrightSolitonCoord_hasDerivAt hκ α hβ.ne' τ n).hasDerivWithinAt)
          (fun τ hτ ↦ hM_bound τ hτ n) ht_mem hth_mem
        rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
        have hslope_le : ‖h⁻¹ • (ψ (t + h) n - ψ t n)‖ ≤ M n := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          calc |h|⁻¹ * ‖ψ (t + h) n - ψ t n‖
            _ ≤ |h|⁻¹ * (M n * |h|) := by
                gcongr
                simpa only [ψ, alBrightSoliton_apply] using hmvt
            _ = M n := by field_simp [abs_ne_zero.mpr hh.2]
        have hv_le : ‖v n‖ ≤ M n := by
          have hveq : v n = alPointwiseRhs κ (alBrightSolitonCoord κ α β t) n := by
            simp only [v, alField_apply_eq_alPointwiseRhs, hψ_coe]
          rw [hveq]
          exact hM_bound t ht_mem n
        have hdiff_le : ‖h⁻¹ • (ψ (t + h) n - ψ t n) - v n‖ ≤ 2 * M n := by
          calc ‖h⁻¹ • (ψ (t + h) n - ψ t n) - v n‖
            _ ≤ ‖h⁻¹ • (ψ (t + h) n - ψ t n)‖ + ‖v n‖ := norm_sub_le _ _
            _ ≤ M n + M n := add_le_add hslope_le hv_le
            _ = 2 * M n := by ring
        exact pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
      · rw [norm_zero]
        exact sq_nonneg _
    have h_pt : ∀ n : ℤ, Tendsto (fun h : ℝ ↦ f h n) (𝓝[≠] 0) (𝓝 0) := fun n ↦ by
      have hd := hasDerivAt_iff_tendsto_slope_zero.mp
        (alBrightSolitonCoord_hasDerivAt hκ α hβ.ne' t n)
      have hlim : Tendsto (fun h : ℝ ↦ ‖h⁻¹ • (ψ (t + h) n - ψ t n) - v n‖ ^ 2)
          (𝓝[≠] 0) (𝓝 0) := by
        have h0 := (tendsto_iff_norm_sub_tendsto_zero.mp hd).pow 2
        have hveq : v n = alPointwiseRhs κ (alBrightSolitonCoord κ α β t) n := by
          simp only [v, alField_apply_eq_alPointwiseRhs, hψ_coe]
        simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ψ,
          alBrightSoliton_apply, hveq] using h0
      refine hlim.congr' ?_
      have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh hne
      have habs : |h| ≤ 1 := abs_le.mpr hh
      have hne0 : h ≠ 0 := hne
      dsimp only [f]
      exact (ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨habs, hne0⟩)).symm
    have htend_f := tendsto_tsum_of_dominated_convergence h_sum h_pt
      (Eventually.of_forall fun h n ↦ h_le n h)
    simp only [tsum_zero] at htend_f
    refine htend_f.congr' ?_
    have hnhds : Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [nhdsWithin_le_nhds hnhds, self_mem_nhdsWithin] with h hh hne
    have habs : |h| ≤ 1 := abs_le.mpr hh
    have hne0 : h ≠ 0 := hne
    have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    have hnorm_sq := (lp.norm_rpow_eq_tsum h2 (h⁻¹ • (ψ (t + h) - ψ t) - v)).symm
    have h2real : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
    rw [h2real, Real.rpow_natCast] at hnorm_sq
    simp_rw [Real.rpow_natCast, lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply,
      lp.coeFn_sub, Pi.sub_apply] at hnorm_sq
    rw [← hnorm_sq]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨habs, hne0⟩)
  have hsqrt := hsq_tend.sqrt
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- The discrete bright soliton is a global forward solution of the Ablowitz–Ladik lattice
`\eqref{eq:AL}` on `[0, ∞)` in `ℓ²(ℤ, ℂ)`. -/
theorem alBrightSoliton_isGlobalALSol {κ : ℝ} (hκ : κ < 0) (α : ℝ) {β : ℝ} (hβ : 0 < β) :
    IsGlobalALSol κ (alBrightSoliton κ α β hβ 0) (alBrightSoliton κ α β hβ) := by
  rw [isGlobalALSol_iff, ODE.isGlobalForwardODESol_iff]
  exact ⟨rfl, fun _ _ ↦ trivial, fun t _ ↦
    (alBrightSoliton_hasDerivAt hκ α hβ t).hasDerivWithinAt⟩

private lemma exp_one_sixth_le_two : Real.exp (1 / 6 : ℝ) ≤ 2 := by
  refine le_of_pow_le_pow_left₀ (n := 6) (by norm_num) (by norm_num) ?_
  rw [← Real.exp_nat_mul]
  have h1 : (6 : ℕ) * (1 / 6 : ℝ) = 1 := by norm_num
  rw [h1]
  exact Real.exp_one_lt_d9.le.trans (by norm_num)

/-- Quantitative `ℓ²` norm upper bound at `t = 0` for small-width bright solitons (`0 < β ≤ 1`):
`‖ψ(0)‖_{ℓ²} ≤ √(20 / (-κ)) √β`. -/
theorem alBrightSoliton_norm_zero_le {κ : ℝ} (hκ : κ < 0) (α : ℝ) {β : ℝ} (hβ0 : 0 < β)
    (hβ1 : β ≤ 1) :
    ‖alBrightSoliton κ α β hβ0 0‖ ≤ Real.sqrt (20 / (-κ)) * Real.sqrt β := by
  have hneg : 0 < -κ := neg_pos.mpr hκ
  have h2 : 0 < (2 : ℝ≥0∞).toReal := by norm_num
  have h2real : (2 : ℝ≥0∞).toReal = ((2 : ℕ) : ℝ) := by norm_num
  have hnorm_sq : ‖alBrightSoliton κ α β hβ0 0‖ ^ 2 =
      (Real.sinh β ^ 2 / (-κ)) * ∑' n : ℤ, (Real.cosh (β * (n : ℝ)))⁻¹ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum h2 (alBrightSoliton κ α β hβ0 0)
    rw [h2real, Real.rpow_natCast] at h
    simp_rw [Real.rpow_natCast] at h
    rw [h, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    rw [alBrightSoliton_apply, alBrightSolitonCoord_def, norm_mul,
      Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one, Real.norm_eq_abs, sq_abs,
      mul_zero, sub_zero, alBrightAmp_def, div_pow, div_pow, Real.sq_sqrt hneg.le]
    ring
  have hsinh : Real.sinh β ≤ 2 * β := by
    have h1 := Real.sinh_le_mul_exp_sq_div_six hβ0.le
    have h2' : Real.exp (β ^ 2 / 6) ≤ Real.exp (1 / 6 : ℝ) := by
      refine Real.exp_le_exp.mpr ?_
      have : β ^ 2 ≤ 1 := by nlinarith
      linarith
    calc Real.sinh β ≤ β * Real.exp (β ^ 2 / 6) := h1
      _ ≤ β * Real.exp (1 / 6 : ℝ) := by gcongr
      _ ≤ β * 2 := by gcongr; exact exp_one_sixth_le_two
      _ = 2 * β := by ring
  have hsinh_sq : Real.sinh β ^ 2 ≤ 4 * β ^ 2 := by
    have hnn : 0 ≤ Real.sinh β := Real.sinh_nonneg_iff.mpr hβ0.le
    calc Real.sinh β ^ 2 ≤ (2 * β) ^ 2 := pow_le_pow_left₀ hnn hsinh 2
      _ = 4 * β ^ 2 := by ring
  let f : ℤ → ℝ := fun n ↦ (Real.cosh (β * (n : ℝ)))⁻¹ ^ 2
  let g : ℤ → ℝ := fun n ↦ Real.exp (-(2 * β * |(n : ℝ)|))
  let h : ℤ → ℝ := fun n ↦ if n = 0 then 3 else 0
  have hg_sum : Summable g := TauCeti.summable_exp_neg_mul_abs_int (by positivity)
  have hh_sum : Summable h := (hasSum_ite_eq (0 : ℤ) (3 : ℝ)).summable
  have hfg_pt : ∀ n : ℤ, f n ≤ 4 * g n := fun n ↦ by
    have hinv := inv_cosh_le_two_exp_neg_abs (β * (n : ℝ))
    have hsq := pow_le_pow_left₀ (by positivity) hinv 2
    rw [abs_mul, abs_of_pos hβ0] at hsq
    calc f n ≤ (2 * Real.exp (-(β * |(n : ℝ)|))) ^ 2 := hsq
      _ = 4 * (Real.exp (-(β * |(n : ℝ)|))) ^ 2 := by ring
      _ = 4 * g n := by
          dsimp only [g]
          rw [← Real.exp_nat_mul,
            show ((2 : ℕ) : ℝ) * -(β * |(n : ℝ)|) = -(2 * β * |(n : ℝ)|) by
              push_cast; ring]
  have hf_sum : Summable f :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hfg_pt (hg_sum.mul_left 4)
  have hfg_le : ∀ n : ℤ, f n + h n ≤ 4 * g n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      simp [f, g, h]
      norm_num
    · simpa only [h, hn, ↓reduceIte, add_zero] using hfg_pt n
  have htsum_h : ∑' n : ℤ, h n = 3 := by
    simpa only [h] using tsum_ite_eq (0 : ℤ) (fun _ : ℤ ↦ (3 : ℝ))
  have htsum_g : ∑' n : ℤ, g n = (1 + Real.exp (-(2 * β))) / (1 - Real.exp (-(2 * β))) :=
    TauCeti.tsum_int_exp_neg_mul_abs (by positivity)
  have hsum_le : ∑' n : ℤ, f n ≤ 1 + 4 / β := by
    have hle := (hf_sum.add hh_sum).tsum_le_tsum hfg_le (hg_sum.mul_left 4)
    rw [hf_sum.tsum_add hh_sum, htsum_h, tsum_mul_left, htsum_g] at hle
    have he_lt : Real.exp (-(2 * β)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hsub_pos : 0 < 1 - Real.exp (-(2 * β)) := sub_pos.mpr he_lt
    have hexp_ge : 2 * β + 1 ≤ Real.exp (2 * β) := Real.add_one_le_exp (2 * β)
    have h8 : 8 * Real.exp (-(2 * β)) / (1 - Real.exp (-(2 * β))) ≤ 4 / β := by
      have hmul : 8 * Real.exp (-(2 * β)) / (1 - Real.exp (-(2 * β))) =
          8 / (Real.exp (2 * β) - 1) := by
        rw [Real.exp_neg]
        field_simp [(Real.exp_pos (2 * β)).ne']
      rw [hmul, div_le_div_iff₀ (by linarith) hβ0]
      linarith
    have h4 : 4 * ((1 + Real.exp (-(2 * β))) / (1 - Real.exp (-(2 * β)))) - 3 =
        1 + 8 * Real.exp (-(2 * β)) / (1 - Real.exp (-(2 * β))) := by
      field_simp [hsub_pos.ne']
      ring
    linarith
  have hsq_final : ‖alBrightSoliton κ α β hβ0 0‖ ^ 2 ≤ (20 / (-κ)) * β := by
    rw [hnorm_sq]
    have h1 : Real.sinh β ^ 2 / (-κ) ≤ (4 * β ^ 2) / (-κ) :=
      div_le_div_of_nonneg_right hsinh_sq hneg.le
    calc (Real.sinh β ^ 2 / (-κ)) * ∑' n : ℤ, f n
      _ ≤ ((4 * β ^ 2) / (-κ)) * (1 + 4 / β) := by
          gcongr
      _ = (4 * β ^ 2 + 16 * β) / (-κ) := by
          field_simp [hβ0.ne', hneg.ne']
          ring
      _ ≤ (4 * β + 16 * β) / (-κ) := by
          have hβsq : β ^ 2 ≤ β := by nlinarith
          gcongr
      _ = (20 / (-κ)) * β := by ring
  calc ‖alBrightSoliton κ α β hβ0 0‖
    _ = Real.sqrt (‖alBrightSoliton κ α β hβ0 0‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((20 / (-κ)) * β) := Real.sqrt_le_sqrt hsq_final
    _ = Real.sqrt (20 / (-κ)) * Real.sqrt β := Real.sqrt_mul (by positivity) β

/-- **DGL–AL closeness witness for moving discrete bright solitons**: for any `κ < 0`, `α : ℝ`,
and horizon `T_f > 0`, taking width `β = ε^2` gives a small-`ε` family of global bright AL
solitons whose DGL evolutions starting from the same initial datum remain `O(ε)`-close in
`ℓ²(ℤ, ℂ)` throughout `[0, T_f]`. -/
theorem brightSoliton_dgl_closeness_witness {κ : ℝ} (hκ : κ < 0) (α : ℝ) {T_f : ℝ}
    (hTf : 0 < T_f) :
    ∃ ε₀ ∈ Ioo (0 : ℝ) 1, ∃ C₁ > (0 : ℝ),
      ∀ {ε₁ ε₂ ε₃ ε : ℝ} (hε : 0 < ε), ε < ε₀ → |ε₁| ≤ ε → |ε₂| ≤ ε → |ε₃| ≤ ε →
        ∃ u : ℝ → ℓ²(ℤ, ℂ),
          IsDGLSolOn ε₁ ε₂ ε₃ κ (alBrightSoliton κ α (ε ^ 2) (sq_pos_of_pos hε) 0) T_f u ∧
            ∀ t ∈ Icc 0 T_f,
              ‖u t - alBrightSoliton κ α (ε ^ 2) (sq_pos_of_pos hε) t‖ ≤ C₁ * ε := by
  have hneg : 0 < -κ := neg_pos.mpr hκ
  let C_ψ : ℝ := Real.sqrt (20 / (-κ))
  have hC_ψ : 0 < C_ψ := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨ε₀, hε₀_mem, C₁, hC₁_pos, hlim⟩ :=
    dgl_al_inviscid_limit_same_init κ hTf hC_ψ
  refine ⟨ε₀, hε₀_mem, C₁, hC₁_pos, fun {ε₁ ε₂ ε₃ ε} hε hε₀ hε₁ hε₂ hε₃ ↦ ?_⟩
  have hβ0 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hε1 : ε ≤ 1 := (hε₀.trans hε₀_mem.2).le
  have hβ1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
  have hnorm : ‖alBrightSoliton κ α (ε ^ 2) hβ0 0‖ ≤ C_ψ * ε := by
    simpa only [C_ψ, Real.sqrt_sq hε.le] using alBrightSoliton_norm_zero_le hκ α hβ0 hβ1
  exact hlim hε hε₀ hε₁ hε₂ hε₃ (alBrightSoliton_isGlobalALSol hκ α hβ0) hnorm

end BrightSoliton

/-! ## 3. Discrete Dark Soliton (`κ > 0`) -/

section DarkSoliton

/-- Background/modulation amplitude `A = tanh β / √κ` of the discrete dark soliton for
defocusing `κ > 0`. -/
def alDarkAmp (κ β : ℝ) : ℝ := Real.tanh β / Real.sqrt κ

theorem alDarkAmp_def (κ β : ℝ) :
    alDarkAmp κ β = Real.tanh β / Real.sqrt κ := by rfl

/-- Exact frequency `ω = 2 - 2 cos α / cosh² β` of the discrete dark soliton. -/
def alDarkOmega (α β : ℝ) : ℝ := 2 - 2 * Real.cos α / (Real.cosh β) ^ 2

theorem alDarkOmega_def (α β : ℝ) :
    alDarkOmega α β = 2 - 2 * Real.cos α / (Real.cosh β) ^ 2 := by rfl

/-- Exact velocity `c = 2 sin α tanh β / β` of the discrete dark soliton. -/
def alDarkSpeed (α β : ℝ) : ℝ := 2 * Real.sin α * Real.tanh β / β

theorem alDarkSpeed_def (α β : ℝ) :
    alDarkSpeed α β = 2 * Real.sin α * Real.tanh β / β := by rfl

/-- Coordinate profile of the discrete dark soliton `\eqref{eq:dark-soliton}` of the
Ablowitz–Ladik lattice on `ℤ`. -/
def alDarkSoliton (κ α β t : ℝ) (n : ℤ) : ℂ :=
  ((alDarkAmp κ β * Real.tanh (β * ((n : ℝ) - alDarkSpeed α β * t)) : ℝ) : ℂ) *
    Complex.exp (I * ((α * (n : ℝ) - alDarkOmega α β * t : ℝ) : ℂ))

theorem alDarkSoliton_def (κ α β t : ℝ) (n : ℤ) :
    alDarkSoliton κ α β t n =
      ((alDarkAmp κ β * Real.tanh (β * ((n : ℝ) - alDarkSpeed α β * t)) : ℝ) : ℂ) *
        Complex.exp (I * ((α * (n : ℝ) - alDarkOmega α β * t : ℝ) : ℂ)) := by rfl

/-- Pointwise Ablowitz–Ladik ODE verification for the discrete dark soliton
`\eqref{eq:dark-soliton}` in the defocusing regime `κ > 0`. -/
theorem alDarkSoliton_hasDerivAt {κ : ℝ} (hκ : 0 < κ) (α : ℝ) {β : ℝ} (hβ : β ≠ 0)
    (t : ℝ) (n : ℤ) :
    HasDerivAt (fun τ ↦ alDarkSoliton κ α β τ n)
      (alPointwiseRhs κ (alDarkSoliton κ α β t) n) t := by
  let A : ℝ := alDarkAmp κ β
  let ω : ℝ := alDarkOmega α β
  let c : ℝ := alDarkSpeed α β
  let u : ℝ → ℝ := fun τ ↦ β * ((n : ℝ) - c * τ)
  let θ : ℝ → ℝ := fun τ ↦ α * (n : ℝ) - ω * τ
  have hβc : β * c = 2 * Real.sin α * Real.tanh β := by
    dsimp only [c, alDarkSpeed]
    field_simp [hβ]
  have hu : HasDerivAt u (-(2 * Real.sin α * Real.tanh β)) t := by
    have hlin : HasDerivAt (fun τ ↦ (n : ℝ) - c * τ) (-c) t :=
      ((hasDerivAt_id' t).const_mul c |>.congr_deriv (mul_one c)).const_sub (n : ℝ)
    have hmul := hlin.const_mul β
    refine hmul.congr_deriv ?_
    calc β * (-c) = -(β * c) := by ring
      _ = -(2 * Real.sin α * Real.tanh β) := by rw [hβc]
  have hθ : HasDerivAt θ (-ω) t :=
    ((hasDerivAt_id' t).const_mul ω |>.congr_deriv (mul_one ω)).const_sub (α * (n : ℝ))
  have htanh : HasDerivAt (fun τ ↦ Real.tanh (u τ))
      ((1 - Real.tanh (u t) ^ 2) * (-(2 * Real.sin α * Real.tanh β))) t := by
    have ht := (Real.hasDerivAt_tanh (u t)).comp t hu
    rwa [← Real.one_sub_tanh_sq (u t)] at ht
  have hamp : HasDerivAt (fun τ ↦ ((A * Real.tanh (u τ) : ℝ) : ℂ))
      ((A * ((1 - Real.tanh (u t) ^ 2) * (-(2 * Real.sin α * Real.tanh β))) : ℝ) : ℂ) t :=
    (htanh.const_mul A).ofReal_comp
  have hexp : HasDerivAt (fun τ ↦ Complex.exp (I * ((θ τ : ℝ) : ℂ)))
      (Complex.exp (I * ((θ t : ℝ) : ℂ)) * (I * ((-ω : ℝ) : ℂ))) t := by
    have harg : HasDerivAt (fun τ ↦ I * ((θ τ : ℝ) : ℂ)) (I * ((-ω : ℝ) : ℂ)) t :=
      hθ.ofReal_comp.const_mul I
    exact (Complex.hasDerivAt_exp (I * ((θ t : ℝ) : ℂ))).comp t harg
  have hprod : HasDerivAt (fun τ ↦ alDarkSoliton κ α β τ n)
      (((A * ((1 - Real.tanh (u t) ^ 2) * (-(2 * Real.sin α * Real.tanh β))) : ℝ) : ℂ) *
        Complex.exp (I * ((θ t : ℝ) : ℂ)) +
        ((A * Real.tanh (u t) : ℝ) : ℂ) *
          (Complex.exp (I * ((θ t : ℝ) : ℂ)) * (I * ((-ω : ℝ) : ℂ)))) t := by
    simpa only [Pi.mul_def, alDarkSoliton_def] using hamp.mul hexp
  refine hprod.congr_deriv ?_
  let ut : ℝ := u t
  let θt : ℝ := θ t
  have hu_p : β * (((n + 1 : ℤ) : ℝ) - c * t) = ut + β := by
    dsimp only [ut, u]; push_cast; ring
  have hu_m : β * (((n - 1 : ℤ) : ℝ) - c * t) = ut - β := by
    dsimp only [ut, u]; push_cast; ring
  have hθ_p : α * ((n + 1 : ℤ) : ℝ) - ω * t = θt + α := by
    dsimp only [θt, θ]; push_cast; ring
  have hθ_m : α * ((n - 1 : ℤ) : ℝ) - ω * t = θt - α := by
    dsimp only [θt, θ]; push_cast; ring
  have hnorm : ‖alDarkSoliton κ α β t n‖ ^ 2 = A ^ 2 * Real.tanh ut ^ 2 := by
    rw [alDarkSoliton_def, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal,
      mul_one, Real.norm_eq_abs, sq_abs]
    change (A * Real.tanh ut) ^ 2 = A ^ 2 * Real.tanh ut ^ 2
    ring
  have hκA : (κ : ℂ) * (A : ℂ) ^ 2 = (Real.tanh β : ℂ) ^ 2 := by
    have hreal : κ * A ^ 2 = Real.tanh β ^ 2 := by
      dsimp only [A, alDarkAmp]
      rw [div_pow, Real.sq_sqrt hκ.le]
      field_simp [hκ.ne']
    exact_mod_cast hreal
  have hsech : (1 : ℂ) / (Real.cosh β : ℂ) ^ 2 = 1 - (Real.tanh β : ℂ) ^ 2 := by
    exact_mod_cast (Real.one_sub_tanh_sq β).symm
  have htp_r : Real.tanh (ut + β) =
      (Real.tanh ut + Real.tanh β) / (1 + Real.tanh ut * Real.tanh β) :=
    Real.tanh_add ut β
  have htm_r : Real.tanh (ut - β) =
      (Real.tanh ut - Real.tanh β) / (1 - Real.tanh ut * Real.tanh β) := by
    rw [sub_eq_add_neg, Real.tanh_add, Real.tanh_neg]
    ring
  have htu_lt : Real.tanh ut ^ 2 < 1 := by
    have h1 := Real.one_sub_tanh_sq ut
    have hp : 0 < 1 / Real.cosh ut ^ 2 := by positivity
    linarith
  have htb_lt : Real.tanh β ^ 2 < 1 := by
    have h1 := Real.one_sub_tanh_sq β
    have hp : 0 < 1 / Real.cosh β ^ 2 := by positivity
    linarith
  have hprod_lt : (Real.tanh ut * Real.tanh β) ^ 2 < 1 := by
    rw [mul_pow]
    nlinarith [sq_nonneg (Real.tanh ut), sq_nonneg (Real.tanh β)]
  have hd1 : (1 + (Real.tanh ut : ℂ) * (Real.tanh β : ℂ)) ≠ 0 := by
    intro h0
    have h0r : 1 + Real.tanh ut * Real.tanh β = 0 := by exact_mod_cast h0
    nlinarith
  have hd2 : (1 - (Real.tanh ut : ℂ) * (Real.tanh β : ℂ)) ≠ 0 := by
    intro h0
    have h0r : 1 - Real.tanh ut * Real.tanh β = 0 := by exact_mod_cast h0
    nlinarith
  have hd_prod : (1 + (Real.tanh ut : ℂ) * (Real.tanh β : ℂ)) *
      (1 - (Real.tanh ut : ℂ) * (Real.tanh β : ℂ)) =
      1 - (Real.tanh ut : ℂ) ^ 2 * (Real.tanh β : ℂ) ^ 2 := by ring
  have hd_ne : 1 - (Real.tanh ut : ℂ) ^ 2 * (Real.tanh β : ℂ) ^ 2 ≠ 0 := by
    rw [← hd_prod]
    exact mul_ne_zero hd1 hd2
  have htp : (Real.tanh (ut + β) : ℂ) =
      ((Real.tanh ut : ℂ) + (Real.tanh β : ℂ)) /
        (1 + (Real.tanh ut : ℂ) * (Real.tanh β : ℂ)) := by exact_mod_cast htp_r
  have htm : (Real.tanh (ut - β) : ℂ) =
      ((Real.tanh ut : ℂ) - (Real.tanh β : ℂ)) /
        (1 - (Real.tanh ut : ℂ) * (Real.tanh β : ℂ)) := by exact_mod_cast htm_r
  have hexp_p : Complex.exp (I * ((θt + α : ℝ) : ℂ)) =
      Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) := by
    rw [show I * ((θt + α : ℝ) : ℂ) = I * (θt : ℂ) + (α : ℂ) * I by
      simp only [Complex.ofReal_add]; ring]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_m : Complex.exp (I * ((θt - α : ℝ) : ℂ)) =
      Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) := by
    rw [show I * ((θt - α : ℝ) : ℂ) = I * (θt : ℂ) + ((-α : ℝ) : ℂ) * I by
      simp only [Complex.ofReal_sub, Complex.ofReal_neg]; ring]
    rw [Complex.exp_add, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  have hsum_tanh :
      ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) * (Real.tanh (ut + β) : ℂ) +
        ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) * (Real.tanh (ut - β) : ℂ) =
        (2 * (Real.cos α : ℂ) * (Real.tanh ut : ℂ) * (1 - (Real.tanh β : ℂ) ^ 2) +
          2 * I * (Real.sin α : ℂ) * (Real.tanh β : ℂ) * (1 - (Real.tanh ut : ℂ) ^ 2)) /
          (1 - (Real.tanh ut : ℂ) ^ 2 * (Real.tanh β : ℂ) ^ 2) := by
    rw [htp, htm]
    field_simp [hd1, hd2, hd_ne]
    ring
  rw [alPointwiseRhs_def, hnorm, alDarkSoliton_def, alDarkSoliton_def, alDarkSoliton_def]
  change _ = I * (((A * Real.tanh (β * (((n + 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n + 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ)) -
      2 * (((A * Real.tanh ut : ℝ) : ℂ) * Complex.exp (I * (θt : ℂ))) +
      ((A * Real.tanh (β * (((n - 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n - 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ))) -
    I * (κ : ℂ) * ((((A * Real.tanh (β * (((n + 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n + 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ)) +
      ((A * Real.tanh (β * (((n - 1 : ℤ) : ℝ) - c * t)) : ℝ) : ℂ) *
      Complex.exp (I * ((α * ((n - 1 : ℤ) : ℝ) - ω * t : ℝ) : ℂ))) *
      ((A ^ 2 * Real.tanh ut ^ 2 : ℝ) : ℂ))
  rw [hu_p, hu_m, hθ_p, hθ_m, hexp_p, hexp_m]
  simp only [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_ofNat]
  let T : ℂ := ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I) * (Real.tanh (ut + β) : ℂ) +
    ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I) * (Real.tanh (ut - β) : ℂ)
  have hrhs :
      I * ((A : ℂ) * (Real.tanh (ut + β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I)) -
          2 * ((A : ℂ) * (Real.tanh ut : ℂ) * Complex.exp (I * (θt : ℂ))) +
          (A : ℂ) * (Real.tanh (ut - β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I))) -
        I * (κ : ℂ) * (((A : ℂ) * (Real.tanh (ut + β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) + (Real.sin α : ℂ) * I)) +
          (A : ℂ) * (Real.tanh (ut - β) : ℂ) *
            (Complex.exp (I * (θt : ℂ)) * ((Real.cos α : ℂ) - (Real.sin α : ℂ) * I))) *
          ((A : ℂ) ^ 2 * (Real.tanh ut : ℂ) ^ 2)) =
      (A : ℂ) * Complex.exp (I * (θt : ℂ)) *
        (I * (T * (1 - (κ : ℂ) * (A : ℂ) ^ 2 * (Real.tanh ut : ℂ) ^ 2) -
          2 * (Real.tanh ut : ℂ))) := by
    dsimp only [T]
    ring
  rw [hrhs, hκA]
  dsimp only [T]
  rw [hsum_tanh]
  have hlhs :
      ((A : ℂ) * ((1 - (Real.tanh ut : ℂ) ^ 2) * -(2 * (Real.sin α : ℂ) * (Real.tanh β : ℂ)))) *
          Complex.exp (I * (θt : ℂ)) +
        (A : ℂ) * (Real.tanh ut : ℂ) * (Complex.exp (I * (θt : ℂ)) * (I * -(ω : ℂ))) =
      (A : ℂ) * Complex.exp (I * (θt : ℂ)) *
        (-2 * (Real.sin α : ℂ) * (Real.tanh β : ℂ) * (1 - (Real.tanh ut : ℂ) ^ 2) -
          I * (ω : ℂ) * (Real.tanh ut : ℂ)) := by
    ring
  rw [hlhs]
  congr 1
  dsimp only [ω, alDarkOmega]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat]
  rw [show (2 : ℂ) * (Real.cos α : ℂ) / (Real.cosh β : ℂ) ^ 2 =
      2 * (Real.cos α : ℂ) * (1 / (Real.cosh β : ℂ) ^ 2) by ring, hsech]
  have hd_ne' : 1 - (Real.tanh β : ℂ) ^ 2 * (Real.tanh ut : ℂ) ^ 2 ≠ 0 := by
    simpa only [mul_comm] using hd_ne
  field_simp [hd_ne, hd_ne']
  ring_nf
  simp only [Complex.I_sq]
  ring

end DarkSoliton

/-! ## 4. Discrete Peregrine Soliton (`κ = -1`) -/

section PeregrineSoliton

/-- Polynomial denominator `D_n(q, t) = 1 + 4 n^2 q^2 + 16 q^4 t^2 (1 + q^2)` of the discrete
Peregrine soliton `\eqref{prw_exact}`. -/
def alPeregrineDenom (q t : ℝ) (n : ℤ) : ℝ :=
  1 + 4 * (n : ℝ) ^ 2 * q ^ 2 + 16 * q ^ 4 * t ^ 2 * (1 + q ^ 2)

theorem alPeregrineDenom_def (q t : ℝ) (n : ℤ) :
    alPeregrineDenom q t n =
      1 + 4 * (n : ℝ) ^ 2 * q ^ 2 + 16 * q ^ 4 * t ^ 2 * (1 + q ^ 2) := by rfl

/-- The denominator `alPeregrineDenom q t n` is strictly positive (in fact `≥ 1`) everywhere. -/
theorem alPeregrineDenom_pos (q t : ℝ) (n : ℤ) : 0 < alPeregrineDenom q t n := by
  dsimp only [alPeregrineDenom]
  positivity

/-- Coordinate profile of the discrete Peregrine soliton `\eqref{prw_exact}` on `ℤ` for
focusing `κ = -1` and background amplitude `q`. -/
def alPeregrineSoliton (q t : ℝ) (n : ℤ) : ℂ :=
  (q : ℂ) *
    (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * (1 + 4 * I * ((q ^ 2 * t : ℝ) : ℂ)) /
      ((alPeregrineDenom q t n : ℝ) : ℂ)) *
    Complex.exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ))

theorem alPeregrineSoliton_def (q t : ℝ) (n : ℤ) :
    alPeregrineSoliton q t n =
      (q : ℂ) *
        (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * (1 + 4 * I * ((q ^ 2 * t : ℝ) : ℂ)) /
          ((alPeregrineDenom q t n : ℝ) : ℂ)) *
        Complex.exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ)) := by rfl

/-- Pointwise Ablowitz–Ladik ODE verification (`κ = -1`) for the discrete Peregrine soliton
`\eqref{prw_exact}` for all `q, t : ℝ` and `n : ℤ`. -/
theorem alPeregrineSoliton_hasDerivAt (q t : ℝ) (n : ℤ) :
    HasDerivAt (fun τ ↦ alPeregrineSoliton q τ n)
      (alPointwiseRhs (-1) (alPeregrineSoliton q t) n) t := by
  let D : ℝ → ℝ := fun τ ↦ alPeregrineDenom q τ n
  have hD : HasDerivAt D (32 * q ^ 4 * t * (1 + q ^ 2)) t := by
    have hsq : HasDerivAt (fun τ : ℝ ↦ τ ^ 2) (2 * t) t := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using hasDerivAt_pow 2 t
    have hmul := ((hsq.const_mul (16 * q ^ 4)).mul_const (1 + q ^ 2)).const_add
      (1 + 4 * (n : ℝ) ^ 2 * q ^ 2)
    have hmul' : HasDerivAt (fun τ ↦ 1 + 4 * (n : ℝ) ^ 2 * q ^ 2 +
        16 * q ^ 4 * τ ^ 2 * (1 + q ^ 2)) (32 * q ^ 4 * t * (1 + q ^ 2)) t := by
      refine hmul.congr_deriv ?_
      ring
    simpa only [D, alPeregrineDenom, mul_assoc] using hmul'
  have hDc : HasDerivAt (fun τ ↦ ((D τ : ℝ) : ℂ)) ((32 * q ^ 4 * t * (1 + q ^ 2) : ℝ) : ℂ) t :=
    hD.ofReal_comp
  let N : ℝ → ℂ := fun τ ↦ 1 + 4 * I * ((q ^ 2 * τ : ℝ) : ℂ)
  have hN : HasDerivAt N (4 * I * ((q ^ 2 : ℝ) : ℂ)) t := by
    have hτ : HasDerivAt (fun τ : ℝ ↦ q ^ 2 * τ) (q ^ 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (q ^ 2)
    have hNc := (hτ.ofReal_comp.const_mul (4 * I)).const_add (1 : ℂ)
    refine hNc.congr_deriv ?_
    ring
  have hDc_ne : ((D t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (alPeregrineDenom_pos q t n).ne'
  have hdiv : HasDerivAt (fun τ ↦ 4 * ((1 + q ^ 2 : ℝ) : ℂ) * N τ / ((D τ : ℝ) : ℂ))
      ((4 * ((1 + q ^ 2 : ℝ) : ℂ) * (4 * I * ((q ^ 2 : ℝ) : ℂ)) * ((D t : ℝ) : ℂ) -
        4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t * ((32 * q ^ 4 * t * (1 + q ^ 2) : ℝ) : ℂ)) /
        ((D t : ℝ) : ℂ) ^ 2) t :=
    (hN.const_mul (4 * ((1 + q ^ 2 : ℝ) : ℂ))).div hDc hDc_ne
  have hF : HasDerivAt (fun τ ↦ (q : ℂ) * (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * N τ /
      ((D τ : ℝ) : ℂ)))
      ((q : ℂ) * -((4 * ((1 + q ^ 2 : ℝ) : ℂ) * (4 * I * ((q ^ 2 : ℝ) : ℂ)) * ((D t : ℝ) : ℂ) -
        4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t * ((32 * q ^ 4 * t * (1 + q ^ 2) : ℝ) : ℂ)) /
        ((D t : ℝ) : ℂ) ^ 2)) t :=
    ((hasDerivAt_const t (1 : ℂ)).sub hdiv).const_mul (q : ℂ) |>.congr_deriv (by ring)
  have hexp : HasDerivAt (fun τ ↦ Complex.exp (I * ((2 * q ^ 2 * τ : ℝ) : ℂ)))
      (Complex.exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ)) * (I * ((2 * q ^ 2 : ℝ) : ℂ))) t := by
    have hlin : HasDerivAt (fun τ : ℝ ↦ 2 * q ^ 2 * τ) (2 * q ^ 2) t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 * q ^ 2)
    have harg := hlin.ofReal_comp.const_mul I
    exact (Complex.hasDerivAt_exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ))).comp t harg
  have hprod : HasDerivAt (fun τ ↦ alPeregrineSoliton q τ n)
      (((q : ℂ) * -((4 * ((1 + q ^ 2 : ℝ) : ℂ) * (4 * I * ((q ^ 2 : ℝ) : ℂ)) * ((D t : ℝ) : ℂ) -
        4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t * ((32 * q ^ 4 * t * (1 + q ^ 2) : ℝ) : ℂ)) /
        ((D t : ℝ) : ℂ) ^ 2)) * Complex.exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ)) +
        (q : ℂ) * (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t / ((D t : ℝ) : ℂ)) *
          (Complex.exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ)) * (I * ((2 * q ^ 2 : ℝ) : ℂ)))) t := by
    simpa only [Pi.mul_def, alPeregrineSoliton_def] using hF.mul hexp
  refine hprod.congr_deriv ?_
  have hDp : ((alPeregrineDenom q t (n + 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (alPeregrineDenom_pos q t (n + 1)).ne'
  have hDm : ((alPeregrineDenom q t (n - 1) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (alPeregrineDenom_pos q t (n - 1)).ne'
  have hnorm : ‖alPeregrineSoliton q t n‖ ^ 2 =
      q ^ 2 * ((1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n) ^ 2 +
        (16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n) ^ 2) := by
    rw [alPeregrineSoliton_def, norm_mul, norm_mul, Complex.norm_real,
      Complex.norm_exp_I_mul_ofReal, mul_one, mul_pow, Real.norm_eq_abs, sq_abs]
    congr 1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have hre : (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * (1 + 4 * I * ((q ^ 2 * t : ℝ) : ℂ)) /
        ((alPeregrineDenom q t n : ℝ) : ℂ)).re =
        1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n := by
      have hsub : (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * (1 + 4 * I * ((q ^ 2 * t : ℝ) : ℂ)) /
          ((alPeregrineDenom q t n : ℝ) : ℂ)) =
          ((1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n : ℝ) : ℂ) +
            ((-16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [hsub, Complex.add_re, Complex.ofReal_re, Complex.mul_I_re, Complex.ofReal_im, neg_zero,
        add_zero]
    have him : (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * (1 + 4 * I * ((q ^ 2 * t : ℝ) : ℂ)) /
        ((alPeregrineDenom q t n : ℝ) : ℂ)).im =
        -(16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n) := by
      have hsub : (1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * (1 + 4 * I * ((q ^ 2 * t : ℝ) : ℂ)) /
          ((alPeregrineDenom q t n : ℝ) : ℂ)) =
          ((1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n : ℝ) : ℂ) +
            ((-16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [hsub, Complex.add_im, Complex.ofReal_im, zero_add, Complex.mul_I_im, Complex.ofReal_re]
      ring
    rw [hre, him]
    ring
  rw [alPointwiseRhs_def, hnorm, alPeregrineSoliton_def, alPeregrineSoliton_def,
    alPeregrineSoliton_def]
  let E : ℂ := Complex.exp (I * ((2 * q ^ 2 * t : ℝ) : ℂ))
  let Fn : ℂ := 1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t / ((D t : ℝ) : ℂ)
  let Fp : ℂ := 1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t / ((alPeregrineDenom q t (n + 1) : ℝ) : ℂ)
  let Fm : ℂ := 1 - 4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t / ((alPeregrineDenom q t (n - 1) : ℝ) : ℂ)
  have hlhs :
      ((q : ℂ) * -((4 * ((1 + q ^ 2 : ℝ) : ℂ) * (4 * I * ((q ^ 2 : ℝ) : ℂ)) * ((D t : ℝ) : ℂ) -
        4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t * ((32 * q ^ 4 * t * (1 + q ^ 2) : ℝ) : ℂ)) /
        ((D t : ℝ) : ℂ) ^ 2)) * E +
        (q : ℂ) * Fn * (E * (I * ((2 * q ^ 2 : ℝ) : ℂ))) =
      ((q : ℂ) * E) *
        (-((4 * ((1 + q ^ 2 : ℝ) : ℂ) * (4 * I * ((q ^ 2 : ℝ) : ℂ)) * ((D t : ℝ) : ℂ) -
          4 * ((1 + q ^ 2 : ℝ) : ℂ) * N t * ((32 * q ^ 4 * t * (1 + q ^ 2) : ℝ) : ℂ)) /
          ((D t : ℝ) : ℂ) ^ 2) + Fn * (I * ((2 * q ^ 2 : ℝ) : ℂ))) := by
    ring
  have hrhs :
      I * ((q : ℂ) * Fp * E - 2 * ((q : ℂ) * Fn * E) + (q : ℂ) * Fm * E) -
        I * ((-1 : ℝ) : ℂ) * (((q : ℂ) * Fp * E + (q : ℂ) * Fm * E) *
          ((q ^ 2 * ((1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n) ^ 2 +
            (16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n) ^ 2) : ℝ) : ℂ)) =
      ((q : ℂ) * E) *
        (I * (Fp - 2 * Fn + Fm) + I * (Fp + Fm) *
          ((q ^ 2 * ((1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n) ^ 2 +
            (16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n) ^ 2) : ℝ) : ℂ)) := by
    simp only [Complex.ofReal_neg, Complex.ofReal_one]
    ring
  change _ =
    I * ((q : ℂ) * Fp * E - 2 * ((q : ℂ) * Fn * E) + (q : ℂ) * Fm * E) -
      I * ((-1 : ℝ) : ℂ) * (((q : ℂ) * Fp * E + (q : ℂ) * Fm * E) *
        ((q ^ 2 * ((1 - 4 * (1 + q ^ 2) / alPeregrineDenom q t n) ^ 2 +
          (16 * (1 + q ^ 2) * q ^ 2 * t / alPeregrineDenom q t n) ^ 2) : ℝ) : ℂ))
  rw [hlhs, hrhs]
  congr 1
  dsimp only [D, N, Fn, Fp, Fm] at *
  simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  field_simp [hDc_ne, hDp, hDm]
  dsimp only [alPeregrineDenom]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

end PeregrineSoliton

end

end Papers.arxiv_2303_02383
