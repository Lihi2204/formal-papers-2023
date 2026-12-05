module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. R. Yusupov, M. Ehrhardt, Kh. Sh.
   Matyokubov, D. U. Matrasulov, "Driven transparent quantum graphs", arXiv:2312.01448 (v1),
   https://arxiv.org/abs/2312.01448v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HarmonicOscillator
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2312_01448.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerSpecial
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# 1D Stationary Transparent Boundary Conditions and Confined Harmonic Oscillator

Formalization of Section 2 and Section 2.1 of `arXiv:2312.01448v1` ("Transparent boundary
conditions for the stationary Schrödinger equation on a line" and "Example: Confined quantum
harmonic oscillator") under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_01448.timeHarmonicWave`,
  `Papers.arxiv_2312_01448.timeHarmonicWave_solves_tdse_iff`,
  `Papers.arxiv_2312_01448.eq2_printed_sign_erratum`: gauge transformation `u(t, x) = φ(x)
  exp(-i E t)` and sign erratum in Eq. `(eq::2)`.
* `Papers.arxiv_2312_01448.SatisfiesSecondOrderTBC1D`,
  `Papers.arxiv_2312_01448.SatisfiesFourthOrderTBC1D`,
  `Papers.arxiv_2312_01448.outgoingWave_satisfies_tbc_const`,
  `Papers.arxiv_2312_01448.tbc1d1_not_exact_harmonicOscillator`: 2nd- and 4th-order stationary
  TBCs on `[x_l, x_r]`, constant-potential exactness, and harmonic-oscillator non-exactness.
* `Papers.arxiv_2312_01448.hoEvenMode`, `Papers.arxiv_2312_01448.hoOddMode`,
  `Papers.arxiv_2312_01448.hoGeneralSol`, `Papers.arxiv_2312_01448.hoGeneralSol_solves_ode`,
  `Papers.arxiv_2312_01448.hoEvenMode_tendsto_zero_atTop`,
  `Papers.arxiv_2312_01448.hoEvenMode_tendsto_zero_atBot`,
  `Papers.arxiv_2312_01448.hoOddMode_tendsto_zero_atTop`,
  `Papers.arxiv_2312_01448.hoOddMode_tendsto_zero_atBot`,
  `Papers.arxiv_2312_01448.harmonicOscillatorEigenfun_solves_half_ode`: Kummer modes, ODE
  verification, Gaussian tail decay at `E_n = ω (n + 1/2)`, and `Real.harmonicOscillatorEigenfun`
  bridge.
* `Papers.arxiv_2312_01448.hoTBCMatrix`,
  `Papers.arxiv_2312_01448.hoTBCMatrix_mulVec_eq_zero_iff`,
  `Papers.arxiv_2312_01448.det_hoTBCMatrix_eq_zero_iff`,
  `Papers.arxiv_2312_01448.paper_h11_typo_witness`: exact `2 × 2` TBC matrix, secular
  determinant equivalence, and erratum witness on the printed `h_{11}` entry.

## Source correspondence

* `main.tex` (`arXiv:2312.01448v1`, lines 95–237).

## Formalization Notes

* Eq. `(eq::2)` prints `+ V u` instead of `- V u` (`eq2_printed_sign_erratum`).
* Displayed `h_{11..22}` formulas omit `2 ω x_{l,r}` and `2` inside `√`
  (`paper_h11_typo_witness`).
-/

public section

namespace Papers.arxiv_2312_01448

open Filter Matrix
open scoped Topology

/-! ### 1. 1D Gauge Transform and Time-Dependent Schrödinger Equation -/

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private lemma hasDerivAt_quad (c : ℂ) (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ c * (y : ℂ) ^ 2) (2 * c * (x : ℂ)) x := by
  have h := ((hasDerivAt_ofReal x).pow 2).const_mul c
  refine h.congr_deriv ?_
  simp only [Nat.cast_ofNat, mul_one]; ring

/-- Time-harmonic ansatz `u(t, x) = φ(x) exp(-i E t)` (`eq::th`). -/
noncomputable def timeHarmonicWave (φ : ℝ → ℂ) (E t x : ℝ) : ℂ :=
  φ x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ))

/-- Definitional unfolding of `timeHarmonicWave`. -/
theorem timeHarmonicWave_def (φ : ℝ → ℂ) (E t x : ℝ) :
    timeHarmonicWave φ E t x = φ x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) :=
  timeHarmonicWave.eq_1 φ E t x

@[simp]
theorem timeHarmonicWave_apply (φ : ℝ → ℂ) (E t x : ℝ) :
    timeHarmonicWave φ E t x = φ x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) :=
  timeHarmonicWave_def φ E t x

private lemma deriv_timeHarmonicWave_t (φ : ℝ → ℂ) (E t x : ℝ) :
    deriv (fun s ↦ timeHarmonicWave φ E s x) t =
      (-Complex.I * (E : ℂ)) * timeHarmonicWave φ E t x := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -Complex.I * (E : ℂ) * (s : ℂ))
      (-Complex.I * (E : ℂ)) t := by
    simpa [mul_one] using (hasDerivAt_ofReal t).const_mul (-Complex.I * (E : ℂ))
  have hf : HasDerivAt (fun s ↦ timeHarmonicWave φ E s x)
      (φ x * (Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) * (-Complex.I * (E : ℂ)))) t := by
    simpa [timeHarmonicWave_def] using hlin.cexp.const_mul (φ x)
  rw [hf.deriv, timeHarmonicWave_def]; ring

private lemma deriv_deriv_timeHarmonicWave_x {φ : ℝ → ℂ} (E t x : ℝ) :
    deriv (deriv (fun y ↦ timeHarmonicWave φ E t y)) x =
      deriv (deriv φ) x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) := by
  have hd1 : deriv (fun y ↦ timeHarmonicWave φ E t y) =
      fun y ↦ deriv φ y * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) := by
    simp only [timeHarmonicWave_def]
    exact deriv_mul_const_field' _
  rw [hd1, deriv_mul_const_field]

/-- Gauge-transform equivalence (`eq::1`, `eq::th`): for `C²` spatial profiles `φ`,
`u(t, x) = φ(x) exp(-i E t)` solves `i ∂_t u + ∂_x^2 u - V u = 0` iff
`SolvesSchrodinger1D V E φ`. -/
theorem timeHarmonicWave_solves_tdse_iff {V : ℝ → ℝ} {E : ℝ} {φ : ℝ → ℂ}
    (hφ : ContDiff ℝ 2 φ) :
    (∀ t x : ℝ,
      Complex.I * deriv (fun s ↦ timeHarmonicWave φ E s x) t +
          deriv (deriv (fun y ↦ timeHarmonicWave φ E t y)) x -
          (V x : ℂ) * timeHarmonicWave φ E t x = 0) ↔
      SolvesSchrodinger1D V E φ := by
  rw [solvesSchrodinger1D_iff]
  refine ⟨fun h ↦ ⟨hφ, fun x ↦ ?_⟩, fun ⟨_, hode⟩ t x ↦ ?_⟩
  · have ht := h 0 x
    rw [deriv_timeHarmonicWave_t, deriv_deriv_timeHarmonicWave_x] at ht
    simp only [timeHarmonicWave_def, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at ht
    have hI : Complex.I * (-Complex.I * (E : ℂ) * φ x) = (E : ℂ) * φ x := by
      calc Complex.I * (-Complex.I * (E : ℂ) * φ x)
          = -(Complex.I * Complex.I) * ((E : ℂ) * φ x) := by ring
        _ = (E : ℂ) * φ x := by rw [Complex.I_mul_I]; ring
    rw [hI] at ht
    linear_combination -ht
  · rw [deriv_timeHarmonicWave_t, deriv_deriv_timeHarmonicWave_x, timeHarmonicWave_def]
    have hI : Complex.I * ((-Complex.I * (E : ℂ)) *
          (φ x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)))) =
        (E : ℂ) * φ x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) := by
      calc _ = -(Complex.I * Complex.I) *
            ((E : ℂ) * φ x * Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ))) := by ring
        _ = _ := by rw [Complex.I_mul_I]; ring
    rw [hI]
    linear_combination -(Complex.exp (-Complex.I * (E : ℂ) * (t : ℂ)) * hode x)

/-- Erratum witness for Eq. `(eq::2)`: for `V ≡ 1`, `E = 1`, `φ ≡ 1`, `φ` solves
`SolvesSchrodinger1D V E φ`, yet the printed `+ V u` equation gives `2 exp(-i t) ≠ 0`. -/
theorem eq2_printed_sign_erratum :
    SolvesSchrodinger1D (fun _ ↦ 1) 1 (fun _ ↦ 1) ∧
      ∀ t x : ℝ,
        Complex.I * deriv (fun s ↦ timeHarmonicWave (fun _ ↦ 1) 1 s x) t +
            deriv (deriv (fun y ↦ timeHarmonicWave (fun _ ↦ 1) 1 t y)) x +
            ((1 : ℝ) : ℂ) * timeHarmonicWave (fun _ ↦ 1) 1 t x =
          2 * Complex.exp (-Complex.I * (t : ℂ)) ∧
          Complex.I * deriv (fun s ↦ timeHarmonicWave (fun _ ↦ 1) 1 s x) t +
              deriv (deriv (fun y ↦ timeHarmonicWave (fun _ ↦ 1) 1 t y)) x +
              ((1 : ℝ) : ℂ) * timeHarmonicWave (fun _ ↦ 1) 1 t x ≠ 0 := by
  rw [solvesSchrodinger1D_iff]
  refine ⟨⟨contDiff_const, fun x ↦ by simp⟩, fun t x ↦ ?_⟩
  rw [deriv_timeHarmonicWave_t, deriv_deriv_timeHarmonicWave_x]
  simp only [timeHarmonicWave_def, Complex.ofReal_one, mul_one, one_mul, deriv_const', zero_mul,
    add_zero]
  have hval :
      Complex.I * (-Complex.I * Complex.exp (-Complex.I * (t : ℂ))) +
          Complex.exp (-Complex.I * (t : ℂ)) =
        2 * Complex.exp (-Complex.I * (t : ℂ)) := by
    calc _ = (-(Complex.I * Complex.I) + 1) * Complex.exp (-Complex.I * (t : ℂ)) := by ring
      _ = 2 * Complex.exp (-Complex.I * (t : ℂ)) := by rw [Complex.I_mul_I]; norm_num
  refine ⟨hval, ?_⟩
  rw [hval]
  exact mul_ne_zero two_ne_zero (Complex.exp_ne_zero _)

/-! ### 2. Stationary 1D Transparent Boundary Conditions (`tbc1d1`, `tbc1d2`) -/

/-- Second-order stationary transparent boundary condition (`tbc1d1`) on `[x_l, x_r]`. -/
def SatisfiesSecondOrderTBC1D (V : ℝ → ℝ) (E x_l x_r : ℝ) (φ : ℝ → ℂ) : Prop :=
  -deriv φ x_l = secondOrderTBCCoeff E (V x_l) * φ x_l ∧
    deriv φ x_r = secondOrderTBCCoeff E (V x_r) * φ x_r

/-- Definitional unfolding of `SatisfiesSecondOrderTBC1D`. -/
theorem satisfiesSecondOrderTBC1D_def (V : ℝ → ℝ) (E x_l x_r : ℝ) (φ : ℝ → ℂ) :
    SatisfiesSecondOrderTBC1D V E x_l x_r φ =
      (-deriv φ x_l = secondOrderTBCCoeff E (V x_l) * φ x_l ∧
        deriv φ x_r = secondOrderTBCCoeff E (V x_r) * φ x_r) :=
  SatisfiesSecondOrderTBC1D.eq_1 V E x_l x_r φ

@[simp]
theorem satisfiesSecondOrderTBC1D_iff {V : ℝ → ℝ} {E x_l x_r : ℝ} {φ : ℝ → ℂ} :
    SatisfiesSecondOrderTBC1D V E x_l x_r φ ↔
      -deriv φ x_l = secondOrderTBCCoeff E (V x_l) * φ x_l ∧
        deriv φ x_r = secondOrderTBCCoeff E (V x_r) * φ x_r := by
  rw [satisfiesSecondOrderTBC1D_def]

/-- Fourth-order stationary transparent boundary condition (`tbc1d2`) on `[x_l, x_r]`. -/
def SatisfiesFourthOrderTBC1D (V : ℝ → ℝ) (E x_l x_r : ℝ) (φ : ℝ → ℂ) : Prop :=
  -deriv φ x_l = fourthOrderTBCCoeff E (V x_l) (-deriv V x_l) * φ x_l ∧
    deriv φ x_r = fourthOrderTBCCoeff E (V x_r) (deriv V x_r) * φ x_r

/-- Definitional unfolding of `SatisfiesFourthOrderTBC1D`. -/
theorem satisfiesFourthOrderTBC1D_def (V : ℝ → ℝ) (E x_l x_r : ℝ) (φ : ℝ → ℂ) :
    SatisfiesFourthOrderTBC1D V E x_l x_r φ =
      (-deriv φ x_l = fourthOrderTBCCoeff E (V x_l) (-deriv V x_l) * φ x_l ∧
        deriv φ x_r = fourthOrderTBCCoeff E (V x_r) (deriv V x_r) * φ x_r) :=
  SatisfiesFourthOrderTBC1D.eq_1 V E x_l x_r φ

@[simp]
theorem satisfiesFourthOrderTBC1D_iff {V : ℝ → ℝ} {E x_l x_r : ℝ} {φ : ℝ → ℂ} :
    SatisfiesFourthOrderTBC1D V E x_l x_r φ ↔
      -deriv φ x_l = fourthOrderTBCCoeff E (V x_l) (-deriv V x_l) * φ x_l ∧
        deriv φ x_r = fourthOrderTBCCoeff E (V x_r) (deriv V x_r) * φ x_r := by
  rw [satisfiesFourthOrderTBC1D_def]

private lemma deriv_const_mul_exp_mul (c a : ℂ) (x : ℝ) :
    deriv (fun y : ℝ ↦ c * Complex.exp (a * (y : ℂ))) x =
      a * (c * Complex.exp (a * (x : ℂ))) := by
  have hlin : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ)) a x := by
    simpa [mul_one] using (hasDerivAt_ofReal x).const_mul a
  have hexp := (hlin.cexp.const_mul c).deriv
  rw [hexp]; ring

/-- For constant `V ≡ V₀` with `V₀ < E`, `c exp(i √(E - V₀) x)` at `x_r` and
`c exp(-i √(E - V₀) x)` at `x_l` solve `SolvesSchrodinger1D` and satisfy `tbc1d1` and `tbc1d2`. -/
theorem outgoingWave_satisfies_tbc_const {V₀ E : ℝ} (hV : V₀ < E) (c : ℂ) (x_l x_r : ℝ) :
    let k : ℂ := (Real.sqrt (E - V₀) : ℂ)
    let φ_r : ℝ → ℂ := fun x ↦ c * Complex.exp (Complex.I * k * (x : ℂ))
    let φ_l : ℝ → ℂ := fun x ↦ c * Complex.exp (-Complex.I * k * (x : ℂ))
    SolvesSchrodinger1D (fun _ ↦ V₀) E φ_r ∧
      SolvesSchrodinger1D (fun _ ↦ V₀) E φ_l ∧
      deriv φ_r x_r = secondOrderTBCCoeff E V₀ * φ_r x_r ∧
      deriv φ_r x_r = fourthOrderTBCCoeff E V₀ (deriv (fun _ : ℝ ↦ V₀) x_r) * φ_r x_r ∧
      -deriv φ_l x_l = secondOrderTBCCoeff E V₀ * φ_l x_l ∧
      -deriv φ_l x_l =
        fourthOrderTBCCoeff E V₀ (-deriv (fun _ : ℝ ↦ V₀) x_l) * φ_l x_l := by
  intro k φ_r φ_l
  have hk_sq : k ^ 2 = (E : ℂ) - (V₀ : ℂ) := by
    dsimp [k]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (sub_pos.mpr hV).le, Complex.ofReal_sub]
  have hr_smooth : ContDiff ℝ 2 φ_r :=
    contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hl_smooth : ContDiff ℝ 2 φ_l :=
    contDiff_const.mul ((Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  have hdr : ∀ x, deriv φ_r x = (Complex.I * k) * φ_r x :=
    deriv_const_mul_exp_mul c (Complex.I * k)
  have hdl : ∀ x, deriv φ_l x = (-Complex.I * k) * φ_l x :=
    deriv_const_mul_exp_mul c (-Complex.I * k)
  have hd2r : ∀ x, deriv (deriv φ_r) x = (Complex.I * k) ^ 2 * φ_r x := fun x ↦ by
    rw [funext hdr, deriv_const_mul_field']; dsimp only; rw [hdr]; ring
  have hd2l : ∀ x, deriv (deriv φ_l) x = (-Complex.I * k) ^ 2 * φ_l x := fun x ↦ by
    rw [funext hdl, deriv_const_mul_field']; dsimp only; rw [hdl]; ring
  have hcoeff : secondOrderTBCCoeff E V₀ = Complex.I * k := by
    rw [secondOrderTBCCoeff_def, tbcSqrt_of_nonneg (sub_pos.mpr hV).le]
  have hcoeff4 : fourthOrderTBCCoeff E V₀ 0 = Complex.I * k := by
    rw [fourthOrderTBCCoeff_def, tbcSqrt_of_nonneg (sub_pos.mpr hV).le]; dsimp [k]; simp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [solvesSchrodinger1D_iff]
    refine ⟨hr_smooth, fun x ↦ ?_⟩
    rw [hd2r, mul_pow, Complex.I_sq, hk_sq]; ring
  · rw [solvesSchrodinger1D_iff]
    refine ⟨hl_smooth, fun x ↦ ?_⟩
    rw [hd2l, mul_pow, neg_sq, Complex.I_sq, hk_sq]; ring
  · rw [hdr, hcoeff]
  · simp only [deriv_const', hcoeff4, hdr]
  · rw [hdl, hcoeff]; ring
  · simp only [deriv_const', neg_zero, hcoeff4, hdl]; ring

/-- Non-exactness of `tbc1d1` for the harmonic oscillator ground state (`ω = 1`, `E = 1 / 2`,
`x_r = 5`): `φ(x) = exp(-x^2 / 2)` solves `-(1/2) φ'' + (1/2) x^2 φ = (1/2) φ`, yet
`deriv φ 5 = -5 exp(-25 / 2)` differs from both `secondOrderTBCCoeff (1/2) (25/2) * φ 5` and
`secondOrderTBCCoeff (2 * (1/2)) 25 * φ 5`. -/
theorem tbc1d1_not_exact_harmonicOscillator :
    let φ : ℝ → ℂ := fun x ↦ Complex.exp (-(x : ℂ) ^ 2 / 2)
    ContDiff ℝ 2 φ ∧
      (∀ x : ℝ, -(1 / 2 : ℂ) * deriv (deriv φ) x + (1 / 2 : ℂ) * (x : ℂ) ^ 2 * φ x =
        (1 / 2 : ℂ) * φ x) ∧
      deriv φ 5 = -5 * Complex.exp (-25 / 2) ∧
      deriv φ 5 ≠ secondOrderTBCCoeff (1 / 2) (25 / 2) * φ 5 ∧
      deriv φ 5 ≠ secondOrderTBCCoeff (2 * (1 / 2)) 25 * φ 5 := by
  intro φ
  have hsmooth : ContDiff ℝ 2 φ :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (((Complex.ofRealCLM.contDiff.pow 2).neg).div_const 2)
  have hd1 : ∀ x : ℝ, deriv φ x = -(x : ℂ) * φ x := fun x ↦ by
    have hpow : HasDerivAt (fun y : ℝ ↦ -(y : ℂ) ^ 2 / 2) (-(x : ℂ)) x := by
      have h := (((hasDerivAt_ofReal x).pow 2).neg).div_const (2 : ℂ)
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, mul_one]; ring
    simpa [φ] using hpow.cexp.deriv.trans (by ring)
  have hd2 : ∀ x : ℝ, deriv (deriv φ) x = ((x : ℂ) ^ 2 - 1) * φ x := fun x ↦ by
    have hdx : HasDerivAt (fun y : ℝ ↦ -(y : ℂ)) (-1 : ℂ) x := (hasDerivAt_ofReal x).neg
    have hdφ : HasDerivAt φ (-(x : ℂ) * φ x) x :=
      hd1 x ▸ (hsmooth.differentiable (by decide) x).hasDerivAt
    rw [funext hd1, (hdx.fun_mul hdφ).deriv]; ring
  have hd5 : deriv φ 5 = -5 * Complex.exp (-25 / 2) := by rw [hd1]; dsimp [φ]; norm_num
  have hne : ∀ m : ℝ, 0 ≤ m → m ≠ 25 →
      -5 * Complex.exp (-25 / 2) ≠ Complex.I * (Complex.I * (Real.sqrt m : ℂ)) * φ 5 := by
    intro m hm h25 heq
    dsimp [φ] at heq
    have hmul : (-5 : ℂ) * Complex.exp (-25 / 2) =
        -(Real.sqrt m : ℂ) * Complex.exp (-25 / 2) := by
      calc (-5 : ℂ) * Complex.exp (-25 / 2)
          = Complex.I * (Complex.I * (Real.sqrt m : ℂ)) * Complex.exp (-(5 : ℂ) ^ 2 / 2) := heq
        _ = -(Real.sqrt m : ℂ) * Complex.exp (-25 / 2) := by
            rw [← mul_assoc, Complex.I_mul_I]; norm_num
    have hcoeff : (-5 : ℂ) = -(Real.sqrt m : ℂ) :=
      mul_right_cancel₀ (Complex.exp_ne_zero _) hmul
    have hre := congrArg Complex.re hcoeff
    simp only [Complex.neg_re, Complex.ofReal_re] at hre
    have hre5 : (5 : ℝ) = Real.sqrt m := by
      have : (5 : ℂ).re = 5 := by norm_num
      linarith
    have hsq : (5 : ℝ) ^ 2 = (Real.sqrt m) ^ 2 := by rw [hre5]
    rw [Real.sq_sqrt hm] at hsq
    exact h25 (by linarith)
  refine ⟨hsmooth, fun x ↦ by rw [hd2]; ring, hd5, ?_, ?_⟩
  · rw [hd5, secondOrderTBCCoeff_def, show (1 / 2 : ℝ) - 25 / 2 = -12 by norm_num,
      tbcSqrt_of_neg (by norm_num), neg_neg]
    exact hne 12 (by norm_num) (by norm_num)
  · rw [hd5, secondOrderTBCCoeff_def, show 2 * (1 / 2 : ℝ) - 25 = -24 by norm_num,
      tbcSqrt_of_neg (by norm_num), neg_neg]
    exact hne 24 (by norm_num) (by norm_num)

/-! ### 3. Harmonic Oscillator Kummer Solutions and Hermite Eigenfunctions (`eq:SE_stat`) -/

/-- Even Kummer fundamental mode `exp(-ω x^2 / 2) M(1/4 - E/(2ω); 1/2; ω x^2)`. -/
noncomputable def hoEvenMode (ω : ℝ) (E : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) *
    Complex.kummerM (1 / 4 - E / (2 * ω)) (1 / 2) ((ω : ℂ) * (x : ℂ) ^ 2)

/-- Definitional unfolding of `hoEvenMode`. -/
theorem hoEvenMode_def (ω : ℝ) (E : ℂ) (x : ℝ) :
    hoEvenMode ω E x =
      Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) *
        Complex.kummerM (1 / 4 - E / (2 * ω)) (1 / 2) ((ω : ℂ) * (x : ℂ) ^ 2) :=
  hoEvenMode.eq_1 ω E x

@[simp]
theorem hoEvenMode_apply (ω : ℝ) (E : ℂ) (x : ℝ) :
    hoEvenMode ω E x =
      Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) *
        Complex.kummerM (1 / 4 - E / (2 * ω)) (1 / 2) ((ω : ℂ) * (x : ℂ) ^ 2) :=
  hoEvenMode_def ω E x

/-- Parity of `hoEvenMode`: `hoEvenMode ω E (-x) = hoEvenMode ω E x`. -/
theorem hoEvenMode_neg (ω : ℝ) (E : ℂ) (x : ℝ) :
    hoEvenMode ω E (-x) = hoEvenMode ω E x := by simp

/-- Odd Kummer fundamental mode `exp(-ω x^2 / 2) √ω x M(3/4 - E/(2ω); 3/2; ω x^2)`. -/
noncomputable def hoOddMode (ω : ℝ) (E : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (Real.sqrt ω : ℂ) * (x : ℂ) *
    Complex.kummerM (3 / 4 - E / (2 * ω)) (3 / 2) ((ω : ℂ) * (x : ℂ) ^ 2)

/-- Definitional unfolding of `hoOddMode`. -/
theorem hoOddMode_def (ω : ℝ) (E : ℂ) (x : ℝ) :
    hoOddMode ω E x =
      Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (Real.sqrt ω : ℂ) * (x : ℂ) *
        Complex.kummerM (3 / 4 - E / (2 * ω)) (3 / 2) ((ω : ℂ) * (x : ℂ) ^ 2) :=
  hoOddMode.eq_1 ω E x

@[simp]
theorem hoOddMode_apply (ω : ℝ) (E : ℂ) (x : ℝ) :
    hoOddMode ω E x =
      Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (Real.sqrt ω : ℂ) * (x : ℂ) *
        Complex.kummerM (3 / 4 - E / (2 * ω)) (3 / 2) ((ω : ℂ) * (x : ℂ) ^ 2) :=
  hoOddMode_def ω E x

/-- Parity of `hoOddMode`: `hoOddMode ω E (-x) = -hoOddMode ω E x`. -/
theorem hoOddMode_neg (ω : ℝ) (E : ℂ) (x : ℝ) :
    hoOddMode ω E (-x) = -hoOddMode ω E x := by simp

/-- General Kummer solution `A hoEvenMode ω E x + B hoOddMode ω E x` of Eq. `eq:SE_stat`. -/
noncomputable def hoGeneralSol (ω : ℝ) (E A B : ℂ) (x : ℝ) : ℂ :=
  A * hoEvenMode ω E x + B * hoOddMode ω E x

/-- Definitional unfolding of `hoGeneralSol`. -/
theorem hoGeneralSol_def (ω : ℝ) (E A B : ℂ) (x : ℝ) :
    hoGeneralSol ω E A B x = A * hoEvenMode ω E x + B * hoOddMode ω E x :=
  hoGeneralSol.eq_1 ω E A B x

@[simp]
theorem hoGeneralSol_apply (ω : ℝ) (E A B : ℂ) (x : ℝ) :
    hoGeneralSol ω E A B x = A * hoEvenMode ω E x + B * hoOddMode ω E x :=
  hoGeneralSol_def ω E A B x

private lemma add_nat_ne_zero_of_re_pos {b : ℂ} (hb : 0 < b.re) (n : ℕ) :
    b + (n : ℂ) ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma half_add_nat_ne_zero (n : ℕ) : (1 / 2 : ℂ) + (n : ℂ) ≠ 0 :=
  add_nat_ne_zero_of_re_pos (by norm_num) n

private lemma three_halves_add_nat_ne_zero (n : ℕ) : (3 / 2 : ℂ) + (n : ℂ) ≠ 0 :=
  add_nat_ne_zero_of_re_pos (by norm_num) n

/-- Smoothness (`C^∞`) of `hoEvenMode`. -/
theorem contDiff_hoEvenMode (ω : ℝ) (E : ℂ) : ContDiff ℝ ⊤ (hoEvenMode ω E) := by
  rw [show hoEvenMode ω E = _ from funext (hoEvenMode_def ω E)]
  refine ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).div_const 2)).mul ?_
  exact ((Complex.analyticOnNhd_kummerM _ half_add_nat_ne_zero).contDiff.restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))

/-- Smoothness (`C^∞`) of `hoOddMode`. -/
theorem contDiff_hoOddMode (ω : ℝ) (E : ℂ) : ContDiff ℝ ⊤ (hoOddMode ω E) := by
  rw [show hoOddMode ω E = _ from funext (hoOddMode_def ω E)]
  have hexp : ContDiff ℝ ⊤ (fun x : ℝ ↦ Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2)) :=
    (Complex.contDiff_exp (𝕜 := ℝ)).comp
      ((contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2)).div_const 2)
  refine ((hexp.mul contDiff_const).mul Complex.ofRealCLM.contDiff).mul ?_
  exact ((Complex.analyticOnNhd_kummerM _
    three_halves_add_nat_ne_zero).contDiff.restrict_scalars ℝ).comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.pow 2))

/-- Smoothness (`C^∞`) of `hoGeneralSol`. -/
theorem contDiff_hoGeneralSol (ω : ℝ) (E A B : ℂ) :
    ContDiff ℝ ⊤ (hoGeneralSol ω E A B) := by
  rw [show hoGeneralSol ω E A B = _ from funext (hoGeneralSol_def ω E A B)]
  exact (contDiff_const.mul (contDiff_hoEvenMode ω E)).add
    (contDiff_const.mul (contDiff_hoOddMode ω E))

private lemma hasDerivAt_exp_neg_half_quad (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.exp (-(ω : ℂ) * (y : ℂ) ^ 2 / 2))
      (-(ω : ℂ) * (x : ℂ) * Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2)) x := by
  have hpow : HasDerivAt (fun y : ℝ ↦ -(ω : ℂ) * (y : ℂ) ^ 2 / 2) (-(ω : ℂ) * (x : ℂ)) x := by
    have h := (((hasDerivAt_ofReal x).pow 2).const_mul (-(ω : ℂ))).div_const 2
    refine h.congr_deriv ?_
    simp only [Nat.cast_ofNat, mul_one]; ring
  exact hpow.cexp.congr_deriv (by ring)

private lemma hasDerivAt_kummerM_quad (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0) (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Complex.kummerM a b ((ω : ℂ) * (y : ℂ) ^ 2))
      (2 * (ω : ℂ) * (x : ℂ) * deriv (Complex.kummerM a b) ((ω : ℂ) * (x : ℂ) ^ 2)) x := by
  have hk := (Complex.hasDerivAt_kummerM a hb ((ω : ℂ) * (x : ℂ) ^ 2)).scomp x
    (hasDerivAt_quad (ω : ℂ) x)
  rw [Complex.deriv_kummerM a hb ((ω : ℂ) * (x : ℂ) ^ 2)]
  simpa [Function.comp_def, smul_eq_mul] using hk

private lemma hasDerivAt_deriv_kummerM_quad (a : ℂ) {b : ℂ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (ω x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ deriv (Complex.kummerM a b) ((ω : ℂ) * (y : ℂ) ^ 2))
      (2 * (ω : ℂ) * (x : ℂ) *
        deriv (deriv (Complex.kummerM a b)) ((ω : ℂ) * (x : ℂ) ^ 2)) x := by
  have hb1 : ∀ n : ℕ, b + 1 + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hb (n + 1)
  have hdiff : DifferentiableAt ℂ (deriv (Complex.kummerM a b)) ((ω : ℂ) * (x : ℂ) ^ 2) := by
    rw [funext (Complex.deriv_kummerM a hb)]
    exact ((Complex.analyticOnNhd_kummerM (a + 1) hb1 _
      (Set.mem_univ _)).differentiableAt).const_mul (a / b)
  simpa [Function.comp_def, smul_eq_mul] using
    hdiff.hasDerivAt.scomp x (hasDerivAt_quad (ω : ℂ) x)

/-- First derivative of `hoEvenMode` in closed Kummer form. -/
theorem deriv_hoEvenMode {ω : ℝ} (hω : ω ≠ 0) (E : ℂ) (x : ℝ) :
    deriv (hoEvenMode ω E) x =
      Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) *
        (-(ω : ℂ) * (x : ℂ) *
            Complex.kummerM (1 / 4 - E / (2 * ω)) (1 / 2) ((ω : ℂ) * (x : ℂ) ^ 2) +
          2 * (ω : ℂ) * (x : ℂ) * (1 / 2 - E / ω) *
            Complex.kummerM (5 / 4 - E / (2 * ω)) (3 / 2) ((ω : ℂ) * (x : ℂ) ^ 2)) := by
  have hd := (hasDerivAt_exp_neg_half_quad ω x).fun_mul
    (hasDerivAt_kummerM_quad (1 / 4 - E / (2 * ω)) half_add_nat_ne_zero ω x)
  rw [Complex.deriv_kummerM _ half_add_nat_ne_zero] at hd
  rw [show hoEvenMode ω E = _ from funext (hoEvenMode_def ω E), hd.deriv]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have ha : (1 / 4 - E / (2 * (ω : ℂ))) / (1 / 2 : ℂ) = 1 / 2 - E / ω := by
    field_simp [hωc]; ring
  rw [ha, show (1 / 4 - E / (2 * (ω : ℂ))) + 1 = 5 / 4 - E / (2 * ω) by ring,
    show (1 / 2 : ℂ) + 1 = 3 / 2 by norm_num]; ring

/-- First derivative of `hoOddMode` in closed Kummer form. -/
theorem deriv_hoOddMode {ω : ℝ} (hω : ω ≠ 0) (E : ℂ) (x : ℝ) :
    deriv (hoOddMode ω E) x =
      Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (Real.sqrt ω : ℂ) *
        ((1 - (ω : ℂ) * (x : ℂ) ^ 2) *
            Complex.kummerM (3 / 4 - E / (2 * ω)) (3 / 2) ((ω : ℂ) * (x : ℂ) ^ 2) +
          2 * (ω : ℂ) * (x : ℂ) ^ 2 * (1 / 2 - E / (3 * ω)) *
            Complex.kummerM (7 / 4 - E / (2 * ω)) (5 / 2) ((ω : ℂ) * (x : ℂ) ^ 2)) := by
  have hpre : HasDerivAt
      (fun y : ℝ ↦ Complex.exp (-(ω : ℂ) * (y : ℂ) ^ 2 / 2) * (Real.sqrt ω : ℂ) * (y : ℂ))
      ((Real.sqrt ω : ℂ) * (1 - (ω : ℂ) * (x : ℂ) ^ 2) *
        Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2)) x :=
    (((hasDerivAt_exp_neg_half_quad ω x).mul_const (Real.sqrt ω : ℂ)).fun_mul
      (hasDerivAt_ofReal x)).congr_deriv (by ring)
  have hd := hpre.fun_mul
    (hasDerivAt_kummerM_quad (3 / 4 - E / (2 * ω)) three_halves_add_nat_ne_zero ω x)
  rw [Complex.deriv_kummerM _ three_halves_add_nat_ne_zero] at hd
  rw [show hoOddMode ω E = _ from funext (hoOddMode_def ω E), hd.deriv]
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
  have ha : (3 / 4 - E / (2 * (ω : ℂ))) / (3 / 2 : ℂ) = 1 / 2 - E / (3 * ω) := by
    field_simp [hωc]; ring
  rw [ha, show (3 / 4 - E / (2 * (ω : ℂ))) + 1 = 7 / 4 - E / (2 * ω) by ring,
    show (3 / 2 : ℂ) + 1 = 5 / 2 by norm_num]; ring

private lemma hoEvenMode_solves_ode {ω : ℝ} (hω : 0 < ω) (E : ℂ) (x : ℝ) :
    -(1 / 2 : ℂ) * deriv (deriv (hoEvenMode ω E)) x +
        (1 / 2 : ℂ) * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * hoEvenMode ω E x =
      E * hoEvenMode ω E x := by
  set a : ℂ := 1 / 4 - E / (2 * ω)
  set z : ℂ := (ω : ℂ) * (x : ℂ) ^ 2
  set e : ℝ → ℂ := fun y ↦ Complex.exp (-(ω : ℂ) * (y : ℂ) ^ 2 / 2)
  set M : ℂ → ℂ := Complex.kummerM a (1 / 2)
  have hd1 : deriv (hoEvenMode ω E) = fun y : ℝ ↦
      e y * (-(ω : ℂ) * (y : ℂ) * M ((ω : ℂ) * (y : ℂ) ^ 2) +
        2 * (ω : ℂ) * (y : ℂ) * deriv M ((ω : ℂ) * (y : ℂ) ^ 2)) := by
    ext y
    have hd := (hasDerivAt_exp_neg_half_quad ω y).fun_mul
      (hasDerivAt_kummerM_quad a half_add_nat_ne_zero ω y)
    rw [show hoEvenMode ω E = _ from funext (hoEvenMode_def ω E), hd.deriv]
    dsimp [e, M, a]; ring
  have hfac : HasDerivAt (fun y : ℝ ↦
      -(ω : ℂ) * (y : ℂ) * M ((ω : ℂ) * (y : ℂ) ^ 2) +
        2 * (ω : ℂ) * (y : ℂ) * deriv M ((ω : ℂ) * (y : ℂ) ^ 2))
      (-(ω : ℂ) * M z + -(ω : ℂ) * (x : ℂ) * (2 * (ω : ℂ) * (x : ℂ) * deriv M z) +
        (2 * (ω : ℂ) * deriv M z +
          2 * (ω : ℂ) * (x : ℂ) * (2 * (ω : ℂ) * (x : ℂ) * deriv (deriv M) z))) x := by
    have h1 := ((hasDerivAt_ofReal x).const_mul (-(ω : ℂ))).fun_mul
      (hasDerivAt_kummerM_quad a half_add_nat_ne_zero ω x)
    have h2 := ((hasDerivAt_ofReal x).const_mul (2 * (ω : ℂ))).fun_mul
      (hasDerivAt_deriv_kummerM_quad a half_add_nat_ne_zero ω x)
    exact (h1.fun_add h2).congr_deriv (by dsimp [M, z]; ring)
  have hd2 := ((hasDerivAt_exp_neg_half_quad ω x).fun_mul hfac).deriv
  have hode := Complex.kummerM_ode a half_add_nat_ne_zero z
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hdiff :
      -(1 / 2 : ℂ) * deriv (deriv (hoEvenMode ω E)) x +
          (1 / 2 : ℂ) * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * hoEvenMode ω E x -
          E * hoEvenMode ω E x =
        -2 * (ω : ℂ) * e x *
          (z * deriv (deriv M) z + (1 / 2 - z) * deriv M z - a * M z) := by
    rw [hd1, hd2, hoEvenMode_def]
    dsimp [e, M, z, a]; field_simp [hωc]; ring
  exact sub_eq_zero.mp (hdiff.trans (by rw [hode, mul_zero]))

private lemma hoOddMode_solves_ode {ω : ℝ} (hω : 0 < ω) (E : ℂ) (x : ℝ) :
    -(1 / 2 : ℂ) * deriv (deriv (hoOddMode ω E)) x +
        (1 / 2 : ℂ) * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * hoOddMode ω E x =
      E * hoOddMode ω E x := by
  set a : ℂ := 3 / 4 - E / (2 * ω)
  set z : ℂ := (ω : ℂ) * (x : ℂ) ^ 2
  set c : ℂ := (Real.sqrt ω : ℂ)
  set e : ℝ → ℂ := fun y ↦ Complex.exp (-(ω : ℂ) * (y : ℂ) ^ 2 / 2)
  set M : ℂ → ℂ := Complex.kummerM a (3 / 2)
  have hd1 : deriv (hoOddMode ω E) = fun y : ℝ ↦
      e y * (c * ((1 - (ω : ℂ) * (y : ℂ) ^ 2) * M ((ω : ℂ) * (y : ℂ) ^ 2) +
        2 * (ω : ℂ) * (y : ℂ) ^ 2 * deriv M ((ω : ℂ) * (y : ℂ) ^ 2))) := by
    ext y
    have hpre : HasDerivAt (fun t : ℝ ↦ e t * c * (t : ℂ))
        (c * (1 - (ω : ℂ) * (y : ℂ) ^ 2) * e y) y :=
      (((hasDerivAt_exp_neg_half_quad ω y).mul_const c).fun_mul
        (hasDerivAt_ofReal y)).congr_deriv (by ring)
    have hd := hpre.fun_mul (hasDerivAt_kummerM_quad a three_halves_add_nat_ne_zero ω y)
    rw [show hoOddMode ω E = _ from funext (hoOddMode_def ω E), hd.deriv]
    dsimp [e, M, c, a]; ring
  have hfac : HasDerivAt (fun y : ℝ ↦
      c * ((1 - (ω : ℂ) * (y : ℂ) ^ 2) * M ((ω : ℂ) * (y : ℂ) ^ 2) +
        2 * (ω : ℂ) * (y : ℂ) ^ 2 * deriv M ((ω : ℂ) * (y : ℂ) ^ 2)))
      (c * ((-2 * (ω : ℂ) * (x : ℂ)) * M z +
          (1 - (ω : ℂ) * (x : ℂ) ^ 2) * (2 * (ω : ℂ) * (x : ℂ) * deriv M z) +
        ((4 * (ω : ℂ) * (x : ℂ)) * deriv M z +
          2 * (ω : ℂ) * (x : ℂ) ^ 2 * (2 * (ω : ℂ) * (x : ℂ) * deriv (deriv M) z)))) x := by
    have hq : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) - (ω : ℂ) * (y : ℂ) ^ 2)
        (-2 * (ω : ℂ) * (x : ℂ)) x :=
      ((hasDerivAt_const x (1 : ℂ)).fun_sub (hasDerivAt_quad (ω : ℂ) x)).congr_deriv (by ring)
    have hq2 : HasDerivAt (fun y : ℝ ↦ 2 * (ω : ℂ) * (y : ℂ) ^ 2)
        (4 * (ω : ℂ) * (x : ℂ)) x :=
      (hasDerivAt_quad (2 * (ω : ℂ)) x).congr_deriv (by ring)
    have h1 := hq.fun_mul (hasDerivAt_kummerM_quad a three_halves_add_nat_ne_zero ω x)
    have h2 := hq2.fun_mul (hasDerivAt_deriv_kummerM_quad a three_halves_add_nat_ne_zero ω x)
    exact ((h1.fun_add h2).const_mul c).congr_deriv (by dsimp [M, z])
  have hd2 := ((hasDerivAt_exp_neg_half_quad ω x).fun_mul hfac).deriv
  have hode := Complex.kummerM_ode a three_halves_add_nat_ne_zero z
  have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
  have hdiff :
      -(1 / 2 : ℂ) * deriv (deriv (hoOddMode ω E)) x +
          (1 / 2 : ℂ) * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * hoOddMode ω E x -
          E * hoOddMode ω E x =
        -2 * (ω : ℂ) * (x : ℂ) * c * e x *
          (z * deriv (deriv M) z + (3 / 2 - z) * deriv M z - a * M z) := by
    rw [hd1, hd2, hoOddMode_def]
    dsimp [e, M, z, c, a]; field_simp [hωc]; ring
  exact sub_eq_zero.mp (hdiff.trans (by rw [hode, mul_zero]))

/-- For `ω > 0`, `hoGeneralSol ω E A B` is `C²` and solves Eq. `eq:SE_stat`. -/
theorem hoGeneralSol_solves_ode {ω : ℝ} (hω : 0 < ω) (E A B : ℂ) :
    ContDiff ℝ 2 (hoGeneralSol ω E A B) ∧
      ∀ x : ℝ,
        -(1 / 2 : ℂ) * deriv (deriv (hoGeneralSol ω E A B)) x +
            (1 / 2 : ℂ) * (ω : ℂ) ^ 2 * (x : ℂ) ^ 2 * hoGeneralSol ω E A B x =
          E * hoGeneralSol ω E A B x := by
  refine ⟨(contDiff_hoGeneralSol ω E A B).of_le le_top, fun x ↦ ?_⟩
  have he1 : Differentiable ℝ (hoEvenMode ω E) :=
    (contDiff_hoEvenMode ω E).differentiable (by decide)
  have ho1 : Differentiable ℝ (hoOddMode ω E) :=
    (contDiff_hoOddMode ω E).differentiable (by decide)
  have he2 : Differentiable ℝ (deriv (hoEvenMode ω E)) :=
    ((contDiff_hoEvenMode ω E).of_le le_top).differentiable_deriv_two
  have ho2 : Differentiable ℝ (deriv (hoOddMode ω E)) :=
    ((contDiff_hoOddMode ω E).of_le le_top).differentiable_deriv_two
  have hd1 : deriv (hoGeneralSol ω E A B) =
      fun y ↦ A * deriv (hoEvenMode ω E) y + B * deriv (hoOddMode ω E) y := by
    ext y
    rw [show hoGeneralSol ω E A B = _ from funext (hoGeneralSol_def ω E A B),
      deriv_fun_add ((he1 y).const_mul A) ((ho1 y).const_mul B),
      deriv_const_mul_field', deriv_const_mul_field']
  have hd2 : deriv (deriv (hoGeneralSol ω E A B)) x =
      A * deriv (deriv (hoEvenMode ω E)) x + B * deriv (deriv (hoOddMode ω E)) x := by
    rw [hd1, deriv_fun_add ((he2 x).const_mul A) ((ho2 x).const_mul B),
      deriv_const_mul_field', deriv_const_mul_field']
  rw [hd2, hoGeneralSol_def]
  linear_combination A * hoEvenMode_solves_ode hω E x + B * hoOddMode_solves_ode hω E x

private lemma tendsto_sq_atTop_atTop : Tendsto (fun x : ℝ ↦ x ^ 2) atTop atTop :=
  tendsto_pow_atTop (by norm_num)

private lemma tendsto_sq_atBot_atTop : Tendsto (fun x : ℝ ↦ x ^ 2) atBot atTop := by
  have h : (fun x : ℝ ↦ x ^ 2) = (fun x : ℝ ↦ (-x) ^ 2) := by ext x; ring
  rw [h]
  exact tendsto_sq_atTop_atTop.comp tendsto_neg_atBot_atTop

private lemma tendsto_sq_pow_mul_exp_neg {ω : ℝ} (hω : 0 < ω) (k : ℕ) {l : Filter ℝ}
    (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦ (x ^ 2) ^ k * Real.exp (-(ω / 2) * x ^ 2)) l (𝓝 0) := by
  refine ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k : ℝ) (ω / 2)
    (half_pos hω)).comp hl).congr' ?_
  filter_upwards with x; simp [Real.rpow_natCast]

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    {l : Filter ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 0)) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert a s ha ih =>
    have hsum : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum]
    simpa using (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_exp_neg_half_mul_pow_even {ω : ℝ} (hω : 0 < ω) (k : ℕ)
    {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (x : ℂ) ^ (2 * k))
      l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hnorm : (fun x : ℝ ↦ ‖Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (x : ℂ) ^ (2 * k)‖) =
      fun x : ℝ ↦ (x ^ 2) ^ k * Real.exp (-(ω / 2) * x ^ 2) := by
    ext x
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, pow_mul, sq_abs,
      show -(ω : ℂ) * (x : ℂ) ^ 2 / 2 = ((-(ω / 2) * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
    ring
  rw [hnorm]
  exact tendsto_sq_pow_mul_exp_neg hω k hl

private lemma tendsto_exp_neg_half_mul_pow_odd {ω : ℝ} (hω : 0 < ω) (k : ℕ)
    {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (x : ℂ) ^ (2 * k + 1))
      l (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
  have hbound : Tendsto (fun x : ℝ ↦
      ((x ^ 2) ^ k + (x ^ 2) ^ (k + 1)) * Real.exp (-(ω / 2) * x ^ 2)) l (𝓝 0) := by
    simpa [add_mul] using
      (tendsto_sq_pow_mul_exp_neg hω k hl).add (tendsto_sq_pow_mul_exp_neg hω (k + 1) hl)
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) hbound
  have hpow : |x| ^ (2 * k + 1) = |x| * (x ^ 2) ^ k := by rw [pow_succ', pow_mul, sq_abs]
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, hpow,
    show -(ω : ℂ) * (x : ℂ) ^ 2 / 2 = ((-(ω / 2) * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_ofReal]
  have habs : |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1 / 2), sq_abs x]
  have hexp : 0 ≤ Real.exp (-(ω / 2) * x ^ 2) := (Real.exp_pos _).le
  calc Real.exp (-(ω / 2) * x ^ 2) * (|x| * (x ^ 2) ^ k)
      ≤ Real.exp (-(ω / 2) * x ^ 2) * ((1 + x ^ 2) * (x ^ 2) ^ k) := by gcongr
    _ = ((x ^ 2) ^ k + (x ^ 2) ^ (k + 1)) * Real.exp (-(ω / 2) * x ^ 2) := by
        rw [pow_succ']; ring

private lemma hoEvenMode_tendsto_zero_of_sq_atTop {ω : ℝ} (hω : 0 < ω) (m : ℕ)
    {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (hoEvenMode ω ((ω : ℂ) * (((2 * m : ℕ) : ℂ) + 1 / 2))) l (𝓝 0) := by
  have ha : 1 / 4 - ((ω : ℂ) * (((2 * m : ℕ) : ℂ) + 1 / 2)) / (2 * ω) = -(m : ℂ) := by
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    push_cast; field_simp [hωc]; ring
  have hfun : hoEvenMode ω ((ω : ℂ) * (((2 * m : ℕ) : ℂ) + 1 / 2)) = fun x : ℝ ↦
      ∑ k ∈ Finset.range (m + 1),
        ((ascPochhammer ℂ k).eval (-(m : ℂ)) /
          ((ascPochhammer ℂ k).eval (1 / 2 : ℂ) * (Nat.factorial k : ℂ)) * (ω : ℂ) ^ k) *
          (Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (x : ℂ) ^ (2 * k)) := by
    ext x
    rw [hoEvenMode_def, ha, Polynomial.kummerM_neg_natCast_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul]; ring
  rw [hfun]
  exact tendsto_finset_sum_zero (Finset.range (m + 1)) _ fun k _ ↦
    by simpa using (tendsto_exp_neg_half_mul_pow_even hω k hl).const_mul _

private lemma hoOddMode_tendsto_zero_of_sq_atTop {ω : ℝ} (hω : 0 < ω) (m : ℕ)
    {l : Filter ℝ} (hl : Tendsto (fun x : ℝ ↦ x ^ 2) l atTop) :
    Tendsto (hoOddMode ω ((ω : ℂ) * (((2 * m + 1 : ℕ) : ℂ) + 1 / 2))) l (𝓝 0) := by
  have ha : 3 / 4 - ((ω : ℂ) * (((2 * m + 1 : ℕ) : ℂ) + 1 / 2)) / (2 * ω) = -(m : ℂ) := by
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
    push_cast; field_simp [hωc]; ring
  have hfun : hoOddMode ω ((ω : ℂ) * (((2 * m + 1 : ℕ) : ℂ) + 1 / 2)) = fun x : ℝ ↦
      ∑ k ∈ Finset.range (m + 1),
        ((Real.sqrt ω : ℂ) *
          ((ascPochhammer ℂ k).eval (-(m : ℂ)) /
            ((ascPochhammer ℂ k).eval (3 / 2 : ℂ) * (Nat.factorial k : ℂ)) * (ω : ℂ) ^ k)) *
          (Complex.exp (-(ω : ℂ) * (x : ℂ) ^ 2 / 2) * (x : ℂ) ^ (2 * k + 1)) := by
    ext x
    rw [hoOddMode_def, ha, Polynomial.kummerM_neg_natCast_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← pow_mul, pow_succ]; ring
  rw [hfun]
  exact tendsto_finset_sum_zero (Finset.range (m + 1)) _ fun k _ ↦
    by simpa using (tendsto_exp_neg_half_mul_pow_odd hω k hl).const_mul _

/-- Polynomial termination and decay (`eigen`) of `hoEvenMode` at `+∞` for `E = ω (2m + 1/2)`. -/
theorem hoEvenMode_tendsto_zero_atTop {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    Tendsto (hoEvenMode ω ((ω : ℂ) * (((2 * m : ℕ) : ℂ) + 1 / 2))) atTop (𝓝 0) :=
  hoEvenMode_tendsto_zero_of_sq_atTop hω m tendsto_sq_atTop_atTop

/-- Polynomial termination and decay (`eigen`) of `hoEvenMode` at `-∞` for `E = ω (2m + 1/2)`. -/
theorem hoEvenMode_tendsto_zero_atBot {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    Tendsto (hoEvenMode ω ((ω : ℂ) * (((2 * m : ℕ) : ℂ) + 1 / 2))) atBot (𝓝 0) :=
  hoEvenMode_tendsto_zero_of_sq_atTop hω m tendsto_sq_atBot_atTop

/-- Polynomial termination and decay (`eigen`) of `hoOddMode` at `+∞` for
`E = ω (2m + 1 + 1/2)`. -/
theorem hoOddMode_tendsto_zero_atTop {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    Tendsto (hoOddMode ω ((ω : ℂ) * (((2 * m + 1 : ℕ) : ℂ) + 1 / 2))) atTop (𝓝 0) :=
  hoOddMode_tendsto_zero_of_sq_atTop hω m tendsto_sq_atTop_atTop

/-- Polynomial termination and decay (`eigen`) of `hoOddMode` at `-∞` for
`E = ω (2m + 1 + 1/2)`. -/
theorem hoOddMode_tendsto_zero_atBot {ω : ℝ} (hω : 0 < ω) (m : ℕ) :
    Tendsto (hoOddMode ω ((ω : ℂ) * (((2 * m + 1 : ℕ) : ℂ) + 1 / 2))) atBot (𝓝 0) :=
  hoOddMode_tendsto_zero_of_sq_atTop hω m tendsto_sq_atBot_atTop

/-- Bridge from `Real.harmonicOscillatorEigenfun (ω ^ 2) n` to Eq. `eq:SE_stat` and `eigen`. -/
theorem harmonicOscillatorEigenfun_solves_half_ode {ω : ℝ} (hω : 0 < ω) (n : ℕ) (x : ℝ) :
    -(1 / 2 : ℝ) * deriv (deriv (Real.harmonicOscillatorEigenfun (ω ^ 2) n)) x +
        (1 / 2 : ℝ) * ω ^ 2 * x ^ 2 * Real.harmonicOscillatorEigenfun (ω ^ 2) n x =
      ω * ((n : ℝ) + 1 / 2) * Real.harmonicOscillatorEigenfun (ω ^ 2) n x := by
  have hode := Real.harmonicOscillatorEigenfun_ode (sq_pos_of_pos hω) n x
  have heig : Real.harmonicOscillatorEigenvalue (ω ^ 2) n = 2 * (ω * ((n : ℝ) + 1 / 2)) := by
    rw [Real.harmonicOscillatorEigenvalue_def, ← Real.sqrt_eq_rpow, Real.sqrt_sq hω.le]; ring
  rw [heig] at hode
  linear_combination (1 / 2 : ℝ) * hode

/-! ### 4. Confined Harmonic Oscillator `2 × 2` TBC Matrix (`eq::syst`, `eq::syst2`) -/

/-- Exact `2 × 2` TBC matrix `hoTBCMatrix ω E x_l x_r` (`eq::syst`) whose rows encode the
scaled second-order TBCs `-φ'(x_l) = secondOrderTBCCoeff (2E) (ω² x_l²) φ(x_l)` and
`φ'(x_r) = secondOrderTBCCoeff (2E) (ω² x_r²) φ(x_r)` on `hoGeneralSol ω E A B`. -/
noncomputable def hoTBCMatrix (ω E x_l x_r : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-deriv (hoEvenMode ω (E : ℂ)) x_l -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_l ^ 2) * hoEvenMode ω (E : ℂ) x_l,
      -deriv (hoOddMode ω (E : ℂ)) x_l -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_l ^ 2) * hoOddMode ω (E : ℂ) x_l;
    deriv (hoEvenMode ω (E : ℂ)) x_r -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_r ^ 2) * hoEvenMode ω (E : ℂ) x_r,
      deriv (hoOddMode ω (E : ℂ)) x_r -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_r ^ 2) * hoOddMode ω (E : ℂ) x_r]

/-- Definitional unfolding of `hoTBCMatrix`. -/
theorem hoTBCMatrix_def (ω E x_l x_r : ℝ) :
    hoTBCMatrix ω E x_l x_r =
      !![-deriv (hoEvenMode ω (E : ℂ)) x_l -
            secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_l ^ 2) * hoEvenMode ω (E : ℂ) x_l,
          -deriv (hoOddMode ω (E : ℂ)) x_l -
            secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_l ^ 2) * hoOddMode ω (E : ℂ) x_l;
        deriv (hoEvenMode ω (E : ℂ)) x_r -
            secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_r ^ 2) * hoEvenMode ω (E : ℂ) x_r,
          deriv (hoOddMode ω (E : ℂ)) x_r -
            secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_r ^ 2) * hoOddMode ω (E : ℂ) x_r] :=
  hoTBCMatrix.eq_1 ω E x_l x_r

@[simp]
theorem hoTBCMatrix_zero_zero (ω E x_l x_r : ℝ) :
    hoTBCMatrix ω E x_l x_r 0 0 =
      -deriv (hoEvenMode ω (E : ℂ)) x_l -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_l ^ 2) * hoEvenMode ω (E : ℂ) x_l := by
  rw [hoTBCMatrix_def]; rfl

@[simp]
theorem hoTBCMatrix_zero_one (ω E x_l x_r : ℝ) :
    hoTBCMatrix ω E x_l x_r 0 1 =
      -deriv (hoOddMode ω (E : ℂ)) x_l -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_l ^ 2) * hoOddMode ω (E : ℂ) x_l := by
  rw [hoTBCMatrix_def]; rfl

@[simp]
theorem hoTBCMatrix_one_zero (ω E x_l x_r : ℝ) :
    hoTBCMatrix ω E x_l x_r 1 0 =
      deriv (hoEvenMode ω (E : ℂ)) x_r -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_r ^ 2) * hoEvenMode ω (E : ℂ) x_r := by
  rw [hoTBCMatrix_def]; rfl

@[simp]
theorem hoTBCMatrix_one_one (ω E x_l x_r : ℝ) :
    hoTBCMatrix ω E x_l x_r 1 1 =
      deriv (hoOddMode ω (E : ℂ)) x_r -
        secondOrderTBCCoeff (2 * E) (ω ^ 2 * x_r ^ 2) * hoOddMode ω (E : ℂ) x_r := by
  rw [hoTBCMatrix_def]; rfl

/-- Linear system characterization (`eq::syst`): `hoTBCMatrix ω E x_l x_r *ᵥ ![A, B] = 0` iff
`hoGeneralSol ω E A B` satisfies the scaled 2nd-order TBC at `x_l` and `x_r`. -/
theorem hoTBCMatrix_mulVec_eq_zero_iff (ω E x_l x_r : ℝ) (A B : ℂ) :
    hoTBCMatrix ω E x_l x_r *ᵥ ![A, B] = 0 ↔
      SatisfiesSecondOrderTBC1D (fun x ↦ ω ^ 2 * x ^ 2) (2 * E) x_l x_r
        (hoGeneralSol ω (E : ℂ) A B) := by
  have he : Differentiable ℝ (hoEvenMode ω (E : ℂ)) :=
    (contDiff_hoEvenMode ω (E : ℂ)).differentiable (by decide)
  have ho : Differentiable ℝ (hoOddMode ω (E : ℂ)) :=
    (contDiff_hoOddMode ω (E : ℂ)).differentiable (by decide)
  have hd : ∀ x : ℝ, deriv (hoGeneralSol ω (E : ℂ) A B) x =
      A * deriv (hoEvenMode ω (E : ℂ)) x + B * deriv (hoOddMode ω (E : ℂ)) x := fun x ↦ by
    rw [show hoGeneralSol ω (E : ℂ) A B = _ from funext (hoGeneralSol_def ω (E : ℂ) A B),
      deriv_fun_add ((he x).const_mul A) ((ho x).const_mul B),
      deriv_const_mul_field', deriv_const_mul_field']
  rw [funext_iff, Fin.forall_fin_two, satisfiesSecondOrderTBC1D_iff]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.zero_apply, hoTBCMatrix_zero_zero,
    hoTBCMatrix_zero_one, hoTBCMatrix_one_zero, hoTBCMatrix_one_one, hd, hoGeneralSol_def]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨by linear_combination h0, by linear_combination h1⟩,
    fun ⟨hl, hr⟩ ↦ ⟨by linear_combination hl, by linear_combination hr⟩⟩

/-- Secular determinant condition (`eq::syst2`): `det (hoTBCMatrix ω E x_l x_r) = 0` iff there
exists `(A, B) ≠ (0, 0)` such that `hoGeneralSol ω E A B` satisfies the scaled 2nd-order TBCs. -/
theorem det_hoTBCMatrix_eq_zero_iff (ω E x_l x_r : ℝ) :
    Matrix.det (hoTBCMatrix ω E x_l x_r) = 0 ↔
      ∃ A B : ℂ, (A ≠ 0 ∨ B ≠ 0) ∧
        SatisfiesSecondOrderTBC1D (fun x ↦ ω ^ 2 * x ^ 2) (2 * E) x_l x_r
          (hoGeneralSol ω (E : ℂ) A B) := by
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨v, hv_ne, hv⟩
    have hv_eq : ![v 0, v 1] = v := by ext i; fin_cases i <;> rfl
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (by ext i; fin_cases i <;> [exact h.1; exact h.2])
    exact ⟨v 0, v 1, hne,
      (hoTBCMatrix_mulVec_eq_zero_iff ω E x_l x_r (v 0) (v 1)).mp (hv_eq ▸ hv)⟩
  · rintro ⟨A, B, hAB, hbc⟩
    refine ⟨![A, B], fun h0 ↦ ?_, (hoTBCMatrix_mulVec_eq_zero_iff ω E x_l x_r A B).mpr hbc⟩
    rcases hAB with hA | hB
    · exact hA (congrFun h0 0)
    · exact hB (congrFun h0 1)

/-- The paper's printed `h_{11}` formula in Section 2.1 (`eq::syst`), omitting `2 ω x_l` and
the factor `2` inside `√`. -/
noncomputable def paperPrintedH11 (ω E x_l : ℝ) : ℂ :=
  -((ω : ℂ) * (x_l : ℂ) + Complex.I * tbcSqrt (E - 1 / 2 * ω ^ 2 * x_l ^ 2)) *
      Complex.kummerM (1 / 4 - (E : ℂ) / (2 * ω)) (1 / 2) ((ω : ℂ) * (x_l : ℂ) ^ 2) +
    (1 / 2 - (E : ℂ) / ω) *
      Complex.kummerM (5 / 4 - (E : ℂ) / (2 * ω)) (3 / 2) ((ω : ℂ) * (x_l : ℂ) ^ 2)

/-- Definitional unfolding of `paperPrintedH11`. -/
theorem paperPrintedH11_def (ω E x_l : ℝ) :
    paperPrintedH11 ω E x_l =
      -((ω : ℂ) * (x_l : ℂ) + Complex.I * tbcSqrt (E - 1 / 2 * ω ^ 2 * x_l ^ 2)) *
          Complex.kummerM (1 / 4 - (E : ℂ) / (2 * ω)) (1 / 2) ((ω : ℂ) * (x_l : ℂ) ^ 2) +
        (1 / 2 - (E : ℂ) / ω) *
          Complex.kummerM (5 / 4 - (E : ℂ) / (2 * ω)) (3 / 2) ((ω : ℂ) * (x_l : ℂ) ^ 2) :=
  paperPrintedH11.eq_1 ω E x_l

@[simp]
theorem paperPrintedH11_apply (ω E x_l : ℝ) :
    paperPrintedH11 ω E x_l =
      -((ω : ℂ) * (x_l : ℂ) + Complex.I * tbcSqrt (E - 1 / 2 * ω ^ 2 * x_l ^ 2)) *
          Complex.kummerM (1 / 4 - (E : ℂ) / (2 * ω)) (1 / 2) ((ω : ℂ) * (x_l : ℂ) ^ 2) +
        (1 / 2 - (E : ℂ) / ω) *
          Complex.kummerM (5 / 4 - (E : ℂ) / (2 * ω)) (3 / 2) ((ω : ℂ) * (x_l : ℂ) ^ 2) :=
  paperPrintedH11_def ω E x_l

private lemma kummerM_neg_one_half_one : Complex.kummerM (-1) (1 / 2) 1 = -1 := by
  rw [show (-1 : ℂ) = -((1 : ℕ) : ℂ) by norm_num, Polynomial.kummerM_neg_natCast_eq_sum 1,
    Finset.sum_range_succ, Finset.sum_range_one]
  norm_num

/-- Erratum witness for `h_{11}` at `ω = 1`, `E = 5 / 2`, `x_l = -1`:
`-deriv (hoEvenMode 1 (5 / 2)) (-1) = -3 exp(-1 / 2)` and the true `(0, 0)` TBC entry is
`(-3 + 2 i) exp(-1 / 2)`, whereas `paperPrintedH11 1 (5 / 2) (-1) = -3 + i √2`, disagreeing
with `hoTBCMatrix 1 (5 / 2) (-1) x_r 0 0` under any real row rescaling `c`. -/
theorem paper_h11_typo_witness (x_r : ℝ) :
    hoEvenMode 1 (5 / 2 : ℂ) (-1) = -Complex.exp (-1 / 2) ∧
      -deriv (hoEvenMode 1 (5 / 2 : ℂ)) (-1) = -3 * Complex.exp (-1 / 2) ∧
      hoTBCMatrix 1 (5 / 2) (-1) x_r 0 0 = (-3 + 2 * Complex.I) * Complex.exp (-1 / 2) ∧
      paperPrintedH11 1 (5 / 2) (-1) = -3 + Complex.I * (Real.sqrt 2 : ℂ) ∧
      ∀ c : ℝ,
        (c : ℂ) * paperPrintedH11 1 (5 / 2) (-1) ≠ hoTBCMatrix 1 (5 / 2) (-1) x_r 0 0 := by
  have heval : hoEvenMode 1 (5 / 2 : ℂ) (-1) = -Complex.exp (-1 / 2) := by
    rw [hoEvenMode_def, show (1 / 4 : ℂ) - (5 / 2 : ℂ) / (2 * (1 : ℝ)) = -1 by norm_num,
      show ((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) ^ 2 = 1 by norm_num,
      show -((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) ^ 2 / 2 = -1 / 2 by norm_num,
      kummerM_neg_one_half_one]; ring
  have hderiv : -deriv (hoEvenMode 1 (5 / 2 : ℂ)) (-1) = -3 * Complex.exp (-1 / 2) := by
    rw [deriv_hoEvenMode one_ne_zero,
      show (1 / 4 : ℂ) - (5 / 2 : ℂ) / (2 * (1 : ℝ)) = -1 by norm_num,
      show (5 / 4 : ℂ) - (5 / 2 : ℂ) / (2 * (1 : ℝ)) = 0 by norm_num,
      show ((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) ^ 2 = 1 by norm_num,
      show -((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) ^ 2 / 2 = -1 / 2 by norm_num,
      kummerM_neg_one_half_one, Complex.kummerM_zero_left]
    norm_num; ring
  have htrue :
      hoTBCMatrix 1 (5 / 2) (-1) x_r 0 0 = (-3 + 2 * Complex.I) * Complex.exp (-1 / 2) := by
    rw [hoTBCMatrix_zero_zero, show ((5 / 2 : ℝ) : ℂ) = 5 / 2 by norm_num, hderiv, heval,
      secondOrderTBCCoeff_def, show 2 * (5 / 2 : ℝ) - 1 ^ 2 * (-1) ^ 2 = 4 by norm_num,
      tbcSqrt_of_nonneg (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    push_cast; ring
  have hprinted : paperPrintedH11 1 (5 / 2) (-1) = -3 + Complex.I * (Real.sqrt 2 : ℂ) := by
    rw [paperPrintedH11_def,
      show (1 / 4 : ℂ) - ((5 / 2 : ℝ) : ℂ) / (2 * (1 : ℝ)) = -1 by norm_num,
      show (5 / 4 : ℂ) - ((5 / 2 : ℝ) : ℂ) / (2 * (1 : ℝ)) = 0 by norm_num,
      show ((1 : ℝ) : ℂ) * ((-1 : ℝ) : ℂ) ^ 2 = 1 by norm_num,
      kummerM_neg_one_half_one, Complex.kummerM_zero_left,
      show (5 / 2 : ℝ) - 1 / 2 * 1 ^ 2 * (-1) ^ 2 = 2 by norm_num,
      tbcSqrt_of_nonneg (by norm_num)]
    push_cast; ring
  refine ⟨heval, hderiv, htrue, hprinted, fun c hc ↦ ?_⟩
  rw [hprinted, htrue] at hc
  have hre := congrArg Complex.re hc
  have him := congrArg Complex.im hc
  have hexp_im : (Complex.exp (-1 / 2 : ℂ)).im = 0 := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      Complex.ofReal_im]
  have hexp_re : (Complex.exp (-1 / 2 : ℂ)).re = Real.exp (-1 / 2) := by
    rw [show (-1 / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) by push_cast; rfl, ← Complex.ofReal_exp,
      Complex.ofReal_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.neg_re,
    Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    hexp_im, hexp_re] at hre him
  norm_num at hre him
  have hc_eq : c = Real.exp (-1 / 2) := by linarith
  rw [hc_eq] at him
  have hexp_pos : 0 < Real.exp (-1 / 2) := Real.exp_pos _
  have hsqrt : Real.sqrt 2 = 2 := by nlinarith
  have hsq : (Real.sqrt 2) ^ 2 = 2 ^ 2 := by rw [hsqrt]
  rw [Real.sq_sqrt zero_le_two] at hsq
  norm_num at hsq

end Papers.arxiv_2312_01448
