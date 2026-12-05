module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/

public import Papers.arxiv_2310_08356.Defs
public import PaperLib.NumericalAnalysis.TimeIntegration.AlgebraicStability
public import PaperLib.NumericalAnalysis.TimeIntegration.DeferredCorrection

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Linear Stability Analysis for First- and Second-Order Time Integration in `arXiv:2310.08356v1`

Complete Fourier linear stability analysis of the one-dimensional kinetic transport equation
`∂_t y = -a ∂_x y` (`a > 0`, `z = -λ g`, `λ = a Δt / Δx ≥ 0`) for the first-order explicit Euler
time integration and the second-order Lobatto IIIC (`ℒ²` implicit and `M = 2` deferred correction
DeC) and Lobatto IIIA schemes (`arXiv:2310.08356v1`, under standard Lean axioms):

- **Fourier symbol structure** (`fourierSymbol1`, `fourierSymbol2`, `fourierSymbol4`): exact real
  and imaginary parts, non-negative real-part dissipation `0 ≤ Re(g_j(θ))` for `j = 1, 2, 4`, and
  squared-modulus polynomial identities in `1 - cos θ`.
- **First-order explicit Euler stability**: amplification function `forwardEulerAmp z = 1 + z`
  coinciding with `Dahlquist.expTaylorPoly 1 z` and `forwardEulerTableau.stabilityFunction z`;
  exact necessary and sufficient CFL condition `λ ≤ 1` for `δ_x^1`, and unconditional instability
  (`λ = 0` iff stable for `0 ≤ λ`) for both `δ_x^2` and `δ_x^4`.
- **Second-order Lobatto IIIC implicit `ℒ²` stability**: exact determinant
  `(z^2 - 2z + 2) / 2`, explicit `2 × 2` inverse of `lobattoIIIC2.stabilityPencil z`, equality of
  the last-row sum and `lobattoIIIC2.stabilityFunction z = 2 / (z^2 - 2z + 2)`, algebraic
  stability, $A$-stability, $L$-stability, and unconditional CFL stability for `δ_x^1`, `δ_x^2`,
  and `δ_x^4`.
- **Second-order deferred correction (`M = 2`) stability**: matrix polynomial `decTransportMatrix`
  and stage iteration `decTransportIter` solving `y^{(p+1)} = y_0 + z A y^{(p)}`, exact `2 × 2`
  formulas for `lobattoIIIC2` and `lobattoIIIA2`, coincidence of their last-row sums with
  `Dahlquist.expTaylorPoly 2 z = 1 + z + z^2 / 2` (and for `M = 3` on `lobattoIIIC2`), necessary
  and sufficient CFL bound `λ ≤ 1` for `δ_x^1`, sharp `3 λ^3 ≤ 2` characterization for `δ_x^2`
  (proving stability on `[0, 87 / 100]` and instability at `λ = 88 / 100`), and unconditional
  instability (`λ = 0`) for `δ_x^4`.

## Main declarations
- `forwardEulerAmp`, `forwardEulerAmp_fourierSymbol1_stable_iff`,
  `forwardEulerAmp_fourierSymbol2_stable_iff`, `forwardEulerAmp_fourierSymbol4_stable_iff`.
- `det_lobattoIIIC2_stabilityPencil`, `inv_lobattoIIIC2_stabilityPencil`,
  `lobattoIIIC2_stabilityFunction`, `lobattoIIIC2_isAlgebraicallyStable`, `lobattoIIIC2_isAStable`,
  `lobattoIIIC2_isLStable`.
- `decTransportMatrix`, `decTransportIter`, `decTransportMatrix_lobattoIIIC2_two`,
  `sum_lastRow_decTransportMatrix_lobattoIIIC2_two_eq_expTaylorPoly`,
  `sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly`.
- `dec2_fourierSymbol1_stable_iff`, `dec2_fourierSymbol2_stable_iff`,
  `dec2_fourierSymbol2_stable_of_le_87_div_100`, `dec2_fourierSymbol2_unstable_at_88_div_100`,
  `dec2_fourierSymbol4_stable_iff`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Section 4.3, lines 859–988,
  and Table 1 `lobattoIIIC2` `M = 1, 2` rows, lines 1074–1076; `lobattoIIIC2` `M = 3..6` and
  Table 2 `lobattoIIIA2` `M = 1..6` are formalized in `LinearStabilityTablesOrderTwo`).
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix

/-! ### Section 4.3 Intro: Fourier Symbol Components and Dissipation -/

section FourierSymbols

private lemma complex_norm_sq_eq (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; ring

private lemma complex_norm_le_one_iff_sq (z : ℂ) : ‖z‖ ≤ 1 ↔ ‖z‖ ^ 2 ≤ 1 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩

private lemma complex_one_lt_norm_iff_sq (z : ℂ) : 1 < ‖z‖ ↔ 1 < ‖z‖ ^ 2 :=
  ⟨fun _ ↦ by nlinarith [norm_nonneg z], fun _ ↦ by nlinarith [norm_nonneg z]⟩

private lemma exp_I_re (c θ : ℝ) :
    (Complex.exp ((c : ℂ) * Complex.I * (θ : ℂ))).re = Real.cos (c * θ) := by
  rw [Complex.exp_re]; simp

private lemma exp_I_im (c θ : ℝ) :
    (Complex.exp ((c : ℂ) * Complex.I * (θ : ℂ))).im = Real.sin (c * θ) := by
  rw [Complex.exp_im]; simp

/-- Exact real part `Re(g_1(θ)) = 1 - cos θ` of the first-order upwind symbol `fourierSymbol1`. -/
theorem fourierSymbol1_re (θ : ℝ) : (fourierSymbol1 θ).re = 1 - Real.cos θ := by
  have hexp : -Complex.I * (θ : ℂ) = ((-1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) := by push_cast; ring
  rw [fourierSymbol1_apply, hexp, Complex.sub_re, Complex.one_re, exp_I_re]
  simp only [neg_mul, one_mul, Real.cos_neg]
/-- Exact imaginary part `Im(g_1(θ)) = sin θ` of `fourierSymbol1`. -/
theorem fourierSymbol1_im (θ : ℝ) : (fourierSymbol1 θ).im = Real.sin θ := by
  have hexp : -Complex.I * (θ : ℂ) = ((-1 : ℝ) : ℂ) * Complex.I * (θ : ℂ) := by push_cast; ring
  rw [fourierSymbol1_apply, hexp, Complex.sub_im, Complex.one_im, exp_I_im]
  simp only [neg_mul, one_mul, Real.sin_neg, zero_sub, neg_neg]
/-- Non-negative real part `0 ≤ Re(g_1(θ))` of the first-order upwind symbol. -/
theorem fourierSymbol1_re_nonneg (θ : ℝ) : 0 ≤ (fourierSymbol1 θ).re := by
  rw [fourierSymbol1_re]; linarith [Real.cos_le_one θ]
/-- Squared modulus `‖g_1(θ)‖^2 = 2 (1 - cos θ)` of `fourierSymbol1`. -/
theorem norm_sq_fourierSymbol1 (θ : ℝ) : ‖fourierSymbol1 θ‖ ^ 2 = 2 * (1 - Real.cos θ) := by
  rw [complex_norm_sq_eq, fourierSymbol1_re, fourierSymbol1_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma fourierSymbol2_eq_real_smul (θ : ℝ) :
    fourierSymbol2 θ =
      ((1 / 3 : ℝ) : ℂ) * Complex.exp (((1 : ℝ) : ℂ) * Complex.I * (θ : ℂ)) + ((1 / 2 : ℝ) : ℂ) -
        Complex.exp (((-1 : ℝ) : ℂ) * Complex.I * (θ : ℂ)) +
        ((1 / 6 : ℝ) : ℂ) * Complex.exp (((-2 : ℝ) : ℂ) * Complex.I * (θ : ℂ)) := by
  rw [fourierSymbol2_apply]; push_cast; ring_nf

/-- Exact factored real part `Re(g_2(θ)) = (1 - cos θ)^2 / 3` of `fourierSymbol2`. -/
theorem fourierSymbol2_re (θ : ℝ) : (fourierSymbol2 θ).re = (1 - Real.cos θ) ^ 2 / 3 := by
  rw [fourierSymbol2_eq_real_smul]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    exp_I_re, zero_mul, sub_zero, one_mul, neg_mul, Real.cos_neg, Real.cos_two_mul]
  ring
/-- Exact factored imaginary part `Im(g_2(θ)) = sin θ (4 - cos θ) / 3` of `fourierSymbol2`. -/
theorem fourierSymbol2_im (θ : ℝ) :
    (fourierSymbol2 θ).im = Real.sin θ * (4 - Real.cos θ) / 3 := by
  rw [fourierSymbol2_eq_real_smul]
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    exp_I_im, zero_mul, add_zero, one_mul, neg_mul, Real.sin_neg, Real.sin_two_mul]
  ring
/-- Non-negative real part `0 ≤ Re(g_2(θ))` of the second-order upwind symbol. -/
theorem fourierSymbol2_re_nonneg (θ : ℝ) : 0 ≤ (fourierSymbol2 θ).re := by
  rw [fourierSymbol2_re]; positivity
/-- Squared modulus identity for `fourierSymbol2` in terms of `u = 1 - cos θ`. -/
theorem norm_sq_fourierSymbol2 (θ : ℝ) :
    ‖fourierSymbol2 θ‖ ^ 2 =
      (1 - Real.cos θ) * (18 + 3 * (1 - Real.cos θ) - 4 * (1 - Real.cos θ) ^ 2) / 9 := by
  rw [complex_norm_sq_eq, fourierSymbol2_re, fourierSymbol2_im]
  linear_combination ((4 - Real.cos θ) ^ 2 / 9) * Real.sin_sq_add_cos_sq θ

/-- The fourth-order centered symbol `fourierSymbol4` has vanishing real part `Re(g_4(θ)) = 0`. -/
theorem fourierSymbol4_re (θ : ℝ) : (fourierSymbol4 θ).re = 0 := by
  rw [fourierSymbol4_apply]
  simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, one_mul,
    sub_self]
/-- Imaginary part of `fourierSymbol4`. -/
theorem fourierSymbol4_im (θ : ℝ) :
    (fourierSymbol4 θ).im = (4 / 3 : ℝ) * Real.sin θ - (1 / 6 : ℝ) * Real.sin (2 * θ) := by
  rw [fourierSymbol4_apply]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, zero_mul, one_mul,
    zero_add]
/-- Factored imaginary part `Im(g_4(θ)) = sin θ (4 - cos θ) / 3` of `fourierSymbol4`. -/
theorem fourierSymbol4_im_eq (θ : ℝ) :
    (fourierSymbol4 θ).im = Real.sin θ * (4 - Real.cos θ) / 3 := by
  rw [fourierSymbol4_im, Real.sin_two_mul]; ring
/-- Non-negative real part `0 ≤ Re(g_4(θ))` of `fourierSymbol4`. -/
theorem fourierSymbol4_re_nonneg (θ : ℝ) : 0 ≤ (fourierSymbol4 θ).re := by
  rw [fourierSymbol4_re]

end FourierSymbols

/-! ### Section 4.3.1: First-Order Explicit Euler Time Integration -/

section FirstOrderStability

/-- First-order explicit forward Euler amplification factor `G(z) = 1 + z`. -/
def forwardEulerAmp (z : ℂ) : ℂ := 1 + z
lemma forwardEulerAmp_def : forwardEulerAmp = fun z ↦ 1 + z := by rfl
@[simp, grind =] lemma forwardEulerAmp_apply (z : ℂ) : forwardEulerAmp z = 1 + z := by rfl

/-- `forwardEulerAmp` coincides with the degree-1 truncated exponential Taylor polynomial
`Dahlquist.expTaylorPoly 1`. -/
theorem forwardEulerAmp_eq_expTaylorPoly (z : ℂ) :
    forwardEulerAmp z = Dahlquist.expTaylorPoly 1 z := by
  simp [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero]
/-- `forwardEulerTableau.stabilityFunction` coincides identically with `forwardEulerAmp`. -/
theorem forwardEulerTableau_stabilityFunction (z : ℂ) :
    forwardEulerTableau.stabilityFunction z = forwardEulerAmp z := by
  have hpencil : forwardEulerTableau.stabilityPencil z = 1 := by ext i j; simp
  have hdet : (forwardEulerTableau.stabilityPencil z).det ≠ 0 := by
    rw [hpencil, Matrix.det_one]; exact one_ne_zero
  rw [forwardEulerTableau.stabilityFunction_of_det_ne_zero hdet, hpencil, inv_one,
    Matrix.one_mulVec, forwardEulerAmp_apply]
  simp [dotProduct]

/-- Equivalence between the Fourier-space explicit Euler transport step
`(ŷ^{n+1} - ŷ^n) / Δt = -a (g / Δx) ŷ^n` and multiplication by `forwardEulerAmp (-λ g)` with CFL
number `λ = a Δt / Δx`. -/
theorem forwardEuler_fourier_step_iff {dt dx a : ℝ} (hdt : dt ≠ 0) (hdx : dx ≠ 0)
    (g y₀ y₁ : ℂ) :
    (y₁ - y₀) / (dt : ℂ) = -(a : ℂ) * (g / (dx : ℂ)) * y₀ ↔
      y₁ = forwardEulerAmp (-((a * dt / dx : ℝ) : ℂ) * g) * y₀ := by
  have hdtC : (dt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdt
  have hdxC : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
  rw [forwardEulerAmp_apply, div_eq_iff hdtC]; push_cast
  constructor <;> intro h
  · linear_combination h
  · rw [h]; field_simp [hdxC]; ring

/-- Squared modulus `‖1 + i y‖^2 = 1 + y^2` of `forwardEulerAmp` along the imaginary axis. -/
theorem norm_sq_forwardEulerAmp_mul_I (y : ℝ) :
    ‖forwardEulerAmp (Complex.I * (y : ℂ))‖ ^ 2 = 1 + y ^ 2 := by
  rw [complex_norm_sq_eq, forwardEulerAmp_apply]; simp
/-- Along the imaginary axis `z = i y`, `‖forwardEulerAmp (i y)‖ ≤ 1` holds iff `y = 0`. -/
theorem norm_forwardEulerAmp_mul_I_le_one_iff (y : ℝ) :
    ‖forwardEulerAmp (Complex.I * (y : ℂ))‖ ≤ 1 ↔ y = 0 := by
  rw [complex_norm_le_one_iff_sq, norm_sq_forwardEulerAmp_mul_I]
  exact ⟨fun _ ↦ by nlinarith [sq_nonneg y], fun h ↦ by subst h; norm_num⟩

/-- Exact polynomial identity for `‖forwardEulerAmp (-λ g_1(θ))‖^2` in `1 - cos θ`. -/
theorem norm_sq_forwardEulerAmp_fourierSymbol1 (lam θ : ℝ) :
    ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol1 θ)‖ ^ 2 =
      1 - 2 * lam * (1 - lam) * (1 - Real.cos θ) := by
  rw [complex_norm_sq_eq, forwardEulerAmp_apply]
  simp only [neg_mul, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
    Complex.neg_im, Complex.mul_im, add_zero, zero_add, fourierSymbol1_re, fourierSymbol1_im]
  linear_combination (lam ^ 2) * Real.sin_sq_add_cos_sq θ

/-- Explicit instability witness (`θ = π`) for forward Euler with `δ_x^1` when `1 < λ`. -/
theorem forwardEulerAmp_fourierSymbol1_unstable_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ∃ θ : ℝ, 1 < ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol1 θ)‖ := by
  refine ⟨Real.pi, ?_⟩
  rw [complex_one_lt_norm_iff_sq, norm_sq_forwardEulerAmp_fourierSymbol1, Real.cos_pi]; nlinarith
/-- Necessary and sufficient CFL condition `λ ≤ 1` for forward Euler with `δ_x^1` (`0 ≤ λ`). -/
theorem forwardEulerAmp_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol1 θ)‖ ≤ 1) ↔ lam ≤ 1 := by
  constructor
  · intro h; by_contra hgt
    obtain ⟨θ, hθ⟩ := forwardEulerAmp_fourierSymbol1_unstable_of_one_lt (lt_of_not_ge hgt)
    exact (not_lt_of_ge (h θ)) hθ
  · intro hle θ
    rw [complex_norm_le_one_iff_sq, norm_sq_forwardEulerAmp_fourierSymbol1]
    have hcos : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hprod : 0 ≤ 2 * lam * (1 - lam) * (1 - Real.cos θ) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) hcos
    linarith

/-- Exact polynomial identity for `‖forwardEulerAmp (-λ g_2(θ))‖^2` in `u = 1 - cos θ`. -/
theorem norm_sq_forwardEulerAmp_fourierSymbol2 (lam θ : ℝ) :
    ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol2 θ)‖ ^ 2 =
      1 + lam * (1 - Real.cos θ) *
        (18 * lam + 3 * lam * (1 - Real.cos θ) - 4 * lam * (1 - Real.cos θ) ^ 2 -
          6 * (1 - Real.cos θ)) / 9 := by
  rw [complex_norm_sq_eq, forwardEulerAmp_apply]
  simp only [neg_mul, Complex.add_re, Complex.one_re, Complex.neg_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.one_im,
    Complex.neg_im, Complex.mul_im, add_zero, zero_add, fourierSymbol2_re, fourierSymbol2_im]
  linear_combination (lam ^ 2 * (4 - Real.cos θ) ^ 2 / 9) * Real.sin_sq_add_cos_sq θ

/-- For every `0 < λ`, forward Euler coupled with `δ_x^2` violates `‖G‖ ≤ 1` at a low-wavenumber
mode `θ = arccos (1 - min 1 λ)`. -/
theorem forwardEulerAmp_fourierSymbol2_unstable_of_pos {lam : ℝ} (hlam : 0 < lam) :
    ∃ θ : ℝ, 1 < ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol2 θ)‖ := by
  let u : ℝ := min 1 lam
  have hu_pos : 0 < u := lt_min zero_lt_one hlam
  have hu_le_one : u ≤ 1 := min_le_left 1 lam
  have hu_le_lam : u ≤ lam := min_le_right 1 lam
  refine ⟨Real.arccos (1 - u), ?_⟩
  have hcos : Real.cos (Real.arccos (1 - u)) = 1 - u :=
    Real.cos_arccos (by linarith) (by linarith)
  rw [complex_one_lt_norm_iff_sq, norm_sq_forwardEulerAmp_fourierSymbol2, hcos,
    show 1 - (1 - u) = u by ring]
  have hbr : 0 < 18 * lam + 3 * lam * u - 4 * lam * u ^ 2 - 6 * u := by
    have hu2 : u ^ 2 ≤ u := by nlinarith
    have h1 : lam * u ^ 2 ≤ lam * u := mul_le_mul_of_nonneg_left hu2 hlam.le
    have h2 : lam * u ≤ lam := mul_le_of_le_one_right hlam.le hu_le_one
    linarith
  have hpos : 0 < lam * u * (18 * lam + 3 * lam * u - 4 * lam * u ^ 2 - 6 * u) / 9 :=
    div_pos (mul_pos (mul_pos hlam hu_pos) hbr) (by norm_num)
  linarith
/-- Unconditional instability of forward Euler with `δ_x^2`: for `0 ≤ λ`, stability holds across
all wavenumbers `θ` if and only if `λ = 0`. -/
theorem forwardEulerAmp_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol2 θ)‖ ≤ 1) ↔ lam = 0 := by
  constructor
  · intro h
    rcases eq_or_lt_of_le hlam with rfl | hpos
    · rfl
    · obtain ⟨θ, hθ⟩ := forwardEulerAmp_fourierSymbol2_unstable_of_pos hpos
      exact absurd hθ (not_lt_of_ge (h θ))
  · rintro rfl θ; simp

/-- For every `λ ≠ 0`, forward Euler coupled with `δ_x^4` is unstable at `θ = π / 2`. -/
theorem forwardEulerAmp_fourierSymbol4_unstable_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ θ : ℝ, 1 < ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol4 θ)‖ := by
  refine ⟨Real.pi / 2, ?_⟩
  have hval : -(lam : ℂ) * fourierSymbol4 (Real.pi / 2) =
      Complex.I * ((-(4 / 3 * lam) : ℝ) : ℂ) := by
    rw [fourierSymbol4_apply, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two,
      Real.sin_pi]
    push_cast; ring
  rw [complex_one_lt_norm_iff_sq, hval, norm_sq_forwardEulerAmp_mul_I]
  have hsq : 0 < lam ^ 2 := sq_pos_of_ne_zero hlam
  nlinarith
/-- Unconditional instability of forward Euler with `δ_x^4`: for `0 ≤ λ`, stability holds across
all wavenumbers `θ` if and only if `λ = 0`. -/
theorem forwardEulerAmp_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖forwardEulerAmp (-(lam : ℂ) * fourierSymbol4 θ)‖ ≤ 1) ↔ lam = 0 := by
  constructor
  · intro h; by_contra hne
    obtain ⟨θ, hθ⟩ := forwardEulerAmp_fourierSymbol4_unstable_of_ne_zero hne
    exact (not_lt_of_ge (h θ)) hθ
  · rintro rfl θ; simp

end FirstOrderStability

/-! ### Section 4.3.2: Second-Order Lobatto IIIC Implicit `ℒ²` Stability -/

section SecondOrderImplicitL2

private lemma one_fin2_01 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) 0 1 = 0 := Matrix.one_apply_ne Fin.zero_ne_one
private lemma one_fin2_10 {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 := Matrix.one_apply_ne Fin.zero_ne_one.symm
private lemma ext_fin2_matrix {R : Type*} {M N : Matrix (Fin 2) (Fin 2) R}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) : M = N := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Exact characteristic polynomial `det(I_2 - z A) = (z^2 - 2z + 2) / 2` of `lobattoIIIC2`. -/
theorem det_lobattoIIIC2_stabilityPencil (z : ℂ) :
    (lobattoIIIC2.stabilityPencil z).det = (z ^ 2 - 2 * z + 2) / 2 := by
  rw [Matrix.det_fin_two]
  simp only [ButcherTableau.stabilityPencil_apply, Matrix.one_apply_eq, one_fin2_01, one_fin2_10,
    lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11]
  push_cast; ring
/-- The denominator `z^2 - 2z + 2` of `lobattoIIIC2` never vanishes on the closed left half-plane
`Re(z) ≤ 0`. -/
theorem lobattoIIIC2_denom_ne_zero_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    z ^ 2 - 2 * z + 2 ≠ 0 := by
  intro h0
  have hsq : (z - 1) ^ 2 = -1 := by linear_combination h0
  have him := congrArg Complex.im hsq
  have hre := congrArg Complex.re hsq
  simp only [sq, Complex.mul_im, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero, Complex.neg_im] at him
  simp only [sq, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
    sub_zero, Complex.neg_re] at hre
  have hy0 : z.im = 0 := by nlinarith
  rw [hy0] at hre; nlinarith
/-- Non-vanishing of `(lobattoIIIC2.stabilityPencil z).det` on `Re(z) ≤ 0`. -/
theorem det_lobattoIIIC2_stabilityPencil_ne_zero_of_re_nonpos {z : ℂ} (hz : z.re ≤ 0) :
    (lobattoIIIC2.stabilityPencil z).det ≠ 0 := by
  rw [det_lobattoIIIC2_stabilityPencil]
  exact div_ne_zero (lobattoIIIC2_denom_ne_zero_of_re_nonpos hz) two_ne_zero

/-- Explicit `2 × 2` inverse of `lobattoIIIC2.stabilityPencil z = I_2 - z A` whenever
`z^2 - 2z + 2 ≠ 0`. -/
theorem inv_lobattoIIIC2_stabilityPencil {z : ℂ} (hz : z ^ 2 - 2 * z + 2 ≠ 0) :
    (lobattoIIIC2.stabilityPencil z)⁻¹ =
      (z ^ 2 - 2 * z + 2)⁻¹ •
        Matrix.of fun i j : Fin 2 ↦
          match i.1, j.1 with
          | 0, 0 => 2 - z
          | 0, 1 => -z
          | 1, 0 => z
          | 1, 1 => 2 - z
          | _, _ => 0 := by
  have hmul : (z ^ 2 - 2 * z + 2)⁻¹ * (z ^ 2 - 2 * z + 2) = 1 := inv_mul_cancel₀ hz
  refine Matrix.inv_eq_right_inv (ext_fin2_matrix ?_ ?_ ?_ ?_) <;>
    rw [Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [ButcherTableau.stabilityPencil_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Matrix.one_apply_eq, one_fin2_01, lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, smul_eq_mul]
    push_cast; linear_combination hmul
  · simp only [ButcherTableau.stabilityPencil_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Matrix.one_apply_eq, one_fin2_01, lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, smul_eq_mul]
    push_cast; ring
  · simp only [ButcherTableau.stabilityPencil_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Matrix.one_apply_eq, one_fin2_10, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11, smul_eq_mul]
    push_cast; ring
  · simp only [ButcherTableau.stabilityPencil_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
      Matrix.one_apply_eq, one_fin2_10, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11, smul_eq_mul]
    push_cast; linear_combination hmul

/-- Equivalence between the implicit Fourier stage equation `ŷ = ŷ_0 + z A ŷ` and the inverted
system `ŷ = (I_2 - z A)⁻¹ ŷ_0` for `lobattoIIIC2`. -/
theorem lobattoIIIC2_fourier_stage_eq_iff {z : ℂ} (hz : z ^ 2 - 2 * z + 2 ≠ 0)
    (y₀ y : Fin 2 → ℂ) :
    y = y₀ + z • (lobattoIIIC2.complexMatrix *ᵥ y) ↔
      y = (lobattoIIIC2.stabilityPencil z)⁻¹ *ᵥ y₀ := by
  have hdet : IsUnit (lobattoIIIC2.stabilityPencil z).det := by
    rw [det_lobattoIIIC2_stabilityPencil]; exact (div_ne_zero hz two_ne_zero).isUnit
  have hpencil : ∀ v : Fin 2 → ℂ,
      lobattoIIIC2.stabilityPencil z *ᵥ v = v - z • (lobattoIIIC2.complexMatrix *ᵥ v) := fun v ↦ by
    rw [ButcherTableau.stabilityPencil_def, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec]
  constructor
  · intro hy
    have h1 : lobattoIIIC2.stabilityPencil z *ᵥ y = y₀ := by
      rw [hpencil]; ext i; have hi := congr_fun hy i
      simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linear_combination hi
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  · intro hy
    have h1 : lobattoIIIC2.stabilityPencil z *ᵥ y = y₀ := by
      rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    rw [hpencil] at h1; ext i; have hi := congr_fun h1 i
    simp only [Pi.sub_apply, Pi.add_apply] at hi ⊢; linear_combination hi

/-- Summing the last row of `(lobattoIIIC2.stabilityPencil z)⁻¹` gives `2 / (z^2 - 2z + 2)`. -/
theorem sum_lastRow_inv_lobattoIIIC2_stabilityPencil {z : ℂ} (hz : z ^ 2 - 2 * z + 2 ≠ 0) :
    (∑ j : Fin 2, (lobattoIIIC2.stabilityPencil z)⁻¹ 1 j) = 2 / (z ^ 2 - 2 * z + 2) := by
  rw [inv_lobattoIIIC2_stabilityPencil hz, Fin.sum_univ_two]
  simp only [Matrix.smul_apply, Matrix.of_apply, Fin.val_one, Fin.val_zero, smul_eq_mul]
  rw [eq_div_iff hz]; linear_combination 2 * (inv_mul_cancel₀ hz)
/-- Explicit `(0, 2)`-Padé rational formula `R(z) = 2 / (z^2 - 2z + 2)` for
`lobattoIIIC2.stabilityFunction`. -/
theorem lobattoIIIC2_stabilityFunction {z : ℂ} (hz : z ^ 2 - 2 * z + 2 ≠ 0) :
    lobattoIIIC2.stabilityFunction z = 2 / (z ^ 2 - 2 * z + 2) := by
  have hdet : (lobattoIIIC2.stabilityPencil z).det ≠ 0 := by
    rw [det_lobattoIIIC2_stabilityPencil]; exact div_ne_zero hz two_ne_zero
  rw [lobattoIIIC2.stabilityFunction_of_det_ne_zero hdet, inv_lobattoIIIC2_stabilityPencil hz]
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ButcherTableau.complexWeights_apply,
    lobattoIIIC2_weights, Matrix.smul_apply, Matrix.of_apply, Fin.val_zero, Fin.val_one,
    Pi.one_apply, smul_eq_mul, mul_one]
  push_cast; rw [eq_div_iff hz]; linear_combination (2 * z - z ^ 2) * (inv_mul_cancel₀ hz)
/-- Because `lobattoIIIC2` is stiffly accurate with `c_1 = 1`, its Runge–Kutta `stabilityFunction`
agrees with the sum of the last row of `(I_2 - z A)⁻¹`. -/
theorem lobattoIIIC2_stabilityFunction_eq_sum_lastRow {z : ℂ} (hz : z ^ 2 - 2 * z + 2 ≠ 0) :
    lobattoIIIC2.stabilityFunction z = ∑ j : Fin 2, (lobattoIIIC2.stabilityPencil z)⁻¹ 1 j := by
  rw [lobattoIIIC2_stabilityFunction hz, sum_lastRow_inv_lobattoIIIC2_stabilityPencil hz]

/-- `lobattoIIIC2` is algebraically stable (`b_i = 1/2 ≥ 0` and
`xᵀ M x = (x_0 - x_1)^2 / 4 ≥ 0`). -/
theorem lobattoIIIC2_isAlgebraicallyStable : lobattoIIIC2.IsAlgebraicallyStable := by
  rw [ButcherTableau.isAlgebraicallyStable_iff]
  refine ⟨fun i ↦ by rw [lobattoIIIC2_weights]; norm_num, ?_⟩
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨lobattoIIIC2.isHermitian_burrageButcherMatrix,
    fun x ↦ ?_⟩
  have hquad : dotProduct x (lobattoIIIC2.burrageButcherMatrix *ᵥ x) =
      (1 / 4 : ℝ) * (x 0 - x 1) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two,
      ButcherTableau.burrageButcherMatrix_apply, lobattoIIIC2_weights, lobattoIIIC2_matrix_00,
      lobattoIIIC2_matrix_01, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11]
    ring
  rw [star_trivial, hquad]; positivity
/-- `lobattoIIIC2` is $A$-stable (`det(I_2 - z A) ≠ 0` and `‖R(z)‖ ≤ 1` for all `Re(z) ≤ 0`). -/
theorem lobattoIIIC2_isAStable : lobattoIIIC2.IsAStable :=
  lobattoIIIC2_isAlgebraicallyStable.isAStable fun _ hz ↦
    det_lobattoIIIC2_stabilityPencil_ne_zero_of_re_nonpos hz
/-- `lobattoIIIC2` is $L$-stable ($A$-stable and stiffly accurate with `det(A) = 1/2 ≠ 0`, hence
`R(z) → 0` as `‖z‖ → ∞`). -/
theorem lobattoIIIC2_isLStable : lobattoIIIC2.IsLStable := by
  refine ⟨lobattoIIIC2_isAStable, lobattoIIIC2.tendsto_stabilityFunction_cobounded_zero ?_ ?_⟩
  · rw [Matrix.det_fin_two]; norm_num
  · exact ⟨1, fun j ↦ by fin_cases j <;> rfl⟩

private lemma neg_mul_re_nonpos {lam : ℝ} (hlam : 0 ≤ lam) {g : ℂ} (hg : 0 ≤ g.re) :
    (-(lam : ℂ) * g).re ≤ 0 := by
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  nlinarith

/-- Unconditional CFL stability of the implicit `ℒ²` `lobattoIIIC2` transport scheme with
`δ_x^1` (`0 ≤ λ`). -/
theorem lobattoIIIC2_fourierSymbol1_unconditionally_stable {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖lobattoIIIC2.stabilityFunction (-(lam : ℂ) * fourierSymbol1 θ)‖ ≤ 1 :=
  (lobattoIIIC2_isAStable _ (neg_mul_re_nonpos hlam (fourierSymbol1_re_nonneg θ))).2
/-- Unconditional CFL stability of the implicit `ℒ²` `lobattoIIIC2` transport scheme with
`δ_x^2` (`0 ≤ λ`). -/
theorem lobattoIIIC2_fourierSymbol2_unconditionally_stable {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖lobattoIIIC2.stabilityFunction (-(lam : ℂ) * fourierSymbol2 θ)‖ ≤ 1 :=
  (lobattoIIIC2_isAStable _ (neg_mul_re_nonpos hlam (fourierSymbol2_re_nonneg θ))).2
/-- Unconditional CFL stability of the implicit `ℒ²` `lobattoIIIC2` transport scheme with
`δ_x^4` (`0 ≤ λ`). -/
theorem lobattoIIIC2_fourierSymbol4_unconditionally_stable {lam : ℝ} (hlam : 0 ≤ lam) (θ : ℝ) :
    ‖lobattoIIIC2.stabilityFunction (-(lam : ℂ) * fourierSymbol4 θ)‖ ≤ 1 :=
  (lobattoIIIC2_isAStable _ (neg_mul_re_nonpos hlam (fourierSymbol4_re_nonneg θ))).2

end SecondOrderImplicitL2

/-! ### Section 4.3.2: Second-Order Deferred Correction (`M = 2`) Amplification and CFL Bounds -/

section SecondOrderDeC

/-- Linear transport deferred correction matrix polynomial `∑_{k=0}^M z^k A^k` of a Butcher
tableau `T` after `M` DeC iterations at Fourier variable `z = -λ g`. -/
noncomputable def decTransportMatrix {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    Matrix (Fin s) (Fin s) ℂ :=
  ∑ k ∈ Finset.range (M + 1), z ^ k • T.complexMatrix ^ k
lemma decTransportMatrix_def {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    decTransportMatrix T M z = ∑ k ∈ Finset.range (M + 1), z ^ k • T.complexMatrix ^ k := by rfl
@[simp, grind =] lemma decTransportMatrix_zero {s : ℕ} (T : ButcherTableau s) (z : ℂ) :
    decTransportMatrix T 0 z = 1 := by simp [decTransportMatrix]
@[simp, grind =] lemma decTransportMatrix_succ {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    decTransportMatrix T (M + 1) z =
      decTransportMatrix T M z + z ^ (M + 1) • T.complexMatrix ^ (M + 1) := by
  simp [decTransportMatrix, Finset.sum_range_succ]
/-- Horner-form recurrence `D_{M+1}(z) = I_s + z A D_M(z)` for `decTransportMatrix`. -/
lemma decTransportMatrix_succ_eq_one_add {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    decTransportMatrix T (M + 1) z = 1 + z • (T.complexMatrix * decTransportMatrix T M z) := by
  rw [decTransportMatrix_def, decTransportMatrix_def, Finset.sum_range_succ', pow_zero, pow_zero,
    one_smul, add_comm, Matrix.mul_sum, Finset.smul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [pow_succ', pow_succ', Matrix.mul_smul, smul_smul]

/-- Fourier-space DeC stage iteration `y^{(0)} = y_0`, `y^{(p+1)} = y_0 + z A y^{(p)}`. -/
noncomputable def decTransportIter {s : ℕ} (T : ButcherTableau s) (z : ℂ) (y₀ : Fin s → ℂ) :
    ℕ → Fin s → ℂ
  | 0 => y₀
  | p + 1 => y₀ + z • (T.complexMatrix *ᵥ decTransportIter T z y₀ p)
lemma decTransportIter_def {s : ℕ} (T : ButcherTableau s) (z : ℂ) (y₀ : Fin s → ℂ) (p : ℕ) :
    decTransportIter T z y₀ p =
      match p with
      | 0 => y₀
      | q + 1 => y₀ + z • (T.complexMatrix *ᵥ decTransportIter T z y₀ q) := by
  cases p <;> rfl
@[simp, grind =] lemma decTransportIter_zero {s : ℕ} (T : ButcherTableau s) (z : ℂ)
    (y₀ : Fin s → ℂ) : decTransportIter T z y₀ 0 = y₀ := by rfl
@[simp, grind =] lemma decTransportIter_succ {s : ℕ} (T : ButcherTableau s) (z : ℂ)
    (y₀ : Fin s → ℂ) (p : ℕ) :
    decTransportIter T z y₀ (p + 1) = y₀ + z • (T.complexMatrix *ᵥ decTransportIter T z y₀ p) :=
  by rfl

/-- Closed-form matrix-polynomial evaluation `y^{(M)} = decTransportMatrix T M z *ᵥ y_0` of the
Fourier DeC stage iteration. -/
theorem decTransportIter_eq_mulVec {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ)
    (y₀ : Fin s → ℂ) :
    decTransportIter T z y₀ M = decTransportMatrix T M z *ᵥ y₀ := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [decTransportIter_succ, ih, decTransportMatrix_succ_eq_one_add, Matrix.add_mulVec,
      Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec]
/-- Unit-stage specialization `decTransportIter T z 1 M = decTransportMatrix T M z *ᵥ 1`. -/
theorem decTransportIter_one_eq_mulVec_one {s : ℕ} (T : ButcherTableau s) (M : ℕ) (z : ℂ) :
    decTransportIter T z 1 M = decTransportMatrix T M z *ᵥ 1 :=
  decTransportIter_eq_mulVec T M z 1
/-- Any finite stage sequence `y^{(0)}, ..., y^{(M)}` satisfying `y^{(0)} = y_0` and
`y^{(p+1)} = y_0 + z A y^{(p)}` for `p < M` evaluates at `M` to
`decTransportMatrix T M z *ᵥ y_0`. -/
theorem decTransport_recurrence_eq_mulVec {s : ℕ} (T : ButcherTableau s) {M : ℕ} {z : ℂ}
    {y₀ : Fin s → ℂ} {y : ℕ → Fin s → ℂ} (h0 : y 0 = y₀)
    (hstep : ∀ p < M, y (p + 1) = y₀ + z • (T.complexMatrix *ᵥ y p)) :
    y M = decTransportMatrix T M z *ᵥ y₀ := by
  suffices h : ∀ p ≤ M, y p = decTransportIter T z y₀ p by
    rw [h M le_rfl, decTransportIter_eq_mulVec]
  intro p hp
  induction p with
  | zero => simpa using h0
  | succ p ih =>
    rw [hstep p (Nat.lt_of_succ_le hp), ih (Nat.le_of_succ_le hp), decTransportIter_succ]

private lemma decTransportMatrix_one {s : ℕ} (T : ButcherTableau s) (z : ℂ) :
    decTransportMatrix T 1 z = 1 + z • T.complexMatrix := by
  rw [decTransportMatrix_succ, decTransportMatrix_zero, pow_one, pow_one]
private lemma decTransportMatrix_two {s : ℕ} (T : ButcherTableau s) (z : ℂ) :
    decTransportMatrix T 2 z =
      1 + z • T.complexMatrix + z ^ 2 • (T.complexMatrix * T.complexMatrix) := by
  rw [decTransportMatrix_succ, decTransportMatrix_one, pow_two T.complexMatrix]

/-- Explicit `2 × 2` matrix formula for `I_2 + z A + z^2 A^2` on `lobattoIIIC2`. -/
theorem decTransportMatrix_lobattoIIIC2_two (z : ℂ) :
    decTransportMatrix lobattoIIIC2 2 z =
      Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => 1 + z / 2
        | 0, 1 => -(z + z ^ 2) / 2
        | 1, 0 => (z + z ^ 2) / 2
        | 1, 1 => 1 + z / 2
        | _, _ => 0 := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_ <;> rw [decTransportMatrix_two]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_zero, Matrix.one_apply_eq, ButcherTableau.complexMatrix_apply,
      lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, lobattoIIIC2_matrix_10, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, one_fin2_01, ButcherTableau.complexMatrix_apply,
      lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, lobattoIIIC2_matrix_11, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, one_fin2_10, ButcherTableau.complexMatrix_apply,
      lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_one, Matrix.one_apply_eq, ButcherTableau.complexMatrix_apply,
      lobattoIIIC2_matrix_01, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11, smul_eq_mul]
    push_cast; ring
/-- Explicit `2 × 2` matrix formula for `I_2 + z A + z^2 A^2` on `lobattoIIIA2`. -/
theorem decTransportMatrix_lobattoIIIA2_two (z : ℂ) :
    decTransportMatrix lobattoIIIA2 2 z =
      Matrix.of fun i j : Fin 2 ↦
        match i.1, j.1 with
        | 0, 0 => 1
        | 0, 1 => 0
        | 1, 0 => (2 * z + z ^ 2) / 4
        | 1, 1 => 1 + z / 2 + z ^ 2 / 4
        | _, _ => 0 := by
  refine ext_fin2_matrix ?_ ?_ ?_ ?_ <;> rw [decTransportMatrix_two]
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_zero, Matrix.one_apply_eq, ButcherTableau.complexMatrix_apply,
      lobattoIIIA2_matrix_00, lobattoIIIA2_matrix_01, lobattoIIIA2_matrix_10, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, one_fin2_01, ButcherTableau.complexMatrix_apply,
      lobattoIIIA2_matrix_00, lobattoIIIA2_matrix_01, lobattoIIIA2_matrix_11, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_zero, Fin.val_one, one_fin2_10, ButcherTableau.complexMatrix_apply,
      lobattoIIIA2_matrix_00, lobattoIIIA2_matrix_10, lobattoIIIA2_matrix_11, smul_eq_mul]
    push_cast; ring
  · simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Fin.val_one, Matrix.one_apply_eq, ButcherTableau.complexMatrix_apply,
      lobattoIIIA2_matrix_01, lobattoIIIA2_matrix_10, lobattoIIIA2_matrix_11, smul_eq_mul]
    push_cast; ring

/-- One DeC iteration (`M = 1`) of `lobattoIIIC2` has last-row amplification `1 + z`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_one (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 1 z 1 j) = forwardEulerAmp z := by
  rw [decTransportMatrix_one, Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, one_fin2_10, Matrix.one_apply_eq,
    ButcherTableau.complexMatrix_apply, lobattoIIIC2_matrix_10, lobattoIIIC2_matrix_11,
    smul_eq_mul, forwardEulerAmp_apply]
  push_cast; ring
/-- One DeC iteration (`M = 1`) of `lobattoIIIA2` has last-row amplification `1 + z`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA2_one (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 1 z 1 j) = forwardEulerAmp z := by
  rw [decTransportMatrix_one, Fin.sum_univ_two]
  simp only [Matrix.add_apply, Matrix.smul_apply, one_fin2_10, Matrix.one_apply_eq,
    ButcherTableau.complexMatrix_apply, lobattoIIIA2_matrix_10, lobattoIIIA2_matrix_11,
    smul_eq_mul, forwardEulerAmp_apply]
  push_cast; ring
/-- Two DeC iterations (`M = 2`) of `lobattoIIIC2` have last-row amplification `1 + z + z^2 / 2`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_two (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 2 z 1 j) = 1 + z + z ^ 2 / 2 := by
  rw [decTransportMatrix_lobattoIIIC2_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Fin.val_one, Fin.val_zero]; ring
/-- The last-row amplification of `decTransportMatrix lobattoIIIC2 2 z` equals
`Dahlquist.expTaylorPoly 2 z`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_two_eq_expTaylorPoly (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 2 z 1 j) = Dahlquist.expTaylorPoly 2 z := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_two]
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring
/-- Three DeC iterations (`M = 3`) of `lobattoIIIC2` retain the exact same last-row amplification
`Dahlquist.expTaylorPoly 2 z` (`(A^3 1)_1 = 0`). -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_three_eq_expTaylorPoly (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 3 z 1 j) = Dahlquist.expTaylorPoly 2 z := by
  rw [decTransportMatrix_succ, Fin.sum_univ_two]
  have h2 := sum_lastRow_decTransportMatrix_lobattoIIIC2_two_eq_expTaylorPoly z
  rw [Fin.sum_univ_two] at h2
  have hA3 : (lobattoIIIC2.complexMatrix ^ 3) 1 0 + (lobattoIIIC2.complexMatrix ^ 3) 1 1 = 0 := by
    rw [show (3 : ℕ) = 2 + 1 from rfl, pow_succ, sq]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ButcherTableau.complexMatrix_apply,
      lobattoIIIC2_matrix_00, lobattoIIIC2_matrix_01, lobattoIIIC2_matrix_10,
      lobattoIIIC2_matrix_11]
    push_cast; ring
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination h2 + z ^ 3 * hA3
/-- The last-row amplification of `decTransportMatrix lobattoIIIA2 2 z` also equals
`Dahlquist.expTaylorPoly 2 z`. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2 z 1 j) = Dahlquist.expTaylorPoly 2 z := by
  rw [decTransportMatrix_lobattoIIIA2_two, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Fin.val_one, Fin.val_zero, Dahlquist.expTaylorPoly_succ,
    Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring
/-- `M = 2` DeC iterations of second-order Lobatto IIIC and Lobatto IIIA yield identical Fourier
amplification factors. -/
theorem sum_lastRow_decTransportMatrix_lobattoIIIC2_eq_lobattoIIIA2_two (z : ℂ) :
    (∑ j : Fin 2, decTransportMatrix lobattoIIIC2 2 z 1 j) =
      ∑ j : Fin 2, decTransportMatrix lobattoIIIA2 2 z 1 j := by
  rw [sum_lastRow_decTransportMatrix_lobattoIIIC2_two_eq_expTaylorPoly,
    sum_lastRow_decTransportMatrix_lobattoIIIA2_two_eq_expTaylorPoly]

private lemma expTaylorPoly_two_eval (z : ℂ) :
    Dahlquist.expTaylorPoly 2 z = 1 + z + z ^ 2 / 2 := by
  simp only [Dahlquist.expTaylorPoly_succ, Dahlquist.expTaylorPoly_zero, Nat.factorial]
  push_cast; ring
private lemma norm_sq_expTaylorPoly_two (z : ℂ) :
    ‖Dahlquist.expTaylorPoly 2 z‖ ^ 2 =
      (1 + z.re + (z.re ^ 2 - z.im ^ 2) / 2) ^ 2 + (z.im * (1 + z.re)) ^ 2 := by
  rw [expTaylorPoly_two_eval, show 1 + z + z ^ 2 / 2 = 1 + z + ((1 / 2 : ℝ) : ℂ) * (z * z) by
    push_cast; ring, complex_norm_sq_eq]
  have hre : (1 + z + ((1 / 2 : ℝ) : ℂ) * (z * z)).re = 1 + z.re + (z.re ^ 2 - z.im ^ 2) / 2 := by
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]; ring
  have him : (1 + z + ((1 / 2 : ℝ) : ℂ) * (z * z)).im = z.im * (1 + z.re) := by
    simp only [Complex.add_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, zero_add]; ring
  rw [hre, him]

/-- Squared modulus `‖1 + i y - y^2 / 2‖^2 = 1 + y^4 / 4` of `Dahlquist.expTaylorPoly 2` along
the imaginary axis `z = i y`. -/
theorem norm_sq_expTaylorPoly_two_mul_I (y : ℝ) :
    ‖Dahlquist.expTaylorPoly 2 (Complex.I * (y : ℂ))‖ ^ 2 = 1 + y ^ 4 / 4 := by
  rw [norm_sq_expTaylorPoly_two]
  simp only [Complex.mul_re, Complex.I_re, zero_mul, Complex.I_im, one_mul, Complex.ofReal_im,
    sub_zero, Complex.mul_im, Complex.ofReal_re, add_zero]; ring
/-- Exact polynomial identity in `u = 1 - cos θ` for `‖Dahlquist.expTaylorPoly 2 (-λ g_1(θ))‖^2`. -/
theorem norm_sq_expTaylorPoly_two_fourierSymbol1 (lam θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol1 θ)‖ ^ 2 =
      1 + lam * (1 - Real.cos θ) * ((1 - Real.cos θ) * lam * (2 - 2 * lam + lam ^ 2) - 2) := by
  rw [norm_sq_expTaylorPoly_two]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.neg_im, Complex.mul_im, add_zero, fourierSymbol1_re,
    fourierSymbol1_im]
  linear_combination (lam ^ 3 * (lam * Real.cos θ ^ 2 - 4 * lam * Real.cos θ + 4 * Real.cos θ +
    lam * Real.sin θ ^ 2 + 3 * lam - 4) / 4) * Real.sin_sq_add_cos_sq θ

/-- Instability witness (`θ = π`) for second-order DeC (`M = 2`) with `δ_x^1` when `1 < λ`. -/
theorem dec2_fourierSymbol1_unstable_of_one_lt {lam : ℝ} (hlam : 1 < lam) :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol1 θ)‖ := by
  refine ⟨Real.pi, ?_⟩
  rw [complex_one_lt_norm_iff_sq, norm_sq_expTaylorPoly_two_fourierSymbol1, Real.cos_pi]
  have hfac : lam * (1 - (-1)) * ((1 - (-1)) * lam * (2 - 2 * lam + lam ^ 2) - 2) =
      4 * lam * (lam - 1) * ((lam - 1 / 2) ^ 2 + 3 / 4) := by ring
  rw [hfac]
  have hpos : 0 < 4 * lam * (lam - 1) * ((lam - 1 / 2) ^ 2 + 3 / 4) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith
/-- Necessary and sufficient CFL condition `λ ≤ 1` for second-order DeC (`M = 2`) with `δ_x^1`
(`0 ≤ λ`). -/
theorem dec2_fourierSymbol1_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol1 θ)‖ ≤ 1) ↔ lam ≤ 1 := by
  constructor
  · intro h; by_contra hgt
    obtain ⟨θ, hθ⟩ := dec2_fourierSymbol1_unstable_of_one_lt (lt_of_not_ge hgt)
    exact (not_lt_of_ge (h θ)) hθ
  · intro hle θ
    rw [complex_norm_le_one_iff_sq, norm_sq_expTaylorPoly_two_fourierSymbol1]
    let u : ℝ := 1 - Real.cos θ
    have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.cos_le_one θ]
    have hu2 : 0 ≤ 2 - u := by dsimp [u]; linarith [Real.neg_one_le_cos θ]
    have h1lam : 0 ≤ 1 - lam := by linarith
    have hnonneg : 0 ≤ (2 - u) * lam * (1 + (1 - lam) ^ 2) +
        2 * (1 - lam) * ((lam - 1 / 2) ^ 2 + 3 / 4) := by positivity
    have hident : u * lam * (2 - 2 * lam + lam ^ 2) - 2 =
        -((2 - u) * lam * (1 + (1 - lam) ^ 2) +
          2 * (1 - lam) * ((lam - 1 / 2) ^ 2 + 3 / 4)) := by ring
    have hprod : lam * u * (u * lam * (2 - 2 * lam + lam ^ 2) - 2) ≤ 0 := by
      rw [hident]; nlinarith [mul_nonneg hlam hu0]
    dsimp [u] at hprod; linarith

private def dec2Symbol2Quartic (lam u : ℝ) : ℝ :=
  lam ^ 3 * (16 * u ^ 4 - 24 * u ^ 3 - 135 * u ^ 2 + 108 * u + 324) +
    lam ^ 2 * (48 * u ^ 3 - 36 * u ^ 2 - 216 * u) + 72 * lam * u ^ 2 - 216
private lemma norm_sq_expTaylorPoly_two_fourierSymbol2_eq (lam θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol2 θ)‖ ^ 2 =
      1 + lam * (1 - Real.cos θ) ^ 2 * dec2Symbol2Quartic lam (1 - Real.cos θ) / 324 := by
  rw [norm_sq_expTaylorPoly_two]
  simp only [neg_mul, Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.neg_im, Complex.mul_im, add_zero, fourierSymbol2_re,
    fourierSymbol2_im, dec2Symbol2Quartic]
  set c : ℝ := Real.cos θ
  set s : ℝ := Real.sin θ
  linear_combination (lam ^ 3 * (c - 4) ^ 2 * (lam * c ^ 4 + lam * c ^ 2 * s ^ 2 -
    3 * lam * c ^ 2 - 12 * c ^ 2 - 8 * lam * c * s ^ 2 - 16 * lam * c + 24 * c +
    16 * lam * s ^ 2 + 18 * lam - 12) / 324) * Real.sin_sq_add_cos_sq θ
private lemma dec2Symbol2Quartic_nonpos {lam u : ℝ} (hlam : 0 ≤ lam) (hcube : 3 * lam ^ 3 ≤ 2)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2) : dec2Symbol2Quartic lam u ≤ 0 := by
  have h89 : 0 ≤ 8 - 9 * lam := by
    by_contra hlt
    have hc : (8 : ℝ) ^ 3 < (9 * lam) ^ 3 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    linarith
  have h2u : 0 ≤ 2 - u := by linarith
  have h4u2 : 0 ≤ 4 - u ^ 2 := by nlinarith
  have h2c : 0 ≤ 2 - 3 * lam ^ 3 := by linarith
  have hpos : 0 ≤
      lam ^ 3 * u ^ 2 * (16 * u * (2 - u) + 8 * (2 - u)) +
      lam ^ 2 * u * (48 * u * (2 - u) + 60 * (2 - u) + 12 * (8 - 9 * lam)) +
      (1 / 4 : ℝ) * (4 - u ^ 2) * (108 * (2 - 3 * lam ^ 3)) +
      (1 / 4 : ℝ) * u ^ 2 * (8 * ((5 * lam - 4) ^ 2 * ((19 / 25 : ℝ) * lam + 152 / 125) +
        (12 / 25 : ℝ) * lam + 943 / 125)) := by positivity
  have hident : dec2Symbol2Quartic lam u =
      -(lam ^ 3 * u ^ 2 * (16 * u * (2 - u) + 8 * (2 - u)) +
        lam ^ 2 * u * (48 * u * (2 - u) + 60 * (2 - u) + 12 * (8 - 9 * lam)) +
        (1 / 4 : ℝ) * (4 - u ^ 2) * (108 * (2 - 3 * lam ^ 3)) +
        (1 / 4 : ℝ) * u ^ 2 * (8 * ((5 * lam - 4) ^ 2 * ((19 / 25 : ℝ) * lam + 152 / 125) +
          (12 / 25 : ℝ) * lam + 943 / 125))) := by dsimp [dec2Symbol2Quartic]; ring
  linarith

/-- Whenever `2 < 3 λ^3`, second-order DeC (`M = 2`) coupled with `δ_x^2` violates `‖G‖ ≤ 1` at
an explicit low-wavenumber mode `θ = arccos (1 - u)`. -/
theorem dec2_fourierSymbol2_unstable_of_two_lt_three_cube {lam : ℝ} (hcube : 2 < 3 * lam ^ 3) :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol2 θ)‖ := by
  have hlam : 0 < lam := by
    by_contra hle; have hnp := le_of_not_gt hle
    have hc : lam ^ 3 ≤ 0 := by nlinarith [sq_nonneg lam]
    linarith
  let D : ℝ := 159 * lam ^ 3 + 252 * lam ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  let u : ℝ := min 1 (54 * (3 * lam ^ 3 - 2) / D)
  have hu_pos : 0 < u := lt_min zero_lt_one (div_pos (by linarith) hD)
  have hu_le_one : u ≤ 1 := min_le_left _ _
  have hu_le_div : u ≤ 54 * (3 * lam ^ 3 - 2) / D := min_le_right _ _
  refine ⟨Real.arccos (1 - u), ?_⟩
  have hcos : Real.cos (Real.arccos (1 - u)) = 1 - u :=
    Real.cos_arccos (by linarith) (by linarith)
  rw [complex_one_lt_norm_iff_sq, norm_sq_expTaylorPoly_two_fourierSymbol2_eq, hcos,
    show 1 - (1 - u) = u by ring]
  have huD : u * D ≤ 54 * (3 * lam ^ 3 - 2) := (le_div_iff₀ hD).mp hu_le_div
  have hQ_pos : 0 < dec2Symbol2Quartic lam u := by
    have hsplit : dec2Symbol2Quartic lam u = 108 * (3 * lam ^ 3 - 2) +
        (16 * lam ^ 3 * u ^ 4 + 108 * lam ^ 3 * u + 48 * lam ^ 2 * u ^ 3 + 72 * lam * u ^ 2) -
        u * (24 * lam ^ 3 * u ^ 2 + 135 * lam ^ 3 * u + 36 * lam ^ 2 * u + 216 * lam ^ 2) := by
      dsimp [dec2Symbol2Quartic]; ring
    have hpos_part : 0 ≤ 16 * lam ^ 3 * u ^ 4 + 108 * lam ^ 3 * u + 48 * lam ^ 2 * u ^ 3 +
        72 * lam * u ^ 2 := by positivity
    have hneg_part : 24 * lam ^ 3 * u ^ 2 + 135 * lam ^ 3 * u + 36 * lam ^ 2 * u + 216 * lam ^ 2 ≤
        D := by
      dsimp [D]
      have hu2 : u ^ 2 ≤ 1 := by nlinarith
      nlinarith [pow_pos hlam 3, sq_pos_of_pos hlam]
    have hu_neg := mul_le_mul_of_nonneg_left hneg_part hu_pos.le
    linarith
  have hterm : 0 < lam * u ^ 2 * dec2Symbol2Quartic lam u / 324 :=
    div_pos (mul_pos (mul_pos hlam (sq_pos_of_pos hu_pos)) hQ_pos) (by norm_num)
  linarith
/-- Sharp necessary and sufficient CFL condition `3 λ^3 ≤ 2` (`λ ≤ (2 / 3)^{1/3} ≈ 0.87358`) for
second-order DeC (`M = 2`) coupled with `δ_x^2` (`0 ≤ λ`). -/
theorem dec2_fourierSymbol2_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol2 θ)‖ ≤ 1) ↔
      3 * lam ^ 3 ≤ 2 := by
  constructor
  · intro h; by_contra hgt
    obtain ⟨θ, hθ⟩ := dec2_fourierSymbol2_unstable_of_two_lt_three_cube (lt_of_not_ge hgt)
    exact (not_lt_of_ge (h θ)) hθ
  · intro hcube θ
    rw [complex_norm_le_one_iff_sq, norm_sq_expTaylorPoly_two_fourierSymbol2_eq]
    have hu0 : 0 ≤ 1 - Real.cos θ := by linarith [Real.cos_le_one θ]
    have hu2 : 1 - Real.cos θ ≤ 2 := by linarith [Real.neg_one_le_cos θ]
    have hQ := dec2Symbol2Quartic_nonpos hlam hcube hu0 hu2
    have hterm : lam * (1 - Real.cos θ) ^ 2 * dec2Symbol2Quartic lam (1 - Real.cos θ) / 324 ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hlam (sq_nonneg _)) hQ) (by norm_num)
    linarith
/-- CFL stability of second-order DeC (`M = 2`) with `δ_x^2` for every `λ ∈ [0, 87 / 100]`
(`0.87`), including `λ = 4 / 5` (`0.8`). -/
theorem dec2_fourierSymbol2_stable_of_le_87_div_100 {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam : lam ≤ 87 / 100) (θ : ℝ) :
    ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol2 θ)‖ ≤ 1 := by
  have hc : lam ^ 3 ≤ (87 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hlam0 hlam 3
  exact (dec2_fourierSymbol2_stable_iff hlam0).mpr (by linarith) θ
/-- Instability of second-order DeC (`M = 2`) with `δ_x^2` at `λ = 88 / 100` (`0.88 > 0.87358`). -/
theorem dec2_fourierSymbol2_unstable_at_88_div_100 :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 2 (-((88 / 100 : ℝ) : ℂ) * fourierSymbol2 θ)‖ :=
  dec2_fourierSymbol2_unstable_of_two_lt_three_cube (by norm_num)

/-- For every `λ ≠ 0`, second-order DeC (`M = 2`) coupled with `δ_x^4` is unstable at
`θ = π / 2`. -/
theorem dec2_fourierSymbol4_unstable_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ θ : ℝ, 1 < ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol4 θ)‖ := by
  refine ⟨Real.pi / 2, ?_⟩
  have hval : -(lam : ℂ) * fourierSymbol4 (Real.pi / 2) =
      Complex.I * ((-(4 / 3 * lam) : ℝ) : ℂ) := by
    rw [fourierSymbol4_apply, show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two,
      Real.sin_pi]
    push_cast; ring
  rw [complex_one_lt_norm_iff_sq, hval, norm_sq_expTaylorPoly_two_mul_I]
  have hne : -(4 / 3 * lam) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (by norm_num) hlam)
  have hp4 : 0 < (-(4 / 3 * lam)) ^ 4 := Even.pow_pos (by decide) hne
  linarith
/-- Unconditional instability of second-order DeC (`M = 2`) with `δ_x^4`: for `0 ≤ λ`, stability
holds across all wavenumbers `θ` if and only if `λ = 0`. -/
theorem dec2_fourierSymbol4_stable_iff {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ θ : ℝ, ‖Dahlquist.expTaylorPoly 2 (-(lam : ℂ) * fourierSymbol4 θ)‖ ≤ 1) ↔ lam = 0 := by
  constructor
  · intro h; by_contra hne
    obtain ⟨θ, hθ⟩ := dec2_fourierSymbol4_unstable_of_ne_zero hne
    exact (not_lt_of_ge (h θ)) hθ
  · rintro rfl θ; simp

end SecondOrderDeC

end Papers.arxiv_2310_08356
