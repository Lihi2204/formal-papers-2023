module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka, "Synthetic
   aperture imaging of dispersive targets", arXiv:2303.03439 (v1),
   https://arxiv.org/abs/2303.03439v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2303_03439.Defs
public import Papers.arxiv_2303_03439.SphereScattering

import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Formalization Notes Counterexamples for Synthetic Aperture Imaging of Dispersive Targets

Compiling counterexamples and conditioning breakdown theorems demonstrating algebraic, sign,
index-direction, conjugation, polynomial, normalization, subscript-order, phase, wavenumber, and
fixed-aperture rank-1 conditioning discrepancies in `KimTsogka-2023-arXiv.tex`
(`arXiv:2303.03439v1`).

## Main declarations

- `Papers.arxiv_2303_03439.erratum_rescaling_counterexample`: counterexample to the rescaling
  identity in Equations (13)–(14) (`2π B / c` vs `c / (2π B)` and extra `sin θ` in `κ₀`).
- `Papers.arxiv_2303_03439.erratum_summation_by_parts_counterexample`: counterexample to the
  summation-by-parts sign in Equation (17).
- `Papers.arxiv_2303_03439.erratum_forward_diff_counterexample`: counterexample to the
  forward-difference definition `Δϱ_m = ϱ_{m+1} - ϱ_m` in Equation (18).
- `Papers.arxiv_2303_03439.erratum_alpha1_conjugate_counterexample`: counterexample to the
  missing complex conjugate in `α₁` in Equation (20).
- `Papers.arxiv_2303_03439.erratum_alpha2_cross_term_counterexample`: counterexample to the
  quadratic cross-term polynomial in `α₂` in Equation (21).
- `Papers.arxiv_2303_03439.erratum_multitarget_ikm_denom_counterexample`: counterexample to the
  spurious `‖x_n - y_1‖^2` numerator factor in `I^{KM}(y_1)` in Equation (28).
- `Papers.arxiv_2303_03439.erratum_multitarget_coupling_swap_counterexample`,
  `Papers.arxiv_2303_03439.erratum_multitarget_approx_swap_rcs_counterexample`:
  counterexamples to the swapped delay subscripts `Δτ̂_{q,p}^n` and `Δτ̃_{q,p}^n` in Equations (31)
  and (33) breaking Equation (30), Equation (32), and Equation (35) RCS recovery.
- `Papers.arxiv_2303_03439.erratum_multitarget_tilde_rho_counterexample`: counterexample to the
  phase sign and missing factor of `2` in `ϱ̃_q` in Equation (34).
- `Papers.arxiv_2303_03439.paperSphereTransmissionBC_forces_zero`,
  `Papers.arxiv_2303_03439.erratum_sphere_interior_wavenumber_counterexample`: counterexample to
  using exterior wavenumber `k₀` in `j_n(k₀ R)` instead of `k₁ = k₀ nRel` in Equation (37).
- `Papers.arxiv_2303_03439.erratum_multitarget_fixed_aperture_rank_one`: proof that along the
  fixed-aperture flight path `flightPathPos a L θ N` (`a` independent of `L`), for every `Q ≥ 2`
  the approximate coupling matrix `ã(L)` collapses to rank at most `1` as `L → ∞` (`det(ã(L)) → 0`)
  and fails uniform bounded invertibility `hinv`.

## Source correspondence

- `KimTsogka-2023-arXiv.tex` Section 4.1, Equations (13)–(21)
  (lines 491–568).
- `KimTsogka-2023-arXiv.tex` Section 5, Equations (28) and
  (31)–(35) (lines 343–344, 460–465, 791–870).
- `KimTsogka-2023-arXiv.tex` Appendix A, Equation (37)
  (lines 1011–1020).

## Formalization Notes

- Each theorem in this file witnesses a false identity or ill-conditioned asymptotic claim as
  printed in `KimTsogka-2023-arXiv.tex` (`arXiv:2303.03439v1`); the corrected formulas and
  conditional/scaled-aperture multi-target results are formalized in `Defs.lean`,
  `SingleTargetAsymptotics.lean`, `RangeShiftTaylor.lean`, `SingleAndMultiTargetRcs.lean`,
  `MultiTargetWitness.lean`, and `SphereScattering.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2303_03439

open Complex Real
open scoped Matrix

/-! ### 1. Rescaling of `a(y)` in Equations (13)–(14) (lines 491, 494, 504) -/

/-- The right-hand side `exp(i 2 κ₀ Y) A(Y)` with the paper's `κ₀ = k₀ sin θ c / (2π B)`
(Equation (13), line 494 and line 504). -/
noncomputable def paperRescaledRangeKernelRhs {M : ℕ} (ϱ : Fin M → ℂ)
    (k₀ B c θ Y : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * (k₀ * Real.sin θ * c / (2 * Real.pi * B)) * Y)) *
    rescaledRangeKernel ϱ Y

theorem paperRescaledRangeKernelRhs_def {M : ℕ} (ϱ : Fin M → ℂ) (k₀ B c θ Y : ℝ) :
    paperRescaledRangeKernelRhs ϱ k₀ B c θ Y =
      Complex.exp (Complex.I * (2 * (k₀ * Real.sin θ * c / (2 * Real.pi * B)) * Y)) *
        rescaledRangeKernel ϱ Y := rfl

private lemma im_exp_I_mul_ofReal (x : ℝ) :
    (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [mul_comm, ← Complex.cos_add_sin_I]
  simp [Complex.sin_ofReal_re]

/-- Counterexample to Equations (13)–(14) as printed (`a((2π B / (c sin θ)) Y) =
exp(i 2 κ₀ Y) A(Y)` with `κ₀ = k₀ sin θ c / (2π B)`): for `M = 2`, `ϱ ≡ 1`, `k₀ = 1`,
`B = 1 / (2π)`, `c = 2`, `θ = π / 6`, and `Y = π / 2`, the right-hand side vanishes while the
left-hand side has strictly positive imaginary part. -/
theorem erratum_rescaling_counterexample :
    let M : ℕ := 2
    let ϱ : Fin M → ℂ := fun _ ↦ 1
    let k₀ : ℝ := 1
    let B : ℝ := 1 / (2 * Real.pi)
    let c : ℝ := 2
    let θ : ℝ := Real.pi / 6
    let Y : ℝ := Real.pi / 2
    rangeKernel ϱ (wavenumberGrid k₀ B c M) θ (2 * Real.pi * B / (c * Real.sin θ) * Y) ≠
      paperRescaledRangeKernelRhs ϱ k₀ B c θ Y := by
  intro M ϱ k₀ B c θ Y h
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  have hrhs : paperRescaledRangeKernelRhs ϱ k₀ B c θ Y = 0 := by
    rw [paperRescaledRangeKernelRhs_def, rescaledRangeKernel_def, Fin.sum_univ_two]
    dsimp only [M, ϱ, Y]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_ofNat]
    have h0 : I * ((-1 + 2 * (0 : ℂ) / ((2 : ℂ) - 1)) * ↑(Real.pi / 2)) =
        ↑(-(Real.pi / 2)) * I := by
      push_cast; ring
    have h1 : I * ((-1 + 2 * (1 : ℂ) / ((2 : ℂ) - 1)) * ↑(Real.pi / 2)) =
        ↑(Real.pi / 2) * I := by
      push_cast; ring
    rw [h0, h1, one_mul, one_mul, ← Complex.cos_add_sin_I, ← Complex.cos_add_sin_I,
      Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hlhs_im :
      (rangeKernel ϱ (wavenumberGrid k₀ B c M) θ
        (2 * Real.pi * B / (c * Real.sin θ) * Y)).im =
        Real.sin (3 * Real.pi / 8) + Real.sin (5 * Real.pi / 8) := by
    rw [rangeKernel_def, Fin.sum_univ_two]
    dsimp only [M, ϱ, k₀, B, c, θ, Y]
    have hk0 : wavenumberGrid 1 (1 / (2 * Real.pi)) 2 2 0 = 3 / 4 := by
      rw [wavenumberGrid_def]; simp; field_simp [hpi]; norm_num
    have hk1 : wavenumberGrid 1 (1 / (2 * Real.pi)) 2 2 1 = 5 / 4 := by
      rw [wavenumberGrid_def]; simp; field_simp [hpi]; ring
    have hy : 2 * Real.pi * (1 / (2 * Real.pi)) / (2 * Real.sin (Real.pi / 6)) *
        (Real.pi / 2) = Real.pi / 2 := by
      rw [Real.sin_pi_div_six]; field_simp [hpi]
    rw [hk0, hk1, hy, Real.sin_pi_div_six, one_mul, one_mul]
    have ha0 : (2 : ℂ) * ↑(3 / 4 : ℝ) * ↑(Real.pi / 2) * ↑(1 / 2 : ℝ) =
        ↑(3 * Real.pi / 8) := by
      push_cast; ring
    have ha1 : (2 : ℂ) * ↑(5 / 4 : ℝ) * ↑(Real.pi / 2) * ↑(1 / 2 : ℝ) =
        ↑(5 * Real.pi / 8) := by
      push_cast; ring
    rw [ha0, ha1, Complex.add_im, im_exp_I_mul_ofReal, im_exp_I_mul_ofReal]
  have hpos1 : 0 < Real.sin (3 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hpos2 : 0 < Real.sin (5 * Real.pi / 8) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have him_eq := congr_arg Complex.im h
  rw [hrhs, Complex.zero_im, hlhs_im] at him_eq
  linarith

/-! ### 2. Summation-by-parts sign in Equation (17) (line 522) -/

/-- The right-hand side of Equation (17) as printed in `KimTsogka-2023-arXiv.tex` (line 522),
with a minus sign instead of a plus sign before the difference sum. -/
def paperSummationByPartsRhs {M : ℕ} (hM : 0 < M) (u v : Fin M → ℂ) : ℂ :=
  u ⟨0, hM⟩ * (∑ m : Fin M, v m) -
    ∑ r : Fin (M - 1),
      (u ⟨(r : ℕ) + 1, by omega⟩ - u ⟨(r : ℕ), by omega⟩) *
        ∑ m : Fin M, if (r : ℕ) + 1 ≤ (m : ℕ) then v m else 0

theorem paperSummationByPartsRhs_def {M : ℕ} (hM : 0 < M) (u v : Fin M → ℂ) :
    paperSummationByPartsRhs hM u v =
      u ⟨0, hM⟩ * (∑ m : Fin M, v m) -
        ∑ r : Fin (M - 1),
          (u ⟨(r : ℕ) + 1, by omega⟩ - u ⟨(r : ℕ), by omega⟩) *
            ∑ m : Fin M, if (r : ℕ) + 1 ≤ (m : ℕ) then v m else 0 := rfl

/-- Counterexample to Equation (17): for `M = 2` and `u = v = ![0, 1]`, the true inner product
is `1` whereas Equation (17) evaluates to `-1`. -/
theorem erratum_summation_by_parts_counterexample :
    let u : Fin 2 → ℂ := ![0, 1]
    let v : Fin 2 → ℂ := ![0, 1]
    (∑ m : Fin 2, u m * v m) ≠ paperSummationByPartsRhs (by omega : 0 < 2) u v := by
  intro u v h
  rw [paperSummationByPartsRhs_def] at h
  simp [u, v, Fin.sum_univ_two] at h
  norm_num at h

/-! ### 2a. Forward-difference index shift in Equation (18) (lines 526–530) -/

/-- Forward reflectivity difference `Δϱ_m = ϱ_{m+1} - ϱ_m` as printed in
`KimTsogka-2023-arXiv.tex` line 529, parameterized by an out-of-bounds terminal value `ϱNext`
for `m = M - 1` (with `ϱNext = 0` representing zero-padding). -/
def paperForwardReflectivityDiff {M : ℕ} (ϱ : Fin M → ℂ) (ϱNext : ℂ) (m : Fin M) : ℂ :=
  if h : (m : ℕ) + 1 < M then ϱ ⟨(m : ℕ) + 1, h⟩ - ϱ m else ϱNext - ϱ m

theorem paperForwardReflectivityDiff_def {M : ℕ} (ϱ : Fin M → ℂ) (ϱNext : ℂ) (m : Fin M) :
    paperForwardReflectivityDiff ϱ ϱNext m =
      if h : (m : ℕ) + 1 < M then ϱ ⟨(m : ℕ) + 1, h⟩ - ϱ m else ϱNext - ϱ m := rfl

/-- Right-hand side of Equation (18) as printed in `KimTsogka-2023-arXiv.tex` (lines 526–530),
evaluated using `paperForwardReflectivityDiff`. -/
noncomputable def paperRescaledRangeKernelForwardRhs {M : ℕ} (ϱ : Fin M → ℂ)
    (ϱNext : ℂ) (Y : ℝ) : ℂ :=
  ∑ m : Fin M,
    paperForwardReflectivityDiff ϱ ϱNext m *
      Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1))) *
      (dirichletRangeKernel M (m : ℕ) Y : ℂ)

theorem paperRescaledRangeKernelForwardRhs_def {M : ℕ} (ϱ : Fin M → ℂ) (ϱNext : ℂ) (Y : ℝ) :
    paperRescaledRangeKernelForwardRhs ϱ ϱNext Y =
      ∑ m : Fin M,
        paperForwardReflectivityDiff ϱ ϱNext m *
          Complex.exp (Complex.I * ((m : ℝ) * Y / ((M : ℝ) - 1))) *
          (dirichletRangeKernel M (m : ℕ) Y : ℂ) := rfl

/-- Counterexample to Equation (18) as printed with `Δϱ_m = ϱ_{m+1} - ϱ_m`: for `M = 2` and
`ϱ = ![1, 0]`, the zero-padded (`ϱNext = 0`) right-hand side at `Y = 0` evaluates to `-2` instead
of `A(0) = 1`, and no choice of the out-of-bounds terminal entry `ϱNext` matches `A(Y)`
simultaneously at `Y = 0` and `Y = π / 2`. -/
theorem erratum_forward_diff_counterexample :
    let ϱ : Fin 2 → ℂ := ![1, 0]
    rescaledRangeKernel ϱ 0 ≠ paperRescaledRangeKernelForwardRhs ϱ 0 0 ∧
    ∀ ϱNext : ℂ,
      rescaledRangeKernel ϱ 0 ≠ paperRescaledRangeKernelForwardRhs ϱ ϱNext 0 ∨
      rescaledRangeKernel ϱ (Real.pi / 2) ≠
        paperRescaledRangeKernelForwardRhs ϱ ϱNext (Real.pi / 2) := by
  intro ϱ
  have hA0 : rescaledRangeKernel ϱ 0 = 1 := by
    rw [rescaledRangeKernel_def, Fin.sum_univ_two]
    dsimp only [ϱ]
    simp
  have hF0 : ∀ ϱNext : ℂ, paperRescaledRangeKernelForwardRhs ϱ ϱNext 0 = -2 + ϱNext := by
    intro ϱNext
    rw [paperRescaledRangeKernelForwardRhs_def, Fin.sum_univ_two]
    simp only [paperForwardReflectivityDiff_def, dirichletRangeKernel_def]
    dsimp only [ϱ]
    norm_num
  have hApi : rescaledRangeKernel ϱ (Real.pi / 2) = -Complex.I := by
    rw [rescaledRangeKernel_def, Fin.sum_univ_two]
    dsimp only [ϱ]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat]
    push_cast
    have harg : Complex.I * ((-1 + 2 * (0 : ℂ) / ((2 : ℂ) - 1)) * ((Real.pi : ℂ) / 2)) =
        -((Real.pi : ℂ) / 2 * Complex.I) := by ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]
    ring
  have hFpi : ∀ ϱNext : ℂ,
      paperRescaledRangeKernelForwardRhs ϱ ϱNext (Real.pi / 2) = ϱNext * Complex.I := by
    intro ϱNext
    have hd0 : dirichletRangeKernel 2 0 (Real.pi / 2) = 0 := by
      rw [dirichletRangeKernel_def]
      norm_num [Real.sin_pi_div_two]
      simp [show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
    have hd1 : dirichletRangeKernel 2 1 (Real.pi / 2) = 1 := by
      rw [dirichletRangeKernel_def]
      norm_num [Real.sin_pi_div_two]
    have hexp : Complex.exp (Complex.I * ((1 : ℂ) * ((Real.pi : ℂ) / 2) / ((2 : ℂ) - 1))) =
        Complex.I := by
      have harg : Complex.I * ((1 : ℂ) * ((Real.pi : ℂ) / 2) / ((2 : ℂ) - 1)) =
          (Real.pi : ℂ) / 2 * Complex.I := by ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    rw [paperRescaledRangeKernelForwardRhs_def, Fin.sum_univ_two]
    simp only [Fin.val_zero, Fin.val_one]
    rw [hd0, hd1]
    dsimp only [ϱ]
    simp only [paperForwardReflectivityDiff_def, Fin.val_zero, Fin.val_one, Nat.lt_add_one,
      ↓reduceDIte, lt_self_iff_false, Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat,
      Complex.ofReal_zero, Complex.ofReal_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, mul_one]
    push_cast
    rw [hexp]
    simp
  refine ⟨?_, fun ϱNext ↦ ?_⟩
  · rw [hA0, hF0]
    norm_num
  · by_contra h
    push Not at h
    obtain ⟨h0, h1⟩ := h
    rw [hA0, hF0] at h0
    rw [hApi, hFpi] at h1
    have hnext : ϱNext = 3 := by linear_combination -h0
    rw [hnext] at h1
    have him := congr_arg Complex.im h1
    norm_num at him

/-! ### 3. Missing complex conjugate in `α₁` in Equation (20) (line 557) -/

/-- The unconjugated expression for `α₁` printed in Equation (20) (line 557), replacing
`Δϱ_m^* Δϱ_r` with `Δϱ_m Δϱ_r`. -/
noncomputable def paperRangeShiftAlpha1 {M : ℕ} (ϱ : Fin M → ℂ) : ℝ :=
  ∑ m : Fin M, ∑ r : Fin M,
    if m < r then
      (reflectivityDiff ϱ m * reflectivityDiff ϱ r).im *
        ((r : ℝ) - (m : ℝ)) * ((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ))
    else 0

theorem paperRangeShiftAlpha1_def {M : ℕ} (ϱ : Fin M → ℂ) :
    paperRangeShiftAlpha1 ϱ =
      ∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          (reflectivityDiff ϱ m * reflectivityDiff ϱ r).im *
            ((r : ℝ) - (m : ℝ)) * ((M : ℝ) - (m : ℝ)) * ((M : ℝ) - (r : ℝ))
        else 0 := rfl

/-- Counterexample to Equation (20): for `M = 2` and `ϱ = ![I, 1 + I]`, the true coefficient
`rangeShiftAlpha1 ϱ` equals `-2`, whereas the unconjugated formula gives `2`. -/
theorem erratum_alpha1_conjugate_counterexample :
    let ϱ : Fin 2 → ℂ := ![Complex.I, 1 + Complex.I]
    rangeShiftAlpha1 ϱ ≠ paperRangeShiftAlpha1 ϱ := by
  intro ϱ h
  rw [rangeShiftAlpha1_def, paperRangeShiftAlpha1_def] at h
  have hd0 : reflectivityDiff ϱ 0 = Complex.I := by
    simpa [ϱ] using reflectivityDiff_zero ϱ (by omega : 0 < 2)
  have hd1 : reflectivityDiff ϱ 1 = 1 := by
    have hs := reflectivityDiff_succ ϱ 0 (by omega : 0 + 1 < 2)
    simpa [ϱ] using hs
  simp [Fin.sum_univ_two, hd0, hd1] at h
  norm_num at h

/-! ### 4. Cross-term polynomial in `α₂` in Equation (21) (lines 565–567) -/

/-- The expression for `α₂` printed in Equation (21) (lines 562–567), using the quadratic
cross-term factor `M^2 + 2M - 3 m' r' + m'(2m' - M - 1) + r'(2r' - M - 1)` for 1-indexed
`m' = m + 1`, `r' = r + 1`. -/
noncomputable def paperRangeShiftAlpha2 {M : ℕ} (ϱ : Fin M → ℂ) : ℝ :=
  (∑ m : Fin M,
    Complex.normSq (reflectivityDiff ϱ m) *
      (((M : ℝ) - (m : ℝ)) ^ 4 - ((M : ℝ) - (m : ℝ)) ^ 2)) +
  ∑ m : Fin M, ∑ r : Fin M,
    if m < r then
      let m1 : ℝ := (m : ℝ) + 1
      let r1 : ℝ := (r : ℝ) + 1
      (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
        ((M : ℝ) ^ 2 + 2 * (M : ℝ) - 3 * m1 * r1 +
          m1 * (2 * m1 - (M : ℝ) - 1) + r1 * (2 * r1 - (M : ℝ) - 1))
    else 0

theorem paperRangeShiftAlpha2_def {M : ℕ} (ϱ : Fin M → ℂ) :
    paperRangeShiftAlpha2 ϱ =
      (∑ m : Fin M,
        Complex.normSq (reflectivityDiff ϱ m) *
          (((M : ℝ) - (m : ℝ)) ^ 4 - ((M : ℝ) - (m : ℝ)) ^ 2)) +
      ∑ m : Fin M, ∑ r : Fin M,
        if m < r then
          let m1 : ℝ := (m : ℝ) + 1
          let r1 : ℝ := (r : ℝ) + 1
          (starRingEnd ℂ (reflectivityDiff ϱ m) * reflectivityDiff ϱ r).re *
            ((M : ℝ) ^ 2 + 2 * (M : ℝ) - 3 * m1 * r1 +
              m1 * (2 * m1 - (M : ℝ) - 1) + r1 * (2 * r1 - (M : ℝ) - 1))
        else 0 := rfl

/-- Counterexample to Equation (21): for `M = 2` and `ϱ = ![1, 2]`, the exact Taylor coefficient
`rangeShiftAlpha2 ϱ` equals `24`, whereas Equation (21) evaluates to `15`. -/
theorem erratum_alpha2_cross_term_counterexample :
    let ϱ : Fin 2 → ℂ := ![1, 2]
    rangeShiftAlpha2 ϱ ≠ paperRangeShiftAlpha2 ϱ := by
  intro ϱ h
  rw [rangeShiftAlpha2_def, paperRangeShiftAlpha2_def] at h
  have hd0 : reflectivityDiff ϱ 0 = 1 := by
    simpa [ϱ] using reflectivityDiff_zero ϱ (by omega : 0 < 2)
  have hd1 : reflectivityDiff ϱ 1 = 1 := by
    have hs := reflectivityDiff_succ ϱ 0 (by omega : 0 + 1 < 2)
    simp only [ϱ] at hs
    norm_num at hs
    exact hs
  simp [Fin.sum_univ_two, hd0, hd1] at h
  norm_num at h

/-! ### 5. Cross-target denominator in `I^{KM}(y_1)` in Equation (28) (lines 794–795) -/

/-- The right-hand side of Equation (28) as printed in `KimTsogka-2023-arXiv.tex` (lines 792–796),
which carries a spurious `‖x_n - y_1‖^2 / ‖x_n - y_q‖^2` factor in place of
`1 / (4π ‖x_n - y_q‖)^2` for `q ≥ 2`. -/
noncomputable def paperMultiTargetIkmRhs {M N Q : ℕ} (hQ : 0 < Q) (ϱ : Fin Q → ℝ → ℂ)
    (y : Fin Q → Space3) (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) : ℂ :=
  let y0 := y ⟨0, hQ⟩
  ∑ m : Fin M, ∑ n : Fin N,
    (ϱ ⟨0, hQ⟩ (ω m) / (((4 * Real.pi * ‖x n - y0‖) ^ 2 : ℝ) : ℂ) +
      ∑ q : Fin Q, if 0 < (q : ℕ) then
        ϱ q (ω m) * (((‖x n - y0‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω m * (‖x n - y q‖ - ‖x n - y0‖) / c))
      else 0)

theorem paperMultiTargetIkmRhs_def {M N Q : ℕ} (hQ : 0 < Q) (ϱ : Fin Q → ℝ → ℂ)
    (y : Fin Q → Space3) (x : Fin N → Space3) (ω : Fin M → ℝ) (c : ℝ) :
    paperMultiTargetIkmRhs hQ ϱ y x ω c =
      let y0 := y ⟨0, hQ⟩
      ∑ m : Fin M, ∑ n : Fin N,
        (ϱ ⟨0, hQ⟩ (ω m) / (((4 * Real.pi * ‖x n - y0‖) ^ 2 : ℝ) : ℂ) +
          ∑ q : Fin Q, if 0 < (q : ℕ) then
            ϱ q (ω m) * (((‖x n - y0‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
              Complex.exp (Complex.I * (2 * ω m * (‖x n - y q‖ - ‖x n - y0‖) / c))
          else 0) := rfl

private lemma norm_sub_z_axis (z₁ z₂ : ℝ) :
    ‖(!₂[0, 0, z₁] : Space3) - !₂[0, 0, z₂]‖ = |z₁ - z₂| := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

/-- Counterexample to Equation (28): for `Q = 2` targets at `y_1 = (0, 0, 1)` (`ϱ_1 ≡ 0`) and
`y_2 = (0, 0, 0)` (`ϱ_2 ≡ 1`), sensor `x_1 = (0, 0, 2)`, and `ω_1 = 0`, the exact KM value
`I^{KM}(y_1)` equals `1 / (64 π^2)`, whereas Equation (28) evaluates to `1 / 4`. -/
theorem erratum_multitarget_ikm_denom_counterexample :
    let ϱ : Fin 2 → ℝ → ℂ := ![fun _ ↦ 0, fun _ ↦ 1]
    let y : Fin 2 → Space3 := ![!₂[0, 0, 1], !₂[0, 0, 0]]
    let x : Fin 1 → Space3 := ![!₂[0, 0, 2]]
    let ω : Fin 1 → ℝ := ![0]
    kirchhoffMigration (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (y 0) ≠
      paperMultiTargetIkmRhs (by omega : 0 < 2) ϱ y x ω 1 := by
  intro ϱ y x ω h
  have hd0 : ‖x 0 - y 0‖ = 1 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]; norm_num
  have hd1 : ‖x 0 - y 1‖ = 2 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]
  rw [kirchhoffMigration_def, paperMultiTargetIkmRhs_def] at h
  simp only [Fin.zero_eta, Fin.sum_univ_one, Fin.sum_univ_two, multiTargetMeasurementMatrix_apply,
    sarMeasurementEntry_def, hd0, hd1, Fin.val_zero, Fin.val_one, lt_self_iff_false,
    ↓reduceIte, zero_lt_one] at h
  dsimp only [ϱ, y, x, ω] at h
  norm_num at h
  have hpi : (16 : ℂ) * (Real.pi : ℂ) ^ 2 = 1 := by
    have hne : (16 : ℂ) * (Real.pi : ℂ) ^ 2 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    have hmul := congr_arg (fun z : ℂ ↦ z * (64 * (Real.pi : ℂ) ^ 2)) h
    field_simp [hne] at hmul
    linear_combination -hmul
  have hre := congr_arg Complex.re hpi
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat, Complex.one_re, sq] at hre
  nlinarith [Real.two_le_pi]

/-! ### 5a. Swapped delay subscripts in Equations (31) and (33) (lines 823–849) -/

/-- Exact multi-target coupling matrix literally as printed in Equation (31)
(`KimTsogka-2023-arXiv.tex`, line 826), using swapped phase delay
`Δτ̂_{q,p}^n = (‖x_n - y_p‖ - ‖x_n - ŷ_q‖) / c` with amplitude factor
`‖x_n - ŷ_p‖^2 / ‖x_n - y_q‖^2`. -/
noncomputable def paperMultiTargetCouplingMatrix {N Q : ℕ} (y yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  Matrix.of fun p q ↦
    (1 / (N : ℂ)) * ∑ n : Fin N,
      (((‖x n - yHat p‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (2 * ω * (‖x n - y p‖ - ‖x n - yHat q‖) / c))

theorem paperMultiTargetCouplingMatrix_apply {N Q : ℕ} (y yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) (p q : Fin Q) :
    paperMultiTargetCouplingMatrix y yHat x ω c p q =
      (1 / (N : ℂ)) * ∑ n : Fin N,
        (((‖x n - yHat p‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
          Complex.exp (Complex.I * (2 * ω * (‖x n - y p‖ - ‖x n - yHat q‖) / c)) := rfl

/-- Approximate multi-target coupling matrix literally as printed in Equation (33)
(`KimTsogka-2023-arXiv.tex`, line 845), using swapped phase delay
`Δτ̃_{q,p}^n = (‖x_n - ŷ_p‖ - ‖x_n - ŷ_q‖) / c`. -/
noncomputable def paperApproxMultiTargetCouplingMatrix {N Q : ℕ} (yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) : Matrix (Fin Q) (Fin Q) ℂ :=
  paperMultiTargetCouplingMatrix yHat yHat x ω c

theorem paperApproxMultiTargetCouplingMatrix_def {N Q : ℕ} (yHat : Fin Q → Space3)
    (x : Fin N → Space3) (ω c : ℝ) :
    paperApproxMultiTargetCouplingMatrix yHat x ω c =
      paperMultiTargetCouplingMatrix yHat yHat x ω c := rfl

private lemma exp_I_mul_add_neg_exp_cancel (a : ℝ) :
    Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-Complex.I * (a : ℂ)) = 1 := by
  rw [← Complex.exp_add]
  have h : Complex.I * (a : ℂ) + -Complex.I * (a : ℂ) = 0 := by ring
  rw [h, Complex.exp_zero]

private lemma exp_I_pi_div_two :
    Complex.exp (Complex.I * ((Real.pi : ℂ) / 2)) = Complex.I := by
  rw [mul_comm]; exact Complex.exp_pi_div_two_mul_I

private lemma exp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * ((Real.pi : ℂ) / 2)) = -Complex.I := by
  have h : -Complex.I * ((Real.pi : ℂ) / 2) = -((Real.pi : ℂ) / 2 * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

private lemma exp_I_pi : Complex.exp (Complex.I * (Real.pi : ℂ)) = -1 := by
  rw [mul_comm]; exact Complex.exp_pi_mul_I

private lemma exp_neg_I_pi : Complex.exp (-Complex.I * (Real.pi : ℂ)) = -1 := by
  have h : -Complex.I * (Real.pi : ℂ) = -((Real.pi : ℂ) * Complex.I) := by ring
  rw [h, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- Counterexample to Equations (31) and (33) as printed (`Δτ̂_{q,p}^n` and `Δτ̃_{q,p}^n`):
for `Q = 2`, `N = 1`, `M = 1` with `y = ŷ = ![(0,0,0), (0,0,1)]`, `x = ![(0,0,2)]`, `ω = ![π / 4]`,
`c = 1`, and `ϱ = ![1, 1]`, the backpropagated response at `ŷ_0` is `1 - 4i`, whereas both printed
matrices yield `1 + 4i` (breaking both Equation (30) and Equation (32) even when `ŷ = y`). -/
theorem erratum_multitarget_coupling_swap_counterexample :
    let ϱ : Fin 2 → ℝ → ℂ := ![fun _ ↦ 1, fun _ ↦ 1]
    let y : Fin 2 → Space3 := ![!₂[0, 0, 0], !₂[0, 0, 1]]
    let x : Fin 1 → Space3 := ![!₂[0, 0, 2]]
    let ω : Fin 1 → ℝ := ![Real.pi / 4]
    (Matrix.mulVec (paperMultiTargetCouplingMatrix y y x (ω 0) 1) (fun q ↦ ϱ q (ω 0)) ≠
      fun p ↦ backpropagatedResponse
        (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (y p) 0) ∧
    (Matrix.mulVec (paperApproxMultiTargetCouplingMatrix y x (ω 0) 1) (fun q ↦ ϱ q (ω 0)) ≠
      fun p ↦ backpropagatedResponse
        (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (y p) 0) := by
  intro ϱ y x ω
  have hd0 : ‖x 0 - y 0‖ = 2 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]
  have hd1 : ‖x 0 - y 1‖ = 1 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]; norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hlhs0 :
      Matrix.mulVec (paperMultiTargetCouplingMatrix y y x (ω 0) 1) (fun q ↦ ϱ q (ω 0)) 0 =
        1 + 4 * Complex.I := by
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    simp only [paperMultiTargetCouplingMatrix_apply, Fin.sum_univ_one, hd0, hd1,
      Nat.cast_one, div_one, one_mul]
    dsimp only [ϱ, ω]
    push_cast
    simp only [div_one, mul_one]
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (2 - 2)) = 0 by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (2 - 1)) =
        Complex.I * ((Real.pi : ℂ) / 2) by ring,
      Complex.exp_zero, exp_I_pi_div_two]
    norm_num
  have hrhs0 :
      backpropagatedResponse (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (y 0) 0 =
        1 - 4 * Complex.I := by
    rw [backpropagatedResponse_def, Fin.sum_univ_one, multiTargetMeasurementMatrix_apply,
      Fin.sum_univ_two, sarMeasurementEntry_def, sarMeasurementEntry_def]
    simp only [hd0, hd1, Nat.cast_one, div_one]
    dsimp only [ϱ, ω]
    push_cast
    simp only [div_one, one_mul]
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4) * 2) = Complex.I * (Real.pi : ℂ) by ring,
      show -Complex.I * (2 * ((Real.pi : ℂ) / 4) * 2) = -Complex.I * (Real.pi : ℂ) by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * 1) =
        Complex.I * ((Real.pi : ℂ) / 2) by ring,
      exp_I_pi, exp_neg_I_pi, exp_I_pi_div_two]
    field_simp [hpi_ne]
    ring
  have hne :
      Matrix.mulVec (paperMultiTargetCouplingMatrix y y x (ω 0) 1) (fun q ↦ ϱ q (ω 0)) ≠
        fun p ↦ backpropagatedResponse
          (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (y p) 0 := by
    intro h
    have h0 := congr_fun h 0
    rw [hlhs0, hrhs0] at h0
    have him := congr_arg Complex.im h0
    norm_num at him
  exact ⟨hne, by simpa [paperApproxMultiTargetCouplingMatrix_def] using hne⟩

/-- Invertible `Q = 2`, `N = 2` counterexample showing that even when `ŷ = y` (zero target
localization error), replacing `ã_{pq}` by the swapped-delay matrix
`paperApproxMultiTargetCouplingMatrix` from Equation (33) yields a uniquely solvable linear system
whose solution `ϱ̃` fails to recover `σ_RCS,0(ω₀) = 4π` (breaking Equation (35)). -/
theorem erratum_multitarget_approx_swap_rcs_counterexample :
    let ϱ : Fin 2 → ℝ → ℂ := ![fun _ ↦ 1, fun _ ↦ 1]
    let y : Fin 2 → Space3 := ![!₂[0, 0, 0], !₂[0, 0, 1]]
    let x : Fin 2 → Space3 := ![!₂[0, 0, (1 / 2 : ℝ)], !₂[0, 0, 2]]
    let ω : Fin 1 → ℝ := ![Real.pi / 4]
    let rhs : Fin 2 → ℂ := fun p ↦
      backpropagatedResponse (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (y p) 0
    (∃ ϱTilde : Fin 2 → ℂ,
      Matrix.mulVec (paperApproxMultiTargetCouplingMatrix y x (ω 0) 1) ϱTilde = rhs) ∧
    (∀ ϱTilde : Fin 2 → ℂ,
      Matrix.mulVec (paperApproxMultiTargetCouplingMatrix y x (ω 0) 1) ϱTilde = rhs →
      multiTargetEstimatedRcs ϱTilde 0 ≠ radarCrossSection (ϱ 0) (ω 0)) := by
  intro ϱ y x ω rhs
  have hx0y0 : ‖x 0 - y 0‖ = 1 / 2 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]
  have hx0y1 : ‖x 0 - y 1‖ = 1 / 2 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]; norm_num
  have hx1y0 : ‖x 1 - y 0‖ = 2 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]
  have hx1y1 : ‖x 1 - y 1‖ = 1 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]; norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h2pi_ne : (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (mul_ne_zero (mul_ne_zero (by norm_num) hpi_ne) (by norm_num))
  have hcan := exp_I_mul_add_neg_exp_cancel (Real.pi / 4)
  have hcan' :
      Complex.exp (Complex.I * ((Real.pi : ℂ) / 4)) *
        Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4)) = 1 := by
    simpa [Complex.ofReal_div] using hcan
  set A := paperApproxMultiTargetCouplingMatrix y x (ω 0) 1
  have hA00 : A 0 0 = 1 := by
    simp only [A, paperApproxMultiTargetCouplingMatrix_def, paperMultiTargetCouplingMatrix_apply,
      Fin.sum_univ_two, hx0y0, hx1y0]
    norm_num
  have hA11 : A 1 1 = 1 := by
    simp only [A, paperApproxMultiTargetCouplingMatrix_def, paperMultiTargetCouplingMatrix_apply,
      Fin.sum_univ_two, hx0y1, hx1y1]
    norm_num
  have hA01 : A 0 1 = (1 + 4 * Complex.I) / 2 := by
    simp only [A, paperApproxMultiTargetCouplingMatrix_def, paperMultiTargetCouplingMatrix_apply,
      Fin.sum_univ_two, hx0y0, hx0y1, hx1y0, hx1y1, Nat.cast_ofNat]
    dsimp only [ω]
    push_cast
    simp only [div_one]
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 / 2 - 1 / 2)) = 0 by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (2 - 1)) =
        Complex.I * ((Real.pi : ℂ) / 2) by ring,
      Complex.exp_zero, exp_I_pi_div_two]
    norm_num
    ring
  have hA10 : A 1 0 = (4 - Complex.I) / 8 := by
    simp only [A, paperApproxMultiTargetCouplingMatrix_def, paperMultiTargetCouplingMatrix_apply,
      Fin.sum_univ_two, hx0y0, hx0y1, hx1y0, hx1y1, Nat.cast_ofNat]
    dsimp only [ω]
    push_cast
    simp only [div_one]
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 / 2 - 1 / 2)) = 0 by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 - 2)) =
        -Complex.I * ((Real.pi : ℂ) / 2) by ring,
      Complex.exp_zero, exp_neg_I_pi_div_two]
    norm_num
    ring
  have hrhs0 : rhs 0 = (3 - 4 * Complex.I) / 2 := by
    dsimp only [rhs]
    rw [backpropagatedResponse_def, Fin.sum_univ_two, multiTargetMeasurementMatrix_apply,
      multiTargetMeasurementMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sarMeasurementEntry_def, hx0y0, hx0y1, hx1y0, hx1y1, Nat.cast_ofNat]
    dsimp only [ϱ, ω]
    push_cast
    simp only [div_one, one_mul]
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 / 2)) =
        Complex.I * ((Real.pi : ℂ) / 4) by ring,
      show -Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 / 2)) =
        -Complex.I * ((Real.pi : ℂ) / 4) by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * 2) = Complex.I * (Real.pi : ℂ) by ring,
      show -Complex.I * (2 * ((Real.pi : ℂ) / 4) * 2) = -Complex.I * (Real.pi : ℂ) by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * 1) =
        Complex.I * ((Real.pi : ℂ) / 2) by ring,
      exp_I_pi, exp_neg_I_pi, exp_I_pi_div_two]
    set w := Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))
    set w' := Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4))
    have hkill0 :
        (w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 + w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2) *
          (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 * w' = 2 := by
      calc
        (w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 + w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2) *
            (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 * w'
          = 2 * (w * w') * ((4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 /
              (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2) := by ring
        _ = 2 := by rw [hcan', div_self h2pi_ne]; ring
    rw [hkill0]
    field_simp [hpi_ne]
    ring
  have hrhs1 : rhs 1 = (12 + Complex.I) / 8 := by
    dsimp only [rhs]
    rw [backpropagatedResponse_def, Fin.sum_univ_two, multiTargetMeasurementMatrix_apply,
      multiTargetMeasurementMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [sarMeasurementEntry_def, hx0y0, hx0y1, hx1y0, hx1y1, Nat.cast_ofNat]
    dsimp only [ϱ, ω]
    push_cast
    simp only [div_one, one_mul]
    rw [show Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 / 2)) =
        Complex.I * ((Real.pi : ℂ) / 4) by ring,
      show -Complex.I * (2 * ((Real.pi : ℂ) / 4) * (1 / 2)) =
        -Complex.I * ((Real.pi : ℂ) / 4) by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * 2) = Complex.I * (Real.pi : ℂ) by ring,
      show Complex.I * (2 * ((Real.pi : ℂ) / 4) * 1) =
        Complex.I * ((Real.pi : ℂ) / 2) by ring,
      show -Complex.I * (2 * ((Real.pi : ℂ) / 4) * 1) =
        -Complex.I * ((Real.pi : ℂ) / 2) by ring,
      exp_I_pi, exp_I_pi_div_two, exp_neg_I_pi_div_two]
    set w := Complex.exp (Complex.I * ((Real.pi : ℂ) / 4))
    set w' := Complex.exp (-Complex.I * ((Real.pi : ℂ) / 4))
    have hkill0 :
        (w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 + w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2) *
          (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 * w' = 2 := by
      calc
        (w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 + w / (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2) *
            (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 * w'
          = 2 * (w * w') * ((4 * (Real.pi : ℂ) * (1 / 2)) ^ 2 /
              (4 * (Real.pi : ℂ) * (1 / 2)) ^ 2) := by ring
        _ = 2 := by rw [hcan', div_self h2pi_ne]; ring
    rw [hkill0]
    field_simp [hpi_ne]
    ring_nf; simp [Complex.I_sq]; ring
  have hdet_ne : (8 - 15 * Complex.I : ℂ) ≠ 0 := by
    intro h0
    have hre := congr_arg Complex.re h0
    norm_num at hre
  refine ⟨?_, ?_⟩
  · set z0 : ℂ := (16 - 81 * Complex.I) / (8 - 15 * Complex.I)
    set z1 : ℂ := (12 + Complex.I) / 8 - (4 - Complex.I) / 8 * z0
    refine ⟨![z0, z1], ?_⟩
    ext p
    fin_cases p <;> dsimp
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hrhs0]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, z0, z1]
      apply mul_right_cancel₀ hdet_ne
      have hz0 : (16 - 81 * Complex.I) / (8 - 15 * Complex.I) * (8 - 15 * Complex.I) =
          16 - 81 * Complex.I := div_mul_cancel₀ _ hdet_ne
      calc
        (((16 - 81 * Complex.I) / (8 - 15 * Complex.I) +
            (1 + 4 * Complex.I) / 2 *
              ((12 + Complex.I) / 8 - (4 - Complex.I) / 8 *
                ((16 - 81 * Complex.I) / (8 - 15 * Complex.I)))) *
            (8 - 15 * Complex.I))
          = (16 - 81 * Complex.I) +
              (1 + 4 * Complex.I) / 2 *
                ((12 + Complex.I) / 8 * (8 - 15 * Complex.I) -
                  (4 - Complex.I) / 8 * (16 - 81 * Complex.I)) := by
            linear_combination (1 - (1 + 4 * Complex.I) / 2 * ((4 - Complex.I) / 8)) * hz0
        _ = (3 - 4 * Complex.I) / 2 * (8 - 15 * Complex.I) := by
            ring_nf; simp [Complex.I_sq]; ring
    · rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11, hrhs1]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, z1]
      ring
  · intro ϱTilde hsol
    have h0 := congr_fun hsol 0
    have h1 := congr_fun hsol 1
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA00, hA01, hrhs0, one_mul] at h0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hA10, hA11, hrhs1, one_mul] at h1
    have hcomb_aux :
        (ϱTilde 0 + (1 + 4 * Complex.I) / 2 * ϱTilde 1) -
          (1 + 4 * Complex.I) / 2 * ((4 - Complex.I) / 8 * ϱTilde 0 + ϱTilde 1) =
        (3 - 4 * Complex.I) / 2 - (1 + 4 * Complex.I) / 2 * ((12 + Complex.I) / 8) := by
      rw [h0, h1]
    have hcomb :
        ((8 - 15 * Complex.I) / 16) * ϱTilde 0 = (16 - 81 * Complex.I) / 16 := by
      calc
        ((8 - 15 * Complex.I) / 16) * ϱTilde 0
          = (ϱTilde 0 + (1 + 4 * Complex.I) / 2 * ϱTilde 1) -
              (1 + 4 * Complex.I) / 2 * ((4 - Complex.I) / 8 * ϱTilde 0 + ϱTilde 1) := by
            ring_nf; simp [Complex.I_sq]; ring
        _ = (3 - 4 * Complex.I) / 2 - (1 + 4 * Complex.I) / 2 * ((12 + Complex.I) / 8) :=
            hcomb_aux
        _ = (16 - 81 * Complex.I) / 16 := by ring_nf; simp [Complex.I_sq]; ring
    have hmul : (8 - 15 * Complex.I) * ϱTilde 0 = 16 - 81 * Complex.I := by
      linear_combination (16 : ℂ) * hcomb
    have hnsq := congr_arg Complex.normSq hmul
    rw [Complex.normSq_mul] at hnsq
    have hnsq0 : Complex.normSq (ϱTilde 0) = 401 / 17 := by
      have hden : Complex.normSq (8 - 15 * Complex.I) = 289 := by norm_num [Complex.normSq_apply]
      have hnum : Complex.normSq (16 - 81 * Complex.I) = 6817 := by
        norm_num [Complex.normSq_apply]
      rw [hden, hnum] at hnsq
      linarith
    rw [multiTargetEstimatedRcs_def, radarCrossSection_def, hnsq0]
    dsimp only [ϱ]
    simp only [Matrix.cons_val_zero, Complex.normSq_one, mul_one]
    intro heq
    have hpi_pos := Real.pi_pos
    nlinarith

/-! ### 6. Phase sign and missing factor of `2` in `ϱ̃_q` in Equation (34) (lines 850–855) -/

/-- The right-hand side of Equation (34) as printed in `KimTsogka-2023-arXiv.tex` (lines 850–855):
`ϱ_q(ω) (‖x_n - ŷ_q‖^2 / ‖x_n - y_q‖^2) exp(i ω (Δτ_{pq}^n - Δτ̂_{pq}^n))`, where
`Δτ_{pq}^n - Δτ̂_{pq}^n = (‖x_n - ŷ_p‖ - ‖x_n - y_p‖) / c`. -/
noncomputable def paperMultiTargetTildeRhoRhs {N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y yHat : Fin Q → Space3) (x : Fin N → Space3) (ω c : ℝ)
    (p q : Fin Q) (n : Fin N) : ℂ :=
  ϱ q ω * (((‖x n - yHat q‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
    Complex.exp (Complex.I * (ω * ((‖x n - yHat p‖ - ‖x n - y p‖) / c)))

theorem paperMultiTargetTildeRhoRhs_def {N Q : ℕ} (ϱ : Fin Q → ℝ → ℂ)
    (y yHat : Fin Q → Space3) (x : Fin N → Space3) (ω c : ℝ)
    (p q : Fin Q) (n : Fin N) :
    paperMultiTargetTildeRhoRhs ϱ y yHat x ω c p q n =
      ϱ q ω * (((‖x n - yHat q‖ ^ 2 / ‖x n - y q‖ ^ 2 : ℝ)) : ℂ) *
        Complex.exp (Complex.I * (ω * ((‖x n - yHat p‖ - ‖x n - y p‖) / c))) := rfl

/-- Counterexample to Equation (34): even for `Q = 1`, `N = 1`, `M = 1` (eliminating index
summation ambiguity) with `c = 1`, `ω_0 = π / 2`, `ϱ_0 ≡ 1`, `x_0 = (0, 0, 2)`,
`y_0 = (0, 0, 0)`, and `ŷ_0 = (0, 0, 1)`, the exact solution `ϱ̃` of Equation (32) is
`ϱ̃_0 = -1 / 4`, whereas Equation (34) evaluates to `-i / 4`. -/
theorem erratum_multitarget_tilde_rho_counterexample :
    let ϱ : Fin 1 → ℝ → ℂ := ![fun _ ↦ 1]
    let y : Fin 1 → Space3 := ![!₂[0, 0, 0]]
    let yHat : Fin 1 → Space3 := ![!₂[0, 0, 1]]
    let x : Fin 1 → Space3 := ![!₂[0, 0, 2]]
    let ω : Fin 1 → ℝ := ![Real.pi / 2]
    let ϱTilde : Fin 1 → ℂ := ![(-1 / 4 : ℂ)]
    Matrix.mulVec (approxMultiTargetCouplingMatrix yHat x (ω 0) 1) ϱTilde =
      (fun p ↦ backpropagatedResponse
        (multiTargetMeasurementMatrix ϱ y x ω 1) x ω 1 (yHat p) 0) ∧
    ϱTilde 0 ≠ paperMultiTargetTildeRhoRhs ϱ y yHat x (ω 0) 1 0 0 0 := by
  intro ϱ y yHat x ω ϱTilde
  have hd0 : ‖x 0 - y 0‖ = 2 := by
    dsimp only [x, y]; simp [norm_sub_z_axis]
  have hd1 : ‖x 0 - yHat 0‖ = 1 := by
    dsimp only [x, yHat]; simp [norm_sub_z_axis]; norm_num
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · ext p
    fin_cases p
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, approxMultiTargetCouplingMatrix_def,
      multiTargetCouplingMatrix_apply, Fin.sum_univ_one, backpropagatedResponse_def,
      Fin.sum_univ_one, multiTargetMeasurementMatrix_apply, Fin.sum_univ_one,
      sarMeasurementEntry_def]
    simp only [Fin.zero_eta, Fin.isValue, hd0, hd1, sub_self, mul_zero,
      Complex.exp_zero, mul_one, Nat.cast_one, div_one, Complex.ofReal_one]
    dsimp only [ϱ, ω, ϱTilde]
    simp only [Matrix.cons_val_zero]
    push_cast
    have hexp1 : Complex.exp (Complex.I * (2 * (↑Real.pi / 2) * 2)) = 1 := by
      have harg : Complex.I * (2 * (↑Real.pi / 2) * 2) =
          ↑Real.pi * Complex.I + ↑Real.pi * Complex.I := by ring
      rw [harg, Complex.exp_add, Complex.exp_pi_mul_I]
      norm_num
    have hexp2 : Complex.exp (-Complex.I * (2 * (↑Real.pi / 2))) = -1 := by
      have harg : -Complex.I * (2 * (↑Real.pi / 2)) = -(↑Real.pi * Complex.I) := by ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    rw [hexp1, hexp2]
    field_simp [hpi_ne]
    ring
  · intro h
    rw [paperMultiTargetTildeRhoRhs_def] at h
    rw [hd0, hd1] at h
    dsimp only [ϱ, ω, ϱTilde] at h
    simp only [Matrix.cons_val_zero, one_mul] at h
    push_cast at h
    have harg :
        Complex.I * (↑Real.pi / 2 * ((1 - 2) / 1)) = -(↑Real.pi / 2 * Complex.I) := by
      ring
    rw [harg, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I] at h
    have him := congr_arg Complex.im h
    norm_num at him

/-! ### 7. Interior wavenumber `k₀` vs `k₁` in Equation (37) (lines 1011–1020) -/

/-- Transmission boundary condition obtained by taking the interior field literally as printed in
Equation (37) of `KimTsogka-2023-arXiv.tex` (line 1013), evaluating `j_n(k₀ R)` at the exterior
wavenumber `k₀` rather than the interior wavenumber `k₁ = k₀ nRel`. -/
def paperSphereTransmissionBC (k₀ α : ℝ) (a b : ℕ → ℂ) (n : ℕ) : Prop :=
  (2 * (n : ℂ) + 1) * Complex.I ^ n * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) +
    a n * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) =
    b n * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) ∧
  (2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
    deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ) +
    a n * (k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) =
    b n * (k₀ : ℂ) * deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)

theorem paperSphereTransmissionBC_iff (k₀ α : ℝ) (a b : ℕ → ℂ) (n : ℕ) :
    paperSphereTransmissionBC k₀ α a b n ↔
      ((2 * (n : ℂ) + 1) * Complex.I ^ n * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) +
        a n * Complex.sphericalHankel1 n ((k₀ * α : ℝ) : ℂ) =
        b n * Complex.sphericalBesselJ n ((k₀ * α : ℝ) : ℂ) ∧
      (2 * (n : ℂ) + 1) * Complex.I ^ n * (k₀ : ℂ) *
        deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ) +
        a n * (k₀ : ℂ) * deriv (Complex.sphericalHankel1 n) ((k₀ * α : ℝ) : ℂ) =
        b n * (k₀ : ℂ) * deriv (Complex.sphericalBesselJ n) ((k₀ * α : ℝ) : ℂ)) := Iff.rfl

/-- Any solution of `paperSphereTransmissionBC` with `k₀ * α ≠ 0` forces `a n = 0` regardless of
`nRel`. -/
theorem paperSphereTransmissionBC_forces_zero {k₀ α : ℝ} (hkα : k₀ * α ≠ 0)
    (a b : ℕ → ℂ) (n : ℕ) (hbc : paperSphereTransmissionBC k₀ α a b n) :
    a n = 0 := by
  have htrans := sphereMieCoeff_transparent hkα n
  have hbc1 : SphereTransmissionBC k₀ 1 α a b n := by
    rw [sphereTransmissionBC_iff]
    simpa [paperSphereTransmissionBC, mul_one] using hbc
  rw [sphereTransmissionBC_iff_mieCoeff htrans.1] at hbc1
  exact hbc1.1.trans htrans.2.1

/-- Counterexample to Equation (37) as printed (`j_n(k₀ R)` in place of `j_n(k₁ R)`): for
`k₀ = π / 2`, `α = 1`, `nRel = 2`, and `n = 0`, the true interface system has nonzero determinant,
solvable `SphereTransmissionBC`, and scattering coefficient `a_0 = -1 ≠ 0`, whereas the printed
Equation (37) system forces `a_0 = 0`. -/
theorem erratum_sphere_interior_wavenumber_counterexample :
    let k₀ : ℝ := Real.pi / 2
    let α : ℝ := 1
    let nRel : ℝ := 2
    let a : ℕ → ℂ := fun _ ↦ sphereMieCoeffA k₀ nRel α 0
    let b : ℕ → ℂ := fun _ ↦ sphereMieCoeffB k₀ nRel α 0
    sphereInterfaceDet k₀ nRel α 0 ≠ 0 ∧
    SphereTransmissionBC k₀ nRel α a b 0 ∧
    sphereMieCoeffA k₀ nRel α 0 = -1 ∧
    ∀ b' : ℕ → ℂ, ¬ paperSphereTransmissionBC k₀ α a b' 0 := by
  intro k₀ α nRel a b
  have hkα : k₀ * α ≠ 0 := by dsimp only [k₀, α]; positivity
  have hz₀ : ((k₀ * α : ℝ) : ℂ) = ↑(Real.pi / 2) := by
    dsimp only [k₀, α]; push_cast; ring
  have hz₁ : ((k₀ * nRel * α : ℝ) : ℂ) = ↑Real.pi := by
    dsimp only [k₀, nRel, α]; push_cast; ring
  have hk₁ : ((k₀ * nRel : ℝ) : ℂ) = ↑Real.pi := by
    dsimp only [k₀, nRel]; push_cast; ring
  have hpi2_ne : (↑(Real.pi / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hpi_ne : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hj0_pi2 : Complex.sphericalBesselJ 0 ↑(Real.pi / 2) = 2 / ↑Real.pi := by
    rw [Complex.sphericalBesselJ_zero_eq hpi2_ne, ← Complex.ofReal_sin, Real.sin_pi_div_two]
    push_cast; field_simp [hpi_ne]
  have hj0_pi : Complex.sphericalBesselJ 0 ↑Real.pi = 0 := by
    rw [Complex.sphericalBesselJ_zero_eq hpi_ne, ← Complex.ofReal_sin, Real.sin_pi]
    simp
  have hj0'_pi : deriv (Complex.sphericalBesselJ 0) ↑Real.pi = -1 / ↑Real.pi := by
    rw [Complex.deriv_sphericalBesselJ 0 hpi_ne, Complex.sphericalBesselJ_one_eq hpi_ne,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, Real.sin_pi, Real.cos_pi]
    simp
  have hh0_pi2 : Complex.sphericalHankel1 0 ↑(Real.pi / 2) = 2 / ↑Real.pi := by
    rw [Complex.sphericalHankel1_zero_eq hpi2_ne]
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
      rw [Complex.ofReal_div, Complex.ofReal_ofNat, mul_comm]
      exact Complex.exp_pi_div_two_mul_I
    rw [hexp, Complex.ofReal_div, Complex.ofReal_ofNat]
    field_simp [hpi_ne, Complex.I_ne_zero]
  have hdet : sphereInterfaceDet k₀ nRel α 0 = 2 / ↑Real.pi := by
    rw [sphereInterfaceDet_def, hz₀, hz₁, hk₁, hj0_pi, hh0_pi2, hj0'_pi]
    simp only [mul_zero, zero_mul, zero_sub]
    field_simp [hpi_ne]
  have hdet_ne : sphereInterfaceDet k₀ nRel α 0 ≠ 0 := by
    rw [hdet]
    exact div_ne_zero (by norm_num) hpi_ne
  have ha0 : sphereMieCoeffA k₀ nRel α 0 = -1 := by
    rw [sphereMieCoeffA_def, hdet, hz₀, hz₁, hk₁, hj0_pi2, hj0_pi, hj0'_pi]
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, mul_one, one_mul, zero_mul, sub_zero]
    field_simp [hpi_ne]
  have hbc : SphereTransmissionBC k₀ nRel α a b 0 :=
    (sphereTransmissionBC_iff_mieCoeff hdet_ne).mpr ⟨rfl, rfl⟩
  refine ⟨hdet_ne, hbc, ha0, ?_⟩
  intro b' hpaper
  have hzero := paperSphereTransmissionBC_forces_zero hkα a b' 0 hpaper
  have ha0' : a 0 = -1 := ha0
  rw [hzero] at ha0'
  norm_num at ha0'

/-! ### 8. Fixed-aperture rank-1 collapse in Eq. (35) (lines 343–344, 460–465, 862–870) -/

private lemma sensor_space3_norm_sq (ξ θ L : ℝ) (y : Space3) :
    ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖ ^ 2 =
      L ^ 2 - 2 * (y 1 * Real.sin θ + y 2 * Real.cos θ) * L +
        ((ξ - y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2) := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Real.norm_eq_abs, sq_abs]
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  linear_combination L ^ 2 * hsc

private lemma tendsto_sensor_norm_div_id (ξ θ : ℝ) (y : Space3) :
    Filter.Tendsto
        (fun L ↦ ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖ / L)
        Filter.atTop (nhds 1) := by
  set α : ℝ := y 1 * Real.sin θ + y 2 * Real.cos θ
  set β : ℝ := (ξ - y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2
  have h0 : Filter.Tendsto (fun L : ℝ ↦ L⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hrad : Filter.Tendsto
      (fun L : ℝ ↦ 1 - 2 * α * L⁻¹ + β * (L⁻¹) ^ 2) Filter.atTop (nhds 1) := by
    simpa using ((tendsto_const_nhds.sub (tendsto_const_nhds.mul h0)).add
      (tendsto_const_nhds.mul (h0.pow 2)))
  have hsqrt : Filter.Tendsto
      (fun L : ℝ ↦ Real.sqrt (1 - 2 * α * L⁻¹ + β * (L⁻¹) ^ 2))
      Filter.atTop (nhds 1) := by
    have hcomp := (Real.continuous_sqrt.tendsto 1).comp hrad
    simpa [Function.comp_def, Real.sqrt_one] using hcomp
  refine hsqrt.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
  have hLpos : 0 < L := by linarith
  have hsq := sensor_space3_norm_sq ξ θ L y
  have hdiv :
      ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖ ^ 2 / L ^ 2 =
        1 - 2 * α * L⁻¹ + β * (L⁻¹) ^ 2 := by
    rw [hsq]
    dsimp [α, β]
    field_simp [hLpos.ne']
  rw [← hdiv, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _),
    Real.sqrt_sq hLpos.le]

private lemma tendsto_sensor_norm_sub_id (ξ θ : ℝ) (y : Space3) :
    Filter.Tendsto
        (fun L ↦ ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖ - L)
        Filter.atTop (nhds (-(y 1 * Real.sin θ + y 2 * Real.cos θ))) := by
  set α : ℝ := y 1 * Real.sin θ + y 2 * Real.cos θ
  set β : ℝ := (ξ - y 0) ^ 2 + y 1 ^ 2 + y 2 ^ 2
  have hdiv := tendsto_sensor_norm_div_id ξ θ y
  have h0 : Filter.Tendsto (fun L : ℝ ↦ L⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero
  have hnum : Filter.Tendsto (fun L : ℝ ↦ -2 * α + β * L⁻¹) Filter.atTop (nhds (-2 * α)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)
  have hden : Filter.Tendsto
      (fun L : ℝ ↦ ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖ / L + 1)
      Filter.atTop (nhds 2) := by
    have h1 : Filter.Tendsto (fun _ : ℝ ↦ (1 : ℝ)) Filter.atTop (nhds 1) := tendsto_const_nhds
    simpa [one_add_one_eq_two] using hdiv.add h1
  have hq : Filter.Tendsto
      (fun L : ℝ ↦ (-2 * α + β * L⁻¹) /
        (‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖ / L + 1))
      Filter.atTop (nhds (-α)) := by
    have hq' := hnum.div hden (by norm_num)
    have hlim : (-2 * α) / (2 : ℝ) = -α := by ring
    rwa [hlim] at hq'
  refine hq.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
  have hLpos : 0 < L := by linarith
  set D : ℝ := ‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y‖
  have hDL : 0 < D + L := by
    linarith [norm_nonneg ((!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - y)]
  have hsq : D ^ 2 - L ^ 2 = -2 * α * L + β := by
    dsimp [D, α, β]
    rw [sensor_space3_norm_sq]
    ring
  have hD_sub : D - L = (-2 * α * L + β) / (D + L) := by
    rw [← hsq, show D ^ 2 - L ^ 2 = (D - L) * (D + L) by ring,
      mul_div_cancel_right₀ _ hDL.ne']
  rw [hD_sub]
  have hden_ne : D / L + 1 ≠ 0 := by positivity
  field_simp [hLpos.ne', hDL.ne', hden_ne]

private lemma tendsto_finset_sum_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (g : ι → ℂ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun L ↦ ∑ i ∈ s, f i L) Filter.atTop (nhds (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hks ih =>
    simp only [Finset.sum_insert hks]
    exact (hf k (Finset.mem_insert_self k s')).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma tendsto_finset_prod_nhds {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (g : ι → ℂ) (hf : ∀ i ∈ s, Filter.Tendsto (f i) Filter.atTop (nhds (g i))) :
    Filter.Tendsto (fun L ↦ ∏ i ∈ s, f i L) Filter.atTop (nhds (∏ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s' hks ih =>
    simp only [Finset.prod_insert hks]
    exact (hf k (Finset.mem_insert_self k s')).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma not_bounded_inv_of_tendsto_det_zero {Q : ℕ}
    (A : ℝ → Matrix (Fin Q) (Fin Q) ℂ)
    (hdet : Filter.Tendsto (fun L ↦ (A L).det) Filter.atTop (nhds 0)) :
    ¬ ∃ C : ℝ, ∀ᶠ L in Filter.atTop,
      IsUnit (A L).det ∧ ∀ p q : Fin Q, ‖(A L)⁻¹ p q‖ ≤ C := by
  rintro ⟨C, hC⟩
  set C' : ℝ := max C 0
  set K : ℝ := (Nat.factorial Q : ℝ) * C' ^ Q
  have hC'0 : 0 ≤ C' := le_max_right C 0
  have hK0 : 0 ≤ K := by positivity
  have hnorm_det : Filter.Tendsto (fun L ↦ ‖(A L).det‖ * K) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun L ↦ ‖(A L).det‖) Filter.atTop (nhds 0) := by
      simpa using hdet.norm
    simpa using h0.mul tendsto_const_nhds
  have hsmall : ∀ᶠ L in Filter.atTop, ‖(A L).det‖ * K < 1 / 2 :=
    hnorm_det.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  obtain ⟨L, hL_inv, hL_small⟩ := (hC.and hsmall).exists
  have hmul_det : (A L).det * (A L)⁻¹.det = 1 := by
    rw [← Matrix.det_mul, Matrix.mul_nonsing_inv _ hL_inv.1, Matrix.det_one]
  have hinv_det_le : ‖(A L)⁻¹.det‖ ≤ K := by
    rw [Matrix.det_apply']
    refine (norm_sum_le _ _).trans ?_
    calc ∑ σ : Equiv.Perm (Fin Q),
            ‖((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin Q, (A L)⁻¹ (σ i) i‖
        = ∑ σ : Equiv.Perm (Fin Q), ∏ i : Fin Q, ‖(A L)⁻¹ (σ i) i‖ := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [norm_mul, ← norm_prod]
          have hsign : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [hs]
          rw [hsign, one_mul]
      _ ≤ ∑ _σ : Equiv.Perm (Fin Q), ∏ _i : Fin Q, C' := by
          refine Finset.sum_le_sum fun σ _ ↦ ?_
          gcongr with i _
          exact le_trans (hL_inv.2 (σ i) i) (le_max_left C 0)
      _ = K := by
          simp [K, Fintype.card_perm, Fintype.card_fin]
  have h1_le : (1 : ℝ) ≤ ‖(A L).det‖ * K := by
    calc (1 : ℝ) = ‖(1 : ℂ)‖ := by norm_num
      _ = ‖(A L).det‖ * ‖(A L)⁻¹.det‖ := by rw [← hmul_det, norm_mul]
      _ ≤ ‖(A L).det‖ * K := mul_le_mul_of_nonneg_left hinv_det_le (norm_nonneg _)
  linarith

/-- Fixed-aperture rank-1 collapse for multi-target RCS recovery (`Q ≥ 2`) in Section 5 /
Equation (35): along the fixed-aperture trajectory `flightPathPos a L θ N` (`a` independent of `L`),
for any `Q ≥ 2`, arbitrary predicted target locations `yHat : Fin Q → Space3`, and any
`(a θ ω c : ℝ)`, the approximate coupling matrix `ã(L)` converges entrywise to a matrix of rank at
most `1`, so `det(ã(L)) → 0` as `L → ∞` and the uniform bounded-invertibility hypothesis `hinv` of
`multiTargetEstimatedRcs_farField_isBigO` fails. -/
theorem erratum_multitarget_fixed_aperture_rank_one {N Q : ℕ} (hQ : 2 ≤ Q)
    (yHat : Fin Q → Space3) (a θ ω c : ℝ) :
    Filter.Tendsto
        (fun L ↦
          (approxMultiTargetCouplingMatrix yHat (flightPathPos a L θ N) ω c).det)
        Filter.atTop (nhds 0) ∧
      ¬ ∃ C : ℝ, ∀ᶠ L in Filter.atTop,
        IsUnit (approxMultiTargetCouplingMatrix yHat (flightPathPos a L θ N) ω c).det ∧
        ∀ p q : Fin Q,
          ‖(approxMultiTargetCouplingMatrix yHat (flightPathPos a L θ N) ω c)⁻¹ p q‖ ≤ C := by
  set A : ℝ → Matrix (Fin Q) (Fin Q) ℂ := fun L ↦
    approxMultiTargetCouplingMatrix yHat (flightPathPos a L θ N) ω c
  have hdet : Filter.Tendsto (fun L ↦ (A L).det) Filter.atTop (nhds 0) := by
    by_cases hN : N = 0
    · subst hN
      have hzero : ∀ L : ℝ, (A L).det = 0 := by
        intro L
        have hmat : A L = 0 := by
          ext p q
          simp [A, approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply]
        have hne : Nonempty (Fin Q) := ⟨⟨0, by omega⟩⟩
        rw [hmat, Matrix.det_zero]
      simp [hzero]
    · set α : Fin Q → ℝ := fun q ↦ yHat q 1 * Real.sin θ + yHat q 2 * Real.cos θ
      set u : Fin Q → ℂ := fun p ↦ Complex.exp (Complex.I * (2 * ω * α p / c))
      set v : Fin Q → ℂ := fun q ↦ Complex.exp (-Complex.I * (2 * ω * α q / c))
      set M_inf : Matrix (Fin Q) (Fin Q) ℂ := Matrix.of fun p q ↦ u p * v q
      have hentry : ∀ p q : Fin Q,
          Filter.Tendsto (fun L ↦ A L p q) Filter.atTop (nhds (M_inf p q)) := by
        intro p q
        have hterm : ∀ n : Fin N,
            Filter.Tendsto
              (fun L ↦
                (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
                    ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
                  Complex.exp (Complex.I * (2 * ω *
                    (‖flightPathPos a L θ N n - yHat q‖ -
                      ‖flightPathPos a L θ N n - yHat p‖) / c)))
              Filter.atTop (nhds (u p * v q)) := by
          intro n
          set ξ : ℝ := -a / 2 + a * (n : ℝ) / ((N : ℝ) - 1)
          have hflight : ∀ L : ℝ,
              flightPathPos a L θ N n = !₂[ξ, L * Real.sin θ, L * Real.cos θ] :=
            fun L ↦ rfl
          have hp_div := tendsto_sensor_norm_div_id ξ θ (yHat p)
          have hq_div := tendsto_sensor_norm_div_id ξ θ (yHat q)
          have hratio : Filter.Tendsto
              (fun L ↦
                ‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
                  ‖flightPathPos a L θ N n - yHat q‖ ^ 2)
              Filter.atTop (nhds 1) := by
            have hq_sq : Filter.Tendsto
                (fun L ↦ (‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) -
                    yHat p‖ / L) ^ 2 /
                  (‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) -
                    yHat q‖ / L) ^ 2)
                Filter.atTop (nhds ((1 : ℝ) ^ 2 / (1 : ℝ) ^ 2)) :=
              (hp_div.pow 2).div (hq_div.pow 2) (by norm_num)
            rw [one_pow, div_one] at hq_sq
            refine hq_sq.congr' ?_
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with L hL
            have hLne : L ≠ 0 := by linarith
            simp only [hflight]
            rw [div_pow, div_pow, div_div_div_cancel_right₀ (pow_ne_zero 2 hLne)]
          have hp_sub := tendsto_sensor_norm_sub_id ξ θ (yHat p)
          have hq_sub := tendsto_sensor_norm_sub_id ξ θ (yHat q)
          have hdiff : Filter.Tendsto
              (fun L ↦
                ‖flightPathPos a L θ N n - yHat q‖ - ‖flightPathPos a L θ N n - yHat p‖)
              Filter.atTop (nhds (α p - α q)) := by
            have hsub : Filter.Tendsto
                (fun L ↦
                  (‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - yHat q‖ - L) -
                  (‖(!₂[ξ, L * Real.sin θ, L * Real.cos θ] : Space3) - yHat p‖ - L))
                Filter.atTop (nhds (-(α q) - -(α p))) := hq_sub.sub hp_sub
            have hlim : -(α q) - -(α p) = α p - α q := by ring
            rw [hlim] at hsub
            refine hsub.congr' ?_
            filter_upwards with L
            simp only [hflight]
            ring
          have hexp_lim :
              Complex.exp (Complex.I * (2 * (ω : ℂ) * ((α p - α q : ℝ) : ℂ) / (c : ℂ))) =
                u p * v q := by
            dsimp [u, v]
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring
          have hexp_tend : Filter.Tendsto
              (fun L ↦
                Complex.exp (Complex.I * (2 * ω *
                  (‖flightPathPos a L θ N n - yHat q‖ -
                    ‖flightPathPos a L θ N n - yHat p‖) / c)))
              Filter.atTop (nhds (u p * v q)) := by
            have hc_tend : Filter.Tendsto
                (fun L ↦
                  Complex.exp (Complex.I * (2 * (ω : ℂ) *
                    (((‖flightPathPos a L θ N n - yHat q‖ -
                        ‖flightPathPos a L θ N n - yHat p‖ : ℝ) : ℂ)) / (c : ℂ))))
                Filter.atTop
                (nhds (Complex.exp (Complex.I * (2 * (ω : ℂ) *
                  ((α p - α q : ℝ) : ℂ) / (c : ℂ))))) := by
              refine Complex.continuous_exp.tendsto _ |>.comp ?_
              refine tendsto_const_nhds.mul ((tendsto_const_nhds.mul
                (Complex.continuous_ofReal.tendsto _ |>.comp hdiff)).div_const _)
            rw [hexp_lim] at hc_tend
            simpa [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
              Complex.ofReal_ofNat] using hc_tend
          simpa using (Complex.continuous_ofReal.tendsto 1 |>.comp hratio).mul hexp_tend
        have hsum : Filter.Tendsto
            (fun L ↦ ∑ n : Fin N,
              (((‖flightPathPos a L θ N n - yHat p‖ ^ 2 /
                  ‖flightPathPos a L θ N n - yHat q‖ ^ 2 : ℝ)) : ℂ) *
                Complex.exp (Complex.I * (2 * ω *
                  (‖flightPathPos a L θ N n - yHat q‖ -
                    ‖flightPathPos a L θ N n - yHat p‖) / c)))
            Filter.atTop (nhds ((N : ℂ) * (u p * v q))) := by
          simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
            tendsto_finset_sum_nhds Finset.univ _ _ fun n _ ↦ hterm n
        have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
        have havg := hsum.const_mul (1 / (N : ℂ))
        have hmul_id : (1 / (N : ℂ)) * ((N : ℂ) * (u p * v q)) = M_inf p q := by
          dsimp [M_inf]
          field_simp [hN_ne]
        rw [hmul_id] at havg
        simpa [A, approxMultiTargetCouplingMatrix_def, multiTargetCouplingMatrix_apply] using
          havg
      have hdet_lim :
          Filter.Tendsto (fun L ↦ (A L).det) Filter.atTop (nhds M_inf.det) := by
        simp_rw [Matrix.det_apply']
        refine tendsto_finset_sum_nhds Finset.univ _ _ fun σ _ ↦ ?_
        have hprod := tendsto_finset_prod_nhds Finset.univ _ _ fun i _ ↦ hentry (σ i) i
        simpa using hprod.const_mul (((Equiv.Perm.sign σ : ℤ) : ℂ))
      have hM_det : M_inf.det = 0 := by
        let q₀ : Fin Q := ⟨0, by omega⟩
        let q₁ : Fin Q := ⟨1, by omega⟩
        have hq01 : q₀ ≠ q₁ := by
          intro h
          have hv := congr_arg Fin.val h
          simp [q₀, q₁] at hv
        let w : Fin Q → ℂ := fun q ↦
          (if q = q₀ then v q₁ else 0) + (if q = q₁ then -(v q₀) else 0)
        have hw_ne : w ≠ 0 := by
          intro hw0
          have h0 : w q₀ = 0 := congr_fun hw0 q₀
          have h0_eq : w q₀ = v q₁ := by simp [w, hq01]
          rw [h0_eq] at h0
          exact Complex.exp_ne_zero _ h0
        have hw_mul : M_inf *ᵥ w = 0 := by
          ext p
          rw [Matrix.mulVec, dotProduct]
          have hterm : ∀ q : Fin Q, M_inf p q * w q =
              (if q = q₀ then u p * v q₀ * v q₁ else 0) +
                (if q = q₁ then -(u p * v q₁ * v q₀) else 0) := by
            intro q
            by_cases h0 : q = q₀
            · subst h0; simp [M_inf, w, hq01]
            · by_cases h1 : q = q₁
              · subst h1; simp [M_inf, w, hq01.symm]
              · simp [M_inf, w, h0, h1]
          simp only [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
            ↓reduceIte, Pi.zero_apply]
          ring
        exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hw_mul⟩
      rwa [hM_det] at hdet_lim
  exact ⟨hdet, not_bounded_inv_of_tendsto_det_zero A hdet⟩

end Papers.arxiv_2303_03439

end
