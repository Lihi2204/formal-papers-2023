module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Federico Zullo, "Integral representations
   and zeros of the Lommel function and the hypergeometric $_1F_2$ function", arXiv:2312.00426,
   https://arxiv.org/abs/2312.00426v3. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_00426.Defs

import PaperLib.Analysis.SpecialFunctions.Ferrers.CutHypergeometric
import PaperLib.Analysis.SpecialFunctions.Ferrers.FerrersP
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Hypergeometric Identities and Zero-Order Lommel Integral Representations (`arXiv:2312.00426`)

Special-value, derivative, quadratic-transformation, and zero-order integral identities for
Gauss's hypergeometric function `₂F₁` and the Lommel function `s_{0,ν}` in Federico Zullo's
*Integral representations and zeros of the Lommel function and the hypergeometric $_1F_2$
function* (`arXiv:2312.00426`).

## Main declarations

* `Papers.arxiv_2312_00426.ordinaryHypergeometric_half_add_nu`,
  `Papers.arxiv_2312_00426.ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible`,
  `Papers.arxiv_2312_00426.ordinaryHypergeometric_half_pos`,
  `Papers.arxiv_2312_00426.ordinaryHypergeometric_half_sign`:
  Gauss's second summation at `1 / 2` (`Lommel.tex:339`), admissibility nonvanishing, and sign.
* `Papers.arxiv_2312_00426.contiguous_sub_one_ordinaryHypergeometric`,
  `Papers.arxiv_2312_00426.hasDerivAt_rpow_mul_ordinaryHypergeometric_add_one`,
  `Papers.arxiv_2312_00426.hasDerivAt_rpow_mul_ordinaryHypergeometric`:
  contiguous and power-weighted derivative identities for `₂F₁`.
* `Papers.arxiv_2312_00426.ordinaryHypergeometric_goursat_quadratic`:
  Goursat's quadratic transformation (`Lommel.tex:368`).
* `Papers.arxiv_2312_00426.lommelS_zero_eq_integral_sin_sin`,
  `Papers.arxiv_2312_00426.lommelS_zero_eq_integral_arcsin`,
  `Papers.arxiv_2312_00426.lommelKernel_zero_eq`:
  integral representations of `s_{0,ν}(z)` (`Lommel.tex:246`, `250`) and explicit arcsine kernel.

## Source correspondence

* `Lommel.tex:246`, `Lommel.tex:250`:
  `lommelS_zero_eq_integral_sin_sin`, `lommelS_zero_eq_integral_arcsin`, `lommelKernel_zero_eq`.
* `Lommel.tex:321`, `Lommel.tex:339`:
  `hasDerivAt_rpow_mul_ordinaryHypergeometric`, `ordinaryHypergeometric_half_add_nu`,
  `ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible`, `ordinaryHypergeometric_half_sign`.
* `Lommel.tex:368`: `ordinaryHypergeometric_goursat_quadratic`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory PaperLib Set
open scoped BigOperators Nat Real Topology

namespace Papers.arxiv_2312_00426

/-! ### 1. Gauss's Second Summation at `1 / 2` and Kernel Denominator Sign -/

private lemma ofReal_ascPochhammer_eval_real (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

/-- Casting real `ordinaryHypergeometric a b c x` to `ℂ` on `|x| < 1`. -/
theorem ordinaryHypergeometric_ofReal (a b c : ℝ) {x : ℝ} (hx : |x| < 1) :
    ((ordinaryHypergeometric a b c x : ℝ) : ℂ) =
      ordinaryHypergeometric (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) := by
  have hx' : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hxc : ‖(x : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hR := (hasSum_ordinaryHypergeometric (𝕂 := ℝ) a b c hx').map
    Complex.ofRealCLM Complex.ofRealCLM.continuous
  have hC := hasSum_ordinaryHypergeometric (𝕂 := ℂ) (a : ℂ) (b : ℂ) (c : ℂ) hxc
  have heq := hR.unique (hC.congr_fun fun n ↦ ?_)
  · simpa using heq
  · simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_mul,
      Complex.ofReal_pow, ordinaryHypergeometricCoefficient, Complex.ofReal_inv,
      Complex.ofReal_natCast, ofReal_ascPochhammer_eval_real]

/-- Explicit Gamma evaluation of `₂F₁(1/2 + ν, 1/2 - ν; μ + 1/2; 1/2)` (`Lommel.tex:339`). -/
theorem ordinaryHypergeometric_half_add_nu (μ ν : ℝ) (hμ : ∀ n : ℕ, μ + 1 / 2 + n ≠ 0) :
    ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) =
      2 ^ (1 / 2 - μ) * Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2) /
        (Real.Gamma ((μ + ν + 1) / 2) * Real.Gamma ((μ - ν + 1) / 2)) := by
  have hc_ne : ∀ k : ℕ, ((μ + 1 / 2 : ℝ) : ℂ) ≠ -(k : ℂ) := by
    intro k hk
    have hre := congrArg Complex.re hk
    simp only [Complex.ofReal_re, Complex.neg_re, Complex.natCast_re] at hre
    exact hμ k (by linarith)
  have hcut := PaperLib.Complex.ordinaryHypergeometricCut_eq_ordinaryHypergeometric
    ((1 / 2 + ν : ℝ) : ℂ) ((1 / 2 - ν : ℝ) : ℂ) hc_ne (z := (1 / 2 : ℂ)) (by norm_num)
  rw [PaperLib.Complex.ordinaryHypergeometricCut_def] at hcut
  have hsum := PaperLib.Complex.regularizedGaussHGFunCut_half_of_add_eq_one
    ((1 / 2 + ν : ℝ) : ℂ) ((μ + 1 / 2 : ℝ) : ℂ)
  have h1sub : (1 : ℂ) - ((1 / 2 + ν : ℝ) : ℂ) = ((1 / 2 - ν : ℝ) : ℂ) := by
    push_cast; ring
  have h1c : (1 : ℂ) - ((μ + 1 / 2 : ℝ) : ℂ) = ((1 / 2 - μ : ℝ) : ℂ) := by
    push_cast; ring
  have hca : (((μ + 1 / 2 : ℝ) : ℂ) + ((1 / 2 + ν : ℝ) : ℂ)) / 2 =
      (((μ + ν + 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  have hc1a : (((μ + 1 / 2 : ℝ) : ℂ) + 1 - ((1 / 2 + ν : ℝ) : ℂ)) / 2 =
      (((μ - ν + 1) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1sub, h1c, hca, hc1a] at hsum
  have hreal := ordinaryHypergeometric_ofReal (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2)
    (x := (1 : ℝ) / 2) (by norm_num)
  have hhalf_cast : (((1 : ℝ) / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by push_cast; rfl
  rw [hhalf_cast, ← hcut, hsum] at hreal
  have h2pow : (2 : ℂ) ^ ((1 / 2 - μ : ℝ) : ℂ) = ((2 ^ (1 / 2 - μ) : ℝ) : ℂ) := by
    simpa [Complex.ofReal_ofNat] using
      (Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 2) (1 / 2 - μ)).symm
  rw [Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal, h2pow] at hreal
  apply Complex.ofReal_injective
  rw [hreal]
  push_cast
  ring

private lemma gamma_half_add_nu_ne_zero_iff {μ ν : ℝ} :
    Real.Gamma ((μ + ν + 1) / 2) ≠ 0 ∧ Real.Gamma ((μ - ν + 1) / 2) ≠ 0 ↔
      LommelAdmissible μ ν := by
  rw [lommelAdmissible_iff]
  simp only [Ne, Real.Gamma_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun n hn ↦ h1 ⟨n, by push_cast at hn; linarith⟩,
      fun n hn ↦ h2 ⟨n, by push_cast at hn; linarith⟩⟩
  · rintro ⟨h1, h2⟩
    refine ⟨fun ⟨n, hn⟩ ↦ h1 n (by push_cast; linarith),
      fun ⟨n, hn⟩ ↦ h2 n (by push_cast; linarith)⟩

/-- For `-1 / 2 < μ`, the denominator `₂F₁(1/2 + ν, 1/2 - ν; μ + 1/2; 1/2)` of
`lommelKernel μ ν` is nonzero if and only if `LommelAdmissible μ ν`. -/
theorem ordinaryHypergeometric_half_ne_zero_iff_lommelAdmissible {μ : ℝ} (hμ : -1 / 2 < μ)
    (ν : ℝ) :
    ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) ≠ 0 ↔
      LommelAdmissible μ ν := by
  have hμn : ∀ n : ℕ, μ + 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [ordinaryHypergeometric_half_add_nu μ ν hμn]
  have h2 : (2 : ℝ) ^ (1 / 2 - μ) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hg : Real.Gamma (μ + 1 / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnum : 2 ^ (1 / 2 - μ) * Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 hpi) hg
  rw [div_ne_zero_iff, and_iff_right hnum, mul_ne_zero_iff]
  exact gamma_half_add_nu_ne_zero_iff (μ := μ) (ν := ν)

/-- Positivity of `₂F₁(1/2 + ν, 1/2 - ν; μ + 1/2; 1/2)` when `-1 / 2 < μ` and `|ν| < μ + 1`. -/
theorem ordinaryHypergeometric_half_pos {μ ν : ℝ} (hμ : -1 / 2 < μ) (hν : |ν| < μ + 1) :
    0 < ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) := by
  have hμn : ∀ n : ℕ, μ + 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [ordinaryHypergeometric_half_add_nu μ ν hμn]
  have h1 : 0 < (μ + ν + 1) / 2 := by linarith [abs_lt.mp hν]
  have h2 : 0 < (μ - ν + 1) / 2 := by linarith [abs_lt.mp hν]
  exact div_pos
    (mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.Gamma_pos_of_pos h1) (Real.Gamma_pos_of_pos h2))

private lemma gamma_neg_interval_sign {x : ℝ} {k : ℕ} (hlo : -(k + 1 : ℝ) < x)
    (hhi : x < -(k : ℝ)) : 0 < (-1 : ℝ) ^ (k + 1) * Real.Gamma x := by
  induction k generalizing x with
  | zero =>
    simp only [Nat.cast_zero, zero_add, neg_zero, pow_one, neg_one_mul] at hlo hhi ⊢
    have hpos : 0 < Real.Gamma (x + 1) := Real.Gamma_pos_of_pos (by linarith)
    have hrec : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hhi.ne
    have hneg : 0 < (-x) * (-Real.Gamma x) := by
      have : (-x) * (-Real.Gamma x) = x * Real.Gamma x := by ring
      linarith
    exact pos_of_mul_pos_right hneg (by linarith)
  | succ m ih =>
    have hx_ne : x ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hrec : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx_ne
    have ih' := ih (x := x + 1) (by push_cast at hlo ⊢; linarith)
      (by push_cast at hhi ⊢; linarith)
    rw [hrec] at ih'
    have hnegx : x < 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hstep : (-1 : ℝ) ^ (m + 1 + 1) * Real.Gamma x =
        ((-1 : ℝ) ^ (m + 1) * (x * Real.Gamma x)) * (-x)⁻¹ := by
      rw [pow_succ]
      field_simp [hx_ne]
    rw [hstep]
    exact mul_pos ih' (inv_pos.mpr (by linarith))

/-- Exact sign of `₂F₁(1/2 + ν, 1/2 - ν; μ + 1/2; 1/2)` in the negative-Gamma bands
`μ + 2k + 1 < |ν| < μ + 2k + 3` for `-1 / 2 < μ`. -/
theorem ordinaryHypergeometric_half_sign_of_lt {μ ν : ℝ} (hμ : -1 / 2 < μ) {k : ℕ}
    (hlo : μ + (2 * k + 1 : ℕ) < |ν|) (hhi : |ν| < μ + (2 * k + 3 : ℕ)) :
    0 < (-1 : ℝ) ^ (k + 1) *
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) := by
  have hμn : ∀ n : ℕ, μ + 1 / 2 + n ≠ 0 := fun n ↦ by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  rw [ordinaryHypergeometric_half_add_nu μ ν hμn]
  have hnum_pos : 0 < 2 ^ (1 / 2 - μ) * Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2) :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (Real.sqrt_pos.mpr Real.pi_pos))
      (Real.Gamma_pos_of_pos (by linarith))
  have hplus_pos : 0 < (μ + |ν| + 1) / 2 := by
    have : (0 : ℝ) ≤ (2 * k + 1 : ℕ) := Nat.cast_nonneg _
    linarith
  have hGplus : 0 < Real.Gamma ((μ + |ν| + 1) / 2) := Real.Gamma_pos_of_pos hplus_pos
  have hmin_lo : -(k + 1 : ℝ) < (μ - |ν| + 1) / 2 := by
    push_cast at hhi; linarith
  have hmin_hi : (μ - |ν| + 1) / 2 < -(k : ℝ) := by
    push_cast at hlo; linarith
  have hGminus : 0 < (-1 : ℝ) ^ (k + 1) * Real.Gamma ((μ - |ν| + 1) / 2) :=
    gamma_neg_interval_sign hmin_lo hmin_hi
  have hprod_eq :
      Real.Gamma ((μ + ν + 1) / 2) * Real.Gamma ((μ - ν + 1) / 2) =
        Real.Gamma ((μ + |ν| + 1) / 2) * Real.Gamma ((μ - |ν| + 1) / 2) := by
    rcases le_or_gt 0 ν with hν | hν
    · rw [abs_of_nonneg hν]
    · rw [abs_of_neg hν]
      ring_nf
  rw [hprod_eq]
  have hpow_sq : (-1 : ℝ) ^ (k + 1) * (-1 : ℝ) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hG2 : Real.Gamma ((μ - |ν| + 1) / 2) ≠ 0 := fun h0 ↦ by
    rw [h0, mul_zero] at hGminus
    exact lt_irrefl 0 hGminus
  have hpow_ne : ((-1 : ℝ) ^ (k + 1)) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hfrac :
      (-1 : ℝ) ^ (k + 1) * (2 ^ (1 / 2 - μ) * Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2) /
          (Real.Gamma ((μ + |ν| + 1) / 2) * Real.Gamma ((μ - |ν| + 1) / 2))) =
        (2 ^ (1 / 2 - μ) * Real.sqrt Real.pi * Real.Gamma (μ + 1 / 2)) /
          (Real.Gamma ((μ + |ν| + 1) / 2) *
            ((-1 : ℝ) ^ (k + 1) * Real.Gamma ((μ - |ν| + 1) / 2))) := by
    field_simp [hGplus.ne', hG2, hpow_ne]
    rw [sq, hpow_sq, one_mul]
  rw [hfrac]
  exact div_pos hnum_pos (mul_pos hGplus hGminus)

/-- Exact sign formula for `₂F₁(1/2 + ν, 1/2 - ν; μ + 1/2; 1/2)` whenever `-1 / 2 < μ`
and `LommelAdmissible μ ν`. -/
theorem ordinaryHypergeometric_half_sign {μ ν : ℝ} (hμ : -1 / 2 < μ)
    (hadm : LommelAdmissible μ ν) :
    0 < (if |ν| < μ + 1 then (1 : ℝ) else (-1 : ℝ) ^ (⌊-(μ - |ν| + 1) / 2⌋₊ + 1)) *
      ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ + 1 / 2) ((1 : ℝ) / 2) := by
  rw [lommelAdmissible_iff] at hadm
  split_ifs with hν
  · rw [one_mul]
    exact ordinaryHypergeometric_half_pos hμ hν
  · have hne : |ν| ≠ μ + 1 := by
      intro heq
      rcases le_or_gt 0 ν with hle | hlt
      · rw [abs_of_nonneg hle] at heq
        exact hadm.2 0 (by push_cast; linarith)
      · rw [abs_of_neg hlt] at heq
        exact hadm.1 0 (by push_cast; linarith)
    have hgt : μ + 1 < |ν| := lt_of_le_of_ne (not_lt.mp hν) hne.symm
    set x : ℝ := -(μ - |ν| + 1) / 2
    have hx_pos : 0 < x := by dsimp [x]; linarith
    set k : ℕ := ⌊x⌋₊
    have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hk_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
    have hk_ne : (k : ℝ) ≠ x := by
      intro heq
      have hmin : μ - |ν| = -((2 * k + 1 : ℕ) : ℝ) := by
        dsimp [x] at heq; push_cast; linarith
      rcases le_or_gt 0 ν with hle | hlt
      · rw [abs_of_nonneg hle] at hmin
        exact hadm.2 k hmin
      · rw [abs_of_neg hlt] at hmin
        exact hadm.1 k (by linarith)
    have hk_strict : (k : ℝ) < x := lt_of_le_of_ne hk_le hk_ne
    exact ordinaryHypergeometric_half_sign_of_lt hμ
      (by dsimp [x] at hk_strict; push_cast; linarith)
      (by dsimp [x] at hk_lt; push_cast; linarith)

/-! ### 2. Contiguous and Power-Weighted Derivative Identities for `₂F₁` -/

private lemma eval_ascPochhammer_succ_left_field {K : Type*} [Field K] (a : K) (m : ℕ) :
    (ascPochhammer K (m + 1)).eval a = a * (ascPochhammer K m).eval (a + 1) := by
  have ha : (Polynomial.X + 1 : Polynomial K) =
      (Polynomial.X + 1 : Polynomial ℕ).map (algebraMap ℕ K) := by
    simp
  rw [ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X, ha,
    ascPochhammer_eval_comp]
  simp

/-- Contiguous derivative identity for Gauss's hypergeometric function on `‖z‖ < 1`:
`(c - 1) * ₂F₁(a, b; c - 1; z) = (c - 1) * ₂F₁(a, b; c; z) + z * deriv (₂F₁ a b c) z`. -/
theorem contiguous_sub_one_ordinaryHypergeometric {𝕂 : Type*} [RCLike 𝕂] (a b : 𝕂) {c : 𝕂}
    (hc1 : ∀ n : ℕ, (c - 1) + n ≠ 0) {z : 𝕂} (hz : ‖z‖ < 1) :
    (c - 1) * ordinaryHypergeometric a b (c - 1) z =
      (c - 1) * ordinaryHypergeometric a b c z + z * deriv (ordinaryHypergeometric a b c) z := by
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, sub_add_cancel] using hc1 (n + 1)
  have hc0 : c ≠ 0 := by simpa using hc 0
  have hc1_0 : c - 1 ≠ 0 := by simpa using hc1 0
  rw [deriv_ordinaryHypergeometric a b hc hz]
  have hs0 := (hasSum_ordinaryHypergeometric a b (c - 1) hz).mul_left (c - 1)
  have hs1 := (hasSum_ordinaryHypergeometric a b c hz).mul_left (c - 1)
  have hs2 := ((hasSum_ordinaryHypergeometric (a + 1) (b + 1) (c + 1) hz).mul_left
    (a * b / c)).mul_left z
  rw [← hasSum_nat_add_iff' 1] at hs0 hs1
  simp only [Finset.range_one, Finset.sum_singleton, ordinaryHypergeometricCoefficient,
    Nat.factorial_zero, Nat.cast_one, inv_one, ascPochhammer_zero, Polynomial.eval_one,
    mul_one, pow_zero] at hs0 hs1
  have hsum := hs0.unique ((hs1.add hs2).congr_fun fun m ↦ ?_)
  · linear_combination hsum
  · have hpoch_c_add1 : (ascPochhammer 𝕂 m).eval (c + 1) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hc (j + 1) (by push_cast; linear_combination hj)
    have hpoch_c_m : (ascPochhammer 𝕂 m).eval c ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact hc j (by linear_combination hj)
    have h1 : (ascPochhammer 𝕂 (m + 1)).eval (c - 1) =
        (c - 1) * (ascPochhammer 𝕂 m).eval c := by
      simpa [sub_add_cancel] using eval_ascPochhammer_succ_left_field (c - 1) m
    have h2 : (ascPochhammer 𝕂 (m + 1)).eval c = c * (ascPochhammer 𝕂 m).eval (c + 1) :=
      eval_ascPochhammer_succ_left_field c m
    have h3 : c * (ascPochhammer 𝕂 m).eval (c + 1) = (ascPochhammer 𝕂 m).eval c * (c + m) := by
      rw [← h2, ascPochhammer_succ_eval m c]
    have hm_ne : ((m ! : 𝕂)) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hm1_ne : ((m + 1 : ℕ) : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    simp only [ordinaryHypergeometricCoefficient, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    rw [eval_ascPochhammer_succ_left_field a m, eval_ascPochhammer_succ_left_field b m, h1, h2]
    field_simp [hc0, hc1_0, hm_ne, hm1_ne, hpoch_c_m, hpoch_c_add1]
    push_cast
    linear_combination a * b * (ascPochhammer 𝕂 m).eval (a + 1) *
      (ascPochhammer 𝕂 m).eval (b + 1) * z ^ m * z * h3

/-- Shifted power-weighted derivative of `₂F₁(a, b; c; x)` on `(0, 1)`, valid for all `c`
with `c + n ≠ 0` (`∀ n : ℕ`), including `c = 1`. -/
theorem hasDerivAt_rpow_mul_ordinaryHypergeometric_add_one (a b : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ (c - 1) * ordinaryHypergeometric a b c t)
      ((c - 1) * x ^ (c - 2) * ordinaryHypergeometric a b c x +
        a * b / c * x ^ (c - 1) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x) x := by
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (c - 1)) ((c - 1) * x ^ (c - 2)) x := by
    simpa [show c - 1 - 1 = c - 2 by ring] using
      (Real.hasDerivAt_rpow_const (Or.inl hx0.ne') (p := c - 1))
  have hhg := hasDerivAt_ordinaryHypergeometric a b hc hx_norm
  refine (hpow.mul hhg).congr_deriv ?_
  ring

/-- Power-weighted derivative of `₂F₁(a, b; c; x)` on `(0, 1)` when `(c - 1) + n ≠ 0`
(`∀ n : ℕ`). -/
theorem hasDerivAt_rpow_mul_ordinaryHypergeometric (a b : ℝ) {c : ℝ}
    (hc1 : ∀ n : ℕ, (c - 1) + n ≠ 0) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (fun t : ℝ ↦ t ^ (c - 1) * ordinaryHypergeometric a b c t)
      ((c - 1) * x ^ (c - 2) * ordinaryHypergeometric a b (c - 1) x) x := by
  have hc : ∀ n : ℕ, c + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, sub_add_cancel] using hc1 (n + 1)
  have hx_norm : ‖x‖ < 1 := by rw [Real.norm_eq_abs, abs_of_pos hx0]; exact hx1
  have hcont := contiguous_sub_one_ordinaryHypergeometric a b hc1 hx_norm
  rw [deriv_ordinaryHypergeometric a b hc hx_norm] at hcont
  have hx_pow : x ^ (c - 1) = x * x ^ (c - 2) := by
    calc x ^ (c - 1) = x ^ (1 + (c - 2)) := by ring_nf
      _ = x ^ (1 : ℝ) * x ^ (c - 2) := Real.rpow_add hx0 1 (c - 2)
      _ = x * x ^ (c - 2) := by rw [Real.rpow_one]
  refine (hasDerivAt_rpow_mul_ordinaryHypergeometric_add_one a b hc hx0 hx1).congr_deriv ?_
  calc (c - 1) * x ^ (c - 2) * ordinaryHypergeometric a b c x +
        a * b / c * x ^ (c - 1) * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x
      = x ^ (c - 2) * ((c - 1) * ordinaryHypergeometric a b c x +
          x * (a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) x)) := by
        rw [hx_pow]; ring
    _ = (c - 1) * x ^ (c - 2) * ordinaryHypergeometric a b (c - 1) x := by
        rw [← hcont]; ring

/-! ### 3. Goursat Quadratic Transformation (`Lommel.tex:368`) -/

private lemma goursat_arg_norm_lt_one {x : ℝ} (hx : x ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 2)) :
    ‖4 * x * (1 - x)‖ < 1 := by
  rw [Real.norm_eq_abs, abs_lt]
  have h1 : 4 * x * (1 - x) = 1 - (1 - 2 * x) ^ 2 := by ring
  have h2 : 0 < 1 - 2 * x := by linarith [hx.2]
  constructor
  · have hx_lo : -(1 / 8 : ℝ) < x := hx.1
    have h1x : 1 - x < 9 / 8 := by linarith
    nlinarith
  · have : 0 < (1 - 2 * x) ^ 2 := sq_pos_of_pos h2
    linarith

private lemma goursat_rhs_ode (μ ν : ℝ) (hμ : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0)
    {x : ℝ} (hx : x ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 2)) :
    let c := μ - 1 / 2
    let H : ℝ → ℝ := fun t ↦
      (1 - 2 * t) * (1 - t) ^ (c - 1) *
        ordinaryHypergeometric ((μ + ν) / 2) ((μ - ν) / 2) c (4 * t * (1 - t))
    x * (1 - x) * deriv (deriv H) x + (c - 2 * x) * deriv H x - (1 / 4 - ν ^ 2) * H x = 0 := by
  intro c H
  set A := (μ + ν) / 2
  set B := (μ - ν) / 2
  set F : ℝ → ℝ := ordinaryHypergeometric A B c
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [c, add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hμ (n + 1)
  have h1x_pos : 0 < 1 - x := by linarith [hx.2]
  have hIoo_ball : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 2), ‖4 * t * (1 - t)‖ < 1 :=
    fun _ ht ↦ goursat_arg_norm_lt_one ht
  have hw_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ 4 * s * (1 - s)) (4 * (1 - 2 * t)) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul 4).mul ((hasDerivAt_id t).const_sub 1)
    refine h.congr_deriv ?_
    simp; ring
  have hF_d1 : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 2),
      HasDerivAt (fun s ↦ F (4 * s * (1 - s))) (4 * (1 - 2 * t) * deriv F (4 * t * (1 - t))) t :=
    fun t ht ↦ by
      have hF := hasDerivAt_ordinaryHypergeometric A B hμ (hIoo_ball t ht)
      rw [← deriv_ordinaryHypergeometric A B hμ (hIoo_ball t ht)] at hF
      exact (hF.comp t (hw_deriv t)).congr_deriv (by ring)
  have hp_d1 : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 2),
      HasDerivAt (fun s ↦ (1 - 2 * s) * (1 - s) ^ (c - 1))
        ((1 - t) ^ (c - 2) * (-c - 1 + 2 * c * t)) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s) (-2) t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_sub (1 : ℝ)
    have hrpow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ (c - 1)) (-(c - 1) * (1 - t) ^ (c - 2)) t := by
      have h := (hasDerivAt_id t).const_sub (1 : ℝ) |>.rpow_const (Or.inl h1t.ne') (p := c - 1)
      exact h.congr_deriv (by simp [show c - 1 - 1 = c - 2 by ring])
    refine (hlin.mul hrpow).congr_deriv ?_
    have h1t_pow : (1 - t) ^ (c - 1) = (1 - t) * (1 - t) ^ (c - 2) := by
      calc (1 - t) ^ (c - 1) = (1 - t) ^ (1 + (c - 2)) := by ring_nf
        _ = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (c - 2) := Real.rpow_add h1t 1 (c - 2)
        _ = (1 - t) * (1 - t) ^ (c - 2) := by rw [Real.rpow_one]
    rw [h1t_pow]; ring
  let U : ℝ → ℝ := fun t ↦
    (-c - 1 + 2 * c * t) * F (4 * t * (1 - t)) +
      4 * (1 - t) * (1 - 2 * t) ^ 2 * deriv F (4 * t * (1 - t))
  have hH_d1 : ∀ t ∈ Set.Ioo (-(1 / 8 : ℝ)) (1 / 2),
      HasDerivAt H ((1 - t) ^ (c - 2) * U t) t := fun t ht ↦ by
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have h := (hp_d1 t ht).mul (hF_d1 t ht)
    refine h.congr_deriv ?_
    have h1t_pow : (1 - t) ^ (c - 1) = (1 - t) * (1 - t) ^ (c - 2) := by
      calc (1 - t) ^ (c - 1) = (1 - t) ^ (1 + (c - 2)) := by ring_nf
        _ = (1 - t) ^ (1 : ℝ) * (1 - t) ^ (c - 2) := Real.rpow_add h1t 1 (c - 2)
        _ = (1 - t) * (1 - t) ^ (c - 2) := by rw [Real.rpow_one]
    dsimp only [U]
    rw [h1t_pow]; ring
  have hev_d1 : deriv H =ᶠ[𝓝 x] fun t ↦ (1 - t) ^ (c - 2) * U t := by
    filter_upwards [(isOpen_Ioo (a := -(1 / 8 : ℝ)) (b := 1 / 2)).mem_nhds hx] with t ht
    exact (hH_d1 t ht).deriv
  have hF'_d : HasDerivAt (fun s ↦ deriv F (4 * s * (1 - s)))
      (4 * (1 - 2 * x) * deriv (deriv F) (4 * x * (1 - x))) x := by
    have hnhd : deriv F =ᶠ[𝓝 (4 * x * (1 - x))]
        fun w ↦ A * B / c * ordinaryHypergeometric (A + 1) (B + 1) (c + 1) w := by
      have hmem : 4 * x * (1 - x) ∈ Metric.ball (0 : ℝ) 1 := by
        rw [Metric.mem_ball, dist_zero_right]
        exact hIoo_ball x hx
      filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
      rw [Metric.mem_ball, dist_zero_right] at hw
      exact deriv_ordinaryHypergeometric A B hμ hw
    have hdF : HasDerivAt (deriv F) (deriv (deriv F) (4 * x * (1 - x))) (4 * x * (1 - x)) := by
      have h' := (hasDerivAt_ordinaryHypergeometric (A + 1) (B + 1) hc1 (hIoo_ball x hx)).const_mul
        (A * B / c)
      have h'' := h'.congr_of_eventuallyEq hnhd
      rw [h''.deriv]
      exact h''
    refine (hdF.comp x (hw_deriv x)).congr_deriv ?_
    ring
  have hU_d : HasDerivAt U
      (2 * c * F (4 * x * (1 - x)) +
        ((-c - 1 + 2 * c * x) * (4 * (1 - 2 * x)) -
          4 * (1 - 2 * x) ^ 2 - 16 * (1 - x) * (1 - 2 * x)) * deriv F (4 * x * (1 - x)) +
        16 * (1 - x) * (1 - 2 * x) ^ 3 * deriv (deriv F) (4 * x * (1 - x))) x := by
    have hL1 : HasDerivAt (fun t : ℝ ↦ -c - 1 + 2 * c * t) (2 * c) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 * c)).const_add (-c - 1)
    have hL2 : HasDerivAt (fun t : ℝ ↦ 4 * (1 - t) * (1 - 2 * t) ^ 2)
        (-4 * (1 - 2 * x) ^ 2 - 16 * (1 - x) * (1 - 2 * x)) x := by
      have ha : HasDerivAt (fun t : ℝ ↦ 4 * (1 - t)) (-4) x := by
        have h := ((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul 4
        refine h.congr_deriv ?_
        simp
      have hb : HasDerivAt (fun t : ℝ ↦ (1 - 2 * t) ^ 2) (-4 * (1 - 2 * x)) x := by
        have hlin : HasDerivAt (fun t : ℝ ↦ 1 - 2 * t) (-2) x := by
          simpa using ((hasDerivAt_id x).const_mul 2).const_sub (1 : ℝ)
        refine ((hasDerivAt_pow 2 (1 - 2 * x)).comp x hlin).congr_deriv ?_
        ring
      exact (ha.mul hb).congr_deriv (by ring)
    refine ((hL1.mul (hF_d1 x hx)).add (hL2.mul hF'_d)).congr_deriv ?_
    ring
  have hpow2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ (c - 2))
      (-(c - 2) * (1 - x) ^ (c - 3)) x := by
    have h := (hasDerivAt_id x).const_sub (1 : ℝ) |>.rpow_const (Or.inl h1x_pos.ne') (p := c - 2)
    exact h.congr_deriv (by simp [show c - 2 - 1 = c - 3 by ring])
  have hH_d2 : HasDerivAt (deriv H)
      (-(c - 2) * (1 - x) ^ (c - 3) * U x + (1 - x) ^ (c - 2) *
        (2 * c * F (4 * x * (1 - x)) +
          ((-c - 1 + 2 * c * x) * (4 * (1 - 2 * x)) -
            4 * (1 - 2 * x) ^ 2 - 16 * (1 - x) * (1 - 2 * x)) * deriv F (4 * x * (1 - x)) +
          16 * (1 - x) * (1 - 2 * x) ^ 3 * deriv (deriv F) (4 * x * (1 - x)))) x :=
    (hpow2.mul hU_d).congr_of_eventuallyEq hev_d1
  have h1x_p2 : (1 - x) * (1 - x) ^ (c - 3) = (1 - x) ^ (c - 2) := by
    calc (1 - x) * (1 - x) ^ (c - 3) = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (c - 3) := by
          rw [Real.rpow_one]
      _ = (1 - x) ^ (1 + (c - 3)) := (Real.rpow_add h1x_pos 1 (c - 3)).symm
      _ = (1 - x) ^ (c - 2) := by ring_nf
  have h1x_p1 : (1 - x) * (1 - x) ^ (c - 2) = (1 - x) ^ (c - 1) := by
    calc (1 - x) * (1 - x) ^ (c - 2) = (1 - x) ^ (1 : ℝ) * (1 - x) ^ (c - 2) := by
          rw [Real.rpow_one]
      _ = (1 - x) ^ (1 + (c - 2)) := (Real.rpow_add h1x_pos 1 (c - 2)).symm
      _ = (1 - x) ^ (c - 1) := by ring_nf
  have hode := ordinaryHypergeometric_ode A B hμ (hIoo_ball x hx)
  have hA_add_B : A + B + 1 = c + 3 / 2 := by dsimp [A, B, c]; ring
  have hAB' : A * B = (c ^ 2 + c + (1 / 4 - ν ^ 2)) / 4 := by dsimp [A, B, c]; ring
  have h1w : 1 - 4 * x * (1 - x) = (1 - 2 * x) ^ 2 := by ring
  rw [hH_d2.deriv, (hH_d1 x hx).deriv]
  dsimp only [H, U]
  set w := 4 * x * (1 - x)
  set u0 := (-c - 1 + 2 * c * x) * F w + 4 * (1 - x) * (1 - 2 * x) ^ 2 * deriv F w
  set u1 := 2 * c * F w +
    ((-c - 1 + 2 * c * x) * (4 * (1 - 2 * x)) -
      4 * (1 - 2 * x) ^ 2 - 16 * (1 - x) * (1 - 2 * x)) * deriv F w +
    16 * (1 - x) * (1 - 2 * x) ^ 3 * deriv (deriv F) w
  have hLHS :
      x * (1 - x) * (-(c - 2) * (1 - x) ^ (c - 3) * u0 + (1 - x) ^ (c - 2) * u1) +
        (c - 2 * x) * ((1 - x) ^ (c - 2) * u0) -
        (1 / 4 - ν ^ 2) * ((1 - 2 * x) * (1 - x) ^ (c - 1) * F w) =
      (-(c - 2) * x * u0 + x * (1 - x) * u1 + (c - 2 * x) * u0 -
        (1 / 4 - ν ^ 2) * (1 - 2 * x) * (1 - x) * F w) * (1 - x) ^ (c - 2) := by
    linear_combination -((c - 2) * x * u0) * h1x_p2 +
      ((1 / 4 - ν ^ 2) * (1 - 2 * x) * F w) * h1x_p1
  have hRHS :
      4 * (1 - 2 * x) * (1 - x) ^ (c - 1) *
          (w * (1 - w) * deriv (deriv F) w + (c - (A + B + 1) * w) * deriv F w - A * B * F w) =
        (4 * (1 - 2 * x) * (1 - x) *
          (w * (1 - 2 * x) ^ 2 * deriv (deriv F) w +
            (c - (c + 3 / 2) * w) * deriv F w -
            (c ^ 2 + c + (1 / 4 - ν ^ 2)) / 4 * F w)) * (1 - x) ^ (c - 2) := by
    rw [h1w, hA_add_B, hAB']
    linear_combination -4 * (1 - 2 * x) *
      (w * (1 - 2 * x) ^ 2 * deriv (deriv F) w + (c - (c + 3 / 2) * w) * deriv F w -
        (c ^ 2 + c + (1 / 4 - ν ^ 2)) / 4 * F w) * h1x_p1
  have hpoly :
      -(c - 2) * x * u0 + x * (1 - x) * u1 + (c - 2 * x) * u0 -
          (1 / 4 - ν ^ 2) * (1 - 2 * x) * (1 - x) * F w =
        4 * (1 - 2 * x) * (1 - x) *
          (w * (1 - 2 * x) ^ 2 * deriv (deriv F) w +
            (c - (c + 3 / 2) * w) * deriv F w -
            (c ^ 2 + c + (1 / 4 - ν ^ 2)) / 4 * F w) := by
    dsimp only [u0, u1, w]
    ring
  rw [hLHS, hpoly, ← hRHS]
  change 4 * (1 - 2 * x) * (1 - x) ^ (c - 1) *
    (w * (1 - w) * deriv (deriv F) w + (c - (A + B + 1) * w) * deriv F w - A * B * F w) = 0
  rw [hode, mul_zero]

private lemma analyticOnNhd_one_sub_rpow (p : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ (1 - t) ^ p) (Set.Ioo (-(1 / 8 : ℝ)) (1 / 2)) := by
  have hlog : AnalyticOnNhd ℝ (fun t : ℝ ↦ Real.exp (p * Real.log (1 - t)))
      (Set.Ioo (-(1 / 8 : ℝ)) (1 / 2)) :=
    (analyticOnNhd_const.mul
      ((analyticOnNhd_const.sub analyticOnNhd_id).log fun x hx ↦ by
        dsimp; linarith [hx.2])).rexp
  exact hlog.congr isOpen_Ioo fun t ht ↦ by
    rw [Real.rpow_def_of_pos (by linarith [ht.2]) p, mul_comm]

private lemma iteratedDeriv_linear_zero (a b : ℝ) (i : ℕ) :
    iteratedDeriv i (fun t : ℝ ↦ a - b * t) 0 = if i = 0 then a else if i = 1 then -b else 0 := by
  have hd : deriv (fun t : ℝ ↦ a - b * t) = fun _ ↦ -b := by
    ext t
    exact ((((hasDerivAt_id t).const_mul b).const_sub a).congr_deriv (by simp)).deriv
  rcases i with _ | _ | k
  · simp
  · simp [iteratedDeriv_succ', hd]
  · simp [iteratedDeriv_succ', hd]

private lemma iteratedDeriv_quad_zero (i : ℕ) :
    iteratedDeriv i (fun t : ℝ ↦ t - t ^ 2) 0 =
      if i = 1 then 1 else if i = 2 then -2 else 0 := by
  have hd : deriv (fun t : ℝ ↦ t - t ^ 2) = fun t : ℝ ↦ 1 - 2 * t := by
    ext t
    exact (((hasDerivAt_id t).sub (hasDerivAt_pow 2 t)).congr_deriv (by simp)).deriv
  rcases i with _ | k
  · simp
  · rw [iteratedDeriv_succ', hd, iteratedDeriv_linear_zero 1 2 k]
    rcases k with _ | _ | m <;> simp

/-- **Goursat's quadratic transformation** (`Lommel.tex:368`) in cleared-denominator form on
`[0, 1 / 2)`. -/
theorem ordinaryHypergeometric_goursat_quadratic_mul (μ ν : ℝ)
    (hμ : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) x =
      (1 - 2 * x) * (1 - x) ^ (μ - 3 / 2) *
        ordinaryHypergeometric ((μ + ν) / 2) ((μ - ν) / 2) (μ - 1 / 2) (4 * x * (1 - x)) := by
  set c := μ - 1 / 2
  set U : Set ℝ := Set.Ioo (-(1 / 8 : ℝ)) (1 / 2)
  let G : ℝ → ℝ := ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) c
  let H : ℝ → ℝ := fun t ↦
    (1 - 2 * t) * (1 - t) ^ (c - 1) *
      ordinaryHypergeometric ((μ + ν) / 2) ((μ - ν) / 2) c (4 * t * (1 - t))
  let y : ℝ → ℝ := G - H
  have hU_sub : U ⊆ Metric.ball (0 : ℝ) 1 := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have hG_an : AnalyticOnNhd ℝ G U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ (1 / 2 + ν) (1 / 2 - ν) c).mono hU_sub
  have hH_an : AnalyticOnNhd ℝ H U := by
    have hpoly : AnalyticOnNhd ℝ (fun t : ℝ ↦ 1 - 2 * t) U :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)
    have hrpow : AnalyticOnNhd ℝ (fun t : ℝ ↦ (1 - t) ^ (c - 1)) U :=
      analyticOnNhd_one_sub_rpow (c - 1)
    have hw : AnalyticOnNhd ℝ (fun t : ℝ ↦ 4 * t * (1 - t)) U :=
      (analyticOnNhd_const.mul analyticOnNhd_id).mul (analyticOnNhd_const.sub analyticOnNhd_id)
    have hF_an : AnalyticOnNhd ℝ
        (fun t : ℝ ↦ ordinaryHypergeometric ((μ + ν) / 2) ((μ - ν) / 2) c (4 * t * (1 - t)))
        U :=
      (TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ ((μ + ν) / 2) ((μ - ν) / 2) c).comp hw
        fun t ht ↦ by
          rw [Metric.mem_ball, dist_zero_right]
          exact goursat_arg_norm_lt_one ht
    exact (hpoly.mul hrpow).mul hF_an
  have hy_an : AnalyticOnNhd ℝ y U := hG_an.sub hH_an
  have h0_mem : (0 : ℝ) ∈ U := ⟨by norm_num, by norm_num⟩
  have hG_ode : ∀ t ∈ U,
      t * (1 - t) * deriv (deriv G) t + (c - 2 * t) * deriv G t - (1 / 4 - ν ^ 2) * G t = 0 := by
    intro t ht
    have hnorm : ‖t‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU_sub ht
    have hode := ordinaryHypergeometric_ode (1 / 2 + ν) (1 / 2 - ν) hμ hnorm
    have h1 : (1 / 2 + ν) + (1 / 2 - ν) + 1 = 2 := by ring
    have h2 : (1 / 2 + ν) * (1 / 2 - ν) = 1 / 4 - ν ^ 2 := by ring
    rw [h1, h2] at hode
    exact hode
  have hH_ode : ∀ t ∈ U,
      t * (1 - t) * deriv (deriv H) t + (c - 2 * t) * deriv H t - (1 / 4 - ν ^ 2) * H t = 0 :=
    fun t ht ↦ goursat_rhs_ode μ ν hμ ht
  have hy_ode : ∀ t ∈ U,
      (t - t ^ 2) * deriv (deriv y) t + (c - 2 * t) * deriv y t - (1 / 4 - ν ^ 2) * y t = 0 := by
    intro t ht
    have hd1 : deriv y t = deriv G t - deriv H t := by
      have hev : y =ᶠ[𝓝 t] fun s ↦ G s - H s := Eventually.of_forall fun _ ↦ rfl
      rw [hev.deriv_eq]
      exact deriv_sub (hG_an t ht).differentiableAt (hH_an t ht).differentiableAt
    have hd2 : deriv (deriv y) t = deriv (deriv G) t - deriv (deriv H) t := by
      have hev : deriv y =ᶠ[𝓝 t] fun s ↦ deriv G s - deriv H s := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        exact deriv_sub ((hG_an s hs).differentiableAt) ((hH_an s hs).differentiableAt)
      rw [hev.deriv_eq]
      exact deriv_sub ((hG_an.deriv t ht).differentiableAt) ((hH_an.deriv t ht).differentiableAt)
    rw [hd1, hd2]
    dsimp only [y, Pi.sub_apply]
    linear_combination hG_ode t ht - hH_ode t ht
  have hy_deriv_zero : ∀ n : ℕ, iteratedDeriv n y 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases n with _ | m
      · dsimp only [iteratedDeriv_zero, y, Pi.sub_apply, G, H]
        simp
      · have hL_zero :
            iteratedDeriv m (fun t : ℝ ↦
              (t - t ^ 2) * deriv (deriv y) t + (c - 2 * t) * deriv y t -
                (1 / 4 - ν ^ 2) * y t) 0 = 0 := by
          have hev : (fun t : ℝ ↦
              (t - t ^ 2) * deriv (deriv y) t + (c - 2 * t) * deriv y t -
                (1 / 4 - ν ^ 2) * y t) =ᶠ[𝓝 (0 : ℝ)] 0 := by
            filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with t ht
            exact hy_ode t ht
          rw [hev.iteratedDeriv_eq m]
          simp
        have hy_cd : ContDiffAt ℝ ⊤ y 0 := (hy_an 0 h0_mem).contDiffAt
        have hy1_cd : ContDiffAt ℝ m (deriv y) 0 := (hy_an.deriv 0 h0_mem).contDiffAt.of_le le_top
        have hy2_cd : ContDiffAt ℝ m (deriv (deriv y)) 0 :=
          (hy_an.deriv.deriv 0 h0_mem).contDiffAt.of_le le_top
        have hq_cd : ContDiffAt ℝ m (fun t : ℝ ↦ t - t ^ 2) 0 :=
          (contDiffAt_id.sub (contDiffAt_id.pow 2)).of_le le_top
        have hl_cd : ContDiffAt ℝ m (fun t : ℝ ↦ c - 2 * t) 0 :=
          (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).of_le le_top
        have hsum_cd : ContDiffAt ℝ m
            (fun t : ℝ ↦ (t - t ^ 2) * deriv (deriv y) t + (c - 2 * t) * deriv y t) 0 :=
          (hq_cd.mul hy2_cd).add (hl_cd.mul hy1_cd)
        have hsc_cd : ContDiffAt ℝ m (fun t : ℝ ↦ (1 / 4 - ν ^ 2) * y t) 0 :=
          (contDiffAt_const.mul (hy_cd.of_le le_top))
        rw [iteratedDeriv_fun_sub hsum_cd hsc_cd,
          iteratedDeriv_fun_add (hq_cd.mul hy2_cd) (hl_cd.mul hy1_cd),
          iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul hq_cd hy2_cd,
          iteratedDeriv_fun_mul hl_cd hy1_cd] at hL_zero
        have hT1 :
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                iteratedDeriv i (fun t : ℝ ↦ t - t ^ 2) 0 *
                iteratedDeriv (m - i) (deriv (deriv y)) 0 =
              (m : ℝ) * iteratedDeriv (m + 1) y 0 := by
          have hterm : ∀ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ t - t ^ 2) 0 *
                iteratedDeriv (m - i) (deriv (deriv y)) 0 =
              if i = 1 then (m : ℝ) * iteratedDeriv (m + 1) y 0 else 0 := by
            intro i hi
            rw [iteratedDeriv_quad_zero i]
            rcases eq_or_ne i 1 with rfl | hi1
            · simp only [↓reduceIte, Nat.choose_one_right, mul_one]
              rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
              have hm1 : 1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [show m - 1 + 1 + 1 = m + 1 by omega]
            · rcases eq_or_ne i 2 with rfl | hi2
              · simp only [hi1, ↓reduceIte]
                have hm2 : 2 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
                rw [← iteratedDeriv_succ', ← iteratedDeriv_succ',
                  show m - 2 + 1 + 1 = m by omega, ih m (by omega)]
                ring
              · simp [hi1, hi2]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          by_cases hm : 1 ∈ Finset.range (m + 1)
          · simp [hm]
          · have hm0 : m = 0 := by rw [Finset.mem_range, not_lt] at hm; omega
            simp [hm0]
        have hT2 :
            ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
                iteratedDeriv i (fun t : ℝ ↦ c - 2 * t) 0 *
                iteratedDeriv (m - i) (deriv y) 0 =
              c * iteratedDeriv (m + 1) y 0 := by
          have hterm : ∀ i ∈ Finset.range (m + 1),
              (m.choose i : ℝ) * iteratedDeriv i (fun t : ℝ ↦ c - 2 * t) 0 *
                iteratedDeriv (m - i) (deriv y) 0 =
              if i = 0 then c * iteratedDeriv (m + 1) y 0 else 0 := by
            intro i hi
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rcases eq_or_ne i 0 with rfl | hi0
            · simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul,
                iteratedDeriv_linear_zero, Nat.sub_zero]
              rw [← iteratedDeriv_succ']
            · have hi_gt : m - i + 1 < m + 1 := by omega
              rw [← iteratedDeriv_succ', ih (m - i + 1) hi_gt, mul_zero]
              simp [hi0]
          rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
          simp
        have hT3 : iteratedDeriv m y 0 = 0 := ih m (Nat.lt_succ_self m)
        rw [hT1, hT2, hT3, mul_zero, sub_zero] at hL_zero
        have hfac : (c + m) * iteratedDeriv (m + 1) y 0 = 0 := by linear_combination hL_zero
        exact (mul_eq_zero.mp hfac).resolve_left (hμ m)
  have hord_top : analyticOrderAt y 0 = ⊤ := by
    cases h : analyticOrderAt y 0 with
    | top => rfl
    | coe n =>
      exfalso
      have hle : ((n + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt y 0 :=
        (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hy_an 0 h0_mem)).mpr
          fun i _ ↦ hy_deriv_zero i
      rw [h] at hle
      exact Nat.not_succ_le_self n (WithTop.coe_le_coe.mp hle)
  have hev_zero : y =ᶠ[𝓝 (0 : ℝ)] 0 := analyticOrderAt_eq_top.mp hord_top
  have hy_eq : Set.EqOn y 0 U :=
    hy_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioo h0_mem hev_zero
  have hxU : x ∈ U := ⟨by linarith [hx.1], hx.2⟩
  have hyx := hy_eq hxU
  dsimp only [y, Pi.sub_apply, Pi.zero_apply, G, H, c] at hyx
  rw [show μ - 1 / 2 - 1 = μ - 3 / 2 by ring] at hyx
  exact sub_eq_zero.mp hyx

/-- **Goursat's quadratic transformation** (`Lommel.tex:368`) on `[0, 1 / 2)`. -/
theorem ordinaryHypergeometric_goursat_quadratic (μ ν : ℝ)
    (hμ : ∀ n : ℕ, μ - 1 / 2 + n ≠ 0) {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) (1 / 2)) :
    ordinaryHypergeometric (1 / 2 + ν) (1 / 2 - ν) (μ - 1 / 2) x /
        ((1 - 2 * x) * (1 - x) ^ (μ - 3 / 2)) =
      ordinaryHypergeometric ((μ + ν) / 2) ((μ - ν) / 2) (μ - 1 / 2) (4 * x * (1 - x)) := by
  have hden : (1 - 2 * x) * (1 - x) ^ (μ - 3 / 2) ≠ 0 :=
    mul_ne_zero (by linarith [hx.2]) (Real.rpow_pos_of_pos (by linarith [hx.2]) _).ne'
  rw [div_eq_iff hden, mul_comm]
  exact ordinaryHypergeometric_goursat_quadratic_mul μ ν hμ hx

/-! ### 4. Special Case `μ = 0`: `(\ref{int})`, `(\ref{int1})`, and `lommelKernel 0 ν` -/

/-- Under `LommelAdmissible 0 ν`, `1 + cos (π * ν) ≠ 0` (and in fact `0 < 1 + cos (π * ν)`). -/
theorem one_add_cos_pi_mul_pos_of_lommelAdmissible {ν : ℝ} (hadm : LommelAdmissible 0 ν) :
    0 < 1 + Real.cos (Real.pi * ν) := by
  rw [lommelAdmissible_iff] at hadm
  have hge : -1 ≤ Real.cos (Real.pi * ν) := Real.neg_one_le_cos _
  have hne : Real.cos (Real.pi * ν) ≠ -1 := by
    intro heq
    rw [Real.cos_eq_neg_one_iff] at heq
    obtain ⟨k, hk⟩ := heq
    have hnu : ν = (2 * k + 1 : ℤ) := by
      apply mul_left_cancel₀ Real.pi_ne_zero
      push_cast
      linarith
    rcases le_or_gt 0 k with hk0 | hk0
    · lift k to ℕ using hk0
      exact hadm.2 k (by push_cast at hnu ⊢; linarith)
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -(m : ℤ) - 1 := ⟨(-k - 1).toNat, by omega⟩
      rw [hm] at hnu
      exact hadm.1 m (by push_cast at hnu ⊢; linarith)
  have hlt : -1 < Real.cos (Real.pi * ν) := lt_of_le_of_ne hge hne.symm
  linarith

private lemma integral_sin_mul_cos_pi (ν : ℝ) (hν : 1 - ν ^ 2 ≠ 0) :
    ∫ t in (0 : ℝ)..Real.pi, Real.sin t * Real.cos (ν * t) =
      (1 + Real.cos (Real.pi * ν)) / (1 - ν ^ 2) := by
  let F : ℝ → ℝ := fun t ↦ ν * Real.sin t * Real.sin (ν * t) + Real.cos t * Real.cos (ν * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F ((ν ^ 2 - 1) * (Real.sin t * Real.cos (ν * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ ν * Real.sin s) (ν * Real.cos t) t :=
      (Real.hasDerivAt_sin t).const_mul ν
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (ν * s)) (Real.cos (ν * t) * ν) t := by
      refine ((Real.hasDerivAt_sin (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)).congr_deriv ?_
      simp
    have h3 : HasDerivAt (fun s : ℝ ↦ Real.cos (ν * s)) (-Real.sin (ν * t) * ν) t := by
      refine ((Real.hasDerivAt_cos (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)).congr_deriv ?_
      simp
    refine ((h1.mul h2).add ((Real.hasDerivAt_cos t).mul h3)).congr_deriv ?_
    ring
  have hint : IntervalIntegrable (fun t : ℝ ↦ (ν ^ 2 - 1) * (Real.sin t * Real.cos (ν * t)))
      volume 0 Real.pi :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  have hF0 : F 0 = 1 := by simp [F]
  have hFpi : F Real.pi = -Real.cos (Real.pi * ν) := by
    simp [F, mul_comm ν Real.pi]
  rw [hFpi, hF0] at hftc
  have hneg : ν ^ 2 - 1 = -(1 - ν ^ 2) := by ring
  rw [hneg] at hftc
  rw [eq_div_iff hν]
  linear_combination -hftc

private lemma integral_sin_pow_mul_cos_step (ν : ℝ) {m : ℕ} (hm : 1 ≤ m) :
    ((m + 1 : ℝ) ^ 2 - ν ^ 2) *
        (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (m + 1) * Real.cos (ν * t)) =
      (m : ℝ) * (m + 1) * (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (m - 1) * Real.cos (ν * t)) := by
  let F : ℝ → ℝ := fun t ↦
    ν * Real.sin t ^ (m + 1) * Real.sin (ν * t) +
      ((m : ℝ) + 1) * Real.sin t ^ m * Real.cos t * Real.cos (ν * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F
        ((m : ℝ) * (m + 1) * (Real.sin t ^ (m - 1) * Real.cos (ν * t)) -
          ((m + 1 : ℝ) ^ 2 - ν ^ 2) * (Real.sin t ^ (m + 1) * Real.cos (ν * t))) t := by
    intro t _
    have hsp1 : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ (m + 1))
        (((m : ℝ) + 1) * Real.sin t ^ m * Real.cos t) t := by
      refine ((hasDerivAt_pow (m + 1) (Real.sin t)).comp t (Real.hasDerivAt_sin t)).congr_deriv ?_
      simp
    have hsp : HasDerivAt (fun s : ℝ ↦ Real.sin s ^ m)
        ((m : ℝ) * Real.sin t ^ (m - 1) * Real.cos t) t :=
      (hasDerivAt_pow m (Real.sin t)).comp t (Real.hasDerivAt_sin t)
    have hs_vt : HasDerivAt (fun s : ℝ ↦ Real.sin (ν * s)) (Real.cos (ν * t) * ν) t := by
      refine ((Real.hasDerivAt_sin (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)).congr_deriv ?_
      simp
    have hc_vt : HasDerivAt (fun s : ℝ ↦ Real.cos (ν * s)) (-Real.sin (ν * t) * ν) t := by
      refine ((Real.hasDerivAt_cos (ν * t)).comp t ((hasDerivAt_id t).const_mul ν)).congr_deriv ?_
      simp
    have hA : HasDerivAt (fun s : ℝ ↦ ν * Real.sin s ^ (m + 1) * Real.sin (ν * s))
        (ν * (((m : ℝ) + 1) * Real.sin t ^ m * Real.cos t) * Real.sin (ν * t) +
          ν * Real.sin t ^ (m + 1) * (Real.cos (ν * t) * ν)) t :=
      (hsp1.const_mul ν).mul hs_vt
    have hB : HasDerivAt
        (fun s : ℝ ↦ ((m : ℝ) + 1) * Real.sin s ^ m * Real.cos s * Real.cos (ν * s))
        ((((m : ℝ) + 1) * ((m : ℝ) * Real.sin t ^ (m - 1) * Real.cos t) * Real.cos t +
          ((m : ℝ) + 1) * Real.sin t ^ m * (-Real.sin t)) * Real.cos (ν * t) +
          ((m : ℝ) + 1) * Real.sin t ^ m * Real.cos t * (-Real.sin (ν * t) * ν)) t :=
      (((hsp.const_mul ((m : ℝ) + 1)).mul (Real.hasDerivAt_cos t)).mul hc_vt)
    refine (hA.add hB).congr_deriv ?_
    have hcos2 : Real.cos t * Real.cos t = 1 - Real.sin t ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq t
    have hpow2 : Real.sin t ^ (m - 1) * Real.sin t ^ 2 = Real.sin t ^ (m + 1) := by
      rw [← pow_add, show m - 1 + 2 = m + 1 by omega]
    have hpow1 : Real.sin t ^ m * Real.sin t = Real.sin t ^ (m + 1) := by
      rw [← pow_succ]
    calc _ = ((m : ℝ) * (m + 1) * Real.sin t ^ (m - 1) * (Real.cos t * Real.cos t) -
              ((m : ℝ) + 1) * (Real.sin t ^ m * Real.sin t) +
              ν ^ 2 * Real.sin t ^ (m + 1)) * Real.cos (ν * t) := by ring
      _ = ((m : ℝ) * (m + 1) * Real.sin t ^ (m - 1) -
              (m : ℝ) * (m + 1) * (Real.sin t ^ (m - 1) * Real.sin t ^ 2) -
              ((m : ℝ) + 1) * Real.sin t ^ (m + 1) +
              ν ^ 2 * Real.sin t ^ (m + 1)) * Real.cos (ν * t) := by
            rw [hcos2, hpow1]; ring
      _ = _ := by rw [hpow2]; ring
  have hint : IntervalIntegrable (fun t : ℝ ↦
      (m : ℝ) * (m + 1) * (Real.sin t ^ (m - 1) * Real.cos (ν * t)) -
        ((m + 1 : ℝ) ^ 2 - ν ^ 2) * (Real.sin t ^ (m + 1) * Real.cos (ν * t))) volume 0 Real.pi :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  have hm0 : m ≠ 0 := by omega
  have hF0 : F 0 = 0 := by simp [F, zero_pow hm0]
  have hFpi : F Real.pi = 0 := by simp [F, zero_pow hm0]
  rw [hFpi, hF0, sub_zero] at hftc
  have hi1 : IntervalIntegrable
      (fun t : ℝ ↦ (m : ℝ) * (m + 1) * (Real.sin t ^ (m - 1) * Real.cos (ν * t)))
      volume 0 Real.pi := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t : ℝ ↦ ((m + 1 : ℝ) ^ 2 - ν ^ 2) * (Real.sin t ^ (m + 1) * Real.cos (ν * t)))
      volume 0 Real.pi := (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at hftc
  linarith

private lemma lommelSSeriesTerm_zero_eq_integral {ν : ℝ} (hadm : LommelAdmissible 0 ν) (n : ℕ) :
    lommelSSeriesTerm 0 ν n =
      ((1 / (1 + Real.cos (Real.pi * ν)) : ℝ) : ℂ) *
        ((-1 : ℂ) ^ n / (((2 * n + 1)! : ℕ) : ℂ) *
          ((∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n + 1) * Real.cos (ν * t) : ℝ) : ℂ)) := by
  have hcos_pos : 0 < 1 + Real.cos (Real.pi * ν) :=
    one_add_cos_pi_mul_pos_of_lommelAdmissible hadm
  have hsq : ∀ k : ℕ, ((2 * k + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2 ≠ 0 := fun k ↦ by
    simpa using hadm.add_odd_sq_sub_sq_ne_zero k
  have hreal :
      ((-1 : ℝ) ^ n / ∏ k ∈ Finset.range (n + 1), (((2 * k + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2)) =
        (1 / (1 + Real.cos (Real.pi * ν))) * ((-1 : ℝ) ^ n / ((2 * n + 1)! : ℝ) *
          (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n + 1) * Real.cos (ν * t))) := by
    induction n with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.prod_singleton, mul_zero,
        pow_zero, Nat.factorial_one, Nat.cast_one, div_one, pow_one, one_mul]
      have h0_ne : 1 - ν ^ 2 ≠ 0 := by simpa using hsq 0
      have hcos_comm : 1 + Real.cos (ν * Real.pi) ≠ 0 := by
        rw [mul_comm]; exact hcos_pos.ne'
      rw [integral_sin_mul_cos_pi ν h0_ne]
      field_simp [hcos_pos.ne', hcos_comm, h0_ne]
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ (-1 : ℝ) m]
      have hstep := integral_sin_pow_mul_cos_step ν (m := 2 * m + 2) (by omega)
      have hsucc_eq : 2 * (m + 1) + 1 = 2 * m + 2 + 1 := by omega
      have hpred_eq : 2 * m + 2 - 1 = 2 * m + 1 := by omega
      rw [hsucc_eq]
      rw [hpred_eq] at hstep
      have hden : ((2 * (m + 1) + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2 ≠ 0 := hsq (m + 1)
      have hden' : (((2 * m + 2 : ℕ) : ℝ) + 1) ^ 2 - ν ^ 2 ≠ 0 := by
        convert hden using 3
        push_cast; ring
      have hI :
          ∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * m + 2 + 1) * Real.cos (ν * t) =
            ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 2 : ℕ) + 1) / (((2 * m + 2 : ℕ) + 1) ^ 2 - ν ^ 2) *
              (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * m + 1) * Real.cos (ν * t)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hden']
        linarith
      have hfac : ((2 * m + 2 + 1)! : ℝ) =
          ((2 * m + 2 : ℕ) + 1) * ((2 * m + 2 : ℕ) : ℝ) * ((2 * m + 1)! : ℝ) := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        push_cast; ring
      rw [hI, hfac]
      have hm1_ne : (((2 * m + 2 : ℕ) : ℝ) + 1) ≠ 0 := by positivity
      have hm2_ne : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm_fac : ((2 * m + 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * m + 1).factorial_ne_zero
      have hprod_ne : ∏ k ∈ Finset.range (m + 1), (((2 * k + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun k _ ↦ hsq k
      have hden'' : ((2 * m + 2 + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2 ≠ 0 := by
        convert hden' using 3
        push_cast; ring
      calc (-1 : ℝ) ^ m * (-1) /
            ((∏ k ∈ Finset.range (m + 1), (((2 * k + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2)) *
              ((2 * m + 2 + 1 : ℕ) ^ 2 - ν ^ 2))
          = ((-1 : ℝ) ^ m / ∏ k ∈ Finset.range (m + 1), (((2 * k + 1 : ℕ) : ℝ) ^ 2 - ν ^ 2)) *
              ((-1 : ℝ) / ((2 * m + 2 + 1 : ℕ) ^ 2 - ν ^ 2)) := by
            field_simp [hprod_ne, hden'']
        _ = (1 / (1 + Real.cos (Real.pi * ν))) * ((-1 : ℝ) ^ m / ((2 * m + 1)! : ℝ) *
              (∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * m + 1) * Real.cos (ν * t))) *
              ((-1 : ℝ) / (((2 * m + 2 : ℕ) + 1) ^ 2 - ν ^ 2)) := by
            rw [ih, show (((2 * m + 2 : ℕ) : ℝ) + 1) = ((2 * m + 2 + 1 : ℕ) : ℝ) by
              push_cast; ring]
        _ = _ := by
            field_simp [hcos_pos.ne', hm1_ne, hm2_ne, hm_fac, hden']
  have hcast := congrArg Complex.ofReal hreal
  rw [lommelSSeriesTerm_def]
  simpa [Complex.ofReal_prod] using hcast

/-- Zero-order Lommel integral representation (`Lommel.tex:246`):
`s_{0,ν}(z) = (1 + cos (π * ν))⁻¹ * ∫ t in 0..π, sin (z * sin t) * cos (ν * t) dt`. -/
theorem lommelS_zero_eq_integral_sin_sin {ν : ℝ} (hadm : LommelAdmissible 0 ν) (z : ℂ) :
    lommelS 0 ν z =
      ((1 / (1 + Real.cos (Real.pi * ν)) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..Real.pi,
          Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * t) : ℂ) := by
  have hsum_fn :
      (fun n : ℕ ↦ ∫ t in (0 : ℝ)..Real.pi,
        ((-1 : ℂ) ^ n * (z * (Real.sin t : ℂ)) ^ (2 * n + 1) /
          (((2 * n + 1)! : ℕ) : ℂ)) * (Real.cos (ν * t) : ℂ)) =
      fun n : ℕ ↦ ((-1 : ℂ) ^ n / (((2 * n + 1)! : ℕ) : ℂ) *
        ((∫ t in (0 : ℝ)..Real.pi, Real.sin t ^ (2 * n + 1) * Real.cos (ν * t) : ℝ) : ℂ)) *
        z ^ (2 * n + 1) := by
    ext n
    have hcongr :
        (fun t : ℝ ↦ ((-1 : ℂ) ^ n * (z * (Real.sin t : ℂ)) ^ (2 * n + 1) /
          (((2 * n + 1)! : ℕ) : ℂ)) * (Real.cos (ν * t) : ℂ)) =
        fun t : ℝ ↦ (((-1 : ℂ) ^ n / (((2 * n + 1)! : ℕ) : ℂ) * z ^ (2 * n + 1)) *
          ((Real.sin t ^ (2 * n + 1) * Real.cos (ν * t) : ℝ) : ℂ)) := by
      ext t
      rw [mul_pow]
      push_cast
      ring
    rw [hcongr, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    ring
  have hF_int : ∀ n : ℕ, IntegrableOn
      (fun t : ℝ ↦ ((-1 : ℂ) ^ n * (z * (Real.sin t : ℂ)) ^ (2 * n + 1) /
        (((2 * n + 1)! : ℕ) : ℂ)) * (Real.cos (ν * t) : ℂ))
      (Set.Ioc 0 Real.pi) volume := fun n ↦
    (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hF_norm_sum : Summable (fun n : ℕ ↦ ∫ t in Set.Ioc (0 : ℝ) Real.pi,
      ‖((-1 : ℂ) ^ n * (z * (Real.sin t : ℂ)) ^ (2 * n + 1) /
        (((2 * n + 1)! : ℕ) : ℂ)) * (Real.cos (ν * t) : ℂ)‖) := by
    have hmaj : Summable (fun n : ℕ ↦ (Real.pi * (‖z‖ ^ n / (n ! : ℝ)))) :=
      (Real.summable_pow_div_factorial ‖z‖).mul_left Real.pi
    have hmaj_odd : Summable (fun n : ℕ ↦ Real.pi * (‖z‖ ^ (2 * n + 1) / ((2 * n + 1)! : ℝ))) :=
      hmaj.comp_injective fun _ _ h ↦ by omega
    refine Summable.of_nonneg_of_le (fun _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦
      norm_nonneg _) (fun n ↦ ?_) hmaj_odd
    have hle : ∀ t ∈ Set.Ioc (0 : ℝ) Real.pi,
        ‖((-1 : ℂ) ^ n * (z * (Real.sin t : ℂ)) ^ (2 * n + 1) /
          (((2 * n + 1)! : ℕ) : ℂ)) * (Real.cos (ν * t) : ℂ)‖ ≤
          ‖z‖ ^ (2 * n + 1) / ((2 * n + 1)! : ℝ) := by
      intro t _
      rw [norm_mul, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
        Real.norm_eq_abs, Complex.norm_natCast]
      have hs : |Real.sin t| ^ (2 * n + 1) ≤ 1 :=
        pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one t)
      have hc : |Real.cos (ν * t)| ≤ 1 := Real.abs_cos_le_one _
      have hnum : ‖z‖ ^ (2 * n + 1) * |Real.sin t| ^ (2 * n + 1) * |Real.cos (ν * t)| ≤
          ‖z‖ ^ (2 * n + 1) := by
        calc ‖z‖ ^ (2 * n + 1) * |Real.sin t| ^ (2 * n + 1) * |Real.cos (ν * t)|
            ≤ ‖z‖ ^ (2 * n + 1) * 1 * 1 := by gcongr
          _ = ‖z‖ ^ (2 * n + 1) := by ring
      rw [mul_pow, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hnum (by positivity)
    have hbound := setIntegral_mono_on
      (((Continuous.continuousOn (by fun_prop)).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self).norm
      (integrableOn_const (μ := volume) (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc hle
    simpa [Real.volume_real_Ioc_of_le Real.pi_pos.le, mul_comm Real.pi] using hbound
  have hsum_int := hasSum_integral_of_summable_integral_norm hF_int hF_norm_sum
  have htsum_eq :
      (fun t : ℝ ↦ ∑' n : ℕ, ((-1 : ℂ) ^ n * (z * (Real.sin t : ℂ)) ^ (2 * n + 1) /
        (((2 * n + 1)! : ℕ) : ℂ)) * (Real.cos (ν * t) : ℂ)) =
      fun t : ℝ ↦ Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * t) : ℂ) := by
    ext t
    exact ((Complex.hasSum_sin (z * (Real.sin t : ℂ))).mul_right (Real.cos (ν * t) : ℂ)).tsum_eq
  rw [htsum_eq] at hsum_int
  simp_rw [← intervalIntegral.integral_of_le Real.pi_pos.le] at hsum_int
  rw [hsum_fn] at hsum_int
  have hmul := hsum_int.mul_left ((1 / (1 + Real.cos (Real.pi * ν)) : ℝ) : ℂ)
  have hS : HasSum (fun n : ℕ ↦ lommelSSeriesTerm 0 ν n * z ^ (2 * n + 1))
      (lommelS 0 ν z) := by
    have h0 := (hasSum_lommelSReduced hadm z).mul_left z
    have h1 : z * lommelSReduced 0 ν z = lommelS 0 ν z := by
      rw [lommelS_def, Complex.ofReal_zero, zero_add, Complex.cpow_one]
    rw [h1] at h0
    refine h0.congr_fun fun n ↦ ?_
    rw [pow_succ]; ring
  refine hS.unique (hmul.congr_fun fun n ↦ ?_)
  rw [lommelSSeriesTerm_zero_eq_integral hadm n]
  ring

private lemma image_sin_Ioo_pi_div_two :
    Real.sin '' Set.Ioo (0 : ℝ) (Real.pi / 2) = Set.Ioo (0 : ℝ) 1 := by
  ext s
  simp only [Set.mem_image, Set.mem_Ioo]
  constructor
  · rintro ⟨t, ⟨ht0, htpi⟩, rfl⟩
    have h1 : Real.sin 0 < Real.sin t := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      ⟨by linarith [Real.pi_pos], htpi.le⟩ ht0
    have h2 : Real.sin t < Real.sin (Real.pi / 2) := Real.strictMonoOn_sin
      ⟨by linarith [Real.pi_pos], htpi.le⟩
      ⟨by linarith [Real.pi_pos], le_rfl⟩ htpi
    exact ⟨by simpa using h1, by simpa using h2⟩
  · rintro ⟨hs0, hs1⟩
    refine ⟨Real.arcsin s, ⟨?_, ?_⟩, Real.sin_arcsin (by linarith : -1 ≤ s) hs1.le⟩
    · simpa using Real.strictMonoOn_arcsin (by norm_num) ⟨by linarith, hs1.le⟩ hs0
    · simpa using Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩ (by norm_num) hs1

/-- Zero-order Lommel integral representation (`Lommel.tex:250`):
`s_{0,ν}(z) = (1 + cos (π * ν))⁻¹ * ∫ t in 0..1, sin (z * t) *`
`(cos (ν * arcsin t) + cos (ν * π - ν * arcsin t)) / √(1 - t ^ 2)`. -/
theorem lommelS_zero_eq_integral_arcsin {ν : ℝ} (hadm : LommelAdmissible 0 ν) (z : ℂ) :
    lommelS 0 ν z =
      ((1 / (1 + Real.cos (Real.pi * ν)) : ℝ) : ℂ) *
        ∫ t in (0 : ℝ)..1,
          Complex.sin (z * (t : ℂ)) *
            (((Real.cos (ν * Real.arcsin t) +
                Real.cos (ν * Real.pi - ν * Real.arcsin t)) /
              Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) := by
  rw [lommelS_zero_eq_integral_sin_sin hadm z]
  congr 1
  have hcont : Continuous
      (fun t : ℝ ↦ Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * t) : ℂ)) :=
    by fun_prop
  have hi1 := hcont.continuousOn.intervalIntegrable (μ := volume) (a := (0 : ℝ)) (b := Real.pi / 2)
  have hi2 := hcont.continuousOn.intervalIntegrable (μ := volume) (a := Real.pi / 2) (b := Real.pi)
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
  have hsub :
      ∫ t in Real.pi / 2..Real.pi,
          Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * t) : ℂ) =
        ∫ u in (0 : ℝ)..Real.pi / 2,
          Complex.sin (z * (Real.sin u : ℂ)) * (Real.cos (ν * Real.pi - ν * u) : ℂ) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun t ↦ Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * t) : ℂ)) Real.pi
      (a := (0 : ℝ)) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [Real.sin_pi_sub, show ν * (Real.pi - u) = ν * Real.pi - ν * u by ring]
  rw [hsub, ← intervalIntegral.integral_add hi1
    ((Continuous.continuousOn (by fun_prop)).intervalIntegrable)]
  have hlhs :
      ∫ t in (0 : ℝ)..Real.pi / 2,
          (Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * t) : ℂ) +
            Complex.sin (z * (Real.sin t : ℂ)) * (Real.cos (ν * Real.pi - ν * t) : ℂ)) =
        ∫ t in Set.Ioo (0 : ℝ) (Real.pi / 2),
          Real.cos t •
            (Complex.sin (z * (Real.sin t : ℂ)) *
              (((Real.cos (ν * Real.arcsin (Real.sin t)) +
                  Real.cos (ν * Real.pi - ν * Real.arcsin (Real.sin t))) /
                Real.sqrt (1 - Real.sin t ^ 2) : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by positivity), integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    have hsqrt : Real.sqrt (1 - Real.sin t ^ 2) = Real.cos t := by
      rw [← Real.cos_sq' t, Real.sqrt_sq hcos_pos.le]
    have harcsin : Real.arcsin (Real.sin t) = t :=
      Real.arcsin_sin (by linarith [ht.1, Real.pi_pos]) ht.2.le
    rw [hsqrt, harcsin, Complex.real_smul]
    have hcos_ne : (Real.cos t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
    have hmul :
        (Real.cos t : ℂ) *
            (((Real.cos (ν * t) + Real.cos (ν * Real.pi - ν * t)) / Real.cos t : ℝ) : ℂ) =
          ((Real.cos (ν * t) + Real.cos (ν * Real.pi - ν * t) : ℝ) : ℂ) := by
      rw [Complex.ofReal_div, mul_div_cancel₀ _ hcos_ne]
    rw [← mul_assoc, mul_comm (Real.cos t : ℂ), mul_assoc, hmul, Complex.ofReal_add, mul_add]
  have hIoo_sub : Set.Ioo (0 : ℝ) (Real.pi / 2) ⊆ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    fun t ht ↦ ⟨by linarith [ht.1, Real.pi_pos], ht.2.le⟩
  have hsin_inj : Set.InjOn Real.sin (Set.Ioo (0 : ℝ) (Real.pi / 2)) :=
    Set.InjOn.mono hIoo_sub Real.injOn_sin
  have hchg := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (f := Real.sin) (f' := Real.cos)
    measurableSet_Ioo
    (fun t _ ↦ (Real.hasDerivAt_sin t).hasDerivWithinAt)
    hsin_inj
    (fun s : ℝ ↦ Complex.sin (z * (s : ℂ)) *
      (((Real.cos (ν * Real.arcsin s) +
          Real.cos (ν * Real.pi - ν * Real.arcsin s)) /
        Real.sqrt (1 - s ^ 2) : ℝ) : ℂ))
  rw [image_sin_Ioo_pi_div_two] at hchg
  have hrhs_eq :
      ∫ t in Set.Ioo (0 : ℝ) (Real.pi / 2),
          |Real.cos t| •
            (Complex.sin (z * (Real.sin t : ℂ)) *
              (((Real.cos (ν * Real.arcsin (Real.sin t)) +
                  Real.cos (ν * Real.pi - ν * Real.arcsin (Real.sin t))) /
                Real.sqrt (1 - Real.sin t ^ 2) : ℝ) : ℂ)) =
        ∫ t in Set.Ioo (0 : ℝ) (Real.pi / 2),
          Real.cos t •
            (Complex.sin (z * (Real.sin t : ℂ)) *
              (((Real.cos (ν * Real.arcsin (Real.sin t)) +
                  Real.cos (ν * Real.pi - ν * Real.arcsin (Real.sin t))) /
                Real.sqrt (1 - Real.sin t ^ 2) : ℝ) : ℂ)) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hcos_pos : 0 < Real.cos t :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], ht.2⟩
    rw [abs_of_pos hcos_pos]
  rw [hlhs, ← hrhs_eq, ← hchg, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]

private lemma ordinaryHypergeometric_neg_self_half_sin_sq (ν : ℝ) {phi : ℝ}
    (hphi : phi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) :
    ordinaryHypergeometric (-ν) ν (1 / 2) (Real.sin phi ^ 2) = Real.cos (2 * ν * phi) := by
  let U : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let F : ℝ → ℝ := ordinaryHypergeometric (-ν) ν (1 / 2)
  let g : ℝ → ℝ := fun θ ↦ F (Real.sin θ ^ 2)
  let h : ℝ → ℝ := fun θ ↦ g θ - Real.cos (2 * ν * θ)
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hc1 : ∀ n : ℕ, (1 / 2 + 1 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hsin_lt : ∀ θ ∈ U, ‖Real.sin θ ^ 2‖ < 1 := fun θ hθ ↦ by
    have hs : |Real.sin θ| < 1 := by
      rw [abs_lt]
      have h1 : Real.sin (-(Real.pi / 2)) < Real.sin θ :=
        Real.strictMonoOn_sin ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hθ.1.le, hθ.2.le⟩ hθ.1
      have h2 : Real.sin θ < Real.sin (Real.pi / 2) :=
        Real.strictMonoOn_sin ⟨hθ.1.le, hθ.2.le⟩ ⟨by linarith [Real.pi_pos], le_rfl⟩ hθ.2
      simp only [Real.sin_neg, Real.sin_pi_div_two] at h1 h2
      exact ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_lt_one₀ (abs_nonneg _) hs (by norm_num)
  have hx_deriv : ∀ θ : ℝ,
      HasDerivAt (fun t : ℝ ↦ Real.sin t ^ 2) (2 * Real.sin θ * Real.cos θ) θ := by
    intro θ
    refine ((hasDerivAt_pow 2 (Real.sin θ)).comp θ (Real.hasDerivAt_sin θ)).congr_deriv ?_
    simp
  have hg_d1 : ∀ θ ∈ U,
      HasDerivAt g (2 * Real.sin θ * Real.cos θ * deriv F (Real.sin θ ^ 2)) θ :=
    fun θ hθ ↦ by
      have hF := hasDerivAt_ordinaryHypergeometric (-ν) ν hc (hsin_lt θ hθ)
      rw [← deriv_ordinaryHypergeometric (-ν) ν hc (hsin_lt θ hθ)] at hF
      exact (hF.comp θ (hx_deriv θ)).congr_deriv (by ring)
  have hg_d2 : ∀ θ ∈ U,
      HasDerivAt (deriv g) (-4 * ν ^ 2 * g θ) θ := by
    intro θ hθ
    have hev : deriv g =ᶠ[𝓝 θ]
        fun t : ℝ ↦ 2 * Real.sin t * Real.cos t * deriv F (Real.sin t ^ 2) := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      exact (hg_d1 t ht).deriv
    have hF' : HasDerivAt (fun t : ℝ ↦ deriv F (Real.sin t ^ 2))
        (2 * Real.sin θ * Real.cos θ * deriv (deriv F) (Real.sin θ ^ 2)) θ := by
      have hnhd : deriv F =ᶠ[𝓝 (Real.sin θ ^ 2)]
          fun w ↦ (-ν) * ν / (1 / 2) * ordinaryHypergeometric (-ν + 1) (ν + 1) (1 / 2 + 1) w := by
        have hmem : Real.sin θ ^ 2 ∈ Metric.ball (0 : ℝ) 1 := by
          rw [Metric.mem_ball, dist_zero_right]; exact hsin_lt θ hθ
        filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with w hw
        rw [Metric.mem_ball, dist_zero_right] at hw
        exact deriv_ordinaryHypergeometric (-ν) ν hc hw
      have hdF : HasDerivAt (deriv F) (deriv (deriv F) (Real.sin θ ^ 2)) (Real.sin θ ^ 2) := by
        have h' := (hasDerivAt_ordinaryHypergeometric (-ν + 1) (ν + 1) hc1
          (hsin_lt θ hθ)).const_mul ((-ν) * ν / (1 / 2))
        have h'' := h'.congr_of_eventuallyEq hnhd
        rw [h''.deriv]
        exact h''
      refine (hdF.comp θ (hx_deriv θ)).congr_deriv ?_
      ring
    have hL : HasDerivAt (fun t : ℝ ↦ 2 * Real.sin t * Real.cos t)
        (2 * (1 - 2 * Real.sin θ ^ 2)) θ := by
      have ha := (Real.hasDerivAt_sin θ).const_mul 2
      have hb := Real.hasDerivAt_cos θ
      refine (ha.mul hb).congr_deriv ?_
      have hcs : Real.cos θ * Real.cos θ = 1 - Real.sin θ ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq θ
      calc 2 * Real.cos θ * Real.cos θ + 2 * Real.sin θ * (-Real.sin θ)
          = 2 * (Real.cos θ * Real.cos θ) - 2 * Real.sin θ ^ 2 := by ring
        _ = 2 * (1 - Real.sin θ ^ 2) - 2 * Real.sin θ ^ 2 := by rw [hcs]
        _ = 2 * (1 - 2 * Real.sin θ ^ 2) := by ring
    have hode := ordinaryHypergeometric_ode (-ν) ν hc (hsin_lt θ hθ)
    rw [show -ν + ν + 1 = (1 : ℝ) by ring, one_mul] at hode
    refine ((hL.mul hF').congr_of_eventuallyEq hev).congr_deriv ?_
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by
      linear_combination Real.sin_sq_add_cos_sq θ
    calc 2 * (1 - 2 * Real.sin θ ^ 2) * deriv F (Real.sin θ ^ 2) +
          2 * Real.sin θ * Real.cos θ *
            (2 * Real.sin θ * Real.cos θ * deriv (deriv F) (Real.sin θ ^ 2))
        = 4 * (Real.sin θ ^ 2 * Real.cos θ ^ 2 * deriv (deriv F) (Real.sin θ ^ 2)) +
            2 * (1 - 2 * Real.sin θ ^ 2) * deriv F (Real.sin θ ^ 2) := by ring
      _ = 4 * (Real.sin θ ^ 2 * (1 - Real.sin θ ^ 2) * deriv (deriv F) (Real.sin θ ^ 2) +
            (1 / 2 - Real.sin θ ^ 2) * deriv F (Real.sin θ ^ 2)) := by rw [hcs]; ring
      _ = -4 * ν ^ 2 * F (Real.sin θ ^ 2) := by
            linear_combination 4 * hode
  have hc_d1 : ∀ θ : ℝ, HasDerivAt (fun t : ℝ ↦ Real.cos (2 * ν * t))
      (-2 * ν * Real.sin (2 * ν * θ)) θ := fun θ ↦ by
    refine ((Real.hasDerivAt_cos (2 * ν * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (2 * ν))).congr_deriv ?_
    simp; ring
  have hc_d2 : ∀ θ : ℝ, HasDerivAt (deriv (fun t : ℝ ↦ Real.cos (2 * ν * t)))
      (-4 * ν ^ 2 * Real.cos (2 * ν * θ)) θ := fun θ ↦ by
    have hev : deriv (fun t : ℝ ↦ Real.cos (2 * ν * t)) =ᶠ[𝓝 θ]
        fun t : ℝ ↦ -2 * ν * Real.sin (2 * ν * t) :=
      Eventually.of_forall fun t ↦ (hc_d1 t).deriv
    have hs := ((Real.hasDerivAt_sin (2 * ν * θ)).comp θ
      ((hasDerivAt_id θ).const_mul (2 * ν))).const_mul (-2 * ν)
    refine (hs.congr_of_eventuallyEq hev).congr_deriv ?_
    simp; ring
  have hh_d1 : ∀ θ ∈ U, HasDerivAt h (deriv g θ - (-2 * ν * Real.sin (2 * ν * θ))) θ :=
    fun θ hθ ↦ by
      have hg' := hg_d1 θ hθ
      rw [← hg'.deriv] at hg'
      exact hg'.sub (hc_d1 θ)
  have hh_d2 : ∀ θ ∈ U, HasDerivAt (deriv h) (-4 * ν ^ 2 * h θ) θ := fun θ hθ ↦ by
    have hev : deriv h =ᶠ[𝓝 θ] fun t ↦ deriv g t - deriv (fun s : ℝ ↦ Real.cos (2 * ν * s)) t := by
      filter_upwards [isOpen_Ioo.mem_nhds hθ] with t ht
      exact (deriv_sub (hg_d1 t ht).differentiableAt (hc_d1 t).differentiableAt)
    refine (((hg_d2 θ hθ).sub (hc_d2 θ)).congr_of_eventuallyEq hev).congr_deriv ?_
    dsimp only [h]; ring
  have h0_mem : (0 : ℝ) ∈ U := ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hh0 : h 0 = 0 := by simp [h, g, F]
  have hhp0 : deriv h 0 = 0 := by
    rw [(hh_d1 0 h0_mem).deriv, (hg_d1 0 h0_mem).deriv]
    simp
  let E : ℝ → ℝ := fun θ ↦ deriv h θ ^ 2 + (2 * ν * h θ) ^ 2
  have hE_d : ∀ θ ∈ U, HasDerivAt E 0 θ := fun θ hθ ↦ by
    have hd1 : HasDerivAt (fun t ↦ deriv h t ^ 2) (2 * deriv h θ * (-4 * ν ^ 2 * h θ)) θ := by
      refine ((hasDerivAt_pow 2 (deriv h θ)).comp θ (hh_d2 θ hθ)).congr_deriv ?_
      ring
    have hd2 : HasDerivAt (fun t ↦ (2 * ν * h t) ^ 2)
        (2 * (2 * ν * h θ) * (2 * ν * deriv h θ)) θ := by
      have h1 := hh_d1 θ hθ
      rw [← h1.deriv] at h1
      refine ((hasDerivAt_pow 2 (2 * ν * h θ)).comp θ (h1.const_mul (2 * ν))).congr_deriv ?_
      ring
    exact (hd1.add hd2).congr_deriv (by ring)
  have hE_const : E phi = E 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun θ hθ ↦ (hE_d θ hθ).differentiableAt.differentiableWithinAt)
      (fun θ hθ ↦ (hE_d θ hθ).deriv) hphi h0_mem
  have hE_zero : E phi = 0 := by
    rw [hE_const]
    simp [E, hh0, hhp0]
  by_cases hν0 : ν = 0
  · have hh'_const : ∀ θ ∈ U, deriv h θ = deriv h 0 := fun θ hθ ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hh_d2 t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by rw [(hh_d2 t ht).deriv, hν0]; simp) hθ h0_mem
    have hh_const : h phi = h 0 :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun θ hθ ↦ (hh_d1 θ hθ).differentiableAt.differentiableWithinAt)
        (fun θ hθ ↦ by rw [hh'_const θ hθ, hhp0]; simp) hphi h0_mem
    exact sub_eq_zero.mp (hh_const.trans hh0)
  · have hsq0 : (2 * ν * h phi) ^ 2 = 0 := by
      have h1 : 0 ≤ deriv h phi ^ 2 := sq_nonneg _
      have h2 : 0 ≤ (2 * ν * h phi) ^ 2 := sq_nonneg _
      dsimp only [E] at hE_zero
      linarith
    have hmul0 : 2 * ν * h phi = 0 := sq_eq_zero_iff.mp hsq0
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero two_ne_zero hν0))

/-- Explicit arcsine-trigonometric formula for `lommelKernel 0 ν t` on `(-1, 1)`
(`Lommel.tex:250`, `300`). -/
theorem lommelKernel_zero_eq {ν : ℝ} (hadm : LommelAdmissible 0 ν)
    {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    lommelKernel 0 ν t =
      (Real.cos (ν * Real.arcsin t) + Real.cos (ν * Real.pi - ν * Real.arcsin t)) /
        ((1 + Real.cos (Real.pi * ν)) * Real.sqrt (1 - t ^ 2)) := by
  have hc : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have h1pt : 0 < 1 + t := by linarith [ht.1]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
  have hx_lt : |(1 - t) / 2| < 1 := by
    rw [abs_of_pos (by positivity)]; linarith [ht.1]
  have hhalf_lt : |(1 : ℝ) / 2| < 1 := by norm_num
  have heuler_t := Real.ordinaryHypergeometric_euler_transform (1 / 2 + ν) (1 / 2 - ν) hc hx_lt
  have heuler_0 := Real.ordinaryHypergeometric_euler_transform (1 / 2 + ν) (1 / 2 - ν) hc hhalf_lt
  rw [show (1 / 2 : ℝ) - (1 / 2 + ν) - (1 / 2 - ν) = -(1 / 2) by ring,
    show (1 / 2 : ℝ) - (1 / 2 + ν) = -ν by ring,
    show (1 / 2 : ℝ) - (1 / 2 - ν) = ν by ring,
    show 1 - (1 - t) / 2 = (1 + t) / 2 by ring] at heuler_t
  rw [show (1 / 2 : ℝ) - (1 / 2 + ν) - (1 / 2 - ν) = -(1 / 2) by ring,
    show (1 / 2 : ℝ) - (1 / 2 + ν) = -ν by ring,
    show (1 / 2 : ℝ) - (1 / 2 - ν) = ν by ring,
    show (1 : ℝ) - 1 / 2 = 1 / 2 by ring] at heuler_0
  set phi : ℝ := (Real.pi / 2 - Real.arcsin t) / 2
  have harcsin_lt : Real.arcsin t ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by simpa using Real.strictMonoOn_arcsin (by norm_num) ⟨ht.1.le, ht.2.le⟩ ht.1,
     by simpa using Real.strictMonoOn_arcsin ⟨ht.1.le, ht.2.le⟩ (by norm_num) ht.2⟩
  have hphi_mem : phi ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by dsimp [phi]; linarith [harcsin_lt.2, Real.pi_pos],
     by dsimp [phi]; linarith [harcsin_lt.1, Real.pi_pos]⟩
  have hphi0_mem : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hsin_sq_t : Real.sin phi ^ 2 = (1 - t) / 2 := by
    have h1 : Real.sin phi ^ 2 = (1 - Real.cos (2 * phi)) / 2 := by
      have h := Real.cos_two_mul phi
      have hcs : Real.cos phi ^ 2 = 1 - Real.sin phi ^ 2 := by
        linear_combination Real.sin_sq_add_cos_sq phi
      linarith
    rw [h1, show 2 * phi = Real.pi / 2 - Real.arcsin t by dsimp [phi]; ring,
      Real.cos_pi_div_two_sub, Real.sin_arcsin ht.1.le ht.2.le]
  have hsin_sq_0 : Real.sin (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt zero_le_two]; norm_num
  have hg_t := ordinaryHypergeometric_neg_self_half_sin_sq ν hphi_mem
  have hg_0 := ordinaryHypergeometric_neg_self_half_sin_sq ν hphi0_mem
  rw [hsin_sq_t] at hg_t
  rw [hsin_sq_0, show 2 * ν * (Real.pi / 4) = ν * Real.pi / 2 by ring] at hg_0
  have hnum_rpow : (1 - t) ^ ((0 : ℝ) - 1 / 2) * ((1 + t) / 2) ^ (-(1 / 2 : ℝ)) =
      Real.sqrt 2 / Real.sqrt (1 - t ^ 2) := by
    rw [zero_sub, Real.rpow_neg h1t.le, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, Real.sqrt_div h1pt.le, inv_div, div_eq_mul_inv,
      ← mul_assoc, mul_comm (Real.sqrt (1 - t))⁻¹, mul_assoc, ← mul_inv,
      ← Real.sqrt_mul h1t.le, show (1 - t) * (1 + t) = 1 - t ^ 2 by ring,
      ← div_eq_mul_inv]
  have hden_rpow : ((1 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) = Real.sqrt 2 := by
    rw [Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow, one_div, Real.sqrt_inv, inv_inv]
  have hcos_pos : 0 < 1 + Real.cos (Real.pi * ν) :=
    one_add_cos_pi_mul_pos_of_lommelAdmissible hadm
  have hcos_half_ne : Real.cos (ν * Real.pi / 2) ≠ 0 := by
    intro h0
    have hdup : 1 + Real.cos (Real.pi * ν) = 2 * Real.cos (ν * Real.pi / 2) ^ 2 := by
      have h := Real.cos_two_mul (ν * Real.pi / 2)
      have h2 : 2 * (ν * Real.pi / 2) = Real.pi * ν := by ring
      rw [h2] at h; linarith
    rw [h0, zero_pow two_ne_zero, mul_zero] at hdup
    linarith
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hsqrt1t2_ne : Real.sqrt (1 - t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1t2).ne'
  have htrig_num :
      2 * Real.cos (ν * Real.pi / 2) * Real.cos (2 * ν * phi) =
        Real.cos (ν * Real.arcsin t) + Real.cos (ν * Real.pi - ν * Real.arcsin t) := by
    have hcs := Real.cos_add_cos (ν * Real.arcsin t) (ν * Real.pi - ν * Real.arcsin t)
    have havg1 : (ν * Real.arcsin t + (ν * Real.pi - ν * Real.arcsin t)) / 2 =
        ν * Real.pi / 2 := by ring
    have havg2 : (ν * Real.arcsin t - (ν * Real.pi - ν * Real.arcsin t)) / 2 =
        -(2 * ν * phi) := by dsimp [phi]; ring
    rw [havg1, havg2, Real.cos_neg] at hcs
    linarith
  have htrig_den : 2 * Real.cos (ν * Real.pi / 2) ^ 2 = 1 + Real.cos (Real.pi * ν) := by
    have h := Real.cos_two_mul (ν * Real.pi / 2)
    rw [show 2 * (ν * Real.pi / 2) = Real.pi * ν by ring] at h
    linarith
  rw [lommelKernel_def, show (0 : ℝ) + 1 / 2 = 1 / 2 by norm_num, heuler_t, heuler_0,
    hg_t, hg_0, ← mul_assoc, hnum_rpow, hden_rpow, ← htrig_den, ← htrig_num]
  field_simp [hsqrt2_ne, hsqrt1t2_ne, hcos_half_ne]

end Papers.arxiv_2312_00426

end
