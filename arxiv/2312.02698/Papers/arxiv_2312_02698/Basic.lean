module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuki Okamura, Yoshiki Otobe, "Power means
   of random variables and characterizations of distributions via fractional calculus",
   arXiv:2312.02698v2, https://arxiv.org/abs/2312.02698v2, DOI:
   https://doi.org/10.37190/0208-4147.00175. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Complex Half-Planes, Principal Branch Powers, Gamma Integrals, and Power Means

Foundational analytic and algebraic results for *Power means of random variables and
characterizations of distributions via fractional calculus* (`arXiv:2312.02698`, Section 1.1 and
equations `(2.4)`, `(2.5)`, `(2.6)`, `(3.3)`).

## Main declarations

- `upperHalfPlane`, `lowerHalfPlane`, `closedUpperHalfPlane`, `closedLowerHalfPlane`,
  `leftHalfPlane`, `rightHalfPlane`, `leftHalfStrip`, `rightHalfStrip`: standard complex domains
  `\mathbb{H}`, `-\mathbb{H}`, `\overline{\mathbb{H}}`, `\overline{-\mathbb{H}}`, `U = i\mathbb{H}`,
  `V = -U`, `U_M`, and `V_M`.
- `negOrderPowerConst`: explicit constant `C(\lambda)` bounding `‖z ^ \lambda‖` on
  `\mathbb{C} \setminus \mathbb{R}` for `\lambda \in U`.
- `integral_cpow_mul_exp_I_mul_upperHalfPlane`, `integral_cpow_mul_exp_neg_I_mul_lowerHalfPlane`:
  complex-argument Gamma identities `(2.4)` on `\mathbb{H}` and `-\mathbb{H}`.
- `integral_one_sub_exp_I_mul_div_cpow`: complex-argument Gamma identity `(3.3)` on
  `\overline{\mathbb{H}}`.
- `complexPowerMean`: complex power mean `(\frac{1}{n} \sum_{j=1}^n z_j^p)^{1/p}` for `p ≠ 0`
  and geometric mean `\prod_{j=1}^n z_j^{1/n}` for `p = 0`, together with its domination bound
  and right-continuity at `p = 0`.

## Source correspondence

- Section 1.1 (`main.tex:143-168`): notation for `\log z`, `z^\lambda`, `\mathbb{H}`,
  `-\mathbb{H}`, `U`, `V`, and `\Gamma(\lambda)`.
- Equations `(2.4)`–`(2.6)` (`main.tex:218-238`): complex-argument Gamma integral on `\mathbb{H}`
  and upper bound `|z^\lambda| \le C(\lambda) |\mathrm{Im}(z)|^{\mathrm{Re}(\lambda)}`.
- Equation `(3.3)` (`main.tex:438-441`): complex-argument Gamma integral for
  `0 < \mathrm{Re}(\delta) < 1`.
- Section 3 (`main.tex:458-490`): complex power mean `M_n^p`, convexity bound, and `p \to 0^+`
  convergence to the geometric mean.
-/

public section

namespace Papers.arxiv_2312_02698

open Complex Filter MeasureTheory Set Topology
open scoped Real

/-! ### Complex half-planes and strips -/

/-- The open upper half-plane `\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}(z) > 0\}`. -/
def upperHalfPlane : Set ℂ := UpperHalfPlane.upperHalfPlaneSet

/-- The open lower half-plane `-\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Im}(z) < 0\}`. -/
def lowerHalfPlane : Set ℂ := {z : ℂ | z.im < 0}

/-- The closed upper half-plane `\overline{\mathbb{H}}`. -/
def closedUpperHalfPlane : Set ℂ := {z : ℂ | 0 ≤ z.im}

/-- The closed lower half-plane `\overline{-\mathbb{H}}`. -/
def closedLowerHalfPlane : Set ℂ := {z : ℂ | z.im ≤ 0}

/-- The open left half-plane `U = i\mathbb{H} = \{z \in \mathbb{C} : \mathrm{Re}(z) < 0\}`. -/
def leftHalfPlane : Set ℂ := {z : ℂ | z.re < 0}

/-- The open right half-plane `V = -U = \{z \in \mathbb{C} : \mathrm{Re}(z) > 0\}`. -/
def rightHalfPlane : Set ℂ := {z : ℂ | 0 < z.re}

/-- The open vertical strip `U_M = \{z \in U : \mathrm{Re}(z) > -M\}` for `M > 0`. -/
def leftHalfStrip (M : ℝ) : Set ℂ := {z : ℂ | -M < z.re ∧ z.re < 0}

/-- The open vertical strip `V_M = \{z \in V : \mathrm{Re}(z) < M\}` for `M > 0`. -/
def rightHalfStrip (M : ℝ) : Set ℂ := {z : ℂ | 0 < z.re ∧ z.re < M}

@[simp]
theorem mem_upperHalfPlane_iff {z : ℂ} : z ∈ upperHalfPlane ↔ 0 < z.im := Iff.rfl

@[simp]
theorem mem_lowerHalfPlane_iff {z : ℂ} : z ∈ lowerHalfPlane ↔ z.im < 0 := Iff.rfl

@[simp]
theorem mem_closedUpperHalfPlane_iff {z : ℂ} : z ∈ closedUpperHalfPlane ↔ 0 ≤ z.im := Iff.rfl

@[simp]
theorem mem_closedLowerHalfPlane_iff {z : ℂ} : z ∈ closedLowerHalfPlane ↔ z.im ≤ 0 := Iff.rfl

@[simp]
theorem mem_leftHalfPlane_iff {z : ℂ} : z ∈ leftHalfPlane ↔ z.re < 0 := Iff.rfl

@[simp]
theorem mem_rightHalfPlane_iff {z : ℂ} : z ∈ rightHalfPlane ↔ 0 < z.re := Iff.rfl

@[simp]
theorem mem_leftHalfStrip_iff {M : ℝ} {z : ℂ} :
    z ∈ leftHalfStrip M ↔ -M < z.re ∧ z.re < 0 := Iff.rfl

@[simp]
theorem mem_rightHalfStrip_iff {M : ℝ} {z : ℂ} :
    z ∈ rightHalfStrip M ↔ 0 < z.re ∧ z.re < M := Iff.rfl

theorem isOpen_upperHalfPlane : IsOpen upperHalfPlane := isOpen_lt continuous_const continuous_im

theorem isOpen_lowerHalfPlane : IsOpen lowerHalfPlane := isOpen_lt continuous_im continuous_const

theorem isOpen_leftHalfPlane : IsOpen leftHalfPlane := isOpen_lt continuous_re continuous_const

theorem isOpen_rightHalfPlane : IsOpen rightHalfPlane := isOpen_lt continuous_const continuous_re

theorem isOpen_leftHalfStrip (M : ℝ) : IsOpen (leftHalfStrip M) :=
  (isOpen_lt continuous_const continuous_re).inter isOpen_leftHalfPlane

theorem isOpen_rightHalfStrip (M : ℝ) : IsOpen (rightHalfStrip M) :=
  isOpen_rightHalfPlane.inter (isOpen_lt continuous_re continuous_const)

theorem isConnected_upperHalfPlane : IsConnected upperHalfPlane :=
  ⟨⟨I, by simp⟩, (convex_halfSpace_im_gt 0).isPreconnected⟩

theorem isConnected_leftHalfPlane : IsConnected leftHalfPlane :=
  ⟨⟨-1, by simp⟩, (convex_halfSpace_re_lt 0).isPreconnected⟩

theorem isConnected_leftHalfStrip {M : ℝ} (hM : 0 < M) : IsConnected (leftHalfStrip M) := by
  refine ⟨⟨(-M / 2 : ℝ), ?_⟩, ?_⟩
  · simp only [mem_leftHalfStrip_iff, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  · exact ((convex_halfSpace_re_gt (-M)).inter (convex_halfSpace_re_lt 0)).isPreconnected

theorem isConnected_rightHalfStrip {M : ℝ} (hM : 0 < M) : IsConnected (rightHalfStrip M) := by
  refine ⟨⟨(M / 2 : ℝ), ?_⟩, ?_⟩
  · simp only [mem_rightHalfStrip_iff, Complex.ofReal_re]
    exact ⟨by linarith, by linarith⟩
  · exact ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt M)).isPreconnected

/-! ### Principal branch arguments and complex power properties -/

theorem ne_zero_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) : z ≠ 0 := by
  intro h; simp [h] at hz

theorem ne_zero_of_mem_lowerHalfPlane {z : ℂ} (hz : z ∈ lowerHalfPlane) : z ≠ 0 := by
  intro h; simp [h] at hz

theorem arg_pos_and_lt_pi_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) :
    0 < z.arg ∧ z.arg < π := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (le_of_lt hz)) (fun h ↦ ?_), ?_⟩
  · have := (Complex.arg_eq_zero_iff.mp h.symm).2
    linarith [show (0 : ℝ) < z.im from hz]
  · refine lt_of_le_of_ne (Complex.arg_le_pi z) (fun h ↦ ?_)
    have := (Complex.arg_eq_pi_iff.mp h).2
    linarith [show (0 : ℝ) < z.im from hz]

theorem arg_gt_neg_pi_and_neg_of_mem_lowerHalfPlane {z : ℂ} (hz : z ∈ lowerHalfPlane) :
    -π < z.arg ∧ z.arg < 0 :=
  ⟨Complex.neg_pi_lt_arg z, Complex.arg_neg_iff.mpr hz⟩

theorem arg_nonneg_of_mem_closedUpperHalfPlane {z : ℂ} (hz : z ∈ closedUpperHalfPlane) :
    0 ≤ z.arg :=
  Complex.arg_nonneg_iff.mpr hz

theorem norm_cpow_eq_norm_rpow_mul_exp {z lam : ℂ} (hz : z ≠ 0) :
    ‖z ^ lam‖ = ‖z‖ ^ lam.re * Real.exp (-z.arg * lam.im) := by
  rw [Complex.cpow_def_of_ne_zero hz, Complex.norm_exp]
  have hre : (Complex.log z * lam).re = Real.log ‖z‖ * lam.re - z.arg * lam.im := by
    simp [Complex.mul_re, Complex.log_re, Complex.log_im]
  rw [hre, Real.exp_sub, Real.rpow_def_of_pos (norm_pos_iff.mpr hz), div_eq_mul_inv,
    ← Real.exp_neg, neg_mul]

theorem norm_cpow_ofReal {z : ℂ} {p : ℝ} (hp : p ≠ 0) :
    ‖z ^ (p : ℂ)‖ = ‖z‖ ^ p := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp), norm_zero, Real.zero_rpow hp]
  · rw [norm_cpow_eq_norm_rpow_mul_exp hz]
    simp

theorem norm_cpow_le_norm_rpow_mul_exp {z lam : ℂ} (hz : z ≠ 0) :
    ‖z ^ lam‖ ≤ ‖z‖ ^ lam.re * Real.exp (π * |lam.im|) := by
  rw [norm_cpow_eq_norm_rpow_mul_exp hz]
  have h1 : -z.arg * lam.im ≤ π * |lam.im| := by
    calc
      -z.arg * lam.im ≤ |(-z.arg * lam.im)| := le_abs_self _
      _ = |z.arg| * |lam.im| := by rw [abs_mul, abs_neg]
      _ ≤ π * |lam.im| := mul_le_mul_of_nonneg_right (Complex.abs_arg_le_pi z) (abs_nonneg _)
  gcongr

theorem cpow_ofReal_cpow_ofReal_inv {z : ℂ} (hz : z.arg ≠ π) {p : ℝ}
    (hp1 : -1 ≤ p) (hp2 : p ≤ 1) (hp0 : p ≠ 0) :
    (z ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) = z := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp0),
      Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hp0))]
  · have harg_lt : |z.arg| < π :=
      abs_lt.mpr ⟨Complex.neg_pi_lt_arg z, lt_of_le_of_ne (Complex.arg_le_pi z) hz⟩
    have hp_abs : |p| ≤ 1 := abs_le.mpr ⟨hp1, hp2⟩
    have hlog_im : (Complex.log z * (p : ℂ)).im = z.arg * p := by
      simp [Complex.mul_im, Complex.log_im]
    have habs_lt : |z.arg * p| < π := by
      rw [abs_mul]
      calc
        |z.arg| * |p| ≤ |z.arg| * 1 := mul_le_mul_of_nonneg_left hp_abs (abs_nonneg _)
        _ = |z.arg| := mul_one _
        _ < π := harg_lt
    rw [← Complex.cpow_mul _ (by rw [hlog_im]; exact (abs_lt.mp habs_lt).1)
      (by rw [hlog_im]; exact le_of_lt (abs_lt.mp habs_lt).2)]
    have hmul : (p : ℂ) * ((1 / p : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, mul_one_div_cancel hp0, Complex.ofReal_one]
    rw [hmul, Complex.cpow_one]

theorem cpow_ofReal_cpow_ofReal_inv_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane)
    {p : ℝ} (hp1 : -1 ≤ p) (hp2 : p ≤ 1) (hp0 : p ≠ 0) :
    (z ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) = z :=
  cpow_ofReal_cpow_ofReal_inv
    (ne_of_lt (arg_pos_and_lt_pi_of_mem_upperHalfPlane hz).2) hp1 hp2 hp0

theorem cpow_ofReal_mul_nat {z : ℂ} (p : ℝ) (n : ℕ) :
    z ^ (((n : ℝ) * p : ℝ) : ℂ) = (z ^ (p : ℂ)) ^ n := by
  have hmul : (((n : ℝ) * p : ℝ) : ℂ) = (p : ℂ) * (n : ℂ) := by push_cast; ring
  rw [hmul, Complex.cpow_mul_nat]

theorem cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane)
    {p : ℝ} (hp1 : -1 ≤ p) (hp0 : p < 0) :
    z ^ (p : ℂ) ∈ lowerHalfPlane := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_upperHalfPlane hz
  obtain ⟨harg0, hargpi⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane hz
  rw [mem_lowerHalfPlane_iff, Complex.cpow_def_of_ne_zero hz0, Complex.exp_im]
  have him : (Complex.log z * (p : ℂ)).im = z.arg * p := by
    simp [Complex.mul_im, Complex.log_im]
  rw [him]
  refine mul_neg_of_pos_of_neg (Real.exp_pos _) (Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_)
  · exact mul_neg_of_pos_of_neg harg0 hp0
  · nlinarith

theorem cpow_mem_closedUpperHalfPlane_of_mem_closedUpperHalfPlane {z : ℂ}
    (hz : z ∈ closedUpperHalfPlane) {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    z ^ (p : ℂ) ∈ closedUpperHalfPlane := by
  by_cases hz0 : z = 0
  · subst hz0; simp [Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (ne_of_gt hp0))]
  · have harg0 : 0 ≤ z.arg := arg_nonneg_of_mem_closedUpperHalfPlane hz
    have hargpi : z.arg ≤ π := Complex.arg_le_pi z
    rw [mem_closedUpperHalfPlane_iff, Complex.cpow_def_of_ne_zero hz0, Complex.exp_im]
    have him : (Complex.log z * (p : ℂ)).im = z.arg * p := by
      simp [Complex.mul_im, Complex.log_im]
    rw [him]
    exact mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg harg0 hp0.le) (by nlinarith))

theorem cpow_I_mul_of_mem_upperHalfPlane {z : ℂ} (hz : z ∈ upperHalfPlane) (lam : ℂ) :
    z ^ lam = (I : ℂ) ^ lam * ((-I) * z) ^ lam := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_upperHalfPlane hz
  obtain ⟨harg0, hargpi⟩ := arg_pos_and_lt_pi_of_mem_upperHalfPlane hz
  have hw : (-I) * z ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hz0
  have hw_re : 0 < ((-I) * z).re := by simpa [Complex.mul_re] using hz
  have hw_arg : ((-I) * z).arg = z.arg - π / 2 := by
    have h_abs : |((-I) * z).arg| < π / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)
    have h_prod : I * ((-I) * z) = z := by ring_nf; simp
    have hsum : (I : ℂ).arg + ((-I) * z).arg = z.arg := by
      rw [← Complex.arg_mul I_ne_zero hw, h_prod]
      exact Ioo_subset_Ioc_self ⟨by linarith [Complex.arg_I, (abs_lt.mp h_abs).1, Real.pi_pos],
        by linarith [Complex.arg_I, (abs_lt.mp h_abs).2, Real.pi_pos]⟩
    linarith [Complex.arg_I]
  rw [Complex.cpow_def_of_ne_zero hz0, Complex.cpow_def_of_ne_zero I_ne_zero,
    Complex.cpow_def_of_ne_zero hw, ← Complex.exp_add, ← add_mul]
  congr 2
  apply Complex.ext
  · simp [Complex.log_re]
  · simp only [Complex.add_im, Complex.log_im, Complex.arg_I, hw_arg]
    ring

theorem cpow_neg_of_mem_lowerHalfPlane {z : ℂ} (hz : z ∈ lowerHalfPlane) (lam : ℂ) :
    (-z) ^ lam = z ^ lam * Complex.exp (I * π * lam) := by
  have hz0 : z ≠ 0 := ne_zero_of_mem_lowerHalfPlane hz
  have hneg : -z ≠ 0 := neg_ne_zero.mpr hz0
  have harg : (-z).arg = z.arg + π := Complex.arg_neg_eq_arg_add_pi_of_im_neg hz
  rw [Complex.cpow_def_of_ne_zero hneg, Complex.cpow_def_of_ne_zero hz0, ← Complex.exp_add]
  congr 1
  apply Complex.ext
  · simp [Complex.mul_re, Complex.log_re, Complex.log_im, harg]
    ring
  · simp [Complex.mul_im, Complex.log_re, Complex.log_im, harg]
    ring

/-! ### Complex-argument Gamma integrals `(2.4)` and `(3.3)` -/

/-- Equation `(2.4)` (`main.tex:218-224`) on the upper half-plane: for `\lambda \in U` and
`z \in \mathbb{H}`,
`\int_0^\infty u^{-\lambda-1} \exp(i u z)\,du = z^\lambda i^{-\lambda} \Gamma(-\lambda)`. -/
theorem integral_cpow_mul_exp_I_mul_upperHalfPlane {lam z : ℂ}
    (hlam : lam ∈ leftHalfPlane) (hz : z ∈ upperHalfPlane) :
    (∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * z)) =
      z ^ lam * (I : ℂ) ^ (-lam) * Complex.Gamma (-lam) := by
  have hlam_pos : 0 < (-lam).re := by simpa using hlam
  have hw_pos : 0 < ((-I) * z).re := by simpa [Complex.mul_re] using hz
  have h1 := LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex
    (s := -lam) (w := (-I) * z) hlam_pos hw_pos
  have hcongr : EqOn
      (fun u : ℝ ↦ (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * z))
      (fun u : ℝ ↦ (u : ℂ) ^ (-lam - 1) * Complex.exp (-((-I) * z) * (u : ℂ))) (Ioi 0) := by
    intro u _
    change (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * z) =
      (u : ℂ) ^ (-lam - 1) * Complex.exp (-((-I) * z) * (u : ℂ))
    ring_nf
  rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hcongr), h1, neg_neg,
    cpow_I_mul_of_mem_upperHalfPlane hz lam]
  have h_I_cancel : (I : ℂ) ^ lam * (I : ℂ) ^ (-lam) = 1 := by
    rw [← Complex.cpow_add _ _ I_ne_zero, add_neg_cancel, Complex.cpow_zero]
  calc
    ((-I) * z) ^ lam * Complex.Gamma (-lam)
        = ((-I) * z) ^ lam * ((I : ℂ) ^ lam * (I : ℂ) ^ (-lam)) * Complex.Gamma (-lam) := by
          rw [h_I_cancel, mul_one]
    _ = (I : ℂ) ^ lam * ((-I) * z) ^ lam * (I : ℂ) ^ (-lam) * Complex.Gamma (-lam) := by ring

/-- Companion to `(2.4)` on `-\mathbb{H}`: for `\lambda \in U` and `z \in -\mathbb{H}`,
`\int_0^\infty u^{-\lambda-1} \exp(-i u z)\,du = z^\lambda (-i)^{-\lambda} \Gamma(-\lambda)`. -/
theorem integral_cpow_mul_exp_neg_I_mul_lowerHalfPlane {lam z : ℂ}
    (hlam : lam ∈ leftHalfPlane) (hz : z ∈ lowerHalfPlane) :
    (∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * z)) =
      z ^ lam * (-I : ℂ) ^ (-lam) * Complex.Gamma (-lam) := by
  have hneg_mem : -z ∈ upperHalfPlane := by simpa using hz
  have h1 := integral_cpow_mul_exp_I_mul_upperHalfPlane hlam hneg_mem
  have hcongr : EqOn
      (fun u : ℝ ↦ (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * z))
      (fun u : ℝ ↦ (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * (-z))) (Ioi 0) := by
    intro u _
    change (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * z) =
      (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * (-z))
    ring_nf
  rw [integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi hcongr), h1,
    cpow_neg_of_mem_lowerHalfPlane hz lam]
  have h_I_neg : (-I : ℂ) ^ (-lam) = Complex.exp (I * π * lam) * (I : ℂ) ^ (-lam) := by
    have hnegI_mem : (-I : ℂ) ∈ lowerHalfPlane := by simp
    have h2 := cpow_neg_of_mem_lowerHalfPlane hnegI_mem (-lam)
    rw [neg_neg] at h2
    calc
      (-I : ℂ) ^ (-lam)
          = (-I : ℂ) ^ (-lam) *
              (Complex.exp (I * π * (-lam)) * Complex.exp (I * π * lam)) := by
            rw [← Complex.exp_add]; ring_nf; simp
      _ = ((-I : ℂ) ^ (-lam) * Complex.exp (I * π * (-lam))) *
            Complex.exp (I * π * lam) := by ring
      _ = (I : ℂ) ^ (-lam) * Complex.exp (I * π * lam) := by rw [← h2]
      _ = Complex.exp (I * π * lam) * (I : ℂ) ^ (-lam) := by ring
  rw [h_I_neg]
  ring

/-- Explicit constant `C(\lambda)` in `(2.6)` (`main.tex:238`). -/
noncomputable def negOrderPowerConst (lam : ℂ) : ℝ :=
  Real.Gamma (-lam.re) * Real.exp (π * |lam.im| / 2) / ‖Complex.Gamma (-lam)‖

/-- Equation `(2.6)` (`main.tex:236`): for `\lambda \in U` and
`z \in \mathbb{C} \setminus \mathbb{R}`,
`‖z ^ \lambda‖ ≤ C(\lambda) |Im(z)|^{Re(\lambda)}`. -/
theorem norm_cpow_le_im_rpow {lam z : ℂ} (hlam : lam ∈ leftHalfPlane) (hz : z.im ≠ 0) :
    ‖z ^ lam‖ ≤ negOrderPowerConst lam * |z.im| ^ lam.re := by
  have hlam_pos : 0 < (-lam.re) := neg_pos.mpr hlam
  have hGamma_ne : Complex.Gamma (-lam) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp at hre
    linarith
  have hGamma_norm_pos : 0 < ‖Complex.Gamma (-lam)‖ := norm_pos_iff.mpr hGamma_ne
  have him_pos : 0 < |z.im| := abs_pos.mpr hz
  have h_abs_int :
      (∫ u : ℝ in Ioi (0 : ℝ), u ^ (-lam.re - 1) * Real.exp (-u * |z.im|)) =
        |z.im| ^ lam.re * Real.Gamma (-lam.re) := by
    have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi hlam_pos him_pos
    have h1r : (1 / |z.im|) ^ (-lam.re) = |z.im| ^ lam.re := by
      rw [one_div, Real.inv_rpow him_pos.le, ← Real.rpow_neg him_pos.le, neg_neg]
    rw [h1r] at h1
    refine (integral_congr_ae (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)).trans h1
    ring_nf
  have h_dom : IntegrableOn (fun u : ℝ ↦ u ^ (-lam.re - 1) * Real.exp (-u * |z.im|)) (Ioi 0) := by
    refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hlam_pos him_pos).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    change u ^ (-lam.re - 1) * Real.exp (-(|z.im| * u)) = u ^ (-lam.re - 1) * Real.exp (-u * |z.im|)
    ring_nf
  rcases lt_or_gt_of_ne hz with hz_neg | hz_pos
  · have h_id := integral_cpow_mul_exp_neg_I_mul_lowerHalfPlane hlam hz_neg
    have h_norm_id := congrArg norm h_id
    rw [norm_mul, norm_mul] at h_norm_id
    have h_negI : ‖(-I : ℂ) ^ (-lam)‖ = Real.exp (-π / 2 * lam.im) := by
      rw [norm_cpow_eq_norm_rpow_mul_exp (neg_ne_zero.mpr I_ne_zero), norm_neg, Complex.norm_I,
        Real.one_rpow, one_mul, Complex.arg_neg_I]
      simp; ring
    have h_int_le :
        ‖∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-lam - 1) * Complex.exp (-I * (u : ℂ) * z)‖ ≤
          ∫ u : ℝ in Ioi (0 : ℝ), u ^ (-lam.re - 1) * Real.exp (-u * |z.im|) := by
      refine norm_integral_le_of_norm_le h_dom ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_exp, abs_of_neg hz_neg]
      have hre : (-I * (u : ℂ) * z).re = u * z.im := by simp [Complex.mul_re]
      rw [hre]
      simp [mul_comm]
    rw [h_norm_id, h_abs_int, h_negI] at h_int_le
    rw [mul_assoc, ← le_div_iff₀ (mul_pos (Real.exp_pos _) hGamma_norm_pos)] at h_int_le
    dsimp [negOrderPowerConst]
    rw [div_mul_eq_mul_div, le_div_iff₀ hGamma_norm_pos]
    have hexp_le : Real.exp (π / 2 * lam.im) ≤ Real.exp (π * |lam.im| / 2) := by
      gcongr
      nlinarith [le_abs_self lam.im, Real.pi_pos]
    calc
      ‖z ^ lam‖ * ‖Complex.Gamma (-lam)‖
          ≤ |z.im| ^ lam.re * Real.Gamma (-lam.re) /
              (Real.exp (-π / 2 * lam.im) * ‖Complex.Gamma (-lam)‖) *
              ‖Complex.Gamma (-lam)‖ := by gcongr
      _ = |z.im| ^ lam.re * Real.Gamma (-lam.re) * ‖Complex.Gamma (-lam)‖ /
            (Real.exp (-π / 2 * lam.im) * ‖Complex.Gamma (-lam)‖) := div_mul_eq_mul_div _ _ _
      _ = |z.im| ^ lam.re * Real.Gamma (-lam.re) / Real.exp (-π / 2 * lam.im) :=
            mul_div_mul_right _ _ hGamma_norm_pos.ne'
      _ = Real.Gamma (-lam.re) * Real.exp (π / 2 * lam.im) * |z.im| ^ lam.re := by
            rw [div_eq_mul_inv, ← Real.exp_neg]
            ring_nf
      _ ≤ Real.Gamma (-lam.re) * Real.exp (π * |lam.im| / 2) * |z.im| ^ lam.re :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (Real.Gamma_pos_of_pos hlam_pos).le)
              (Real.rpow_nonneg him_pos.le _)
  · have h_id := integral_cpow_mul_exp_I_mul_upperHalfPlane hlam hz_pos
    have h_norm_id := congrArg norm h_id
    rw [norm_mul, norm_mul] at h_norm_id
    have h_I : ‖(I : ℂ) ^ (-lam)‖ = Real.exp (π / 2 * lam.im) := by
      rw [norm_cpow_eq_norm_rpow_mul_exp I_ne_zero, Complex.norm_I,
        Real.one_rpow, one_mul, Complex.arg_I]
      simp
    have h_int_le :
        ‖∫ u : ℝ in Ioi (0 : ℝ), (u : ℂ) ^ (-lam - 1) * Complex.exp (I * (u : ℂ) * z)‖ ≤
          ∫ u : ℝ in Ioi (0 : ℝ), u ^ (-lam.re - 1) * Real.exp (-u * |z.im|) := by
      refine norm_integral_le_of_norm_le h_dom ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_
      have hu0 : 0 < u := hu
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hu0, Complex.norm_exp, abs_of_pos hz_pos]
      have hre : (I * (u : ℂ) * z).re = -u * z.im := by simp [Complex.mul_re]
      rw [hre]
      simp
    rw [h_norm_id, h_abs_int, h_I] at h_int_le
    rw [mul_assoc, ← le_div_iff₀ (mul_pos (Real.exp_pos _) hGamma_norm_pos)] at h_int_le
    dsimp [negOrderPowerConst]
    rw [div_mul_eq_mul_div, le_div_iff₀ hGamma_norm_pos]
    have hexp_le : Real.exp (-π / 2 * lam.im) ≤ Real.exp (π * |lam.im| / 2) := by
      gcongr
      nlinarith [neg_le_abs lam.im, Real.pi_pos]
    calc
      ‖z ^ lam‖ * ‖Complex.Gamma (-lam)‖
          ≤ |z.im| ^ lam.re * Real.Gamma (-lam.re) /
              (Real.exp (π / 2 * lam.im) * ‖Complex.Gamma (-lam)‖) *
              ‖Complex.Gamma (-lam)‖ := by gcongr
      _ = |z.im| ^ lam.re * Real.Gamma (-lam.re) * ‖Complex.Gamma (-lam)‖ /
            (Real.exp (π / 2 * lam.im) * ‖Complex.Gamma (-lam)‖) := div_mul_eq_mul_div _ _ _
      _ = |z.im| ^ lam.re * Real.Gamma (-lam.re) / Real.exp (π / 2 * lam.im) :=
            mul_div_mul_right _ _ hGamma_norm_pos.ne'
      _ = Real.Gamma (-lam.re) * Real.exp (-π / 2 * lam.im) * |z.im| ^ lam.re := by
            rw [div_eq_mul_inv, ← Real.exp_neg]
            ring_nf
      _ ≤ Real.Gamma (-lam.re) * Real.exp (π * |lam.im| / 2) * |z.im| ^ lam.re :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hexp_le (Real.Gamma_pos_of_pos hlam_pos).le)
              (Real.rpow_nonneg him_pos.le _)

/-! ### Complex power means -/

/-- The complex power mean `M_n^p(z) = (\frac{1}{n} \sum_{j=1}^n z_j^p)^{1/p}` for `p ≠ 0`,
and the geometric mean `\prod_{j=1}^n z_j^{1/n}` for `p = 0` (`main.tex:458-468`). -/
noncomputable def complexPowerMean {n : ℕ} (p : ℝ) (z : Fin n → ℂ) : ℂ :=
  if p = 0 then
    ∏ j : Fin n, z j ^ ((1 / (n : ℝ) : ℝ) : ℂ)
  else
    (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ)

theorem complexPowerMean_zero {n : ℕ} (z : Fin n → ℂ) :
    complexPowerMean 0 z = ∏ j : Fin n, z j ^ ((1 / (n : ℝ) : ℝ) : ℂ) := by
  simp [complexPowerMean]

theorem complexPowerMean_of_ne_zero {n : ℕ} {p : ℝ} (hp : p ≠ 0) (z : Fin n → ℂ) :
    complexPowerMean p z =
      (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ^ ((1 / p : ℝ) : ℂ) := by
  simp [complexPowerMean, hp]

theorem complexPowerMean_mem_lowerHalfPlane {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp1 : -1 ≤ p) (hp0 : p < 0) {z : Fin n → ℂ} (hz : ∀ j, z j ∈ upperHalfPlane) :
    (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ∈ lowerHalfPlane := by
  rw [mem_lowerHalfPlane_iff]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have him :
      ((((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ))).im =
        (1 / (n : ℝ)) * ∑ j : Fin n, (z j ^ (p : ℂ)).im := by
    simp [Complex.mul_im]
  rw [him]
  refine mul_neg_of_pos_of_neg (one_div_pos.mpr hn_pos) ?_
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  exact Finset.sum_neg (fun j _ ↦ cpow_mem_lowerHalfPlane_of_mem_upperHalfPlane (hz j) hp1 hp0)
    Finset.univ_nonempty

theorem complexPowerMean_mem_closedUpperHalfPlane {n : ℕ} {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) {z : Fin n → ℂ} (hz : ∀ j, z j ∈ closedUpperHalfPlane) :
    (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ∈ closedUpperHalfPlane := by
  rw [mem_closedUpperHalfPlane_iff]
  have him :
      ((((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ))).im =
        (1 / (n : ℝ)) * ∑ j : Fin n, (z j ^ (p : ℂ)).im := by
    simp [Complex.mul_im]
  rw [him]
  refine mul_nonneg (by positivity) ?_
  exact Finset.sum_nonneg (fun j _ ↦
    cpow_mem_closedUpperHalfPlane_of_mem_closedUpperHalfPlane (hz j) hp0 hp1)

/-- Convexity/Hölder domination bound (`main.tex:485`): for `0 < p ≤ 1` and `n ≥ 1`,
`‖complexPowerMean p z‖ ≤ (1 / n) ∑ j, ‖z j‖`. -/
theorem norm_complexPowerMean_le {n : ℕ} (hn : 0 < n) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (z : Fin n → ℂ) :
    ‖complexPowerMean p z‖ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ‖z j‖ := by
  rw [complexPowerMean_of_ne_zero hp0.ne']
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp0
  have h1p_ge : 1 ≤ 1 / p := one_le_one_div hp0 hp1
  let w : ℂ := ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)
  have hnorm_w : ‖w‖ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, ‖z j‖ ^ p := by
    dsimp [w]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    gcongr
    calc
      ‖∑ j : Fin n, z j ^ (p : ℂ)‖ ≤ ∑ j : Fin n, ‖z j ^ (p : ℂ)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖z j‖ ^ p := Finset.sum_congr rfl fun j _ ↦ norm_cpow_ofReal hp0.ne'
  rw [norm_cpow_ofReal h1p_pos.ne']
  calc
    ‖w‖ ^ (1 / p) ≤ ((1 / (n : ℝ)) * ∑ j : Fin n, ‖z j‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (norm_nonneg _) hnorm_w h1p_pos.le
    _ ≤ (1 / (n : ℝ)) * ∑ j : Fin n, (‖z j‖ ^ p) ^ (1 / p) := by
      have hconv := (convexOn_rpow h1p_ge).map_sum_le
        (t := Finset.univ) (w := fun _ : Fin n ↦ 1 / (n : ℝ)) (p := fun j ↦ ‖z j‖ ^ p)
        (fun _ _ ↦ by positivity)
        (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hn_pos.ne'])
        (fun j _ ↦ by simp [Real.rpow_nonneg (norm_nonneg _)])
      simpa [smul_eq_mul, Finset.mul_sum] using hconv
    _ = (1 / (n : ℝ)) * ∑ j : Fin n, ‖z j‖ := by
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- Pointwise convergence as `p → 0⁺` of `complexPowerMean p z` to the geometric mean
`complexPowerMean 0 z` for `z_1, ..., z_n ∈ \overline{\mathbb{H}}` (`main.tex:487-490`). -/
theorem tendsto_complexPowerMean_nhdsWithin_zero {n : ℕ} (hn : 0 < n)
    {z : Fin n → ℂ} (hz : ∀ j, z j ∈ closedUpperHalfPlane) :
    Tendsto (fun p : ℝ ↦ complexPowerMean p z) (𝓝[>] 0) (𝓝 (complexPowerMean 0 z)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  by_cases hall : ∀ j : Fin n, z j ≠ 0
  · have h_sum_deriv :
        HasDerivAt (fun p : ℝ ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ))
          (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Complex.log (z j)) 0 := by
      have hterm : ∀ j : Fin n, HasDerivAt (fun p : ℝ ↦ z j ^ (p : ℂ)) (Complex.log (z j)) 0 := by
        intro j
        have h1 : HasDerivAt (fun p : ℝ ↦ Complex.log (z j) * (p : ℂ)) (Complex.log (z j)) 0 := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (Complex.log (z j))
        have h2 := h1.cexp
        rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul] at h2
        refine h2.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ ?_)
        exact Complex.cpow_def_of_ne_zero (hall j) (p : ℂ)
      simpa using (HasDerivAt.sum fun j _ ↦ hterm j).const_mul ((1 / (n : ℝ) : ℝ) : ℂ)
    have h_val0 : ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ ((0 : ℝ) : ℂ) = 1 := by
      simp only [Complex.ofReal_zero, Complex.cpow_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
        one_div_mul_cancel hn_pos.ne', Complex.ofReal_one]
    have h_log_deriv :
        HasDerivAt
          (fun p : ℝ ↦ Complex.log (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)))
          (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Complex.log (z j)) 0 := by
      have h1 : HasDerivAt Complex.log (1 : ℂ) 1 := by
        simpa using Complex.hasDerivAt_log (z := (1 : ℂ)) (by simp)
      rw [← h_val0] at h1
      have h2 := HasDerivAt.comp (0 : ℝ) h1 h_sum_deriv
      rw [h_val0] at h2
      simpa only [Function.comp_def, one_mul] using h2
    have h_slope :
        Tendsto (fun p : ℝ ↦
          (p : ℂ)⁻¹ * Complex.log (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)))
          (𝓝[≠] 0) (𝓝 (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Complex.log (z j))) := by
      have hs := h_log_deriv.tendsto_slope_zero
      simp only [h_val0, Complex.log_one, sub_zero] at hs
      refine hs.congr fun p ↦ ?_
      simp [Complex.real_smul, div_eq_inv_mul]
    have h_exp :
        Tendsto (fun p : ℝ ↦ Complex.exp
          ((p : ℂ)⁻¹ * Complex.log (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ))))
          (𝓝[>] 0)
          (𝓝 (Complex.exp (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Complex.log (z j)))) :=
      (Complex.continuous_exp.tendsto _).comp
        (h_slope.mono_left (nhdsWithin_mono 0 fun x (hx : 0 < x) ↦ ne_of_gt hx))
    have hrhs_eq :
        Complex.exp (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, Complex.log (z j)) =
          complexPowerMean 0 z := by
      rw [complexPowerMean_zero, Finset.mul_sum, Complex.exp_sum]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [Complex.cpow_def_of_ne_zero (hall j), mul_comm]
    rw [hrhs_eq] at h_exp
    refine h_exp.congr' ?_
    have h_mem : Ioo (0 : ℝ) (1 / 2) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [h_mem] with p ⟨hp0, hp_half⟩
    rw [complexPowerMean_of_ne_zero hp0.ne']
    have hsum_ne : (((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)) ≠ 0 := by
      intro h0
      have hre0 := congrArg Complex.re h0
      have h_pos_re : ∀ j : Fin n, 0 < (z j ^ (p : ℂ)).re := by
        intro j
        rw [Complex.cpow_def_of_ne_zero (hall j), Complex.exp_re]
        refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
        have him : (Complex.log (z j) * (p : ℂ)).im = (z j).arg * p := by
          simp [Complex.mul_im, Complex.log_im]
        rw [him]
        have harg0 := arg_nonneg_of_mem_closedUpperHalfPlane (hz j)
        have hargpi := Complex.arg_le_pi (z j)
        exact ⟨by linarith [mul_nonneg harg0 hp0.le, Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
      have hsum_pos : 0 < (∑ j : Fin n, z j ^ (p : ℂ)).re := by
        simpa using Finset.sum_pos (fun j _ ↦ h_pos_re j) Finset.univ_nonempty
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.zero_re] at hre0
      have : 0 < (1 / (n : ℝ)) * (∑ j : Fin n, z j ^ (p : ℂ)).re :=
        mul_pos (one_div_pos.mpr hn_pos) hsum_pos
      linarith
    rw [Complex.cpow_def_of_ne_zero hsum_ne]
    congr 1
    push_cast
    ring
  · push Not at hall
    obtain ⟨j₀, hj₀⟩ := hall
    have h0_eq : complexPowerMean 0 z = 0 := by
      rw [complexPowerMean_zero]
      refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [hj₀, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr (one_div_ne_zero hn_pos.ne'))]
    rw [h0_eq, tendsto_zero_iff_norm_tendsto_zero]
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ z j ≠ 0
    have hS_lt : S.card < n := by
      have hsub : S ⊂ Finset.univ := by
        refine ⟨Finset.subset_univ _, fun h ↦ ?_⟩
        have := Finset.mem_filter.mp (h (Finset.mem_univ j₀))
        exact this.2 hj₀
      simpa using Finset.card_lt_card hsub
    have hS_lim : Tendsto
        (fun p : ℝ ↦ ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ))
        (𝓝[>] 0) (𝓝 (((S.card : ℝ) / (n : ℝ) : ℝ) : ℂ)) := by
      have hterm : ∀ j : Fin n,
          Tendsto (fun p : ℝ ↦ z j ^ (p : ℂ)) (𝓝[>] 0) (𝓝 (if z j ≠ 0 then 1 else 0)) := by
        intro j
        by_cases hj : z j ≠ 0
        · simp only [hj, ne_eq, not_false_eq_true, ↓reduceIte]
          have hc : Continuous (fun p : ℝ ↦ z j ^ (p : ℂ)) :=
            Continuous.const_cpow continuous_ofReal (Or.inl hj)
          have hlim : Tendsto (fun p : ℝ ↦ z j ^ (p : ℂ)) (𝓝[>] 0) (𝓝 (z j ^ ((0 : ℝ) : ℂ))) :=
            hc.continuousWithinAt
          simpa using hlim
        · simp only [hj, ↓reduceIte]
          have h0 : z j = 0 := not_not.mp hj
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
          rw [h0, Complex.zero_cpow (Complex.ofReal_ne_zero.mpr hp.ne')]
      have hsum : Tendsto (fun p : ℝ ↦ ∑ j : Fin n, z j ^ (p : ℂ)) (𝓝[>] 0)
          (𝓝 (∑ j : Fin n, if z j ≠ 0 then (1 : ℂ) else 0)) := by
        induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
            simp only [Finset.sum_insert ha]
            exact (hterm a).add ih
      have hmul := hsum.const_mul ((1 / (n : ℝ) : ℝ) : ℂ)
      have heq : ((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, (if z j ≠ 0 then (1 : ℂ) else 0) =
          (((S.card : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
        have hcard : (∑ j : Fin n, if z j ≠ 0 then (1 : ℂ) else 0) = (S.card : ℂ) := by
          simp [S, Finset.sum_ite]
        rw [hcard, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
        congr 1; ring
      rwa [heq] at hmul
    let q : ℝ := ((S.card : ℝ) + (n : ℝ)) / (2 * (n : ℝ))
    have hq_pos : 0 < q := by positivity
    have hq_lt1 : q < 1 := by
      have hcard_lt : (S.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hS_lt
      dsimp [q]
      rw [div_lt_one (by positivity)]
      linarith
    have h_ev_lt : ∀ᶠ p : ℝ in 𝓝[>] 0,
        ‖((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)‖ ≤ q := by
      have h_norm_lim : Tendsto
          (fun p : ℝ ↦ ‖((1 / (n : ℝ) : ℝ) : ℂ) * ∑ j : Fin n, z j ^ (p : ℂ)‖)
          (𝓝[>] 0) (𝓝 ((S.card : ℝ) / (n : ℝ))) := by
        have hcomp := (continuous_norm.tendsto _).comp hS_lim
        have hnorm_eq : ‖(((S.card : ℝ) / (n : ℝ) : ℝ) : ℂ)‖ = (S.card : ℝ) / (n : ℝ) := by
          rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rwa [hnorm_eq] at hcomp
      have h_lt : (S.card : ℝ) / (n : ℝ) < q := by
        have hcard_lt : (S.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hS_lt
        dsimp [q]
        rw [div_lt_div_iff₀ hn_pos (by positivity)]
        nlinarith
      filter_upwards [h_norm_lim.eventually (gt_mem_nhds h_lt)] with p hp
      exact le_of_lt hp
    have h_q_pow : Tendsto (fun p : ℝ ↦ q ^ (1 / p)) (𝓝[>] 0) (𝓝 0) := by
      have h1 := tendsto_rpow_atTop_of_base_lt_one q (by linarith) hq_lt1
      have h2 : Tendsto (fun p : ℝ ↦ 1 / p) (𝓝[>] 0) atTop := by
        simpa [one_div] using tendsto_inv_nhdsGT_zero
      exact h1.comp h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_q_pow
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin, h_ev_lt] with p (hp : 0 < p) hpq
    rw [complexPowerMean_of_ne_zero hp.ne']
    have h1p_pos : 0 < 1 / p := one_div_pos.mpr hp
    rw [norm_cpow_ofReal h1p_pos.ne']
    exact Real.rpow_le_rpow (norm_nonneg _) hpq h1p_pos.le

end Papers.arxiv_2312_02698
