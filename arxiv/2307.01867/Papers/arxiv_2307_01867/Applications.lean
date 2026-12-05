module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Rzadkowski, "Normalized Gompertz
   wavelets and their application", arXiv:2307.01867, https://arxiv.org/abs/2307.01867. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_01867.GompertzWaveletTwo
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum

/-!
# Applications of Second-Order Gompertz Wavelets (Section 4)

Formalization of Section 4 (`Gompertz_G_Rzadkowski.tex`, lines 328–507) of Grzegorz Rządkowski,
*"Normalized Gompertz wavelets and their application"* (`arXiv:2307.01867`):

- Forward first differences `firstDiff` ($\Delta^1 y_n = y_n - y_{n-1}$, line 372) and central
  second differences `secondDiff` ($\Delta^2 y_n = y_{n+1} - 2y_n + y_{n-1}$, line 330), together
  with the telescoping relation `secondDiff_eq_sub_firstDiff`.
- The identity `iteratedDeriv_two_gompertzFun_eq_childWavelet` relating the second derivative of a
  general Gompertz curve $y(t) = y_{\max}\exp(-\exp(-(t - b)/a))$ ($a > 0$) to the child wavelet
  $\psi_2^{a,b}(t)$ (line 337).
- The unnumbered CWT optimality lemma (`cwt_gompertzSecondDeriv_abs_le`,
  `cwt_gompertzSecondDeriv_le`, `cwt_gompertzSecondDeriv_self`, lines 339–352), proving via
  Cauchy–Schwarz that $(T^{\mathrm{wav}} y'')(c, d)$ is bounded in magnitude by
  $y_{\max} / (2\sqrt{2}\,a^{3/2})$ and attains this maximum at $(c, d) = (a, b)$.
- The discrete CWT scalogram index `discreteCwtIndex` (Eq. `(5a)`), the saturation-level
  estimator `estimateSaturationLevel` (Eq. `(5b)`), and the continuous saturation-recovery
  identity `continuous_saturation_recovery` (lines 356–367).
- The two-wave exact Gompertz superposition model `twoGompertzModel` (Section 4.1, lines 370–423),
  linearity of its second derivative and CWT, and verification of the numerical saturation-level
  estimates in Eqs. `(5c)`, `(5d)`, `(6a)`, and line 504.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

@[expose] public section
noncomputable section

open MeasureTheory Real

namespace Papers.arxiv_2307_01867

/-! ### First and Central Second Difference Operators -/

/-- Forward first difference $\Delta^1 y_n = y_n - y_{n-1}$ of a real-valued sequence
(Section 4.1, line 372 of `arXiv:2307.01867`). -/
def firstDiff (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y n - y (n - 1)

/-- Definitional unfolding of `firstDiff`. -/
theorem firstDiff_def (y : ℕ → ℝ) (n : ℕ) :
    firstDiff y n = y n - y (n - 1) :=
  rfl

/-- Evaluation formula for `firstDiff`. -/
@[simp]
theorem firstDiff_apply (y : ℕ → ℝ) (n : ℕ) :
    firstDiff y n = y n - y (n - 1) :=
  rfl

/-- Central second difference $\Delta^2 y_n = y_{n+1} - 2 y_n + y_{n-1}$ of a real-valued sequence
(Section 4, Eq. on line 330 and line 372 of `arXiv:2307.01867`). -/
def secondDiff (y : ℕ → ℝ) (n : ℕ) : ℝ :=
  y (n + 1) - 2 * y n + y (n - 1)

/-- Definitional unfolding of `secondDiff`. -/
theorem secondDiff_def (y : ℕ → ℝ) (n : ℕ) :
    secondDiff y n = y (n + 1) - 2 * y n + y (n - 1) :=
  rfl

/-- Evaluation formula for `secondDiff`. -/
@[simp]
theorem secondDiff_apply (y : ℕ → ℝ) (n : ℕ) :
    secondDiff y n = y (n + 1) - 2 * y n + y (n - 1) :=
  rfl

/-- The central second difference equals the forward difference of the first differences:
$\Delta^2 y_n = \Delta^1 y_{n+1} - \Delta^1 y_n$ (Section 4, lines 330, 372). -/
theorem secondDiff_eq_sub_firstDiff (y : ℕ → ℝ) (n : ℕ) :
    secondDiff y n = firstDiff y (n + 1) - firstDiff y n := by
  simp only [secondDiff_apply, firstDiff_apply, Nat.add_sub_cancel]
  ring

/-! ### Second Derivative of a General Gompertz Curve and CWT Optimality -/

private lemma rpow_three_halves_mul_sqrt_abs {a : ℝ} (ha : 0 < a) :
    a ^ ((3 : ℝ) / 2) * Real.sqrt |a| = a ^ 2 := by
  have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
  rw [abs_of_pos ha, hsplit, Real.rpow_add ha, Real.rpow_one, ← Real.sqrt_eq_rpow,
    mul_assoc, Real.mul_self_sqrt ha.le, sq]

/-- Exact relation between the second derivative of the general Gompertz curve
$y(t) = y_{\max} \exp(-\exp(-(t - b)/a))$ ($a > 0$) and the dilated/translated second-order
Gompertz wavelet $\psi_2^{a,b}(t)$ (Section 4, line 337 of `arXiv:2307.01867`):
$$y''(t) = \frac{y_{\max}}{2\sqrt{2}\,a^{3/2}} \psi_2^{a,b}(t).$$ -/
theorem iteratedDeriv_two_gompertzFun_eq_childWavelet (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b t : ℝ) :
    iteratedDeriv 2 (gompertzFun yMax a⁻¹ b) t =
      yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) * childWavelet gompertzWavelet2 a b t := by
  have hscale : gompertzFun yMax a⁻¹ b = yMax • gompertzFun 1 a⁻¹ b := by
    ext u
    simp [gompertzFun_apply]
  rw [hscale, iteratedDeriv_const_smul_field,
    iteratedDeriv_two_gompertzFun zero_lt_one a⁻¹ b t,
    log_div_gompertzFun zero_lt_one a⁻¹ b t,
    childWavelet_def, gompertzWavelet2_apply, stdGompertzDeriv2_apply]
  have hgomp1 : gompertzFun 1 a⁻¹ b t = Real.exp (-Real.exp (-((t - b) / a))) := by
    rw [gompertzFun_apply, one_mul]
    congr 2
    ring
  have hexp : Real.exp (-a⁻¹ * (t - b)) = Real.exp (-((t - b) / a)) := by
    congr 1
    ring
  rw [hgomp1, hexp]
  have ha_ne : a ≠ 0 := ha.ne'
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  have hpow_ne : a ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hsqrta_ne : Real.sqrt |a| ≠ 0 := (Real.sqrt_pos.mpr (abs_pos.mpr ha_ne)).ne'
  have hcancel :
      yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) *
        ((Real.sqrt |a|)⁻¹ * (2 * Real.sqrt 2)) = yMax * (a⁻¹) ^ 2 := by
    have hprod :
        (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) * Real.sqrt |a| =
          (2 * Real.sqrt 2) * a ^ 2 := by
      calc (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) * Real.sqrt |a|
          = (2 * Real.sqrt 2) * (a ^ ((3 : ℝ) / 2) * Real.sqrt |a|) := by ring
        _ = (2 * Real.sqrt 2) * a ^ 2 := by rw [rpow_three_halves_mul_sqrt_abs ha]
    field_simp [ha_ne, hsqrt2_ne, hpow_ne, hsqrta_ne] at hprod ⊢
    rw [← hprod]
  calc yMax * ((a⁻¹) ^ 2 * Real.exp (-Real.exp (-((t - b) / a))) *
          Real.exp (-((t - b) / a)) * (-1 + Real.exp (-((t - b) / a))))
      = (yMax * (a⁻¹) ^ 2) * (Real.exp (-Real.exp (-((t - b) / a))) *
          Real.exp (-((t - b) / a)) * (Real.exp (-((t - b) / a)) - 1)) := by ring
    _ = (yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) *
          ((Real.sqrt |a|)⁻¹ * (2 * Real.sqrt 2))) *
          (Real.exp (-Real.exp (-((t - b) / a))) *
            Real.exp (-((t - b) / a)) * (Real.exp (-((t - b) / a)) - 1)) := by rw [hcancel]
    _ = yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) *
          ((Real.sqrt |a|)⁻¹ * (2 * Real.sqrt 2 *
            (Real.exp (-Real.exp (-((t - b) / a))) *
              Real.exp (-((t - b) / a)) * (Real.exp (-((t - b) / a)) - 1)))) := by ring

/-- **CWT Optimality Lemma (upper bound on magnitude, Section 4, lines 339–352)**:
for $y(t) = y_{\max} \exp(-\exp(-(t - b)/a))$ with $y_{\max} \ge 0$ and $a > 0$, the continuous
wavelet transform of $y''$ against $\psi_2^{c,d}$ ($c \ne 0$) satisfies
$$|(T^{\mathrm{wav}} y'')(c, d)| \le \frac{y_{\max}}{2\sqrt{2}\,a^{3/2}}.$$ -/
theorem cwt_gompertzSecondDeriv_abs_le (yMax : ℝ) (hy : 0 ≤ yMax) {a : ℝ} (ha : 0 < a)
    (b : ℝ) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    |cwt gompertzWavelet2 (iteratedDeriv 2 (gompertzFun yMax a⁻¹ b)) c d| ≤
      yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) := by
  set C : ℝ := yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2))
  have hC : 0 ≤ C := by
    dsimp only [C]
    positivity
  have hfn : iteratedDeriv 2 (gompertzFun yMax a⁻¹ b) =
      C • childWavelet gompertzWavelet2 a b := by
    ext t
    exact iteratedDeriv_two_gompertzFun_eq_childWavelet yMax ha b t
  rw [hfn, cwt_smul_right, abs_mul, abs_of_nonneg hC]
  have hcs := abs_cwt_le_norm_mul_norm
    (memLp_childWavelet memLp_gompertzWavelet2 ha.ne' b) memLp_gompertzWavelet2 hc d
  rw [integral_sq_childWavelet ha.ne' b, integral_sq_gompertzWavelet2,
    Real.sqrt_one, mul_one] at hcs
  calc C * |cwt gompertzWavelet2 (childWavelet gompertzWavelet2 a b) c d|
      ≤ C * 1 := mul_le_mul_of_nonneg_left hcs hC
    _ = C := mul_one C

/-- **CWT Optimality Lemma (upper bound, Section 4, lines 339–352)**:
for $y_{\max} \ge 0$, $a > 0$, and $c \ne 0$,
$$(T^{\mathrm{wav}} y'')(c, d) \le \frac{y_{\max}}{2\sqrt{2}\,a^{3/2}}.$$ -/
theorem cwt_gompertzSecondDeriv_le (yMax : ℝ) (hy : 0 ≤ yMax) {a : ℝ} (ha : 0 < a)
    (b : ℝ) {c : ℝ} (hc : c ≠ 0) (d : ℝ) :
    cwt gompertzWavelet2 (iteratedDeriv 2 (gompertzFun yMax a⁻¹ b)) c d ≤
      yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) :=
  (le_abs_self _).trans (cwt_gompertzSecondDeriv_abs_le yMax hy ha b hc d)

/-- **CWT Optimality Lemma (attainment at `(a, b)`, Section 4, lines 339–352)**:
the continuous wavelet transform of $y''$ attains its global maximum at $(c, d) = (a, b)$:
$$(T^{\mathrm{wav}} y'')(a, b) = \frac{y_{\max}}{2\sqrt{2}\,a^{3/2}}.$$ -/
theorem cwt_gompertzSecondDeriv_self (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    cwt gompertzWavelet2 (iteratedDeriv 2 (gompertzFun yMax a⁻¹ b)) a b =
      yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2)) := by
  set C : ℝ := yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2))
  have hfn : iteratedDeriv 2 (gompertzFun yMax a⁻¹ b) =
      C • childWavelet gompertzWavelet2 a b := by
    ext t
    exact iteratedDeriv_two_gompertzFun_eq_childWavelet yMax ha b t
  rw [hfn, cwt_smul_right,
    cwt_self_of_norm_sq_eq_one integral_sq_gompertzWavelet2 ha.ne' b, mul_one]

/-! ### Discrete CWT Index and Saturation-Level Estimator `(5a)`–`(5b)` -/

/-- Discrete CWT scalogram index
$$\mathrm{Index}(a, b) = \sum_{n=1}^{N} \Delta^2 y_n \, \psi_2^{a,b}(n)$$
for a discrete time series $(y_n)$ (Section 4, Eq. `(5a)` of `arXiv:2307.01867`). -/
def discreteCwtIndex (y : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, secondDiff y n * childWavelet gompertzWavelet2 a b n

/-- Definitional unfolding of `discreteCwtIndex`. -/
theorem discreteCwtIndex_def (y : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    discreteCwtIndex y N a b =
      ∑ n ∈ Finset.Icc 1 N, secondDiff y n * childWavelet gompertzWavelet2 a b n :=
  rfl

/-- Evaluation formula for `discreteCwtIndex`. -/
@[simp]
theorem discreteCwtIndex_apply (y : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    discreteCwtIndex y N a b =
      ∑ n ∈ Finset.Icc 1 N, secondDiff y n * childWavelet gompertzWavelet2 a b n :=
  rfl

/-- Saturation-level estimator
$$\widehat{y}_{\max} = 2\sqrt{2}\,a^{3/2}\,\mathrm{Index}(a, b)$$
from a local scalogram maximum at scale $a$ and shift $b$ (Section 4, Eq. `(5b)`). -/
def estimateSaturationLevel (y : ℕ → ℝ) (N : ℕ) (a b : ℝ) : ℝ :=
  2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2) * discreteCwtIndex y N a b

/-- Definitional unfolding of `estimateSaturationLevel`. -/
theorem estimateSaturationLevel_def (y : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    estimateSaturationLevel y N a b =
      2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2) * discreteCwtIndex y N a b :=
  rfl

/-- Evaluation formula for `estimateSaturationLevel`. -/
@[simp]
theorem estimateSaturationLevel_apply (y : ℕ → ℝ) (N : ℕ) (a b : ℝ) :
    estimateSaturationLevel y N a b =
      2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2) * discreteCwtIndex y N a b :=
  rfl

/-- Continuous-time exact saturation recovery (Section 4, Eqs. `(5a)`–`(5b)`, lines 356–367):
$$2\sqrt{2}\,a^{3/2}\,(T^{\mathrm{wav}} y'')(a, b) = y_{\max}.$$ -/
theorem continuous_saturation_recovery (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2) *
      cwt gompertzWavelet2 (iteratedDeriv 2 (gompertzFun yMax a⁻¹ b)) a b = yMax := by
  rw [cwt_gompertzSecondDeriv_self yMax ha b]
  have hne : 2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2) ≠ 0 := by positivity
  exact mul_div_cancel₀ yMax hne

/-! ### Two-Wave Gompertz Model and Numerical Saturation Estimates `(5c)`, `(5d)`, `(6a)` -/

/-- Two-wave exact Gompertz superposition model
$$y(t) = 100000\,e^{-e^{-(t - 25)/8}} + 200000\,e^{-e^{-(t - 200)/20}}$$
from Section 4.1 (line 371 of `arXiv:2307.01867`). -/
def twoGompertzModel (t : ℝ) : ℝ :=
  gompertzFun 100000 (8 : ℝ)⁻¹ 25 t + gompertzFun 200000 (20 : ℝ)⁻¹ 200 t

/-- Definitional unfolding of `twoGompertzModel`. -/
theorem twoGompertzModel_def (t : ℝ) :
    twoGompertzModel t =
      gompertzFun 100000 (8 : ℝ)⁻¹ 25 t + gompertzFun 200000 (20 : ℝ)⁻¹ 200 t :=
  rfl

/-- Evaluation formula for `twoGompertzModel`. -/
@[simp]
theorem twoGompertzModel_apply (t : ℝ) :
    twoGompertzModel t =
      gompertzFun 100000 (8 : ℝ)⁻¹ 25 t + gompertzFun 200000 (20 : ℝ)⁻¹ 200 t :=
  rfl

/-- Linearity of the second derivative of `twoGompertzModel` (Section 4.1). -/
theorem iteratedDeriv_two_twoGompertzModel (t : ℝ) :
    iteratedDeriv 2 twoGompertzModel t =
      iteratedDeriv 2 (gompertzFun 100000 (8 : ℝ)⁻¹ 25) t +
        iteratedDeriv 2 (gompertzFun 200000 (20 : ℝ)⁻¹ 200) t := by
  have heq : twoGompertzModel =
      gompertzFun 100000 (8 : ℝ)⁻¹ 25 + gompertzFun 200000 (20 : ℝ)⁻¹ 200 := rfl
  have hc1 : ContDiffAt ℝ 2 (gompertzFun 100000 (8 : ℝ)⁻¹ 25) t :=
    (contDiff_gompertzFun 100000 (8 : ℝ)⁻¹ 25).contDiffAt.of_le le_top
  have hc2 : ContDiffAt ℝ 2 (gompertzFun 200000 (20 : ℝ)⁻¹ 200) t :=
    (contDiff_gompertzFun 200000 (20 : ℝ)⁻¹ 200).contDiffAt.of_le le_top
  rw [heq, iteratedDeriv_add hc1 hc2]

private lemma abs_stdGompertzDeriv2_le_four (u : ℝ) :
    |stdGompertzDeriv2 u| ≤ 4 := by
  set z : ℝ := Real.exp (-u)
  have hz_pos : 0 < z := Real.exp_pos (-u)
  have hexp_neg_z : Real.exp (-z) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have heq : |stdGompertzDeriv2 u| = Real.exp (-z) * z * |z - 1| := by
    rw [stdGompertzDeriv2_apply, abs_mul, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos hz_pos]
  rw [heq]
  rcases le_or_gt z 1 with hz1 | hz1
  · have habs : |z - 1| ≤ 1 := by
      rw [abs_of_nonpos (by linarith)]
      linarith
    have hprod_nonneg : 0 ≤ Real.exp (-z) * z :=
      mul_nonneg (Real.exp_pos (-z)).le hz_pos.le
    calc Real.exp (-z) * z * |z - 1|
        ≤ (Real.exp (-z) * z) * 1 := mul_le_mul_of_nonneg_left habs hprod_nonneg
      _ ≤ (1 * 1) * 1 := by nlinarith [Real.exp_pos (-z)]
      _ ≤ 4 := by norm_num
  · have habs : |z - 1| = z - 1 := abs_of_pos (by linarith)
    have hhalf : z / 2 ≤ Real.exp (z / 2) := by
      linarith [Real.add_one_le_exp (z / 2)]
    have hzsq : z ^ 2 ≤ 4 * Real.exp z := by
      have hsq : (z / 2) ^ 2 ≤ Real.exp (z / 2) ^ 2 := by
        nlinarith
      rw [← Real.exp_nat_mul] at hsq
      have hexp2 : (2 : ℕ) * (z / 2) = z := by ring
      rw [hexp2] at hsq
      linarith
    have hprod : Real.exp (-z) * z ^ 2 ≤ 4 := by
      rw [Real.exp_neg]
      have hexp_pos : 0 < Real.exp z := Real.exp_pos z
      rw [inv_mul_le_iff₀ hexp_pos]
      linarith
    rw [habs]
    nlinarith [Real.exp_pos (-z)]

private lemma integrable_gompertzSecondDeriv_mul_childWavelet
    (yMax : ℝ) {a : ℝ} (ha : 0 < a) (b c d : ℝ) :
    Integrable (fun x : ℝ ↦
      iteratedDeriv 2 (gompertzFun yMax a⁻¹ b) x * childWavelet gompertzWavelet2 c d x) := by
  set C : ℝ := yMax / (2 * Real.sqrt 2 * a ^ ((3 : ℝ) / 2))
  have hint : Integrable (fun x : ℝ ↦ C * childWavelet gompertzWavelet2 a b x) :=
    (integrable_childWavelet integrable_gompertzWavelet2 ha.ne' b).const_mul C
  have hmeas : AEStronglyMeasurable (childWavelet gompertzWavelet2 c d) volume := by
    have hcont : Continuous (childWavelet gompertzWavelet2 c d) := by
      have heq : childWavelet gompertzWavelet2 c d =
          fun x : ℝ ↦ (Real.sqrt |c|)⁻¹ * (2 * Real.sqrt 2 *
            (Real.exp (-Real.exp (-((x - d) / c))) *
              Real.exp (-((x - d) / c)) * (Real.exp (-((x - d) / c)) - 1))) := rfl
      rw [heq]
      fun_prop
    exact hcont.aestronglyMeasurable
  have hbdd : ∀ᵐ x ∂volume, ‖childWavelet gompertzWavelet2 c d x‖ ≤
      (Real.sqrt |c|)⁻¹ * (8 * Real.sqrt 2) := by
    refine Filter.Eventually.of_forall fun x ↦ ?_
    have h2s2 : 0 < 2 * Real.sqrt 2 := mul_pos two_pos (Real.sqrt_pos.mpr two_pos)
    rw [childWavelet_def, gompertzWavelet2_apply, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_inv, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos h2s2]
    have h4 := abs_stdGompertzDeriv2_le_four ((x - d) / c)
    have hinv_nonneg : 0 ≤ (Real.sqrt |c|)⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
    calc (Real.sqrt |c|)⁻¹ * (2 * Real.sqrt 2 * |stdGompertzDeriv2 ((x - d) / c)|)
        ≤ (Real.sqrt |c|)⁻¹ * (2 * Real.sqrt 2 * 4) := by gcongr
      _ = (Real.sqrt |c|)⁻¹ * (8 * Real.sqrt 2) := by ring
  have hmul := hint.bdd_mul hmeas hbdd
  refine hmul.congr (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [iteratedDeriv_two_gompertzFun_eq_childWavelet yMax ha b x]
  ring

/-- Linearity of the CWT applied to the second derivative of `twoGompertzModel`
(Section 4.1, lines 370–423). -/
theorem cwt_twoGompertzModel_secondDeriv (c d : ℝ) :
    cwt gompertzWavelet2 (iteratedDeriv 2 twoGompertzModel) c d =
      cwt gompertzWavelet2 (iteratedDeriv 2 (gompertzFun 100000 (8 : ℝ)⁻¹ 25)) c d +
        cwt gompertzWavelet2 (iteratedDeriv 2 (gompertzFun 200000 (20 : ℝ)⁻¹ 200)) c d := by
  simp only [cwt_def, iteratedDeriv_two_twoGompertzModel, add_mul]
  exact integral_add
    (integrable_gompertzSecondDeriv_mul_childWavelet 100000 (by norm_num) 25 c d)
    (integrable_gompertzSecondDeriv_mul_childWavelet 200000 (by norm_num) 200 c d)

private lemma two_mul_sqrt_two_mul_rpow_three_halves {x : ℝ} (hx : 0 < x) :
    2 * Real.sqrt 2 * x ^ ((3 : ℝ) / 2) = 2 * x * Real.sqrt (2 * x) := by
  have hsplit : (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 := by norm_num
  rw [hsplit, Real.rpow_add hx, Real.rpow_one, ← Real.sqrt_eq_rpow,
    Real.sqrt_mul two_pos.le x]
  ring

private lemma abs_sub_lt_one_of_sq_bounds {A M R : ℝ} (hA : 0 ≤ A) (hM : 0 ≤ M)
    (h1 : (M - 1) ^ 2 < A ^ 2 * R) (h2 : A ^ 2 * R < (M + 1) ^ 2) :
    |A * Real.sqrt R - M| < 1 := by
  have hR_nonneg : 0 ≤ R := by
    by_contra hR
    push Not at hR
    have : A ^ 2 * R ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg A) hR.le
    nlinarith [sq_nonneg (M - 1)]
  have hsq : (A * Real.sqrt R) ^ 2 = A ^ 2 * R := by
    rw [mul_pow, Real.sq_sqrt hR_nonneg]
  have hX_nonneg : 0 ≤ A * Real.sqrt R := mul_nonneg hA (Real.sqrt_nonneg R)
  have h_upper : A * Real.sqrt R < M + 1 := by
    nlinarith
  have h_lower : M - 1 < A * Real.sqrt R := by
    rcases le_or_gt M 1 with hM1 | hM1
    · rcases eq_or_lt_of_le hM1 with rfl | hM_lt
      · by_contra hle
        have hX0 : A * Real.sqrt R = 0 := le_antisymm (by linarith) hX_nonneg
        have : A ^ 2 * R = 0 := by rw [← hsq, hX0]; norm_num
        linarith
      · linarith
    · nlinarith
  exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩

/-- Numerical verification of Eq. `(5c)` (Section 4.1, line 417):
$2\sqrt{2}\cdot 8^{3/2}\cdot 1551 = 99264 \approx 99{,}264$. -/
theorem numerical_saturation_5c :
    |2 * Real.sqrt 2 * (8 : ℝ) ^ ((3 : ℝ) / 2) * 1551 - 99264| < 1 := by
  rw [two_mul_sqrt_two_mul_rpow_three_halves (by norm_num)]
  have hsqrt16 : Real.sqrt (2 * 8) = 4 := by
    have h4 : (2 : ℝ) * 8 = 4 ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  rw [hsqrt16]
  norm_num

/-- Numerical verification of Eq. `(5d)` (Section 4.1, line 421):
$2\sqrt{2}\cdot 20^{3/2}\cdot 789.5 \approx 199{,}729$ within $1$. -/
theorem numerical_saturation_5d :
    |2 * Real.sqrt 2 * (20 : ℝ) ^ ((3 : ℝ) / 2) * 789.5 - 199729| < 1 := by
  have heq : 2 * Real.sqrt 2 * (20 : ℝ) ^ ((3 : ℝ) / 2) * 789.5 =
      31580 * Real.sqrt 40 := by
    rw [two_mul_sqrt_two_mul_rpow_three_halves (by norm_num)]
    norm_num
    ring
  rw [heq]
  exact abs_sub_lt_one_of_sq_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Numerical verification of Eq. `(6a)` (Section 4.2, line 472):
$2\sqrt{2}\cdot 41^{3/2}\cdot 497.8 \approx 369{,}637$ within $1$. -/
theorem numerical_saturation_6a :
    |2 * Real.sqrt 2 * (41 : ℝ) ^ ((3 : ℝ) / 2) * 497.8 - 369637| < 1 := by
  have heq : 2 * Real.sqrt 2 * (41 : ℝ) ^ ((3 : ℝ) / 2) * 497.8 =
      40819.6 * Real.sqrt 82 := by
    rw [two_mul_sqrt_two_mul_rpow_three_halves (by norm_num)]
    norm_num
    ring
  rw [heq]
  exact abs_sub_lt_one_of_sq_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Numerical verification of the single-wave Covid-19 saturation estimate (Section 4.2, line 504):
$2\sqrt{2}\cdot 13^{3/2}\cdot 1426 \approx 189{,}051$ within $1$. -/
theorem numerical_saturation_covid_single :
    |2 * Real.sqrt 2 * (13 : ℝ) ^ ((3 : ℝ) / 2) * 1426 - 189051| < 1 := by
  have heq : 2 * Real.sqrt 2 * (13 : ℝ) ^ ((3 : ℝ) / 2) * 1426 =
      37076 * Real.sqrt 26 := by
    rw [two_mul_sqrt_two_mul_rpow_three_halves (by norm_num)]
    norm_num
    ring
  rw [heq]
  exact abs_sub_lt_one_of_sq_bounds (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end Papers.arxiv_2307_01867
