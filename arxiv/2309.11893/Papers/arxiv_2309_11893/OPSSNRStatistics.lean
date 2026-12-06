module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2309_11893.SystemModel
public import Papers.arxiv_2309_11893.RPSSNRStatistics
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import Mathlib.Data.Nat.Choose.Multinomial
public import TauCeti.Probability.Distributions.Nakagami.Basic
public import TauCeti.Probability.Distributions.Nakagami.Moments
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Independence.Integration
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# End-to-End SNR Statistics Under Optimal Phase Shifting (OPS)

This module formalizes the Nakagami-$m$ and double Nakagami-$m$ characteristic functions,
joint OPS amplitude characteristic functions, and multinomial moments of Section III
(`RISCOMMLsubmitted.tex:151-176`, unnumbered CHF displays after Eq. (9) and Eq. (10)) of Selimis,
Peppas, Alexandropoulos, and Lazarakis, *On the Performance Analysis of RIS-Empowered
Communications Over Nakagami-$m$ Fading* (`arXiv:2309.11893v1`). See
`Papers.arxiv_2309_11893.OPSPeppasCharFun` for Peppas's unnumbered ${}_2F_1$ representation
with Abel regularization, `Papers.arxiv_2309_11893.OPSInversion` for Eq. (9) Gil-Pelaez
inversion, and `Papers.arxiv_2309_11893.OPSLargeN` for Eqs. (11)–(12).

## Main declarations

- `nakagamiCharFun`, `charFun_nakagamiMeasure_eq_kummerM`, `continuous_nakagamiCharFun`,
  `norm_nakagamiCharFun_le_one`: Characteristic function $\Psi_{|h_d|}(t)$ of a Nakagami-$m$
  envelope in terms of ${}_1F_1$ (unnumbered display after Eq. (9)), proved from
  `TauCeti.Probability.nakagamiMeasure`.
- `doubleNakagamiCharFun`, `charFun_map_mul_eq_doubleNakagamiCharFun`,
  `doubleNakagamiCharFun_symm`: Global Nakagami-conditioned integral definition of the double
  Nakagami-$m$ CHF $\Psi_{X_n}(t)$ for all $m_{h_n}, m_{g_n} > 0$, continuity, unit bound, symmetry,
  and identification with `charFun (P.map (fun ω ↦ H ω * G ω))`.
- `opsJointCharFun`, `opsJointCharFunNoDirect`, `charFun_opsAmplitude_eq_opsJointCharFun`,
  `charFun_opsAmplitude_noDirect_eq_opsJointCharFun`: Product CHFs for the OPS envelope with and
  without a direct link.
- `opsMultinomialMoment`, `integral_pow_opsSNR_noDirect_eq_multinomial`,
  `opsMean_noDirect_iid_eq_quadratic`: Multinomial expansion of the $k$-th moment
  $\mu_{\gamma_C}(k)$ (Eq. (10)) and exact $O(N^2)$ quadratic scaling of the
  first moment $\mu_{\gamma_C}(1)$.

## Source correspondence

- Section III (`RISCOMMLsubmitted.tex:151-176`), unnumbered CHF displays after Eq. (9) and
  Eq. (10): `nakagamiCharFun`, `doubleNakagamiCharFun`, `opsJointCharFun`, `opsMultinomialMoment`.

## Formalization Notes

None.
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Finset Filter
open scoped NNReal Nat Topology

public section

/-! ### Nakagami-$m$ and Double Nakagami-$m$ Characteristic Functions (Unnumbered Displays) -/

/-- Characteristic function $\Psi_{|h_d|}(t)$ of a Nakagami-$m$ envelope with parameters
$(m, \Omega)$ and $\Lambda = \Omega / m$:
$\Psi_{|h_d|}(t) = {}_1F_1(m; \frac{1}{2}; -\frac{1}{4}\Lambda t^2) +
\frac{\jmath t \sqrt{\Lambda}\,\Gamma(m + \frac{1}{2})}{\Gamma(m)}\,
{}_1F_1(m + \frac{1}{2}; \frac{3}{2}; -\frac{1}{4}\Lambda t^2)$
(Section III, unnumbered display after Eq. (9), citing Annamalai et al.). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nakagamiCharFun (m Ω t : ℝ) : ℂ :=
  (Real.kummerM m (1 / 2) (-0.25 * (Ω / m) * t ^ 2) : ℂ) +
    Complex.I * (t : ℂ) * (Real.sqrt (Ω / m) : ℂ) *
      ((Real.Gamma (m + 1 / 2) / Real.Gamma m : ℝ) : ℂ) *
      (Real.kummerM (m + 1 / 2) (3 / 2) (-0.25 * (Ω / m) * t ^ 2) : ℂ)

/-- Unfolding lemma for `nakagamiCharFun`. -/
theorem nakagamiCharFun_def (m Ω t : ℝ) :
    nakagamiCharFun m Ω t =
      (Real.kummerM m (1 / 2) (-0.25 * (Ω / m) * t ^ 2) : ℂ) +
        Complex.I * (t : ℂ) * (Real.sqrt (Ω / m) : ℂ) *
          ((Real.Gamma (m + 1 / 2) / Real.Gamma m : ℝ) : ℂ) *
          (Real.kummerM (m + 1 / 2) (3 / 2) (-0.25 * (Ω / m) * t ^ 2) : ℂ) :=
  rfl

/-- At $t = 0$, `nakagamiCharFun m Ω 0 = 1`. -/
theorem nakagamiCharFun_zero (m Ω : ℝ) :
    nakagamiCharFun m Ω 0 = 1 := by
  rw [nakagamiCharFun_def]
  simp [Real.kummerM_zero_right]

private lemma factorial_two_mul_eq_pochhammer (j : ℕ) :
    ((2 * j).factorial : ℝ) =
      (4 : ℝ) ^ j * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval (1 / 2) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hfac : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hfac, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast; rw [ih]; ring

private lemma factorial_two_mul_add_one_eq_pochhammer (j : ℕ) :
    ((2 * j + 1).factorial : ℝ) =
      (4 : ℝ) ^ j * (j.factorial : ℝ) * (ascPochhammer ℝ j).eval (3 / 2) := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hfac : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    have hfac2 : 2 * k + 2 = (2 * k + 1) + 1 := by omega
    rw [hfac, Nat.factorial_succ, hfac2, Nat.factorial_succ, ascPochhammer_succ_eval]
    push_cast; rw [ih, Nat.factorial_succ]; push_cast; ring

private lemma gamma_add_nat_eq_pochhammer_mul {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.Gamma (x + (k : ℝ)) = (ascPochhammer ℝ k).eval x * Real.Gamma x := by
  induction k with
  | zero => simp
  | succ j ih =>
    have hpos : 0 < x + (j : ℝ) := by positivity
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one hpos.ne', ih, ascPochhammer_succ_eval]
    ring

private lemma hasSum_real_kummerM_local (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (z : ℝ) :
    HasSum (fun j : ℕ ↦
      ((ascPochhammer ℝ j).eval a / ((ascPochhammer ℝ j).eval b * (j.factorial : ℝ))) * z ^ j)
      (Real.kummerM a b z) := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have hre := Complex.reCLM.hasSum (Complex.hasSum_kummerM (a : ℂ) hbC (z : ℂ))
  rw [Real.complex_kummerM_ofReal, Complex.reCLM_apply, Complex.ofReal_re] at hre
  refine hre.congr_fun fun j ↦ ?_
  have hp : ∀ r : ℝ, (ascPochhammer ℂ j).eval (r : ℂ) = (((ascPochhammer ℝ j).eval r : ℝ) : ℂ) :=
    fun r ↦ by
      induction j with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
  simp only [Complex.reCLM_apply, hp]
  norm_cast

private lemma hasSum_cos_real (u : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * u ^ (2 * j) / ((2 * j).factorial : ℝ)) (Real.cos u) := by
  have hre := Complex.reCLM.hasSum (Complex.hasSum_cos (u : ℂ))
  rw [← Complex.ofReal_cos, Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre.congr_fun fun j ↦ by simp only [Complex.reCLM_apply]; norm_cast

private lemma hasSum_sin_real (u : ℝ) :
    HasSum (fun j : ℕ ↦ (-1 : ℝ) ^ j * u ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ))
      (Real.sin u) := by
  have hre := Complex.reCLM.hasSum (Complex.hasSum_sin (u : ℂ))
  rw [← Complex.ofReal_sin, Complex.reCLM_apply, Complex.ofReal_re] at hre
  exact hre.congr_fun fun j ↦ by simp only [Complex.reCLM_apply]; norm_cast

/-- Exact closed-form characteristic function of `TauCeti.Probability.nakagamiMeasure m Ω`
for $m > 0, \Omega > 0, t \in \mathbb{R}$, proving the unnumbered $\Psi_{|h_d|}$ display after
Eq. (9) from first principles via the even/odd cosine-sine series expansion of $e^{\jmath t x}$. -/
theorem charFun_nakagamiMeasure_eq_kummerM {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    charFun (TauCeti.Probability.nakagamiMeasure m Ω) t = nakagamiCharFun m Ω t := by
  let μ := TauCeti.Probability.nakagamiMeasure m Ω
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  have h_char : charFun μ t =
      ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) + Complex.I * ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) := by
    rw [charFun_apply_real, show (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) =
        fun x ↦ ((Real.cos (t * x) : ℝ) : ℂ) + Complex.I * ((Real.sin (t * x) : ℝ) : ℂ) by
      ext x
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring]
    have hcos_int : Integrable (fun x : ℝ ↦ ((Real.cos (t * x) : ℝ) : ℂ)) μ :=
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)).ofReal
    have hsin_int : Integrable (fun x : ℝ ↦ ((Real.sin (t * x) : ℝ) : ℂ)) μ :=
      (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _)).ofReal
    have hc1 : ∫ x : ℝ, ((Real.cos (t * x) : ℝ) : ℂ) ∂μ = ((∫ x, Real.cos (t * x) ∂μ : ℝ) : ℂ) :=
      integral_ofReal
    have hs1 : ∫ x : ℝ, ((Real.sin (t * x) : ℝ) : ℂ) ∂μ = ((∫ x, Real.sin (t * x) ∂μ : ℝ) : ℂ) :=
      integral_ofReal
    rw [integral_add hcos_int (hsin_int.const_mul Complex.I), integral_const_mul, hc1, hs1]
  have hb1 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hb3 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓm : Real.Gamma m ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have h_even_int : ∀ (s : ℝ) (j : ℕ),
      ∫ x, (s ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) ∂μ =
        ((ascPochhammer ℝ j).eval m / ((ascPochhammer ℝ j).eval (1 / 2) * (j.factorial : ℝ))) *
          (s * 0.25 * (Ω / m) * t ^ 2) ^ j := by
    intro s j
    rw [integral_const_mul, TauCeti.Probability.integral_pow_nakagamiMeasure hm hΩ (2 * j),
      show m + ((2 * j : ℕ) : ℝ) / 2 = m + (j : ℝ) by push_cast; ring,
      gamma_add_nat_eq_pochhammer_mul hm j, factorial_two_mul_eq_pochhammer j,
      show (Ω / m) ^ (((2 * j : ℕ) : ℝ) / 2) = (Ω / m) ^ j by
        rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel_left₀ _ two_ne_zero, rpow_natCast],
      show (s * 0.25 * (Ω / m) * t ^ 2) ^ j = s ^ j * (Ω / m) ^ j * t ^ (2 * j) / (4 : ℝ) ^ j by
        rw [show s * 0.25 * (Ω / m) * t ^ 2 = s * (Ω / m) * t ^ 2 / 4 by ring,
          div_pow, mul_pow, mul_pow, ← pow_mul]]
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hp : (ascPochhammer ℝ j).eval (1 / 2) ≠ 0 :=
      (ascPochhammer_pos j (1 / 2 : ℝ) (by norm_num)).ne'
    field_simp [hΓm, hj, h4, hp]
  have h_cos : ∫ x, Real.cos (t * x) ∂μ = Real.kummerM m (1 / 2) (-0.25 * (Ω / m) * t ^ 2) := by
    let F : ℕ → ℝ → ℝ := fun j x ↦ (-1 : ℝ) ^ j * (t * x) ^ (2 * j) / ((2 * j).factorial : ℝ)
    have hrew : ∀ j, F j = fun x ↦ ((-1 : ℝ) ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ)) *
        x ^ (2 * j) := fun j ↦ by ext x; dsimp only [F]; rw [mul_pow]; ring
    have hnorm : ∀ j, (fun x ↦ ‖F j x‖) = fun x ↦
        ((1 : ℝ) ^ j * t ^ (2 * j) / ((2 * j).factorial : ℝ)) * x ^ (2 * j) := fun j ↦ by
      ext x; dsimp only [F]
      have hsq : (t * x) ^ (2 * j) = (t ^ 2) ^ j * (x ^ 2) ^ j := by
        rw [← pow_mul, ← pow_mul, ← mul_pow]
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, hsq,
        abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← pow_mul, ← pow_mul]
      ring
    have hsum_norm : Summable (fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ) := by
      simp_rw [hnorm, h_even_int 1, one_mul]
      exact (hasSum_real_kummerM_local m hb1 (0.25 * (Ω / m) * t ^ 2)).summable
    have htot := hasSum_integral_of_summable_integral_norm
      (fun j ↦ by
        rw [hrew j]; exact (TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω _).const_mul _)
      hsum_norm
    rw [show (fun x ↦ ∑' j : ℕ, F j x) = fun x ↦ Real.cos (t * x) from
      funext fun x ↦ (hasSum_cos_real (t * x)).tsum_eq] at htot
    simp_rw [hrew, h_even_int (-1), show (-1 : ℝ) * 0.25 = -0.25 by norm_num] at htot
    exact htot.unique (hasSum_real_kummerM_local m hb1 (-0.25 * (Ω / m) * t ^ 2))
  have h_odd_int : ∀ (s c : ℝ) (j : ℕ),
      ∫ x, (s ^ j * (c * t ^ (2 * j)) / ((2 * j + 1).factorial : ℝ)) * x ^ (2 * j + 1) ∂μ =
        (c * Real.sqrt (Ω / m) * (Real.Gamma (m + 1 / 2) / Real.Gamma m)) *
          (((ascPochhammer ℝ j).eval (m + 1 / 2) /
            ((ascPochhammer ℝ j).eval (3 / 2) * (j.factorial : ℝ))) *
            (s * 0.25 * (Ω / m) * t ^ 2) ^ j) := by
    intro s c j
    rw [integral_const_mul, TauCeti.Probability.integral_pow_nakagamiMeasure hm hΩ (2 * j + 1),
      show m + ((2 * j + 1 : ℕ) : ℝ) / 2 = (m + 1 / 2) + (j : ℝ) by push_cast; ring,
      gamma_add_nat_eq_pochhammer_mul (by positivity) j, factorial_two_mul_add_one_eq_pochhammer j,
      show (Ω / m) ^ (((2 * j + 1 : ℕ) : ℝ) / 2) = (Ω / m) ^ j * Real.sqrt (Ω / m) by
        rw [show ((2 * j + 1 : ℕ) : ℝ) / 2 = (j : ℝ) + 1 / 2 by push_cast; ring,
          rpow_add (by positivity), rpow_natCast, ← Real.sqrt_eq_rpow],
      show (s * 0.25 * (Ω / m) * t ^ 2) ^ j = s ^ j * (Ω / m) ^ j * t ^ (2 * j) / (4 : ℝ) ^ j by
        rw [show s * 0.25 * (Ω / m) * t ^ 2 = s * (Ω / m) * t ^ 2 / 4 by ring,
          div_pow, mul_pow, mul_pow, ← pow_mul]]
    have hj : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have h4 : (4 : ℝ) ^ j ≠ 0 := by positivity
    have hp : (ascPochhammer ℝ j).eval (3 / 2) ≠ 0 :=
      (ascPochhammer_pos j (3 / 2 : ℝ) (by norm_num)).ne'
    field_simp [hΓm, hj, h4, hp]
  have h_sin : ∫ x, Real.sin (t * x) ∂μ =
      t * Real.sqrt (Ω / m) * (Real.Gamma (m + 1 / 2) / Real.Gamma m) *
        Real.kummerM (m + 1 / 2) (3 / 2) (-0.25 * (Ω / m) * t ^ 2) := by
    let F : ℕ → ℝ → ℝ :=
      fun j x ↦ (-1 : ℝ) ^ j * (t * x) ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ)
    have hrew : ∀ j, F j = fun x ↦
        ((-1 : ℝ) ^ j * (t * t ^ (2 * j)) / ((2 * j + 1).factorial : ℝ)) * x ^ (2 * j + 1) :=
      fun j ↦ by ext x; dsimp only [F]; rw [mul_pow, pow_succ, pow_succ]; ring
    have hae_norm : ∀ j, (fun x ↦ ‖F j x‖) =ᵐ[μ] fun x ↦
        ((1 : ℝ) ^ j * (|t| * t ^ (2 * j)) / ((2 * j + 1).factorial : ℝ)) * x ^ (2 * j + 1) := by
      intro j
      filter_upwards [TauCeti.Probability.ae_pos_nakagamiMeasure m Ω] with x hx
      dsimp only [F]
      have hfac : (0 : ℝ) ≤ ((2 * j + 1).factorial : ℝ) := Nat.cast_nonneg _
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_pow, abs_mul, mul_pow, abs_of_nonneg hfac, abs_of_nonneg hx.le,
        pow_succ', pow_mul, sq_abs, ← pow_mul]
      ring
    have hsum_norm : Summable (fun j : ℕ ↦ ∫ x, ‖F j x‖ ∂μ) := by
      simp_rw [fun j ↦ integral_congr_ae (hae_norm j), h_odd_int 1 |t|, one_mul]
      exact ((hasSum_real_kummerM_local (m + 1 / 2) hb3 (0.25 * (Ω / m) * t ^ 2)).mul_left
        _).summable
    have htot := hasSum_integral_of_summable_integral_norm
      (fun j ↦ by
        rw [hrew j]
        exact (TauCeti.Probability.integrable_pow_nakagamiMeasure m Ω _).const_mul _)
      hsum_norm
    rw [show (fun x ↦ ∑' j : ℕ, F j x) = fun x ↦ Real.sin (t * x) from
      funext fun x ↦ (hasSum_sin_real (t * x)).tsum_eq] at htot
    simp_rw [hrew, h_odd_int (-1) t, show (-1 : ℝ) * 0.25 = -0.25 by norm_num] at htot
    exact htot.unique ((hasSum_real_kummerM_local (m + 1 / 2) hb3
      (-0.25 * (Ω / m) * t ^ 2)).mul_left _)
  rw [h_char, h_cos, h_sin, nakagamiCharFun_def]
  push_cast; ring

/-- Continuity of `nakagamiCharFun m Ω` on `ℝ` for all parameters. -/
theorem continuous_nakagamiCharFun (m Ω : ℝ) : Continuous (nakagamiCharFun m Ω) := by
  have hb1 : ∀ n : ℕ, (1 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hb3 : ∀ n : ℕ, (3 / 2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hsum : Continuous fun t : ℝ ↦
      ((Real.kummerM m (1 / 2) (-0.25 * (Ω / m) * t ^ 2) : ℝ) : ℂ) +
        (Complex.I * (t : ℂ) * (Real.sqrt (Ω / m) : ℂ) *
          ((Real.Gamma (m + 1 / 2) / Real.Gamma m : ℝ) : ℂ)) *
          ((Real.kummerM (m + 1 / 2) (3 / 2) (-0.25 * (Ω / m) * t ^ 2) : ℝ) : ℂ) :=
    (Complex.continuous_ofReal.comp ((Real.continuous_kummerM m hb1).comp (by fun_prop))).add
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.I * (t : ℂ) * (Real.sqrt (Ω / m) : ℂ) *
        ((Real.Gamma (m + 1 / 2) / Real.Gamma m : ℝ) : ℂ)).mul
        (Complex.continuous_ofReal.comp ((Real.continuous_kummerM _ hb3).comp (by fun_prop))))
  simpa only [funext (nakagamiCharFun_def m Ω)] using hsum

/-- Uniform unit upper bound `‖nakagamiCharFun m Ω t‖ ≤ 1` for `m > 0, Ω > 0, t ∈ ℝ`. -/
theorem norm_nakagamiCharFun_le_one {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (t : ℝ) :
    ‖nakagamiCharFun m Ω t‖ ≤ 1 := by
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
  rw [← charFun_nakagamiMeasure_eq_kummerM hm hΩ t]
  exact norm_charFun_le_one t

private lemma integral_Ioi_nakagamiPDFReal {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    ∫ x in Ioi (0 : ℝ), TauCeti.Probability.nakagamiPDFReal m Ω x = 1 := by
  rw [← integral_indicator measurableSet_Ioi,
    show (Ioi (0 : ℝ)).indicator (TauCeti.Probability.nakagamiPDFReal m Ω) =
      TauCeti.Probability.nakagamiPDFReal m Ω by
      ext x; by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,
          TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx)]]
  exact TauCeti.Probability.integral_nakagamiPDFReal hm hΩ

private lemma integrableOn_nakagamiPDFReal {m Ω : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) :
    IntegrableOn (TauCeti.Probability.nakagamiPDFReal m Ω) (Ioi 0) :=
  ((lintegral_ofReal_ne_top_iff_integrable
    (TauCeti.Probability.measurable_nakagamiPDFReal m Ω).aestronglyMeasurable
    (ae_of_all _ (TauCeti.Probability.nakagamiPDFReal_nonneg m Ω))).mp (by
      simp_rw [← TauCeti.Probability.nakagamiPDF_eq_ofReal]
      rw [TauCeti.Probability.lintegral_nakagamiPDF_eq_one hm hΩ]
      exact ENNReal.one_ne_top)).integrableOn

private lemma integral_nakagamiMeasure_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m Ω : ℝ} (f : ℝ → E) :
    ∫ x : ℝ, f x ∂(TauCeti.Probability.nakagamiMeasure m Ω) =
      ∫ x : ℝ, TauCeti.Probability.nakagamiPDFReal m Ω x • f x := by
  rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity m Ω,
    integral_withDensity_eq_integral_toReal_smul (TauCeti.Probability.measurable_nakagamiPDF m Ω)
      (ae_of_all _ fun x ↦ by simp [TauCeti.Probability.nakagamiPDF_eq_ofReal])]
  exact integral_congr_ae (ae_of_all _ fun x ↦ by
    dsimp only; rw [TauCeti.Probability.toReal_nakagamiPDF])

/-- Characteristic function $\Psi_{X_n}(t)$ of a double Nakagami-$m$ random variable
$X_n = |h_n||g_n|$ defined globally for all $m_{h_n}, m_{g_n} > 0$ and all $t \in \mathbb{R}$ as
the Nakagami-conditioned integral
$\Psi_{X_n}(t) = \int_0^\infty f_{|h_n|}(x) \Psi_{|g_n|}(t x)\,\mathrm{d}x$ (Section III). -/
@[expose, nolint defsWithUnderscore]
noncomputable def doubleNakagamiCharFun (mH mG ΩH ΩG t : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ),
    ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) * nakagamiCharFun mG ΩG (t * x)

/-- Unfolding lemma for `doubleNakagamiCharFun`. -/
theorem doubleNakagamiCharFun_def (mH mG ΩH ΩG t : ℝ) :
    doubleNakagamiCharFun mH mG ΩH ΩG t =
      ∫ x in Ioi (0 : ℝ),
        ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) *
          nakagamiCharFun mG ΩG (t * x) :=
  rfl

/-- At $t = 0$, `doubleNakagamiCharFun mH mG ΩH ΩG 0 = 1` for $m_h > 0, \Omega_h > 0$. -/
@[simp]
theorem doubleNakagamiCharFun_zero {mH mG ΩH ΩG : ℝ} (hmH : 0 < mH) (hΩH : 0 < ΩH) :
    doubleNakagamiCharFun mH mG ΩH ΩG 0 = 1 := by
  have hreal : ∫ x in Ioi (0 : ℝ), ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) =
      ((∫ x in Ioi (0 : ℝ), TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) :=
    integral_ofReal
  rw [doubleNakagamiCharFun_def, show (fun x : ℝ ↦
      ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) * nakagamiCharFun mG ΩG (0 * x)) =
      fun x ↦ ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) by
      ext x; rw [zero_mul, nakagamiCharFun_zero, mul_one],
    hreal, integral_Ioi_nakagamiPDFReal hmH hΩH, Complex.ofReal_one]

/-- Uniform unit upper bound `‖doubleNakagamiCharFun mH mG ΩH ΩG t‖ ≤ 1`. -/
theorem norm_doubleNakagamiCharFun_le_one {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (t : ℝ) :
    ‖doubleNakagamiCharFun mH mG ΩH ΩG t‖ ≤ 1 := by
  rw [doubleNakagamiCharFun_def]
  refine (norm_integral_le_of_norm_le (integrableOn_nakagamiPDFReal hmH hΩH)
    (ae_of_all _ fun x ↦ ?_)).trans_eq (integral_Ioi_nakagamiPDFReal hmH hΩH)
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (TauCeti.Probability.nakagamiPDFReal_nonneg mH ΩH x)]
  exact mul_le_of_le_one_right (TauCeti.Probability.nakagamiPDFReal_nonneg mH ΩH x)
    (norm_nakagamiCharFun_le_one hmG hΩG (t * x))

/-- Continuity of `doubleNakagamiCharFun mH mG ΩH ΩG` on `ℝ` for $m_h > 0, \Omega_h > 0$. -/
theorem continuous_doubleNakagamiCharFun {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) :
    Continuous (doubleNakagamiCharFun mH mG ΩH ΩG) := by
  rw [show doubleNakagamiCharFun mH mG ΩH ΩG = fun t ↦ ∫ x in Ioi (0 : ℝ),
      ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) * nakagamiCharFun mG ΩG (t * x) from
    funext (doubleNakagamiCharFun_def mH mG ΩH ΩG)]
  refine continuous_of_dominated (fun t ↦ ((Complex.continuous_ofReal.measurable.comp
      (TauCeti.Probability.measurable_nakagamiPDFReal mH ΩH)).mul
      ((continuous_nakagamiCharFun mG ΩG).measurable.comp
        (continuous_const.mul continuous_id).measurable)).aestronglyMeasurable)
    (fun t ↦ ae_of_all _ fun x ↦ by
      rw [norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (TauCeti.Probability.nakagamiPDFReal_nonneg mH ΩH x)]
      exact mul_le_of_le_one_right (TauCeti.Probability.nakagamiPDFReal_nonneg mH ΩH x)
        (norm_nakagamiCharFun_le_one hmG hΩG (t * x)))
    (integrableOn_nakagamiPDFReal hmH hΩH)
    (ae_of_all _ fun x ↦ continuous_const.mul
      ((continuous_nakagamiCharFun mG ΩG).comp (continuous_id.mul continuous_const)))

/-- Exact identification of the characteristic function of a product $H G$ of independent
Nakagami-$m$ random variables with `doubleNakagamiCharFun mH mG ΩH ΩG t` for ALL
$m_h, m_g, \Omega_h, \Omega_g > 0$ and all $t \in \mathbb{R}$. -/
theorem charFun_map_mul_eq_doubleNakagamiCharFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {H G : Ω₀ → ℝ} {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG)
    (hH : HasLaw H (TauCeti.Probability.nakagamiMeasure mH ΩH) P)
    (hG : HasLaw G (TauCeti.Probability.nakagamiMeasure mG ΩG) P)
    (hindep : IndepFun H G P) (t : ℝ) :
    charFun (P.map (fun ω ↦ H ω * G ω)) t = doubleNakagamiCharFun mH mG ΩH ΩG t := by
  let μH := TauCeti.Probability.nakagamiMeasure mH ΩH
  let μG := TauCeti.Probability.nakagamiMeasure mG ΩG
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmH hΩH
  let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmG hΩG
  have hmHG : AEMeasurable (fun ω ↦ H ω * G ω) P := hH.aemeasurable.mul hG.aemeasurable
  have hlaw_pair := (ProbabilityTheory.indepFun_iff_hasLaw_prodMk_prod hH hG).mp hindep
  rw [charFun_apply_real, integral_map hmHG (by fun_prop)]
  have h_comp := hlaw_pair.integral_comp (f := fun p : ℝ × ℝ ↦
      Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I))
    (by fun_prop : Measurable _).aestronglyMeasurable
  change (∫ ω : Ω₀, Complex.exp ((t : ℂ) * ((H ω * G ω : ℝ) : ℂ) * Complex.I) ∂P) =
      ∫ p : ℝ × ℝ, Complex.exp ((t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I) ∂(μH.prod μG)
    at h_comp
  rw [h_comp, integral_prod _ (Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
    rw [show (t : ℂ) * ((p.1 * p.2 : ℝ) : ℂ) * Complex.I =
      ((t * (p.1 * p.2) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]))]
  have h_inner : ∀ x : ℝ,
      (∫ y : ℝ, Complex.exp ((t : ℂ) * ((x * y : ℝ) : ℂ) * Complex.I) ∂μG) =
        nakagamiCharFun mG ΩG (t * x) := fun x ↦ by
    rw [← charFun_nakagamiMeasure_eq_kummerM hmG hΩG (t * x), charFun_apply_real]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by push_cast; ring_nf)
  simp_rw [h_inner]
  rw [integral_nakagamiMeasure_eq, show (fun x : ℝ ↦
      TauCeti.Probability.nakagamiPDFReal mH ΩH x • nakagamiCharFun mG ΩG (t * x)) =
      (Ioi (0 : ℝ)).indicator (fun x ↦
        ((TauCeti.Probability.nakagamiPDFReal mH ΩH x : ℝ) : ℂ) * nakagamiCharFun mG ΩG (t * x)) by
      ext x; rw [Complex.real_smul]; by_cases hx : x ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx,
          TauCeti.Probability.nakagamiPDFReal_of_nonpos (not_lt.mp hx),
          Complex.ofReal_zero, zero_mul],
    integral_indicator measurableSet_Ioi, doubleNakagamiCharFun_def]

/-- Link symmetry `(mH, ΩH) ↔ (mG, ΩG)` for `doubleNakagamiCharFun` across all positive
parameters and all $t \in \mathbb{R}$. -/
theorem doubleNakagamiCharFun_symm {mH mG ΩH ΩG : ℝ}
    (hmH : 0 < mH) (hmG : 0 < mG) (hΩH : 0 < ΩH) (hΩG : 0 < ΩG) (t : ℝ) :
    doubleNakagamiCharFun mH mG ΩH ΩG t = doubleNakagamiCharFun mG mH ΩG ΩH t := by
  let μH := TauCeti.Probability.nakagamiMeasure mH ΩH
  let μG := TauCeti.Probability.nakagamiMeasure mG ΩG
  let hH_prob := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmH hΩH
  let hG_prob := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hmG hΩG
  let P : Measure (ℝ × ℝ) := μH.prod μG
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) μH P :=
    ⟨measurable_fst.aemeasurable,
      Measure.map_fst_prod.trans (by rw [hG_prob.measure_univ, one_smul])⟩
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ) μG P :=
    ⟨measurable_snd.aemeasurable,
      Measure.map_snd_prod.trans (by rw [hH_prob.measure_univ, one_smul])⟩
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd P :=
    ProbabilityTheory.indepFun_prod measurable_id measurable_id
  rw [← charFun_map_mul_eq_doubleNakagamiCharFun hmH hmG hΩH hΩG hfst hsnd hind t,
    show (fun p : ℝ × ℝ ↦ p.1 * p.2) = fun p : ℝ × ℝ ↦ p.2 * p.1 by ext p; exact mul_comm _ _,
    charFun_map_mul_eq_doubleNakagamiCharFun hmG hmH hΩG hΩH hsnd hfst hind.symm t]

/-- Joint characteristic function
$\Psi_{\gamma_C}(t) = \Psi_{|h_d|}(t)\prod_{n \in s} \Psi_{X_n}(t)$
of the OPS envelope $\sum_{n \in s} X_n + |h_d|$ for independent links (Section III). -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsJointCharFun {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (mHd ΩHd t : ℝ) : ℂ :=
  nakagamiCharFun mHd ΩHd t * ∏ n ∈ s, doubleNakagamiCharFun (mH n) (mG n) (ΩH n) (ΩG n) t

/-- Unfolding lemma for `opsJointCharFun`. -/
theorem opsJointCharFun_def {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (mHd ΩHd t : ℝ) :
    opsJointCharFun s mH mG ΩH ΩG mHd ΩHd t =
      nakagamiCharFun mHd ΩHd t * ∏ n ∈ s, doubleNakagamiCharFun (mH n) (mG n) (ΩH n) (ΩG n) t :=
  rfl

/-- Joint characteristic function $\Psi_{\gamma_C}(t) = \prod_{n \in s} \Psi_{X_n}(t)$ when the
direct link is absent (Section III). -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsJointCharFunNoDirect {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (t : ℝ) : ℂ :=
  ∏ n ∈ s, doubleNakagamiCharFun (mH n) (mG n) (ΩH n) (ΩG n) t

/-- Unfolding lemma for `opsJointCharFunNoDirect`. -/
theorem opsJointCharFun_noDirect_def {ι : Type*} (s : Finset ι)
    (mH mG ΩH ΩG : ι → ℝ) (t : ℝ) :
    opsJointCharFunNoDirect s mH mG ΩH ΩG t =
      ∏ n ∈ s, doubleNakagamiCharFun (mH n) (mG n) (ΩH n) (ΩG n) t :=
  rfl

/-- Exact characteristic function of the no-direct-link OPS amplitude $\sum_{n \in s} H_n G_n$
for independent double Nakagami-$m$ links (Section III). -/
theorem charFun_opsAmplitude_noDirect_eq_opsJointCharFun {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P) (t : ℝ) :
    charFun (P.map (fun ω ↦ ∑ n ∈ s, H n ω * G n ω)) t =
      opsJointCharFunNoDirect s mH mG ΩH ΩG t := by
  have hm_elem : ∀ n ∈ s, AEMeasurable (fun ω ↦ H n ω * G n ω) P :=
    fun n hn ↦ (hH n hn).aemeasurable.mul (hG n hn).aemeasurable
  have hcf := congrFun (iIndepFun.charFun_map_fun_finsetSum_eq_prod hm_elem
    (iIndepFun.precomp (f := fun n ω ↦ H n ω * G n ω) Subtype.val_injective hindep_elem)) t
  rw [hcf, Finset.prod_apply, opsJointCharFun_noDirect_def]
  exact Finset.prod_congr rfl fun n hn ↦ charFun_map_mul_eq_doubleNakagamiCharFun
    (hmH n hn) (hmG n hn) (hΩH n hn) (hΩG n hn) (hH n hn) (hG n hn) (hindepHG n hn) t

/-- Exact characteristic function of the OPS amplitude $\sum_{n \in s} H_n G_n + H_d$ with an
independent Nakagami-$m$ direct link (Section III). -/
theorem charFun_opsAmplitude_eq_opsJointCharFun {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ} {Hd : Ω₀ → ℝ} {mHd ΩHd : ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hmHd : 0 < mHd) (hΩHd : 0 < ΩHd)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hHd : HasLaw Hd (TauCeti.Probability.nakagamiMeasure mHd ΩHd) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P)
    (hindep_Hd : IndepFun (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) Hd P) (t : ℝ) :
    charFun (P.map (fun ω ↦ (∑ n ∈ s, H n ω * G n ω) + Hd ω)) t =
      opsJointCharFun s mH mG ΩH ΩG mHd ΩHd t := by
  have hm_sum : AEMeasurable (fun ω ↦ ∑ n ∈ s, H n ω * G n ω) P :=
    Finset.aemeasurable_fun_sum s fun n hn ↦ (hH n hn).aemeasurable.mul (hG n hn).aemeasurable
  have hcf := congrFun (hindep_Hd.charFun_map_fun_add_eq_mul hm_sum hHd.aemeasurable) t
  rw [hcf, Pi.mul_apply, opsJointCharFun_def,
    charFun_opsAmplitude_noDirect_eq_opsJointCharFun s hmH hmG hΩH hΩG hH hG hindepHG
      hindep_elem t,
    hHd.map_eq, charFun_nakagamiMeasure_eq_kummerM hmHd hΩHd t, opsJointCharFun_noDirect_def,
    mul_comm]

/-! ### Multinomial Moments of $\gamma_C$ and Quadratic $O(N^2)$ Scaling (Eq. (10)) -/

private lemma integrable_finset_sum_local {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (mem_insert_self a t)).add (ih fun i hi ↦ hf i (mem_insert_of_mem hi))

private lemma integral_finset_sum_local {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ i ∈ s, Integrable (f i) P) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂P = ∑ i ∈ s, ∫ ω, f i ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (mem_insert_self a t))
      (integrable_finset_sum_local t fun i hi ↦ hf i (mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (mem_insert_of_mem hi)]

private lemma iIndepFun_integrable_finset_prod {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : ι → Ω₀ → ℝ} (hY : iIndepFun Y P)
    (hm : ∀ i, AEMeasurable (Y i) P) (s : Finset ι) (hint : ∀ i ∈ s, Integrable (Y i) P) :
    Integrable (fun ω ↦ ∏ i ∈ s, Y i ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    simp_rw [Finset.prod_insert ha]
    have hind : IndepFun (Y a) (fun ω ↦ ∏ j ∈ t, Y j ω) P := by
      convert (hY.indepFun_finsetProd_of_notMem₀ hm ha).symm; simp [Finset.prod_apply]
    exact hind.integrable_mul (hint a (mem_insert_self a t))
      (ih fun i hi ↦ hint i (mem_insert_of_mem hi))

/-- Multinomial $k$-th moment $\mu_{\gamma_C}(k)$ of the OPS end-to-end SNR
$\gamma_C = \rho\left(\sum_{n \in s} X_n\right)^2$ in terms of the individual moments
$\mu_{X_n}(r) = \mathbb{E}[X_n^r]$ (Section III, Eq. (10)):
$\mu_{\gamma_C}(k) = \rho^k \sum_{\alpha \in \mathrm{piAntidiag}(s, 2k)}
\binom{2k}{\alpha} \prod_{n \in s} \mu_{X_n}(\alpha(n))$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsMultinomialMoment {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ρ : ℝ) (μX : ι → ℕ → ℝ) (k : ℕ) : ℝ :=
  ρ ^ k * ∑ α ∈ piAntidiag s (2 * k), (Nat.multinomial s α : ℝ) * ∏ n ∈ s, μX n (α n)

/-- Unfolding lemma for `opsMultinomialMoment`. -/
theorem opsMultinomialMoment_def {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (ρ : ℝ) (μX : ι → ℕ → ℝ) (k : ℕ) :
    opsMultinomialMoment s ρ μX k =
      ρ ^ k * ∑ α ∈ piAntidiag s (2 * k), (Nat.multinomial s α : ℝ) * ∏ n ∈ s, μX n (α n) :=
  rfl

/-- Exact $k$-th moment of the no-direct-link OPS end-to-end SNR
$\gamma_C = \rho\left(\sum_{n \in s} H_n G_n\right)^2$ for independent double-Nakagami links,
proving Eq. (10) via the multinomial theorem (`Finset.sum_pow_eq_sum_piAntidiag`). -/
theorem integral_pow_opsSNR_noDirect_eq_multinomial {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    [DecidableEq ι] {P : Measure Ω₀} [IsProbabilityMeasure P] (s : Finset ι) (ρ : ℝ)
    {H G : ι → Ω₀ → ℝ} {mH mG ΩH ΩG : ι → ℝ}
    (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hH : ∀ n ∈ s, HasLaw (H n) (TauCeti.Probability.nakagamiMeasure (mH n) (ΩH n)) P)
    (hG : ∀ n ∈ s, HasLaw (G n) (TauCeti.Probability.nakagamiMeasure (mG n) (ΩG n)) P)
    (hindepHG : ∀ n ∈ s, IndepFun (H n) (G n) P)
    (hindep_elem : iIndepFun (fun n ω ↦ H n ω * G n ω) P) (k : ℕ) :
    ∫ ω, (opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) ^ k ∂P =
      opsMultinomialMoment s ρ
        (fun n r ↦ doubleNakagamiMoment (mH n) (mG n) (ΩH n) (ΩG n) r) k := by
  simp_rw [show ∀ ω, (opsSNR s ρ (fun n ↦ H n ω) (fun n ↦ G n ω) 0) ^ k =
      ρ ^ k * ∑ α ∈ piAntidiag s (2 * k),
        (Nat.multinomial s α : ℝ) * ∏ n ∈ s, (H n ω * G n ω) ^ (α n) from
    fun ω ↦ by rw [opsSNR_def, add_zero, mul_pow, ← pow_mul, Finset.sum_pow_eq_sum_piAntidiag]]
  rw [integral_const_mul, opsMultinomialMoment_def]; congr 1
  have h_pow_int : ∀ (α : ι → ℕ), ∀ n ∈ s, Integrable (fun ω ↦ (H n ω * G n ω) ^ (α n)) P :=
    fun α n hn ↦ by
      have hm : Measurable fun x : ℝ ↦ x ^ (α n) := measurable_id.pow_const (α n)
      refine ((hindepHG n hn).comp hm hm |>.integrable_mul
        ((integrable_map_measure hm.aestronglyMeasurable (hH n hn).aemeasurable).mp (by
          rw [(hH n hn).map_eq]
          exact TauCeti.Probability.integrable_pow_nakagamiMeasure (mH n) (ΩH n) (α n)))
        ((integrable_map_measure hm.aestronglyMeasurable (hG n hn).aemeasurable).mp (by
          rw [(hG n hn).map_eq]
          exact TauCeti.Probability.integrable_pow_nakagamiMeasure (mG n) (ΩG n) (α n)))).congr
        (ae_of_all _ fun ω ↦ by simp [mul_pow])
  have hindep_sub : ∀ α : ι → ℕ,
      iIndepFun (fun (n : s) (ω : Ω₀) ↦ (H n.1 ω * G n.1 ω) ^ (α n.1)) P := fun α ↦
    (hindep_elem.comp (fun n x ↦ x ^ (α n)) (fun n ↦ measurable_id.pow_const (α n))).precomp
      Subtype.val_injective
  have h_prod_attach : ∀ (α : ι → ℕ) (ω : Ω₀),
      (∏ n ∈ s, (H n ω * G n ω) ^ (α n)) = ∏ n : s, (H n.1 ω * G n.1 ω) ^ (α n.1) :=
    fun α ω ↦ (Finset.prod_attach s (fun n ↦ (H n ω * G n ω) ^ (α n))).symm
  rw [integral_finset_sum_local _ fun α _ ↦ Integrable.const_mul (by
    simp_rw [h_prod_attach]
    exact iIndepFun_integrable_finset_prod (hindep_sub α)
      (fun n ↦ (h_pow_int α n.1 n.2).aemeasurable) Finset.univ
      (fun n _ ↦ h_pow_int α n.1 n.2)) _]
  refine Finset.sum_congr rfl fun α _ ↦ ?_; simp_rw [integral_const_mul, h_prod_attach]; congr 1
  rw [(hindep_sub α).integral_fun_prod_eq_prod_integral fun n ↦ (h_pow_int α n.1 n.2).1,
    ← Finset.prod_attach s (fun n ↦ doubleNakagamiMoment (mH n) (mG n) (ΩH n) (ΩG n) (α n))]
  exact Finset.prod_congr rfl fun n _ ↦ integral_pow_mul_of_hasLaw_nakagamiMeasure
    (hmH n.1 n.2) (hmG n.1 n.2) (hΩH n.1 n.2) (hΩG n.1 n.2) (α n.1)
    (hH n.1 n.2) (hG n.1 n.2) (hindepHG n.1 n.2)

/-- Quadratic $O(N^2)$ scaling of the first moment ($k = 1$) of the OPS end-to-end SNR
$\gamma_C = \rho\left(\sum_{n \in s} X_n\right)^2$ for $N = |s|$ i.i.d. elements with
$\mathbb{E}[X_n] = \mu_1$ and $\mathbb{E}[X_n^2] = \mu_2$:
$\mathbb{E}[\gamma_C] = N \rho (N \mu_1^2 + (\mu_2 - \mu_1^2))$ (Section III). -/
theorem opsMean_noDirect_iid_eq_quadratic {Ω₀ ι : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} (s : Finset ι) (ρ μ₁ μ₂ : ℝ) {X : ι → Ω₀ → ℝ}
    (hint1 : ∀ n ∈ s, Integrable (X n) P) (hint2 : ∀ n ∈ s, Integrable (fun ω ↦ X n ω ^ 2) P)
    (hmean : ∀ n ∈ s, ∫ ω, X n ω ∂P = μ₁) (hsec : ∀ n ∈ s, ∫ ω, X n ω ^ 2 ∂P = μ₂)
    (hindep : iIndepFun X P) :
    ∫ ω, ρ * (∑ n ∈ s, X n ω) ^ 2 ∂P =
      (s.card : ℝ) * ρ * ((s.card : ℝ) * μ₁ ^ 2 + (μ₂ - μ₁ ^ 2)) := by
  classical
  have hsq_expand : ∀ ω, (∑ n ∈ s, X n ω) ^ 2 =
      (∑ n ∈ s, X n ω ^ 2) + ∑ n ∈ s, ∑ m ∈ s.erase n, X n ω * X m ω := fun ω ↦ by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n hn ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase s _ hn, sq]
  simp_rw [hsq_expand]
  have hmul_int : ∀ n ∈ s, ∀ m ∈ s.erase n, Integrable (fun ω ↦ X n ω * X m ω) P :=
    fun n hn m hm ↦ (hindep.indepFun (Finset.ne_of_mem_erase hm).symm).integrable_mul
      (hint1 n hn) (hint1 m (Finset.mem_of_mem_erase hm))
  rw [integral_const_mul, integral_add (integrable_finset_sum_local s hint2)
      (integrable_finset_sum_local s fun n hn ↦ integrable_finset_sum_local _ (hmul_int n hn)),
    integral_finset_sum_local s hint2,
    integral_finset_sum_local s fun n hn ↦ integrable_finset_sum_local _ (hmul_int n hn),
    show ∑ n ∈ s, ∫ ω, X n ω ^ 2 ∂P = (s.card : ℝ) * μ₂ by
      rw [Finset.sum_congr rfl fun n hn ↦ hsec n hn, Finset.sum_const, nsmul_eq_mul],
    show ∑ n ∈ s, ∫ ω, ∑ m ∈ s.erase n, X n ω * X m ω ∂P =
        (s.card : ℝ) * ((s.card : ℝ) - 1) * μ₁ ^ 2 by
      rw [Finset.sum_congr rfl fun n hn ↦ by
        rw [integral_finset_sum_local (s.erase n) (hmul_int n hn),
          Finset.sum_congr rfl fun m hm ↦ by
            rw [(hindep.indepFun (Finset.ne_of_mem_erase hm).symm).integral_fun_mul_eq_mul_integral
              (hint1 n hn).1 (hint1 m (Finset.mem_of_mem_erase hm)).1,
              hmean n hn, hmean m (Finset.mem_of_mem_erase hm), ← sq],
          Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hn,
          Nat.cast_sub (Finset.card_pos.mpr ⟨n, hn⟩), Nat.cast_one],
        Finset.sum_const, nsmul_eq_mul]; ring]
  ring

end

end Papers.arxiv_2309_11893
