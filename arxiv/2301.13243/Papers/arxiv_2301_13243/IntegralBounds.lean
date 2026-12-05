module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mojtaba Ahmadi Almasi, Hamid Jafarkhani,
   "Reconfigurable Intelligent Surface-Aided NOMA with Limited Feedback", arXiv:2301.13243 (v1),
   https://arxiv.org/abs/2301.13243. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import Papers.arxiv_2301_13243.ChannelModel
public import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Incomplete Gamma, Exponential-Integral, and Tail Moment SNR Bounds

This module formalizes the analytical integration lemmas, incomplete-gamma tail bounds,
exponential-integral identities, master lower- and upper-tail moment bounds for
`risMaxGainPDF`, and analytical rate-loss constants in Section IV.B–C and Appendices A–C of
Almasi and Jafarkhani (`arXiv:2301.13243v1`). Conditional-on-$\eta$ double-integral bounds and
Beta-distribution moments are provided in `Papers.arxiv_2301_13243.RegionDoubleIntegrals`.

## Main declarations

* `Papers.arxiv_2301_13243.integral_Ioc_exp_pdf`,
  `Papers.arxiv_2301_13243.integral_Ioi_exp_pdf`,
  `Papers.arxiv_2301_13243.integral_Ioi_mul_exp_pdf`,
  `Papers.arxiv_2301_13243.integral_Ioi_inv_mul_exp_pdf`: direct Rayleigh channel gain integrals
  using `Real.expIntegralE1` (`PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic`).
* `Papers.arxiv_2301_13243.lowerIncompleteGamma_le_factorial_mul`,
  `Papers.arxiv_2301_13243.integral_Ioi_rpow_mul_exp_neg_natCast`: lower incomplete gamma bound
  and upper-tail Erlang expansion.
* `Papers.arxiv_2301_13243.integrableOn_Ioc_zpow_mul_risMaxGainPDF`,
  `Papers.arxiv_2301_13243.integral_Ioc_zpow_mul_risMaxGainPDF_le`,
  `Papers.arxiv_2301_13243.integrableOn_Ioi_pow_mul_risMaxGainPDF`,
  `Papers.arxiv_2301_13243.integral_Ioi_pow_mul_risMaxGainPDF_le`: lower and upper tail moment
  bounds for $f_{H_2}(H_2)$.
* `Papers.arxiv_2301_13243.constC5'`–`constC12Paper` and
  `Papers.arxiv_2301_13243.constC12Paper_eq_mul_constC12Repaired`: analytical rate-loss
  constants.

## Source correspondence

* `main.tex` (Section IV.B–C, lines 265–291; Appendices A–C,
  lines 361–455): constants $C_5'$–$C_{12}$, and `\label{eq_I2upper}`.

## Formalization Notes

1. In Lemma 2 and Appendix C of `arXiv:2301.13243v1`, evaluating
   $L_1 \int_{D/\eta}^\infty f_{H_2}(H_2)\,dH_2$ yields `constC12Repaired` rather than
   `constC12Paper` (differing by $\frac{3 N C_2}{4}$, strictly smaller when $3 N C_2 < 4$), and
   each upper-tail incomplete gamma integral retains the full polynomial $\sum_{k=0}^m u_0^k / k!$.
2. In Lemma 1 and Appendix A of `arXiv:2301.13243v1`, integrating $\delta \frac{H_2}{H_1} f_{H_1}$
   over $(\delta, D]$ yields $\frac{1}{L_1} \mathrm{E}_1(\delta / L_1)$, giving
   $\frac{C_5}{L_1} \delta \sqrt{(2^B - 1)\delta}\,\mathrm{E}_1(\delta / L_1)$.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_13243

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

/-! ### Exponential Integral and Direct-Channel Integrals -/

private lemma scale_Ioi_image {a L1 : ℝ} (hL1 : 0 < L1) :
    (fun t : ℝ ↦ L1 * t) '' Set.Ioi (a / L1) = Set.Ioi a := by
  ext h; simp only [mem_image, mem_Ioi]
  exact ⟨by rintro ⟨t, ht, rfl⟩; exact (div_lt_iff₀' hL1).1 ht,
    fun hh ↦ ⟨h / L1, (div_lt_div_iff_of_pos_right hL1).2 hh, mul_div_cancel₀ h hL1.ne'⟩⟩

private lemma scale_Ioi_deriv (L1 : ℝ) (s : Set ℝ) :
    ∀ t ∈ s, HasDerivWithinAt (fun t : ℝ ↦ L1 * t) L1 s t :=
  fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul L1).hasDerivWithinAt

/-- Integrability of $h \mapsto \frac{1}{h} \cdot \frac{1}{L_1} e^{-h/L_1}$ on $(a, \infty)$. -/
theorem integrableOn_inv_mul_exp_pdf {a L1 : ℝ} (ha : 0 < a) (hL1 : 0 < L1) :
    IntegrableOn (fun h : ℝ ↦ (1 / h) * ((1 / L1) * Real.exp (-h / L1))) (Set.Ioi a) := by
  rw [← scale_Ioi_image hL1, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi (scale_Ioi_deriv L1 _) (fun _ _ _ _ h ↦ mul_left_cancel₀ hL1.ne' h)]
  refine IntegrableOn.congr_fun
    ((Real.integrableOn_exp_neg_div_Ioi (div_pos ha hL1)).const_mul (1 / L1))
    (fun t (ht : a / L1 < t) ↦ ?_) measurableSet_Ioi
  have ht_pos : 0 < t := (div_pos ha hL1).trans ht
  rw [abs_of_pos hL1, smul_eq_mul, show -(L1 * t) / L1 = -t by field_simp [hL1.ne']]
  field_simp [hL1.ne', ht_pos.ne']

/-- Exponential-integral identity
$\int_a^\infty \frac{1}{h} \cdot \frac{1}{L_1} e^{-h/L_1}\,dh =
\frac{1}{L_1} \mathrm{E}_1(a / L_1)$. -/
theorem integral_Ioi_inv_mul_exp_pdf {a L1 : ℝ} (ha : 0 < a) (hL1 : 0 < L1) :
    ∫ h in Set.Ioi a, (1 / h) * ((1 / L1) * Real.exp (-h / L1)) =
      (1 / L1) * Real.expIntegralE1 (a / L1) := by
  rw [← scale_Ioi_image hL1, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (scale_Ioi_deriv L1 _) (fun _ _ _ _ h ↦ mul_left_cancel₀ hL1.ne' h),
    Real.expIntegralE1_apply, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : a / L1 < t) ↦ ?_
  have ht_pos : 0 < t := (div_pos ha hL1).trans ht
  rw [abs_of_pos hL1, smul_eq_mul, show -(L1 * t) / L1 = -t by field_simp [hL1.ne']]
  field_simp [hL1.ne', ht_pos.ne']

/-- Integrability of the direct-channel exponential PDF on any bounded interval $(a, b]$. -/
theorem integrableOn_exp_pdf_Ioc (L1 a b : ℝ) :
    IntegrableOn (fun h : ℝ ↦ (1 / L1) * Real.exp (-h / L1)) (Set.Ioc a b) :=
  (by fun_prop : Continuous fun h : ℝ ↦ (1 / L1) * Real.exp (-h / L1)).integrableOn_Ioc

/-- Integrability of the direct-channel exponential PDF on $(a, \infty)$ for $L_1 > 0$. -/
theorem integrableOn_exp_pdf_Ioi {L1 : ℝ} (hL1 : 0 < L1) (a : ℝ) :
    IntegrableOn (fun h : ℝ ↦ (1 / L1) * Real.exp (-h / L1)) (Set.Ioi a) :=
  IntegrableOn.congr_fun ((integrableOn_exp_mul_Ioi (a := -1 / L1)
    (div_neg_of_neg_of_pos (by norm_num) hL1) a).const_mul (1 / L1))
    (fun _ _ ↦ by ring_nf) measurableSet_Ioi

private lemma hasDerivAt_neg_exp_div {L1 : ℝ} (hL1 : 0 < L1) (h : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -Real.exp (-x / L1)) ((1 / L1) * Real.exp (-h / L1)) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -x / L1) (-1 / L1) h := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id h).neg.div_const L1)
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / L1)) (Real.exp (-h / L1) * (-1 / L1)) h := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-h / L1)).comp h h1
  convert h2.neg using 1; field_simp [hL1.ne']

/-- Closed-form integral $\int_a^b \frac{1}{L_1} e^{-h/L_1}\,dh = e^{-a/L_1} - e^{-b/L_1}$. -/
theorem integral_Ioc_exp_pdf {L1 a b : ℝ} (hL1 : 0 < L1) (_ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ h in Set.Ioc a b, (1 / L1) * Real.exp (-h / L1) =
      Real.exp (-a / L1) - Real.exp (-b / L1) := by
  rw [← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun h _ ↦ hasDerivAt_neg_exp_div hL1 h)
      (by fun_prop : ContinuousOn (fun h : ℝ ↦ (1 / L1) * Real.exp (-h / L1))
        (Set.uIcc a b)).intervalIntegrable]
  ring

/-- Linear upper bound $\int_a^b \frac{1}{L_1} e^{-h/L_1}\,dh \le \frac{b - a}{L_1}$. -/
theorem integral_Ioc_exp_pdf_le_div {L1 a b : ℝ} (hL1 : 0 < L1) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ h in Set.Ioc a b, (1 / L1) * Real.exp (-h / L1) ≤ (b - a) / L1 := by
  rw [integral_Ioc_exp_pdf hL1 ha hab,
    show Real.exp (-a / L1) - Real.exp (-b / L1) =
      Real.exp (-a / L1) * (1 - Real.exp (-(b - a) / L1)) by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring]
  have hexp_a : Real.exp (-a / L1) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha) hL1.le)
  have h1 : 1 - Real.exp (-(b - a) / L1) ≤ (b - a) / L1 := by
    linarith [Real.add_one_le_exp (-(b - a) / L1),
      show -(b - a) / L1 + 1 = 1 - (b - a) / L1 by ring]
  have hexp_ba : Real.exp (-(b - a) / L1) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hL1.le)
  simpa using mul_le_mul hexp_a h1 (sub_nonneg.2 hexp_ba) zero_le_one

/-- Unit upper bound $\int_a^b \frac{1}{L_1} e^{-h/L_1}\,dh \le 1$. -/
theorem integral_Ioc_exp_pdf_le_one {L1 a b : ℝ} (hL1 : 0 < L1) (ha : 0 ≤ a) (hab : a ≤ b) :
    ∫ h in Set.Ioc a b, (1 / L1) * Real.exp (-h / L1) ≤ 1 := by
  rw [integral_Ioc_exp_pdf hL1 ha hab]
  have hexp_a : Real.exp (-a / L1) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha) hL1.le)
  linarith [Real.exp_nonneg (-b / L1)]

/-- Tail probability $\int_a^\infty \frac{1}{L_1} e^{-h/L_1}\,dh = e^{-a/L_1}$. -/
theorem integral_Ioi_exp_pdf {L1 a : ℝ} (hL1 : 0 < L1) (_ha : 0 ≤ a) :
    ∫ h in Set.Ioi a, (1 / L1) * Real.exp (-h / L1) = Real.exp (-a / L1) := by
  have htend : Tendsto (fun x : ℝ ↦ -Real.exp (-x / L1)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp
      (tendsto_id.atTop_div_const hL1)).congr fun x ↦ by simp [neg_div])).neg
  rw [integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun h _ ↦ hasDerivAt_neg_exp_div hL1 h) (integrableOn_exp_pdf_Ioi hL1 a) htend]
  ring

private lemma hasDerivAt_neg_add_mul_exp_div {L1 : ℝ} (hL1 : 0 < L1) (h : ℝ) :
    HasDerivAt (fun x : ℝ ↦ -(x + L1) * Real.exp (-x / L1))
      (h * ((1 / L1) * Real.exp (-h / L1))) h := by
  have h1 : HasDerivAt (fun x : ℝ ↦ -(x + L1)) (-1) h :=
    (by simpa using (hasDerivAt_id h).neg.sub_const L1 :
      HasDerivAt (fun x : ℝ ↦ -x - L1) (-1) h).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by ring)
  have h2 : HasDerivAt (fun x : ℝ ↦ -x / L1) (-1 / L1) h := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id h).neg.div_const L1)
  have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x / L1)) (Real.exp (-h / L1) * (-1 / L1)) h := by
    simpa [Function.comp_def] using (Real.hasDerivAt_exp (-h / L1)).comp h h2
  convert h1.mul h3 using 1; field_simp [hL1.ne']; ring

private lemma tendsto_neg_add_mul_exp_div {L1 : ℝ} (hL1 : 0 < L1) :
    Tendsto (fun x : ℝ ↦ -(x + L1) * Real.exp (-x / L1)) atTop (𝓝 0) := by
  have hdiv : Tendsto (fun x : ℝ ↦ x / L1) atTop atTop := tendsto_id.atTop_div_const hL1
  have hpow : Tendsto (fun x : ℝ ↦ (x / L1) * Real.exp (-(x / L1))) atTop (𝓝 0) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hdiv).congr fun x ↦ by simp
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-x / L1)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_neg_atTop_atBot.comp hdiv).congr fun x ↦ by simp [neg_div])
  have hlin := (hpow.const_mul (-L1)).sub (hexp.const_mul L1)
  simp only [mul_zero, sub_self] at hlin
  refine hlin.congr fun x ↦ ?_
  rw [show -(x / L1) = -x / L1 by ring]; field_simp [hL1.ne']; ring

/-- Integrability of $h \mapsto h \cdot \frac{1}{L_1} e^{-h/L_1}$ on $(a, \infty)$. -/
theorem integrableOn_Ioi_mul_exp_pdf {L1 a : ℝ} (hL1 : 0 < L1) (ha : 0 ≤ a) :
    IntegrableOn (fun h : ℝ ↦ h * ((1 / L1) * Real.exp (-h / L1))) (Set.Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonneg' (fun h _ ↦ hasDerivAt_neg_add_mul_exp_div hL1 h)
    (fun h (hh : a < h) ↦ ?_) (tendsto_neg_add_mul_exp_div hL1)
  have hh_pos : 0 < h := ha.trans_lt hh; positivity

/-- First-moment tail integral
$\int_a^\infty h \cdot \frac{1}{L_1} e^{-h/L_1}\,dh = (a + L_1) e^{-a/L_1}$. -/
theorem integral_Ioi_mul_exp_pdf {L1 a : ℝ} (hL1 : 0 < L1) (ha : 0 ≤ a) :
    ∫ h in Set.Ioi a, h * ((1 / L1) * Real.exp (-h / L1)) = (a + L1) * Real.exp (-a / L1) := by
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' (fun h _ ↦ hasDerivAt_neg_add_mul_exp_div hL1 h)
    (integrableOn_Ioi_mul_exp_pdf hL1 ha) (tendsto_neg_add_mul_exp_div hL1)]
  ring

/-- Upper bound $\int_a^\infty h \cdot \frac{1}{L_1} e^{-h/L_1}\,dh \le a + L_1$. -/
theorem integral_Ioi_mul_exp_pdf_le {L1 a : ℝ} (hL1 : 0 < L1) (ha : 0 ≤ a) :
    ∫ h in Set.Ioi a, h * ((1 / L1) * Real.exp (-h / L1)) ≤ a + L1 := by
  rw [integral_Ioi_mul_exp_pdf hL1 ha]
  have hexp : Real.exp (-a / L1) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 ha) hL1.le)
  simpa using mul_le_mul_of_nonneg_left hexp (by positivity : 0 ≤ a + L1)

/-! ### Incomplete Gamma Bounds and Upper-Tail Erlang Expansion -/

/-- Linear upper bound $\gamma(n, x) \le (n - 1)! \, x$ for integer shape $n \ge 1$ and
$x \ge 0$. -/
theorem lowerIncompleteGamma_le_factorial_mul {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    TauCeti.lowerIncompleteGamma n x ≤ ((n - 1).factorial : ℝ) * x := by
  rw [TauCeti.lowerIncompleteGamma_eq_integral hx]
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  refine (intervalIntegral.integral_mono_on hx
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := (n : ℝ) - 1) (by linarith) 0 x)
    (intervalIntegrable_const (c := ((n - 1).factorial : ℝ))) fun t ht ↦ ?_).trans_eq
    (by simp [mul_comm])
  rw [show ((n : ℝ) - 1) = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hn, Nat.cast_one],
    Real.rpow_natCast]
  have hsum : t ^ (n - 1) / ((n - 1).factorial : ℝ) ≤ Real.exp t :=
    (Finset.single_le_sum (f := fun i : ℕ ↦ t ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg ht.1 i) (Nat.cast_nonneg _))
      (Finset.mem_range.2 (Nat.sub_lt (by omega) zero_lt_one))).trans
      (Real.sum_le_exp_of_nonneg ht.1 n)
  have hpow_le : t ^ (n - 1) ≤ ((n - 1).factorial : ℝ) * Real.exp t := by
    rwa [div_le_iff₀' (by positivity)] at hsum
  calc t ^ (n - 1) * Real.exp (-t)
      ≤ (((n - 1).factorial : ℝ) * Real.exp t) * Real.exp (-t) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = ((n - 1).factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

/-- Integrability of $t \mapsto t^{n - 1} e^{-t}$ on $(x, \infty)$ for $n \ge 1$ and $x \ge 0$. -/
theorem integrableOn_Ioi_rpow_mul_exp_neg_natCast {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    IntegrableOn (fun t : ℝ ↦ t ^ ((n : ℝ) - 1) * Real.exp (-t)) (Set.Ioi x) :=
  ((Real.GammaIntegral_convergent (by positivity : (0 : ℝ) < (n : ℝ))).congr_fun
    (fun _ _ ↦ mul_comm _ _) measurableSet_Ioi).mono_set (Set.Ioi_subset_Ioi hx)

/-- Erlang polynomial expansion of the upper incomplete gamma integral
$\int_x^\infty t^{n - 1} e^{-t}\,dt = (n - 1)! \, e^{-x} \sum_{k=0}^{n-1} \frac{x^k}{k!}$. -/
theorem integral_Ioi_rpow_mul_exp_neg_natCast {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t ^ ((n : ℝ) - 1) * Real.exp (-t) =
      ((n - 1).factorial : ℝ) * Real.exp (-x) *
        ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hint0 := integrableOn_Ioi_rpow_mul_exp_neg_natCast hn (le_refl 0)
  have hGn : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial (n - 1), ← Nat.cast_add_one, Nat.sub_add_cancel hn]
  have hGamma : ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-t) =
      ((n - 1).factorial : ℝ) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (fun _ _ ↦ mul_comm _ _),
      ← Real.Gamma_eq_integral hpos, hGn]
  have hunion : (∫ t in Set.Ioc 0 x, t ^ ((n : ℝ) - 1) * Real.exp (-t)) +
      (∫ t in Set.Ioi x, t ^ ((n : ℝ) - 1) * Real.exp (-t)) =
      ∫ t in Set.Ioi (0 : ℝ), t ^ ((n : ℝ) - 1) * Real.exp (-t) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint0.mono_set Set.Ioc_subset_Ioi_self) (hint0.mono_set (Set.Ioi_subset_Ioi hx)),
      Set.Ioc_union_Ioi_eq_Ioi hx]
  have hlow : ∫ t in Set.Ioc 0 x, t ^ ((n : ℝ) - 1) * Real.exp (-t) =
      ((n - 1).factorial : ℝ) *
        (1 - Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ)) := by
    rw [← intervalIntegral.integral_of_le hx, ← TauCeti.lowerIncompleteGamma_eq_integral hx]
    have hreg := TauCeti.regularizedGamma_natCast (by omega : n ≠ 0) hx
    rw [TauCeti.regularizedGamma_eq_div, hGn, div_eq_iff (by positivity)] at hreg
    linarith [mul_comm (1 - Real.exp (-x) * ∑ k ∈ Finset.range n, x ^ k / (k.factorial : ℝ))
      (((n - 1).factorial : ℝ))]
  linarith

/-! ### Master Moment Bounds for the RIS Maximum Gain PDF -/

/-- Measurability of the RIS maximum channel gain PDF `risMaxGainPDF N L2 Lg`. -/
theorem measurable_risMaxGainPDF (N : ℕ) (L2 Lg : ℝ) : Measurable (risMaxGainPDF N L2 Lg) := by
  rw [funext (risMaxGainPDF_def N L2 Lg)]
  exact Measurable.ite measurableSet_Ioi
    (((measurable_doubleRayleighSumPDF N L2 Lg).comp Real.continuous_sqrt.measurable).div
      (by fun_prop))
    measurable_const

private noncomputable def risChangeVar (L2 Lg u : ℝ) : ℝ :=
  (risScaleC2 L2 Lg ^ 2 / 4) * u ^ 2

private lemma risChangeVar_deriv (L2 Lg u : ℝ) :
    HasDerivAt (risChangeVar L2 Lg) ((risScaleC2 L2 Lg ^ 2 / 2) * u) u := by
  unfold risChangeVar
  convert ((hasDerivAt_pow 2 u).const_mul (risScaleC2 L2 Lg ^ 2 / 4)) using 1
  simp only [Nat.reduceSub, pow_one]; ring

private lemma risChangeVar_injOn {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    InjOn (risChangeVar L2 Lg) (Set.Ioi 0) := by
  have hC2 := risScaleC2_pos hL2 hLg
  intro u (hu : 0 < u) v (hv : 0 < v) huv
  unfold risChangeVar at huv
  exact (sq_eq_sq₀ hu.le hv.le).1 (mul_left_cancel₀ (by positivity) huv)

private lemma risChangeVar_image_Ioc {L2 Lg A : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hA : 0 < A) :
    risChangeVar L2 Lg '' Set.Ioc 0 (2 * Real.sqrt A / risScaleC2 L2 Lg) = Set.Ioc 0 A := by
  have hC2 := risScaleC2_pos hL2 hLg
  ext h; simp only [mem_image, mem_Ioc, risChangeVar]
  refine ⟨?_, fun ⟨hh0, hhA⟩ ↦ ⟨2 * Real.sqrt h / risScaleC2 L2 Lg,
    ⟨by positivity, div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hhA) (by norm_num)) hC2.le⟩,
    by rw [div_pow, mul_pow, Real.sq_sqrt hh0.le]; field_simp [hC2.ne']; ring⟩⟩
  rintro ⟨u, ⟨hu0, huA⟩, rfl⟩
  refine ⟨by positivity, (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu0.le huA 2)
    (by positivity)).trans_eq
    (by rw [div_pow, mul_pow, Real.sq_sqrt hA.le]; field_simp [hC2.ne']; ring)⟩

private lemma risChangeVar_image_Ioi {L2 Lg B0 : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hB0 : 0 < B0) :
    risChangeVar L2 Lg '' Set.Ioi (2 * Real.sqrt B0 / risScaleC2 L2 Lg) = Set.Ioi B0 := by
  have hC2 := risScaleC2_pos hL2 hLg
  ext h; simp only [mem_image, mem_Ioi, risChangeVar]
  refine ⟨?_, fun hhB ↦ ⟨2 * Real.sqrt h / risScaleC2 L2 Lg,
    div_lt_div_of_pos_right
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hB0.le hhB) (by norm_num)) hC2,
    by rw [div_pow, mul_pow, Real.sq_sqrt (hB0.trans hhB).le]; field_simp [hC2.ne']; ring⟩⟩
  rintro ⟨u, huB, rfl⟩
  exact (by rw [div_pow, mul_pow, Real.sq_sqrt hB0.le]; field_simp [hC2.ne']; ring :
    B0 = risScaleC2 L2 Lg ^ 2 / 4 * (2 * Real.sqrt B0 / risScaleC2 L2 Lg) ^ 2).trans_lt
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ huB (by positivity) (by norm_num)) (by positivity))

private lemma risChangeVar_integrand_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg u : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hu : 0 < u)
    {p : ℤ} (hp : 2 ≤ 3 * (N : ℤ) + 4 * p) :
    let m : ℕ := ((3 * (N : ℤ) + 4 * p - 2) / 2).toNat
    |(risScaleC2 L2 Lg ^ 2 / 2) * u| *
        (risChangeVar L2 Lg u ^ p * risMaxGainPDF N L2 Lg (risChangeVar L2 Lg u))
      ≤ (risConstC1 N * risScaleC2 L2 Lg ^ (2 * p) / (2 : ℝ) ^ (m + 1)) *
          (u ^ m * Real.exp (-u)) := by
  intro m
  have hC1 := risConstC1_pos (by omega : 1 ≤ N); have hC2 := risScaleC2_pos hL2 hLg
  have hvar_pos : 0 < risChangeVar L2 Lg u := by unfold risChangeVar; positivity
  have hsqrt_var : Real.sqrt (risChangeVar L2 Lg u) = (risScaleC2 L2 Lg / 2) * u := by
    unfold risChangeVar
    rw [show risScaleC2 L2 Lg ^ 2 / 4 * u ^ 2 = ((risScaleC2 L2 Lg / 2) * u) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hb := risMaxGainPDF_le_bound (by omega : 1 ≤ N) hL2 hLg hvar_pos
  obtain ⟨M, rfl⟩ := hNeven; have hM : 1 ≤ M := by omega
  rw [hsqrt_var, show (((3 * ((M + M : ℕ) : ℝ) - 2) / 2)) = ((3 * M - 1 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring, Real.rpow_natCast,
    show ((risScaleC2 L2 Lg / 2) * u) / risScaleC2 L2 Lg = u / 2 by field_simp [hC2.ne'],
    show -2 * ((risScaleC2 L2 Lg / 2) * u) / risScaleC2 L2 Lg = -u by field_simp [hC2.ne']] at hb
  have hm_int : (m : ℤ) = 3 * (M : ℤ) + 2 * p - 1 := by
    rw [Int.toNat_of_nonneg (by omega : (0 : ℤ) ≤ (3 * ((M + M : ℕ) : ℤ) + 4 * p - 2) / 2),
      show 3 * ((M + M : ℕ) : ℤ) + 4 * p - 2 = (3 * (M : ℤ) + 2 * p - 1) * 2 by push_cast; ring,
      Int.mul_ediv_cancel _ (by norm_num)]
  have hpow_var : risChangeVar L2 Lg u ^ p =
      risScaleC2 L2 Lg ^ (2 * p) * (2 : ℝ) ^ (-2 * p) * u ^ (2 * p) := by
    unfold risChangeVar
    rw [show (risScaleC2 L2 Lg ^ 2 / 4) = risScaleC2 L2 Lg ^ 2 * (2 : ℝ) ^ (-2 : ℤ) by
        rw [div_eq_mul_inv]; congr 1; norm_num,
      mul_zpow, mul_zpow, ← zpow_natCast (risScaleC2 L2 Lg) 2, ← zpow_natCast u 2,
      ← zpow_mul, ← zpow_mul, ← zpow_mul]; congr 2
  have hpow_u : u ^ (2 * p) * u ^ (3 * M - 1) = u ^ m := by
    rw [← zpow_natCast u (3 * M - 1), ← zpow_add₀ hu.ne', ← zpow_natCast u m, hm_int]
    congr 1; rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hpow_2 : (2 : ℝ) ^ (-2 * p) * ((1 / 2) * (1 / (2 : ℝ) ^ (3 * M - 1))) =
      1 / (2 : ℝ) ^ (m + 1) := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℤ) by norm_num,
      show 1 / (2 : ℝ) ^ (3 * M - 1) = (2 : ℝ) ^ (-((3 * M - 1 : ℕ) : ℤ)) by
        rw [one_div, zpow_neg, zpow_natCast],
      ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      one_div, ← zpow_natCast, ← zpow_neg]
    congr 1; rw [Nat.cast_add, Nat.cast_one, hm_int, Nat.cast_sub (by omega)]; push_cast; ring
  rw [abs_of_pos (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (zpow_nonneg hvar_pos.le p))
    (by positivity : 0 ≤ risScaleC2 L2 Lg ^ 2 / 2 * u)).trans_eq ?_
  rw [hpow_var, div_pow,
    show (risScaleC2 L2 Lg ^ 2 / 2 * u) *
        ((risScaleC2 L2 Lg ^ (2 * p) * (2 : ℝ) ^ (-2 * p) * u ^ (2 * p)) *
          ((risConstC1 (M + M) / risScaleC2 L2 Lg) * (1 / (2 * ((risScaleC2 L2 Lg / 2) * u))) *
            (u ^ (3 * M - 1) / (2 : ℝ) ^ (3 * M - 1)) * Real.exp (-u))) =
      risConstC1 (M + M) * risScaleC2 L2 Lg ^ (2 * p) *
        ((2 : ℝ) ^ (-2 * p) * ((1 / 2) * (1 / (2 : ℝ) ^ (3 * M - 1)))) *
        ((u ^ (2 * p) * u ^ (3 * M - 1)) * Real.exp (-u)) by field_simp [hC2.ne', hu.ne'],
    hpow_2, hpow_u]; ring

private noncomputable def risTransIntegrand (N : ℕ) (L2 Lg : ℝ) (p : ℤ) (u : ℝ) : ℝ :=
  |(risScaleC2 L2 Lg ^ 2 / 2) * u| •
    (risChangeVar L2 Lg u ^ p * risMaxGainPDF N L2 Lg (risChangeVar L2 Lg u))

private lemma risTransIntegrand_nonneg {N : ℕ} {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg)
    (p : ℤ) (u : ℝ) : 0 ≤ risTransIntegrand N L2 Lg p u := by
  unfold risTransIntegrand; rw [smul_eq_mul]
  exact mul_nonneg (abs_nonneg _)
    (mul_nonneg (zpow_nonneg (by unfold risChangeVar; positivity) p)
      (risMaxGainPDF_nonneg N hL2 hLg _))

private lemma integrableOn_Ioc_pow_mul_exp_neg (m : ℕ) {u0 : ℝ} (hu0 : 0 ≤ u0) :
    IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-u)) (Set.Ioc 0 u0) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hu0).1
    (TauCeti.intervalIntegrable_rpow_mul_exp_neg (p := (m : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) 0 u0)).congr_fun
    (fun _ _ ↦ by dsimp only; rw [Real.rpow_natCast]) measurableSet_Ioc

private lemma integrableOn_Ioi_pow_mul_exp_neg (m : ℕ) {u0 : ℝ} (hu0 : 0 ≤ u0) :
    IntegrableOn (fun u : ℝ ↦ u ^ m * Real.exp (-u)) (Set.Ioi u0) :=
  (integrableOn_Ioi_rpow_mul_exp_neg_natCast (by omega : 1 ≤ m + 1) hu0).congr_fun
    (fun _ _ ↦ by
      dsimp only; rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast])
    measurableSet_Ioi

private lemma risChangeVar_hasDerivWithinAt (L2 Lg : ℝ) (s : Set ℝ) :
    ∀ u ∈ s, HasDerivWithinAt (risChangeVar L2 Lg) ((risScaleC2 L2 Lg ^ 2 / 2) * u) s u :=
  fun u _ ↦ (risChangeVar_deriv L2 Lg u).hasDerivWithinAt

/-- Integrability of $h \mapsto h^p f_{H_2}(h)$ on $(0, A]$ for even $N \ge 2$, $L_2, L_g > 0$,
$A \ge 0$, and $p \in \mathbb{Z}$ with $2 \le 3N + 4p$ (covering $p \in \{-1, 0, 1, 2\}$). -/
theorem integrableOn_Ioc_zpow_mul_risMaxGainPDF {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg A : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hA : 0 ≤ A)
    {p : ℤ} (hp : 2 ≤ 3 * (N : ℤ) + 4 * p) :
    IntegrableOn (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) (Set.Ioc 0 A) := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · rw [Set.Ioc_self]; exact integrableOn_empty
  · have hC2 := risScaleC2_pos hL2 hLg
    set m : ℕ := ((3 * (N : ℤ) + 4 * p - 2) / 2).toNat
    have h1 : Measurable (risChangeVar L2 Lg) := by unfold risChangeVar; fun_prop
    have hm : Measurable (risTransIntegrand N L2 Lg p) :=
      (by fun_prop : Measurable fun u : ℝ ↦ |(risScaleC2 L2 Lg ^ 2 / 2) * u|).smul
        ((h1.pow_const p).mul ((measurable_risMaxGainPDF N L2 Lg).comp h1))
    rw [← risChangeVar_image_Ioc hL2 hLg hA_pos, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioc (risChangeVar_hasDerivWithinAt L2 Lg _)
      ((risChangeVar_injOn hL2 hLg).mono fun _ hu ↦ hu.1)]
    refine ((integrableOn_Ioc_pow_mul_exp_neg m (by positivity)).const_mul
      (risConstC1 N * risScaleC2 L2 Lg ^ (2 * p) / (2 : ℝ) ^ (m + 1))).mono'
      hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [show |risScaleC2 L2 Lg ^ 2 / 2 * u| •
        (risChangeVar L2 Lg u ^ p * risMaxGainPDF N L2 Lg (risChangeVar L2 Lg u)) =
        risTransIntegrand N L2 Lg p u from rfl,
      Real.norm_of_nonneg (risTransIntegrand_nonneg hL2 hLg p u)]
    exact risChangeVar_integrand_le hN hNeven hL2 hLg hu.1 hp

/-- Unified lower-tail moment bound for $f_{H_2}(H_2)$ on $(0, A]$ for even $N \ge 2$,
$L_2, L_g > 0$, $A \ge 0$, and $p \in \mathbb{Z}$ with $2 \le 3N + 4p$. -/
theorem integral_Ioc_zpow_mul_risMaxGainPDF_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg A : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hA : 0 ≤ A)
    {p : ℤ} (hp : 2 ≤ 3 * (N : ℤ) + 4 * p) :
    ∫ h in Set.Ioc 0 A, h ^ p * risMaxGainPDF N L2 Lg h ≤
      (risConstC1 N * risScaleC2 L2 Lg ^ (2 * p - 1) /
          (2 : ℝ) ^ (((3 * (N : ℤ) + 4 * p - 2) / 2).toNat)) *
        ((((3 * (N : ℤ) + 4 * p - 2) / 2).toNat.factorial : ℝ)) * Real.sqrt A := by
  rcases hA.eq_or_lt with rfl | hA_pos
  · rw [Set.Ioc_self, setIntegral_empty, Real.sqrt_zero, mul_zero]
  · have hC1 := risConstC1_pos (by omega : 1 ≤ N); have hC2 := risScaleC2_pos hL2 hLg
    set u0 : ℝ := 2 * Real.sqrt A / risScaleC2 L2 Lg
    have hu0 : 0 < u0 := by positivity
    set m : ℕ := ((3 * (N : ℤ) + 4 * p - 2) / 2).toNat
    have hinj : InjOn (risChangeVar L2 Lg) (Set.Ioc 0 u0) :=
      (risChangeVar_injOn hL2 hLg).mono fun _ hu ↦ hu.1
    rw [← risChangeVar_image_Ioc hL2 hLg hA_pos, integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioc (risChangeVar_hasDerivWithinAt L2 Lg _) hinj]
    have hlhs_int : IntegrableOn (risTransIntegrand N L2 Lg p) (Set.Ioc 0 u0) := by
      have h := integrableOn_Ioc_zpow_mul_risMaxGainPDF hN hNeven hL2 hLg hA_pos.le hp
      rwa [← risChangeVar_image_Ioc hL2 hLg hA_pos,
        integrableOn_image_iff_integrableOn_abs_deriv_smul
          measurableSet_Ioc (risChangeVar_hasDerivWithinAt L2 Lg _) hinj] at h
    refine (setIntegral_mono_on hlhs_int ((integrableOn_Ioc_pow_mul_exp_neg m hu0.le).const_mul _)
      measurableSet_Ioc fun u hu ↦ risChangeVar_integrand_le hN hNeven hL2 hLg hu.1 hp).trans ?_
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hu0.le,
      show ∫ u in (0 : ℝ)..u0, u ^ m * Real.exp (-u) =
          TauCeti.lowerIncompleteGamma (m + 1 : ℕ) u0 by
        rw [TauCeti.lowerIncompleteGamma_eq_integral hu0.le]
        exact intervalIntegral.integral_congr fun u _ ↦ by
          rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]]
    have hig_le := lowerIncompleteGamma_le_factorial_mul (by omega : 1 ≤ m + 1) hu0.le
    rw [Nat.add_sub_cancel] at hig_le
    refine (mul_le_mul_of_nonneg_left hig_le (by positivity)).trans_eq ?_
    have hC2_pow : risScaleC2 L2 Lg ^ (2 * p) * (1 / risScaleC2 L2 Lg) =
        risScaleC2 L2 Lg ^ (2 * p - 1) := by
      rw [one_div, ← zpow_neg_one, ← zpow_add₀ hC2.ne', ← sub_eq_add_neg]
    dsimp only [u0]
    rw [show (risConstC1 N * risScaleC2 L2 Lg ^ (2 * p) / (2 : ℝ) ^ (m + 1)) *
          ((m.factorial : ℝ) * (2 * Real.sqrt A / risScaleC2 L2 Lg)) =
        (risConstC1 N * (risScaleC2 L2 Lg ^ (2 * p) * (1 / risScaleC2 L2 Lg)) /
          ((2 : ℝ) ^ (m + 1) / 2)) * (m.factorial : ℝ) * Real.sqrt A by ring,
      hC2_pow, pow_succ, mul_div_cancel_right₀ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- Integrability of $h \mapsto h^p f_{H_2}(h)$ on $(B_0, \infty)$ for even $N \ge 2$,
$L_2, L_g > 0$, $B_0 > 0$, and $p \in \mathbb{N}$. -/
theorem integrableOn_Ioi_pow_mul_risMaxGainPDF {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg B0 : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hB0 : 0 < B0) (p : ℕ) :
    IntegrableOn (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) (Set.Ioi B0) := by
  have hC2 := risScaleC2_pos hL2 hLg
  set u0 : ℝ := 2 * Real.sqrt B0 / risScaleC2 L2 Lg
  have hu0 : 0 < u0 := by positivity
  set m : ℕ := ((3 * (N : ℤ) + 4 * (p : ℤ) - 2) / 2).toNat
  have h1 : Measurable (risChangeVar L2 Lg) := by unfold risChangeVar; fun_prop
  have hm : Measurable (risTransIntegrand N L2 Lg p) :=
    (by fun_prop : Measurable fun u : ℝ ↦ |(risScaleC2 L2 Lg ^ 2 / 2) * u|).smul
      ((h1.pow_const (p : ℤ)).mul ((measurable_risMaxGainPDF N L2 Lg).comp h1))
  rw [show (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) =
      fun h : ℝ ↦ h ^ (p : ℤ) * risMaxGainPDF N L2 Lg h by funext h; rw [zpow_natCast],
    ← risChangeVar_image_Ioi hL2 hLg hB0, integrableOn_image_iff_integrableOn_abs_deriv_smul
      measurableSet_Ioi (risChangeVar_hasDerivWithinAt L2 Lg _)
      ((risChangeVar_injOn hL2 hLg).mono fun _ hu ↦ hu0.trans hu)]
  refine ((integrableOn_Ioi_pow_mul_exp_neg m hu0.le).const_mul
    (risConstC1 N * risScaleC2 L2 Lg ^ (2 * (p : ℤ)) / (2 : ℝ) ^ (m + 1))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : u0 < u)
  rw [show |risScaleC2 L2 Lg ^ 2 / 2 * u| •
      (risChangeVar L2 Lg u ^ (p : ℤ) * risMaxGainPDF N L2 Lg (risChangeVar L2 Lg u)) =
      risTransIntegrand N L2 Lg p u from rfl,
    Real.norm_of_nonneg (risTransIntegrand_nonneg hL2 hLg p u)]
  exact risChangeVar_integrand_le hN hNeven hL2 hLg (hu0.trans hu) (by omega)

/-- Upper-tail moment bound for $f_{H_2}(H_2)$ on $(B_0, \infty)$ for even $N \ge 2$,
$L_2, L_g > 0$, $B_0 > 0$, and $p \in \mathbb{N}$. -/
theorem integral_Ioi_pow_mul_risMaxGainPDF_le {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    {L2 Lg B0 : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) (hB0 : 0 < B0) (p : ℕ) :
    ∫ h in Set.Ioi B0, h ^ p * risMaxGainPDF N L2 Lg h ≤
      (risConstC1 N * risScaleC2 L2 Lg ^ (2 * p) / (2 : ℝ) ^ ((3 * N + 4 * p) / 2)) *
        ((((3 * N + 4 * p - 2) / 2).factorial : ℝ)) *
        Real.exp (-2 * Real.sqrt B0 / risScaleC2 L2 Lg) *
        ∑ k ∈ Finset.range ((3 * N + 4 * p) / 2),
          (2 * Real.sqrt (B0 / risScaleC2 L2 Lg ^ 2)) ^ k / (k.factorial : ℝ) := by
  have hC1 := risConstC1_pos (by omega : 1 ≤ N); have hC2 := risScaleC2_pos hL2 hLg
  set u0 : ℝ := 2 * Real.sqrt B0 / risScaleC2 L2 Lg
  have hu0 : 0 < u0 := by positivity
  set m : ℕ := ((3 * (N : ℤ) + 4 * (p : ℤ) - 2) / 2).toNat
  have hm_nat : m = (3 * N + 4 * p - 2) / 2 := by obtain ⟨M, rfl⟩ := hNeven; dsimp only [m]; omega
  have hm_succ : m + 1 = (3 * N + 4 * p) / 2 := by rw [hm_nat]; obtain ⟨M, rfl⟩ := hNeven; omega
  have hinj : InjOn (risChangeVar L2 Lg) (Set.Ioi u0) :=
    (risChangeVar_injOn hL2 hLg).mono fun _ hu ↦ hu0.trans hu
  have hcast_fn : (fun h : ℝ ↦ h ^ p * risMaxGainPDF N L2 Lg h) =
      fun h : ℝ ↦ h ^ (p : ℤ) * risMaxGainPDF N L2 Lg h := by funext h; rw [zpow_natCast]
  rw [hcast_fn, ← risChangeVar_image_Ioi hL2 hLg hB0, integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi (risChangeVar_hasDerivWithinAt L2 Lg _) hinj]
  have hlhs_int : IntegrableOn (risTransIntegrand N L2 Lg p) (Set.Ioi u0) := by
    have h := integrableOn_Ioi_pow_mul_risMaxGainPDF hN hNeven hL2 hLg hB0 p
    rwa [hcast_fn, ← risChangeVar_image_Ioi hL2 hLg hB0,
      integrableOn_image_iff_integrableOn_abs_deriv_smul
        measurableSet_Ioi (risChangeVar_hasDerivWithinAt L2 Lg _) hinj] at h
  refine (setIntegral_mono_on hlhs_int ((integrableOn_Ioi_pow_mul_exp_neg m hu0.le).const_mul _)
    measurableSet_Ioi fun u (hu : u0 < u) ↦
      risChangeVar_integrand_le hN hNeven hL2 hLg (hu0.trans hu) (by omega)).trans_eq ?_
  rw [integral_const_mul]
  have htail := integral_Ioi_rpow_mul_exp_neg_natCast (by omega : 1 ≤ m + 1) hu0.le
  rw [Nat.add_sub_cancel] at htail
  have htail_nat : ∫ u in Set.Ioi u0, u ^ m * Real.exp (-u) = (m.factorial : ℝ) *
      Real.exp (-u0) * ∑ k ∈ Finset.range (m + 1), u0 ^ k / (k.factorial : ℝ) := by
    rw [← htail]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
      rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, Real.rpow_natCast]
  rw [htail_nat, hm_succ, hm_nat,
    show -u0 = -2 * Real.sqrt B0 / risScaleC2 L2 Lg by dsimp only [u0]; ring,
    show u0 = 2 * Real.sqrt (B0 / risScaleC2 L2 Lg ^ 2) by
      dsimp only [u0]; rw [Real.sqrt_div hB0.le, Real.sqrt_sq hC2.le]; ring,
    show risScaleC2 L2 Lg ^ (2 * (p : ℤ)) = risScaleC2 L2 Lg ^ (2 * p) by
      rw [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat]]
  ring

/-! ### Analytical Rate-Loss Constants -/

/-- Analytical constant $C_5' = \frac{C_1 C_2}{2^{(3N+2)/2}} \left(\frac{3N+2}{2}\right)!$. -/
def constC5' (N : ℕ) (L2 Lg : ℝ) : ℝ :=
  (risConstC1 N * risScaleC2 L2 Lg / (2 : ℝ) ^ ((3 * N + 2) / 2)) *
    (((3 * N + 2) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC5'`. -/
theorem constC5'_def (N : ℕ) (L2 Lg : ℝ) : constC5' N L2 Lg =
    (risConstC1 N * risScaleC2 L2 Lg / (2 : ℝ) ^ ((3 * N + 2) / 2)) *
      (((3 * N + 2) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC5'`. -/
theorem constC5'_pos {N : ℕ} (hN : 1 ≤ N) {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    0 < constC5' N L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC5'; positivity

/-- Analytical constant
$C_6' = \frac{C_1 C_2}{2^{(3N+2)/2}} \left(\frac{3N+2}{2}\right)! +
\frac{C_1 L_1}{2^{(3N-2)/2} C_2} \left(\frac{3N-2}{2}\right)!$. -/
def constC6' (N : ℕ) (L1 L2 Lg : ℝ) : ℝ :=
  (risConstC1 N * risScaleC2 L2 Lg / (2 : ℝ) ^ ((3 * N + 2) / 2)) *
      (((3 * N + 2) / 2).factorial : ℝ) +
    (risConstC1 N * L1 / ((2 : ℝ) ^ ((3 * N - 2) / 2) * risScaleC2 L2 Lg)) *
      (((3 * N - 2) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC6'`. -/
theorem constC6'_def (N : ℕ) (L1 L2 Lg : ℝ) : constC6' N L1 L2 Lg =
    (risConstC1 N * risScaleC2 L2 Lg / (2 : ℝ) ^ ((3 * N + 2) / 2)) *
        (((3 * N + 2) / 2).factorial : ℝ) +
      (risConstC1 N * L1 / ((2 : ℝ) ^ ((3 * N - 2) / 2) * risScaleC2 L2 Lg)) *
        (((3 * N - 2) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC6'`. -/
theorem constC6'_pos {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hLg : 0 < Lg) : 0 < constC6' N L1 L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC6'; positivity

/-- Analytical constant $C_7' = \frac{C_1 C_2^3}{2^{(3N+6)/2} L_1} \left(\frac{3N+6}{2}\right)!$. -/
def constC7' (N : ℕ) (L1 L2 Lg : ℝ) : ℝ :=
  (risConstC1 N * risScaleC2 L2 Lg ^ 3 / ((2 : ℝ) ^ ((3 * N + 6) / 2) * L1)) *
    (((3 * N + 6) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC7'`. -/
theorem constC7'_def (N : ℕ) (L1 L2 Lg : ℝ) : constC7' N L1 L2 Lg =
    (risConstC1 N * risScaleC2 L2 Lg ^ 3 / ((2 : ℝ) ^ ((3 * N + 6) / 2) * L1)) *
      (((3 * N + 6) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC7'`. -/
theorem constC7'_pos {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hLg : 0 < Lg) : 0 < constC7' N L1 L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC7'; positivity

/-- Analytical constant
$C_9' = \frac{C_1}{2^{(3N-2)/2} C_2} \left(\frac{3N-2}{2}\right)! +
\frac{C_1 L_1}{2^{(3N-6)/2} C_2^3} \left(\frac{3N-6}{2}\right)!$. -/
def constC9' (N : ℕ) (L1 L2 Lg : ℝ) : ℝ :=
  (risConstC1 N / ((2 : ℝ) ^ ((3 * N - 2) / 2) * risScaleC2 L2 Lg)) *
      (((3 * N - 2) / 2).factorial : ℝ) +
    (risConstC1 N * L1 / ((2 : ℝ) ^ ((3 * N - 6) / 2) * risScaleC2 L2 Lg ^ 3)) *
      (((3 * N - 6) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC9'`. -/
theorem constC9'_def (N : ℕ) (L1 L2 Lg : ℝ) : constC9' N L1 L2 Lg =
    (risConstC1 N / ((2 : ℝ) ^ ((3 * N - 2) / 2) * risScaleC2 L2 Lg)) *
        (((3 * N - 2) / 2).factorial : ℝ) +
      (risConstC1 N * L1 / ((2 : ℝ) ^ ((3 * N - 6) / 2) * risScaleC2 L2 Lg ^ 3)) *
        (((3 * N - 6) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC9'`. -/
theorem constC9'_pos {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hLg : 0 < Lg) : 0 < constC9' N L1 L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC9'; positivity

/-- Analytical constant
$C_{10}' = \frac{C_1 C_2}{2^{(3N+2)/2} L_1} \left(\frac{3N+2}{2}\right)!$. -/
def constC10' (N : ℕ) (L1 L2 Lg : ℝ) : ℝ :=
  (risConstC1 N * risScaleC2 L2 Lg / ((2 : ℝ) ^ ((3 * N + 2) / 2) * L1)) *
    (((3 * N + 2) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC10'`. -/
theorem constC10'_def (N : ℕ) (L1 L2 Lg : ℝ) : constC10' N L1 L2 Lg =
    (risConstC1 N * risScaleC2 L2 Lg / ((2 : ℝ) ^ ((3 * N + 2) / 2) * L1)) *
      (((3 * N + 2) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC10'`. -/
theorem constC10'_pos {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hLg : 0 < Lg) : 0 < constC10' N L1 L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC10'; positivity

/-- Analytical constant $C_{11} = \frac{C_1 C_2^2}{2^{(3N+4)/2}} \left(\frac{3N+4}{2}\right)!$. -/
def constC11 (N : ℕ) (L2 Lg : ℝ) : ℝ :=
  (risConstC1 N * risScaleC2 L2 Lg ^ 2 / (2 : ℝ) ^ ((3 * N + 4) / 2)) *
    (((3 * N + 4) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC11`. -/
theorem constC11_def (N : ℕ) (L2 Lg : ℝ) : constC11 N L2 Lg =
    (risConstC1 N * risScaleC2 L2 Lg ^ 2 / (2 : ℝ) ^ ((3 * N + 4) / 2)) *
      (((3 * N + 4) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC11`. -/
theorem constC11_pos {N : ℕ} (hN : 1 ≤ N) {L2 Lg : ℝ} (hL2 : 0 < L2) (hLg : 0 < Lg) :
    0 < constC11 N L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC11; positivity

/-- Repaired upper-tail constant
$C_{12}^{\mathrm{repaired}} = \frac{C_1 L_1}{2^{3N/2}} \left(\frac{3N-2}{2}\right)!$. -/
def constC12Repaired (N : ℕ) (L1 _L2 _Lg : ℝ) : ℝ :=
  (risConstC1 N * L1 / (2 : ℝ) ^ (3 * N / 2)) * (((3 * N - 2) / 2).factorial : ℝ)

/-- Unfolding lemma for `constC12Repaired`. -/
theorem constC12Repaired_def (N : ℕ) (L1 L2 Lg : ℝ) : constC12Repaired N L1 L2 Lg =
    (risConstC1 N * L1 / (2 : ℝ) ^ (3 * N / 2)) * (((3 * N - 2) / 2).factorial : ℝ) := rfl

/-- Positivity of `constC12Repaired`. -/
theorem constC12Repaired_pos {N : ℕ} (hN : 1 ≤ N) {L1 : ℝ} (hL1 : 0 < L1) (L2 Lg : ℝ) :
    0 < constC12Repaired N L1 L2 Lg := by
  have := risConstC1_pos hN; unfold constC12Repaired; positivity

/-- Published constant
$C_{12}^{\mathrm{paper}} = \frac{C_1 C_2 L_1}{2^{(3N+2)/2}} \left(\frac{3N}{2}\right)!$. -/
def constC12Paper (N : ℕ) (L1 L2 Lg : ℝ) : ℝ :=
  (risConstC1 N * risScaleC2 L2 Lg * L1 / (2 : ℝ) ^ ((3 * N + 2) / 2)) *
    (((3 * N / 2).factorial : ℝ))

/-- Unfolding lemma for `constC12Paper`. -/
theorem constC12Paper_def (N : ℕ) (L1 L2 Lg : ℝ) : constC12Paper N L1 L2 Lg =
    (risConstC1 N * risScaleC2 L2 Lg * L1 / (2 : ℝ) ^ ((3 * N + 2) / 2)) *
      (((3 * N / 2).factorial : ℝ)) := rfl

/-- Positivity of `constC12Paper`. -/
theorem constC12Paper_pos {N : ℕ} (hN : 1 ≤ N) {L1 L2 Lg : ℝ} (hL1 : 0 < L1) (hL2 : 0 < L2)
    (hLg : 0 < Lg) : 0 < constC12Paper N L1 L2 Lg := by
  have := risConstC1_pos hN; have := risScaleC2_pos hL2 hLg; unfold constC12Paper; positivity

/-- Exact ratio relating `constC12Paper` and `constC12Repaired` for even $N \ge 2$:
$C_{12}^{\mathrm{paper}} = \frac{3 N C_2}{4} C_{12}^{\mathrm{repaired}}$. -/
theorem constC12Paper_eq_mul_constC12Repaired {N : ℕ} (hN : 2 ≤ N) (hNeven : Even N)
    (L1 L2 Lg : ℝ) :
    constC12Paper N L1 L2 Lg =
      (3 * (N : ℝ) * risScaleC2 L2 Lg / 4) * constC12Repaired N L1 L2 Lg := by
  obtain ⟨M, rfl⟩ := hNeven; have hM : 1 ≤ M := by omega
  have hfac : ((3 * M).factorial : ℝ) = (3 * (M : ℝ)) * (((3 * M - 1).factorial : ℝ)) := by
    conv_lhs => rw [show 3 * M = (3 * M - 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
    rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)]; push_cast; ring
  unfold constC12Paper constC12Repaired
  rw [show (3 * (M + M) + 2) / 2 = 3 * M + 1 by omega, show 3 * (M + M) / 2 = 3 * M by omega,
    show (3 * (M + M) - 2) / 2 = 3 * M - 1 by omega, hfac, pow_succ]
  push_cast; ring

end Papers.arxiv_2301_13243
