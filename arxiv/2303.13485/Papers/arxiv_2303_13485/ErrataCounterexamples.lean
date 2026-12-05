module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karim Banawan, Ahmed Arafa, Karim G.
   Seddik, "Timely Multi-Process Estimation Over Erasure Channels With and Without Feedback:
   Signal-Independent Policies", arXiv:2303.13485 (v2), https://arxiv.org/abs/2303.13485.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_13485.NoFeedbackOptimality
public import TauCeti.Probability.Distributions.Exponential.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Probability.Distributions.Gamma.PDF

/-!
# Proof-Step Counterexamples, Repairs, and Single-Process Cancellation for `arXiv:2303.13485v2`

This module formalizes compiling counterexamples on canonical exponential- and Erlang-law
carriers, sharp repaired identities, and the exact single-process cancellation identity linking
the physical Round-Robin (RR) cycle integral to the closed-form Theorem 2 objective for
`arXiv:2303.13485v2` (`JSAIT_revision1.tex`):

1. **Theorem 1 proof factor placement (repairable note)** (`integral_max_sub_expMeasure`,
   `mafExpectedWait_one_eq`, `mafExpectedWait_one_half_eq`, `mafExpectedWait_one_half_double_gt`,
   `thm1CounterexampleFMax`, `thm1CounterexampleFMax_def`, `thm1CounterexampleFMax_mem_Ioo`,
   `thm1CounterexampleSystem`, `mafExpectedWait_one_half_two_log_two`, `thm1_true_threshold_eq`,
   `thm1CounterexampleSystem_constraintThreshold`, `exists_mafExpectedWait_rhs`,
   `errata_thm1_proof_factor_counterexample`, `errata_thm1_proof_factor_repair`): in the proof of
   Theorem 1 (eqs. (64)–(65), lines 470 and 475), solving `(1 - ε) * H(τ) = K / f_max - K / μ` is
   written with `(1 - ε)⁻¹` outside `H⁻¹` rather than inside `H⁻¹` as in Theorem 1 eq. (31)
   (line 348) and Section 6.1 eq. (109) (line 778). Evaluating the actual `K = 1`, `ε = 1/2`,
   `μ = 1` MAF waiting function `mafExpectedWait 1 (1 / 2) 1 τ = τ - 2 + 2 * exp (-τ / 2)` on
   `thm1CounterexampleSystem` demonstrates that pulling `(1 - ε)⁻¹` outside `H⁻¹` yields a
   strictly wrong threshold.
2. **Standalone eqs. (87)–(89) Laplace-transform boundary-coupling discrepancy and repair**
   (`rrThresholdWait`, `integral_exp_neg_rrThresholdWait`, `integral_exp_neg_id_expMeasure_one`,
   `integral_exp_neg_rrThresholdWait_add`, `errata_thm2_rr_laplace_counterexample`,
   `errata_thm2_rr_laplace_repair`, `rrTrueInitWaitLaplace`, `rrTrueInitWaitLaplace_def`,
   `rrTrueEpochLaplace`, `rrTrueEpochLaplace_def`, `singleProcessOUSystem`,
   `multiProcessOUSystem_nonvacuous`, `thm2_true_rr_laplace_ne_coupled`):
   eqs. (87)–(89) (lines 585–587; with `\tilde{F}_k(\tau)` at eq. (78) / eq. (102)) couple the
   initial waiting time `w(\tilde{Y}_0)` with the final round service `\tilde{Y}_M` rather than
   factoring their independent expectations as in eq. (81) (line 568), giving a strictly smaller
   epoch Laplace transform `rrPolicyEpochLaplace` than `rrTrueEpochLaplace` on
   `singleProcessOUSystem` (`K = 1`, `μ = 1`, `ε = 1/2`, `θ_0 = 1/2`, `τ = 1`).
3. **Exact `K = 1` cancellation restoring Theorem 2 optimality for all `ε ∈ [0, 1)`**
   (`rrExactSingleProcessJointLaplace`, `rrExactSingleProcessJointLaplace_def`,
   `rrExactSingleProcessCycleMSE`, `rrExactSingleProcessCycleMSE_def`,
   `rrExactSingleProcessSumMSE`, `rrExactSingleProcessSumMSE_def`,
   `rrExactSingleProcessJointLaplace_eq`, `rrExactSingleProcessSumMSE_eq_rrPolicySumMSE`,
   `theorem_2_rr_exact_single_process_optimal`):
   for `K = 1` and every `ε ∈ [0, 1)`, the initial service time `Y_0 = \tilde{\underline{Y}}`
   is identical to the preceding round's service time whose waiting time `w(Y_0)` begins the
   epoch. Consequently, the eq. (43) (line 393; applied to RR at eq. (86), line 580)
   independence approximation between `Y_0` and `\Gamma` and the eqs. (87)–(89)
   boundary-coupling approximation cancel identically: the exact joint Laplace factor equals
   `(μ / (μ + 2 θ_0)) * rrPolicyEpochLaplace sys w 0`, the exact Problem (71) (lines 510–512)
   long-term average sum MSE `rrExactSingleProcessSumMSE` coincides identically with
   `rrPolicySumMSE` (eqs. (103)–(106), lines 651–657), and the Theorem 2 (eqs. (72)–(78),
   lines 524–549) threshold policy is globally optimal for every `MultiProcessOUSystem 1`.
4. **Algorithm 1 outer-bisection branch sign counterexample and repair**
   (`rrDinkelbachOptimal_singleProcess_half`, `errata_alg1_outer_bisection_general`,
   `errata_alg1_outer_bisection_counterexample`):
   in Algorithm 1 (`\label{alg:Thm2}`, lines 718–723) and Remark 7 (lines 678–680), the outer
   bisection tests `\mathcal{O}_\beta = \tilde{p}(\beta) > 0` and updates `\beta_h \gets \beta`,
   which is inverted because `\tilde{p}(\beta)` (eqs. (103)–(106), lines 651–657) is strictly
   decreasing on `[0, V_max)`. Negating the objective (`bisectStep (fun β ↦ -rrDinkelbachOptimal
   sys β) (0, V_max)`) always retains the root `β_star`, whereas the literal branch (`bisectStep
   (rrDinkelbachOptimal sys) (0, V_max)`) discards `β_star` whenever `β_star ≠ V_max / 2`; on
   `singleProcessOUSystem` (`V_max = 1`), `rrDinkelbachOptimal singleProcessOUSystem (1 / 2) =
   2 / 3 > 0`, so the literal step returns `(0, 1 / 2)` and discards `β_star ∈ (1 / 2, 1)` while
   the repaired step returns `(1 / 2, 1)` and retains `β_star`.

See `Papers/arxiv-2303.13485/README.md` (`## Formalization Notes`).
All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2303_13485

open MeasureTheory ProbabilityTheory Set

/-! ### 1. Theorem 1 proof factor placement on the actual `K = 1` MAF waiting function -/

private lemma gammaPDFReal_one_eq_exp_neg {r z : ℝ} (hz : z ∈ Ioi (0 : ℝ)) :
    ProbabilityTheory.gammaPDFReal 1 r z = r * Real.exp (-(r * z)) := by
  have h := TauCeti.Probability.gammaPDFReal_nat_eq (k := 1) (r := r) le_rfl hz.le
  simp only [Nat.cast_one, pow_one, Nat.sub_self, Nat.factorial_zero, div_one, pow_zero,
    mul_one] at h
  exact h

private lemma integrableOn_exp_neg_mul_rate {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ)
    (hf : Measurable f) (hb : ∃ C : ℝ, ∀ z ∈ Ioi (0 : ℝ), ‖f z‖ ≤ C) :
    IntegrableOn (fun z : ℝ => (r * Real.exp (-(r * z))) • f z) (Ioi 0) := by
  obtain ⟨C, hC⟩ := hb
  have hpdf : IntegrableOn (fun z : ℝ => r * Real.exp (-(r * z))) (Ioi 0) :=
    (integrableOn_gammaPDFReal_Ioi (M := 1) le_rfl hr).congr_fun
      (fun z hz => by simpa using gammaPDFReal_one_eq_exp_neg (r := r) hz) measurableSet_Ioi
  refine Integrable.mono' (hpdf.const_mul C)
    ((by fun_prop : Measurable fun z : ℝ => r * Real.exp (-(r * z))).mul
      hf).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hr (Real.exp_pos _)),
    mul_comm (r * Real.exp (-(r * z)))]
  exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hC z hz)
    (mul_pos hr (Real.exp_pos _)).le

private lemma hasDerivAt_waitAntideriv {r : ℝ} (hr : r ≠ 0) (τ y : ℝ) :
    HasDerivAt (fun x : ℝ => (x + 1 / r - τ) * Real.exp (-(r * x)))
      (r * Real.exp (-(r * y)) * (τ - y)) y := by
  have h1 : HasDerivAt (fun x : ℝ => x + 1 / r - τ) 1 y := by
    simpa using ((hasDerivAt_id y).add_const (1 / r)).sub_const τ
  have hlin : HasDerivAt (fun x : ℝ => -(r * x)) (-r) y := by
    simpa using ((hasDerivAt_id y).const_mul r).fun_neg
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(r * x))) (Real.exp (-(r * y)) * (-r)) y :=
    hlin.exp
  convert h1.mul h2 using 1
  field_simp [hr]
  ring

private lemma integral_Ioc_exp_tail {r τ : ℝ} (hr : 0 < r) (hτ : 0 ≤ τ) :
    ∫ y in Ioc (0 : ℝ) τ, r * Real.exp (-(r * y)) * (τ - y) =
      τ - 1 / r + (1 / r) * Real.exp (-(r * τ)) := by
  rw [← intervalIntegral.integral_of_le hτ,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun y _ => hasDerivAt_waitAntideriv hr.ne' τ y)
      (Continuous.intervalIntegrable (by fun_prop) 0 τ)]
  simp only [mul_zero, neg_zero, Real.exp_zero]
  ring

/-- For `r > 0` and `τ ≥ 0`, the expectation of `max (τ - y) 0` under the rate-`r` exponential
law `ProbabilityTheory.expMeasure r` equals `τ - 1 / r + (1 / r) * Real.exp (-(r * τ))`. -/
theorem integral_max_sub_expMeasure {r τ : ℝ} (hr : 0 < r) (hτ : 0 ≤ τ) :
    ∫ y, max (τ - y) 0 ∂(expMeasure r) = τ - 1 / r + (1 / r) * Real.exp (-(r * τ)) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hr]
  have hint : IntegrableOn (fun y : ℝ => (r * Real.exp (-(r * y))) • max (τ - y) 0) (Ioi 0) :=
    integrableOn_exp_neg_mul_rate hr _ (by fun_prop)
      ⟨τ, fun y hy => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (by linarith [hy.out]) hτ⟩
  rw [← Ioc_union_Ioi_eq_Ioi hτ,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hτ))]
  have h_hi : ∫ y in Ioi τ, (r * Real.exp (-(r * y))) • max (τ - y) 0 = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y hy => ?_
    have hle : τ - y ≤ 0 := sub_nonpos.mpr (le_of_lt hy)
    simp [max_eq_right hle]
  have h_lo : ∫ y in Ioc 0 τ, (r * Real.exp (-(r * y))) • max (τ - y) 0 =
      ∫ y in Ioc (0 : ℝ) τ, r * Real.exp (-(r * y)) * (τ - y) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    have hge : 0 ≤ τ - y := sub_nonneg.mpr hy.2
    simp [max_eq_left hge]
  rw [h_hi, add_zero, h_lo, integral_Ioc_exp_tail hr hτ]

/-- Closed form of the single-process (`K = 1`) MAF expected waiting function: a
$\mathrm{Geom}(1 - \epsilon)$ sum of i.i.d. $\mathrm{Exp}(\mu)$ service times is
$\mathrm{Exp}(\mu (1 - \epsilon))$, yielding
$H(\tau) = \tau - \frac{1}{\mu (1 - \epsilon)} + \frac{1}{\mu (1 - \epsilon)}
e^{-\mu (1 - \epsilon) \tau}$ for all $0 \le \epsilon < 1$, $\mu > 0$, and $\tau \ge 0$. -/
theorem mafExpectedWait_one_eq {ε μ τ : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε < 1)
    (hμ : 0 < μ) (hτ : 0 ≤ τ) :
    mafExpectedWait 1 ε μ τ =
      τ - 1 / (μ * (1 - ε)) + (1 / (μ * (1 - ε))) * Real.exp (-(μ * (1 - ε) * τ)) := by
  have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
  have hr : 0 < μ * (1 - ε) := mul_pos hμ h1ε_pos
  let F : ℕ → ℝ → ℝ := fun m y ↦
    negBinomWeight 1 ε (1 + m) * ((τ - y) * ProbabilityTheory.gammaPDFReal (1 + m : ℕ) μ y)
  have hnb : ∀ m : ℕ, negBinomWeight 1 ε (1 + m) = ε ^ m * (1 - ε) := by
    intro m
    rw [← mafNegBinomWeight_eq_negBinomWeight, mafNegBinomWeight_def]
    simp
  have hF_int : ∀ m : ℕ, IntegrableOn (F m) (Ioc (0 : ℝ) τ) := by
    intro m
    have h1 : IntegrableOn (fun y : ℝ ↦ τ * ProbabilityTheory.gammaPDFReal (1 + m : ℕ) μ y)
        (Ioc 0 τ) :=
      ((integrableOn_gammaPDFReal_Ioi (M := 1 + m) (by omega) hμ).mono_set
        Ioc_subset_Ioi_self).const_mul τ
    have h2 : IntegrableOn (fun y : ℝ ↦ y * ProbabilityTheory.gammaPDFReal (1 + m : ℕ) μ y)
        (Ioc 0 τ) :=
      (integrableOn_mul_gammaPDFReal (M := 1 + m) (by omega) hμ).mono_set Ioc_subset_Ioi_self
    have hsub : IntegrableOn
        (fun y : ℝ ↦ (τ - y) * ProbabilityTheory.gammaPDFReal (1 + m : ℕ) μ y) (Ioc 0 τ) :=
      (h1.sub h2).congr_fun (fun y _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioc
    exact hsub.const_mul (negBinomWeight 1 ε (1 + m))
  have hF_nonneg : ∀ m : ℕ, ∀ y ∈ Ioc (0 : ℝ) τ, 0 ≤ F m y := fun m y hy ↦ by
    dsimp only [F]
    rw [hnb m]
    exact mul_nonneg (mul_nonneg (pow_nonneg hε0 m) h1ε_pos.le)
      (mul_nonneg (sub_nonneg.mpr hy.2)
        (ProbabilityTheory.gammaPDFReal_nonneg (by positivity) hμ y))
  have hF_eq : ∀ m : ℕ,
      (∫ y in Ioc (0 : ℝ) τ, F m y) =
        negBinomWeight 1 ε (1 + m) * erlangTailWait (1 + m) μ τ := by
    intro m
    dsimp only [F]
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hτ,
      ← erlangTailWait_eq_integral (by omega : 1 ≤ 1 + m) hμ hτ]
  have hF_norm : ∀ m : ℕ,
      (∫ y in Ioc (0 : ℝ) τ, ‖F m y‖) =
        negBinomWeight 1 ε (1 + m) * erlangTailWait (1 + m) μ τ := by
    intro m
    rw [setIntegral_congr_fun measurableSet_Ioc
      fun y hy ↦ by rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg m y hy)], hF_eq m]
  have hF_sum : Summable fun m : ℕ ↦ ∫ y in Ioc (0 : ℝ) τ, ‖F m y‖ := by
    simp_rw [hF_norm]
    exact summable_negBinomWeight_mul_erlangTailWait (K := 1) le_rfl hε0 hε1 hμ hτ
  have htsum_eq : mafExpectedWait 1 ε μ τ = ∫ y in Ioc (0 : ℝ) τ, ∑' m : ℕ, F m y := by
    rw [mafExpectedWait_def]
    simp_rw [← hF_eq]
    exact integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hpoint : ∀ y ∈ Ioc (0 : ℝ) τ,
      (∑' m : ℕ, F m y) = (μ * (1 - ε)) * Real.exp (-(μ * (1 - ε) * y)) * (τ - y) := by
    intro y hy
    have hterm : ∀ m : ℕ,
        F m y = ((1 - ε) * (τ - y) * μ * Real.exp (-(μ * y))) *
          ((ε * μ * y) ^ m / (m.factorial : ℝ)) := by
      intro m
      dsimp only [F]
      rw [hnb m, TauCeti.Probability.gammaPDFReal_nat_eq (k := 1 + m) (r := μ) (by omega) hy.1.le,
        Nat.add_sub_cancel_left, pow_add, pow_one, mul_pow, mul_pow]
      ring
    simp_rw [hterm, tsum_mul_left]
    have hexp_sum : (∑' m : ℕ, (ε * μ * y) ^ m / (m.factorial : ℝ)) = Real.exp (ε * μ * y) := by
      rw [Real.exp_eq_exp_ℝ]
      exact (NormedSpace.expSeries_div_hasSum_exp (ε * μ * y)).tsum_eq
    rw [hexp_sum]
    have hexp_mul : Real.exp (-(μ * y)) * Real.exp (ε * μ * y) =
        Real.exp (-(μ * (1 - ε) * y)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      (1 - ε) * (τ - y) * μ * Real.exp (-(μ * y)) * Real.exp (ε * μ * y)
        = (1 - ε) * (τ - y) * μ * (Real.exp (-(μ * y)) * Real.exp (ε * μ * y)) := by ring
      _ = (μ * (1 - ε)) * Real.exp (-(μ * (1 - ε) * y)) * (τ - y) := by
          rw [hexp_mul]
          ring
  rw [htsum_eq, setIntegral_congr_fun measurableSet_Ioc hpoint, integral_Ioc_exp_tail hr hτ]

/-- Specialization of `mafExpectedWait_one_eq` to `ε = 1/2` and `μ = 1`:
`mafExpectedWait 1 (1 / 2) 1 τ = τ - 2 + 2 * Real.exp (-τ / 2)`, which equals the expected wait
`∫ y, max (τ - y) 0 ∂(expMeasure (1 / 2))`. -/
theorem mafExpectedWait_one_half_eq {τ : ℝ} (hτ : 0 ≤ τ) :
    mafExpectedWait 1 (1 / 2) 1 τ = τ - 2 + 2 * Real.exp (-τ / 2) ∧
      mafExpectedWait 1 (1 / 2) 1 τ = ∫ y, max (τ - y) 0 ∂(expMeasure (1 / 2)) := by
  have h1 := mafExpectedWait_one_eq (ε := 1 / 2) (μ := 1) (by norm_num) (by norm_num) zero_lt_one hτ
  have h2 := integral_max_sub_expMeasure (r := 1 / 2) (by norm_num) hτ
  have hcoef1 : (1 : ℝ) / (1 * (1 - 1 / 2)) = 2 := by norm_num
  have hcoef2 : (1 : ℝ) / (1 / 2) = 2 := by norm_num
  have hexp1 : -(1 * (1 - (1 / 2 : ℝ)) * τ) = -τ / 2 := by ring
  have hexp2 : -((1 / 2 : ℝ) * τ) = -τ / 2 := by ring
  rw [hcoef1, hexp1] at h1
  rw [hcoef2, hexp2] at h2
  exact ⟨h1, h1.trans h2.symm⟩

/-- Strict convexity at `0` implies
`2 * mafExpectedWait 1 (1 / 2) 1 τ < mafExpectedWait 1 (1 / 2) 1 (2 * τ)` for every `τ > 0`. -/
theorem mafExpectedWait_one_half_double_gt {τ : ℝ} (hτ : 0 < τ) :
    2 * mafExpectedWait 1 (1 / 2) 1 τ < mafExpectedWait 1 (1 / 2) 1 (2 * τ) := by
  rw [(mafExpectedWait_one_half_eq hτ.le).1, (mafExpectedWait_one_half_eq (by linarith)).1]
  have h2 : Real.exp (-(2 * τ) / 2) = Real.exp (-τ / 2) * Real.exp (-τ / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hdiff :
      (2 * τ - 2 + 2 * Real.exp (-(2 * τ) / 2)) - 2 * (τ - 2 + 2 * Real.exp (-τ / 2)) =
        2 * (1 - Real.exp (-τ / 2)) ^ 2 := by
    rw [h2]
    ring
  have hexp_lt : Real.exp (-τ / 2) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hsq : 0 < 2 * (1 - Real.exp (-τ / 2)) ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (sub_pos.mpr hexp_lt))
  linarith

/-- Maximum sampling rate $f_{\max} = 1 / (1 / 2 + \log 2)$ for the active-constraint MAF
counterexample with $K = 1$, $\mu = 1$, $\epsilon = 1/2$, and true threshold
$\tau^* = 2 \log 2$. -/
noncomputable def thm1CounterexampleFMax : ℝ :=
  1 / (1 / 2 + Real.log 2)

/-- Definitional expansion of `thm1CounterexampleFMax`. -/
theorem thm1CounterexampleFMax_def :
    thm1CounterexampleFMax = 1 / (1 / 2 + Real.log 2) := by
  rw [thm1CounterexampleFMax]

/-- The counterexample sampling rate satisfies $0 < f_{\max} < 1 = \mu$, so the MAF
sampling-frequency constraint is strictly active. -/
theorem thm1CounterexampleFMax_mem_Ioo :
    0 < thm1CounterexampleFMax ∧ thm1CounterexampleFMax < 1 := by
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hden : 1 < 1 / 2 + Real.log 2 := by linarith
  refine ⟨one_div_pos.mpr (by linarith), ?_⟩
  rw [thm1CounterexampleFMax_def, div_lt_one (by linarith)]
  exact hden

/-- Concrete single-process OU system with $\mu = 1$, $f_{\max} = \mathrm{thm1CounterexampleFMax}$,
$\epsilon = 1/2$, $\theta_0 = 1/2$, and $\sigma_0 = 1$ for the active-constraint MAF threshold
counterexample. -/
noncomputable def thm1CounterexampleSystem : MultiProcessOUSystem 1 where
  μ := 1
  fmax := thm1CounterexampleFMax
  ε := 1 / 2
  θ := ![1 / 2]
  σ := ![1]
  hK := by norm_num
  hμ := by norm_num
  hfmax := thm1CounterexampleFMax_mem_Ioo.1
  hε_nonneg := by norm_num
  hε_lt_one := by norm_num
  hθ := fun k ↦ by fin_cases k; norm_num
  hσ := fun k ↦ by fin_cases k; norm_num

/-- Service rate $\mu = 1$ of `thm1CounterexampleSystem`. -/
@[simp]
theorem thm1CounterexampleSystem_μ : thm1CounterexampleSystem.μ = 1 := by
  simp [thm1CounterexampleSystem]

/-- Maximum sampling rate of `thm1CounterexampleSystem`. -/
@[simp]
theorem thm1CounterexampleSystem_fmax :
    thm1CounterexampleSystem.fmax = thm1CounterexampleFMax := by
  simp [thm1CounterexampleSystem]

/-- Erasure probability $\epsilon = 1/2$ of `thm1CounterexampleSystem`. -/
@[simp]
theorem thm1CounterexampleSystem_ε : thm1CounterexampleSystem.ε = 1 / 2 := by
  simp [thm1CounterexampleSystem]

/-- Drift rate $\theta_0 = 1/2$ of `thm1CounterexampleSystem`. -/
@[simp]
theorem thm1CounterexampleSystem_θ_zero : thm1CounterexampleSystem.θ 0 = 1 / 2 := by
  simp [thm1CounterexampleSystem]

/-- Volatility $\sigma_0 = 1$ of `thm1CounterexampleSystem`. -/
@[simp]
theorem thm1CounterexampleSystem_σ_zero : thm1CounterexampleSystem.σ 0 = 1 := by
  simp [thm1CounterexampleSystem]

/-- Exact value of `mafExpectedWait 1 (1 / 2) 1` at `2 * Real.log 2`. -/
theorem mafExpectedWait_one_half_two_log_two :
    mafExpectedWait 1 (1 / 2) 1 (2 * Real.log 2) = 2 * Real.log 2 - 1 := by
  have h2log : 0 ≤ 2 * Real.log 2 := mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le
  rw [(mafExpectedWait_one_half_eq h2log).1]
  have hexp : Real.exp (-(2 * Real.log 2) / 2) = 1 / 2 := by
    rw [show -(2 * Real.log 2) / 2 = -Real.log 2 by ring, Real.exp_neg, Real.exp_log two_pos]
    norm_num
  rw [hexp]
  ring

/-- $\tau^* = 2 \log 2$ satisfies
$(1 - \epsilon) H(\tau^*) = K / f_{\max} - K / \mu$ for $K = 1$, $\mu = 1$, $\epsilon = 1/2$,
and $f_{\max} = \mathrm{thm1CounterexampleFMax}$. -/
theorem thm1_true_threshold_eq :
    (1 - (1 / 2 : ℝ)) * mafExpectedWait 1 (1 / 2) 1 (2 * Real.log 2) =
      1 / thm1CounterexampleFMax - 1 / 1 := by
  rw [mafExpectedWait_one_half_two_log_two, thm1CounterexampleFMax_def, one_div_one_div]
  ring

/-- The active MAF sampling-constraint threshold of `thm1CounterexampleSystem` equals
$2 \log 2$. -/
theorem thm1CounterexampleSystem_constraintThreshold :
    mafConstraintThreshold thm1CounterexampleSystem = 2 * Real.log 2 := by
  obtain ⟨hτ_nonneg, hτ_eq⟩ := apply_mafConstraintThreshold_eq thm1CounterexampleSystem
  have hlog : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2log_nonneg : 0 ≤ 2 * Real.log 2 := by linarith
  have hrhs_nonneg : 0 ≤ 1 / thm1CounterexampleFMax - 1 / 1 := by
    rw [thm1CounterexampleFMax_def, one_div_one_div]
    linarith
  simp only [thm1CounterexampleSystem_ε, thm1CounterexampleSystem_μ,
    thm1CounterexampleSystem_fmax, Nat.cast_one, max_eq_left hrhs_nonneg] at hτ_eq
  have hval : mafExpectedWait 1 (1 / 2) 1 (mafConstraintThreshold thm1CounterexampleSystem) =
      mafExpectedWait 1 (1 / 2) 1 (2 * Real.log 2) := by
    rw [hτ_eq, mafExpectedWait_one_half_two_log_two, thm1CounterexampleFMax_def, one_div_one_div]
    ring
  exact (strictMonoOn_mafExpectedWait (K := 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one).injOn hτ_nonneg h2log_nonneg hval

/-- Existence of the inner inverse value $\tau_{\mathrm{inv}} \in (0, 2 \log 2)$ solving
$H(\tau_{\mathrm{inv}}) = K / f_{\max} - K / \mu$ for $K = 1$, $\epsilon = 1/2$, $\mu = 1$. -/
theorem exists_mafExpectedWait_rhs :
    ∃ τ_inv : ℝ, 0 < τ_inv ∧ τ_inv < 2 * Real.log 2 ∧
      mafExpectedWait 1 (1 / 2) 1 τ_inv = 1 / thm1CounterexampleFMax - 1 / 1 := by
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h2log_pos : 0 < 2 * Real.log 2 := by linarith
  have hrhs_eq : 1 / thm1CounterexampleFMax - 1 / 1 = Real.log 2 - 1 / 2 := by
    rw [thm1CounterexampleFMax_def, one_div_one_div]
    ring
  have hrhs_pos : 0 < 1 / thm1CounterexampleFMax - 1 / 1 := by linarith
  have hrhs_lt : 1 / thm1CounterexampleFMax - 1 / 1 <
      mafExpectedWait 1 (1 / 2) 1 (2 * Real.log 2) := by
    rw [mafExpectedWait_one_half_two_log_two]
    linarith
  have hcont : ContinuousOn (mafExpectedWait 1 (1 / 2) 1) (Icc (0 : ℝ) (2 * Real.log 2)) :=
    (continuousOn_mafExpectedWait (K := 1) le_rfl (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1) zero_lt_one).mono fun _ hx ↦ hx.1
  have hivt : 1 / thm1CounterexampleFMax - 1 / 1 ∈
      mafExpectedWait 1 (1 / 2) 1 '' Icc (0 : ℝ) (2 * Real.log 2) := by
    apply intermediate_value_Icc h2log_pos.le hcont
    rw [mafExpectedWait_zero]
    exact ⟨hrhs_pos.le, hrhs_lt.le⟩
  obtain ⟨τ_inv, hmem, heq⟩ := hivt
  refine ⟨τ_inv, ?_, ?_, heq⟩
  · refine lt_of_le_of_ne hmem.1 ?_
    rintro rfl
    rw [mafExpectedWait_zero] at heq
    linarith
  · refine lt_of_le_of_ne hmem.2 ?_
    rintro rfl
    linarith

/-- Counterexample showing that for `thm1CounterexampleSystem` ($K = 1$, $\mu = 1$,
$\epsilon = 1/2$, $f_{\max} = \mathrm{thm1CounterexampleFMax}$), pulling $(1 - \epsilon)^{-1}$
outside $H^{-1}$ yields $(1 / (1 - 1/2)) \tau_{\mathrm{inv}}$, which neither equals the true
constraint threshold `mafConstraintThreshold thm1CounterexampleSystem` ($= 2 \log 2$) nor
satisfies $(1 - 1/2) H(\tau) = 1 / f_{\max} - 1 / 1$. -/
theorem errata_thm1_proof_factor_counterexample {τ_inv : ℝ} (hτ_inv : 0 ≤ τ_inv)
    (heq : mafExpectedWait 1 (1 / 2) 1 τ_inv = 1 / thm1CounterexampleFMax - 1 / 1) :
    (1 / (1 - (1 / 2 : ℝ))) * τ_inv ≠ mafConstraintThreshold thm1CounterexampleSystem ∧
      (1 - (1 / 2 : ℝ)) * mafExpectedWait 1 (1 / 2) 1 ((1 / (1 - (1 / 2 : ℝ))) * τ_inv) ≠
        1 / thm1CounterexampleFMax - 1 / 1 := by
  have hlog_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrhs_pos : 0 < 1 / thm1CounterexampleFMax - 1 / 1 := by
    rw [thm1CounterexampleFMax_def, one_div_one_div]
    linarith
  have hτ_pos : 0 < τ_inv := by
    refine lt_of_le_of_ne hτ_inv ?_
    rintro rfl
    rw [mafExpectedWait_zero] at heq
    linarith
  have hfactor : (1 / (1 - (1 / 2 : ℝ))) * τ_inv = 2 * τ_inv := by norm_num
  have hgt : 1 / thm1CounterexampleFMax - 1 / 1 <
      (1 - (1 / 2 : ℝ)) * mafExpectedWait 1 (1 / 2) 1 ((1 / (1 - (1 / 2 : ℝ))) * τ_inv) := by
    rw [hfactor]
    linarith [mafExpectedWait_one_half_double_gt hτ_pos]
  refine ⟨?_, ne_of_gt hgt⟩
  intro h_eq_thr
  rw [h_eq_thr, thm1CounterexampleSystem_constraintThreshold, thm1_true_threshold_eq] at hgt
  exact lt_irrefl _ hgt

/-- Repaired active-constraint inversion identity: for strictly increasing $H$ on $[0, \infty)$
with $H(0) = 0$, $\epsilon < 1$, and $0 \le \mathrm{rhs}$, the equation
$(1 - \epsilon) H(\tau) = \mathrm{rhs}$ is equivalent to
$H(\tau) = (1 / (1 - \epsilon)) \mathrm{rhs}$
(so $\tau = H^{-1}((1 / (1 - \epsilon)) \mathrm{rhs})$). -/
theorem errata_thm1_proof_factor_repair {H : ℝ → ℝ}
    (hH_mono : StrictMonoOn H (Ici (0 : ℝ))) (hH_zero : H 0 = 0)
    {ε rhs τ : ℝ} (hε : ε < 1) (hrhs : 0 ≤ rhs) (hτ : 0 ≤ τ) :
    ((1 - ε) * H τ = rhs ↔ H τ = (1 / (1 - ε)) * rhs) ∧
      0 ≤ H τ ∧ 0 ≤ (1 / (1 - ε)) * rhs := by
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr (ne_of_gt hε)
  have hH_nonneg : 0 ≤ H τ := hH_zero ▸ hH_mono.monotoneOn le_rfl hτ hτ
  have hrhs_scaled : 0 ≤ (1 / (1 - ε)) * rhs :=
    mul_nonneg (one_div_nonneg.mpr (sub_nonneg.mpr hε.le)) hrhs
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, hH_nonneg, hrhs_scaled⟩
  · rw [← h, one_div, inv_mul_cancel_left₀ h1ε]
  · rw [h, one_div, mul_inv_cancel_left₀ h1ε]

/-! ### 2. Standalone eqs. (87)–(89) Laplace-transform discrepancy and repair -/

/-- Threshold waiting function `w(z) = max (1 - z) 0` at threshold `τ = 1`. -/
noncomputable def rrThresholdWait (z : ℝ) : ℝ :=
  max (1 - z) 0

/-- Initial waiting Laplace factor `𝔼[exp(-w(\tilde{Y}))] = 2 e⁻¹` under `expMeasure 1`
for `K = 1`, `μ = 1`, `θ_1 = 1/2`, and `τ = 1`. -/
theorem integral_exp_neg_rrThresholdWait :
    ∫ z, Real.exp (-rrThresholdWait z) ∂(expMeasure 1) = 2 * Real.exp (-1) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  have hint : IntegrableOn (fun z : ℝ => (1 * Real.exp (-(1 * z))) •
      Real.exp (-rrThresholdWait z)) (Ioi 0) :=
    integrableOn_exp_neg_mul_rate zero_lt_one _ (by unfold rrThresholdWait; fun_prop)
      ⟨1, fun z _ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
        unfold rrThresholdWait
        linarith [le_max_right (1 - z) 0]⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h_lo : ∫ z in Ioc 0 1, (1 * Real.exp (-(1 * z))) • Real.exp (-rrThresholdWait z) =
      Real.exp (-1) := by
    have hcongr : ∫ z in Ioc 0 1, (1 * Real.exp (-(1 * z))) • Real.exp (-rrThresholdWait z) =
        ∫ _ in Ioc (0 : ℝ) 1, Real.exp (-1) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      have hw : rrThresholdWait z = 1 - z := max_eq_left (sub_nonneg.mpr hz.2)
      simp only [smul_eq_mul, one_mul, hw, ← Real.exp_add]
      ring_nf
    rw [hcongr, setIntegral_const, Measure.real, Real.volume_Ioc]
    norm_num
  have h_hi : ∫ z in Ioi 1, (1 * Real.exp (-(1 * z))) • Real.exp (-rrThresholdWait z) =
      Real.exp (-1) := by
    have hcongr : ∫ z in Ioi 1, (1 * Real.exp (-(1 * z))) • Real.exp (-rrThresholdWait z) =
        ∫ z in Ioi (1 : ℝ), Real.exp (-z) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have hw : rrThresholdWait z = 0 := max_eq_right (sub_nonpos.mpr hz.le)
      simp [hw]
    rw [hcongr]
    simpa using integral_exp_neg_Ioi (1 : ℝ)
  rw [h_lo, h_hi]
  ring

/-- Final round service Laplace factor `𝔼[exp(-\tilde{Y})] = 1/2` under `expMeasure 1`. -/
theorem integral_exp_neg_id_expMeasure_one :
    ∫ z, Real.exp (-z) ∂(expMeasure 1) = 1 / 2 := by
  have hmgf := TauCeti.Probability.mgf_id_expMeasure zero_lt_one (by norm_num : (-1 : ℝ) < 1)
  have heq : mgf id (expMeasure 1) (-1) = ∫ z, Real.exp (-z) ∂(expMeasure 1) := by
    simp [mgf]
  rw [← heq, hmgf]
  norm_num

/-- Combined round Laplace factor `𝔼[exp(-(w(\tilde{Y}) + \tilde{Y}))] = e⁻¹ - (1/2) e⁻²`
under `expMeasure 1` for `K = 1`, `μ = 1`, `θ_1 = 1/2`, and `τ = 1`. -/
theorem integral_exp_neg_rrThresholdWait_add :
    ∫ z, Real.exp (-(rrThresholdWait z + z)) ∂(expMeasure 1) =
      Real.exp (-1) - (1 / 2) * Real.exp (-2) := by
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
  have hint : IntegrableOn (fun z : ℝ => (1 * Real.exp (-(1 * z))) •
      Real.exp (-(rrThresholdWait z + z))) (Ioi 0) :=
    integrableOn_exp_neg_mul_rate zero_lt_one _ (by unfold rrThresholdWait; fun_prop)
      ⟨1, fun z hz => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_one_iff.mpr ?_
        have h1 : 0 ≤ rrThresholdWait z := le_max_right _ _
        have h2 : (0 : ℝ) < z := hz
        linarith⟩
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi zero_le_one))]
  have h_lo : ∫ z in Ioc 0 1, (1 * Real.exp (-(1 * z))) •
      Real.exp (-(rrThresholdWait z + z)) = Real.exp (-1) - Real.exp (-2) := by
    have hcongr : ∫ z in Ioc 0 1, (1 * Real.exp (-(1 * z))) •
        Real.exp (-(rrThresholdWait z + z)) =
        ∫ z in (0 : ℝ)..1, Real.exp (-1) * Real.exp (-z) := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      refine setIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
      have hw : rrThresholdWait z = 1 - z := max_eq_left (sub_nonneg.mpr hz.2)
      simp only [smul_eq_mul, one_mul, hw]
      ring_nf
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun z _ => by simpa using ((hasDerivAt_neg z).exp).fun_neg)
        (Continuous.intervalIntegrable (by fun_prop) 0 1)]
    have hexp2 : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    norm_num
    linarith
  have h_hi : ∫ z in Ioi 1, (1 * Real.exp (-(1 * z))) •
      Real.exp (-(rrThresholdWait z + z)) = (1 / 2) * Real.exp (-2) := by
    have hcongr : ∫ z in Ioi 1, (1 * Real.exp (-(1 * z))) •
        Real.exp (-(rrThresholdWait z + z)) =
        ∫ z in Ioi (1 : ℝ), (1 / 2) * (2 * Real.exp (-(z * 2))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
      have hw : rrThresholdWait z = 0 := max_eq_right (sub_nonpos.mpr hz.le)
      simp only [smul_eq_mul, one_mul, hw, zero_add, ← Real.exp_add]
      ring_nf
    have hscale : ∫ z : ℝ in Ioi 1, 2 * Real.exp (-(z * 2)) = Real.exp (-2) := by
      rw [integral_const_mul,
        integral_comp_mul_right_Ioi (fun x : ℝ => Real.exp (-x)) 1 two_pos,
        one_mul, integral_exp_neg_Ioi (2 : ℝ)]
      ring
    rw [hcongr, integral_const_mul, hscale]
  rw [h_lo, h_hi]
  ring

/-- Counterexample showing that for $K = 1$, $\mu = 1$, $\theta_1 = 1/2$, $\tau = 1$, and
$\epsilon = 1/2$ under `expMeasure 1`, coupling $w(\tilde{Y}_0)$ with $\tilde{Y}_M$ yields a
strictly smaller (and hence unequal) epoch Laplace transform than the independent-boundary
geometric-sum formula. -/
theorem errata_thm2_rr_laplace_counterexample :
    let ε : ℝ := 1 / 2
    let bInit := ∫ z, Real.exp (-rrThresholdWait z) ∂(expMeasure 1)
    let bFinal := ∫ z, Real.exp (-z) ∂(expMeasure 1)
    let stepFactor := ∫ z, Real.exp (-(rrThresholdWait z + z)) ∂(expMeasure 1)
    ((1 - ε) * stepFactor) / (1 - ε * stepFactor) <
      ((1 - ε) * (bInit * bFinal)) / (1 - ε * stepFactor) ∧
    ((1 - ε) * (bInit * bFinal)) / (1 - ε * stepFactor) ≠
      ((1 - ε) * stepFactor) / (1 - ε * stepFactor) := by
  dsimp only
  rw [integral_exp_neg_rrThresholdWait, integral_exp_neg_id_expMeasure_one,
    integral_exp_neg_rrThresholdWait_add]
  have hexp1_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hexp2_pos : 0 < Real.exp (-2) := Real.exp_pos _
  have hden_pos : 0 < 1 - (1 / 2 : ℝ) * (Real.exp (-1) - (1 / 2) * Real.exp (-2)) := by
    linarith
  have hnum_lt : (1 - (1 / 2 : ℝ)) * (Real.exp (-1) - (1 / 2) * Real.exp (-2)) <
      (1 - (1 / 2 : ℝ)) * (2 * Real.exp (-1) * (1 / 2)) := by
    linarith
  have hlt := div_lt_div_of_pos_right hnum_lt hden_pos
  exact ⟨hlt, ne_of_gt hlt⟩

/-- Repaired geometric series identity for independent initial and final boundary factors:
summing $\epsilon^r (1 - \epsilon) B_{\mathrm{init}} B_{\mathrm{final}} A^r$ over $r \in \mathbb{N}$
yields $((1 - \epsilon) B_{\mathrm{init}} B_{\mathrm{final}}) / (1 - \epsilon A)$ whenever
$|\epsilon A| < 1$. -/
theorem errata_thm2_rr_laplace_repair {ε B_init B_final A : ℝ} (hεA : |ε * A| < 1) :
    ∑' r : ℕ, ε ^ r * (1 - ε) * (B_init * B_final * A ^ r) =
      ((1 - ε) * B_init * B_final) / (1 - ε * A) := by
  have hterm : (fun r : ℕ => ε ^ r * (1 - ε) * (B_init * B_final * A ^ r)) =
      (fun r : ℕ => ((1 - ε) * B_init * B_final) * (ε * A) ^ r) := by
    funext r
    rw [mul_pow]
    ring
  rw [hterm, tsum_mul_left, tsum_geometric_of_abs_lt_one hεA, div_eq_mul_inv]

/-- Initial waiting-time Laplace factor $\mathbb{E}[e^{-2\theta_k w(\tilde{Y}_0)}]$ for
process `k` under the independent-boundary Round-Robin model (eq. (81)). -/
noncomputable def rrTrueInitWaitLaplace {K : ℕ} (sys : MultiProcessOUSystem K)
    (w : ℝ → ℝ) (k : Fin K) : ℝ :=
  ∫ z in Set.Ioi (0 : ℝ),
    Real.exp (-2 * sys.θ k * w z) * ProbabilityTheory.gammaPDFReal K sys.μ z

/-- Definitional expansion of `rrTrueInitWaitLaplace`. -/
theorem rrTrueInitWaitLaplace_def {K : ℕ} (sys : MultiProcessOUSystem K)
    (w : ℝ → ℝ) (k : Fin K) :
    rrTrueInitWaitLaplace sys w k =
      ∫ z in Set.Ioi (0 : ℝ),
        Real.exp (-2 * sys.θ k * w z) * ProbabilityTheory.gammaPDFReal K sys.μ z := by
  rw [rrTrueInitWaitLaplace]

/-- Independent-boundary Round-Robin epoch Laplace transform
$\frac{(1 - \epsilon)\,\mathbb{E}[e^{-2\theta_k w(\tilde{Y}_0)}]\,(\mu / (\mu + 2\theta_k))^K}
{1 - \epsilon A_k(w)}$ (eq. (81)). -/
noncomputable def rrTrueEpochLaplace {K : ℕ} (sys : MultiProcessOUSystem K)
    (w : ℝ → ℝ) (k : Fin K) : ℝ :=
  ((1 - sys.ε) * rrTrueInitWaitLaplace sys w k * (sys.μ / (sys.μ + 2 * sys.θ k)) ^ K) /
    (1 - sys.ε * rrPolicyRoundLaplace sys w k)

/-- Definitional expansion of `rrTrueEpochLaplace`. -/
theorem rrTrueEpochLaplace_def {K : ℕ} (sys : MultiProcessOUSystem K)
    (w : ℝ → ℝ) (k : Fin K) :
    rrTrueEpochLaplace sys w k =
      ((1 - sys.ε) * rrTrueInitWaitLaplace sys w k * (sys.μ / (sys.μ + 2 * sys.θ k)) ^ K) /
        (1 - sys.ε * rrPolicyRoundLaplace sys w k) := by
  rw [rrTrueEpochLaplace]

/-- Concrete single-process OU system with $\mu = 1$, $f_{\max} = 1$, $\epsilon = 1/2$,
$\theta_0 = 1/2$, and $\sigma_0 = 1$. -/
noncomputable def singleProcessOUSystem : MultiProcessOUSystem 1 where
  μ := 1
  fmax := 1
  ε := 1 / 2
  θ := ![1 / 2]
  σ := ![1]
  hK := by norm_num
  hμ := by norm_num
  hfmax := by norm_num
  hε_nonneg := by norm_num
  hε_lt_one := by norm_num
  hθ := fun k ↦ by fin_cases k; norm_num
  hσ := fun k ↦ by fin_cases k; norm_num

/-- Service rate $\mu = 1$ of `singleProcessOUSystem`. -/
@[simp]
theorem singleProcessOUSystem_μ : singleProcessOUSystem.μ = 1 := by
  simp [singleProcessOUSystem]

/-- Maximum sampling rate $f_{\max} = 1$ of `singleProcessOUSystem`. -/
@[simp]
theorem singleProcessOUSystem_fmax : singleProcessOUSystem.fmax = 1 := by
  simp [singleProcessOUSystem]

/-- Erasure probability $\epsilon = 1/2$ of `singleProcessOUSystem`. -/
@[simp]
theorem singleProcessOUSystem_ε : singleProcessOUSystem.ε = 1 / 2 := by
  simp [singleProcessOUSystem]

/-- Drift rate $\theta_0 = 1/2$ of `singleProcessOUSystem`. -/
@[simp]
theorem singleProcessOUSystem_θ_zero : singleProcessOUSystem.θ 0 = 1 / 2 := by
  simp [singleProcessOUSystem]

/-- Volatility $\sigma_0 = 1$ of `singleProcessOUSystem`. -/
@[simp]
theorem singleProcessOUSystem_σ_zero : singleProcessOUSystem.σ 0 = 1 := by
  simp [singleProcessOUSystem]

/-- Non-vacuity of `MultiProcessOUSystem` for `K = 1` and `K = 2`. -/
theorem multiProcessOUSystem_nonvacuous :
    Nonempty (MultiProcessOUSystem 1) ∧ Nonempty (MultiProcessOUSystem 2) :=
  ⟨⟨singleProcessOUSystem⟩, ⟨twoProcessBenchmarkSystem⟩⟩

/-- Direct `MultiProcessOUSystem 1` counterexample showing that the coupled eqs. (87)–(89) RR
epoch Laplace transform `rrPolicyEpochLaplace` is strictly smaller than the independent-boundary
eq. (81) epoch Laplace transform `rrTrueEpochLaplace` at `K = 1`, `μ = 1`, `ε = 1/2`, `θ_0 = 1/2`,
and `τ = 1`. -/
theorem thm2_true_rr_laplace_ne_coupled :
    rrPolicyEpochLaplace singleProcessOUSystem (rrThresholdPolicy 1) 0 <
      rrTrueEpochLaplace singleProcessOUSystem (rrThresholdPolicy 1) 0 := by
  have hL : erlangLaplaceThreshold 1 singleProcessOUSystem.μ (singleProcessOUSystem.θ 0) 1 =
      ∫ z, Real.exp (-(rrThresholdWait z + z)) ∂(expMeasure 1) := by
    rw [← integral_Ioi_exp_rrThresholdPolicy_mul_gammaPDFReal singleProcessOUSystem.hK
      singleProcessOUSystem.hμ (singleProcessOUSystem.hθ 0) zero_le_one,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hpdf : ProbabilityTheory.gammaPDFReal 1 1 z = Real.exp (-z) := by
      simpa only [one_mul] using gammaPDFReal_one_eq_exp_neg (r := 1) hz
    have hw : rrThresholdPolicy 1 z = rrThresholdWait z := rfl
    simp only [Nat.cast_one, singleProcessOUSystem_μ, singleProcessOUSystem_θ_zero, hpdf, hw,
      smul_eq_mul, one_mul]
    ring_nf
  have hround : rrPolicyRoundLaplace singleProcessOUSystem (rrThresholdPolicy 1) 0 =
      ∫ z, Real.exp (-(rrThresholdWait z + z)) ∂(expMeasure 1) := by
    rw [rrPolicyRoundLaplace_threshold singleProcessOUSystem zero_le_one 0, hL]
  have hinit : rrTrueInitWaitLaplace singleProcessOUSystem (rrThresholdPolicy 1) 0 =
      ∫ z, Real.exp (-rrThresholdWait z) ∂(expMeasure 1) := by
    rw [rrTrueInitWaitLaplace,
      TauCeti.Probability.integral_expMeasure_eq_integral_Ioi zero_lt_one]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz ↦ ?_
    have hpdf : ProbabilityTheory.gammaPDFReal 1 1 z = Real.exp (-z) := by
      simpa only [one_mul] using gammaPDFReal_one_eq_exp_neg (r := 1) hz
    have hw : rrThresholdPolicy 1 z = rrThresholdWait z := rfl
    simp only [Nat.cast_one, singleProcessOUSystem_μ, singleProcessOUSystem_θ_zero, hpdf, hw,
      smul_eq_mul, one_mul]
    ring_nf
  have hfinal : (singleProcessOUSystem.μ /
      (singleProcessOUSystem.μ + 2 * singleProcessOUSystem.θ 0)) ^ 1 =
      ∫ z, Real.exp (-z) ∂(expMeasure 1) := by
    rw [integral_exp_neg_id_expMeasure_one, singleProcessOUSystem_μ, singleProcessOUSystem_θ_zero]
    norm_num
  rw [rrPolicyEpochLaplace_threshold singleProcessOUSystem zero_le_one 0,
    rrThresholdEpochLaplace_def, rrTrueEpochLaplace_def, hL, hround, hinit, hfinal,
    singleProcessOUSystem_ε]
  simpa only [mul_assoc] using errata_thm2_rr_laplace_counterexample.1

/-! ### 3. Exact `K = 1` cancellation restoring Theorem 2 optimality for all `ε ∈ [0, 1)` -/

private lemma rrPolicyRoundLaplace_mem_Icc {K : ℕ} (sys : MultiProcessOUSystem K)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) (k : Fin K) :
    0 ≤ rrPolicyRoundLaplace sys w k ∧ rrPolicyRoundLaplace sys w k ≤ 1 := by
  have hK : 0 < (K : ℝ) := Nat.cast_pos.mpr sys.hK
  have hint_w := integrableOn_exp_policy_mul_gammaPDFReal sys.hK sys.hμ (sys.hθ k) hw_meas hw_nonneg
  have hint_pdf := integrableOn_gammaPDFReal_Ioi sys.hK sys.hμ
  refine ⟨setIntegral_nonneg measurableSet_Ioi fun z _ ↦
      mul_nonneg (Real.exp_pos _).le
        (ProbabilityTheory.gammaPDFReal_nonneg hK sys.hμ z), ?_⟩
  have hle : rrPolicyRoundLaplace sys w k ≤
      ∫ z in Set.Ioi (0 : ℝ), ProbabilityTheory.gammaPDFReal K sys.μ z := by
    refine setIntegral_mono_on hint_w hint_pdf measurableSet_Ioi fun z hz ↦ ?_
    have hpdf0 := ProbabilityTheory.gammaPDFReal_nonneg (a := (K : ℝ)) (r := sys.μ)
      hK sys.hμ z
    exact mul_le_of_le_one_left hpdf0 (Real.exp_le_one_iff.mpr
      (by have hwz := hw_nonneg z (le_of_lt hz); have hθ := sys.hθ k; nlinarith [mem_Ioi.mp hz]))
  rwa [integral_Ioi_gammaPDFReal_eq_one sys.hK sys.hμ] at hle

/-- Exact single-process (`K = 1`) joint epoch Laplace expectation
$\mathbb{E}[e^{-2\theta_0 (Y_0 + \Gamma)}] =
\sum_{r=0}^{\infty} \epsilon^r (1 - \epsilon)\,\mathbb{E}[e^{-2\theta_0 (Y_0 + w(Y_0))}]\,
A_0(w)^r\,\mathbb{E}[e^{-2\theta_0 \tilde{\bar{Y}}}]$
accounting for the physical identity $Y_0 = \tilde{\underline{Y}}$ between the initial delivery
service time and the round service time determining the initial wait $w(Y_0)$. -/
noncomputable def rrExactSingleProcessJointLaplace (sys : MultiProcessOUSystem 1)
    (w : ℝ → ℝ) : ℝ :=
  ∑' r : ℕ, sys.ε ^ r * (1 - sys.ε) *
    (rrPolicyRoundLaplace sys w 0 * rrPolicyRoundLaplace sys w 0 ^ r *
      (∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ)))

/-- Definitional expansion of `rrExactSingleProcessJointLaplace`. -/
theorem rrExactSingleProcessJointLaplace_def (sys : MultiProcessOUSystem 1) (w : ℝ → ℝ) :
    rrExactSingleProcessJointLaplace sys w =
      ∑' r : ℕ, sys.ε ^ r * (1 - sys.ε) *
        (rrPolicyRoundLaplace sys w 0 * rrPolicyRoundLaplace sys w 0 ^ r *
          (∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ))) := by
  rw [rrExactSingleProcessJointLaplace]

/-- Exact single-process (`K = 1`) expected cumulative cycle MSE obtained from the exact
single-cycle integral without assuming $Y_0 \perp \Gamma$. -/
noncomputable def rrExactSingleProcessCycleMSE (sys : MultiProcessOUSystem 1)
    (w : ℝ → ℝ) : ℝ :=
  ouStationaryVar (sys.θ 0) (sys.σ 0) *
    (rrPolicyEpochLen sys w -
      (1 / (2 * sys.θ 0)) *
        ((∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ)) -
          rrExactSingleProcessJointLaplace sys w))

/-- Definitional expansion of `rrExactSingleProcessCycleMSE`. -/
theorem rrExactSingleProcessCycleMSE_def (sys : MultiProcessOUSystem 1) (w : ℝ → ℝ) :
    rrExactSingleProcessCycleMSE sys w =
      ouStationaryVar (sys.θ 0) (sys.σ 0) *
        (rrPolicyEpochLen sys w -
          (1 / (2 * sys.θ 0)) *
            ((∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ)) -
              rrExactSingleProcessJointLaplace sys w)) := by
  rw [rrExactSingleProcessCycleMSE]

/-- Exact single-process (`K = 1`) long-term average sum MSE
$\mathbb{E}[\text{cycle MSE}] / \mathbb{E}[\Gamma]$ for Problem (71). -/
noncomputable def rrExactSingleProcessSumMSE (sys : MultiProcessOUSystem 1)
    (w : ℝ → ℝ) : ℝ :=
  rrExactSingleProcessCycleMSE sys w / rrPolicyEpochLen sys w

/-- Definitional expansion of `rrExactSingleProcessSumMSE`. -/
theorem rrExactSingleProcessSumMSE_def (sys : MultiProcessOUSystem 1) (w : ℝ → ℝ) :
    rrExactSingleProcessSumMSE sys w =
      rrExactSingleProcessCycleMSE sys w / rrPolicyEpochLen sys w := by
  rw [rrExactSingleProcessSumMSE]

/-- Exact `K = 1` joint Laplace cancellation identity: for every `MultiProcessOUSystem 1` (all
`ε ∈ [0, 1)`) and every measurable nonnegative round-waiting policy `w`, the exact joint
Laplace expectation equals `(μ / (μ + 2 θ_0)) * rrPolicyEpochLaplace sys w 0`. -/
theorem rrExactSingleProcessJointLaplace_eq (sys : MultiProcessOUSystem 1)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) :
    rrExactSingleProcessJointLaplace sys w =
      (sys.μ / (sys.μ + 2 * sys.θ 0)) * rrPolicyEpochLaplace sys w 0 := by
  obtain ⟨hA0, hA1⟩ := rrPolicyRoundLaplace_mem_Icc sys hw_meas hw_nonneg 0
  have hεA_nonneg : 0 ≤ sys.ε * rrPolicyRoundLaplace sys w 0 :=
    mul_nonneg sys.hε_nonneg hA0
  have hεA_lt : |sys.ε * rrPolicyRoundLaplace sys w 0| < 1 := by
    rw [abs_of_nonneg hεA_nonneg]
    calc
      sys.ε * rrPolicyRoundLaplace sys w 0 ≤ sys.ε * 1 :=
        mul_le_mul_of_nonneg_left hA1 sys.hε_nonneg
      _ < 1 := by linarith [sys.hε_lt_one]
  have hY : (∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ)) =
      sys.μ / (sys.μ + 2 * sys.θ 0) :=
    integral_exp_neg_mul_expMeasure sys.hμ (sys.hθ 0)
  have hterm :
      (fun r : ℕ ↦ sys.ε ^ r * (1 - sys.ε) *
        (rrPolicyRoundLaplace sys w 0 * rrPolicyRoundLaplace sys w 0 ^ r *
          (∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ)))) =
      (fun r : ℕ ↦ sys.ε ^ r * (1 - sys.ε) *
        (rrPolicyRoundLaplace sys w 0 * (sys.μ / (sys.μ + 2 * sys.θ 0)) *
          rrPolicyRoundLaplace sys w 0 ^ r)) := by
    funext r
    rw [hY]
    ring
  have hLap_def : rrPolicyEpochLaplace sys w 0 =
      ((1 - sys.ε) * rrPolicyRoundLaplace sys w 0) /
        (1 - sys.ε * rrPolicyRoundLaplace sys w 0) := rfl
  rw [rrExactSingleProcessJointLaplace_def, hterm, errata_thm2_rr_laplace_repair hεA_lt, hLap_def]
  ring

/-- Exact `K = 1` objective cancellation identity: for every `MultiProcessOUSystem 1` (all
`ε ∈ [0, 1)`) and every measurable nonnegative round-waiting policy `w`, the exact Problem (71)
long-term average sum MSE `rrExactSingleProcessSumMSE sys w` coincides identically with
`rrPolicySumMSE sys w`. -/
theorem rrExactSingleProcessSumMSE_eq_rrPolicySumMSE (sys : MultiProcessOUSystem 1)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z) :
    rrExactSingleProcessSumMSE sys w = rrPolicySumMSE sys w := by
  have hY : (∫ y, Real.exp (-2 * sys.θ 0 * y) ∂(expMeasure sys.μ)) =
      sys.μ / (sys.μ + 2 * sys.θ 0) :=
    integral_exp_neg_mul_expMeasure sys.hμ (sys.hθ 0)
  have hSum_def : rrPolicySumMSE sys w =
      (∑ k : Fin 1, ouStationaryVar (sys.θ k) (sys.σ k) *
        (rrPolicyEpochLen sys w -
          (1 / (2 * sys.θ k)) * (sys.μ / (sys.μ + 2 * sys.θ k)) *
            (1 - rrPolicyEpochLaplace sys w k))) /
        rrPolicyEpochLen sys w := rfl
  rw [rrExactSingleProcessSumMSE_def, rrExactSingleProcessCycleMSE_def,
    rrExactSingleProcessJointLaplace_eq sys hw_meas hw_nonneg, hY, hSum_def, Fin.sum_univ_one]
  congr 1
  ring

/-- Global optimality of the Theorem 2 threshold policy for the exact single-process (`K = 1`)
Problem (71) objective across all erasure probabilities `ε ∈ [0, 1)`: combining the exact
`K = 1` cancellation identity `rrExactSingleProcessSumMSE_eq_rrPolicySumMSE` with
`theorem_2_rr_optimal_threshold` shows that `rrThresholdPolicy (rrOptimalThreshold sys β_star)`
globally minimizes `rrExactSingleProcessSumMSE sys` with optimal value `β_star`. -/
theorem theorem_2_rr_exact_single_process_optimal (sys : MultiProcessOUSystem 1)
    {β_star : ℝ}
    (hβ_mem : β_star ∈ Set.Ico 0 (∑ k : Fin 1, ouStationaryVar (sys.θ k) (sys.σ k)))
    (hβ_root : rrDinkelbachOptimal sys β_star = 0)
    {w : ℝ → ℝ} (hw_meas : Measurable w) (hw_nonneg : ∀ z ≥ 0, 0 ≤ w z)
    (hw_int : IntegrableOn (fun z ↦ w z * ProbabilityTheory.gammaPDFReal 1 sys.μ z)
      (Set.Ioi 0))
    (hw_con : (1 : ℝ) / sys.fmax - (1 : ℝ) / sys.μ ≤ rrPolicyExpectedWait sys w) :
    rrExactSingleProcessSumMSE sys (rrThresholdPolicy (rrOptimalThreshold sys β_star)) ≤
      rrExactSingleProcessSumMSE sys w ∧
    rrExactSingleProcessSumMSE sys (rrThresholdPolicy (rrOptimalThreshold sys β_star)) =
      β_star := by
  have hstar_meas : Measurable (rrThresholdPolicy (rrOptimalThreshold sys β_star)) :=
    measurable_rrThresholdPolicy _
  have hstar_nonneg : ∀ z ≥ (0 : ℝ),
      0 ≤ rrThresholdPolicy (rrOptimalThreshold sys β_star) z :=
    fun z _ ↦ by rw [rrThresholdPolicy_def]; exact le_max_right _ _
  rw [rrExactSingleProcessSumMSE_eq_rrPolicySumMSE sys hstar_meas hstar_nonneg,
    rrExactSingleProcessSumMSE_eq_rrPolicySumMSE sys hw_meas hw_nonneg]
  have hw_con' : ((1 : ℕ) : ℝ) / sys.fmax - ((1 : ℕ) : ℝ) / sys.μ ≤
      rrPolicyExpectedWait sys w := by
    simpa only [Nat.cast_one] using hw_con
  exact (theorem_2_rr_optimal_threshold sys hβ_mem hβ_root hw_meas hw_nonneg
    (by simpa only [Nat.cast_one] using hw_int) hw_con').2

/-! ### 4. Algorithm 1 outer-bisection branch sign counterexample and repair -/

/-- Exact evaluation of the Round-Robin Dinkelbach auxiliary optimum
$\tilde{p}(1/2) = 2/3$ on `singleProcessOUSystem` ($K = 1$, $\mu = 1$, $f_{\max} = 1$,
$\epsilon = 1/2$, $\theta_0 = 1/2$, $\sigma_0 = 1$). -/
theorem rrDinkelbachOptimal_singleProcess_half :
    rrDinkelbachOptimal singleProcessOUSystem (1 / 2) = 2 / 3 := by
  have hLap0 : erlangLaplaceThreshold 1 1 (1 / 2) 0 = 1 / 2 := by
    rw [erlangLaplaceThreshold_zero]
    norm_num
  have hG0 : rrThresholdCurve singleProcessOUSystem 0 = 7 / 9 := by
    rw [rrThresholdCurve_def, Fin.sum_univ_one]
    simp only [singleProcessOUSystem_μ, singleProcessOUSystem_ε,
      singleProcessOUSystem_θ_zero, singleProcessOUSystem_σ_zero, ouStationaryVar_def,
      hLap0, mul_zero, Real.exp_zero]
    norm_num
  have hinv : thresholdInv (rrThresholdCurve singleProcessOUSystem) (1 / 2) = 0 :=
    thresholdInv_eq_zero_of_le (by rw [hG0]; norm_num)
  have hcon : rrConstraintThreshold singleProcessOUSystem = 0 :=
    rrConstraintThreshold_eq_zero_of_le singleProcessOUSystem (by simp)
  have hopt : rrOptimalThreshold singleProcessOUSystem (1 / 2) = 0 := by
    rw [rrOptimalThreshold_def, hinv, hcon, max_self]
  have hlen : rrThresholdEpochLen singleProcessOUSystem 0 = 2 := by
    rw [rrThresholdEpochLen_def]
    simp only [singleProcessOUSystem_μ, singleProcessOUSystem_ε, erlangTailWait_zero,
      Nat.cast_one]
    norm_num
  have hEpLap : rrThresholdEpochLaplace 1 (1 / 2) 1 (1 / 2) 0 = 1 / 3 := by
    rw [rrThresholdEpochLaplace_def, hLap0]
    norm_num
  have hMSE : rrThresholdTotalMSE singleProcessOUSystem 0 = 5 / 3 := by
    rw [rrThresholdTotalMSE_def, Fin.sum_univ_one, hlen]
    simp only [singleProcessOUSystem_μ, singleProcessOUSystem_ε,
      singleProcessOUSystem_θ_zero, singleProcessOUSystem_σ_zero, ouStationaryVar_def,
      hEpLap]
    norm_num
  rw [rrDinkelbachOptimal_def, hopt, rrDinkelbachAux_def, hMSE, hlen]
  norm_num

private lemma bisectStep_eq (f : ℝ → ℝ) (ab : ℝ × ℝ) :
    bisectStep f ab =
      if 0 < f ((ab.1 + ab.2) / 2) then (ab.1, (ab.1 + ab.2) / 2)
      else ((ab.1 + ab.2) / 2, ab.2) :=
  rfl

/-- General Algorithm 1 (`\label{alg:Thm2}`, lines 718–723; Remark 7, lines 678–680)
outer-bisection branch sign failure and repair: because `rrDinkelbachOptimal sys` is strictly
decreasing on `[0, V_max)` (`strictAntiOn_rrDinkelbachOptimal`), for any system `sys` and any
root `β_star ∈ [0, V_max)` of `rrDinkelbachOptimal sys`,
1. the repaired negated update `bisectStep (fun β ↦ -rrDinkelbachOptimal sys β) (0, V_max)`
   always retains `β_star`;
2. the literal Algorithm 1 update `bisectStep (rrDinkelbachOptimal sys) (0, V_max)` discards
   `β_star` whenever `β_star ≠ V_max / 2`. -/
theorem errata_alg1_outer_bisection_general {K : ℕ} (sys : MultiProcessOUSystem K)
    {β_star : ℝ}
    (hβ_mem : β_star ∈ Set.Ico 0 (∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)))
    (hβ_root : rrDinkelbachOptimal sys β_star = 0) :
    let V_max := ∑ k : Fin K, ouStationaryVar (sys.θ k) (sys.σ k)
    β_star ∈ Set.Icc
      (bisectStep (fun β ↦ -rrDinkelbachOptimal sys β) (0, V_max)).1
      (bisectStep (fun β ↦ -rrDinkelbachOptimal sys β) (0, V_max)).2 ∧
    (β_star ≠ V_max / 2 →
      β_star ∉ Set.Icc
        (bisectStep (rrDinkelbachOptimal sys) (0, V_max)).1
        (bisectStep (rrDinkelbachOptimal sys) (0, V_max)).2) := by
  intro V_max
  have hV_pos : 0 < V_max := lt_of_le_of_lt hβ_mem.1 hβ_mem.2
  have hmid_mem : V_max / 2 ∈ Set.Ico (0 : ℝ) V_max := ⟨by linarith, by linarith⟩
  have hmid_eq : ((0 : ℝ) + V_max) / 2 = V_max / 2 := by ring
  have hanti := strictAntiOn_rrDinkelbachOptimal sys
  refine ⟨?_, ?_⟩
  · rw [bisectStep_eq]
    dsimp only
    rw [hmid_eq]
    split_ifs with hneg
    · have hlt_zero : rrDinkelbachOptimal sys (V_max / 2) < 0 := by linarith
      have hle_mid : β_star ≤ V_max / 2 := by
        by_contra hgt
        push Not at hgt
        have hlt := hanti hmid_mem hβ_mem hgt
        linarith
      exact ⟨hβ_mem.1, hle_mid⟩
    · have hge_zero : 0 ≤ rrDinkelbachOptimal sys (V_max / 2) := by linarith
      have hmid_le : V_max / 2 ≤ β_star := by
        by_contra hlt
        push Not at hlt
        have hlt' := hanti hβ_mem hmid_mem hlt
        linarith
      exact ⟨hmid_le, hβ_mem.2.le⟩
  · intro hne
    rw [bisectStep_eq]
    dsimp only
    rw [hmid_eq]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hneg : rrDinkelbachOptimal sys (V_max / 2) < 0 := by
        have h := hanti hβ_mem hmid_mem hlt
        linarith
      split_ifs with hpos
      · linarith
      · intro hmem
        linarith [hmem.1]
    · have hpos : 0 < rrDinkelbachOptimal sys (V_max / 2) := by
        have h := hanti hmid_mem hβ_mem hgt
        linarith
      split_ifs
      intro hmem
      linarith [hmem.2]

/-- Concrete unconditional counterexample for Algorithm 1 (`\label{alg:Thm2}`, lines 718–723):
on `singleProcessOUSystem` ($V_{\max} = 1$), $\tilde{p}(1/2) = 2/3 > 0$, so the unique
Dinkelbach root $\beta^* \in [0, 1)$ satisfies $\beta^* > 1/2$; the literal Algorithm 1 outer
bisection step returns $(0, 1/2)$ and discards $\beta^*$, whereas the repaired negated step
returns $(1/2, 1)$ and retains $\beta^*$. -/
theorem errata_alg1_outer_bisection_counterexample :
    let V_max :=
      ∑ k : Fin 1, ouStationaryVar (singleProcessOUSystem.θ k) (singleProcessOUSystem.σ k)
    let res_lit := bisectStep (rrDinkelbachOptimal singleProcessOUSystem) (0, V_max)
    let res_rep := bisectStep (fun β ↦ -rrDinkelbachOptimal singleProcessOUSystem β) (0, V_max)
    ∃ β_star ∈ Set.Ico 0 V_max,
      rrDinkelbachOptimal singleProcessOUSystem β_star = 0 ∧
      res_lit = (0, 1 / 2) ∧ res_rep = (1 / 2, 1) ∧
      β_star ∉ Set.Icc res_lit.1 res_lit.2 ∧
      β_star ∈ Set.Icc res_rep.1 res_rep.2 := by
  intro V_max res_lit res_rep
  have hV : V_max = 1 := by
    dsimp only [V_max]
    rw [Fin.sum_univ_one, ouStationaryVar_def, singleProcessOUSystem_θ_zero,
      singleProcessOUSystem_σ_zero]
    norm_num
  obtain ⟨β_star, hβ_mem, hβ_root⟩ :=
    (existsUnique_rrDinkelbachRoot singleProcessOUSystem).exists
  have hmid : ((0 : ℝ) + 1) / 2 = 1 / 2 := by norm_num
  have hres_lit : res_lit = (0, 1 / 2) := by
    dsimp only [res_lit]
    rw [bisectStep_eq]
    simp only [hV, hmid, rrDinkelbachOptimal_singleProcess_half]
    norm_num
  have hres_rep : res_rep = (1 / 2, 1) := by
    dsimp only [res_rep]
    rw [bisectStep_eq]
    simp only [hV, hmid, rrDinkelbachOptimal_singleProcess_half]
    norm_num
  have hβ_ne : β_star ≠ V_max / 2 := by
    intro heq
    rw [hV] at heq
    rw [heq, rrDinkelbachOptimal_singleProcess_half] at hβ_root
    norm_num at hβ_root
  obtain ⟨hrep, hlit⟩ :=
    errata_alg1_outer_bisection_general singleProcessOUSystem hβ_mem hβ_root
  exact ⟨β_star, hβ_mem, hβ_root, hres_lit, hres_rep, hlit hβ_ne, hrep⟩

end Papers.arxiv_2303_13485
