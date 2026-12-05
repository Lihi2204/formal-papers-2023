module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Matthew Jacobs, Lekha Patel, Anirban
   Bhattacharya, Debdeep Pati, "Memory Efficient And Minimax Distribution Estimation Under
   Wasserstein Distance Using Bayesian Histograms", arXiv:2307.10099,
   https://arxiv.org/abs/2307.10099. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2307_10099.BayesianHistogram
public import Papers.arxiv_2307_10099.CentralContraction
public import Papers.arxiv_2307_10099.FrequentistRate
public import Papers.arxiv_2307_10099.MemoryEfficiency
public import Papers.arxiv_2307_10099.UnitCube

/-! # Posterior Contraction Around the True Distribution (Theorem 3)

This module formalizes Theorem 3 (`concludingTheoremDwasser`, `4ddim_bayes_hist.tex:154-185`,
`appendix.tex:316-353`) of `arXiv:2307.10099v1` under standard Lean axioms, together with
intended-domain joint non-vacuity instantiations across all three dimension regimes:

- `epsilonThreshold`: the posterior contraction threshold $\epsilon_n(d, v)$ in the three regimes
  $d < 2v$, $d = 2v$, and $d > 2v$.
- `posterior_true_ball_le_split`: the triangle-inequality and union-bound decomposition of the
  posterior tail probability around the true distribution $P_0$.
- `concludingTheoremDwasser_l1`: $L^1$ posterior contraction
  $\mathbb{E}_{P_0}[\Pi_n(\{P \in \mathcal{P}_d \mid W_v(P_0, P) \ge \epsilon_n(d, v)\})] \to 0$.
- `concludingTheoremDwasser`: Theorem 3, convergence in $P_0$-probability
  $\Pi_n(\{P \in \mathcal{P}_d \mid W_v(P_0, P) \ge \epsilon_n(d, v)\}) \xrightarrow{P_0} 0$.
- `nonvacuity_lowDim`, `nonvacuity_criticalDim`, `nonvacuity_highDim`: joint instantiations of
  Theorems 1, 2, and 3 on the canonical uniform distribution `unitCubeVolume d p` over the infinite
  product i.i.d. sample space in the regimes $d < 2v$, $d = 2v$, and $d > 2v$.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_10099

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators

/-! ### 1. Posterior contraction rate sequence $\epsilon_n(d, v)$ -/

/-- Posterior contraction threshold $\epsilon_n(d, v)$ around the true distribution $P_0$ in
Theorem 3:
- $C_7 n^{-1/(2v)} \log^{\gamma/v}(n)$ when $d < 2v$,
- $C_8 n^{-1/(2v)} \log^{(1+\gamma)/v}(n)$ when $d = 2v$,
- $C_9 n^{-1/d} \log^{\gamma/v}(n)$ when $d > 2v$. -/
def epsilonThreshold (d : ℕ) (v γ C₇ C₈ C₉ : ℝ) (n : ℕ) : ℝ :=
  if (d : ℝ) < 2 * v then
    C₇ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v)
  else if (d : ℝ) = 2 * v then
    C₈ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v)
  else
    C₉ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v)

theorem epsilonThreshold_def (d : ℕ) (v γ C₇ C₈ C₉ : ℝ) :
    epsilonThreshold d v γ C₇ C₈ C₉ = fun n : ℕ ↦
      if (d : ℝ) < 2 * v then
        C₇ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v)
      else if (d : ℝ) = 2 * v then
        C₈ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v)
      else
        C₉ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v) := by
  rfl

@[simp]
theorem epsilonThreshold_eq_tauThreshold (d : ℕ) (v γ C₇ C₈ C₉ : ℝ) (n : ℕ) :
    epsilonThreshold d v γ C₇ C₈ C₉ n = tauThreshold d v γ C₇ C₈ C₉ n := by
  rw [epsilonThreshold_def, tauThreshold_def]

theorem epsilonThreshold_of_lt {d : ℕ} {v γ C₇ C₈ C₉ : ℝ} (h : (d : ℝ) < 2 * v) (n : ℕ) :
    epsilonThreshold d v γ C₇ C₈ C₉ n =
      C₇ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ (γ / v) := by
  rw [epsilonThreshold_eq_tauThreshold, tauThreshold_of_lt h]

theorem epsilonThreshold_of_eq {d : ℕ} {v γ C₇ C₈ C₉ : ℝ} (h : (d : ℝ) = 2 * v) (n : ℕ) :
    epsilonThreshold d v γ C₇ C₈ C₉ n =
      C₈ * (n : ℝ) ^ (-(1 / (2 * v))) * Real.log (n : ℝ) ^ ((1 + γ) / v) := by
  rw [epsilonThreshold_eq_tauThreshold, tauThreshold_of_eq h]

theorem epsilonThreshold_of_gt {d : ℕ} {v γ C₇ C₈ C₉ : ℝ} (h : 2 * v < (d : ℝ)) (n : ℕ) :
    epsilonThreshold d v γ C₇ C₈ C₉ n =
      C₉ * (n : ℝ) ^ (-(1 / (d : ℝ))) * Real.log (n : ℝ) ^ (γ / v) := by
  rw [epsilonThreshold_eq_tauThreshold, tauThreshold_of_gt h]

theorem epsilonThreshold_pos {d : ℕ} {v γ C₇ C₈ C₉ : ℝ} {n : ℕ} (hn : 2 ≤ n)
    (hC₇ : (d : ℝ) < 2 * v → 0 < C₇) (hC₈ : (d : ℝ) = 2 * v → 0 < C₈)
    (hC₉ : 2 * v < (d : ℝ) → 0 < C₉) :
    0 < epsilonThreshold d v γ C₇ C₈ C₉ n := by
  rw [epsilonThreshold_eq_tauThreshold]
  exact tauThreshold_pos hn hC₇ hC₈ hC₉

theorem tauThreshold_le_half_epsilonThreshold {d : ℕ} {v γ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ} {n : ℕ}
    (hn : 1 ≤ n) (h7 : 2 * C₄ ≤ C₇) (h8 : 2 * C₅ ≤ C₈) (h9 : 2 * C₆ ≤ C₉) :
    tauThreshold d v γ C₄ C₅ C₆ n ≤ epsilonThreshold d v γ C₇ C₈ C₉ n / 2 := by
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  rcases lt_trichotomy (d : ℝ) (2 * v) with hlt | heq | hgt
  · rw [tauThreshold_of_lt hlt, epsilonThreshold_of_lt hlt, mul_div_right_comm, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_nn _))
      (Real.rpow_nonneg hlog_nn _)
  · rw [tauThreshold_of_eq heq, epsilonThreshold_of_eq heq, mul_div_right_comm, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_nn _))
      (Real.rpow_nonneg hlog_nn _)
  · rw [tauThreshold_of_gt hgt, epsilonThreshold_of_gt hgt, mul_div_right_comm, mul_div_right_comm]
    refine mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hn_nn _))
      (Real.rpow_nonneg hlog_nn _)

/-! ### 2. Measurability and triangle-inequality splitting -/

/-- Joint Borel measurability of the posterior Wasserstein tail probability around a fixed
distribution $P_0 \in \mathcal{P}_d$ as a function of the sample $Y = (Y_1, \dots, Y_n)$. -/
theorem measurable_posterior_true_ball_prob
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {b : ℕ} (hb : 1 ≤ b)
    {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j) (v ε : ℝ) (P₀ : ProbSpace d p) (n : ℕ) :
    Measurable fun Y : Fin n → UnitCube d p ↦
      (posteriorHistogramMeasure d p hb α Y).real
        {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P} := by
  let _ : IsMarkovKernel (posteriorSimplexKernel d p hb α n) :=
    isMarkovKernel_posteriorSimplexKernel d p hb hα n
  let T : Set ((Fin n → UnitCube d p) × EuclideanSpace ℝ (GridIdx d b)) :=
    {z | ε ≤ wassersteinDist d p v P₀ (psiMap d p b hb z.2)}
  have hT : MeasurableSet T := measurableSet_Ici.preimage <|
    (measurable_wassersteinDist d p v).comp
      (measurable_const.prodMk ((measurable_psiMap d p b hb).comp measurable_snd))
  have hfun :
      (fun Y : Fin n → UnitCube d p ↦
        (posteriorHistogramMeasure d p hb α Y).real
          {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P}) =
        fun Y ↦ (posteriorSimplexKernel d p hb α n Y (Prod.mk Y ⁻¹' T)).toReal := by
    ext Y
    have hB : MeasurableSet {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P} :=
      measurableSet_Ici.preimage ((measurable_wassersteinDist d p v).comp
        (measurable_const.prodMk measurable_id))
    rw [Measure.real_def, posteriorHistogramMeasure_apply d p hb α Y hB,
      posteriorSimplexKernel_apply]
    rfl
  rw [hfun]
  exact (Kernel.measurable_kernel_prodMk_left hT).ennreal_toReal

/-- Pointwise triangle-inequality decomposition of the posterior tail probability around $P_0$:
for every sample $Y$,
$\Pi_n(W_v(P_0, P) \ge \epsilon \mid Y) \le \mathbf{1}_{W_v(P_0, \bar{P}_n) \ge \epsilon/2}
+ \Pi_n(W_v(P, \bar{P}_n) \ge \epsilon/2 \mid Y)$. -/
theorem posterior_true_ball_le_split
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] {v : ℝ} (hv : 1 ≤ v)
    {b : ℕ} (hb : 1 ≤ b) {α : GridIdx d b → ℝ} (hα : ∀ j, 0 < α j)
    (P₀ : ProbSpace d p) (ε : ℝ) {n : ℕ} (Y : Fin n → UnitCube d p) :
    (posteriorHistogramMeasure d p hb α Y).real
        {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P} ≤
      (Set.indicator {Y' : Fin n → UnitCube d p |
          ε / 2 ≤ wassersteinDist d p v P₀ (posteriorMeanHistogram d p hb α Y')}
        (fun _ ↦ (1 : ℝ)) Y) +
      (posteriorHistogramMeasure d p hb α Y).real
        {P : ProbSpace d p |
          ε / 2 ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb α Y)} := by
  let _ : IsProbabilityMeasure (posteriorHistogramMeasure d p hb α Y) :=
    isProbabilityMeasure_posteriorHistogramMeasure d p hb hα Y
  by_cases hbar : ε / 2 ≤ wassersteinDist d p v P₀ (posteriorMeanHistogram d p hb α Y)
  · rw [Set.indicator_of_mem hbar]
    have hle1 : (posteriorHistogramMeasure d p hb α Y).real
        {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P} ≤ 1 := by
      rw [Measure.real_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    linarith [measureReal_nonneg (μ := posteriorHistogramMeasure d p hb α Y)
      (s := {P : ProbSpace d p |
        ε / 2 ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb α Y)})]
  · rw [Set.indicator_of_notMem hbar, zero_add]
    refine measureReal_mono fun P hP ↦ ?_
    have htri := wassersteinDist_triangle d p hv P₀ (posteriorMeanHistogram d p hb α Y) P
    have hcomm := wassersteinDist_comm d p v (posteriorMeanHistogram d p hb α Y) P
    change ε / 2 ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb α Y)
    change ε ≤ wassersteinDist d p v P₀ P at hP
    linarith

private lemma tendsto_frequentistRate_div_epsilonThreshold
    {d : ℕ} {v γ C₇ C₈ C₉ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₇ : (d : ℝ) < 2 * v → 0 < C₇) (hC₈ : (d : ℝ) = 2 * v → 0 < C₈)
    (hC₉ : 2 * v < (d : ℝ) → 0 < C₉) :
    Tendsto (fun n : ℕ ↦ frequentistRate d v n / epsilonThreshold d v γ C₇ C₈ C₉ n)
      atTop (nhds 0) := by
  have hv_pos : 0 < v := zero_lt_one.trans_le hv
  have hγv_pos : 0 < γ / v := div_pos (by linarith) hv_pos
  have hlog_neg : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) ^ (-(γ / v))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hγv_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  rcases lt_trichotomy (d : ℝ) (2 * v) with hlt | heq | hgt
  · have hC_pos : 0 < C₇ := hC₇ hlt
    have hlim : Tendsto (fun n : ℕ ↦ C₇⁻¹ * Real.log (n : ℝ) ^ (-(γ / v))) atTop (nhds 0) := by
      simpa using hlog_neg.const_mul C₇⁻¹
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [frequentistRate_apply, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h),
      epsilonThreshold_of_lt hlt, Real.rpow_neg hlog_pos.le]
    have hnr_ne : (n : ℝ) ^ (-(1 / (2 * v))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hlr_ne : Real.log (n : ℝ) ^ (γ / v) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    field_simp [hC_pos.ne', hnr_ne, hlr_ne]
  · have hC_pos : 0 < C₈ := hC₈ heq
    have hlim : Tendsto (fun n : ℕ ↦ C₈⁻¹ * Real.log (n : ℝ) ^ (-(γ / v))) atTop (nhds 0) := by
      simpa using hlog_neg.const_mul C₈⁻¹
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [frequentistRate_apply, ite_eq_right_iff.mpr (fun h ↦ absurd heq h.ne),
      ite_eq_left_iff.mpr (fun h ↦ absurd heq h), epsilonThreshold_of_eq heq,
      show (1 + γ) / v = 1 / v + γ / v by ring, Real.rpow_add hlog_pos, Real.rpow_neg hlog_pos.le]
    have hnr_ne : (n : ℝ) ^ (-(1 / (2 * v))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hl1_ne : Real.log (n : ℝ) ^ (1 / v) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    have hlγ_ne : Real.log (n : ℝ) ^ (γ / v) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    field_simp [hC_pos.ne', hnr_ne, hl1_ne, hlγ_ne]
  · have hC_pos : 0 < C₉ := hC₉ hgt
    have hlim : Tendsto (fun n : ℕ ↦ C₉⁻¹ * Real.log (n : ℝ) ^ (-(γ / v))) atTop (nhds 0) := by
      simpa using hlog_neg.const_mul C₉⁻¹
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    rw [frequentistRate_apply, ite_eq_right_iff.mpr (fun h ↦ absurd hgt (not_lt.mpr h.le)),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hgt.ne'),
      epsilonThreshold_of_gt hgt, Real.rpow_neg hlog_pos.le]
    have hnr_ne : (n : ℝ) ^ (-(1 / (d : ℝ))) ≠ 0 := (Real.rpow_pos_of_pos hn_pos _).ne'
    have hlr_ne : Real.log (n : ℝ) ^ (γ / v) ≠ 0 := (Real.rpow_pos_of_pos hlog_pos _).ne'
    field_simp [hC_pos.ne', hnr_ne, hlr_ne]

private lemma pos_constants_seven_eight_nine {d : ℕ} {p : ℝ≥0∞} (hd : 1 ≤ d)
    {v C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ}
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hC₄ : (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄)
    (hC₅ : (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅)
    (hC₆ : (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆)
    (hC₇ : 2 * C₄ ≤ C₇) (hC₈ : 2 * C₅ ≤ C₈) (hC₉ : 2 * C₆ ≤ C₉) :
    ((d : ℝ) < 2 * v → 0 < C₇) ∧ ((d : ℝ) = 2 * v → 0 < C₈) ∧ (2 * v < (d : ℝ) → 0 < C₉) := by
  have h2_pos : 0 < (2 : ℝ) ^ (1 / v) := Real.rpow_pos_of_pos (by norm_num) _
  have hdp_pos : 0 < (d : ℝ) ^ (1 / p.toReal) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hd) _
  refine ⟨fun hlt ↦ by
      have h4 : 0 < C₄ := (mul_pos (mul_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos ((C1Min_pos hlt).trans_le hC₁) _)) h2_pos) hdp_pos).trans hC₄
      linarith,
    fun _ ↦ by
      have h5 : 0 < C₅ := (mul_pos (mul_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos ((C2Min_pos hd).trans_le hC₂) _)) h2_pos) hdp_pos).trans hC₅
      linarith,
    fun hgt ↦ by
      have h6 : 0 < C₆ := (mul_pos (mul_pos (mul_pos (by norm_num)
        (Real.rpow_pos_of_pos ((C3Min_pos hgt).trans_le hC₃) _)) h2_pos) hdp_pos).trans hC₆
      linarith⟩

/-! ### 3. Theorem 3: Posterior contraction around $P_0$ in $L^1$ and in probability -/

/-- $L^1$ posterior contraction around the true distribution $P_0 \in \mathcal{P}_d$:
under the hypotheses of Theorem 3,
$\mathbb{E}_{P_0}[\Pi_n(\{P \in \mathcal{P}_d \mid W_v(P_0, P) \ge \epsilon_n(d, v)\})] \to 0$
as $n \to \infty$. -/
theorem concludingTheoremDwasser_l1
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hC₄ : (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄)
    (hC₅ : (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅)
    (hC₆ : (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆)
    (hC₇ : 2 * C₄ ≤ C₇) (hC₈ : 2 * C₅ ≤ C₈) (hC₉ : 2 * C₆ ≤ C₉)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα : ∀ n j, 0 < α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hind : ∀ n, iIndepFun (Y n) μ)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    Tendsto
      (fun n : ℕ ↦
        ∫ ω, (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            epsilonThreshold d v γ C₇ C₈ C₉ n ≤ wassersteinDist d p v P₀ P} ∂μ)
      atTop (nhds 0) := by
  rcases pos_constants_seven_eight_nine hd hC₁ hC₂ hC₃ hC₄ hC₅ hC₆ hC₇ hC₈ hC₉ with
    ⟨h7pos, h8pos, h9pos⟩
  obtain ⟨Cf, hCf, Nf, hfreq⟩ := asymptoticLe_iff.mp <|
    frequentistDwasser d p hp hd hv P₀ α (fun n j ↦ (hα n j).le) hα_bound Y hind hY
  have hterm1 : Tendsto
      (fun n : ℕ ↦ 2 * Cf * (frequentistRate d v n / epsilonThreshold d v γ C₇ C₈ C₉ n))
      atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_frequentistRate_div_epsilonThreshold hv hγ h7pos h8pos h9pos).const_mul (2 * Cf)
  have hterm2 := contractionAroundCentralEstimatorDwasser d p hp hd hv hγ hC₁ hC₂ hC₃ hC₄ hC₅ hC₆
    P₀ α hα Y hY
  have hsum_tendsto : Tendsto
      (fun n : ℕ ↦
        2 * Cf * (frequentistRate d v n / epsilonThreshold d v γ C₇ C₈ C₉ n) +
        ∫ ω, (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            tauThreshold d v γ C₄ C₅ C₆ n ≤
              wassersteinDist d p v P
                (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
                  (fun t ↦ Y n t ω))} ∂μ)
      atTop (nhds 0) := by
    simpa only [add_zero] using hterm1.add hterm2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tendsto
    (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ measureReal_nonneg) ?_
  filter_upwards [eventually_ge_atTop (max Nf 2)] with n hn
  have hnNf : Nf ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by omega
  have hY_meas : AEMeasurable (fun ω t ↦ Y n t ω) μ :=
    AEMeasurable.of_eval fun t ↦ (hY n t).aemeasurable
  let hb := one_le_bnSeq (knSeq d v) n
  let ε := epsilonThreshold d v γ C₇ C₈ C₉ n
  let τ := tauThreshold d v γ C₄ C₅ C₆ n
  have hε_pos : 0 < ε := epsilonThreshold_pos hn2 h7pos h8pos h9pos
  have hτ_le : τ ≤ ε / 2 := tauThreshold_le_half_epsilonThreshold hn1 hC₇ hC₈ hC₉
  let f : Ω → ℝ := fun ω ↦
    (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)).real
      {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P}
  let A : Set Ω := {ω | ε / 2 ≤
    wassersteinDist d p v P₀ (posteriorMeanHistogram d p hb (α n) (fun t ↦ Y n t ω))}
  let g₁ : Ω → ℝ := A.indicator (fun _ ↦ (1 : ℝ))
  let g₂ : Ω → ℝ := fun ω ↦
    (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)).real
      {P : ProbSpace d p |
        τ ≤ wassersteinDist d p v P (posteriorMeanHistogram d p hb (α n) (fun t ↦ Y n t ω))}
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound
      ((measurable_posterior_true_ball_prob d p hb (hα n) v ε P₀ n).comp_aemeasurable
        hY_meas).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    let _ : IsProbabilityMeasure (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)) :=
      isProbabilityMeasure_posteriorHistogramMeasure d p hb (hα n) _
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hW_meas : Measurable (fun y : Fin n → UnitCube d p ↦
      wassersteinDist d p v P₀ (posteriorMeanHistogram d p hb (α n) y)) :=
    (measurable_wassersteinDist d p v).comp
      (measurable_const.prodMk (measurable_posteriorMeanHistogram d p hb (α n) n))
  have hW_int : Integrable (fun ω ↦
      wassersteinDist d p v P₀ (posteriorMeanHistogram d p hb (α n) (fun t ↦ Y n t ω))) μ :=
    (integrable_wasserstein_of_measurable d p hp hv P₀ (hY n)
      (posteriorMeanHistogram d p hb (α n)) (measurable_posteriorMeanHistogram d p hb (α n) n)).1
  have hA_null : NullMeasurableSet A μ := by
    have hA_pre : A = (fun ω t ↦ Y n t ω) ⁻¹'
        {y | ε / 2 ≤ wassersteinDist d p v P₀ (posteriorMeanHistogram d p hb (α n) y)} := rfl
    rw [hA_pre]
    exact hY_meas.nullMeasurable (measurableSet_Ici.preimage hW_meas)
  obtain ⟨A₀, hA₀_meas, hA_ae⟩ := hA_null
  have hg₁_ae : A₀.indicator (fun _ ↦ (1 : ℝ)) =ᵐ[μ] g₁ :=
    hA_ae.mono fun ω hω ↦ by
      change A₀.indicator (fun _ ↦ (1 : ℝ)) ω = A.indicator (fun _ ↦ (1 : ℝ)) ω
      by_cases h : ω ∈ A
      · simp [Set.indicator, h, hω.mp h]
      · simp [Set.indicator, h, mt hω.mpr h]
  have hg₁_int : Integrable g₁ μ :=
    ((integrable_const (1 : ℝ)).indicator hA₀_meas).congr hg₁_ae
  have hg₂_int : Integrable g₂ μ := by
    refine Integrable.of_bound
      ((measurable_posterior_ball_prob d p hb (hα n) v τ n).comp_aemeasurable
        hY_meas).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    let _ : IsProbabilityMeasure (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)) :=
      isProbabilityMeasure_posteriorHistogramMeasure d p hb (hα n) _
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hpt : ∀ ω, f ω ≤ g₁ ω + g₂ ω := fun ω ↦ by
    have hsplit := posterior_true_ball_le_split d p hv hb (hα n) P₀ ε (fun t ↦ Y n t ω)
    have hmono :
        (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            ε / 2 ≤ wassersteinDist d p v P
              (posteriorMeanHistogram d p hb (α n) (fun t ↦ Y n t ω))} ≤
        g₂ ω := by
      let _ : IsProbabilityMeasure (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)) :=
        isProbabilityMeasure_posteriorHistogramMeasure d p hb (hα n) _
      exact measureReal_mono fun P hP ↦ hτ_le.trans hP
    exact hsplit.trans (add_le_add le_rfl hmono)
  have hint_g₁ : ∫ ω, g₁ ω ∂μ = μ.real A := by
    rw [← integral_congr_ae hg₁_ae, integral_indicator hA₀_meas, setIntegral_const, smul_eq_mul,
      mul_one, measureReal_congr hA_ae.symm]
  have hmarkov : μ.real A ≤ 2 * Cf * (frequentistRate d v n / ε) := by
    have hmk := mul_meas_ge_le_integral_of_nonneg
      (Eventually.of_forall fun ω ↦ wassersteinDist_nonneg d p v P₀ _) hW_int (ε / 2)
    have h1 : μ.real A ≤
        (∫ ω, wassersteinDist d p v P₀
          (posteriorMeanHistogram d p hb (α n) (fun t ↦ Y n t ω)) ∂μ) / (ε / 2) :=
      (le_div_iff₀ (half_pos hε_pos)).mpr (by linarith)
    calc
      μ.real A ≤ (∫ ω, wassersteinDist d p v P₀
          (posteriorMeanHistogram d p hb (α n) (fun t ↦ Y n t ω)) ∂μ) / (ε / 2) := h1
      _ ≤ (Cf * frequentistRate d v n) / (ε / 2) :=
        div_le_div_of_nonneg_right (hfreq n hnNf) (half_pos hε_pos).le
      _ = 2 * Cf * (frequentistRate d v n / ε) := by ring
  calc
    ∫ ω, f ω ∂μ ≤ ∫ ω, (g₁ ω + g₂ ω) ∂μ := integral_mono hf_int (hg₁_int.add hg₂_int) hpt
    _ = (∫ ω, g₁ ω ∂μ) + (∫ ω, g₂ ω ∂μ) := integral_add hg₁_int hg₂_int
    _ = μ.real A + ∫ ω, g₂ ω ∂μ := by rw [hint_g₁]
    _ ≤ 2 * Cf * (frequentistRate d v n / ε) + ∫ ω, g₂ ω ∂μ := add_le_add hmarkov le_rfl

/-- Posterior contraction in probability around the true distribution $P_0 \in \mathcal{P}_d$
(Theorem 3): for i.i.d. samples $Y_1, \dots, Y_n \sim P_0$, resolution `knSeq d v`, $\gamma > 1$,
$\alpha_{\mathbf{j}, b_n} > 0$ satisfying `PriorTotalBound`, $1 \le p < \infty$, $1 \le v$,
$1 \le d$, and constants $C_1, \dots, C_9$ satisfying the stated inequalities,
$\Pi_n(\{P \in \mathcal{P}_d \mid W_v(P_0, P) \ge \epsilon_n(d, v)\}) \xrightarrow{P_0} 0$
in probability as $n \to \infty$. -/
theorem concludingTheoremDwasser
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ)
    (hC₁ : C1Min d v ≤ C₁) (hC₂ : C2Min d ≤ C₂) (hC₃ : C3Min d v ≤ C₃)
    (hC₄ : (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄)
    (hC₅ : (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅)
    (hC₆ : (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆)
    (hC₇ : 2 * C₄ ≤ C₇) (hC₈ : 2 * C₅ ≤ C₈) (hC₉ : 2 * C₆ ≤ C₉)
    (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα : ∀ n j, 0 < α n j)
    (hα_bound : PriorTotalBound d v (knSeq d v) α)
    (Y : ∀ n, Fin n → Ω → UnitCube d p)
    (hind : ∀ n, iIndepFun (Y n) μ)
    (hY : ∀ n (t : Fin n), HasLaw (Y n t) (P₀ : Measure (UnitCube d p)) μ) :
    TendstoInMeasure μ
      (fun n ω ↦
        (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t ↦ Y n t ω)).real
          {P : ProbSpace d p |
            epsilonThreshold d v γ C₇ C₈ C₉ n ≤ wassersteinDist d p v P₀ P})
      atTop (fun _ ↦ (0 : ℝ)) := by
  have hl1 := concludingTheoremDwasser_l1 d p hp hd hv hγ hC₁ hC₂ hC₃ hC₄ hC₅ hC₆ hC₇ hC₈ hC₉
    P₀ α hα hα_bound Y hind hY
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [mul_zero] using hl1.const_mul δ⁻¹)
    (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Eventually.of_forall fun n ↦ ?_)
  let hb := one_le_bnSeq (knSeq d v) n
  let ε := epsilonThreshold d v γ C₇ C₈ C₉ n
  let f : Ω → ℝ := fun ω ↦
    (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)).real
      {P : ProbSpace d p | ε ≤ wassersteinDist d p v P₀ P}
  have hY_meas : AEMeasurable (fun ω t ↦ Y n t ω) μ :=
    AEMeasurable.of_eval fun t ↦ (hY n t).aemeasurable
  have hf_int : Integrable f μ := by
    refine Integrable.of_bound
      ((measurable_posterior_true_ball_prob d p hb (hα n) v ε P₀ n).comp_aemeasurable
        hY_meas).aestronglyMeasurable 1 (Eventually.of_forall fun ω ↦ ?_)
    let _ : IsProbabilityMeasure (posteriorHistogramMeasure d p hb (α n) (fun t ↦ Y n t ω)) :=
      isProbabilityMeasure_posteriorHistogramMeasure d p hb (hα n) _
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, Measure.real_def]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
  have hset : {ω | δ ≤ ‖f ω - 0‖} = {ω | δ ≤ f ω} := by
    ext ω
    change δ ≤ ‖f ω - 0‖ ↔ δ ≤ f ω
    rw [sub_zero, Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
  rw [hset]
  have hmk := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun _ ↦ measureReal_nonneg) hf_int δ
  have h1 : μ.real {ω | δ ≤ f ω} ≤ (∫ ω, f ω ∂μ) / δ :=
    (le_div_iff₀ hδ).mpr (by linarith)
  rw [div_eq_inv_mul] at h1
  exact h1

/-! ### 4. Intended-domain joint non-vacuity checks across all three dimension regimes -/

private lemma infinitePi_iid_eval (d : ℕ) (p : ℝ≥0∞) (P₀ : ProbSpace d p) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ (P₀ : Measure (UnitCube d p)))
    (∀ n, iIndepFun (fun (t : Fin n) (ω : ℕ → UnitCube d p) ↦ ω t.val) μ) ∧
    (∀ n (t : Fin n),
      HasLaw (fun ω : ℕ → UnitCube d p ↦ ω t.val) (P₀ : Measure (UnitCube d p)) μ) := by
  intro μ
  have hind_nat : iIndepFun (fun (i : ℕ) (ω : ℕ → UnitCube d p) ↦ ω i) μ :=
    iIndepFun_infinitePi (X := fun _ ↦ id) (fun _ ↦ measurable_id)
  refine ⟨fun n ↦ hind_nat.precomp Fin.val_injective, fun n t ↦
    ⟨(measurable_pi_apply t.val).aemeasurable,
      Measure.infinitePi_map_eval (μ := fun _ : ℕ ↦ (P₀ : Measure (UnitCube d p))) t.val⟩⟩

private lemma exists_paper_constants {d : ℕ} {p : ℝ≥0∞} (v : ℝ) :
    ∃ C₁ C₂ C₃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ,
      C1Min d v ≤ C₁ ∧ C2Min d ≤ C₂ ∧ C3Min d v ≤ C₃ ∧
      (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₄ ∧
      (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₅ ∧
      (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) < C₆ ∧
      2 * C₄ ≤ C₇ ∧ 2 * C₅ ≤ C₈ ∧ 2 * C₆ ≤ C₉ := by
  let C₁ := C1Min d v
  let C₂ := C2Min d
  let C₃ := C3Min d v
  let C₄ := (1 / 2 : ℝ) * C₁ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) + 1
  let C₅ := (1 / 2 : ℝ) * C₂ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) + 1
  let C₆ := (1 / 2 : ℝ) * C₃ ^ (1 / v) * (2 : ℝ) ^ (1 / v) * (d : ℝ) ^ (1 / p.toReal) + 1
  exact ⟨C₁, C₂, C₃, C₄, C₅, C₆, 2 * C₄, 2 * C₅, 2 * C₆,
    le_rfl, le_rfl, le_rfl, lt_add_one _, lt_add_one _, lt_add_one _, le_rfl, le_rfl, le_rfl⟩

private lemma joint_nonvacuity_of_prior
    (d : ℕ) (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) (hd : 1 ≤ d)
    {v γ : ℝ} (hv : 1 ≤ v) (hγ : 1 < γ) (P₀ : ProbSpace d p)
    (α : ∀ n, GridIdx d (bnSeq (knSeq d v) n) → ℝ)
    (hα : ∀ n j, 0 < α n j) (hα_bound : PriorTotalBound d v (knSeq d v) α) :
    let μ := Measure.infinitePi (fun _ : ℕ ↦ (P₀ : Measure (UnitCube d p)))
    ∃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ,
      AsymptoticLe
        (fun n ↦ ∫ ω, wassersteinDist d p v P₀
          (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t : Fin n ↦ ω t.val)) ∂μ)
        (frequentistRate d v) ∧
      Tendsto
        (fun n ↦ ∫ ω, (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | tauThreshold d v γ C₄ C₅ C₆ n ≤
            wassersteinDist d p v P
              (posteriorMeanHistogram d p (one_le_bnSeq (knSeq d v) n) (α n)
                (fun t : Fin n ↦ ω t.val))} ∂μ)
        atTop (nhds 0) ∧
      TendstoInMeasure μ
        (fun n ω ↦ (posteriorHistogramMeasure d p (one_le_bnSeq (knSeq d v) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | epsilonThreshold d v γ C₇ C₈ C₉ n ≤ wassersteinDist d p v P₀ P})
        atTop (fun _ ↦ (0 : ℝ)) := by
  obtain ⟨C₁, C₂, C₃, C₄, C₅, C₆, C₇, C₈, C₉, hC₁, hC₂, hC₃, hC₄, hC₅, hC₆, hC₇, hC₈, hC₉⟩ :=
    exists_paper_constants (d := d) (p := p) v
  have ⟨hind, hY⟩ := infinitePi_iid_eval d p P₀
  exact ⟨C₄, C₅, C₆, C₇, C₈, C₉,
    frequentistDwasser d p hp hd hv P₀ α (fun n j ↦ (hα n j).le) hα_bound _ hind hY,
    contractionAroundCentralEstimatorDwasser d p hp hd hv hγ hC₁ hC₂ hC₃ hC₄ hC₅ hC₆
      P₀ α hα _ hY,
    concludingTheoremDwasser d p hp hd hv hγ hC₁ hC₂ hC₃ hC₄ hC₅ hC₆ hC₇ hC₈ hC₉
      P₀ α hα hα_bound _ hind hY⟩

/-- Intended-domain joint non-vacuity across all three dimension regimes ($d < 2v$, $d = 2v$,
and $d > 2v$) on the canonical uniform distribution `unitCubeVolume d 2` over the infinite product
i.i.d. space with symmetric priors satisfying `PriorTotalBound`: Theorems 1, 2, and 3 hold
simultaneously in each regime. -/
theorem nonvacuity_lowDim :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let μ := Measure.infinitePi (fun _ : ℕ ↦ (unitCubeVolume 1 2 : Measure (UnitCube 1 2)))
    let α : ∀ n, GridIdx 1 (bnSeq (knSeq 1 1) n) → ℝ := fun _ _ ↦ 1
    ∃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ,
      AsymptoticLe
        (fun n ↦ ∫ ω, wassersteinDist 1 2 1 (unitCubeVolume 1 2)
          (posteriorMeanHistogram 1 2 (one_le_bnSeq (knSeq 1 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)) ∂μ)
        (frequentistRate 1 1) ∧
      Tendsto
        (fun n ↦ ∫ ω, (posteriorHistogramMeasure 1 2 (one_le_bnSeq (knSeq 1 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | tauThreshold 1 1 2 C₄ C₅ C₆ n ≤
            wassersteinDist 1 2 1 P
              (posteriorMeanHistogram 1 2 (one_le_bnSeq (knSeq 1 1) n) (α n)
                (fun t : Fin n ↦ ω t.val))} ∂μ)
        atTop (nhds 0) ∧
      TendstoInMeasure μ
        (fun n ω ↦ (posteriorHistogramMeasure 1 2 (one_le_bnSeq (knSeq 1 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | epsilonThreshold 1 1 2 C₇ C₈ C₉ n ≤
            wassersteinDist 1 2 1 (unitCubeVolume 1 2) P})
        atTop (fun _ ↦ (0 : ℝ)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  exact joint_nonvacuity_of_prior 1 2 (by norm_num) (by omega) le_rfl (by norm_num)
    (unitCubeVolume 1 2) (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)
    (priorTotalBound_const_of_le (by omega) le_rfl (by norm_num) zero_le_one)

/-- Intended-domain joint non-vacuity in the critical regime $d = 2v$ ($d = 2, p = 2,
v = 1, \gamma = 2$, $P_0 = \mathrm{unitCubeVolume}$, $\alpha_{n, j} = (\max(n, 1))^{-1/2}$):
Theorems 1, 2, and 3 hold simultaneously on the canonical infinite product space. -/
theorem nonvacuity_criticalDim :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let μ := Measure.infinitePi (fun _ : ℕ ↦ (unitCubeVolume 2 2 : Measure (UnitCube 2 2)))
    let α : ∀ n, GridIdx 2 (bnSeq (knSeq 2 1) n) → ℝ :=
      fun n _ ↦ ((max n 1 : ℕ) : ℝ) ^ (1 / 2 - (2 : ℝ) / (2 * (1 : ℝ)))
    ∃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ,
      AsymptoticLe
        (fun n ↦ ∫ ω, wassersteinDist 2 2 1 (unitCubeVolume 2 2)
          (posteriorMeanHistogram 2 2 (one_le_bnSeq (knSeq 2 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)) ∂μ)
        (frequentistRate 2 1) ∧
      Tendsto
        (fun n ↦ ∫ ω, (posteriorHistogramMeasure 2 2 (one_le_bnSeq (knSeq 2 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | tauThreshold 2 1 2 C₄ C₅ C₆ n ≤
            wassersteinDist 2 2 1 P
              (posteriorMeanHistogram 2 2 (one_le_bnSeq (knSeq 2 1) n) (α n)
                (fun t : Fin n ↦ ω t.val))} ∂μ)
        atTop (nhds 0) ∧
      TendstoInMeasure μ
        (fun n ω ↦ (posteriorHistogramMeasure 2 2 (one_le_bnSeq (knSeq 2 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | epsilonThreshold 2 1 2 C₇ C₈ C₉ n ≤
            wassersteinDist 2 2 1 (unitCubeVolume 2 2) P})
        atTop (fun _ ↦ (0 : ℝ)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let α : ∀ n, GridIdx 2 (bnSeq (knSeq 2 1) n) → ℝ :=
    fun n _ ↦ ((max n 1 : ℕ) : ℝ) ^ (1 / 2 - (2 : ℝ) / (2 * (1 : ℝ)))
  have hα_bound : PriorTotalBound 2 1 (knSeq 2 1) α := by
    have hbase := priorTotalBound_symmetric_intermediate (d := 2) (by omega) (v := 1) le_rfl
      (by norm_num) (by norm_num)
    rw [priorTotalBound_iff, asymptoticLe_iff] at hbase ⊢
    obtain ⟨C, hC, N, hN⟩ := hbase
    refine ⟨C, hC, max N 1, fun n hn ↦ ?_⟩
    have hmax : max n 1 = n := max_eq_left (le_trans (le_max_right _ _) hn)
    dsimp only [α]; rw [hmax]; exact hN n (le_trans (le_max_left _ _) hn)
  exact joint_nonvacuity_of_prior 2 2 (by norm_num) (by omega) le_rfl (by norm_num)
    (unitCubeVolume 2 2) α
    (fun n _ ↦ Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1))) _)
    hα_bound

/-- Intended-domain joint non-vacuity in the high-dimensional regime $d > 2v$ ($d = 3, p = 2,
v = 1, \gamma = 2$, $P_0 = \mathrm{unitCubeVolume}$, $\alpha_{n, j} = (\max(n, 1))^{-1/3}$):
Theorems 1, 2, and 3 hold simultaneously on the canonical infinite product space. -/
theorem nonvacuity_highDim :
    let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
    let μ := Measure.infinitePi (fun _ : ℕ ↦ (unitCubeVolume 3 2 : Measure (UnitCube 3 2)))
    let α : ∀ n, GridIdx 3 (bnSeq (knSeq 3 1) n) → ℝ :=
      fun n _ ↦ ((max n 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / (3 : ℝ)))
    ∃ C₄ C₅ C₆ C₇ C₈ C₉ : ℝ,
      AsymptoticLe
        (fun n ↦ ∫ ω, wassersteinDist 3 2 1 (unitCubeVolume 3 2)
          (posteriorMeanHistogram 3 2 (one_le_bnSeq (knSeq 3 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)) ∂μ)
        (frequentistRate 3 1) ∧
      Tendsto
        (fun n ↦ ∫ ω, (posteriorHistogramMeasure 3 2 (one_le_bnSeq (knSeq 3 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | tauThreshold 3 1 2 C₄ C₅ C₆ n ≤
            wassersteinDist 3 2 1 P
              (posteriorMeanHistogram 3 2 (one_le_bnSeq (knSeq 3 1) n) (α n)
                (fun t : Fin n ↦ ω t.val))} ∂μ)
        atTop (nhds 0) ∧
      TendstoInMeasure μ
        (fun n ω ↦ (posteriorHistogramMeasure 3 2 (one_le_bnSeq (knSeq 3 1) n) (α n)
            (fun t : Fin n ↦ ω t.val)).real
          {P | epsilonThreshold 3 1 2 C₇ C₈ C₉ n ≤
            wassersteinDist 3 2 1 (unitCubeVolume 3 2) P})
        atTop (fun _ ↦ (0 : ℝ)) := by
  let _ : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
  let α : ∀ n, GridIdx 3 (bnSeq (knSeq 3 1) n) → ℝ :=
    fun n _ ↦ ((max n 1 : ℕ) : ℝ) ^ (-((1 : ℝ) / (3 : ℝ)))
  have hα_bound : PriorTotalBound 3 1 (knSeq 3 1) α := by
    have hbase := priorTotalBound_symmetric_highDim (d := 3) (by omega) (v := 1) le_rfl
      (by norm_num)
    rw [priorTotalBound_iff, asymptoticLe_iff] at hbase ⊢
    obtain ⟨C, hC, N, hN⟩ := hbase
    refine ⟨C, hC, max N 1, fun n hn ↦ ?_⟩
    have hmax : max n 1 = n := max_eq_left (le_trans (le_max_right _ _) hn)
    dsimp only [α]; rw [hmax]; exact hN n (le_trans (le_max_left _ _) hn)
  exact joint_nonvacuity_of_prior 3 2 (by norm_num) (by omega) le_rfl (by norm_num)
    (unitCubeVolume 3 2) α
    (fun n _ ↦ Real.rpow_pos_of_pos
      (Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_right n 1))) _)
    hα_bound

end Papers.arxiv_2307_10099
