module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.AverageBellman

/-!
# Undiscounted Bellman Equation (`Corollary 1`) and Stationary Optimality (`Theorem 2`)

Formalization of Corollary `\ref{cor1}` and Theorem `\ref{thm2}` of Łukasz Stettner,
*Long run stochastic control problems with general discounting* (`arXiv:2306.14224`, Section 2).

## Main declarations

- `Papers.«arxiv-2306.14224».cor1`: existence of solutions $(w, \lambda)$ to the undiscounted
  Bellman equation `\eqref{B3}` with sharp bound $\|w\|_{sp} \le \|c\|_{sp} / (1 - \Delta)$,
  $v(x) = \lambda$, and optimal stationary strategy $\hat{u}$.
- `Papers.«arxiv-2306.14224».abel_discounted_reward_bounds`: Abel summation identity
  `\eqref{eqq1}`–`\eqref{eqq2}` comparing discounted and undiscounted cumulative rewards.
- `Papers.«arxiv-2306.14224».thm2`: stationary optimal control $\hat{V}$ for the undiscounted
  problem $J_x$ is also optimal for the generally discounted problem $J_{k,x}^g$, and
  $v^g(k, x) = \lambda$.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 2 lines
178–250, Equations `\eqref{B3}`, `\eqref{vv3}`, `\eqref{tr3}`–`\eqref{r36}`, `\eqref{eqq1}`,
`\eqref{eqq2}`). In Corollary `\ref{cor1}` (`Ge.tex`, line 188), the source omits the factor
$\|c\|_{sp}$ and states $\|w\|_{sp} \le \frac{1}{1 - \Delta}$ without assuming $\|c\|_{sp} \le 1$.
Here `cor1` proves the sharp bound `rawSpan w ≤ rawSpan c / (1 - Δ)` (with `cor1_unit_span`
recovering `1 / (1 - Δ)` when `rawSpan c ≤ 1`). See `README.md#formalization-notes`.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

section StationaryOptimality

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [MetricSpace U] [MeasurableSpace U]

/-- **Corollary 1** (`Ge.tex`, `\label{cor1}`): Under `(A.1)` and `(A.2)`, there exist
$w \in C_b(E)$, $\lambda \in \mathbb{R}$, and a Borel measurable selector $\hat{u} : E \to U$
solving the undiscounted Bellman equation `\eqref{B3}` with sharp span bound
$\|w\|_{sp} \le \|c\|_{sp} / (1 - \Delta)$, such that $v(x) = \lambda$ for all $x \in E$
and the stationary strategy $\hat{V} = (\hat{u}(X_0), \hat{u}(X_1), \dots)$ is optimal for
$J_x$. -/
theorem cor1 [OpensMeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]
    [CompactSpace U] [Nonempty U] [BorelSpace U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P) (c : (E × U) →ᵇ ℝ) :
    ∃ (w : E →ᵇ ℝ) (lam : ℝ) (u_hat : E → U) (hu_hat : Measurable u_hat),
      rawSpan w ≤ rawSpan c / (1 - Δ) ∧
      (∀ x, w x = ⨆ a : U, (c (x, a) - lam + ∫ y, w y ∂P (x, a))) ∧
      (∀ x, w x = c (x, u_hat x) - lam + ∫ y, w y ∂P (x, u_hat x)) ∧
      (∀ x, avgValue P c x = lam ∧
        avgValue P c x = avgReward P c x (AdmissibleStrategy.ofStationary u_hat hu_hat)) := by
  let φ₁ : ℕ → ℝ := fun _ ↦ 1
  have hcontr := contractingWith_bellmanDiscountOp hA1 hA2 isGeneralDiscount_const_one c
  let w_star : TimeSpanBCF E :=
    hcontr.fixedPoint (bellmanDiscountOp P isGeneralDiscount_const_one c hA2)
  have hfix : bellmanDiscountOp P isGeneralDiscount_const_one c hA2 w_star = w_star :=
    hcontr.fixedPoint_isFixedPt
  have hiter_const : ∀ (n i : ℕ),
      ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0).toSeq i =
        ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0).toSeq 0 := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      simp only [Function.iterate_succ_apply']
      ext x
      simp only [bellmanDiscountOp_toSeq, sub_apply,
        BoundedContinuousFunction.const_apply]
      have hslice : bellmanDiscountSlice P isGeneralDiscount_const_one c hA2
          ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0) i =
          bellmanDiscountSlice P isGeneralDiscount_const_one c hA2
          ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0) 0 := by
        ext z
        simp only [bellmanDiscountSlice_apply, bellmanDiscountStage_def, one_mul, ih (i + 1), ih 1]
      rw [hslice]
  have htends := hcontr.tendsto_iterate_fixedPoint (0 : TimeSpanBCF E)
  have hw_const : ∀ i : ℕ, w_star.toSeq i = w_star.toSeq 0 := by
    intro i
    ext x
    have hlim_i : Tendsto (fun n ↦
        ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0).toSeq i x)
        atTop (𝓝 (w_star.toSeq i x)) := by
      rw [Metric.tendsto_nhds] at htends ⊢
      intro ε hε
      filter_upwards [htends ε hε] with n hn
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hn
      exact (((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0 - w_star).toSeq i)
        |>.norm_coe_le_norm x |>.trans_lt
        ((((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0 -
          w_star).norm_toSeq_le_spanSupNorm i).trans_lt hn)
    have hlim_0 : Tendsto (fun n ↦
        ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0).toSeq 0 x)
        atTop (𝓝 (w_star.toSeq 0 x)) := by
      rw [Metric.tendsto_nhds] at htends ⊢
      intro ε hε
      filter_upwards [htends ε hε] with n hn
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hn
      exact (((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0 - w_star).toSeq 0)
        |>.norm_coe_le_norm x |>.trans_lt
        ((((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0 -
          w_star).norm_toSeq_le_spanSupNorm 0).trans_lt hn)
    have heq_seq :
        (fun n ↦ ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0).toSeq i x) =
        fun n ↦ ((bellmanDiscountOp P isGeneralDiscount_const_one c hA2)^[n] 0).toSeq 0 x := by
      ext n; rw [hiter_const n i]
    rw [heq_seq] at hlim_i
    exact tendsto_nhds_unique hlim_i hlim_0
  let w : E →ᵇ ℝ := w_star.toSeq 0
  let lam : ℝ :=
    bellmanDiscountSlice P isGeneralDiscount_const_one c hA2 w_star 0 (Classical.arbitrary E)
  have hstage0 : Continuous (fun q : E × U ↦ c q - lam + ∫ y, w y ∂P q) :=
    (c.continuous.sub continuous_const).add (hA2 w)
  have hbell_sup : ∀ x : E, w x = ⨆ a : U, (c (x, a) - lam + ∫ y, w y ∂P (x, a)) := by
    intro x
    have hfix_0x : (bellmanDiscountOp P isGeneralDiscount_const_one c hA2 w_star).toSeq 0 x = w x :=
      congrArg (fun z : TimeSpanBCF E ↦ z.toSeq 0 x) hfix
    have hraw : w x =
        bellmanDiscountSlice P isGeneralDiscount_const_one c hA2 w_star 0 x - lam := by
      rw [← hfix_0x]
      rfl
    have hbdd_stage :
        BddAbove (Set.range fun a : U ↦ bellmanDiscountStage P φ₁ c w_star 0 (x, a)) := by
      have hc_a : Continuous (fun a : U ↦ bellmanDiscountStage P φ₁ c w_star 0 (x, a)) :=
        (continuous_bellmanDiscountStage hA2 φ₁ c w_star 0).comp
          (continuous_const.prodMk continuous_id)
      simpa using isCompact_univ.bddAbove_image hc_a.continuousOn
    have heq_fn : (fun a : U ↦ c (x, a) - lam + ∫ y, w y ∂P (x, a)) =
        fun a : U ↦ bellmanDiscountStage P φ₁ c w_star 0 (x, a) - lam := by
      ext a
      simp only [bellmanDiscountStage_def, φ₁, one_mul, hw_const 1, w]
      ring
    rw [heq_fn, iSup_sub_const hbdd_stage lam]
    exact hraw
  obtain ⟨u_hat, hu_meas, hu_max⟩ := exists_measurable_argmax_compact hstage0
  have hbell_att : ∀ x : E, w x = c (x, u_hat x) - lam + ∫ y, w y ∂P (x, u_hat x) := fun x ↦
    (hbell_sup x).trans (hu_max x).symm
  have hspan_w : rawSpan w ≤ rawSpan c / (1 - Δ) := by
    have h1m : 0 < 1 - Δ := sub_pos.mpr hA1.lt_one
    rw [le_div_iff₀ h1m]
    have hsub_le : rawSpan w ≤ rawSpan c + Δ * rawSpan w := by
      refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
      have hx := hbell_att x
      have hx' : c (x', u_hat x) - lam + ∫ y, w y ∂P (x', u_hat x) ≤ w x' := by
        rw [hbell_sup x']
        have hc_a : Continuous (fun b : U ↦ c (x', b) - lam + ∫ y, w y ∂P (x', b)) :=
          hstage0.comp (continuous_const.prodMk continuous_id)
        have hbdd : BddAbove (Set.range fun b : U ↦ c (x', b) - lam + ∫ y, w y ∂P (x', b)) := by
          simpa using isCompact_univ.bddAbove_image hc_a.continuousOn
        exact le_ciSup hbdd (u_hat x)
      have hc_diff : c (x, u_hat x) - c (x', u_hat x) ≤ rawSpan c :=
        sub_le_rawSpan c.isBounded_range.bddAbove c.isBounded_range.bddBelow _ _
      have hint_diff := integral_sub_integral_le_dobrushin_mul_rawSpan
        (fun {B} hB ↦ hA1.measure_sub_le x x' (u_hat x) (u_hat x) hB)
        w.continuous.measurable w.isBounded_range.bddAbove w.isBounded_range.bddBelow
      linarith
    linarith
  refine ⟨w, lam, u_hat, hu_meas, hspan_w, hbell_sup, hbell_att, fun x ↦ ?_⟩
  have : Nonempty (AdmissibleStrategy E U) := ⟨AdmissibleStrategy.ofStationary u_hat hu_meas⟩
  let Cw := ‖w‖
  have hbw : ∀ (j : ℕ) (y : E), |w y| ≤ Cw := fun _ y ↦ w.norm_coe_le_norm y
  have hint_w_bd : ∀ (V : AdmissibleStrategy E U) (m : ℕ),
      |∫ ω, w (ω m).1 ∂trajMeasure P x V| ≤ Cw := fun V m ↦
    (abs_integral_le_integral_abs).trans
      ((integral_mono (Integrable.of_bound
        (w.continuous.measurable.comp
          (measurable_fst.comp (measurable_pi_apply _))).aestronglyMeasurable
        Cw (ae_of_all _ fun ω ↦ w.norm_coe_le_norm (ω m).1)).abs
        (integrable_const Cw) (fun ω ↦ w.norm_coe_le_norm (ω m).1)).trans (by simp))
  have h_all_le : ∀ V : AdmissibleStrategy E U, avgReward P c x V ≤ lam := by
    intro V
    have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
    rw [← hconst_lim]
    refine liminf_le_liminf_of_eventually_le_add (B := ‖c‖ + |lam|)
      (fun n ↦ (abs_normalized_avgDiscountedReward_le isGeneralDiscount_const_one c 0 x V n).trans
        (le_add_of_nonneg_right (abs_nonneg lam)))
      (fun _ ↦ le_add_of_nonneg_left (norm_nonneg c))
      (tendsto_const_mul_inv_of_tendsto_atTop
        (isGeneralDiscount_const_one.tendsto_partialSum_atTop 0) (2 * Cw)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpos := isGeneralDiscount_const_one.partialSum_pos 0 hn
    have htele := integral_sum_weighted_reward_le (P := P) c (fun _ ↦ 1) (fun _ ↦ lam)
      (fun _ ↦ w) (fun _ ↦ w.continuous.measurable) hbw n
      (fun _ _ y a ↦ ?_) x V
    · simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
      have hsum_eq : discountPartialSum (fun _ ↦ 1) 0 n = n := discountPartialSum_const_one 0 n
      have h0 := (abs_le.mp (w.norm_coe_le_norm x)).2
      have hn' := (abs_le.mp (hint_w_bd V n)).1
      calc
        (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j) ∂trajMeasure P x V
          = (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
              ∫ ω, ∑ j ∈ Finset.range n, c (ω j) ∂trajMeasure P x V := by simp only [one_mul]
        _ ≤ (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ * ((n : ℝ) * lam + 2 * Cw) :=
            mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hpos.le)
        _ = (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
              (discountPartialSum (fun _ ↦ 1) 0 n * lam + 2 * Cw) := by rw [hsum_eq]
        _ = lam + (2 * Cw) * (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ := by
            have hne : discountPartialSum (fun _ ↦ 1) 0 n ≠ 0 := ne_of_gt hpos
            field_simp [hne]
    · rw [hbell_sup y, one_mul]
      have hc_a : Continuous (fun b : U ↦ c (y, b) - lam + ∫ z, w z ∂P (y, b)) :=
        hstage0.comp (continuous_const.prodMk continuous_id)
      have hbdd : BddAbove (Set.range fun b : U ↦ c (y, b) - lam + ∫ z, w z ∂P (y, b)) := by
        simpa using isCompact_univ.bddAbove_image hc_a.continuousOn
      exact le_ciSup hbdd a
  have h_opt_eq : avgReward P c x (AdmissibleStrategy.ofStationary u_hat hu_meas) = lam := by
    have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
    rw [← hconst_lim]
    refine liminf_eq_liminf_of_eventually_abs_sub_le (B := ‖c‖ + |lam|)
      (fun n ↦ (abs_normalized_avgDiscountedReward_le isGeneralDiscount_const_one c 0 x
        (AdmissibleStrategy.ofStationary u_hat hu_meas) n).trans
        (le_add_of_nonneg_right (abs_nonneg lam)))
      (fun _ ↦ le_add_of_nonneg_left (norm_nonneg c))
      (tendsto_const_mul_inv_of_tendsto_atTop
        (isGeneralDiscount_const_one.tendsto_partialSum_atTop 0) (2 * Cw)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpos := isGeneralDiscount_const_one.partialSum_pos 0 hn
    have htele := integral_sum_weighted_reward_eq_ofMarkov c (fun _ ↦ 1) (fun _ ↦ lam)
      (fun _ ↦ w) (fun _ ↦ w.continuous.measurable) hbw 0 n (fun _ ↦ u_hat) (fun _ ↦ hu_meas)
      (fun _ _ y ↦ by simpa using (hbell_att y).symm) x
    simp only [one_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at htele
    have hsum_eq : discountPartialSum (fun _ ↦ 1) 0 n = n := discountPartialSum_const_one 0 n
    have hne : discountPartialSum (fun _ ↦ 1) 0 n ≠ 0 := ne_of_gt hpos
    have h0 := abs_le.mp (w.norm_coe_le_norm x)
    have hn' := abs_le.mp (hint_w_bd (AdmissibleStrategy.ofStationary u_hat hu_meas) n)
    have hdiff_eq :
        (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
          ∫ ω, ∑ j ∈ Finset.range n, (1 : ℝ) * c (ω j)
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) - lam =
        (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
          (w x - ∫ ω, w (ω n).1
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) := by
      simp only [one_mul]
      change (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
          ∫ ω, ∑ j ∈ Finset.range n, c (ω j)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_meas)) -
        lam =
        (discountPartialSum (fun _ ↦ 1) 0 n)⁻¹ *
          (w x - ∫ ω, w (ω n).1
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_meas)))
      rw [htele, ← hsum_eq]
      field_simp [hne]
      ring
    rw [hdiff_eq, abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hpos.le)
    rw [abs_le]
    constructor <;> linarith
  have hval_eq : avgValue P c x = lam := by
    rw [avgValue_def]
    refine le_antisymm (ciSup_le h_all_le) ?_
    rw [← h_opt_eq]
    exact le_ciSup ⟨lam, by rintro _ ⟨V, rfl⟩; exact h_all_le V⟩
      (AdmissibleStrategy.ofStationary u_hat hu_meas)
  exact ⟨hval_eq, hval_eq.trans h_opt_eq.symm⟩

/-- Specialization of `cor1` when $\|c\|_{sp} \le 1$, matching the literal bound
$\|w\|_{sp} \le \frac{1}{1 - \Delta}$ stated in `Ge.tex` line 188. -/
lemma cor1_unit_span [OpensMeasurableSpace E] [MeasurableSingletonClass E] [Nonempty E]
    [CompactSpace U] [Nonempty U] [BorelSpace U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P) {c : (E × U) →ᵇ ℝ}
    (hc : rawSpan c ≤ 1) :
    ∃ (w : E →ᵇ ℝ) (lam : ℝ) (u_hat : E → U) (hu_hat : Measurable u_hat),
      rawSpan w ≤ 1 / (1 - Δ) ∧
      (∀ x, w x = ⨆ a : U, (c (x, a) - lam + ∫ y, w y ∂P (x, a))) ∧
      (∀ x, avgValue P c x = lam ∧
        avgValue P c x = avgReward P c x (AdmissibleStrategy.ofStationary u_hat hu_hat)) := by
  obtain ⟨w, lam, u_hat, hum, hspan, hsup, _, hval⟩ := cor1 hA1 hA2 c
  exact ⟨w, lam, u_hat, hum,
    hspan.trans (div_le_div_of_nonneg_right hc (sub_pos.mpr hA1.lt_one).le),
    hsup, hval⟩

/-- **Abel summation telescoping identity** (`Ge.tex`, `\eqref{eqq1}`–`\eqref{eqq2}`):
for a time-independent Bellman solution `(w, lam)` with `w ≥ 0` and general discount factor `φ`,
$$\mathbb{E}_x^V\left[\sum_{i=k}^{n+k-1} \phi(i) c(X_{i-k}, a_{i-k})\right]
  \le \lambda \sum_{i=k}^{n+k-1} \phi(i) + \phi(k) w(x),$$
and along the stationary optimal selector $\hat{u}$, the left-hand side differs from
$\lambda \sum_{i=k}^{n+k-1} \phi(i)$ by at most $\phi(k) \|w\|_\infty$. -/
lemma abel_discounted_reward_bounds [OpensMeasurableSpace E] [OpensMeasurableSpace (E × U)]
    [MeasurableSingletonClass E] [MeasurableEq U]
    {P : Kernel (E × U) E} [IsMarkovKernel P] (hA2 : SatisfiesA2 P) {φ : ℕ → ℝ}
    (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (w : E →ᵇ ℝ) (hw_nonneg : ∀ y, 0 ≤ w y)
    (lam : ℝ) (u_hat : E → U) (hu_meas : Measurable u_hat)
    (hbell_le : ∀ (x : E) (a : U), c (x, a) - lam + ∫ y, w y ∂P (x, a) ≤ w x)
    (hbell_eq : ∀ x : E, c (x, u_hat x) - lam + ∫ y, w y ∂P (x, u_hat x) = w x)
    (k : ℕ) (x : E) :
    (∀ (V : AdmissibleStrategy E U) (n : ℕ),
      ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V ≤
        discountPartialSum φ k n * lam + φ k * w x) ∧
    (∀ n : ℕ,
      discountPartialSum φ k n * lam - φ k * ‖w‖ ≤
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) := by
  let Cw := ‖w‖
  have habel_succ : ∀ (g : ℕ → ℝ) (m : ℕ),
      ∑ j ∈ Finset.range (m + 1), φ (k + j) * (g j - g (j + 1)) =
        φ k * g 0 - (∑ j ∈ Finset.range m, (φ (k + j) - φ (k + j + 1)) * g (j + 1)) -
          φ (k + m) * g (m + 1) := by
    intro g m
    induction m with
    | zero =>
      simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton, Nat.add_zero,
        Finset.range_zero, Finset.sum_empty]
      ring
    | succ r ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      have hidx : k + (r + 1) = k + r + 1 := by omega
      rw [hidx]
      ring
  have hsum_phi : ∀ n : ℕ, ∑ j ∈ Finset.range n, φ (k + j) = discountPartialSum φ k n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, discountPartialSum_succ, Nat.add_comm k m]
  refine ⟨fun V n ↦ ?_, fun n ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [Finset.range_zero, Finset.sum_empty, integral_zero, discountPartialSum_zero,
        zero_mul, zero_add]
      exact mul_nonneg (hφ.nonneg k) (hw_nonneg x)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    let μ := trajMeasure P x V
    have hint_c : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ φ (k + j) * c (ω j)) μ := fun j ↦
      Integrable.of_bound ((c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
        |>.aestronglyMeasurable) (φ (k + j) * ‖c‖) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg _)]
          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _))
    have hint_w : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ w (ω j).1) μ := fun j ↦
      Integrable.of_bound ((w.continuous.measurable.comp
        (measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable) Cw
        (ae_of_all _ fun ω ↦ w.norm_coe_le_norm (ω j).1)
    have hstep : ∀ j : ℕ,
        ∫ ω, φ (k + j) * c (ω j) ∂μ ≤
          φ (k + j) * lam + φ (k + j) * ((∫ ω, w (ω j).1 ∂μ) - (∫ ω, w (ω (j + 1)).1 ∂μ)) := by
      intro j
      have htower := integral_trajMeasure_mul_state P x V j
        (G := fun _ ↦ (1 : ℝ)) measurable_const (CG := 1) (fun _ ↦ by norm_num)
        w.continuous.measurable (fun y ↦ w.norm_coe_le_norm y)
      simp only [one_mul] at htower
      have hint_intw : Integrable (fun ω : ℕ → E × U ↦ ∫ y, w y ∂P (ω j)) μ :=
        Integrable.of_bound ((hA2 w).measurable.comp (measurable_pi_apply j)
          |>.aestronglyMeasurable) Cw (ae_of_all _ fun ω ↦
            (abs_integral_le_integral_abs).trans
              ((integral_mono ((BoundedMeasurable.ofBCF w).integrable (P (ω j))).abs
                (integrable_const Cw) (fun y ↦ w.norm_coe_le_norm y)).trans (by simp)))
      have hpt : ∀ ω : ℕ → E × U,
          φ (k + j) * c (ω j) ≤
            φ (k + j) * lam + φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j)) := fun ω ↦ by
        have h1 : c (ω j) ≤ lam + (w (ω j).1 - ∫ y, w y ∂P (ω j)) := by
          linarith [hbell_le (ω j).1 (ω j).2]
        calc
          φ (k + j) * c (ω j) ≤ φ (k + j) * (lam + (w (ω j).1 - ∫ y, w y ∂P (ω j))) :=
            mul_le_mul_of_nonneg_left h1 (hφ.nonneg _)
          _ = φ (k + j) * lam + φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j)) := by ring
      have hint_le := integral_mono (hint_c j)
        ((integrable_const (φ (k + j) * lam)).add (((hint_w j).sub hint_intw).const_mul _)) hpt
      have hint_rhs :
          ∫ ω : ℕ → E × U,
              (φ (k + j) * lam + φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j))) ∂μ =
            φ (k + j) * lam +
              φ (k + j) * ((∫ ω, w (ω j).1 ∂μ) - (∫ ω, w (ω (j + 1)).1 ∂μ)) := by
        rw [integral_add (f := fun _ : ℕ → E × U ↦ φ (k + j) * lam)
            (g := fun ω : ℕ → E × U ↦ φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j)))
            (integrable_const _) (((hint_w j).sub hint_intw).const_mul _),
          integral_const, integral_const_mul, integral_sub (hint_w j) hint_intw, ← htower]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, μ]
      exact hint_le.trans_eq hint_rhs
    rw [integral_finset_sum_real _ (fun j _ ↦ hint_c j)]
    have hsum_le : ∑ j ∈ Finset.range (m + 1), ∫ ω, φ (k + j) * c (ω j) ∂μ ≤
        (∑ j ∈ Finset.range (m + 1), φ (k + j)) * lam +
          ∑ j ∈ Finset.range (m + 1),
            φ (k + j) * ((∫ ω, w (ω j).1 ∂μ) - (∫ ω, w (ω (j + 1)).1 ∂μ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ hstep j
    rw [hsum_phi (m + 1), habel_succ (fun j ↦ ∫ ω, w (ω j).1 ∂μ) m] at hsum_le
    have h0 : ∫ ω, w (ω 0).1 ∂μ = w x :=
      integral_trajMeasure_state_zero P x V w.continuous.measurable
    have hrem1 : 0 ≤ ∑ j ∈ Finset.range m,
        (φ (k + j) - φ (k + j + 1)) * ∫ ω, w (ω (j + 1)).1 ∂μ :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg
        (sub_nonneg.mpr (hφ.antitone (Nat.le_succ (k + j))))
        (integral_nonneg fun ω ↦ hw_nonneg (ω (j + 1)).1)
    have hrem2 : 0 ≤ φ (k + m) * ∫ ω, w (ω (m + 1)).1 ∂μ :=
      mul_nonneg (hφ.nonneg _) (integral_nonneg fun ω ↦ hw_nonneg (ω (m + 1)).1)
    rw [h0] at hsum_le
    linarith
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [discountPartialSum_zero, zero_mul, Finset.range_zero, Finset.sum_empty,
        integral_zero]
      linarith [mul_nonneg (hφ.nonneg k) (norm_nonneg w)]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    let V := AdmissibleStrategy.ofStationary u_hat hu_meas
    let μ := trajMeasure P x V
    have hint_c : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ φ (k + j) * c (ω j)) μ := fun j ↦
      Integrable.of_bound ((c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
        |>.aestronglyMeasurable) (φ (k + j) * ‖c‖) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ.nonneg _)]
          exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg _))
    have hint_w : ∀ j : ℕ, Integrable (fun ω : ℕ → E × U ↦ w (ω j).1) μ := fun j ↦
      Integrable.of_bound ((w.continuous.measurable.comp
        (measurable_fst.comp (measurable_pi_apply j))).aestronglyMeasurable) Cw
        (ae_of_all _ fun ω ↦ w.norm_coe_le_norm (ω j).1)
    have hstep : ∀ j : ℕ,
        ∫ ω, φ (k + j) * c (ω j) ∂μ =
          φ (k + j) * lam + φ (k + j) * ((∫ ω, w (ω j).1 ∂μ) - (∫ ω, w (ω (j + 1)).1 ∂μ)) := by
      intro j
      have htower := integral_trajMeasure_mul_state P x V j
        (G := fun _ ↦ (1 : ℝ)) measurable_const (CG := 1) (fun _ ↦ by norm_num)
        w.continuous.measurable (fun y ↦ w.norm_coe_le_norm y)
      simp only [one_mul] at htower
      have hint_intw : Integrable (fun ω : ℕ → E × U ↦ ∫ y, w y ∂P (ω j)) μ :=
        Integrable.of_bound ((hA2 w).measurable.comp (measurable_pi_apply j)
          |>.aestronglyMeasurable) Cw (ae_of_all _ fun ω ↦
            (abs_integral_le_integral_abs).trans
              ((integral_mono ((BoundedMeasurable.ofBCF w).integrable (P (ω j))).abs
                (integrable_const Cw) (fun y ↦ w.norm_coe_le_norm y)).trans (by simp)))
      have hae_act := trajMeasure_ae_ofMarkov P x 0 (fun _ ↦ u_hat) (fun _ ↦ hu_meas) j
      have hae_eq : ∀ᵐ ω ∂μ,
          φ (k + j) * c (ω j) =
            φ (k + j) * lam + φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j)) := by
        filter_upwards [hae_act] with ω hact
        have hq : ω j = ((ω j).1, u_hat (ω j).1) := Prod.ext rfl hact
        rw [hq]
        have h1 : c ((ω j).1, u_hat (ω j).1) =
            lam + (w (ω j).1 - ∫ y, w y ∂P ((ω j).1, u_hat (ω j).1)) := by
          linarith [hbell_eq (ω j).1]
        rw [h1]
        ring
      have hint_eq := integral_congr_ae hae_eq
      have hint_rhs :
          ∫ ω : ℕ → E × U,
              (φ (k + j) * lam + φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j))) ∂μ =
            φ (k + j) * lam +
              φ (k + j) * ((∫ ω, w (ω j).1 ∂μ) - (∫ ω, w (ω (j + 1)).1 ∂μ)) := by
        rw [integral_add (f := fun _ : ℕ → E × U ↦ φ (k + j) * lam)
            (g := fun ω : ℕ → E × U ↦ φ (k + j) * (w (ω j).1 - ∫ y, w y ∂P (ω j)))
            (integrable_const _) (((hint_w j).sub hint_intw).const_mul _),
          integral_const, integral_const_mul, integral_sub (hint_w j) hint_intw, ← htower]
        simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, μ]
      exact hint_eq.trans hint_rhs
    rw [integral_finset_sum_real _ (fun j _ ↦ hint_c j)]
    have hsum_eq : ∑ j ∈ Finset.range (m + 1), ∫ ω, φ (k + j) * c (ω j) ∂μ =
        (∑ j ∈ Finset.range (m + 1), φ (k + j)) * lam +
          ∑ j ∈ Finset.range (m + 1),
            φ (k + j) * ((∫ ω, w (ω j).1 ∂μ) - (∫ ω, w (ω (j + 1)).1 ∂μ)) := by
      rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hstep j
    rw [hsum_phi (m + 1), habel_succ (fun j ↦ ∫ ω, w (ω j).1 ∂μ) m] at hsum_eq
    have h0 : ∫ ω, w (ω 0).1 ∂μ = w x :=
      integral_trajMeasure_state_zero P x V w.continuous.measurable
    have hw_int_le : ∀ r : ℕ, ∫ ω, w (ω r).1 ∂μ ≤ Cw := fun r ↦
      (integral_mono (hint_w r) (integrable_const Cw)
        (fun ω ↦ (le_abs_self (w (ω r).1)).trans (w.norm_coe_le_norm (ω r).1))).trans (by simp)
    have hrem1 : ∑ j ∈ Finset.range m,
        (φ (k + j) - φ (k + j + 1)) * ∫ ω, w (ω (j + 1)).1 ∂μ ≤
        Cw * (φ k - φ (k + m)) := by
      have hshift : ∀ j : ℕ, φ (k + j + 1) = φ (k + (j + 1)) := fun j ↦ by
        rw [Nat.add_assoc]
      calc
        ∑ j ∈ Finset.range m,
            (φ (k + j) - φ (k + j + 1)) * ∫ ω, w (ω (j + 1)).1 ∂μ
          ≤ ∑ j ∈ Finset.range m, (φ (k + j) - φ (k + j + 1)) * Cw := by
            refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hw_int_le (j + 1))
              (sub_nonneg.mpr (hφ.antitone (Nat.le_succ (k + j))))
        _ = (∑ j ∈ Finset.range m, (φ (k + j) - φ (k + (j + 1)))) * Cw := by
            simp_rw [hshift]
            exact (Finset.sum_mul _ _ _).symm
        _ = (φ (k + 0) - φ (k + m)) * Cw := by
            rw [Finset.sum_range_sub' (fun j ↦ φ (k + j)) m]
        _ = Cw * (φ k - φ (k + m)) := by rw [Nat.add_zero]; ring
    have hrem2 : φ (k + m) * ∫ ω, w (ω (m + 1)).1 ∂μ ≤ Cw * φ (k + m) := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (hw_int_le (m + 1)) (hφ.nonneg _)
    have hwx_nn : 0 ≤ φ k * w x := mul_nonneg (hφ.nonneg k) (hw_nonneg x)
    rw [h0] at hsum_eq
    linarith

/-- **Theorem 2** (`Ge.tex`, `\label{thm2}`): Under `(A.1)` and `(A.2)`, the optimal stationary
strategy $\hat{V} = (\hat{u}(X_0), \hat{u}(X_1), \dots)$ from Corollary 1 is also optimal for
the long-run generally discounted functional $J_{k,x}^g$, and
$$v^g(k, x) = J_{k,x}^g(\hat{V}) = \lambda$$
for all $k \in \mathbb{N}$ and $x \in E$. -/
theorem thm2 [OpensMeasurableSpace E] [OpensMeasurableSpace (E × U)] [MeasurableSingletonClass E]
    [Nonempty E] [CompactSpace U] [Nonempty U] [BorelSpace U]
    {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) :
    ∃ (lam : ℝ) (u_hat : E → U) (hu_hat : Measurable u_hat),
      (∀ x, avgValue P c x = lam) ∧
      (∀ (k : ℕ) (x : E),
        avgDiscountedValue P φ c k x = lam ∧
        avgDiscountedValue P φ c k x =
          avgDiscountedReward P φ c k x (AdmissibleStrategy.ofStationary u_hat hu_hat)) := by
  obtain ⟨w, lam, u_hat, hu_meas, _, hbell_sup, hbell_att, hcor1_val⟩ := cor1 hA1 hA2 c
  let m : ℝ := ⨅ y : E, w y
  let w_pos : E →ᵇ ℝ := w - BoundedContinuousFunction.const E m
  have hw_pos_nonneg : ∀ y : E, 0 ≤ w_pos y := fun y ↦
    sub_nonneg.mpr (ciInf_le w.isBounded_range.bddBelow y)
  have hsub_fn : (w_pos : E → ℝ) = fun y ↦ w y - m := by
    ext y
    simp [w_pos]
  have hbell_pos_le : ∀ (x : E) (a : U),
      c (x, a) - lam + ∫ y, w_pos y ∂P (x, a) ≤ w_pos x := by
    intro x a
    have hint : ∫ y, w_pos y ∂P (x, a) = (∫ y, w y ∂P (x, a)) - m := by
      rw [hsub_fn, integral_sub (f := fun y ↦ w y) (g := fun _ ↦ m)
        ((BoundedMeasurable.ofBCF w).integrable (P (x, a))) (integrable_const m), integral_const]
      simp [Measure.real, measure_univ]
    have hsup : c (x, a) - lam + ∫ y, w y ∂P (x, a) ≤ w x := by
      rw [hbell_sup x]
      have hstage : Continuous (fun b : U ↦ c (x, b) - lam + ∫ y, w y ∂P (x, b)) :=
        ((c.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).add
          ((hA2 w).comp (continuous_const.prodMk continuous_id))
      have hbdd : BddAbove (Set.range fun b : U ↦ c (x, b) - lam + ∫ y, w y ∂P (x, b)) := by
        simpa using isCompact_univ.bddAbove_image hstage.continuousOn
      exact le_ciSup hbdd a
    rw [hint]
    simp only [w_pos, sub_apply, BoundedContinuousFunction.const_apply]
    linarith
  have hbell_pos_eq : ∀ x : E,
      c (x, u_hat x) - lam + ∫ y, w_pos y ∂P (x, u_hat x) = w_pos x := by
    intro x
    have hint : ∫ y, w_pos y ∂P (x, u_hat x) = (∫ y, w y ∂P (x, u_hat x)) - m := by
      rw [hsub_fn, integral_sub (f := fun y ↦ w y) (g := fun _ ↦ m)
        ((BoundedMeasurable.ofBCF w).integrable (P (x, u_hat x))) (integrable_const m),
        integral_const]
      simp [Measure.real, measure_univ]
    rw [hint]
    simp only [w_pos, sub_apply, BoundedContinuousFunction.const_apply]
    linarith [hbell_att x]
  refine ⟨lam, u_hat, hu_meas, fun x ↦ (hcor1_val x).1, fun k x ↦ ?_⟩
  have : Nonempty (AdmissibleStrategy E U) := ⟨AdmissibleStrategy.ofStationary u_hat hu_meas⟩
  obtain ⟨hab_le, hab_ge⟩ := abel_discounted_reward_bounds hA2 hφ c w_pos hw_pos_nonneg lam
    u_hat hu_meas hbell_pos_le hbell_pos_eq k x
  let B : ℝ := ‖c‖ + |lam| + φ k * ‖w_pos‖
  have hB_lam : ∀ _ : ℕ, |lam| ≤ B := fun _ ↦ by
    have : 0 ≤ ‖c‖ := norm_nonneg c
    have : 0 ≤ φ k * ‖w_pos‖ := mul_nonneg (hφ.nonneg k) (norm_nonneg w_pos)
    linarith [le_abs_self lam]
  have hB_rew : ∀ V : AdmissibleStrategy E U, ∀ n : ℕ,
      |(discountPartialSum φ k n)⁻¹ *
        ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V| ≤ B := fun V n ↦ by
    refine (abs_normalized_avgDiscountedReward_le hφ c k x V n).trans ?_
    have : 0 ≤ |lam| := abs_nonneg lam
    have : 0 ≤ φ k * ‖w_pos‖ := mul_nonneg (hφ.nonneg k) (norm_nonneg w_pos)
    linarith
  have h_all_le : ∀ V : AdmissibleStrategy E U, avgDiscountedReward P φ c k x V ≤ lam := by
    intro V
    have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
    rw [← hconst_lim]
    refine liminf_le_liminf_of_eventually_le_add (hB_rew V) hB_lam
      (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (φ k * w_pos x)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpos := hφ.partialSum_pos k hn
    have hne : discountPartialSum φ k n ≠ 0 := ne_of_gt hpos
    calc
      (discountPartialSum φ k n)⁻¹ *
          ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j) ∂trajMeasure P x V
        ≤ (discountPartialSum φ k n)⁻¹ * (discountPartialSum φ k n * lam + φ k * w_pos x) :=
          mul_le_mul_of_nonneg_left (hab_le V n) (inv_nonneg.mpr hpos.le)
      _ = lam + (φ k * w_pos x) * (discountPartialSum φ k n)⁻¹ := by
          field_simp [hne]
  have h_opt_eq :
      avgDiscountedReward P φ c k x (AdmissibleStrategy.ofStationary u_hat hu_meas) = lam := by
    have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
    rw [← hconst_lim]
    refine liminf_eq_liminf_of_eventually_abs_sub_le
      (hB_rew (AdmissibleStrategy.ofStationary u_hat hu_meas)) hB_lam
      (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (φ k * ‖w_pos‖)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpos := hφ.partialSum_pos k hn
    have hne : discountPartialSum φ k n ≠ 0 := ne_of_gt hpos
    have h1 := hab_le (AdmissibleStrategy.ofStationary u_hat hu_meas) n
    have h2 := hab_ge n
    have hwx_le : φ k * w_pos x ≤ φ k * ‖w_pos‖ :=
      mul_le_mul_of_nonneg_left ((le_abs_self (w_pos x)).trans (w_pos.norm_coe_le_norm x))
        (hφ.nonneg k)
    rw [abs_le]
    constructor
    · calc
        -((φ k * ‖w_pos‖) * (discountPartialSum φ k n)⁻¹)
          = (discountPartialSum φ k n)⁻¹ *
              (discountPartialSum φ k n * lam - φ k * ‖w_pos‖) - lam := by
            field_simp [hne]; ring
        _ ≤ (discountPartialSum φ k n)⁻¹ *
              ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
                ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) - lam := by
            gcongr
    · calc
        (discountPartialSum φ k n)⁻¹ *
            ∫ ω, ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) - lam
          ≤ (discountPartialSum φ k n)⁻¹ *
              (discountPartialSum φ k n * lam + φ k * ‖w_pos‖) - lam := by
            gcongr
            linarith
        _ = (φ k * ‖w_pos‖) * (discountPartialSum φ k n)⁻¹ := by
            field_simp [hne]; ring
  have hval_eq : avgDiscountedValue P φ c k x = lam := by
    rw [avgDiscountedValue_def]
    refine le_antisymm (ciSup_le h_all_le) ?_
    rw [← h_opt_eq]
    exact le_ciSup ⟨lam, by rintro _ ⟨V, rfl⟩; exact h_all_le V⟩
      (AdmissibleStrategy.ofStationary u_hat hu_meas)
  exact ⟨hval_eq, hval_eq.trans h_opt_eq.symm⟩

end StationaryOptimality

end Papers.arxiv_2306_14224
