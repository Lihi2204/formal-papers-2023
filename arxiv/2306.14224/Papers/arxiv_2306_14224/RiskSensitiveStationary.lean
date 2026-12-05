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

public import Papers.arxiv_2306_14224.RiskSensitiveTower

/-!
# Stationary Risk-Sensitive Bellman Equation and Optimality (`Corollary 6`)

Time-homogeneous specialization ($\phi(i) \equiv 1$) of Theorem 3 (`Corollary 6`, `Ge.tex`,
`\label{cor6}`), establishing existence of a stationary solution $(w^\gamma, \lambda^\gamma)$
and an optimal stationary Markov selector $\hat{u}^\gamma$ for $v^\gamma(x)$.

## Main declarations

- `Papers.«arxiv-2306.14224».cor6`: Corollary 6 (`Ge.tex`, `\label{cor6}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [OpensMeasurableSpace (E × U)]

/-- **Corollary 6** (`Ge.tex`, `\label{cor6}`): Under `(A.1)`, `(A.2)`, and either `(B.1)` or
`(B.2)`, for any $\gamma \ne 0$, there exist $w^\gamma \in C_b(E)$ with
$\inf_{y \in E} w^\gamma(y) = 0$, a constant $\lambda^\gamma \in \mathbb{R}$, and a Borel
measurable selector $\hat{u}^\gamma : E \to U$ solving the stationary risk-sensitive Bellman
equations `\eqref{B4n}` ($\gamma < 0$) and `\eqref{B4p}` ($\gamma > 0$), with
$w^\gamma(x) \le \|\gamma c\|_{sp} + \ln K$ under `(B.1)` and $w^\gamma(x) \le r(\gamma)$ under
`(B.2)`, and $v^\gamma(x) = I_x^\gamma(\hat{u}^\gamma) = \lambda^\gamma$ for all $x \in E$. -/
theorem cor6 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    (c : (E × U) →ᵇ ℝ) {γ : ℝ} (hγ : γ ≠ 0) (hreg : RiskBellmanRegime P c Δ γ) :
    ∃ (w : E →ᵇ ℝ) (lam : ℝ) (u_hat : E → U) (hu_hat : Measurable u_hat),
      (⨅ y : E, w y = 0) ∧
      (∀ x, 0 ≤ w x) ∧
      (∀ K : ℝ, SatisfiesB1 P K → ∀ x, w x ≤ rawSpan (fun q ↦ γ * c q) + Real.log K) ∧
      (SatisfiesB2 c Δ γ → ∀ x, w x ≤ riskSmallRadius c Δ γ) ∧
      (∀ x, w x =
        if 0 < γ then
          ⨆ a : U, ((c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a)))
        else
          ⨅ a : U, ((c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a)))) ∧
      (∀ x, w x = (c (x, u_hat x) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, u_hat x))) ∧
      (∀ x, riskValue P c γ x = lam ∧
        riskValue P c γ x = riskReward P c γ x (AdmissibleStrategy.ofStationary u_hat hu_hat)) := by
  let isMax : Bool := decide (0 < γ)
  let φ₁ : ℕ → ℝ := fun _ ↦ 1
  obtain ⟨w_star, hfix, htends, hB1_norm, hB2_norm⟩ :=
    exists_fixedPoint_riskBellmanOp hA1 hA2 isGeneralDiscount_const_one c γ isMax hreg
  have hiter_const : ∀ (n i : ℕ),
      ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0).toSeq i =
        ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0).toSeq 0 := by
    intro n
    induction n with
    | zero => intro i; rfl
    | succ n ih =>
      intro i
      simp only [Function.iterate_succ_apply']
      ext x
      simp only [riskBellmanOp_toSeq, sub_apply,
        BoundedContinuousFunction.const_apply]
      have hslice : riskBellmanSlice hA2 isGeneralDiscount_const_one c γ isMax
          ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0) i =
          riskBellmanSlice hA2 isGeneralDiscount_const_one c γ isMax
          ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0) 0 := by
        ext z
        simp only [riskBellmanSlice_apply, riskBellmanKernel_def, one_mul, ih (i + 1), ih 1]
      rw [hslice]
  have hw_const : ∀ i : ℕ, w_star.toSeq i = w_star.toSeq 0 := by
    intro i
    ext x
    have hlim_i : Tendsto (fun n ↦
        ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0).toSeq i x)
        atTop (𝓝 (w_star.toSeq i x)) := by
      rw [Metric.tendsto_nhds] at htends ⊢
      intro ε hε
      filter_upwards [htends ε hε] with n hn
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hn
      exact (((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0 - w_star).toSeq i)
        |>.norm_coe_le_norm x |>.trans_lt
        ((((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0 -
          w_star).norm_toSeq_le_spanSupNorm i).trans_lt hn)
    have hlim_0 : Tendsto (fun n ↦
        ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0).toSeq 0 x)
        atTop (𝓝 (w_star.toSeq 0 x)) := by
      rw [Metric.tendsto_nhds] at htends ⊢
      intro ε hε
      filter_upwards [htends ε hε] with n hn
      rw [Real.dist_eq]
      rw [dist_eq_norm] at hn
      exact (((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0 - w_star).toSeq 0)
        |>.norm_coe_le_norm x |>.trans_lt
        ((((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0 -
          w_star).norm_toSeq_le_spanSupNorm 0).trans_lt hn)
    have heq_seq :
        (fun n ↦ ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0).toSeq i x) =
        fun n ↦ ((riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax)^[n] 0).toSeq 0 x := by
      ext n; rw [hiter_const n i]
    rw [heq_seq] at hlim_i
    exact tendsto_nhds_unique hlim_i hlim_0
  let m : ℝ := ⨅ y : E, w_star.toSeq 0 y
  let w : E →ᵇ ℝ := w_star.toSeq 0 - BoundedContinuousFunction.const E m
  have hw_nonneg : ∀ x, 0 ≤ w x := fun x ↦
    sub_nonneg.mpr (ciInf_le (w_star.toSeq 0).isBounded_range.bddBelow x)
  have hw_inf : ⨅ y : E, w y = 0 := by
    refine le_antisymm ?_ (le_ciInf fun y ↦ hw_nonneg y)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right m hε)
    have hle : (⨅ z : E, w z) ≤ w y :=
      ciInf_le w.isBounded_range.bddBelow y
    have hwy : w y < ε := by
      change w_star.toSeq 0 y - m < ε; linarith
    linarith
  have hw_le_norm : ∀ x, w x ≤ ‖w_star‖ := by
    intro x
    rw [TimeSpanBCF.norm_def]
    have hm_ge : w_star.toSeq 0 x - rawSpan (w_star.toSeq 0) ≤ m := by
      refine le_ciInf fun z ↦ ?_
      have hz := sub_le_rawSpan (w_star.toSeq 0).isBounded_range.bddAbove
        (w_star.toSeq 0).isBounded_range.bddBelow x z
      linarith
    have hsub : w x ≤ rawSpan (w_star.toSeq 0) := by
      change w_star.toSeq 0 x - m ≤ _; linarith
    exact hsub.trans (w_star.rawSpan_le_spanSupNorm 0)
  let lam : ℝ :=
    (riskBellmanSlice hA2 isGeneralDiscount_const_one c γ isMax w_star 0
      (Classical.arbitrary E)) / γ
  have hlam_mul : lam * γ =
      riskBellmanSlice hA2 isGeneralDiscount_const_one c γ isMax w_star 0 (Classical.arbitrary E) :=
    div_mul_cancel₀ _ hγ
  have hshift0 : w_star.toSeq 1 = w + BoundedContinuousFunction.const E m := by
    rw [hw_const 1]; ext y; simp [w]
  have hbell_opt : ∀ x : E,
      w x =
        if 0 < γ then
          ⨆ a : U, ((c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a)))
        else
          ⨅ a : U, ((c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a))) := by
    intro x
    have hfix_0x : (riskBellmanOp hA2 isGeneralDiscount_const_one c γ isMax w_star).toSeq 0 x =
        w_star.toSeq 0 x :=
      congrArg (fun z : TimeSpanBCF E ↦ z.toSeq 0 x) hfix
    have hraw : w x =
        riskBellmanSlice hA2 isGeneralDiscount_const_one c γ isMax w_star 0 x - lam * γ - m := by
      change w_star.toSeq 0 x - m = _
      rw [← hfix_0x, riskBellmanOp_toSeq, sub_apply, BoundedContinuousFunction.const_apply,
        hlam_mul]
    have hstage_eq : ∀ a : U,
        riskBellmanKernel P φ₁ c γ w_star 0 (x, a) - lam * γ - m =
          (c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a)) := by
      intro a
      rw [riskBellmanKernel_eq, hshift0, log_integral_exp_add_const (P (x, a)) w m]
      dsimp only [φ₁]
      ring
    have hcont_a : Continuous (fun a : U ↦ riskBellmanKernel P φ₁ c γ w_star 0 (x, a)) :=
      (continuous_riskBellmanKernel hA2 φ₁ c γ w_star 0).comp
        (continuous_const.prodMk continuous_id)
    rw [hraw]
    by_cases hγpos : 0 < γ
    · have his : isMax = true := decide_eq_true hγpos
      simp only [hγpos, ↓reduceIte]
      rw [riskBellmanSlice_apply]
      simp only [his, ↓reduceIte]
      have hbdd : BddAbove (Set.range fun a : U ↦ riskBellmanKernel P φ₁ c γ w_star 0 (x, a)) := by
        simpa using isCompact_univ.bddAbove_image hcont_a.continuousOn
      have hbdd' : BddAbove (Set.range fun a : U ↦
          riskBellmanKernel P φ₁ c γ w_star 0 (x, a) - lam * γ - m) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M - lam * γ - m, by rintro _ ⟨a, rfl⟩; linarith [hM ⟨a, rfl⟩]⟩
      refine le_antisymm ?_ ?_
      · have h1 : (⨆ a : U, riskBellmanKernel P φ₁ c γ w_star 0 (x, a)) ≤
            (⨆ a : U, ((c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a)))) +
            lam * γ + m := by
          simp_rw [← hstage_eq]
          refine ciSup_le fun a ↦ ?_
          linarith [le_ciSup hbdd' a]
        linarith
      · refine ciSup_le fun a ↦ ?_
        rw [← hstage_eq a]
        linarith [le_ciSup hbdd a]
    · have his : isMax = false := decide_eq_false hγpos
      simp only [hγpos, ↓reduceIte]
      rw [riskBellmanSlice_apply, his]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hbdd : BddBelow (Set.range fun a : U ↦ riskBellmanKernel P φ₁ c γ w_star 0 (x, a)) := by
        simpa using isCompact_univ.bddBelow_image hcont_a.continuousOn
      have hbdd' : BddBelow (Set.range fun a : U ↦
          riskBellmanKernel P φ₁ c γ w_star 0 (x, a) - lam * γ - m) := by
        obtain ⟨L, hL⟩ := hbdd
        exact ⟨L - lam * γ - m, by rintro _ ⟨a, rfl⟩; linarith [hL ⟨a, rfl⟩]⟩
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun a ↦ ?_
        rw [← hstage_eq a]
        linarith [ciInf_le hbdd a]
      · have h1 : (⨅ a : U,
            ((c (x, a) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, a)))) + lam * γ + m ≤
            ⨅ a : U, riskBellmanKernel P φ₁ c γ w_star 0 (x, a) := by
          simp_rw [← hstage_eq]
          refine le_ciInf fun a ↦ ?_
          linarith [ciInf_le hbdd' a]
        linarith
  let stage0 : (E × U) →ᵇ ℝ :=
    { toFun := fun q ↦ (c q - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P q)
      continuous_toFun := by
        refine ((c.continuous.sub continuous_const).mul continuous_const).add ?_
        refine Continuous.log (hA2 {
          toFun := fun y ↦ Real.exp (w y)
          continuous_toFun := Real.continuous_exp.comp w.continuous
          map_bounded' := ⟨2 * Real.exp ‖w‖, fun y₁ y₂ ↦ by
            have hb : ∀ y : E, |Real.exp (w y)| ≤ Real.exp ‖w‖ := fun y ↦ by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm y))
            rw [Real.dist_eq]
            have h1 := hb y₁
            have h2 := hb y₂
            have htri := abs_sub_le (Real.exp (w y₁)) 0 (Real.exp (w y₂))
            simp only [sub_zero, zero_sub, abs_neg] at htri
            exact htri.trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)⟩ }) ?_
        intro q
        exact (integral_exp_pos (P q) w).ne'
      map_bounded' := ⟨2 * ((‖c‖ + |lam|) * |γ| + ‖w‖), fun q₁ q₂ ↦ by
        have hb : ∀ q : E × U,
            |(c q - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P q)| ≤
              (‖c‖ + |lam|) * |γ| + ‖w‖ := by
          intro q
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul]
            exact mul_le_mul_of_nonneg_right
              ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm q) le_rfl)) (abs_nonneg γ)
          · have hZ_le : ∫ y, Real.exp (w y) ∂P q ≤ Real.exp ‖w‖ := by
              calc
                ∫ y, Real.exp (w y) ∂P q ≤ ∫ _y, Real.exp ‖w‖ ∂P q :=
                  integral_mono
                    (Integrable.of_bound
                      (Real.continuous_exp.measurable.comp
                        w.continuous.measurable).aestronglyMeasurable
                      (Real.exp ‖w‖) (ae_of_all _ fun y ↦ by
                        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm y))))
                    (integrable_const _) fun y ↦
                      Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm y))
                _ = Real.exp ‖w‖ := by simp
            have hZ_low : Real.exp (-‖w‖) ≤ ∫ y, Real.exp (w y) ∂P q := by
              calc
                Real.exp (-‖w‖) = ∫ _y, Real.exp (-‖w‖) ∂P q := by simp
                _ ≤ ∫ y, Real.exp (w y) ∂P q :=
                  integral_mono (integrable_const _)
                    (Integrable.of_bound
                      (Real.continuous_exp.measurable.comp
                        w.continuous.measurable).aestronglyMeasurable
                      (Real.exp ‖w‖) (ae_of_all _ fun y ↦ by
                        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                        exact Real.exp_le_exp.mpr ((le_abs_self _).trans (w.norm_coe_le_norm y))))
                    fun y ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (w.norm_coe_le_norm y))
            rw [abs_le]
            constructor
            · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
            · have := Real.log_le_log (integral_exp_pos (P q) w) hZ_le; rwa [Real.log_exp] at this
        rw [Real.dist_eq]
        have h1 := hb q₁
        have h2 := hb q₂
        have htri := abs_sub_le
          ((c q₁ - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P q₁)) 0
          ((c q₂ - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P q₂))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        exact htri.trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)⟩ }
  have hsel : ∃ u : E → U, Measurable u ∧
      ∀ x : E, w x = (c (x, u x) - lam) * γ + Real.log (∫ y, Real.exp (w y) ∂P (x, u x)) := by
    by_cases hγpos : 0 < γ
    · obtain ⟨u, hum, hu_max⟩ := exists_measurable_argmax_compact stage0.continuous
      refine ⟨u, hum, fun x ↦ ?_⟩
      rw [hbell_opt x]; simp only [hγpos, ↓reduceIte]
      exact (hu_max x).symm
    · obtain ⟨u, hum, hu_min⟩ := exists_measurable_argmin_compact stage0.continuous
      refine ⟨u, hum, fun x ↦ ?_⟩
      rw [hbell_opt x]; simp only [hγpos, ↓reduceIte]
      exact (hu_min x).symm
  obtain ⟨u_hat, hu_meas, hbell_att⟩ := hsel
  refine ⟨w, lam, u_hat, hu_meas, hw_inf, hw_nonneg,
    fun K hB1 x ↦ (hw_le_norm x).trans (hB1_norm K hB1),
    fun hB2 x ↦ (hw_le_norm x).trans (hB2_norm hB2),
    hbell_opt, hbell_att, ?_⟩
  intro x
  have : Nonempty (AdmissibleStrategy E U) :=
    ⟨AdmissibleStrategy.ofStationary u_hat hu_meas⟩
  let Cw := ‖w_star‖
  have hbw : ∀ (j : ℕ) (y : E), |w y| ≤ Cw := fun _ y ↦ by
    rw [abs_of_nonneg (hw_nonneg y)]; exact hw_le_norm y
  have hbound_V : ∀ (V : AdmissibleStrategy E U) (n : ℕ),
      |(γ * discountPartialSum φ₁ 0 n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ₁ (0 + j) * c (ω j))
          ∂trajMeasure P x V)| ≤ ‖c‖ := by
    intro V n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [norm_nonneg c]
    · have hsum_pos := isGeneralDiscount_const_one.partialSum_pos 0 hn
      let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ₁ (0 + j) * c (ω j)
      have hYn_meas : Measurable Yn :=
        Finset.measurable_sum (Finset.range n) fun j _ ↦
          (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      have hYn_abs_le : ∀ ω, |Yn ω| ≤ discountPartialSum φ₁ 0 n * ‖c‖ := by
        intro ω
        calc
          |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, φ₁ (0 + j) * ‖c‖ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg zero_le_one]
                exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) zero_le_one
          _ = (∑ j ∈ Finset.range n, φ₁ (0 + j)) * ‖c‖ := by rw [Finset.sum_mul]
          _ = discountPartialSum φ₁ 0 n * ‖c‖ := by rw [sum_range_discount_eq]
      have hint_exp : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
        Integrable.of_bound
          ((Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable)
          (Real.exp (|γ| * (discountPartialSum φ₁ 0 n * ‖c‖))) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ))))
      have hZ_le : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
          Real.exp (|γ| * discountPartialSum φ₁ 0 n * ‖c‖) := by
        calc
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
            ≤ ∫ _ω, Real.exp (|γ| * discountPartialSum φ₁ 0 n * ‖c‖) ∂trajMeasure P x V :=
              integral_mono hint_exp (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : γ * Yn ω ≤ |γ| * |Yn ω| := (le_abs_self _).trans_eq (abs_mul _ _)
                have h2 : |γ| * |Yn ω| ≤ |γ| * (discountPartialSum φ₁ 0 n * ‖c‖) :=
                  mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ)
                linarith [show |γ| * (discountPartialSum φ₁ 0 n * ‖c‖) =
                  |γ| * discountPartialSum φ₁ 0 n * ‖c‖ by ring])
          _ = Real.exp (|γ| * discountPartialSum φ₁ 0 n * ‖c‖) := by simp
      have hZ_low : Real.exp (-(|γ| * discountPartialSum φ₁ 0 n * ‖c‖)) ≤
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
        calc
          Real.exp (-(|γ| * discountPartialSum φ₁ 0 n * ‖c‖))
            = ∫ _ω, Real.exp (-(|γ| * discountPartialSum φ₁ 0 n * ‖c‖)) ∂trajMeasure P x V :=
              by simp
          _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
              integral_mono (integrable_const _) hint_exp fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
                have h2 : |γ| * |Yn ω| ≤ |γ| * discountPartialSum φ₁ 0 n * ‖c‖ := by
                  have := mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ)
                  linarith [show |γ| * (discountPartialSum φ₁ 0 n * ‖c‖) =
                    |γ| * discountPartialSum φ₁ 0 n * ‖c‖ by ring]
                linarith)
      have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
        lt_of_lt_of_le (Real.exp_pos _) hZ_low
      have hlog_abs : |Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤
          |γ| * discountPartialSum φ₁ 0 n * ‖c‖ := by
        rw [abs_le]
        constructor
        · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
        · have := Real.log_le_log hZ_pos hZ_le; rwa [Real.log_exp] at this
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
      have hs_ne : discountPartialSum φ₁ 0 n ≠ 0 := hsum_pos.ne'
      have ha_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
      calc
        (|γ| * discountPartialSum φ₁ 0 n)⁻¹ * |Real.log (∫ ω, Real.exp
          (γ * Yn ω) ∂trajMeasure P x V)|
          ≤ (|γ| * discountPartialSum φ₁ 0 n)⁻¹ * (|γ| * discountPartialSum φ₁ 0 n * ‖c‖) :=
            mul_le_mul_of_nonneg_left hlog_abs
              (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) hsum_pos.le))
        _ = ‖c‖ := by field_simp
  have h_all_le : ∀ V : AdmissibleStrategy E U, riskReward P c γ x V ≤ lam := by
    intro V
    have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
    rw [← hconst_lim]
    refine liminf_le_liminf_of_eventually_le_add (B := ‖c‖ + |lam|)
      (fun n ↦ (hbound_V V n).trans (le_add_of_nonneg_right (abs_nonneg lam)))
      (fun _ ↦ le_add_of_nonneg_left (norm_nonneg c))
      (tendsto_const_mul_inv_of_tendsto_atTop
        (isGeneralDiscount_const_one.tendsto_partialSum_atTop 0) (2 * Cw * |γ|⁻¹)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hsum_pos := isGeneralDiscount_const_one.partialSum_pos 0 hn
    have hhs_ne : discountPartialSum φ₁ 0 n ≠ 0 := hsum_pos.ne'
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ₁ (0 + j) * c (ω j)
    have hYn_meas : Measurable Yn :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      have hlow : Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) ≤
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
        calc
          Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) =
              ∫ _ω, Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) ∂trajMeasure P x V := by simp
          _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
            integral_mono (integrable_const _)
              (Integrable.of_bound
                ((Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable)
                (Real.exp (|γ| * ((n : ℝ) * ‖c‖))) (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                  calc
                    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                        rw [abs_mul, abs_of_nonneg zero_le_one]
                        exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                    _ = (n : ℝ) * ‖c‖ := by simp))
              fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
                have h2 : |γ| * |Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                  calc
                    |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                        Finset.abs_sum_le_sum_abs _ _
                    _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                        rw [abs_mul, abs_of_nonneg zero_le_one]
                        exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                    _ = (n : ℝ) * ‖c‖ := by simp
                linarith)
      exact lt_of_lt_of_le (Real.exp_pos _) hlow
    have hsum_lam : (∑ j ∈ Finset.range n, φ₁ (0 + j) * lam) = discountPartialSum φ₁ 0 n * lam := by
      simp [φ₁, discountPartialSum_const_one]
    by_cases hγpos : 0 < γ
    · have htele := integral_exp_weighted_reward_le c (fun _ ↦ γ) (fun _ ↦ lam)
        (fun _ ↦ w) (fun _ ↦ w.continuous.measurable) hbw n
        (fun j _ y a ↦ by
          have hb := hbell_opt y
          simp only [hγpos, ↓reduceIte] at hb
          have hbdd : BddAbove (Set.range fun b : U ↦
              (c (y, b) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, b))) := by
            have hcont_b : Continuous (fun b : U ↦ stage0 (y, b)) :=
              stage0.continuous.comp (continuous_const.prodMk continuous_id)
            simpa [stage0] using isCompact_univ.bddAbove_image hcont_b.continuousOn
          have hle := (le_ciSup hbdd a).trans_eq hb.symm
          linarith [show γ * (c (y, a) - lam) = (c (y, a) - lam) * γ by ring])
        x V
      have hexp_bound : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
          Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x + Cw) := by
        calc
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
            = (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - Cw)
                ∂trajMeasure P x V) * Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) := by
              rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only; rw [← Real.exp_add]; congr 1; ring
          _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
                ∂trajMeasure P x V) * Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine integral_mono
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    (((hYn_meas.const_mul γ).sub measurable_const).sub
                      measurable_const)).aestronglyMeasurable
                  (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * (discountPartialSum φ₁ 0 n * lam) + Cw|))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    have h1 : |γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - Cw| ≤
                        |γ * Yn ω| + |γ * (discountPartialSum φ₁ 0 n * lam) + Cw| := by
                      have : γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - Cw =
                          γ * Yn ω - (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) := by ring
                      rw [this]; exact abs_sub _ _
                    have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                      calc
                        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                            rw [abs_mul, abs_of_nonneg zero_le_one]
                            exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                        _ = (n : ℝ) * ‖c‖ := by simp
                    linarith))
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                      ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                        measurable_const).const_mul _).add
                      (w.continuous.measurable.comp
                        (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                  (Real.exp ((∑ _j ∈ Finset.range n, |γ| * (‖c‖ + |lam|)) + Cw))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    refine (abs_add_le _ _).trans (add_le_add ?_ (hbw n (ω n).1))
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl))
                      (abs_nonneg _)))
                fun ω ↦ Real.exp_le_exp.mpr ?_
              have hsum_split : ∑ j ∈ Finset.range n, γ * (c (ω j) - lam) =
                  γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) := by
                dsimp only [Yn, φ₁]
                rw [discountPartialSum_const_one, Finset.mul_sum]
                simp only [mul_sub, Finset.sum_sub_distrib, one_mul, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]
                ring
              have hwn : -Cw ≤ w (ω n).1 := neg_le_of_abs_le (hbw n (ω n).1)
              linarith
          _ ≤ Real.exp (w x) * Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) :=
              mul_le_mul_of_nonneg_right htele (Real.exp_pos _).le
          _ = Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x + Cw) := by
              rw [← Real.exp_add]; congr 1; ring
      have hlog_le := Real.log_le_log hZ_pos hexp_bound
      rw [Real.log_exp] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (inv_nonneg.mpr (mul_pos hγpos hsum_pos).le)
      have hwk : w x ≤ Cw := (le_abs_self _).trans (hbw 0 x)
      have habs_γ : |γ| = γ := abs_of_pos hγpos
      have halg : (γ * discountPartialSum φ₁ 0 n)⁻¹ *
          (γ * (discountPartialSum φ₁ 0 n * lam) + w x + Cw) ≤
          lam + (2 * Cw * |γ|⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ := by
        rw [habs_γ]
        have h1 : (γ * discountPartialSum φ₁ 0 n)⁻¹ *
            (γ * (discountPartialSum φ₁ 0 n * lam) + w x + Cw) =
            lam + (w x + Cw) * (γ * discountPartialSum φ₁ 0 n)⁻¹ := by
          field_simp [hγ, hhs_ne]; ring
        have h2 : (w x + Cw) * (γ * discountPartialSum φ₁ 0 n)⁻¹ ≤
            (2 * Cw * γ⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ := by
          have : (2 * Cw * γ⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ =
              (2 * Cw) * (γ * discountPartialSum φ₁ 0 n)⁻¹ := by field_simp [hγ, hhs_ne]
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (inv_nonneg.mpr (mul_pos hγpos hsum_pos).le)
        linarith
      exact hmul.trans halg
    · push Not at hγpos
      have hγneg : γ < 0 := lt_of_le_of_ne hγpos hγ
      have htele := integral_exp_weighted_reward_ge c (fun _ ↦ γ) (fun _ ↦ lam)
        (fun _ ↦ w) (fun _ ↦ w.continuous.measurable) hbw n
        (fun j _ y a ↦ by
          have hb := hbell_opt y
          simp only [not_lt.mpr hγpos, ↓reduceIte] at hb
          have hbdd : BddBelow (Set.range fun b : U ↦
              (c (y, b) - lam) * γ + Real.log (∫ z, Real.exp (w z) ∂P (y, b))) := by
            have hcont_b : Continuous (fun b : U ↦ stage0 (y, b)) :=
              stage0.continuous.comp (continuous_const.prodMk continuous_id)
            simpa [stage0] using isCompact_univ.bddBelow_image hcont_b.continuousOn
          have hle := hb.le.trans (ciInf_le hbdd a)
          linarith [show γ * (c (y, a) - lam) = (c (y, a) - lam) * γ by ring])
        x V
      have hexp_low : Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x - Cw) ≤
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
        calc
          Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x - Cw)
            = Real.exp (w x) * Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
                ∂trajMeasure P x V) * Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) :=
              mul_le_mul_of_nonneg_right htele (Real.exp_pos _).le
          _ ≤ (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + Cw)
                ∂trajMeasure P x V) * Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine integral_mono
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                      ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                        measurable_const).const_mul _).add
                      (w.continuous.measurable.comp
                        (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                  (Real.exp ((∑ _j ∈ Finset.range n, |γ| * (‖c‖ + |lam|)) + Cw))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    refine (abs_add_le _ _).trans (add_le_add ?_ (hbw n (ω n).1))
                    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                    rw [abs_mul]
                    exact mul_le_mul_of_nonneg_left
                      ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl))
                      (abs_nonneg _)))
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    (((hYn_meas.const_mul γ).sub measurable_const).add
                      measurable_const)).aestronglyMeasurable
                  (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * (discountPartialSum φ₁ 0 n * lam) - Cw|))
                  (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    have h1 : |γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + Cw| ≤
                        |γ * Yn ω| + |γ * (discountPartialSum φ₁ 0 n * lam) - Cw| := by
                      have : γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + Cw =
                          γ * Yn ω - (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) := by ring
                      rw [this]; exact abs_sub _ _
                    have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                      calc
                        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                            rw [abs_mul, abs_of_nonneg zero_le_one]
                            exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                        _ = (n : ℝ) * ‖c‖ := by simp
                    linarith))
                fun ω ↦ Real.exp_le_exp.mpr ?_
              have hsum_split : ∑ j ∈ Finset.range n, γ * (c (ω j) - lam) =
                  γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) := by
                dsimp only [Yn, φ₁]
                rw [discountPartialSum_const_one, Finset.mul_sum]
                simp only [mul_sub, Finset.sum_sub_distrib, one_mul, Finset.sum_const,
                  Finset.card_range, nsmul_eq_mul]
                ring
              have hwn : w (ω n).1 ≤ Cw := (le_abs_self _).trans (hbw n (ω n).1)
              linarith
          _ = ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
              rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only; rw [← Real.exp_add]; congr 1; ring
      have hlog_ge := Real.log_le_log (Real.exp_pos _) hexp_low
      rw [Real.log_exp] at hlog_ge
      have hneg_inv : (γ * discountPartialSum φ₁ 0 n)⁻¹ ≤ 0 :=
        inv_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hγneg.le hsum_pos.le)
      have hmul := mul_le_mul_of_nonpos_left hlog_ge hneg_inv
      have hwk : 0 ≤ w x := hw_nonneg x
      have habs_γ : |γ| = -γ := abs_of_neg hγneg
      have halg : (γ * discountPartialSum φ₁ 0 n)⁻¹ *
          (γ * (discountPartialSum φ₁ 0 n * lam) + w x - Cw) ≤
          lam + (2 * Cw * |γ|⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ := by
        rw [habs_γ]
        have h1 : (γ * discountPartialSum φ₁ 0 n)⁻¹ *
            (γ * (discountPartialSum φ₁ 0 n * lam) + w x - Cw) =
            lam + (Cw - w x) * ((-γ) * discountPartialSum φ₁ 0 n)⁻¹ := by
          field_simp [hγ, hhs_ne]; ring
        have h2 : (Cw - w x) * ((-γ) * discountPartialSum φ₁ 0 n)⁻¹ ≤
            (2 * Cw * (-γ)⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ := by
          have : (2 * Cw * (-γ)⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ =
              (2 * Cw) * ((-γ) * discountPartialSum φ₁ 0 n)⁻¹ := by field_simp [hγ, hhs_ne]
          rw [this]
          have hCw0 : 0 ≤ Cw := norm_nonneg w_star
          exact mul_le_mul_of_nonneg_right (by linarith)
            (inv_nonneg.mpr (mul_pos (neg_pos.mpr hγneg) hsum_pos).le)
        linarith
      exact hmul.trans halg
  have h_opt_eq :
      riskReward P c γ x (AdmissibleStrategy.ofStationary u_hat hu_meas) = lam := by
    have hconst_lim : liminf (fun _ : ℕ ↦ lam) atTop = lam := tendsto_const_nhds.liminf_eq
    rw [← hconst_lim]
    refine liminf_eq_liminf_of_eventually_abs_sub_le (B := ‖c‖ + |lam|)
      (fun n ↦ (hbound_V _ n).trans (le_add_of_nonneg_right (abs_nonneg lam)))
      (fun _ ↦ le_add_of_nonneg_left (norm_nonneg c))
      (tendsto_const_mul_inv_of_tendsto_atTop
        (isGeneralDiscount_const_one.tendsto_partialSum_atTop 0) (2 * Cw * |γ|⁻¹)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hsum_pos := isGeneralDiscount_const_one.partialSum_pos 0 hn
    have hhs_ne : discountPartialSum φ₁ 0 n ≠ 0 := hsum_pos.ne'
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ₁ (0 + j) * c (ω j)
    have hYn_meas : Measurable Yn :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
    have htele := integral_exp_weighted_reward_eq_ofMarkov c (fun _ ↦ γ)
      (fun _ ↦ lam) (fun _ ↦ w)
      (fun _ ↦ w.continuous.measurable) hbw 0 (fun _ ↦ u_hat) (fun _ ↦ hu_meas) n
      (fun j _ y ↦ by
        have hb := hbell_att y
        linarith [show γ * (c (y, u_hat y) - lam) = (c (y, u_hat y) - lam) * γ by ring]) x
    have hZ_up : ∫ ω, Real.exp (γ * Yn ω)
        ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) ≤
        Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x + Cw) := by
      calc
        ∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)
          = (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - Cw)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) *
              Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) := by
            rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only; rw [← Real.exp_add]; congr 1; ring
        _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) *
              Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine integral_mono
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  (((hYn_meas.const_mul γ).sub measurable_const).sub
                    measurable_const)).aestronglyMeasurable
                (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * (discountPartialSum φ₁ 0 n * lam) + Cw|))
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  have h1 : |γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - Cw| ≤
                      |γ * Yn ω| + |γ * (discountPartialSum φ₁ 0 n * lam) + Cw| := by
                    have : γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) - Cw =
                        γ * Yn ω - (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) := by ring
                    rw [this]; exact abs_sub _ _
                  have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                    calc
                      |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg zero_le_one]
                          exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                      _ = (n : ℝ) * ‖c‖ := by simp
                  linarith))
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                    ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                      measurable_const).const_mul _).add
                    (w.continuous.measurable.comp
                      (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                (Real.exp ((∑ _j ∈ Finset.range n, |γ| * (‖c‖ + |lam|)) + Cw))
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  refine (abs_add_le _ _).trans (add_le_add ?_ (hbw n (ω n).1))
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl))
                    (abs_nonneg _)))
              fun ω ↦ Real.exp_le_exp.mpr ?_
            have hsum_split : ∑ j ∈ Finset.range n, γ * (c (ω j) - lam) =
                γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) := by
              dsimp only [Yn, φ₁]
              rw [discountPartialSum_const_one, Finset.mul_sum]
              simp only [mul_sub, Finset.sum_sub_distrib, one_mul, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
              ring
            have hwn : -Cw ≤ w (ω n).1 := neg_le_of_abs_le (hbw n (ω n).1)
            linarith
        _ = Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x + Cw) := by
            change (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_meas))) *
              Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + Cw) = _
            rw [htele, ← Real.exp_add]; congr 1; ring
    have hZ_lo : Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x - Cw) ≤
        ∫ ω, Real.exp (γ * Yn ω)
          ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) := by
      calc
        Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) + w x - Cw)
          = (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * (c (ω j) - lam)) + w (ω n).1)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov 0 (fun _ ↦ u_hat) (fun _ ↦ hu_meas))) *
              Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) := by
            rw [htele, ← Real.exp_add]; congr 1; ring
        _ ≤ (∫ ω, Real.exp (γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + Cw)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) *
              Real.exp (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine integral_mono
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                    ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                      measurable_const).const_mul _).add
                    (w.continuous.measurable.comp
                      (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                (Real.exp ((∑ _j ∈ Finset.range n, |γ| * (‖c‖ + |lam|)) + Cw))
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  refine (abs_add_le _ _).trans (add_le_add ?_ (hbw n (ω n).1))
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left
                    ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl))
                    (abs_nonneg _)))
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  (((hYn_meas.const_mul γ).sub measurable_const).add
                    measurable_const)).aestronglyMeasurable
                (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * (discountPartialSum φ₁ 0 n * lam) - Cw|))
                (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  have h1 : |γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + Cw| ≤
                      |γ * Yn ω| + |γ * (discountPartialSum φ₁ 0 n * lam) - Cw| := by
                    have : γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) + Cw =
                        γ * Yn ω - (γ * (discountPartialSum φ₁ 0 n * lam) - Cw) := by ring
                    rw [this]; exact abs_sub _ _
                  have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                    calc
                      |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ₁ (0 + j) * c (ω j)| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg zero_le_one]
                          exact (mul_le_mul le_rfl (c.norm_coe_le_norm _)
                            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                      _ = (n : ℝ) * ‖c‖ := by simp
                  linarith))
              fun ω ↦ Real.exp_le_exp.mpr ?_
            have hsum_split : ∑ j ∈ Finset.range n, γ * (c (ω j) - lam) =
                γ * Yn ω - γ * (discountPartialSum φ₁ 0 n * lam) := by
              dsimp only [Yn, φ₁]
              rw [discountPartialSum_const_one, Finset.mul_sum]
              simp only [mul_sub, Finset.sum_sub_distrib, one_mul, Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
              ring
            have hwn : w (ω n).1 ≤ Cw := (le_abs_self _).trans (hbw n (ω n).1)
            linarith
        _ = ∫ ω, Real.exp (γ * Yn ω)
              ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) := by
            rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω)
        ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas) :=
      lt_of_lt_of_le (Real.exp_pos _) hZ_lo
    have hlog_lo := Real.log_le_log (Real.exp_pos _) hZ_lo
    rw [Real.log_exp] at hlog_lo
    have hlog_up := Real.log_le_log hZ_pos hZ_up
    rw [Real.log_exp] at hlog_up
    have hlog_diff : |Real.log (∫ ω, Real.exp (γ * Yn ω)
        ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) -
          γ * (discountPartialSum φ₁ 0 n * lam)| ≤ 2 * Cw := by
      have hwk : |w x| ≤ Cw := hbw 0 x
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hwk).1, (abs_le.mp hwk).2]
    have hdiff_eq :
        (γ * discountPartialSum φ₁ 0 n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) - lam =
        (γ * discountPartialSum φ₁ 0 n)⁻¹ *
          (Real.log (∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofStationary u_hat hu_meas)) -
            γ * (discountPartialSum φ₁ 0 n * lam)) := by
      field_simp [hγ, hhs_ne]
    rw [hdiff_eq, abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
    have ha_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
    have halg : (|γ| * discountPartialSum φ₁ 0 n)⁻¹ * (2 * Cw) =
        (2 * Cw * |γ|⁻¹) * (discountPartialSum φ₁ 0 n)⁻¹ := by
      field_simp [ha_ne, hhs_ne]
    exact (mul_le_mul_of_nonneg_left hlog_diff
      (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) hsum_pos.le))).trans_eq halg
  have hval_eq : riskValue P c γ x = lam := by
    rw [riskValue_def]
    refine le_antisymm (ciSup_le h_all_le) ?_
    rw [← h_opt_eq]
    exact le_ciSup ⟨lam, by rintro _ ⟨V, rfl⟩; exact h_all_le V⟩
      (AdmissibleStrategy.ofStationary u_hat hu_meas)
  exact ⟨hval_eq, hval_eq.trans h_opt_eq.symm⟩

end Papers.arxiv_2306_14224
