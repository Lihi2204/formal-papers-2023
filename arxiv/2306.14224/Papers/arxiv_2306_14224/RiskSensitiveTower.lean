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

public import Papers.arxiv_2306_14224.RiskSensitiveBounds

/-!
# Contraction Fixed Points and Multiplicative Tower Inequalities for Risk-Sensitive Control

Foundational fixed-point existence on invariant balls under `(B.1)` or `(B.2)` and
multiplicative exponential telescoping tower inequalities for Łukasz Stettner,
*Long run stochastic control problems with general discounting* (`arXiv:2306.14224`, Section 3).

## Main declarations

- `Papers.«arxiv-2306.14224».RiskBellmanRegime`: unified regime `(B.1)` or `(B.2)`.
- `Papers.«arxiv-2306.14224».exists_fixedPoint_riskBellmanOp`: existence of a fixed point of
  $\Psi^{rgs}$ in $C_{sp}$ with span bounds under `(B.1)` and `(B.2)`.
- `Papers.«arxiv-2306.14224».integral_exp_weighted_reward_le`,
  `Papers.«arxiv-2306.14224».integral_exp_weighted_reward_ge`,
  `Papers.«arxiv-2306.14224».integral_exp_weighted_reward_eq_ofMarkov`: multiplicative
  exponential supermartingale/submartingale/martingale telescoping identities.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Contraction Fixed Point on Invariant Ball Under `(B.1)` or `(B.2)` -/

section FixedPoint

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [Nonempty E] [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U]

/-- Either global moment-generating ratio dominance `(B.1)` or small-risk regime `(B.2)`. -/
def RiskBellmanRegime (P : Kernel (E × U) E)
    (c : (E × U) →ᵇ ℝ) (Δ γ : ℝ) : Prop :=
  (∃ K : ℝ, SatisfiesB1 P K) ∨ SatisfiesB2 c Δ γ

lemma riskBellmanOp_norm_le_of_satisfiesB2 {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (isMax : Bool)
    (hB2 : SatisfiesB2 c Δ γ) {w : TimeSpanBCF E} (hw : ‖w‖ ≤ riskSmallRadius c Δ γ) :
    ‖riskBellmanOp hA2 hφ c γ isMax w‖ ≤ riskSmallRadius c Δ γ := by
  let S : ℝ := rawSpan (fun q : E × U ↦ γ * c q)
  have hB2' : Δ * Real.exp S < 1 := by
    have h := (SatisfiesB2_def c Δ γ).mp hB2; linarith [mul_comm (Real.exp S) Δ]
  have hden_pos : 0 < 1 - Δ * Real.exp S := by linarith
  have hexp_le : Real.exp ‖w‖ ≤ Real.exp S / (1 - Δ * Real.exp S) := by
    calc
      Real.exp ‖w‖ ≤ Real.exp (riskSmallRadius c Δ γ) := Real.exp_le_exp.mpr hw
      _ = Real.exp S / (1 - Δ * Real.exp S) := by
        rw [riskSmallRadius_def]; dsimp only [S]
        rw [Real.exp_sub, Real.exp_log hden_pos]
  have hstep : ‖riskBellmanOp hA2 hφ c γ isMax w‖ ≤ S + Real.log (Δ * Real.exp ‖w‖ + 1) := by
    rw [TimeSpanBCF.norm_def]
    refine TimeSpanBCF.spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦ ?_
    rw [riskBellmanOp_rawSpan_toSeq_eq]
    refine rawSpan_le_of_forall_sub_le fun x x' ↦ ?_
    have hcont : ∀ z : E, Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w i (z, a)) :=
      fun z ↦ (continuous_riskBellmanKernel hA2 φ c γ w i).comp
        (continuous_const.prodMk continuous_id)
    have hex_a : ∃ a : U,
        riskBellmanSlice hA2 hφ c γ isMax w i x - riskBellmanSlice hA2 hφ c γ isMax w i x' ≤
          riskBellmanKernel P φ c γ w i (x, a) - riskBellmanKernel P φ c γ w i (x', a) := by
      cases isMax
      · obtain ⟨a, _, ha⟩ :=
          isCompact_univ.exists_isMinOn Set.univ_nonempty (hcont x').continuousOn
        refine ⟨a, ?_⟩
        simp only [riskBellmanSlice_apply, Bool.false_eq_true, ↓reduceIte]
        have h1 : (⨅ b : U, riskBellmanKernel P φ c γ w i (x, b)) ≤
            riskBellmanKernel P φ c γ w i (x, a) :=
          ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont x).continuousOn) a
        have h2 : (⨅ b : U, riskBellmanKernel P φ c γ w i (x', b)) =
            riskBellmanKernel P φ c γ w i (x', a) :=
          le_antisymm
            (ciInf_le (by simpa using isCompact_univ.bddBelow_image (hcont x').continuousOn) a)
            (le_ciInf fun b ↦ ha (Set.mem_univ b))
        linarith
      · obtain ⟨a, _, ha⟩ :=
          isCompact_univ.exists_isMaxOn Set.univ_nonempty (hcont x).continuousOn
        refine ⟨a, ?_⟩
        simp only [riskBellmanSlice_apply, ↓reduceIte]
        have h1 : (⨆ b : U, riskBellmanKernel P φ c γ w i (x, b)) =
            riskBellmanKernel P φ c γ w i (x, a) :=
          le_antisymm (ciSup_le fun b ↦ ha (Set.mem_univ b))
            (le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont x).continuousOn) a)
        have h2 : riskBellmanKernel P φ c γ w i (x', a) ≤
            ⨆ b : U, riskBellmanKernel P φ c γ w i (x', b) :=
          le_ciSup (by simpa using isCompact_univ.bddAbove_image (hcont x').continuousOn) a
        linarith
    obtain ⟨a, ha⟩ := hex_a
    rw [riskBellmanKernel_eq, riskBellmanKernel_eq] at ha
    have hS_bddA : BddAbove (Set.range fun q : E × U ↦ γ * c q) :=
      ⟨|γ| * ‖c‖, by
        rintro _ ⟨q, rfl⟩
        refine le_trans (le_abs_self _) ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
    have hS_bddB : BddBelow (Set.range fun q : E × U ↦ γ * c q) :=
      ⟨-(|γ| * ‖c‖), by
        rintro _ ⟨q, rfl⟩
        refine neg_le_of_abs_le ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
    have hc_sub : φ i * c (x, a) * γ - φ i * c (x', a) * γ ≤ S := by
      have heq : φ i * c (x, a) * γ - φ i * c (x', a) * γ =
          φ i * ((fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a)) := by ring
      rw [heq]
      by_cases hdiff_nn : 0 ≤ (fun q ↦ γ * c q) (x, a) - (fun q ↦ γ * c q) (x', a)
      · exact (mul_le_mul (hφ.le_one i) (sub_le_rawSpan hS_bddA hS_bddB (x, a) (x', a))
          hdiff_nn zero_le_one).trans_eq (one_mul S)
      · push Not at hdiff_nn
        exact (mul_nonpos_of_nonneg_of_nonpos (hφ.nonneg i) hdiff_nn.le).trans
          (rawSpan_nonneg hS_bddA hS_bddB)
    let m : ℝ := ⨅ y, w.toSeq (i + 1) y
    let wbar : E →ᵇ ℝ := w.toSeq (i + 1) - BoundedContinuousFunction.const E m
    have hwbar_low : ∀ y, 0 ≤ wbar y :=
      fun y ↦ sub_nonneg.mpr (ciInf_le (w.toSeq (i + 1)).isBounded_range.bddBelow y)
    have hwbar_high : ∀ y, wbar y ≤ ‖w‖ := by
      intro y
      rw [TimeSpanBCF.norm_def]
      have hm_ge : w.toSeq (i + 1) y - rawSpan (w.toSeq (i + 1)) ≤ m := by
        refine le_ciInf fun z ↦ ?_
        have hz := sub_le_rawSpan (w.toSeq (i + 1)).isBounded_range.bddAbove
          (w.toSeq (i + 1)).isBounded_range.bddBelow y z
        linarith
      have hsub : wbar y ≤ rawSpan (w.toSeq (i + 1)) := by
        change w.toSeq (i + 1) y - m ≤ _; linarith
      exact hsub.trans (w.rawSpan_le_spanSupNorm (i + 1))
    have hshift : w.toSeq (i + 1) = wbar + BoundedContinuousFunction.const E m := by
      ext y; simp [wbar]
    have hlog_eq :
        Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x, a)) -
          Real.log (∫ y, Real.exp (w.toSeq (i + 1) y) ∂P (x', a)) =
        Real.log ((∫ y, Real.exp (wbar y) ∂P (x, a)) / (∫ y, Real.exp (wbar y) ∂P (x', a))) := by
      rw [hshift, log_integral_exp_add_const (P (x, a)) wbar m,
        log_integral_exp_add_const (P (x', a)) wbar m,
        Real.log_div (integral_exp_pos (P (x, a)) wbar).ne'
          (integral_exp_pos (P (x', a)) wbar).ne']
      ring
    let expWbar : E →ᵇ ℝ :=
      { toFun := fun y ↦ Real.exp (wbar y)
        continuous_toFun := Real.continuous_exp.comp wbar.continuous
        map_bounded' := ⟨2 * Real.exp ‖w‖, fun y₁ y₂ ↦ by
          have hb : ∀ y : E, |Real.exp (wbar y)| ≤ Real.exp ‖w‖ := fun y ↦ by
            rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (hwbar_high y)
          rw [Real.dist_eq]
          linarith [abs_sub (Real.exp (wbar y₁)) (Real.exp (wbar y₂)), hb y₁, hb y₂]⟩ }
    have hexp_span : rawSpan expWbar ≤ Real.exp ‖w‖ - 1 := by
      refine rawSpan_le_of_forall_sub_le fun y₁ y₂ ↦ ?_
      have h1 : expWbar y₁ ≤ Real.exp ‖w‖ := Real.exp_le_exp.mpr (hwbar_high y₁)
      have h2 : 1 ≤ expWbar y₂ := Real.one_le_exp (hwbar_low y₂)
      linarith
    have hdob := integral_sub_integral_le_dobrushin_mul_rawSpan
      (fun {D} hD ↦ hA1.measure_sub_le x x' a a hD)
      expWbar.continuous.measurable expWbar.isBounded_range.bddAbove
      expWbar.isBounded_range.bddBelow
    have hden_ge : 1 ≤ ∫ y, expWbar y ∂P (x', a) := by
      have hint : Integrable (fun y ↦ expWbar y) (P (x', a)) :=
        Integrable.of_bound expWbar.continuous.measurable.aestronglyMeasurable
          (Real.exp ‖w‖) (ae_of_all _ fun y ↦ by
            dsimp only [expWbar, BoundedContinuousFunction.coe_mk]
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr (hwbar_high y))
      calc
        (1 : ℝ) = ∫ _y, (1 : ℝ) ∂P (x', a) := by simp
        _ ≤ ∫ y, expWbar y ∂P (x', a) :=
          integral_mono (integrable_const _) hint fun y ↦ Real.one_le_exp (hwbar_low y)
    have hnum_diff : (∫ y, expWbar y ∂P (x, a)) - (∫ y, expWbar y ∂P (x', a)) ≤
        Δ * (Real.exp ‖w‖ - 1) :=
      hdob.trans (mul_le_mul_of_nonneg_left hexp_span hA1.nonneg)
    have hdiv_le : (∫ y, expWbar y ∂P (x, a)) / (∫ y, expWbar y ∂P (x', a)) ≤
        Δ * Real.exp ‖w‖ + 1 := by
      have hpos2 : 0 < ∫ y, expWbar y ∂P (x', a) := integral_exp_pos (P (x', a)) wbar
      rw [div_le_iff₀ hpos2]
      have h1 : Δ * (Real.exp ‖w‖ - 1) ≤ Δ * Real.exp ‖w‖ := by linarith [hA1.nonneg]
      have h2 : Δ * Real.exp ‖w‖ ≤ (Δ * Real.exp ‖w‖) * ∫ y, expWbar y ∂P (x', a) :=
        le_mul_of_one_le_right (mul_nonneg hA1.nonneg (Real.exp_pos _).le) hden_ge
      calc
        ∫ y, expWbar y ∂P (x, a)
          ≤ ∫ y, expWbar y ∂P (x', a) + Δ * (Real.exp ‖w‖ - 1) := by linarith [hnum_diff]
        _ ≤ ∫ y, expWbar y ∂P (x', a) + Δ * Real.exp ‖w‖ := by linarith
        _ ≤ ∫ y, expWbar y ∂P (x', a) +
              (Δ * Real.exp ‖w‖) * ∫ y, expWbar y ∂P (x', a) := by linarith [h2]
        _ = (Δ * Real.exp ‖w‖ + 1) * ∫ y, expWbar y ∂P (x', a) := by ring
    have hlog_le :
        Real.log ((∫ y, Real.exp (wbar y) ∂P (x, a)) / (∫ y, Real.exp (wbar y) ∂P (x', a))) ≤
          Real.log (Δ * Real.exp ‖w‖ + 1) :=
      Real.log_le_log (div_pos (integral_exp_pos (P (x, a)) wbar)
        (integral_exp_pos (P (x', a)) wbar)) hdiv_le
    linarith
  have harg_le : Δ * Real.exp ‖w‖ + 1 ≤ 1 / (1 - Δ * Real.exp S) := by
    have h1 := mul_le_mul_of_nonneg_left hexp_le hA1.nonneg
    have halg : Δ * (Real.exp S / (1 - Δ * Real.exp S)) + 1 = 1 / (1 - Δ * Real.exp S) := by
      field_simp; ring
    linarith
  have hpos_arg : 0 < Δ * Real.exp ‖w‖ + 1 := by
    have := hA1.nonneg; positivity
  have hlog_mono : Real.log (Δ * Real.exp ‖w‖ + 1) ≤ -Real.log (1 - Δ * Real.exp S) := by
    calc
      Real.log (Δ * Real.exp ‖w‖ + 1)
        ≤ Real.log (1 / (1 - Δ * Real.exp S)) := Real.log_le_log hpos_arg harg_le
      _ = -Real.log (1 - Δ * Real.exp S) := by rw [one_div, Real.log_inv]
  rw [riskSmallRadius_def]
  linarith

lemma exists_closedBall_fixedPoint_riskBellmanOp {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (isMax : Bool)
    {R : ℝ} (hR0 : 0 ≤ R)
    (hR_inv : ∀ w : TimeSpanBCF E, ‖w‖ ≤ R → ‖riskBellmanOp hA2 hφ c γ isMax w‖ ≤ R) :
    ∃ w_star : TimeSpanBCF E,
      riskBellmanOp hA2 hφ c γ isMax w_star = w_star ∧
      Tendsto (fun n ↦ (riskBellmanOp hA2 hφ c γ isMax)^[n] 0) atTop (𝓝 w_star) := by
  let B := Metric.closedBall (0 : TimeSpanBCF E) R
  have hB_closed : IsClosed B := Metric.isClosed_closedBall
  have : CompleteSpace B := hB_closed.completeSpace_coe
  let x₀ : B := ⟨0, by simp [B, Metric.mem_closedBall, hR0]⟩
  have : Nonempty B := ⟨x₀⟩
  let T_B : B → B := fun w ↦ ⟨riskBellmanOp hA2 hφ c γ isMax w.1, by
    have hw : ‖w.1‖ ≤ R := by
      have h := w.2; rw [Metric.mem_closedBall, dist_zero_right] at h; exact h
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hR_inv w.1 hw⟩
  have hM : 0 < R + 1 := by linarith
  let L : NNReal := ⟨riskBellmanRadius Δ (R + 1),
    (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le⟩
  have hcontr : ContractingWith L T_B := by
    refine ⟨riskBellmanRadius_lt_one hA1.lt_one, ?_⟩
    intro w₁ w₂
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist, edist_dist]
    have hL_val : (L : ℝ) = riskBellmanRadius Δ (R + 1) := rfl
    rw [ENNReal.coe_nnreal_eq L, hL_val,
      ← ENNReal.ofReal_mul (riskBellmanRadius_pos hA1.nonneg hA1.lt_one hM).le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hw₁ : ‖w₁.1‖ < R + 1 := by
      have := w₁.2; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
    have hw₂ : ‖w₂.1‖ < R + 1 := by
      have := w₂.2; rw [Metric.mem_closedBall, dist_zero_right] at this; linarith
    exact prop2 hA1 hA2 hφ c γ isMax hM hw₁ hw₂
  let w_star_B : B := hcontr.fixedPoint T_B
  have hfix : riskBellmanOp hA2 hφ c γ isMax w_star_B.1 = w_star_B.1 :=
    congrArg Subtype.val hcontr.fixedPoint_isFixedPt
  have htends_B := hcontr.tendsto_iterate_fixedPoint x₀
  have htends : Tendsto (fun n ↦ (riskBellmanOp hA2 hφ c γ isMax)^[n] 0) atTop (𝓝 w_star_B.1) := by
    have hiter_eq : ∀ n : ℕ, (T_B^[n] x₀).1 = (riskBellmanOp hA2 hφ c γ isMax)^[n] 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    have hval : (fun n ↦ (riskBellmanOp hA2 hφ c γ isMax)^[n] 0) =
        fun n ↦ (T_B^[n] x₀).1 := funext fun n ↦ (hiter_eq n).symm
    rw [hval]
    exact continuous_subtype_val.continuousAt.tendsto.comp htends_B
  exact ⟨w_star_B.1, hfix, htends⟩

lemma exists_fixedPoint_riskBellmanOp {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ) (γ : ℝ) (isMax : Bool)
    (hreg : RiskBellmanRegime P c Δ γ) :
    ∃ w_star : TimeSpanBCF E,
      riskBellmanOp hA2 hφ c γ isMax w_star = w_star ∧
      Tendsto (fun n ↦ (riskBellmanOp hA2 hφ c γ isMax)^[n] 0) atTop (𝓝 w_star) ∧
      (∀ K : ℝ, SatisfiesB1 P K → ‖w_star‖ ≤ rawSpan (fun q ↦ γ * c q) + Real.log K) ∧
      (SatisfiesB2 c Δ γ → ‖w_star‖ ≤ riskSmallRadius c Δ γ) := by
  have hS_bddA : BddAbove (Set.range fun q : E × U ↦ γ * c q) :=
    ⟨|γ| * ‖c‖, by
      rintro _ ⟨q, rfl⟩
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
  have hS_bddB : BddBelow (Set.range fun q : E × U ↦ γ * c q) :=
    ⟨-(|γ| * ‖c‖), by
      rintro _ ⟨q, rfl⟩
      refine neg_le_of_abs_le ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm q) (abs_nonneg γ)⟩
  have hS0 : 0 ≤ rawSpan (fun q ↦ γ * c q) := rawSpan_nonneg hS_bddA hS_bddB
  have hfp : ∃ w_star : TimeSpanBCF E,
      riskBellmanOp hA2 hφ c γ isMax w_star = w_star ∧
      Tendsto (fun n ↦ (riskBellmanOp hA2 hφ c γ isMax)^[n] 0) atTop (𝓝 w_star) := by
    rcases hreg with ⟨K₀, hB1₀⟩ | hB2₀
    · exact exists_closedBall_fixedPoint_riskBellmanOp hA1 hA2 hφ c γ isMax
        (add_nonneg hS0 (Real.log_nonneg hB1₀.one_le))
        (fun w _ ↦ cor5 hA2 hφ c γ isMax hB1₀ w)
    · have hB2' : Δ * Real.exp (rawSpan (fun q ↦ γ * c q)) < 1 := by
        have h := (SatisfiesB2_def c Δ γ).mp hB2₀
        linarith [mul_comm (Real.exp (rawSpan (fun q ↦ γ * c q))) Δ]
      have hlog_neg : Real.log (1 - Δ * Real.exp (rawSpan (fun q ↦ γ * c q))) ≤ 0 := by
        have h1 : 0 < 1 - Δ * Real.exp (rawSpan (fun q ↦ γ * c q)) := by linarith
        have h2 : 1 - Δ * Real.exp (rawSpan (fun q ↦ γ * c q)) ≤ 1 := by
          have := hA1.nonneg; have := Real.exp_pos (rawSpan (fun q ↦ γ * c q)); nlinarith
        exact Real.log_nonpos h1.le h2
      have hR0 : 0 ≤ riskSmallRadius c Δ γ := by rw [riskSmallRadius_def]; linarith
      exact exists_closedBall_fixedPoint_riskBellmanOp hA1 hA2 hφ c γ isMax hR0
        (fun w hw ↦ riskBellmanOp_norm_le_of_satisfiesB2 hA1 hA2 hφ c γ isMax hB2₀ hw)
  obtain ⟨w_star, hfix, htends⟩ := hfp
  refine ⟨w_star, hfix, htends, ?_, ?_⟩
  · intro K hB1
    rw [← hfix]
    exact cor5 hA2 hφ c γ isMax hB1 w_star
  · intro hB2
    exact le_of_tendsto (continuous_norm.continuousAt.tendsto.comp htends)
      (eventually_atTop.mpr ⟨0, fun n _ ↦ prop3 hA1 hA2 hφ c γ isMax hB2 n⟩)

end FixedPoint

/-! ### 2. Multiplicative Telescoping Tower Inequalities -/

section MultiplicativeTower

private lemma sum_Iic_eq_sum_range {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ j : Finset.Iic n, f j.1) = ∑ j ∈ Finset.range (n + 1), f j := by
  rw [← Nat.range_succ_eq_Iic, Finset.sum_coe_sort]

private lemma integral_exp_weighted_zero {E U : Type*}
    [MeasurableSpace E] [MeasurableSingletonClass E] [MeasurableSpace U]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    {w0 : E → ℝ} (hmw0 : Measurable w0) (x₀ : E) (V : AdmissibleStrategy E U) :
    (∫ ω, Real.exp (w0 (ω 0).1) ∂trajMeasure P x₀ V) = Real.exp (w0 x₀) := by
  have hmap0 := trajMeasure_map_state_zero P x₀ V
  have hmeas0 : Measurable (fun y : E ↦ Real.exp (w0 y)) :=
    Real.continuous_exp.measurable.comp hmw0
  have heq0 : ∫ ω, Real.exp (w0 (ω 0).1) ∂trajMeasure P x₀ V =
      ∫ y, Real.exp (w0 y) ∂(trajMeasure P x₀ V).map (fun ω ↦ (ω 0).1) :=
    (integral_map (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      hmeas0.aestronglyMeasurable).symm
  rw [heq0, hmap0, integral_dirac]

private lemma measurable_exp_Iic_weighted {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace (E × U)]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (n : ℕ) :
    Measurable (fun h : Π _ : Finset.Iic n, E × U ↦
      Real.exp (∑ j : Finset.Iic n, α j.1 * (c (h j) - lam j.1))) := by
  refine Real.continuous_exp.measurable.comp ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact ((c.continuous.measurable.comp (measurable_pi_apply j)).sub measurable_const).const_mul _

private lemma abs_exp_Iic_weighted_le {E U : Type*}
    [TopologicalSpace E] [TopologicalSpace U]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (n : ℕ) (h : Π _ : Finset.Iic n, E × U) :
    |Real.exp (∑ j : Finset.Iic n, α j.1 * (c (h j) - lam j.1))| ≤
      Real.exp (∑ j ∈ Finset.range (n + 1), |α j| * (‖c‖ + |lam j|)) := by
  rw [abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  let f_ext : ℕ → ℝ := fun j ↦
    if hj : j ≤ n then α j * (c (h ⟨j, Finset.mem_Iic.mpr hj⟩) - lam j) else 0
  have hsum_eq :
      (∑ j : Finset.Iic n, α j.1 * (c (h j) - lam j.1)) =
        ∑ j ∈ Finset.range (n + 1), f_ext j := by
    rw [← sum_Iic_eq_sum_range n f_ext]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [f_ext]
    split_ifs with hjn
    · rfl
    · exact absurd (Finset.mem_Iic.mp j.2) hjn
  have hs1 : |∑ j : Finset.Iic n, α j.1 * (c (h j) - lam j.1)| ≤
      ∑ j ∈ Finset.range (n + 1), |α j| * (‖c‖ + |lam j|) := by
    rw [hsum_eq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    dsimp only [f_ext]
    split_ifs with hj
    · rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl)
    · simp [mul_nonneg (abs_nonneg _) (add_nonneg (norm_nonneg c) (abs_nonneg _))]
  exact (le_abs_self _).trans hs1

private lemma integral_trajMeasure_weighted_step {E U : Type*}
    [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace U] [MeasurableSpace U] [OpensMeasurableSpace (E × U)]
    (P : Kernel (E × U) E) [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (w : ℕ → E → ℝ)
    (hmw : ∀ j, Measurable (w j)) {Cw : ℝ} (hbw : ∀ j y, |w j y| ≤ Cw)
    (n : ℕ) (x₀ : E) (V : AdmissibleStrategy E U) :
    (∫ ω, Real.exp ((∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) +
        w (n + 1) (ω (n + 1)).1) ∂trajMeasure P x₀ V) =
      (∫ ω, Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
        (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) ∂trajMeasure P x₀ V) ∧
    Integrable (fun ω : ℕ → E × U ↦
      Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
        (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) (trajMeasure P x₀ V) ∧
    Integrable (fun ω : ℕ → E × U ↦
      Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1))
      (trajMeasure P x₀ V) := by
  let μ := trajMeasure P x₀ V
  let G : (Π _ : Finset.Iic n, E × U) → ℝ := fun h ↦
    Real.exp (∑ j : Finset.Iic n, α j.1 * (c (h j) - lam j.1))
  have hGm : Measurable G := measurable_exp_Iic_weighted c α lam n
  let B_sum : ℝ := ∑ j ∈ Finset.range (n + 1), |α j| * (‖c‖ + |lam j|)
  have hGb : ∀ h, |G h| ≤ Real.exp B_sum := abs_exp_Iic_weighted_le c α lam n
  have hgm : Measurable (fun y : E ↦ Real.exp (w (n + 1) y)) :=
    Real.continuous_exp.measurable.comp (hmw (n + 1))
  have hgb : ∀ y : E, |Real.exp (w (n + 1) y)| ≤ Real.exp Cw := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbw (n + 1) y))
  have hG_range : ∀ ω : ℕ → E × U,
      G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) =
        Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) := by
    intro ω
    dsimp only [G, Preorder.frestrictLe]
    congr 1
    exact sum_Iic_eq_sum_range n (fun j ↦ α j * (c (ω j) - lam j))
  have htower := integral_trajMeasure_mul_state P x₀ V n hGm hGb hgm hgb
  have hprod_lhs :
      (fun ω : ℕ → E × U ↦
        G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) * Real.exp (w (n + 1) (ω (n + 1)).1)) =
      fun ω : ℕ → E × U ↦
        Real.exp ((∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) +
          w (n + 1) (ω (n + 1)).1) := by
    ext ω
    rw [hG_range ω, ← Real.exp_add]
  have hprod_rhs :
      (fun ω : ℕ → E × U ↦
        G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) =
      fun ω : ℕ → E × U ↦
        Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) := by
    ext ω
    rw [hG_range ω]
  rw [hprod_lhs, hprod_rhs] at htower
  refine ⟨htower, ?_, ?_⟩
  · have hm_ker : Measurable (fun q : E × U ↦ ∫ y, Real.exp (w (n + 1) y) ∂P q) :=
      ((hgm.comp measurable_snd).stronglyMeasurable.integral_kernel_prod_right').measurable
    have hfun_eq :
        (fun ω : ℕ → E × U ↦
          Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
            (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) =
        fun ω : ℕ → E × U ↦
          G (Preorder.frestrictLe (π := fun _ ↦ E × U) n ω) *
            (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) := by
      ext ω; rw [hG_range ω]
    rw [hfun_eq]
    refine Integrable.of_bound
      ((hGm.comp (Preorder.measurable_frestrictLe n)).mul
        (hm_ker.comp (measurable_pi_apply n))).aestronglyMeasurable
      (Real.exp B_sum * Real.exp Cw) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul (hGb _) ?_ (abs_nonneg _) (Real.exp_pos _).le
    exact (abs_integral_le_integral_abs).trans
      ((integral_mono (Integrable.of_bound hgm.aestronglyMeasurable (Real.exp Cw)
        (ae_of_all _ hgb)).abs (integrable_const (Real.exp Cw)) hgb).trans (by simp))
  · refine Integrable.of_bound
      (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum (Finset.range n) fun j _ ↦
          ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
            measurable_const).const_mul _).add
          ((hmw n).comp (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
      (Real.exp (B_sum + Cw)) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    refine Real.exp_le_exp.mpr ?_
    have hs1 : |∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)| ≤ B_sum := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ j ∈ Finset.range n, |α j * (c (ω j) - lam j)|
          ≤ ∑ j ∈ Finset.range (n + 1), |α j * (c (ω j) - lam j)| :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n))
              (fun _ _ _ ↦ abs_nonneg _)
        _ ≤ B_sum := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm _) le_rfl)) (abs_nonneg _)
    linarith [(le_abs_self _).trans hs1, (le_abs_self _).trans (hbw n (ω n).1)]

private lemma integral_exp_bdd_pos {E : Type*} [MeasurableSpace E]
    (ν : Measure E) [IsProbabilityMeasure ν]
    {f : E → ℝ} (hmf : Measurable f) {Cf : ℝ} (hbf : ∀ y, |f y| ≤ Cf) :
    0 < ∫ y, Real.exp (f y) ∂ν := by
  have hgm : Measurable (fun y : E ↦ Real.exp (f y)) :=
    Real.continuous_exp.measurable.comp hmf
  have hlow : Real.exp (-Cf) ≤ ∫ y, Real.exp (f y) ∂ν := by
    calc
      Real.exp (-Cf) = ∫ _y, Real.exp (-Cf) ∂ν := by simp
      _ ≤ ∫ y, Real.exp (f y) ∂ν :=
        integral_mono (integrable_const _)
          (Integrable.of_bound hgm.aestronglyMeasurable (Real.exp Cf)
            (ae_of_all _ fun y ↦ by
              rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbf y))))
          fun y ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le (hbf y))
  exact lt_of_lt_of_le (Real.exp_pos _) hlow

private lemma exp_sum_range_succ_split (n : ℕ) (f : ℕ → ℝ) (y : ℝ) :
    Real.exp (∑ j ∈ Finset.range (n + 1), f j) =
      Real.exp ((∑ j ∈ Finset.range n, f j) + y) * Real.exp (f n - y) := by
  rw [← Real.exp_add]; congr 1; rw [Finset.sum_range_succ, add_add_sub_cancel]

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MeasurableSingletonClass E] [Nonempty E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
  [OpensMeasurableSpace (E × U)]

omit [OpensMeasurableSpace E] [Nonempty E] [CompactSpace U] [Nonempty U] [BorelSpace U] in
lemma integral_exp_weighted_reward_le {P : Kernel (E × U) E} [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (w : ℕ → E → ℝ)
    (hmw : ∀ j, Measurable (w j)) {Cw : ℝ} (hbw : ∀ j y, |w j y| ≤ Cw)
    (n : ℕ)
    (hbell : ∀ j < n, ∀ y a,
      α j * (c (y, a) - lam j) + Real.log (∫ z, Real.exp (w (j + 1) z) ∂P (y, a)) ≤ w j y)
    (x₀ : E) (V : AdmissibleStrategy E U) :
    (∫ ω, Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1)
      ∂trajMeasure P x₀ V) ≤ Real.exp (w 0 x₀) := by
  let μ := trajMeasure P x₀ V
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact (integral_exp_weighted_zero P (hmw 0) x₀ V).le
  | succ n ih =>
    obtain ⟨htower, hint_rhs, hint_prev⟩ :=
      integral_trajMeasure_weighted_step P c α lam w hmw hbw n x₀ V
    have hstep_le :
        (∫ ω, Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) ∂μ) ≤
        ∫ ω, Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1) ∂μ := by
      refine integral_mono hint_rhs hint_prev fun ω ↦ ?_
      have hbell_n := hbell n (Nat.lt_succ_self n) (ω n).1 (ω n).2
      have hpos_int : 0 < ∫ y, Real.exp (w (n + 1) y) ∂P (ω n) :=
        integral_exp_bdd_pos (P (ω n)) (hmw (n + 1)) (hbw (n + 1))
      have hexp_n : Real.exp (α n * (c (ω n) - lam n) - w n (ω n).1) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) ≤ 1 := by
        have h1 : Real.exp (α n * (c (ω n) - lam n) +
            Real.log (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) ≤ Real.exp (w n (ω n).1) :=
          Real.exp_le_exp.mpr hbell_n
        rw [Real.exp_add, Real.exp_log hpos_int] at h1
        calc
          Real.exp (α n * (c (ω n) - lam n) - w n (ω n).1) *
              (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))
            = (Real.exp (α n * (c (ω n) - lam n)) * (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) *
                Real.exp (-w n (ω n).1) := by rw [sub_eq_add_neg, Real.exp_add]; ring
          _ ≤ Real.exp (w n (ω n).1) * Real.exp (-w n (ω n).1) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [exp_sum_range_succ_split n (fun j ↦ α j * (c (ω j) - lam j)) (w n (ω n).1), mul_assoc]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hexp_n
    exact htower.le.trans (hstep_le.trans (ih fun j hj ↦ hbell j (Nat.lt_succ_of_lt hj)))

omit [OpensMeasurableSpace E] [Nonempty E] [CompactSpace U] [Nonempty U] [BorelSpace U] in
lemma integral_exp_weighted_reward_ge {P : Kernel (E × U) E} [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (w : ℕ → E → ℝ)
    (hmw : ∀ j, Measurable (w j)) {Cw : ℝ} (hbw : ∀ j y, |w j y| ≤ Cw)
    (n : ℕ)
    (hbell : ∀ j < n, ∀ y a,
      w j y ≤ α j * (c (y, a) - lam j) + Real.log (∫ z, Real.exp (w (j + 1) z) ∂P (y, a)))
    (x₀ : E) (V : AdmissibleStrategy E U) :
    Real.exp (w 0 x₀) ≤
      (∫ ω, Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1)
        ∂trajMeasure P x₀ V) := by
  let μ := trajMeasure P x₀ V
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact (integral_exp_weighted_zero P (hmw 0) x₀ V).symm.le
  | succ n ih =>
    obtain ⟨htower, hint_rhs, hint_prev⟩ :=
      integral_trajMeasure_weighted_step P c α lam w hmw hbw n x₀ V
    have hstep_ge :
        (∫ ω, Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1) ∂μ) ≤
        ∫ ω, Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) ∂μ := by
      refine integral_mono hint_prev hint_rhs fun ω ↦ ?_
      have hbell_n := hbell n (Nat.lt_succ_self n) (ω n).1 (ω n).2
      have hpos_int : 0 < ∫ y, Real.exp (w (n + 1) y) ∂P (ω n) :=
        integral_exp_bdd_pos (P (ω n)) (hmw (n + 1)) (hbw (n + 1))
      have hexp_n : 1 ≤ Real.exp (α n * (c (ω n) - lam n) - w n (ω n).1) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) := by
        have h1 : Real.exp (w n (ω n).1) ≤ Real.exp (α n * (c (ω n) - lam n) +
            Real.log (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) :=
          Real.exp_le_exp.mpr hbell_n
        rw [Real.exp_add, Real.exp_log hpos_int] at h1
        calc
          (1 : ℝ) = Real.exp (w n (ω n).1) * Real.exp (-w n (ω n).1) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
          _ ≤ (Real.exp (α n * (c (ω n) - lam n)) * (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) *
                Real.exp (-w n (ω n).1) :=
              mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
          _ = Real.exp (α n * (c (ω n) - lam n) - w n (ω n).1) *
                (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) := by
              rw [sub_eq_add_neg (α n * (c (ω n) - lam n)), Real.exp_add]; ring
      rw [exp_sum_range_succ_split n (fun j ↦ α j * (c (ω j) - lam j)) (w n (ω n).1), mul_assoc]
      exact le_mul_of_one_le_right (Real.exp_pos _).le hexp_n
    exact (ih fun j hj ↦ hbell j (Nat.lt_succ_of_lt hj)).trans (hstep_ge.trans htower.symm.le)

omit [OpensMeasurableSpace E] [Nonempty E] [Nonempty U] in
lemma integral_exp_weighted_reward_eq_ofMarkov {P : Kernel (E × U) E} [IsMarkovKernel P]
    (c : (E × U) →ᵇ ℝ) (α lam : ℕ → ℝ) (w : ℕ → E → ℝ)
    (hmw : ∀ j, Measurable (w j)) {Cw : ℝ} (hbw : ∀ j y, |w j y| ≤ Cw)
    (k : ℕ) (u : ℕ → E → U) (hu : ∀ i, Measurable (u i)) (n : ℕ)
    (hbell : ∀ j < n, ∀ y,
      w j y = α j * (c (y, u (k + j) y) - lam j) +
        Real.log (∫ z, Real.exp (w (j + 1) z) ∂P (y, u (k + j) y)))
    (x₀ : E) :
    (∫ ω, Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1)
      ∂trajMeasure P x₀ (AdmissibleStrategy.ofMarkov k u hu)) = Real.exp (w 0 x₀) := by
  let V := AdmissibleStrategy.ofMarkov k u hu
  let μ := trajMeasure P x₀ V
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact integral_exp_weighted_zero P (hmw 0) x₀ V
  | succ n ih =>
    obtain ⟨htower, _, _⟩ := integral_trajMeasure_weighted_step P c α lam w hmw hbw n x₀ V
    have hae_act := trajMeasure_ae_ofMarkov P x₀ k u hu n
    have hae_eq : ∀ᵐ ω ∂μ,
        Real.exp (∑ j ∈ Finset.range (n + 1), α j * (c (ω j) - lam j)) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) =
        Real.exp ((∑ j ∈ Finset.range n, α j * (c (ω j) - lam j)) + w n (ω n).1) := by
      filter_upwards [hae_act] with ω hact
      have hq : ω n = ((ω n).1, u (k + n) (ω n).1) := Prod.ext rfl hact
      have hbell_n := hbell n (Nat.lt_succ_self n) (ω n).1
      rw [← hq] at hbell_n
      have hpos_int : 0 < ∫ y, Real.exp (w (n + 1) y) ∂P (ω n) :=
        integral_exp_bdd_pos (P (ω n)) (hmw (n + 1)) (hbw (n + 1))
      have hexp_n : Real.exp (α n * (c (ω n) - lam n) - w n (ω n).1) *
          (∫ y, Real.exp (w (n + 1) y) ∂P (ω n)) = 1 := by
        have h1 : Real.exp (w n (ω n).1) = Real.exp (α n * (c (ω n) - lam n) +
            Real.log (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) :=
          congrArg Real.exp hbell_n
        rw [Real.exp_add, Real.exp_log hpos_int] at h1
        calc
          Real.exp (α n * (c (ω n) - lam n) - w n (ω n).1) *
              (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))
            = (Real.exp (α n * (c (ω n) - lam n)) * (∫ y, Real.exp (w (n + 1) y) ∂P (ω n))) *
                Real.exp (-w n (ω n).1) := by
              rw [sub_eq_add_neg (α n * (c (ω n) - lam n)), Real.exp_add]; ring
          _ = Real.exp (w n (ω n).1) * Real.exp (-w n (ω n).1) := by rw [← h1]
          _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      rw [exp_sum_range_succ_split n (fun j ↦ α j * (c (ω j) - lam j)) (w n (ω n).1),
        mul_assoc, hexp_n, mul_one]
    rw [htower, integral_congr_ae hae_eq]
    exact ih fun j hj ↦ hbell j (Nat.lt_succ_of_lt hj)

end MultiplicativeTower

end Papers.arxiv_2306_14224
