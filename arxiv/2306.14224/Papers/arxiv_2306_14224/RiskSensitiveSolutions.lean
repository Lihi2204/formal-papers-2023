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
# Risk-Sensitive Bellman Solutions and General-Discount Optimality (`Theorem 3`)

Existence of normalized solutions $(w^\gamma, \lambda^\gamma)$ and optimal measurable Markov
selectors for the time-dependent risk-sensitive Bellman equations (`Theorem 3`, `Ge.tex`,
`\label{thm3}`).

## Main declarations

- `Papers.«arxiv-2306.14224».thm3`: Theorem 3 (`Ge.tex`, `\label{thm3}`).
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-- **Theorem 3** (`Ge.tex`, `\label{thm3}`): Under `(A.1)`, `(A.2)`, and either `(B.1)` or
`(B.2)`, for any $\gamma \ne 0$, there exist normalized continuous functions $w^\gamma(i, \cdot)$
($\inf_{y \in E} w^\gamma(i, y) = 0$), a sequence $(\lambda^\gamma(i))_{i \in \mathbb{N}}$, and
Borel measurable selectors $(\hat{u}_i)_{i \in \mathbb{N}}$ solving the risk-sensitive Bellman
equations `\eqref{B2n}` ($\gamma < 0$) and `\eqref{B2p}` ($\gamma > 0$), with span bounds
$w^\gamma(i, x) \le \|\gamma c\|_{sp} + \ln K$ under `(B.1)` and
$w^\gamma(i, x) \le r(\gamma)$ under `(B.2)`, and optimality
$$v^{\gamma,g}(k, x) = I_{k,x}^{\gamma,g}(\hat{V}) = \liminf_{n\to\infty}
  \left(\sum_{i=k}^{n+k-1}\phi(i)\right)^{-1}
  \left(\sum_{i=k}^{n+k-1}\phi(i)\lambda^\gamma(i)\right).$$ -/
theorem thm3 {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [MeasurableSingletonClass E] [Nonempty E]
    [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]
    [OpensMeasurableSpace (E × U)] {P : Kernel (E × U) E} [IsMarkovKernel P]
    {Δ : ℝ} (hA1 : SatisfiesA1 P Δ) (hA2 : SatisfiesA2 P)
    {φ : ℕ → ℝ} (hφ : IsGeneralDiscount φ) (c : (E × U) →ᵇ ℝ)
    {γ : ℝ} (hγ : γ ≠ 0) (hreg : RiskBellmanRegime P c Δ γ) :
    ∃ (w : ℕ → E →ᵇ ℝ) (lam : ℕ → ℝ) (u_hat : ℕ → E → U) (hu_hat : ∀ i, Measurable (u_hat i)),
      (∀ i, ⨅ y : E, w i y = 0) ∧
      (∀ i x, 0 ≤ w i x) ∧
      (∀ K : ℝ, SatisfiesB1 P K → ∀ i x, w i x ≤ rawSpan (fun q ↦ γ * c q) + Real.log K) ∧
      (SatisfiesB2 c Δ γ → ∀ i x, w i x ≤ riskSmallRadius c Δ γ) ∧
      (∀ i x, w i x =
        if 0 < γ then
          ⨆ a : U, (φ i * (c (x, a) - lam i) * γ +
            Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a)))
        else
          ⨅ a : U, (φ i * (c (x, a) - lam i) * γ +
            Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a)))) ∧
      (∀ i x, w i x =
        φ i * (c (x, u_hat i x) - lam i) * γ +
          Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, u_hat i x))) ∧
      (∀ (k : ℕ) (x : E),
        riskDiscountedValue P φ c γ k x =
          riskDiscountedReward P φ c γ k x (AdmissibleStrategy.ofMarkov k u_hat hu_hat) ∧
        riskDiscountedValue P φ c γ k x =
          liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
            ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) atTop) := by
  let isMax : Bool := decide (0 < γ)
  obtain ⟨w_star, hfix, _, hB1_norm, hB2_norm⟩ :=
    exists_fixedPoint_riskBellmanOp hA1 hA2 hφ c γ isMax hreg
  let m : ℕ → ℝ := fun i ↦ ⨅ y : E, w_star.toSeq i y
  let w : ℕ → E →ᵇ ℝ := fun i ↦ w_star.toSeq i - BoundedContinuousFunction.const E (m i)
  have hw_nonneg : ∀ i x, 0 ≤ w i x := fun i x ↦
    sub_nonneg.mpr (ciInf_le (w_star.toSeq i).isBounded_range.bddBelow x)
  have hw_inf : ∀ i, ⨅ y : E, w i y = 0 := by
    intro i
    refine le_antisymm ?_ (le_ciInf fun y ↦ hw_nonneg i y)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, hy⟩ := exists_lt_of_ciInf_lt (lt_add_of_pos_right (m i) hε)
    have hle : (⨅ z : E, w i z) ≤ w i y :=
      ciInf_le (w i).isBounded_range.bddBelow y
    have hwy : w i y < ε := by
      change w_star.toSeq i y - m i < ε; linarith
    linarith
  have hw_le_norm : ∀ i x, w i x ≤ ‖w_star‖ := by
    intro i x
    rw [TimeSpanBCF.norm_def]
    have hm_ge : w_star.toSeq i x - rawSpan (w_star.toSeq i) ≤ m i := by
      refine le_ciInf fun z ↦ ?_
      have hz := sub_le_rawSpan (w_star.toSeq i).isBounded_range.bddAbove
        (w_star.toSeq i).isBounded_range.bddBelow x z
      linarith
    have hsub : w i x ≤ rawSpan (w_star.toSeq i) := by
      change w_star.toSeq i x - m i ≤ _; linarith
    exact hsub.trans (w_star.rawSpan_le_spanSupNorm i)
  let lam_bar : ℕ → ℝ := fun i ↦
    (riskBellmanSlice hA2 hφ c γ isMax w_star i (Classical.arbitrary E)) / (φ i * γ)
  let lam : ℕ → ℝ := fun i ↦
    lam_bar i + (m i - m (i + 1)) / (φ i * γ)
  have hlam_mul : ∀ i : ℕ,
      lam i * (φ i * γ) =
        riskBellmanSlice hA2 hφ c γ isMax w_star i (Classical.arbitrary E) + m i - m (i + 1) := by
    intro i
    have hne : φ i * γ ≠ 0 := mul_ne_zero (hφ.pos i).ne' hγ
    dsimp only [lam, lam_bar]
    field_simp [hne, (hφ.pos i).ne']
    ring
  have hshift_next : ∀ i : ℕ, w_star.toSeq (i + 1) =
    w (i + 1) + BoundedContinuousFunction.const E (m (i + 1)) :=
    by
    intro i; ext y; simp [w]
  have hbell_opt : ∀ (i : ℕ) (x : E),
      w i x =
        if 0 < γ then
          ⨆ a : U, (φ i * (c (x, a) - lam i) * γ +
            Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a)))
        else
          ⨅ a : U, (φ i * (c (x, a) - lam i) * γ +
            Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a))) := by
    intro i x
    have hfix_ix : (riskBellmanOp hA2 hφ c γ isMax w_star).toSeq i x = w_star.toSeq i x :=
      congrArg (fun z : TimeSpanBCF E ↦ z.toSeq i x) hfix
    have hraw : w i x =
        riskBellmanSlice hA2 hφ c γ isMax w_star i x - lam i * (φ i * γ) - m (i + 1) := by
      change w_star.toSeq i x - m i = _
      rw [← hfix_ix, riskBellmanOp_toSeq, sub_apply, BoundedContinuousFunction.const_apply,
        hlam_mul i]
      ring
    have hstage_eq : ∀ a : U,
        riskBellmanKernel P φ c γ w_star i (x, a) - lam i * (φ i * γ) - m (i + 1) =
          φ i * (c (x, a) - lam i) * γ +
            Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a)) := by
      intro a
      rw [riskBellmanKernel_eq, hshift_next i,
        log_integral_exp_add_const (P (x, a)) (w (i + 1)) (m (i + 1))]
      ring
    have hcont_a : Continuous (fun a : U ↦ riskBellmanKernel P φ c γ w_star i (x, a)) :=
      (continuous_riskBellmanKernel hA2 φ c γ w_star i).comp (continuous_const.prodMk continuous_id)
    rw [hraw]
    by_cases hγpos : 0 < γ
    · have his : isMax = true := decide_eq_true hγpos
      simp only [hγpos, ↓reduceIte]
      rw [riskBellmanSlice_apply]
      simp only [his, ↓reduceIte]
      have hbdd : BddAbove (Set.range fun a : U ↦ riskBellmanKernel P φ c γ w_star i (x, a)) := by
        simpa using isCompact_univ.bddAbove_image hcont_a.continuousOn
      have hbdd' : BddAbove (Set.range fun a : U ↦
          riskBellmanKernel P φ c γ w_star i (x, a) - lam i * (φ i * γ) - m (i + 1)) := by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M - lam i * (φ i * γ) - m (i + 1), by
          rintro _ ⟨a, rfl⟩; linarith [hM ⟨a, rfl⟩]⟩
      refine le_antisymm ?_ ?_
      · have h1 : (⨆ a : U, riskBellmanKernel P φ c γ w_star i (x, a)) ≤
            (⨆ a : U, (φ i * (c (x, a) - lam i) * γ +
              Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a)))) +
            lam i * (φ i * γ) + m (i + 1) := by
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
      have hbdd : BddBelow (Set.range fun a : U ↦ riskBellmanKernel P φ c γ w_star i (x, a)) := by
        simpa using isCompact_univ.bddBelow_image hcont_a.continuousOn
      have hbdd' : BddBelow (Set.range fun a : U ↦
          riskBellmanKernel P φ c γ w_star i (x, a) - lam i * (φ i * γ) - m (i + 1)) := by
        obtain ⟨L, hL⟩ := hbdd
        exact ⟨L - lam i * (φ i * γ) - m (i + 1), by
          rintro _ ⟨a, rfl⟩; linarith [hL ⟨a, rfl⟩]⟩
      refine le_antisymm ?_ ?_
      · refine le_ciInf fun a ↦ ?_
        rw [← hstage_eq a]
        linarith [ciInf_le hbdd a]
      · have h1 : (⨅ a : U,
            (φ i * (c (x, a) - lam i) * γ + Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, a)))) +
            lam i * (φ i * γ) + m (i + 1) ≤
            ⨅ a : U, riskBellmanKernel P φ c γ w_star i (x, a) := by
          simp_rw [← hstage_eq]
          refine le_ciInf fun a ↦ ?_
          linarith [ciInf_le hbdd' a]
        linarith
  let stage : ℕ → (E × U) →ᵇ ℝ := fun i ↦
    { toFun := fun q ↦ φ i * (c q - lam i) * γ + Real.log (∫ y, Real.exp (w (i + 1) y) ∂P q)
      continuous_toFun := by
        refine ((continuous_const.mul
          (c.continuous.sub continuous_const)).mul continuous_const).add ?_
        refine Continuous.log (hA2 {
          toFun := fun y ↦ Real.exp (w (i + 1) y)
          continuous_toFun := Real.continuous_exp.comp (w (i + 1)).continuous
          map_bounded' := ⟨2 * Real.exp ‖w (i + 1)‖, fun y₁ y₂ ↦ by
            have hb : ∀ y : E, |Real.exp (w (i + 1) y)| ≤ Real.exp ‖w (i + 1)‖ := fun y ↦ by
              rw [abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((w (i + 1)).norm_coe_le_norm y))
            rw [Real.dist_eq]
            have h1 := hb y₁
            have h2 := hb y₂
            have htri := abs_sub_le (Real.exp (w (i + 1) y₁)) 0 (Real.exp (w (i + 1) y₂))
            simp only [sub_zero, zero_sub, abs_neg] at htri
            exact htri.trans ((add_le_add h1 h2).trans_eq (two_mul _).symm)⟩ }) ?_
        intro q
        exact (integral_exp_pos (P q) (w (i + 1))).ne'
      map_bounded' := ⟨2 * (φ i * (‖c‖ + |lam i|) * |γ| + ‖w (i + 1)‖), fun q₁ q₂ ↦ by
        have hb : ∀ q : E × U,
            |φ i * (c q - lam i) * γ + Real.log (∫ y, Real.exp (w (i + 1) y) ∂P q)| ≤
              φ i * (‖c‖ + |lam i|) * |γ| + ‖w (i + 1)‖ := by
          intro q
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (hφ.nonneg i)]
            refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg γ)
            exact mul_le_mul_of_nonneg_left
              ((abs_sub _ _).trans (add_le_add (c.norm_coe_le_norm q) le_rfl)) (hφ.nonneg i)
          · have hZ_le : ∫ y, Real.exp (w (i + 1) y) ∂P q ≤ Real.exp ‖w (i + 1)‖ := by
              calc
                ∫ y, Real.exp (w (i + 1) y) ∂P q
                  ≤ ∫ _y, Real.exp ‖w (i + 1)‖ ∂P q :=
                    integral_mono
                      (Integrable.of_bound
                        (Real.continuous_exp.measurable.comp (w
                          (i + 1)).continuous.measurable).aestronglyMeasurable
                        (Real.exp ‖w (i + 1)‖) (ae_of_all _ fun y ↦ by
                          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                          exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((w
                            (i + 1)).norm_coe_le_norm y))))
                      (integrable_const _) fun y ↦
                        Real.exp_le_exp.mpr ((le_abs_self _).trans ((w (i + 1)).norm_coe_le_norm y))
                _ = Real.exp ‖w (i + 1)‖ := by simp
            have hZ_low : Real.exp (-‖w (i + 1)‖) ≤ ∫ y, Real.exp (w (i + 1) y) ∂P q := by
              calc
                Real.exp (-‖w (i + 1)‖) = ∫ _y, Real.exp (-‖w (i + 1)‖) ∂P q := by simp
                _ ≤ ∫ y, Real.exp (w (i + 1) y) ∂P q :=
                  integral_mono (integrable_const _)
                    (Integrable.of_bound
                      (Real.continuous_exp.measurable.comp (w
                        (i + 1)).continuous.measurable).aestronglyMeasurable
                      (Real.exp ‖w (i + 1)‖) (ae_of_all _ fun y ↦ by
                        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                        exact Real.exp_le_exp.mpr ((le_abs_self _).trans ((w
                          (i + 1)).norm_coe_le_norm y))))
                    fun y ↦ Real.exp_le_exp.mpr (neg_le_of_abs_le ((w (i + 1)).norm_coe_le_norm y))
            rw [abs_le]
            constructor
            · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
            · have :=
              Real.log_le_log (integral_exp_pos (P q) (w (i + 1))) hZ_le; rwa [Real.log_exp] at this
        rw [Real.dist_eq]
        have h1 := hb q₁
        have h2 := hb q₂
        have htri := abs_sub_le
          (φ i * (c q₁ - lam i) * γ + Real.log (∫ y, Real.exp (w (i + 1) y) ∂P q₁)) 0
          (φ i * (c q₂ - lam i) * γ + Real.log (∫ y, Real.exp (w (i + 1) y) ∂P q₂))
        simp only [sub_zero, zero_sub, abs_neg] at htri
        linarith⟩ }
  have hsel : ∀ i : ℕ, ∃ u : E → U, Measurable u ∧
      ∀ x : E, w i x = φ i * (c (x, u x) - lam i) * γ +
        Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, u x)) := by
    intro i
    by_cases hγpos : 0 < γ
    · obtain ⟨u, hum, hu_max⟩ := exists_measurable_argmax_compact (stage i).continuous
      refine ⟨u, hum, fun x ↦ ?_⟩
      rw [hbell_opt i x]; simp only [hγpos, ↓reduceIte]
      exact (hu_max x).symm
    · obtain ⟨u, hum, hu_min⟩ := exists_measurable_argmin_compact (stage i).continuous
      refine ⟨u, hum, fun x ↦ ?_⟩
      rw [hbell_opt i x]; simp only [hγpos, ↓reduceIte]
      exact (hu_min x).symm
  let u_hat : ℕ → E → U := fun i ↦ (hsel i).choose
  have hu_meas : ∀ i : ℕ, Measurable (u_hat i) := fun i ↦ (hsel i).choose_spec.1
  have hbell_att : ∀ i x, w i x =
      φ i * (c (x, u_hat i x) - lam i) * γ +
        Real.log (∫ y, Real.exp (w (i + 1) y) ∂P (x, u_hat i x)) := fun i x ↦
    (hsel i).choose_spec.2 x
  refine ⟨w, lam, u_hat, hu_meas, hw_inf, hw_nonneg,
    fun K hB1 i x ↦ (hw_le_norm i x).trans (hB1_norm K hB1),
    fun hB2 i x ↦ (hw_le_norm i x).trans (hB2_norm hB2),
    hbell_opt, hbell_att, ?_⟩
  intro k x
  have : Nonempty (AdmissibleStrategy E U) := ⟨AdmissibleStrategy.ofMarkov k u_hat hu_meas⟩
  let Cw := ‖w_star‖
  have hCw0 : 0 ≤ Cw := norm_nonneg w_star
  have hbw : ∀ j y, |w (k + j) y| ≤ Cw := fun j y ↦ by
    rw [abs_of_nonneg (hw_nonneg (k + j) y)]
    exact hw_le_norm (k + j) y
  let L : ℝ := liminf (fun n : ℕ ↦ (discountPartialSum φ k n)⁻¹ *
    ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)) atTop
  let B_lim : ℝ := ‖c‖ + 2 * Cw * (|γ| * φ k)⁻¹
  have hbound_V : ∀ (V : AdmissibleStrategy E U) (n : ℕ),
      |(γ * discountPartialSum φ k n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x V)| ≤ ‖c‖ := by
    intro V n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [norm_nonneg c]
    · have hsum_pos := hφ.partialSum_pos k hn
      let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
      have hYn_meas : Measurable Yn :=
        Finset.measurable_sum (Finset.range n) fun j _ ↦
          (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
      have hYn_abs_le : ∀ ω, |Yn ω| ≤ discountPartialSum φ k n * ‖c‖ := by
        intro ω
        calc
          |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range n, φ (k + j) * ‖c‖ :=
              Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                exact mul_le_mul_of_nonneg_left (c.norm_coe_le_norm _) (hφ.nonneg (k + j))
          _ = (∑ j ∈ Finset.range n, φ (k + j)) * ‖c‖ := by rw [Finset.sum_mul]
          _ = discountPartialSum φ k n * ‖c‖ := by rw [sum_range_discount_eq]
      have hint_exp : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
        Integrable.of_bound
          ((Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable)
          (Real.exp (|γ| * (discountPartialSum φ k n * ‖c‖))) (ae_of_all _ fun ω ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_exp.mpr ((le_abs_self _).trans (by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ))))
      have hZ_le : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
          Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) := by
        calc
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
            ≤ ∫ _ω, Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) ∂trajMeasure P x V :=
              integral_mono hint_exp (integrable_const _) fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : γ * Yn ω ≤ |γ| * |Yn ω| := (le_abs_self _).trans_eq (abs_mul _ _)
                have h2 : |γ| * |Yn ω| ≤ |γ| * (discountPartialSum φ k n * ‖c‖) :=
                  mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ)
                linarith [show |γ| * (discountPartialSum φ k n * ‖c‖) =
                  |γ| * discountPartialSum φ k n * ‖c‖ by ring])
          _ = Real.exp (|γ| * discountPartialSum φ k n * ‖c‖) := by simp
      have hZ_low : Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖)) ≤
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
        calc
          Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖))
            = ∫ _ω, Real.exp (-(|γ| * discountPartialSum φ k n * ‖c‖)) ∂trajMeasure P x V := by simp
          _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
              integral_mono (integrable_const _) hint_exp fun ω ↦ Real.exp_le_exp.mpr (by
                have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
                have h2 : |γ| * |Yn ω| ≤ |γ| * discountPartialSum φ k n * ‖c‖ := by
                  have := mul_le_mul_of_nonneg_left (hYn_abs_le ω) (abs_nonneg γ)
                  linarith [show |γ| * (discountPartialSum φ k n * ‖c‖) =
                    |γ| * discountPartialSum φ k n * ‖c‖ by ring]
                linarith)
      have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
        lt_of_lt_of_le (Real.exp_pos _) hZ_low
      have hlog_abs : |Real.log (∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V)| ≤
          |γ| * discountPartialSum φ k n * ‖c‖ := by
        rw [abs_le]
        constructor
        · have := Real.log_le_log (Real.exp_pos _) hZ_low; rwa [Real.log_exp] at this
        · have := Real.log_le_log hZ_pos hZ_le; rwa [Real.log_exp] at this
      rw [abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
      have hs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
      have ha_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
      calc
        (|γ| * discountPartialSum φ k n)⁻¹ * |Real.log (∫ ω, Real.exp
          (γ * Yn ω) ∂trajMeasure P x V)|
          ≤ (|γ| * discountPartialSum φ k n)⁻¹ * (|γ| * discountPartialSum φ k n * ‖c‖) :=
            mul_le_mul_of_nonneg_left hlog_abs
              (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) hsum_pos.le))
        _ = ‖c‖ := by field_simp
  have hstep_all : ∀ (V : AdmissibleStrategy E U) {n : ℕ} (hn : 1 ≤ n),
      (γ * discountPartialSum φ k n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x V) ≤
        (discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j) +
          (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹ := by
    intro V n hn
    have hsum_pos := hφ.partialSum_pos k hn
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
    let Λn : ℝ := ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)
    have hYn_meas : Measurable Yn :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
    have hint_Y : Integrable (fun ω ↦ Real.exp (γ * Yn ω)) (trajMeasure P x V) :=
      Integrable.of_bound
        ((Real.continuous_exp.measurable.comp (hYn_meas.const_mul γ)).aestronglyMeasurable)
        (Real.exp (|γ| * ((n : ℝ) * ‖c‖))) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
          calc
            |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                  (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
            _ = (n : ℝ) * ‖c‖ := by simp)
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
      have hlow : Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P
        x V :=
        by
        calc
          Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) =
              ∫ _ω, Real.exp (-(|γ| * ((n : ℝ) * ‖c‖))) ∂trajMeasure P x V := by simp
          _ ≤ ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V :=
            integral_mono (integrable_const _) hint_Y fun ω ↦ Real.exp_le_exp.mpr (by
              have h1 : -(|γ| * |Yn ω|) ≤ γ * Yn ω := neg_le_of_abs_le (by rw [abs_mul])
              have h2 : |γ| * |Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                calc
                  |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                      Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                      rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                      exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                  _ = (n : ℝ) * ‖c‖ := by simp
              linarith)
      exact lt_of_lt_of_le (Real.exp_pos _) hlow
    have hhs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
    by_cases hγpos : 0 < γ
    · have htele := integral_exp_weighted_reward_le c (fun j ↦ γ * φ (k + j)) (fun j ↦ lam (k + j))
        (fun j ↦ w (k + j)) (fun j ↦ (w (k + j)).continuous.measurable) hbw n
        (fun j _ y a ↦ by
          have hb := hbell_opt (k + j) y
          simp only [hγpos, ↓reduceIte] at hb
          have hbdd : BddAbove (Set.range fun b : U ↦
              φ (k + j) * (c (y, b) - lam (k + j)) * γ +
                Real.log (∫ z, Real.exp (w (k + j + 1) z) ∂P (y, b))) := by
            have hcont_b : Continuous (fun b : U ↦ stage (k + j) (y, b)) :=
              (stage (k + j)).continuous.comp (continuous_const.prodMk continuous_id)
            simpa [stage] using isCompact_univ.bddAbove_image hcont_b.continuousOn
          have hle := (le_ciSup hbdd a).trans_eq hb.symm
          rw [← add_assoc]
          linarith [show γ * φ (k + j) * (c (y, a) - lam (k + j)) =
            φ (k + j) * (c (y, a) - lam (k + j)) * γ by ring])
        x V
      have hexp_bound : ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V ≤
          Real.exp (γ * Λn + w k x + Cw) := by
        calc
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V
            = (∫ ω, Real.exp (γ * Yn ω - γ * Λn - Cw) ∂trajMeasure P x V) *
                Real.exp (γ * Λn + Cw) := by
              rw [← integral_mul_const]
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only; rw [← Real.exp_add]; congr 1; ring
          _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j))) +
                w (k + n) (ω n).1) ∂trajMeasure P x V) * Real.exp (γ * Λn + Cw) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine integral_mono
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    (((hYn_meas.const_mul γ).sub measurable_const).sub
                      measurable_const)).aestronglyMeasurable
                  (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * Λn + Cw|)) (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    have h1 : |γ * Yn ω - γ * Λn - Cw| ≤ |γ * Yn ω| + |γ * Λn + Cw| := by
                      have : γ * Yn ω - γ * Λn - Cw = γ * Yn ω - (γ * Λn + Cw) := by ring
                      rw [this]; exact abs_sub _ _
                    have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                      calc
                        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                            rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                            exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                        _ = (n : ℝ) * ‖c‖ := by simp
                    linarith))
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                      ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                        measurable_const).const_mul _).add
                      ((w (k + n)).continuous.measurable.comp
                        (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                  (Real.exp ((∑ j ∈ Finset.range n, |γ * φ (k + j)| * (‖c‖ + |lam (k + j)|)) + Cw))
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
              have hsum_split : ∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j)) =
                  γ * Yn ω - γ * Λn := by
                dsimp only [Yn, Λn]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              have hwn : -Cw ≤ w (k + n) (ω n).1 := neg_le_of_abs_le (hbw n (ω n).1)
              linarith
          _ ≤ Real.exp (w k x) * Real.exp (γ * Λn + Cw) :=
              mul_le_mul_of_nonneg_right htele (Real.exp_pos _).le
          _ = Real.exp (γ * Λn + w k x + Cw) := by rw [← Real.exp_add]; congr 1; ring
      have hlog_le := Real.log_le_log hZ_pos hexp_bound
      rw [Real.log_exp] at hlog_le
      have hmul := mul_le_mul_of_nonneg_left hlog_le
        (inv_nonneg.mpr (mul_pos hγpos hsum_pos).le)
      have hwk : w k x ≤ Cw := (le_abs_self _).trans (hbw 0 x)
      have habs_γ : |γ| = γ := abs_of_pos hγpos
      have halg : (γ * discountPartialSum φ k n)⁻¹ * (γ * Λn + w k x + Cw) ≤
          (discountPartialSum φ k n)⁻¹ * Λn + (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹ := by
        rw [habs_γ]
        have h1 : (γ * discountPartialSum φ k n)⁻¹ * (γ * Λn + w k x + Cw) =
            (discountPartialSum φ k n)⁻¹ * Λn + (w k x + Cw) * (γ * discountPartialSum φ k n)⁻¹ :=
              by
          field_simp [hγ, hhs_ne]; ring
        have h2 : (w k x + Cw) * (γ * discountPartialSum φ k n)⁻¹ ≤
            (2 * Cw * γ⁻¹) * (discountPartialSum φ k n)⁻¹ := by
          have : (2 * Cw * γ⁻¹) * (discountPartialSum φ k n)⁻¹ =
              (2 * Cw) * (γ * discountPartialSum φ k n)⁻¹ := by field_simp [hγ, hhs_ne]
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (inv_nonneg.mpr (mul_pos hγpos hsum_pos).le)
        linarith
      exact hmul.trans halg
    · push Not at hγpos
      have hγneg : γ < 0 := lt_of_le_of_ne hγpos hγ
      have htele := integral_exp_weighted_reward_ge c (fun j ↦ γ * φ (k + j)) (fun j ↦ lam (k + j))
        (fun j ↦ w (k + j)) (fun j ↦ (w (k + j)).continuous.measurable) hbw n
        (fun j _ y a ↦ by
          have hb := hbell_opt (k + j) y
          simp only [not_lt.mpr hγpos, ↓reduceIte] at hb
          have hbdd : BddBelow (Set.range fun b : U ↦
              φ (k + j) * (c (y, b) - lam (k + j)) * γ +
                Real.log (∫ z, Real.exp (w (k + j + 1) z) ∂P (y, b))) := by
            have hcont_b : Continuous (fun b : U ↦ stage (k + j) (y, b)) :=
              (stage (k + j)).continuous.comp (continuous_const.prodMk continuous_id)
            simpa [stage] using isCompact_univ.bddBelow_image hcont_b.continuousOn
          have hle := hb.le.trans (ciInf_le hbdd a)
          rw [← add_assoc]
          linarith [show γ * φ (k + j) * (c (y, a) - lam (k + j)) =
            φ (k + j) * (c (y, a) - lam (k + j)) * γ by ring])
        x V
      have hexp_low : Real.exp (γ * Λn + w k x - Cw) ≤
          ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
        calc
          Real.exp (γ * Λn + w k x - Cw)
            = Real.exp (w k x) * Real.exp (γ * Λn - Cw) := by
              rw [← Real.exp_add]; congr 1; ring
          _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j))) +
                w (k + n) (ω n).1) ∂trajMeasure P x V) * Real.exp (γ * Λn - Cw) :=
              mul_le_mul_of_nonneg_right htele (Real.exp_pos _).le
          _ ≤ (∫ ω, Real.exp (γ * Yn ω - γ * Λn + Cw) ∂trajMeasure P x V) *
                Real.exp (γ * Λn - Cw) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              refine integral_mono
                (Integrable.of_bound
                  (Real.continuous_exp.measurable.comp
                    ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                      ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                        measurable_const).const_mul _).add
                      ((w (k + n)).continuous.measurable.comp
                        (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                  (Real.exp ((∑ j ∈ Finset.range n, |γ * φ (k + j)| * (‖c‖ + |lam (k + j)|)) + Cw))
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
                  (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * Λn - Cw|)) (ae_of_all _ fun ω ↦ by
                    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                    have h1 : |γ * Yn ω - γ * Λn + Cw| ≤ |γ * Yn ω| + |γ * Λn - Cw| := by
                      have : γ * Yn ω - γ * Λn + Cw = γ * Yn ω - (γ * Λn - Cw) := by ring
                      rw [this]; exact abs_sub _ _
                    have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                      calc
                        |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                            Finset.abs_sum_le_sum_abs _ _
                        _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                            rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                            exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                              (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                        _ = (n : ℝ) * ‖c‖ := by simp
                    linarith))
                fun ω ↦ Real.exp_le_exp.mpr ?_
              have hsum_split : ∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j)) =
                  γ * Yn ω - γ * Λn := by
                dsimp only [Yn, Λn]
                rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ by ring
              have hwn : w (k + n) (ω n).1 ≤ Cw := (le_abs_self _).trans (hbw n (ω n).1)
              linarith
          _ = ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x V := by
              rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              dsimp only; rw [← Real.exp_add]; congr 1; ring
      have hlog_ge := Real.log_le_log (Real.exp_pos _) hexp_low
      rw [Real.log_exp] at hlog_ge
      have hneg_inv : (γ * discountPartialSum φ k n)⁻¹ ≤ 0 :=
        inv_nonpos.mpr (mul_nonpos_of_nonpos_of_nonneg hγneg.le hsum_pos.le)
      have hmul := mul_le_mul_of_nonpos_left hlog_ge hneg_inv
      have hwk : 0 ≤ w k x := hw_nonneg k x
      have habs_γ : |γ| = -γ := abs_of_neg hγneg
      have halg : (γ * discountPartialSum φ k n)⁻¹ * (γ * Λn + w k x - Cw) ≤
          (discountPartialSum φ k n)⁻¹ * Λn + (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹ := by
        rw [habs_γ]
        have h1 : (γ * discountPartialSum φ k n)⁻¹ * (γ * Λn + w k x - Cw) =
            (discountPartialSum φ k n)⁻¹ * Λn + (Cw - w k x) * ((-γ) * discountPartialSum φ k
              n)⁻¹ :=
              by
          field_simp [hγ, hhs_ne]; ring
        have h2 : (Cw - w k x) * ((-γ) * discountPartialSum φ k n)⁻¹ ≤
            (2 * Cw * (-γ)⁻¹) * (discountPartialSum φ k n)⁻¹ := by
          have : (2 * Cw * (-γ)⁻¹) * (discountPartialSum φ k n)⁻¹ =
              (2 * Cw) * ((-γ) * discountPartialSum φ k n)⁻¹ := by field_simp [hγ, hhs_ne]
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith)
            (inv_nonneg.mpr (mul_pos (neg_pos.mpr hγneg) hsum_pos).le)
        linarith
      exact hmul.trans halg
  have hdiff_opt : ∀ {n : ℕ}, 1 ≤ n →
      |(γ * discountPartialSum φ k n)⁻¹ *
        Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
          ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) -
        (discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)| ≤
      (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹ := by
    intro n hn
    have hsum_pos := hφ.partialSum_pos k hn
    have hhs_ne : discountPartialSum φ k n ≠ 0 := hsum_pos.ne'
    let Yn : (ℕ → E × U) → ℝ := fun ω ↦ ∑ j ∈ Finset.range n, φ (k + j) * c (ω j)
    let Λn : ℝ := ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)
    have hYn_meas : Measurable Yn :=
      Finset.measurable_sum (Finset.range n) fun j _ ↦
        (c.continuous.measurable.comp (measurable_pi_apply j)).const_mul _
    have htele := integral_exp_weighted_reward_eq_ofMarkov c (fun j ↦ γ * φ (k + j))
      (fun j ↦ lam (k + j)) (fun j ↦ w (k + j))
      (fun j ↦ (w (k + j)).continuous.measurable) hbw k u_hat hu_meas n
      (fun j _ y ↦ by
        have hb := hbell_att (k + j) y
        rw [← add_assoc]
        linarith [show γ * φ (k + j) * (c (y, u_hat (k + j) y) - lam (k + j)) =
          φ (k + j) * (c (y, u_hat (k + j) y) - lam (k + j)) * γ by ring]) x
    have hZ_up : ∫ ω, Real.exp (γ * Yn ω)
        ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) ≤
        Real.exp (γ * Λn + w k x + Cw) := by
      calc
        ∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)
          = (∫ ω, Real.exp (γ * Yn ω - γ * Λn - Cw)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) *
              Real.exp (γ * Λn + Cw) := by
            rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only; rw [← Real.exp_add]; congr 1; ring
        _ ≤ (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j))) +
              w (k + n) (ω n).1)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) *
              Real.exp (γ * Λn + Cw) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine integral_mono
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  (((hYn_meas.const_mul γ).sub measurable_const).sub
                    measurable_const)).aestronglyMeasurable
                (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * Λn + Cw|)) (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  have h1 : |γ * Yn ω - γ * Λn - Cw| ≤ |γ * Yn ω| + |γ * Λn + Cw| := by
                    have : γ * Yn ω - γ * Λn - Cw = γ * Yn ω - (γ * Λn + Cw) := by ring
                    rw [this]; exact abs_sub _ _
                  have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                    calc
                      |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                          exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                      _ = (n : ℝ) * ‖c‖ := by simp
                  linarith))
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                    ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                      measurable_const).const_mul _).add
                    ((w (k + n)).continuous.measurable.comp
                      (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                (Real.exp ((∑ j ∈ Finset.range n, |γ * φ (k + j)| * (‖c‖ + |lam (k + j)|)) + Cw))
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
            have hsum_split : ∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j)) =
                γ * Yn ω - γ * Λn := by
              dsimp only [Yn, Λn]
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hwn : -Cw ≤ w (k + n) (ω n).1 := neg_le_of_abs_le (hbw n (ω n).1)
            linarith
        _ = Real.exp (γ * Λn + w k x + Cw) := by
            rw [htele, Nat.add_zero, ← Real.exp_add]; congr 1; ring
    have hZ_lo : Real.exp (γ * Λn + w k x - Cw) ≤
        ∫ ω, Real.exp (γ * Yn ω) ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) :=
          by
      calc
        Real.exp (γ * Λn + w k x - Cw)
          = (∫ ω, Real.exp ((∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j))) +
              w (k + n) (ω n).1)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) *
              Real.exp (γ * Λn - Cw) := by
            rw [htele, Nat.add_zero, ← Real.exp_add]; congr 1; ring
        _ ≤ (∫ ω, Real.exp (γ * Yn ω - γ * Λn + Cw)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) *
              Real.exp (γ * Λn - Cw) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            refine integral_mono
              (Integrable.of_bound
                (Real.continuous_exp.measurable.comp
                  ((Finset.measurable_sum (Finset.range n) fun j _ ↦
                    ((c.continuous.measurable.comp (measurable_pi_apply j)).sub
                      measurable_const).const_mul _).add
                    ((w (k + n)).continuous.measurable.comp
                      (measurable_fst.comp (measurable_pi_apply n))))).aestronglyMeasurable
                (Real.exp ((∑ j ∈ Finset.range n, |γ * φ (k + j)| * (‖c‖ + |lam (k + j)|)) + Cw))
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
                (Real.exp (|γ| * ((n : ℝ) * ‖c‖) + |γ * Λn - Cw|)) (ae_of_all _ fun ω ↦ by
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
                  have h1 : |γ * Yn ω - γ * Λn + Cw| ≤ |γ * Yn ω| + |γ * Λn - Cw| := by
                    have : γ * Yn ω - γ * Λn + Cw = γ * Yn ω - (γ * Λn - Cw) := by ring
                    rw [this]; exact abs_sub _ _
                  have h2 : |γ * Yn ω| ≤ |γ| * ((n : ℝ) * ‖c‖) := by
                    rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
                    calc
                      |Yn ω| ≤ ∑ j ∈ Finset.range n, |φ (k + j) * c (ω j)| :=
                          Finset.abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _j ∈ Finset.range n, ‖c‖ := Finset.sum_le_sum fun j _ ↦ by
                          rw [abs_mul, abs_of_nonneg (hφ.nonneg (k + j))]
                          exact (mul_le_mul (hφ.le_one (k + j)) (c.norm_coe_le_norm _)
                            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
                      _ = (n : ℝ) * ‖c‖ := by simp
                  linarith))
              fun ω ↦ Real.exp_le_exp.mpr ?_
            have hsum_split : ∑ j ∈ Finset.range n, γ * φ (k + j) * (c (ω j) - lam (k + j)) =
                γ * Yn ω - γ * Λn := by
              dsimp only [Yn, Λn]
              rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hwn : w (k + n) (ω n).1 ≤ Cw := (le_abs_self _).trans (hbw n (ω n).1)
            linarith
        _ = ∫ ω, Real.exp (γ * Yn ω)
              ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) := by
            rw [← integral_mul_const]; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hZ_pos : 0 < ∫ ω, Real.exp (γ * Yn ω)
        ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) :=
      lt_of_lt_of_le (Real.exp_pos _) hZ_lo
    have hlog_lo := Real.log_le_log (Real.exp_pos _) hZ_lo
    rw [Real.log_exp] at hlog_lo
    have hlog_up := Real.log_le_log hZ_pos hZ_up
    rw [Real.log_exp] at hlog_up
    have hlog_diff : |Real.log (∫ ω, Real.exp (γ * Yn ω)
        ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) - γ * Λn| ≤ 2 * Cw := by
      have hwk : |w k x| ≤ Cw := hbw 0 x
      rw [abs_le]
      constructor <;> linarith [(abs_le.mp hwk).1, (abs_le.mp hwk).2]
    have hdiff_eq :
        (γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) -
          (discountPartialSum φ k n)⁻¹ * Λn =
        (γ * discountPartialSum φ k n)⁻¹ *
          (Real.log (∫ ω, Real.exp (γ * Yn ω)
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas)) - γ * Λn) := by
      field_simp [hγ, hhs_ne]
    rw [hdiff_eq, abs_mul, abs_inv, abs_mul, abs_of_pos hsum_pos]
    have ha_ne : |γ| ≠ 0 := abs_ne_zero.mpr hγ
    have halg : (|γ| * discountPartialSum φ k n)⁻¹ * (2 * Cw) =
        (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹ := by
      field_simp [ha_ne, hhs_ne]
    exact (mul_le_mul_of_nonneg_left hlog_diff
      (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) hsum_pos.le))).trans_eq halg
  have hB_lam : ∀ n : ℕ,
      |(discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j)| ≤ B_lim := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [discountPartialSum_zero, inv_zero, zero_mul, abs_zero]
      have h1 : 0 ≤ ‖c‖ := norm_nonneg c
      have h2 : 0 ≤ 2 * Cw * (|γ| * φ k)⁻¹ :=
        mul_nonneg (mul_nonneg zero_le_two hCw0)
          (inv_nonneg.mpr (mul_nonneg (abs_nonneg γ) (hφ.pos k).le))
      linarith
    · have h1 := hbound_V (AdmissibleStrategy.ofMarkov k u_hat hu_meas) n
      have h2 := hdiff_opt hn
      have hsum_ge : φ k ≤ discountPartialSum φ k n := by
        rw [← sum_range_discount_eq]
        calc
          φ k = φ (k + 0) := by simp
          _ ≤ ∑ j ∈ Finset.range n, φ (k + j) :=
            Finset.single_le_sum (fun j _ ↦ hφ.nonneg (k + j)) (Finset.mem_range.mpr hn)
      have hinv_le : (discountPartialSum φ k n)⁻¹ ≤ (φ k)⁻¹ :=
        inv_anti₀ (hφ.pos k) hsum_ge
      have htail_le : (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹ ≤
          2 * Cw * (|γ| * φ k)⁻¹ := by
        calc
          (2 * Cw * |γ|⁻¹) * (discountPartialSum φ k n)⁻¹
            ≤ (2 * Cw * |γ|⁻¹) * (φ k)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv_le
                (mul_nonneg (mul_nonneg zero_le_two hCw0) (inv_nonneg.mpr (abs_nonneg γ)))
          _ = 2 * Cw * (|γ| * φ k)⁻¹ := by rw [mul_inv, mul_assoc]
      have htri := abs_sub_le
        ((discountPartialSum φ k n)⁻¹ * ∑ j ∈ Finset.range n, φ (k + j) * lam (k + j))
        ((γ * discountPartialSum φ k n)⁻¹ *
          Real.log (∫ ω, Real.exp (γ * ∑ j ∈ Finset.range n, φ (k + j) * c (ω j))
            ∂trajMeasure P x (AdmissibleStrategy.ofMarkov k u_hat hu_meas))) 0
      rw [abs_sub_comm] at htri h2
      simp only [zero_sub, sub_zero, abs_neg] at htri
      dsimp only [B_lim]
      linarith
  have h_all_le : ∀ V : AdmissibleStrategy E U, riskDiscountedReward P φ c γ k x V ≤ L := by
    intro V
    refine liminf_le_liminf_of_eventually_le_add (B := B_lim + ‖c‖)
      (fun n ↦ (hbound_V V n).trans (le_add_of_nonneg_left
        ((abs_nonneg _).trans (hB_lam n))))
      (fun n ↦ (hB_lam n).trans (le_add_of_nonneg_right (norm_nonneg c)))
      (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (2 * Cw * |γ|⁻¹)) ?_
    refine eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    simpa using hstep_all V hn
  have h_opt_eq : riskDiscountedReward P φ c γ k x (AdmissibleStrategy.ofMarkov k u_hat hu_meas) =
    L :=
    by
    refine liminf_eq_liminf_of_eventually_abs_sub_le (B := B_lim + ‖c‖)
      (fun n ↦ (hbound_V _ n).trans (le_add_of_nonneg_left
        ((abs_nonneg _).trans (hB_lam n))))
      (fun n ↦ (hB_lam n).trans (le_add_of_nonneg_right (norm_nonneg c)))
      (tendsto_const_mul_inv_of_tendsto_atTop (hφ.tendsto_partialSum_atTop k) (2 * Cw * |γ|⁻¹)) ?_
    exact eventually_atTop.mpr ⟨1, fun n hn ↦ hdiff_opt hn⟩
  have hval_eq : riskDiscountedValue P φ c γ k x = L := by
    rw [riskDiscountedValue_def]
    refine le_antisymm (ciSup_le h_all_le) ?_
    rw [← h_opt_eq]
    exact le_ciSup ⟨L, by rintro _ ⟨V, rfl⟩; exact h_all_le V⟩
      (AdmissibleStrategy.ofMarkov k u_hat hu_meas)
  exact ⟨hval_eq.trans h_opt_eq.symm, hval_eq⟩

end Papers.arxiv_2306_14224
