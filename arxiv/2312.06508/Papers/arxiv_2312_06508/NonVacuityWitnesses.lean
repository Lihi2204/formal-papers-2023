module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyang Wu, Changxin Liu, Sindri Magnusson,
   Mikael Johansson, "Asynchronous Distributed Optimization with Delay-free Parameters",
   arXiv:2312.06508 (v2), https://arxiv.org/abs/2312.06508. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_06508.AdaptiveBacktracking
public import Papers.arxiv_2312_06508.AdaptiveStepProxDgd
public import Papers.arxiv_2312_06508.AsyncDgdAtc
public import Papers.arxiv_2312_06508.AsyncProxDgd
public import Papers.arxiv_2312_06508.OptimalityGap
public import Papers.arxiv_2312_06508.TopologyRemark
public import Papers.arxiv_2312_06508.WitnessSetup

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Joint Non-Vacuity Witnesses on $K_2$

Constructs concrete non-degenerate witnesses on the 2-node complete graph $K_2$ over $\mathbb{R}^1$
and $\mathbb{R}^2$ verifying joint satisfiability of all assumption bundles (`AsmProb`, bounded
unregularized consensus optimal set `hbd_opt`, `AsmOptSolExist`, `AsmStrongConvexity`,
`AsmStrongerCond`, `AsmIdenticalStrongCond`, `AsmTotalAsync`, `AsmPartialAsync`, finite delay
epochs `delayEpoch ... m = (k_m : ℕ∞)` for $m \ge 1$, `proxDgdStepCond`, `dgdAtcStepCond`,
`adaptStepCond`, and back-tracking parameters) with genuinely non-zero, heterogeneous optimal and
fixed-point solutions (`zOpt ≠ 0`, `xStar ≠ 0`, `xStar 0 ≠ xStar 1`, `consensusProj xStar ≠ 0`)
and interior contraction rates (`0 < rate < 1`).

Instantiates all headline results (`Lemmas 1–3`, `Appendix A` rank-deficient least squares without
strong convexity, `Theorems 1–7`, `(eq:mkmupperbound)`, `(eq:mkbest)`, repaired
`\eqref{eq:shrink_error_adapt}`, DGD-ATC rate/step comparisons, the topology Remark on both
Metropolis and lazy Metropolis matrices, adaptive steps, and finite back-tracking termination) in
`witness_delayEpoch_finite`, `witness_leastSquares_nonStrongConvex_instantiated`,
`joint_nonvacuity_witness`, `witness_main_theorems_instantiated`,
`joint_nonvacuity_adaptStep_witness`, and `witness_adaptStep_instantiated`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2312_06508

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Shifted Quadratic and Weighted-Norm Building Blocks -/

private noncomputable abbrev wE0 : LocalSpace 1 := WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))

private noncomputable abbrev wCenter (i : Fin 2) : LocalSpace 1 :=
  if i = 0 then (2 : ℝ) • wE0 else (6 : ℝ) • wE0

private lemma localSpace1_norm_sq (x : LocalSpace 1) : ‖x‖ ^ 2 = (x 0) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]

private lemma norm_wE0 : ‖wE0‖ = 1 := by
  rw [← Real.sqrt_sq (norm_nonneg wE0), localSpace1_norm_sq]; simp

private lemma hasGradientAt_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c x : E) :
    HasGradientAt (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) (x - c) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const c
  have hfd : HasFDerivAt (fun z ↦ ⟪z - c, z - c⟫_ℝ) (innerSL ℝ ((2 : ℝ) • (x - c))) x := by
    refine (hsub.inner ℝ hsub).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, fderivInnerCLM_apply, innerSL_apply_apply,
      real_inner_smul_left]
    rw [real_inner_comm (x - c) v, two_mul]
  simp_rw [real_inner_self_eq_norm_sq] at hfd
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr ((hfd.const_mul (1 / 2 : ℝ)).congr_fderiv ?_)
  ext v; simp

private lemma convexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    ConvexOn ℝ Set.univ (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) :=
  (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_half_norm_sub_sq c z).mpr fun x _ y _ ↦ by
    rw [show (y - c) - (x - c) = y - x by abel, real_inner_self_eq_norm_sq]
    exact sq_nonneg _

private lemma strongConvexOn_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (c : E) :
    StrongConvexOn Set.univ 1 (fun z ↦ (1 / 2 : ℝ) * ‖z - c‖ ^ 2) :=
  (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    fun z _ ↦ hasGradientAt_half_norm_sub_sq c z).mpr fun x _ y _ ↦ by
    rw [show (y - c) - (x - c) = y - x by abel, real_inner_self_eq_norm_sq, one_mul]

private lemma isProper_coe_mul_norm {E : Type*} [SeminormedAddCommGroup E] (a : ℝ) :
    TauCeti.IsProper (fun x : E ↦ ((a * ‖x‖ : ℝ) : EReal)) :=
  TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨(0 : E), EReal.coe_ne_top _⟩⟩

private lemma lsc_coe_mul_norm {E : Type*} [SeminormedAddCommGroup E] (a : ℝ) :
    LowerSemicontinuous (fun x : E ↦ ((a * ‖x‖ : ℝ) : EReal)) :=
  (EReal.continuous_coe_iff.mpr (continuous_const.mul continuous_norm)).lowerSemicontinuous

private lemma convex_epigraph_coe_mul_norm {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {a : ℝ} (ha : 0 ≤ a) :
    Convex ℝ {p : E × ℝ | ((a * ‖p.1‖ : ℝ) : EReal) ≤ p.2} := by
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ s t hs ht _
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul, EReal.coe_le_coe_iff] at hx₁ hx₂ ⊢
  calc
    a * ‖s • x₁ + t • x₂‖ ≤ a * (‖s • x₁‖ + ‖t • x₂‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) ha
    _ = s * (a * ‖x₁‖) + t * (a * ‖x₂‖) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hs, Real.norm_of_nonneg ht]; ring
    _ ≤ s * r₁ + t * r₂ :=
      add_le_add (mul_le_mul_of_nonneg_left hx₁ hs) (mul_le_mul_of_nonneg_left hx₂ ht)

private lemma tendsto_cocompact_nhds_top_half_norm_sq_add_mul_norm {d : ℕ} (c : LocalSpace d)
    {a : ℝ} (ha : 0 ≤ a) :
    Filter.Tendsto
      (fun x : LocalSpace d ↦
        (((1 / 2 : ℝ) * ‖x - c‖ ^ 2 : ℝ) : EReal) + ((a * ‖x‖ : ℝ) : EReal))
      (Filter.cocompact (LocalSpace d)) (nhds (⊤ : EReal)) := by
  rw [Filter.tendsto_def]
  intro s hs
  obtain ⟨M, hM⟩ := EReal.mem_nhds_top_iff.mp hs
  let R : ℝ := ‖c‖ + Real.sqrt (2 * max M 0 + 2)
  refine Filter.mem_cocompact.mpr ⟨Metric.closedBall (0 : LocalSpace d) R,
    isCompact_closedBall 0 R, fun x hx ↦ hM ?_⟩
  have hR_lt : R < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hdiff : Real.sqrt (2 * max M 0 + 2) < ‖x - c‖ := by
    have htri : ‖x‖ ≤ ‖x - c‖ + ‖c‖ := by
      simpa [sub_add_cancel] using norm_add_le (x - c) c
    dsimp only [R] at hR_lt; linarith
  have hsq : 2 * max M 0 + 2 < ‖x - c‖ ^ 2 := by
    have hsqrt_sq : Real.sqrt (2 * max M 0 + 2) ^ 2 = 2 * max M 0 + 2 :=
      Real.sq_sqrt (by positivity)
    rw [← hsqrt_sq]
    exact pow_lt_pow_left₀ hdiff (Real.sqrt_nonneg _) two_ne_zero
  have hval : M < (1 / 2 : ℝ) * ‖x - c‖ ^ 2 + a * ‖x‖ := by
    have ha_nn : 0 ≤ a * ‖x‖ := mul_nonneg ha (norm_nonneg _)
    linarith [le_max_left M 0]
  dsimp only
  rw [Set.mem_Ioi, ← EReal.coe_add]
  exact EReal.coe_lt_coe_iff.mpr hval

/-! ### Shifted Non-Zero Witness Objectives on $\mathbb{R}^1$ -/

/-- Local smooth costs $f_0(x) = \frac{1}{2}\|x - 2 e_1\|^2$ and
$f_1(x) = \frac{1}{2}\|x - 6 e_1\|^2$ on $\mathbb{R}^1$. -/
noncomputable def witnessSmooth (i : Fin 2) (x : LocalSpace 1) : ℝ :=
  if i = 0 then (1 / 2 : ℝ) * ‖x - (2 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2
  else (1 / 2 : ℝ) * ‖x - (6 : ℝ) • WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 : ℝ))‖ ^ 2

/-- Distinct nonsmooth regularizers $h_0(x) = \|x\|$ and $h_1(x) = 2\|x\|$ on $\mathbb{R}^1$. -/
noncomputable def witnessNonIdReg (i : Fin 2) (x : LocalSpace 1) : EReal :=
  if i = 0 then (((1 : ℝ) * ‖x‖ : ℝ) : EReal) else (((2 : ℝ) * ‖x‖ : ℝ) : EReal)

/-- Identical nonsmooth regularizer $h_i(x) = \|x\|$ on $\mathbb{R}^1$. -/
noncomputable def witnessIdReg (_ : Fin 2) (x : LocalSpace 1) : EReal :=
  (((1 : ℝ) * ‖x‖ : ℝ) : EReal)

private lemma witnessSmooth_eq (i : Fin 2) :
    witnessSmooth i = fun x ↦ (1 / 2 : ℝ) * ‖x - wCenter i‖ ^ 2 := by
  ext x; fin_cases i <;> rfl

private lemma witnessSmooth_apply (i : Fin 2) (x : LocalSpace 1) :
    witnessSmooth i x = (1 / 2 : ℝ) * (x 0 - (if i = 0 then (2 : ℝ) else 6)) ^ 2 := by
  fin_cases i <;> simp [witnessSmooth, localSpace1_norm_sq]

private lemma witnessSmooth_grad (i : Fin 2) (x : LocalSpace 1) :
    gradient (witnessSmooth i) x = x - wCenter i := by
  rw [witnessSmooth_eq i]; exact (hasGradientAt_half_norm_sub_sq _ x).gradient

private lemma asmProb_witness {h : Fin 2 → LocalSpace 1 → EReal}
    (hprop : ∀ i, TauCeti.IsProper (h i)) (hlsc : ∀ i, LowerSemicontinuous (h i))
    (hconv : ∀ i, Convex ℝ {p : LocalSpace 1 × ℝ | h i p.1 ≤ p.2})
    (hnn : ∀ i x, (0 : EReal) ≤ h i x)
    (hzero : consensusObj witnessSmooth h (0 : LocalSpace 1) ≠ ⊤) :
    AsmProb witnessSmooth h (fun _ ↦ 1) := by
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun _ ↦ one_pos, fun i x y ↦ ?_, hprop, hlsc, hconv,
    fun i ↦ ⟨0, fun x ↦ add_nonneg (EReal.coe_nonneg.mpr (by
      rw [witnessSmooth_eq i]; positivity)) (hnn i x)⟩, ?_⟩
  · rw [witnessSmooth_eq i]; exact convexOn_half_norm_sub_sq _
  · rw [witnessSmooth_eq i]
    exact fun x ↦ (hasGradientAt_half_norm_sub_sq _ x).differentiableAt
  · simp_rw [witnessSmooth_grad, one_mul]
    rw [show x - wCenter i - (y - wCenter i) = x - y by abel]
  · let Φ : LocalSpace 1 → EReal := consensusObj witnessSmooth h
    have hcont_f : Continuous (fun z : LocalSpace 1 ↦ ∑ j : Fin 2, witnessSmooth j z) := by
      simp_rw [Fin.sum_univ_two, witnessSmooth_eq]
      exact (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).add
        (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))
    have hlsc_Φ : LowerSemicontinuous Φ := by
      have hΦ_eq : Φ = fun z ↦ (∑ j : Fin 2, witnessSmooth j z : EReal) +
          (h 0 z + h 1 z) := funext fun z ↦ by
        simp only [Φ, consensusObj_def, netObj_eq_sum, Fin.sum_univ_two, consensusVec_apply]
        ac_rfl
      rw [hΦ_eq]
      have hlsc_h : LowerSemicontinuous (fun z ↦ h 0 z + h 1 z) :=
        (hlsc 0).add' (hlsc 1) fun z ↦ EReal.continuousAt_add
          (Or.inr ((hprop 1).ne_bot z)) (Or.inl ((hprop 0).ne_bot z))
      exact (EReal.continuous_coe_iff.mpr hcont_f).lowerSemicontinuous.add' hlsc_h fun z ↦
        EReal.continuousAt_add (Or.inr (EReal.add_ne_bot_iff.mpr
          ⟨(hprop 0).ne_bot z, (hprop 1).ne_bot z⟩)) (Or.inl (EReal.coe_ne_bot _))
    let c₀ : EReal := Φ 0
    let S : Set (LocalSpace 1) := {z | Φ z ≤ c₀}
    have hS_ne : S.Nonempty := ⟨0, show Φ 0 ≤ c₀ from le_rfl⟩
    have hS_closed : IsClosed S := (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc_Φ) c₀
    have hc₀_bot : c₀ ≠ ⊥ := by
      have h0 : (0 : EReal) ≤ Φ 0 := by
        simp only [Φ, consensusObj_def, netObj_eq_sum, Fin.sum_univ_two, consensusVec_apply]
        refine add_nonneg
          (add_nonneg (EReal.coe_nonneg.mpr (by rw [witnessSmooth_eq 0]; positivity)) (hnn 0 0))
          (add_nonneg (EReal.coe_nonneg.mpr (by rw [witnessSmooth_eq 1]; positivity)) (hnn 1 0))
      exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot 0) h0
    let B : ℝ := c₀.toReal
    have hB_eq : (B : EReal) = c₀ := EReal.coe_toReal hzero hc₀_bot
    let R : ℝ := 2 + Real.sqrt (2 * max B 0 + 1)
    have hrad_nn : 0 ≤ 2 * max B 0 + 1 := by linarith [le_max_right B 0]
    have hS_sub : S ⊆ Metric.closedBall 0 R := fun z hz ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hlt; push Not at hlt
      have htri : ‖z‖ ≤ ‖z - (2 : ℝ) • wE0‖ + ‖(2 : ℝ) • wE0‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - (2 : ℝ) • wE0) ((2 : ℝ) • wE0)
      have hnorm_c0 : ‖(2 : ℝ) • wE0‖ = 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_wE0, mul_one]
      have hdiff : Real.sqrt (2 * max B 0 + 1) < ‖z - (2 : ℝ) • wE0‖ := by
        dsimp only [R] at hlt; linarith
      have hgt : 2 * max B 0 + 1 < ‖z - (2 : ℝ) • wE0‖ ^ 2 := by
        have hsq := pow_lt_pow_left₀ hdiff (Real.sqrt_nonneg _) two_ne_zero
        rwa [Real.sq_sqrt hrad_nn] at hsq
      have hΦ_ge : (((1 / 2 : ℝ) * ‖z - (2 : ℝ) • wE0‖ ^ 2 : ℝ) : EReal) ≤ Φ z := by
        simp only [Φ, consensusObj_def, netObj_eq_sum, Fin.sum_univ_two, consensusVec_apply]
        have h0 : (((1 / 2 : ℝ) * ‖z - (2 : ℝ) • wE0‖ ^ 2 : ℝ) : EReal) ≤
            (witnessSmooth 0 z : EReal) + h 0 z := by
          simpa [witnessSmooth] using le_add_of_nonneg_right (hnn 0 z)
        have h1 : (0 : EReal) ≤ (witnessSmooth 1 z : EReal) + h 1 z :=
          add_nonneg (EReal.coe_nonneg.mpr (by rw [witnessSmooth_eq 1]; positivity)) (hnn 1 z)
        exact le_add_of_le_of_nonneg h0 h1
      have hreal := EReal.coe_le_coe_iff.mp (hΦ_ge.trans (hz.trans hB_eq.symm.le))
      linarith [le_max_left B 0]
    have hS_comp : IsCompact S := (isCompact_closedBall 0 R).of_isClosed_subset hS_closed hS_sub
    have h0_mem : (0 : LocalSpace 1) ∈ S := show Φ 0 ≤ c₀ from le_rfl
    obtain ⟨zOpt, _, hzOpt⟩ := (hlsc_Φ.lowerSemicontinuousOn S).exists_isMinOn hS_ne hS_comp
    refine ⟨zOpt, ne_top_of_le_ne_top hzero (hzOpt h0_mem |>.trans_eq rfl), fun y _ ↦ ?_⟩
    by_cases hy : y ∈ S
    · exact hzOpt hy
    · exact (hzOpt h0_mem).trans (lt_of_not_ge (show ¬ Φ y ≤ c₀ from hy)).le

private lemma consensusObj_witness_zero {h : Fin 2 → LocalSpace 1 → EReal}
    (hh0 : ∀ i, h i 0 = 0) :
    consensusObj witnessSmooth h (0 : LocalSpace 1) = ((20 : ℝ) : EReal) := by
  rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
  simp only [consensusVec_apply, witnessSmooth_apply, PiLp.zero_apply, zero_sub, hh0, add_zero,
    Fin.isValue, ↓reduceIte, one_ne_zero]
  rw [← EReal.coe_add]
  congr 1; norm_num

private lemma asmProb_witnessSmooth_zeroReg :
    AsmProb witnessSmooth (fun _ _ ↦ 0) (fun _ ↦ 1) :=
  asmProb_witness
    (fun _ ↦ TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩)
    (fun _ ↦ lowerSemicontinuous_const)
    (fun _ ⟨_, r₁⟩ h1 ⟨_, r₂⟩ h2 a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
        EReal.coe_nonneg] at h1 h2 ⊢
      exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2))
    (fun _ _ ↦ le_rfl)
    (by rw [consensusObj_witness_zero (fun _ ↦ rfl)]; exact EReal.coe_ne_top _)

private lemma asmProb_witnessSmooth_nonIdReg :
    AsmProb witnessSmooth witnessNonIdReg (fun _ ↦ 1) :=
  asmProb_witness
    (fun i ↦ by fin_cases i <;> [exact isProper_coe_mul_norm 1; exact isProper_coe_mul_norm 2])
    (fun i ↦ by fin_cases i <;> [exact lsc_coe_mul_norm 1; exact lsc_coe_mul_norm 2])
    (fun i ↦ by
      fin_cases i <;>
        [exact convex_epigraph_coe_mul_norm zero_le_one;
         exact convex_epigraph_coe_mul_norm (by norm_num)])
    (fun i _ ↦ by
      fin_cases i <;> exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (norm_nonneg _)))
    (by
      rw [consensusObj_witness_zero (fun i ↦ by fin_cases i <;> simp [witnessNonIdReg])]
      exact EReal.coe_ne_top _)

private lemma asmProb_witnessSmooth_idReg :
    AsmProb witnessSmooth witnessIdReg (fun _ ↦ 1) :=
  asmProb_witness
    (fun _ ↦ isProper_coe_mul_norm 1)
    (fun _ ↦ lsc_coe_mul_norm 1)
    (fun _ ↦ convex_epigraph_coe_mul_norm zero_le_one)
    (fun _ _ ↦ EReal.coe_nonneg.mpr (mul_nonneg zero_le_one (norm_nonneg _)))
    (by
      rw [consensusObj_witness_zero (fun _ ↦ by simp [witnessIdReg])]
      exact EReal.coe_ne_top _)

/-- Boundedness of the optimal consensus solution set (`hbd_opt`) for `witnessSmooth` with zero
regularization (`Lemma 3` and `Theorem 6`, Part 1). -/
theorem witness_bounded_opt_zeroReg :
    Bornology.IsBounded
      {z : LocalSpace 1 | IsMinOn (consensusObj witnessSmooth (fun _ _ ↦ 0)) Set.univ z} := by
  refine (Metric.isBounded_closedBall (x := (0 : LocalSpace 1)) (r := 9)).subset fun z hz ↦ ?_
  have hle : consensusObj witnessSmooth (fun _ _ ↦ 0) z ≤
      consensusObj witnessSmooth (fun _ _ ↦ 0) 0 := hz (Set.mem_univ 0)
  rw [consensusObj_witness_zero (fun _ ↦ rfl), consensusObj_def, netObj_eq_sum,
    Fin.sum_univ_two] at hle
  simp only [consensusVec_apply, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  have hw0 : (1 / 2 : ℝ) * ‖z - (2 : ℝ) • wE0‖ ^ 2 ≤ 20 := by
    have h1 : 0 ≤ witnessSmooth 1 z := by rw [witnessSmooth_eq 1]; positivity
    have h0 : witnessSmooth 0 z = (1 / 2 : ℝ) * ‖z - (2 : ℝ) • wE0‖ ^ 2 := rfl
    linarith
  have hdiff : ‖z - (2 : ℝ) • wE0‖ ≤ 7 := by nlinarith [norm_nonneg (z - (2 : ℝ) • wE0)]
  have hnorm_c : ‖(2 : ℝ) • wE0‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_wE0, mul_one]
  have htri : ‖z‖ ≤ ‖z - (2 : ℝ) • wE0‖ + ‖(2 : ℝ) • wE0‖ := by
    simpa [sub_add_cancel] using norm_add_le (z - (2 : ℝ) • wE0) ((2 : ℝ) • wE0)
  rw [Metric.mem_closedBall, dist_zero_right]; linarith

/-! ### Non-Zero & Heterogeneous Solution Certificates -/

private lemma zOpt_ne_zero_of_bound {h : Fin 2 → LocalSpace 1 → EReal} {a : Fin 2 → ℝ}
    (ha_sum : a 0 + a 1 ≤ 3) (hh : ∀ i x, h i x = ((a i * ‖x‖ : ℝ) : EReal))
    {zOpt : LocalSpace 1} (hzOpt : IsMinOn (consensusObj witnessSmooth h) Set.univ zOpt) :
    zOpt ≠ 0 := by
  intro hz0; subst hz0
  have hle : consensusObj witnessSmooth h 0 ≤
      consensusObj witnessSmooth h ((2 : ℝ) • wE0) := hzOpt (Set.mem_univ ((2 : ℝ) • wE0))
  have hh0 : ∀ i, h i 0 = 0 := fun i ↦ by simp [hh i 0]
  rw [consensusObj_witness_zero hh0] at hle
  have hval : consensusObj witnessSmooth h ((2 : ℝ) • wE0) =
      ((8 + 2 * (a 0 + a 1) : ℝ) : EReal) := by
    rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
    simp only [consensusVec_apply, witnessSmooth_apply, hh, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), norm_wE0, mul_one, PiLp.smul_apply,
      smul_eq_mul, Fin.isValue, ↓reduceIte, one_ne_zero]
    rw [← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add]
    congr 1; ring
  rw [hval, EReal.coe_le_coe_iff] at hle; linarith

private lemma witnessNonIdReg_coeff (i : Fin 2) (x : LocalSpace 1) :
    witnessNonIdReg i x = (((if i = 0 then (1 : ℝ) else 2) * ‖x‖ : ℝ) : EReal) := by
  fin_cases i <;> rfl

private lemma witnessIdReg_coeff (i : Fin 2) (x : LocalSpace 1) :
    witnessIdReg i x = (((1 : ℝ) * ‖x‖ : ℝ) : EReal) := rfl

private lemma zeroReg_coeff (_ : Fin 2) (x : LocalSpace 1) :
    (0 : EReal) = (((0 : ℝ) * ‖x‖ : ℝ) : EReal) := by simp

private lemma proxDgdOp_witness_nondegenerate {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsAveragingMatrix twoNodeGraph W) {α : ℝ} (hα : 0 < α)
    {h : Fin 2 → LocalSpace 1 → EReal} {a : Fin 2 → ℝ}
    (ha0 : 0 ≤ a 0) (ha1 : 0 ≤ a 1) (ha_sum : a 0 + a 1 ≤ 3)
    (hh : ∀ i x, h i x = ((a i * ‖x‖ : ℝ) : EReal))
    (hp : AsmProb witnessSmooth h (fun _ ↦ 1))
    {xStar : NetState 2 1} (hxStar : proxDgdOp W α witnessSmooth h xStar = xStar) :
    xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      ∀ i, 0 < ‖xStar i - avgNode xStar‖ := by
  have hmin : IsMinOn (penalizedObj W α witnessSmooth h) Set.univ xStar :=
    (proxDgdOp_eq_self_iff_isMinOn hW hα hp xStar).mp hxStar
  have hpen_eq : ∀ x : NetState 2 1, penalizedObj W α witnessSmooth h x =
      ((penalizedSmooth W α witnessSmooth x + (a 0 * ‖x 0‖ + a 1 * ‖x 1‖) : ℝ) : EReal) :=
    fun x ↦ by
      rw [penalizedObj_def, TauCeti.erealCompositeObj_def, netReg_def, Fin.sum_univ_two,
        hh 0 _, hh 1 _, ← EReal.coe_add, ← EReal.coe_add]
  have hsum_ge : 4 ≤ xStar 0 0 + xStar 1 0 := by
    let y : NetState 2 1 := xStar + consensusVec 2 wE0
    have hle : penalizedObj W α witnessSmooth h xStar ≤ penalizedObj W α witnessSmooth h y :=
      hmin (Set.mem_univ y)
    rw [hpen_eq xStar, hpen_eq y, EReal.coe_le_coe_iff] at hle
    have hy_mix : y - mixOp W y = xStar - mixOp W xStar := by
      dsimp only [y]; rw [map_add, mixOp_consensusVec hW.row_sum wE0]; abel
    have horth : ⟪consensusVec 2 wE0, xStar - mixOp W xStar⟫_ℝ = 0 := by
      rw [inner_sub_right, ← mixOp_symm_inner hW.isSymm, mixOp_consensusVec hW.row_sum wE0,
        sub_self]
    have hquad_eq : ⟪y, y - mixOp W y⟫_ℝ = ⟪xStar, xStar - mixOp W xStar⟫_ℝ := by
      rw [hy_mix]; dsimp only [y]; rw [inner_add_left, horth, add_zero]
    have hnorm0 : ‖y 0‖ ≤ ‖xStar 0‖ + 1 := by
      simpa [y, consensusVec_apply, norm_wE0] using norm_add_le (xStar 0) wE0
    have hnorm1 : ‖y 1‖ ≤ ‖xStar 1‖ + 1 := by
      simpa [y, consensusVec_apply, norm_wE0] using norm_add_le (xStar 1) wE0
    have hw0 : witnessSmooth 0 (y 0) - witnessSmooth 0 (xStar 0) = xStar 0 0 - 3 / 2 := by
      rw [witnessSmooth_apply, witnessSmooth_apply]
      have hy00 : y 0 0 = xStar 0 0 + 1 := by simp [y]
      rw [hy00]; simp only [Fin.isValue, ↓reduceIte]; ring
    have hw1 : witnessSmooth 1 (y 1) - witnessSmooth 1 (xStar 1) = xStar 1 0 - 11 / 2 := by
      rw [witnessSmooth_apply, witnessSmooth_apply]
      have hy10 : y 1 0 = xStar 1 0 + 1 := by simp [y]
      rw [hy10]; simp only [Fin.isValue, one_ne_zero, ↓reduceIte]; ring
    simp only [penalizedSmooth_def, netCost_def, Fin.sum_univ_two, hquad_eq] at hle
    nlinarith
  have havg_ne : avgNode xStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun u : LocalSpace 1 ↦ u 0) h0
    simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      PiLp.zero_apply] at h00
    linarith
  have hdiff_ne : xStar 0 ≠ xStar 1 := fun heq ↦ by
    let t : ℝ := 1 / (2 + 4 / α)
    have ht_pos : 0 < t := by positivity
    let dVec : NetState 2 1 := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-t) • wE0 else t • wE0
    let y : NetState 2 1 := xStar + dVec
    have hle : penalizedObj W α witnessSmooth h xStar ≤ penalizedObj W α witnessSmooth h y :=
      hmin (Set.mem_univ y)
    rw [hpen_eq xStar, hpen_eq y, EReal.coe_le_coe_iff] at hle
    have hx_cons : xStar = consensusVec 2 (xStar 0) := PiLp.ext fun i ↦ by
      fin_cases i <;> [rfl; exact heq.symm]
    have hx_quad : ⟪xStar, xStar - mixOp W xStar⟫_ℝ = 0 := by
      rw [hx_cons, mixOp_consensusVec hW.row_sum, sub_self, inner_zero_right]
    have hy_quad : ⟪y, y - mixOp W y⟫_ℝ ≤ 4 * t ^ 2 := by
      have hy_sub : y - mixOp W y = dVec - mixOp W dVec := by
        dsimp only [y]; rw [map_add, add_sub_add_comm]
        conv_lhs => arg 1; rw [hx_cons, mixOp_consensusVec hW.row_sum, sub_self]
        rw [zero_add]
      have horth : ⟪xStar, dVec - mixOp W dVec⟫_ℝ = 0 := by
        rw [inner_sub_right, ← mixOp_symm_inner hW.isSymm, hx_cons,
          mixOp_consensusVec hW.row_sum, sub_self]
      rw [hy_sub, show y = xStar + dVec from rfl, inner_add_left, horth, zero_add,
        inner_sub_mixOp_eq hW dVec, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
      have hd01 : ‖dVec 0 - dVec 1‖ ^ 2 = 4 * t ^ 2 := by
        have heq_d : dVec 0 - dVec 1 = (-2 * t) • wE0 := by
          change (if (0 : Fin 2) = 0 then (-t) • wE0 else t • wE0) -
            (if (1 : Fin 2) = 0 then (-t) • wE0 else t • wE0) = (-2 * t) • wE0
          simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
          rw [← sub_smul]; congr 1; ring
        rw [heq_d, norm_smul, Real.norm_eq_abs, norm_wE0, mul_one, sq_abs]; ring
      have hd10 : ‖dVec 1 - dVec 0‖ ^ 2 = 4 * t ^ 2 := by rw [norm_sub_rev]; exact hd01
      rw [hd01, hd10]; nlinarith [hW.le_one 0 1, hW.le_one 1 0]
    have hnorm0 : ‖y 0‖ ≤ ‖xStar 0‖ + t := by
      have h1 : ‖dVec 0‖ = t := by
        simp [dVec, norm_neg, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_wE0]
      simpa [y, h1] using norm_add_le (xStar 0) (dVec 0)
    have hnorm1 : ‖y 1‖ ≤ ‖xStar 1‖ + t := by
      have h1 : ‖dVec 1‖ = t := by
        simp [dVec, norm_smul, Real.norm_of_nonneg ht_pos.le, norm_wE0]
      simpa [y, h1] using norm_add_le (xStar 1) (dVec 1)
    have hw_diff : (witnessSmooth 0 (y 0) + witnessSmooth 1 (y 1)) -
        (witnessSmooth 0 (xStar 0) + witnessSmooth 1 (xStar 1)) = -4 * t + t ^ 2 := by
      rw [witnessSmooth_apply, witnessSmooth_apply, witnessSmooth_apply, witnessSmooth_apply]
      have hy00 : y 0 0 = xStar 0 0 - t := by simp [y, dVec]; ring
      have hy10 : y 1 0 = xStar 0 0 + t := by simp [y, dVec, heq]
      rw [hy00, hy10, ← heq]; simp only [Fin.isValue, ↓reduceIte, one_ne_zero]; ring
    simp only [penalizedSmooth_def, netCost_def, Fin.sum_univ_two, hx_quad, mul_zero,
      add_zero] at hle
    have hpen_le : (1 / (2 * α)) * ⟪y, y - mixOp W y⟫_ℝ ≤ (2 / α) * t ^ 2 :=
      (mul_le_mul_of_nonneg_left hy_quad (by positivity)).trans_eq (by ring)
    have hcomb : 0 ≤ -t + (1 + 2 / α) * t ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hnorm0 ha0, mul_le_mul_of_nonneg_left hnorm1 ha1,
        mul_le_mul_of_nonneg_right ha_sum ht_pos.le]
    have hfac : (1 + 2 / α) * t = 1 / 2 := by dsimp [t]; field_simp; ring
    have hneg : -t + (1 + 2 / α) * t ^ 2 = -(1 / 2) * t := by
      rw [sq, ← mul_assoc, hfac]; ring
    linarith
  have hx_ne : xStar ≠ 0 := fun h0 ↦ havg_ne (by simp [h0, avgNode_def])
  have hproj_ne : consensusProj xStar ≠ 0 := fun h0 ↦
    havg_ne (by simpa [consensusProj_apply] using congrArg (fun u : NetState 2 1 ↦ u 0) h0)
  have hgap_pos : ∀ i : Fin 2, 0 < ‖xStar i - avgNode xStar‖ := fun i ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hi ↦ hdiff_ne ?_)
    refine PiLp.ext fun j ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; have hij := congrArg (fun u : LocalSpace 1 ↦ u j) hi
      simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul] at hij
      linarith
    · have hi1 : i = 1 := by omega
      subst hi1; have hij := congrArg (fun u : LocalSpace 1 ↦ u j) hi
      simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul] at hij
      linarith
  exact ⟨hx_ne, hdiff_ne, havg_ne, hproj_ne, hgap_pos⟩

private lemma proxDgd_nonId_nondeg {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsAveragingMatrix twoNodeGraph W) {α : ℝ} (hα : 0 < α) {xStar : NetState 2 1}
    (hx : proxDgdOp W α witnessSmooth witnessNonIdReg xStar = xStar) :
    xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      ∀ i, 0 < ‖xStar i - avgNode xStar‖ :=
  proxDgdOp_witness_nondegenerate hW hα (a := fun i ↦ if i = 0 then 1 else 2)
    (by norm_num) (by norm_num) (by norm_num) witnessNonIdReg_coeff
    asmProb_witnessSmooth_nonIdReg hx

private lemma proxDgd_id_nondeg {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsAveragingMatrix twoNodeGraph W) {α : ℝ} (hα : 0 < α) {xStar : NetState 2 1}
    (hx : proxDgdOp W α witnessSmooth witnessIdReg xStar = xStar) :
    xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      ∀ i, 0 < ‖xStar i - avgNode xStar‖ :=
  proxDgdOp_witness_nondegenerate hW hα (a := fun _ ↦ 1) (by norm_num) (by norm_num)
    (by norm_num) witnessIdReg_coeff asmProb_witnessSmooth_idReg hx

private lemma proxDgd_zero_nondeg {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsAveragingMatrix twoNodeGraph W) {α : ℝ} (hα : 0 < α) {xStar : NetState 2 1}
    (hx : proxDgdOp W α witnessSmooth (fun _ _ ↦ 0) xStar = xStar) :
    xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      ∀ i, 0 < ‖xStar i - avgNode xStar‖ :=
  proxDgdOp_witness_nondegenerate hW hα (a := fun _ ↦ 0) le_rfl le_rfl (by norm_num)
    zeroReg_coeff asmProb_witnessSmooth_zeroReg hx

private lemma dgdAtcOp_witness_nondegenerate {W : Matrix (Fin 2) (Fin 2) ℝ}
    (hW : IsAveragingMatrix twoNodeGraph W) (hPD : W.PosDef) {α : ℝ} (hα : 0 < α)
    {xStar : NetState 2 1} (hxStar : dgdAtcOp W α witnessSmooth xStar = xStar) :
    xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      ∀ i, 0 < ‖xStar i - avgNode xStar‖ := by
  have hgrad := (dgdAtcOp_eq_self_iff_atcSmoothGrad_eq_zero hPD hα.ne' witnessSmooth xStar).mp
    hxStar
  have hWinv_symm : W⁻¹.IsSymm := by rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv, hW.isSymm.eq]
  have hsum : xStar 0 0 + xStar 1 0 = 8 := by
    have hin := congrArg (fun v : NetState 2 1 ↦ ⟪consensusVec 2 wE0, v⟫_ℝ) hgrad
    rw [atcSmoothGrad_def, inner_add_right, real_inner_smul_right, inner_zero_right] at hin
    have hinv_orth : ⟪consensusVec 2 wE0, mixOp W⁻¹ xStar - xStar⟫_ℝ = 0 := by
      rw [inner_sub_right, ← mixOp_symm_inner hWinv_symm, mixOp_inv_consensusVec hW hPD wE0,
        sub_self]
    have hnet : ⟪consensusVec 2 wE0, netGrad witnessSmooth xStar⟫_ℝ =
        (xStar 0 0 - 2) + (xStar 1 0 - 6) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [consensusVec_apply, netGrad_apply, witnessSmooth_grad, PiLp.inner_apply,
        Fin.sum_univ_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, wCenter,
        Fin.isValue, ↓reduceIte, one_ne_zero, RCLike.inner_apply, conj_trivial]
      ring
    rw [hinv_orth, mul_zero, add_zero, hnet] at hin; linarith
  have havg_ne : avgNode xStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun u : LocalSpace 1 ↦ u 0) h0
    simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      PiLp.zero_apply] at h00
    linarith
  have hdiff_ne : xStar 0 ≠ xStar 1 := fun heq ↦ by
    have hx_cons : xStar = consensusVec 2 (xStar 0) := PiLp.ext fun i ↦ by
      fin_cases i <;> [rfl; exact heq.symm]
    have hmix : mixOp W⁻¹ xStar - xStar = 0 := by
      conv_lhs => arg 1; rw [hx_cons, mixOp_inv_consensusVec hW hPD]
      rw [← hx_cons, sub_self]
    rw [atcSmoothGrad_def, hmix, smul_zero, add_zero] at hgrad
    have h0 := congrArg (fun v : NetState 2 1 ↦ v 0 0) hgrad
    have h1 := congrArg (fun v : NetState 2 1 ↦ v 1 0) hgrad
    simp only [netGrad_apply, witnessSmooth_grad, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      wCenter, Fin.isValue, ↓reduceIte, one_ne_zero, PiLp.zero_apply] at h0 h1
    have h0' : (xStar 0) 0 = 2 := by linarith
    have h1' : (xStar 1) 0 = 6 := by linarith
    have heq0 := congrArg (fun u : LocalSpace 1 ↦ u 0) heq
    linarith
  have hx_ne : xStar ≠ 0 := fun h0 ↦ havg_ne (by simp [h0, avgNode_def])
  have hproj_ne : consensusProj xStar ≠ 0 := fun h0 ↦
    havg_ne (by simpa [consensusProj_apply] using congrArg (fun u : NetState 2 1 ↦ u 0) h0)
  have hgap_pos : ∀ i : Fin 2, 0 < ‖xStar i - avgNode xStar‖ := fun i ↦ by
    refine norm_pos_iff.mpr (sub_ne_zero.mpr fun hi ↦ hdiff_ne ?_)
    refine PiLp.ext fun j ↦ ?_
    by_cases hi0 : i = 0
    · subst hi0; have hij := congrArg (fun u : LocalSpace 1 ↦ u j) hi
      simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul] at hij
      linarith
    · have hi1 : i = 1 := by omega
      subst hi1; have hij := congrArg (fun u : LocalSpace 1 ↦ u j) hi
      simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply,
        smul_eq_mul] at hij
      linarith
  exact ⟨hx_ne, hdiff_ne, havg_ne, hproj_ne, hgap_pos⟩

/-! ### Finite Delay Epochs on `(twoNodeGraph, altActiveSet, delayedThenCyclicTimestamp)` -/

/-- For every $m \ge 1$, the $m$-th delay epoch on
`(twoNodeGraph, altActiveSet, delayedThenCyclicTimestamp)` is finite
(`delayEpoch ... m = (k_m : ℕ∞)`) and satisfies `m ≤ k_m ≤ 2 * m + 1`. -/
theorem witness_delayEpoch_finite {m : ℕ} (hm : 1 ≤ m) :
    ∃ k_m : ℕ, m ≤ k_m ∧ k_m ≤ 2 * m + 1 ∧
      delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp m = (k_m : ℕ∞) := by
  have hlt : delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp m < ⊤ := by
    rw [delayEpoch_def]
    exact Optimization.asyncEpoch_lt_top_of_isTotallyAsynchronous
      asmPartialAsync_alt.to_asmTotalAsync.isTotallyAsynchronous m
  obtain ⟨k_m, hkm⟩ := WithTop.ne_top_iff_exists.mp hlt.ne
  have hge : m ≤ k_m := Nat.cast_le.mp
    ((le_delayEpoch_of_causal asmPartialAsync_alt.to_asmTotalAsync.isCausalSchedule m).trans_eq
      hkm.symm)
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hbest := bestCase_delayEpoch_le asmPartialAsync_alt (fun r _ i ↦ cyclic_alt r i)
    (fun i j ℓ hℓ _ _ ↦ zeroDelay_alt i j ℓ hℓ) m'
  rw [← hkm] at hbest
  have hle : k_m ≤ 2 * (m' + 1) + 1 := by
    have hnat := Nat.cast_le.mp hbest
    omega
  exact ⟨k_m, hge, hle, hkm.symm⟩

/-! ### Appendix A Rank-Deficient Least-Squares and Non-Strongly-Convex Theorem 2 Witness -/

/-- Row dimensions `(1, 1)` for the $K_2$ rank-deficient least-squares witness over $\mathbb{R}^2$.
-/
def witnessLeastSquaresM : Fin 2 → ℕ := fun _ ↦ 1

/-- Rank-deficient measurement matrices $A_0 = A_1 = [1\; 0]$ on $\mathbb{R}^2$. -/
noncomputable def witnessLeastSquaresA :
    ∀ i : Fin 2, Matrix (Fin (witnessLeastSquaresM i)) (Fin 2) ℝ :=
  fun _ ↦ Matrix.of ![![1, 0]]

/-- Target vectors $b_0 = (2)$ and $b_1 = (6)$ in $\mathbb{R}^1$. -/
noncomputable def witnessLeastSquaresB :
    ∀ i : Fin 2, LocalSpace (witnessLeastSquaresM i) :=
  fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (2 : ℝ) else 6)

private noncomputable abbrev lsE0 : LocalSpace 2 :=
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 0 then (1 : ℝ) else 0)

private lemma lsSmooth_apply (i : Fin 2) (x : LocalSpace 2) :
    leastSquaresSmooth witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB i x =
      (x 0 - (if i = 0 then (2 : ℝ) else 6)) ^ 2 := by
  rw [leastSquaresSmooth_def, PiLp.norm_sq_eq_of_L2]
  dsimp only [witnessLeastSquaresM, witnessLeastSquaresA, witnessLeastSquaresB]
  erw [Fin.sum_univ_one]
  rw [Real.norm_eq_abs, sq_abs]
  change ((Matrix.of ![![(1 : ℝ), 0]]).mulVec x.ofLp 0 - (if i = 0 then (2 : ℝ) else 6)) ^ 2 = _
  have hmul : (Matrix.of ![![(1 : ℝ), 0]]).mulVec x.ofLp 0 = x 0 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [hmul]

private lemma inner_lsE0 (x : LocalSpace 2) : ⟪lsE0, x⟫_ℝ = x 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp

private lemma hasGradientAt_lsSmooth (i : Fin 2) (x : LocalSpace 2) :
    HasGradientAt
      (leastSquaresSmooth witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB i)
      ((2 * (x 0 - (if i = 0 then (2 : ℝ) else 6))) • lsE0) x := by
  let c : ℝ := if i = 0 then (2 : ℝ) else 6
  have hlin : HasFDerivAt (fun z : LocalSpace 2 ↦ ⟪lsE0, z⟫_ℝ - c) (innerSL ℝ lsE0) x :=
    (innerSL ℝ lsE0).hasFDerivAt.sub_const c
  have hpow : HasFDerivAt
      (leastSquaresSmooth witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB i)
      ((2 • (⟪lsE0, x⟫_ℝ - c) ^ (2 - 1)) • innerSL ℝ lsE0) x :=
    (hlin.pow 2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ by
      dsimp only; rw [lsSmooth_apply, inner_lsE0])
  refine hasGradientAt_iff_hasFDerivAt_innerSL.mpr (hpow.congr_fderiv ?_)
  ext v
  simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, nsmul_eq_mul,
    Nat.cast_ofNat, inner_lsE0]
  ring

private lemma asmProb_witnessLeastSquares :
    AsmProb (leastSquaresSmooth witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB)
      (fun _ _ ↦ 0) (fun _ ↦ 2) := by
  let f := leastSquaresSmooth witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB
  have hgrad : ∀ i x, gradient (f i) x = (2 * (x 0 - (if i = 0 then (2 : ℝ) else 6))) • lsE0 :=
    fun i x ↦ (hasGradientAt_lsSmooth i x).gradient
  refine ⟨fun i ↦ ?_, fun i x ↦ (hasGradientAt_lsSmooth i x).differentiableAt,
    fun _ ↦ by norm_num, fun i x y ↦ ?_,
    fun _ ↦ TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩,
    fun _ ↦ lowerSemicontinuous_const,
    fun _ ⟨_, r₁⟩ h1 ⟨_, r₂⟩ h2 a b ha hb _ ↦ by
      simp only [Set.mem_ofPred_eq, Prod.smul_snd, Prod.snd_add, smul_eq_mul,
        EReal.coe_nonneg] at h1 h2 ⊢
      exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2),
    fun i ↦ ⟨0, fun x ↦ EReal.coe_nonneg.mpr (by rw [lsSmooth_apply]; positivity)⟩,
    ⟨(4 : ℝ) • lsE0, ?_, ?_⟩⟩
  · refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
      fun z _ ↦ hasGradientAt_lsSmooth i z).mpr fun x _ y _ ↦ ?_
    rw [← sub_smul, real_inner_smul_left, inner_lsE0]
    simp only [PiLp.sub_apply]; nlinarith [sq_nonneg (y 0 - x 0)]
  · rw [hgrad i x, hgrad i y, ← sub_smul, norm_smul, Real.norm_eq_abs,
      show ‖lsE0‖ = 1 by rw [← Real.sqrt_sq (norm_nonneg lsE0), PiLp.norm_sq_eq_of_L2]; simp,
      mul_one]
    have hsub : |2 * (x 0 - (if i = 0 then (2 : ℝ) else 6)) -
        2 * (y 0 - (if i = 0 then (2 : ℝ) else 6))| = 2 * |(x - y) 0| := by
      rw [show 2 * (x 0 - (if i = 0 then (2 : ℝ) else 6)) -
          2 * (y 0 - (if i = 0 then (2 : ℝ) else 6)) = 2 * ((x - y) 0) by
        simp only [PiLp.sub_apply]; ring, abs_mul, abs_of_pos zero_lt_two]
    rw [hsub]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le (x - y) 0) zero_le_two
  · rw [consensusObj_def, netObj_eq_sum, Fin.sum_univ_two]
    simp only [consensusVec_apply, add_zero, ← EReal.coe_add]
    exact EReal.coe_ne_top _
  · intro z _
    change consensusObj f (fun _ _ ↦ 0) ((4 : ℝ) • lsE0) ≤ consensusObj f (fun _ _ ↦ 0) z
    rw [consensusObj_def, consensusObj_def, netObj_eq_sum, netObj_eq_sum, Fin.sum_univ_two,
      Fin.sum_univ_two]
    simp only [f, consensusVec_apply, add_zero, lsSmooth_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.isValue, ↓reduceIte, one_ne_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    nlinarith [sq_nonneg (z 0 - 4)]

/-- Appendix A (`append:qpoptsolexist`) and Theorem 2 Part 1 (`thm:partial`) non-vacuity witness
on a genuinely rank-deficient, non-strongly-convex least-squares system on $K_2$ over
$\mathbb{R}^2$. -/
theorem witness_leastSquares_nonStrongConvex_instantiated (x₀ : NetState 2 2) :
    let f := leastSquaresSmooth witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB
    AsmProb f (fun _ _ ↦ 0) (fun _ ↦ 2) ∧
    (¬ ∃ μ, AsmStrongConvexity f μ) ∧
    ((leastSquaresOp witnessLeastSquaresM witnessLeastSquaresA).adjoint
      (WithLp.toLp 2 witnessLeastSquaresB) ∈
        LinearMap.range (((2 : ℝ) • ((leastSquaresOp witnessLeastSquaresM
          witnessLeastSquaresA).adjoint ∘L leastSquaresOp witnessLeastSquaresM
          witnessLeastSquaresA) + (1 / 4 : ℝ)⁻¹ •
          (ContinuousLinearMap.id ℝ (NetState 2 2) - mixOp twoNodeMetroMatrix) :
          NetState 2 2 →L[ℝ] NetState 2 2) : NetState 2 2 →ₗ[ℝ] NetState 2 2)) ∧
    ((2 : ℝ) • ((leastSquaresOp witnessLeastSquaresM witnessLeastSquaresA).adjoint
      (WithLp.toLp 2 witnessLeastSquaresB)) ∈
        LinearMap.range (((2 : ℝ) • ((leastSquaresOp witnessLeastSquaresM
          witnessLeastSquaresA).adjoint ∘L leastSquaresOp witnessLeastSquaresM
          witnessLeastSquaresA) + (1 / 4 : ℝ)⁻¹ •
          (ContinuousLinearMap.id ℝ (NetState 2 2) - mixOp twoNodeMetroMatrix) :
          NetState 2 2 →L[ℝ] NetState 2 2) : NetState 2 2 →ₗ[ℝ] NetState 2 2)) ∧
    AsmOptSolExist twoNodeMetroMatrix f (fun _ _ ↦ 0) ∧
    proxDgdStepCond twoNodeMetroMatrix (fun _ ↦ 2) (1 / 4) ∧
    (∃ zOpt : LocalSpace 2, IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ zOpt ∧ zOpt ≠ 0) ∧
    (∃ xStar : NetState 2 2,
      proxDgdOp twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0) xStar = xStar ∧
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      Filter.Tendsto (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0)
        altActiveSet delayedThenCyclicTimestamp x₀) Filter.atTop (nhds xStar)) := by
  intro f
  have hp := asmProb_witnessLeastSquares
  have hNotSC : ¬ ∃ μ, AsmStrongConvexity f μ := by
    rintro ⟨μ, hsc⟩
    let lsE1 : LocalSpace 2 := WithLp.toLp 2 (fun j : Fin 2 ↦ if j = 1 then (1 : ℝ) else 0)
    have hgrad_eq : ∀ z : LocalSpace 2,
        gradient (f 0) z = (2 * (z 0 - 2)) • lsE0 := fun z ↦
      (hasGradientAt_lsSmooth 0 z).gradient
    have hle := (strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
      fun z _ ↦ (hp.f_hasGradientAt 0 z)).mp (hsc.strong_convex 0) 0 (Set.mem_univ 0) lsE1
      (Set.mem_univ lsE1)
    have hg0 : gradient (f 0) lsE1 - gradient (f 0) 0 = 0 := by
      rw [hgrad_eq lsE1, hgrad_eq 0]; simp [lsE1]
    have hnorm1 : ‖lsE1 - 0‖ ^ 2 = 1 := by
      rw [sub_zero, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [lsE1]
    rw [hg0, inner_zero_left, hnorm1, mul_one] at hle
    linarith [hsc.mu_pos 0]
  have hOpt : AsmOptSolExist twoNodeMetroMatrix f (fun _ _ ↦ 0) :=
    asmOptSolExist_of_leastSquares isAveragingMatrix_twoNodeMetroMatrix
      witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB
  have hStep : proxDgdStepCond twoNodeMetroMatrix (fun _ ↦ 2) (1 / 4) := by
    rw [proxDgdStepCond_iff]
    exact ⟨by norm_num, fun i ↦ by rw [twoNodeMetroMatrix_apply i i]; norm_num⟩
  have hz_ne : ∃ z : LocalSpace 2, IsMinOn (consensusObj f (fun _ _ ↦ 0)) Set.univ z ∧ z ≠ 0 :=
    ⟨(4 : ℝ) • lsE0, fun w _ ↦ by
      change consensusObj f (fun _ _ ↦ 0) ((4 : ℝ) • lsE0) ≤ consensusObj f (fun _ _ ↦ 0) w
      rw [consensusObj_def, consensusObj_def, netObj_eq_sum, netObj_eq_sum, Fin.sum_univ_two,
        Fin.sum_univ_two]
      simp only [f, consensusVec_apply, add_zero, lsSmooth_apply, PiLp.smul_apply, smul_eq_mul,
        Fin.isValue, ↓reduceIte, one_ne_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [sq_nonneg (w 0 - 4)],
      fun h0 ↦ by
        have hval := congrArg (fun u : LocalSpace 2 ↦ u 0) h0
        simp [lsE0] at hval⟩
  obtain ⟨xStar, hxStar, hlim⟩ := exists_fixedPt_tendsto_asyncProxDgdIter_of_partialAsync
    connected_twoNodeGraph isAveragingMatrix_twoNodeMetroMatrix hOpt hp asmPartialAsync_alt hStep
    x₀
  have hmin : IsMinOn (penalizedObj twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0)) Set.univ xStar :=
    (proxDgdOp_eq_self_iff_isMinOn isAveragingMatrix_twoNodeMetroMatrix (by norm_num) hp
      xStar).mp hxStar
  have hpen_eq : ∀ x : NetState 2 2,
      penalizedObj twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0) x =
        ((penalizedSmooth twoNodeMetroMatrix (1 / 4) f x : ℝ) : EReal) := fun x ↦ by
    rw [penalizedObj_def, TauCeti.erealCompositeObj_def, netReg_def, Fin.sum_univ_two]; simp
  have hsum_ge : 7 ≤ 2 * (xStar 0 0 + xStar 1 0) := by
    let y : NetState 2 2 := xStar + consensusVec 2 lsE0
    have hle : penalizedObj twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0) xStar ≤
        penalizedObj twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0) y := hmin (Set.mem_univ y)
    rw [hpen_eq xStar, hpen_eq y, EReal.coe_le_coe_iff] at hle
    have hy_mix : y - mixOp twoNodeMetroMatrix y = xStar - mixOp twoNodeMetroMatrix xStar := by
      dsimp only [y]
      rw [map_add, mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum lsE0]; abel
    have horth : ⟪consensusVec 2 lsE0, xStar - mixOp twoNodeMetroMatrix xStar⟫_ℝ = 0 := by
      rw [inner_sub_right, ← mixOp_symm_inner isAveragingMatrix_twoNodeMetroMatrix.isSymm,
        mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum lsE0, sub_self]
    have hquad_eq :
        ⟪y, y - mixOp twoNodeMetroMatrix y⟫_ℝ = ⟪xStar, xStar - mixOp twoNodeMetroMatrix xStar⟫_ℝ :=
      by rw [hy_mix]; dsimp only [y]; rw [inner_add_left, horth, add_zero]
    simp only [f, penalizedSmooth_def, netCost_def, Fin.sum_univ_two, hquad_eq,
      lsSmooth_apply] at hle
    have hy00 : y 0 0 = xStar 0 0 + 1 := by simp [y, lsE0]
    have hy10 : y 1 0 = xStar 1 0 + 1 := by simp [y, lsE0]
    rw [hy00, hy10] at hle; simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hle
    linarith
  have havg_ne : avgNode xStar ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun u : LocalSpace 2 ↦ u 0) h0
    simp only [avgNode_def, Fin.sum_univ_two, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul,
      PiLp.zero_apply] at h00
    linarith
  have hdiff_ne : xStar 0 ≠ xStar 1 := fun heq ↦ by
    let t : ℝ := 1 / 2
    let dVec : NetState 2 2 :=
      WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (-t) • lsE0 else t • lsE0
    let y : NetState 2 2 := xStar + dVec
    have hle : penalizedObj twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0) xStar ≤
        penalizedObj twoNodeMetroMatrix (1 / 4) f (fun _ _ ↦ 0) y := hmin (Set.mem_univ y)
    rw [hpen_eq xStar, hpen_eq y, EReal.coe_le_coe_iff] at hle
    have hx_cons : xStar = consensusVec 2 (xStar 0) := PiLp.ext fun i ↦ by
      fin_cases i <;> [rfl; exact heq.symm]
    have hx_quad : ⟪xStar, xStar - mixOp twoNodeMetroMatrix xStar⟫_ℝ = 0 := by
      rw [hx_cons, mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum, sub_self,
        inner_zero_right]
    have hy_quad : ⟪y, y - mixOp twoNodeMetroMatrix y⟫_ℝ ≤ 4 * t ^ 2 := by
      have hy_sub : y - mixOp twoNodeMetroMatrix y = dVec - mixOp twoNodeMetroMatrix dVec := by
        dsimp only [y]; rw [map_add, add_sub_add_comm]
        conv_lhs => arg 1; rw [hx_cons,
          mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum, sub_self]
        rw [zero_add]
      have horth : ⟪xStar, dVec - mixOp twoNodeMetroMatrix dVec⟫_ℝ = 0 := by
        rw [inner_sub_right, ← mixOp_symm_inner isAveragingMatrix_twoNodeMetroMatrix.isSymm,
          hx_cons, mixOp_consensusVec isAveragingMatrix_twoNodeMetroMatrix.row_sum, sub_self]
      rw [hy_sub, show y = xStar + dVec from rfl, inner_add_left, horth, zero_add,
        inner_sub_mixOp_eq isAveragingMatrix_twoNodeMetroMatrix dVec, Fin.sum_univ_two]
      simp only [Fin.sum_univ_two, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, zero_add, add_zero]
      have hnorm_e0 : ‖lsE0‖ = 1 := by
        rw [← Real.sqrt_sq (norm_nonneg lsE0), PiLp.norm_sq_eq_of_L2]; simp
      have hd01 : ‖dVec 0 - dVec 1‖ ^ 2 = 4 * t ^ 2 := by
        have heq_d : dVec 0 - dVec 1 = (-2 * t) • lsE0 := by
          change (if (0 : Fin 2) = 0 then (-t) • lsE0 else t • lsE0) -
            (if (1 : Fin 2) = 0 then (-t) • lsE0 else t • lsE0) = (-2 * t) • lsE0
          simp only [Fin.isValue, ↓reduceIte, one_ne_zero]
          rw [← sub_smul]; congr 1; ring
        rw [heq_d, norm_smul, Real.norm_eq_abs, hnorm_e0, mul_one, sq_abs]; ring
      have hd10 : ‖dVec 1 - dVec 0‖ ^ 2 = 4 * t ^ 2 := by rw [norm_sub_rev]; exact hd01
      rw [hd01, hd10]
      nlinarith [isAveragingMatrix_twoNodeMetroMatrix.le_one 0 1,
        isAveragingMatrix_twoNodeMetroMatrix.le_one 1 0]
    have hpen_le : (1 / (2 * (1 / 4 : ℝ))) * ⟪y, y - mixOp twoNodeMetroMatrix y⟫_ℝ ≤ 2 := by
      dsimp only [t] at hy_quad; linarith
    simp only [f, penalizedSmooth_def, netCost_def, Fin.sum_univ_two, hx_quad, mul_zero,
      add_zero, lsSmooth_apply] at hle
    have hy00 : y 0 0 = xStar 0 0 - t := by simp [y, dVec, lsE0]; ring
    have hy10 : y 1 0 = xStar 0 0 + t := by simp [y, dVec, lsE0, heq]
    rw [hy00, hy10, ← heq] at hle; simp only [Fin.isValue, ↓reduceIte, one_ne_zero] at hle
    have hdiff_sq : ((xStar 0 0 - t - 2) ^ 2 + (xStar 0 0 + t - 6) ^ 2) -
        ((xStar 0 0 - 2) ^ 2 + (xStar 0 0 - 6) ^ 2) = -7 / 2 := by
      dsimp only [t]; ring
    linarith
  have hx_ne : xStar ≠ 0 := fun h0 ↦ havg_ne (by simp [h0, avgNode_def])
  have hproj_ne : consensusProj xStar ≠ 0 := fun h0 ↦
    havg_ne (by simpa [consensusProj_apply] using congrArg (fun u : NetState 2 2 ↦ u 0) h0)
  exact ⟨hp, hNotSC,
    leastSquares_normalEq_mem_range_rhs isAveragingMatrix_twoNodeMetroMatrix (by norm_num)
      witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB,
    leastSquares_normalEq_mem_range isAveragingMatrix_twoNodeMetroMatrix (by norm_num)
      witnessLeastSquaresM witnessLeastSquaresA witnessLeastSquaresB,
    hOpt, hStep, hz_ne, ⟨xStar, hxStar, hx_ne, hdiff_ne, havg_ne, hproj_ne, hlim⟩⟩

/-! ### Joint Non-Vacuity Witness for Main Theorems and Lemmas -/

/-- Joint non-vacuity of `AsmProb` (across `witnessNonIdReg`, `witnessIdReg`, and zero
regularization), boundedness `hbd_opt`, `AsmStrongConvexity`, `AsmStrongerCond`,
`AsmIdenticalStrongCond`, `AsmOptSolExist`, `AsmTotalAsync`, `AsmPartialAsync`, interior
contraction rates, `proxDgdStepCond`, and `dgdAtcStepCond` on $K_2$ over $\mathbb{R}^1$. -/
theorem joint_nonvacuity_witness :
    2 ≤ 2 ∧ twoNodeGraph.Connected ∧
      IsAveragingMatrix twoNodeGraph twoNodeMetroMatrix ∧
      IsAveragingMatrix twoNodeGraph twoNodeLazyMatrix ∧ twoNodeLazyMatrix.PosDef ∧
      AsmProb witnessSmooth witnessNonIdReg (fun _ ↦ 1) ∧
      AsmProb witnessSmooth witnessIdReg (fun _ ↦ 1) ∧
      AsmProb witnessSmooth (fun _ _ ↦ 0) (fun _ ↦ 1) ∧
      Bornology.IsBounded
        {z : LocalSpace 1 | IsMinOn (consensusObj witnessSmooth (fun _ _ ↦ 0)) Set.univ z} ∧
      AsmStrongConvexity witnessSmooth (fun _ ↦ 1) ∧
      AsmStrongerCond witnessSmooth witnessNonIdReg ∧
      AsmIdenticalStrongCond witnessSmooth witnessIdReg ∧
      AsmOptSolExist twoNodeMetroMatrix witnessSmooth witnessNonIdReg ∧
      AsmTotalAsync twoNodeGraph altActiveSet delayedThenCyclicTimestamp ∧
      AsmPartialAsync twoNodeGraph 1 1 altActiveSet delayedThenCyclicTimestamp ∧
      proxDgdStepCond twoNodeMetroMatrix (fun _ ↦ 1) (1 / 2) ∧
      proxDgdStepCond twoNodeLazyMatrix (fun _ ↦ 1) (1 / 2) ∧
      dgdAtcStepCond (n := 2) (fun _ ↦ 1) (1 / 2 : ℝ) ∧
      (0 < proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
        proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) < 1) ∧
      (0 < dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
        dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) < 1) ∧
      (0 < mixingBeta twoNodeLazyMatrix isAveragingMatrix_twoNodeLazyMatrix.isHermitian
          (by decide) ∧
        mixingBeta twoNodeLazyMatrix isAveragingMatrix_twoNodeLazyMatrix.isHermitian
          (by decide) < 1) := by
  have hpNonId := asmProb_witnessSmooth_nonIdReg
  have hpId := asmProb_witnessSmooth_idReg
  have hp0 := asmProb_witnessSmooth_zeroReg
  have hsc : AsmStrongConvexity witnessSmooth (fun _ ↦ 1) :=
    ⟨fun _ ↦ one_pos, fun i ↦ by rw [witnessSmooth_eq i]; exact strongConvexOn_half_norm_sub_sq _⟩
  have hStronger : AsmStrongerCond witnessSmooth witnessNonIdReg := by
    rw [asmStrongerCond_def]; right
    refine ⟨fun i x ↦ by dsimp only [witnessNonIdReg]; split_ifs <;> exact EReal.coe_ne_top _,
      fun i ↦ ?_⟩
    fin_cases i
    · simpa [witnessSmooth, witnessNonIdReg] using
        tendsto_cocompact_nhds_top_half_norm_sq_add_mul_norm ((2 : ℝ) • wE0) zero_le_one
    · simpa [witnessSmooth, witnessNonIdReg] using
        tendsto_cocompact_nhds_top_half_norm_sq_add_mul_norm ((6 : ℝ) • wE0) (by norm_num)
  have hIdStrong : AsmIdenticalStrongCond witnessSmooth witnessIdReg := by
    rw [asmIdenticalStrongCond_def]
    refine ⟨⟨fun x ↦ (((1 : ℝ) * ‖x‖ : ℝ) : EReal), fun _ ↦ rfl⟩, Or.inl ⟨0, 0, fun i x ↦ ?_⟩⟩
    exact ⟨by rw [witnessSmooth_eq i]; positivity,
      EReal.coe_nonneg.mpr (mul_nonneg zero_le_one (norm_nonneg _))⟩
  have hStepProx : proxDgdStepCond twoNodeMetroMatrix (fun _ ↦ 1) (1 / 2) :=
    proxDgdStepCond_iff.mpr ⟨by norm_num, fun i ↦ by rw [twoNodeMetroMatrix_apply i i]; norm_num⟩
  have hStepProxLazy : proxDgdStepCond twoNodeLazyMatrix (fun _ ↦ 1) (1 / 2) :=
    proxDgdStepCond_iff.mpr ⟨by norm_num, fun i ↦ by
      rw [twoNodeLazyMatrix_def, lazyMatrix_apply, twoNodeMetroMatrix_apply,
        Matrix.one_apply_eq]; norm_num⟩
  have hStepAtc : dgdAtcStepCond (n := 2) (fun _ ↦ 1) (1 / 2 : ℝ) :=
    dgdAtcStepCond_iff.mpr ⟨by norm_num, fun _ ↦ by norm_num⟩
  have hRateProx : 0 < proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
      proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) < 1 := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun i : Fin 2 ↦ (1 : ℝ) * (2 - (1 / 2 : ℝ) * 1 / twoNodeMetroMatrix i i)) = 1 :=
      le_antisymm
        ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by rw [twoNodeMetroMatrix_apply]; norm_num))
        (Finset.le_inf' _ _ fun i _ ↦ by rw [twoNodeMetroMatrix_apply]; norm_num)
    have hval : proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) =
        Real.sqrt (1 / 2) := by rw [proxDgdRate_def, hinf]; congr 1; norm_num
    rw [hval]
    exact ⟨Real.sqrt_pos.mpr (by norm_num),
      hval ▸ proxDgdRate_lt_one isAveragingMatrix_twoNodeMetroMatrix (fun _ ↦ one_pos)
        (fun _ ↦ one_pos) hStepProx⟩
  have hRateAtc : 0 < dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
      dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) < 1 := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty
        (fun _ : Fin 2 ↦ (1 : ℝ) * (2 - (1 / 2 : ℝ) * 1)) = 3 / 2 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by norm_num))
        (Finset.le_inf' _ _ fun _ _ ↦ by norm_num)
    have hval : dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) = 1 / 2 := by
      rw [dgdAtcRate_def, hinf, show (1 : ℝ) - (1 / 2 : ℝ) * (3 / 2 : ℝ) = (1 / 2 : ℝ) ^ 2 by
        norm_num, Real.sqrt_sq (by norm_num)]
    rw [hval]; norm_num
  exact ⟨le_rfl, connected_twoNodeGraph, isAveragingMatrix_twoNodeMetroMatrix,
    isAveragingMatrix_twoNodeLazyMatrix, posDef_twoNodeLazyMatrix, hpNonId, hpId, hp0,
    witness_bounded_opt_zeroReg, hsc, hStronger, hIdStrong,
    asmOptSolExist_of_strongConvexity isAveragingMatrix_twoNodeMetroMatrix hpNonId hsc,
    asmPartialAsync_alt.to_asmTotalAsync, asmPartialAsync_alt, hStepProx, hStepProxLazy, hStepAtc,
    hRateProx, hRateAtc,
    ⟨mixingBeta_pos_of_posDef le_rfl isAveragingMatrix_twoNodeLazyMatrix posDef_twoNodeLazyMatrix,
     mixingBeta_lt_one le_rfl connected_twoNodeGraph isAveragingMatrix_twoNodeLazyMatrix⟩⟩

/-- Direct non-vacuity instantiation of optimality gaps (`Lemmas 1–3`), asynchronous Prox-DGD
(`Theorems 1–2, 4`, `(eq:mkmupperbound)`, `(eq:mkbest)`, repaired `\eqref{eq:shrink_error_adapt}`
for `m ≥ 1`), and asynchronous DGD-ATC (`Theorems 5–7` and rate comparisons at interior
`α = 1 / 2`) on the non-zero $K_2$ witness. -/
theorem witness_main_theorems_instantiated (x₀ : NetState 2 1) :
    (∃ zOpt : LocalSpace 1, zOpt ≠ 0 ∧
      IsMinOn (consensusObj witnessSmooth witnessNonIdReg) Set.univ zOpt ∧
      (∀ xStar : NetState 2 1,
        proxDgdOp twoNodeMetroMatrix (1 / 2) witnessSmooth witnessNonIdReg xStar = xStar →
        netObj witnessSmooth witnessNonIdReg xStar ≤
          (optVal witnessSmooth witnessNonIdReg zOpt : EReal) ∧
        ∀ i, ‖xStar i - avgNode xStar‖ ≤
          Real.sqrt (2 * (1 / 2) * (optVal witnessSmooth witnessNonIdReg zOpt - ∑ _ : Fin 2, 0) /
            (1 - mixingBeta twoNodeMetroMatrix isAveragingMatrix_twoNodeMetroMatrix.isHermitian
              (by decide)))) ∧
      ∃ C ≥ 0, ∀ xStar : NetState 2 1,
        proxDgdOp twoNodeMetroMatrix (1 / 2) witnessSmooth witnessNonIdReg xStar = xStar →
        xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
        ∀ i, 0 < ‖xStar i - avgNode xStar‖ ∧
          ‖xStar i - avgNode xStar‖ ≤
            C * (1 / 2) / (1 - mixingBeta twoNodeMetroMatrix
              isAveragingMatrix_twoNodeMetroMatrix.isHermitian (by decide))) ∧
    ((Function.fixedPoints (dgdAtcOp twoNodeLazyMatrix (1 / 2) witnessSmooth)).Nonempty ∧
      ∃ zOpt : LocalSpace 1, zOpt ≠ 0 ∧
        IsMinOn (consensusObj witnessSmooth (fun _ _ ↦ 0)) Set.univ zOpt ∧
        ∃ xStar : NetState 2 1,
          dgdAtcOp twoNodeLazyMatrix (1 / 2) witnessSmooth xStar = xStar ∧
          xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
          let β := mixingBeta twoNodeLazyMatrix isAveragingMatrix_twoNodeLazyMatrix.isHermitian
            (by decide)
          let fOpt := optVal witnessSmooth (fun _ _ ↦ 0) zOpt
          netCost witnessSmooth xStar ≤ fOpt ∧
          ‖xStar - consensusProj xStar‖ ≤
            ((1 / 2 : ℝ) / (1 - β)) * Real.sqrt (2 * 1 * (fOpt - 2 * 0)) ∧
          (∀ i, ‖xStar i - avgNode xStar‖ ≤
            ((1 / 2 : ℝ) / (1 - β)) * Real.sqrt (2 * 1 * (fOpt - 2 * 0))) ∧
          fOpt ≤ netCost witnessSmooth (consensusProj xStar) ∧
          netCost witnessSmooth (consensusProj xStar) ≤
            fOpt + ((1 / 2 : ℝ) / (1 - β) + 1 * (1 / 2 : ℝ) ^ 2 / (2 * (1 - β) ^ 2)) *
              (2 * 1 * (fOpt - 2 * 0))) ∧
    (∃ xStar : NetState 2 1,
      proxDgdOp twoNodeMetroMatrix (1 / 2) witnessSmooth witnessNonIdReg xStar = xStar ∧
      (∀ y, proxDgdOp twoNodeMetroMatrix (1 / 2) witnessSmooth witnessNonIdReg y = y → y = xStar) ∧
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      Filter.Tendsto (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
        witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀) Filter.atTop (nhds xStar) ∧
      (∀ k : ℕ, blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
        witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
        (proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)) ^ (k / 3) *
          blockMaxNorm (x₀ - xStar)) ∧
      (∀ m k : ℕ, delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp m ≤ (k : ℕ∞) →
        blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
          witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
          (proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)) ^ m *
            blockMaxNorm (x₀ - xStar)) ∧
      (∀ k : ℕ, blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
        witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
        (proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)) ^
          (realizedEpochCount twoNodeGraph altActiveSet delayedThenCyclicTimestamp k) *
          blockMaxNorm (x₀ - xStar)) ∧
      (∀ k : ℕ, delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp 1 ≤ (k : ℕ∞) →
        blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
          witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
          proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) *
            blockMaxNorm (x₀ - xStar)) ∧
      (∀ {m : ℕ} (hm : 1 ≤ m),
        let k_m := (witness_delayEpoch_finite hm).choose
        m ≤ k_m ∧ k_m ≤ 2 * m + 1 ∧
        delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp m = (k_m : ℕ∞) ∧
        ∀ {k : ℕ}
          (hk : delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp (m + 1) ≤
            (k : ℕ∞)),
          blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
            witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
            proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) *
              (Finset.Icc k_m k).sup'
                (Finset.nonempty_Icc.mpr (Nat.cast_le.mp
                  ((witness_delayEpoch_finite hm).choose_spec.2.2 ▸
                    (delayEpoch_le_succ_of_causal
                      asmPartialAsync_alt.to_asmTotalAsync.isCausalSchedule m).trans hk)))
                (fun t ↦ blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2)
                  witnessSmooth witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ t -
                  xStar)))) ∧
    (∃ xStar₁ : NetState 2 1,
      proxDgdOp twoNodeMetroMatrix (1 / 2) witnessSmooth witnessNonIdReg xStar₁ = xStar₁ ∧
      xStar₁ ≠ 0 ∧ xStar₁ 0 ≠ xStar₁ 1 ∧
      Filter.Tendsto (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (1 / 2) witnessSmooth
        witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀) Filter.atTop (nhds xStar₁)) ∧
    (∀ k : ℕ, k / 3 ≤ realizedEpochCount twoNodeGraph altActiveSet delayedThenCyclicTimestamp k) ∧
    (∀ k : ℕ, (k - 3) / 2 ≤
      realizedEpochCount twoNodeGraph altActiveSet delayedThenCyclicTimestamp k) ∧
    (∃ xStar : NetState 2 1,
      dgdAtcOp twoNodeLazyMatrix (1 / 2) witnessSmooth xStar = xStar ∧
      (∀ y, dgdAtcOp twoNodeLazyMatrix (1 / 2) witnessSmooth y = y → y = xStar) ∧
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      Filter.Tendsto (asyncDgdAtcIter twoNodeGraph twoNodeLazyMatrix (1 / 2) witnessSmooth
        altActiveSet delayedThenCyclicTimestamp x₀) Filter.atTop (nhds xStar) ∧
      (∀ k : ℕ, blockMaxNorm (asyncDgdAtcIter twoNodeGraph twoNodeLazyMatrix (1 / 2) witnessSmooth
        altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
        (dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)) ^ (k / 3) *
          blockMaxNorm (x₀ - xStar)) ∧
      (∀ m k : ℕ, delayEpoch twoNodeGraph altActiveSet delayedThenCyclicTimestamp m ≤ (k : ℕ∞) →
        blockMaxNorm (asyncDgdAtcIter twoNodeGraph twoNodeLazyMatrix (1 / 2) witnessSmooth
          altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
          (dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)) ^ m *
            blockMaxNorm (x₀ - xStar)) ∧
      (∀ k : ℕ, blockMaxNorm (asyncDgdAtcIter twoNodeGraph twoNodeLazyMatrix (1 / 2) witnessSmooth
        altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
        (dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)) ^
          (realizedEpochCount twoNodeGraph altActiveSet delayedThenCyclicTimestamp k) *
          blockMaxNorm (x₀ - xStar))) ∧
    (∃ xStar₁ : NetState 2 1,
      dgdAtcOp twoNodeLazyMatrix (1 / 2) witnessSmooth xStar₁ = xStar₁ ∧
      xStar₁ ≠ 0 ∧ xStar₁ 0 ≠ xStar₁ 1 ∧
      Filter.Tendsto (asyncDgdAtcIter twoNodeGraph twoNodeLazyMatrix (1 / 2) witnessSmooth
        altActiveSet delayedThenCyclicTimestamp x₀) Filter.atTop (nhds xStar₁)) ∧
    dgdAtcStepCond (n := 2) (fun _ ↦ 1) (1 / 2) ∧
    dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ≤
      proxDgdRate twoNodeLazyMatrix (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∧
    dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) ∈ Set.Ico 0 1 ∧
    0 < dgdAtcRate (n := 2) (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2) := by
  obtain ⟨_, hG, hWm, hWl, hPD, hpNonId, _, hp0, hbd_opt, hsc, hStronger, _, hOpt, hTA, hPA,
    hStepProx, hStepProxLazy, hStepAtc, _, hRateAtc, _⟩ := joint_nonvacuity_witness
  have hCausal := hTA.isCausalSchedule
  obtain ⟨zOpt, _, hzOpt⟩ := hpNonId.opt_nonempty
  have hzOpt_ne := zOpt_ne_zero_of_bound (a := fun i ↦ if i = 0 then 1 else 2) (by norm_num)
    witnessNonIdReg_coeff hzOpt
  obtain ⟨C, hC, hgap⟩ := proxDgd_fixedPoint_strongGap_nonidentical (by decide) hG hpNonId hStronger
  have hc_nn : ∀ i x, ((0 : ℝ) : EReal) ≤ (witnessSmooth i x : EReal) + witnessNonIdReg i x :=
    fun i x ↦ add_nonneg (EReal.coe_nonneg.mpr (by rw [witnessSmooth_eq i]; positivity))
      (by fin_cases i <;> exact EReal.coe_nonneg.mpr (mul_nonneg (by positivity) (norm_nonneg _)))
  obtain ⟨xA0, hxA0⟩ := dgdAtc_fixedPoints_nonempty (by decide) hG hWl hPD (α := (1 / 2 : ℝ))
    (by norm_num) hp0 hbd_opt
  obtain ⟨zOpt0, _, hzOpt0⟩ := hp0.opt_nonempty
  have hzOpt0_ne := zOpt_ne_zero_of_bound (a := fun _ ↦ 0) (by norm_num) zeroReg_coeff hzOpt0
  have hndA0 := dgdAtcOp_witness_nondegenerate hWl hPD (α := (1 / 2 : ℝ)) (by norm_num) hxA0
  have hgapA := dgdAtc_optimalityGap (by decide) hG hWl hPD (α := (1 / 2 : ℝ)) (by norm_num) hp0
    hzOpt0 hxA0 0 fun i x ↦ by rw [witnessSmooth_eq i]; positivity
  have hLmax : Finset.univ.sup' ⟨(0 : Fin 2), Finset.mem_univ 0⟩ (fun _ : Fin 2 ↦ (1 : ℝ)) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl)
      (Finset.le_sup' (fun _ : Fin 2 ↦ (1 : ℝ)) (Finset.mem_univ (0 : Fin 2)))
  simp only [hLmax, Nat.cast_ofNat] at hgapA
  obtain ⟨xT, hxT, hxT_uniq, hlimT⟩ :=
    tendsto_asyncProxDgdIter_of_totalAsync hWm hpNonId hTA hsc hStepProx x₀
  obtain ⟨xP1, hxP1, hlimP1⟩ :=
    exists_fixedPt_tendsto_asyncProxDgdIter_of_partialAsync hG hWm hOpt hpNonId hPA hStepProx x₀
  obtain ⟨xP2, hxP2, hxP2_uniq, hlimP2, hrateP2⟩ :=
    tendsto_and_norm_asyncProxDgdIter_sub_le_of_partialAsync hWm hpNonId hsc hPA hStepProx x₀
  obtain ⟨xE, hxE, _, hEpoch⟩ :=
    exists_fixedPt_norm_asyncProxDgdIter_sub_le_of_delayEpoch hWm hpNonId hsc hCausal hStepProx x₀
  rw [hxP2_uniq xT hxT] at hlimT; rw [hxP2_uniq xE hxE] at hEpoch
  have hndP2 := proxDgd_nonId_nondeg hWm (by norm_num) hxP2
  have hndP1 := proxDgd_nonId_nondeg hWm (by norm_num) hxP1
  obtain ⟨xAT, ⟨hxAT, _⟩, hlimAT⟩ :=
    tendsto_asyncDgdAtcIter_of_totalAsync hWl hPD hp0 hsc hTA hStepAtc x₀
  obtain ⟨xAP1, hxAP1, hlimAP1⟩ :=
    exists_fixedPt_tendsto_asyncDgdAtcIter_of_partialAsync le_rfl hG hWl hPD hp0 hbd_opt hPA
      hStepAtc x₀
  obtain ⟨xAP2, hxAP2, hxAP2_uniq, hlimAP2, hrateAP2⟩ :=
    tendsto_and_norm_asyncDgdAtcIter_sub_le_of_partialAsync hWl hPD hp0 hsc hPA hStepAtc x₀
  obtain ⟨xAE, hxAE, _, hEpochA⟩ :=
    exists_fixedPt_norm_asyncDgdAtcIter_sub_le_of_delayEpoch hWl hPD hp0 hsc hCausal hStepAtc x₀
  rw [hxAP2_uniq xAT hxAT] at hlimAT; rw [hxAP2_uniq xAE hxAE] at hEpochA
  have hndAP2 := dgdAtcOp_witness_nondegenerate hWl hPD (by norm_num) hxAP2
  have hndAP1 := dgdAtcOp_witness_nondegenerate hWl hPD (by norm_num) hxAP1
  exact ⟨⟨zOpt, hzOpt_ne, hzOpt,
      fun xStar hxStar ↦ proxDgd_fixedPoint_consensus_error_sqrt (by decide) hG hWm hpNonId
        (fun _ ↦ 0) hc_nn hzOpt (by norm_num) hxStar,
      C, hC, fun xStar hxStar ↦
        let hnd := proxDgd_nonId_nondeg hWm (by norm_num) hxStar
        ⟨hnd.1, hnd.2.1, hnd.2.2.1, hnd.2.2.2.1,
          fun i ↦ ⟨hnd.2.2.2.2 i, hgap twoNodeMetroMatrix hWm (1 / 2) (by norm_num) xStar hxStar
            i⟩⟩⟩,
    ⟨⟨xA0, hxA0⟩, zOpt0, hzOpt0_ne, hzOpt0, xA0, hxA0, hndA0.1, hndA0.2.1, hndA0.2.2.1,
      hndA0.2.2.2.1, hgapA⟩,
    ⟨xP2, hxP2, hxP2_uniq, hndP2.1, hndP2.2.1, hndP2.2.2.1, hndP2.2.2.2.1, hlimP2, hrateP2,
      hEpoch,
      fun k ↦ norm_asyncProxDgdIter_sub_le_realizedEpochCount hWm hpNonId hsc hCausal hStepProx
        hxP2 x₀ k,
      fun k hk ↦ norm_asyncProxDgdIter_sub_le_zero_of_delayEpoch_one hWm hpNonId hsc hCausal
        hStepProx hxP2 x₀ hk,
      fun {m} hm ↦
        let hspec := (witness_delayEpoch_finite hm).choose_spec
        ⟨hspec.1, hspec.2.1, hspec.2.2, fun {k} hk ↦
          norm_asyncProxDgdIter_sub_le_sup_delayEpoch hWm hpNonId hsc hCausal hStepProx hxP2 x₀
            hspec.2.2 hk⟩⟩,
    ⟨xP1, hxP1, hndP1.1, hndP1.2.1, hlimP1⟩,
    fun k ↦ div_le_realizedEpochCount_of_partialAsync hPA k,
    fun k ↦ bestCase_realizedEpochCount_ge hPA (fun r _ i ↦ cyclic_alt r i)
      (fun i j ℓ hℓ _ _ ↦ zeroDelay_alt i j ℓ hℓ) k,
    ⟨xAP2, hxAP2, hxAP2_uniq, hndAP2.1, hndAP2.2.1, hndAP2.2.2.1, hndAP2.2.2.2.1, hlimAP2, hrateAP2,
      hEpochA,
      fun k ↦ norm_asyncDgdAtcIter_sub_le_realizedEpochCount hWl hp0 hsc hCausal hStepAtc
        hxAP2 x₀ k⟩,
    ⟨xAP1, hxAP1, hndAP1.1, hndAP1.2.1, hlimAP1⟩,
    dgdAtcStepCond_of_proxDgdStepCond hWl (fun _ ↦ one_pos) hStepProxLazy,
    dgdAtcRate_le_proxDgdRate hWl (fun _ ↦ zero_le_one) (fun _ ↦ zero_le_one) (by norm_num),
    dgdAtcRate_mem_Ico (fun _ ↦ one_pos) (fun _ ↦ one_pos) hStepAtc,
    hRateAtc.1⟩

/-! ### Adaptive-Step and Topology-Remark Non-Vacuity Witnesses -/

/-- Joint non-vacuity of the topology-Remark hypotheses, total/partial asynchrony, adaptive
step condition `adaptStepCond` across `witnessNonIdReg`, `witnessIdReg`, and zero
regularization, interior `adaptStepRate`, and back-tracking parameters on $K_2$ over
$\mathbb{R}^1$. -/
theorem joint_nonvacuity_adaptStep_witness :
    let α : ℝ := 1
    let γ : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1 / 3
    let γmin : Fin 2 → ℝ := fun _ ↦ 1 / 3
    let c : ℝ := 1 / 2
    let γ₀ : ℝ := 1
    2 ≤ 2 ∧ twoNodeGraph.Connected ∧
      IsAveragingMatrix twoNodeGraph twoNodeMetroMatrix ∧
      IsAveragingMatrix twoNodeGraph twoNodeLazyMatrix ∧
      AsmProb witnessSmooth witnessNonIdReg (fun _ ↦ 1) ∧
      AsmProb witnessSmooth witnessIdReg (fun _ ↦ 1) ∧
      AsmProb witnessSmooth (fun _ _ ↦ 0) (fun _ ↦ 1) ∧
      AsmStrongConvexity witnessSmooth (fun _ ↦ 1) ∧
      AsmStrongerCond witnessSmooth witnessNonIdReg ∧
      AsmIdenticalStrongCond witnessSmooth witnessIdReg ∧
      AsmTotalAsync twoNodeGraph altActiveSet delayedThenCyclicTimestamp ∧
      AsmPartialAsync twoNodeGraph 1 1 altActiveSet delayedThenCyclicTimestamp ∧
      0 < α ∧ (∀ i, 0 < γmin i) ∧ (∀ i k, k ∈ altActiveSet i → γmin i ≤ γ i k) ∧
      (0 < adaptStepRate α γmin (fun _ ↦ 1) ∧ adaptStepRate α γmin (fun _ ↦ 1) < 1) ∧
      (∀ x₀ : NetState 2 1, adaptStepCond twoNodeMetroMatrix α witnessSmooth altActiveSet γ
        (asyncAdaptProxDgdIter twoNodeGraph twoNodeMetroMatrix α witnessSmooth witnessNonIdReg
          altActiveSet delayedThenCyclicTimestamp γ x₀)) ∧
      (∀ x₀ : NetState 2 1, adaptStepCond twoNodeMetroMatrix α witnessSmooth altActiveSet γ
        (asyncAdaptProxDgdIter twoNodeGraph twoNodeMetroMatrix α witnessSmooth witnessIdReg
          altActiveSet delayedThenCyclicTimestamp γ x₀)) ∧
      (∀ x₀ : NetState 2 1, adaptStepCond twoNodeMetroMatrix α witnessSmooth altActiveSet γ
        (asyncAdaptProxDgdLiteralIter twoNodeGraph twoNodeMetroMatrix α witnessSmooth
          (fun _ _ ↦ 0) altActiveSet delayedThenCyclicTimestamp γ x₀)) ∧
      0 < c ∧ c < 1 ∧ 0 < γ₀ := by
  intro α γ γmin c γ₀
  obtain ⟨_, hG, hWm, hWl, _, hpNonId, hpId, hp0, _, hsc, hStronger, hIdStrong, _, hTA, hPA, _,
    _, _, _, _, _⟩ := joint_nonvacuity_witness
  have hγ_le : ∀ (i : Fin 2) (k : ℕ),
      k ∈ altActiveSet i → γ i k ≤ 1 / (2 * α * (1 : ℝ) + 1 - twoNodeMetroMatrix i i) :=
    fun i _ _ ↦ by rw [twoNodeMetroMatrix_apply i i]; dsimp only [α, γ]; norm_num
  have hAdaptRate : 0 < adaptStepRate α γmin (fun _ ↦ 1) ∧
      adaptStepRate α γmin (fun _ ↦ 1) < 1 := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i : Fin 2 ↦ γmin i * 1) = 1 / 3 :=
      le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by dsimp [γmin]; norm_num))
        (Finset.le_inf' _ _ fun _ _ ↦ by dsimp [γmin]; norm_num)
    have hval : adaptStepRate α γmin (fun _ ↦ 1) = Real.sqrt (3 / 4) := by
      rw [adaptStepRate_def, hinf]; dsimp only [α]; congr 1; norm_num
    rw [hval]
    exact ⟨Real.sqrt_pos.mpr (by norm_num),
      hval ▸ adaptStepRate_lt_one (γmin := γmin) one_pos (fun _ ↦ by dsimp [γmin]; norm_num)
        (fun _ ↦ one_pos)⟩
  exact ⟨le_rfl, hG, hWm, hWl, hpNonId, hpId, hp0, hsc, hStronger, hIdStrong, hTA, hPA,
    one_pos, fun _ ↦ by dsimp only [γmin]; norm_num, fun _ _ _ ↦ le_rfl, hAdaptRate,
    fun _ ↦ adaptStepCond_of_le_const (by decide) hG hWm one_pos hpNonId
      (fun _ _ _ ↦ by dsimp only [γ]; norm_num) hγ_le _,
    fun _ ↦ adaptStepCond_of_le_const (by decide) hG hWm one_pos hpId
      (fun _ _ _ ↦ by dsimp only [γ]; norm_num) hγ_le _,
    fun _ ↦ adaptStepCond_of_le_const (by decide) hG hWm one_pos hp0
      (fun _ _ _ ↦ by dsimp only [γ]; norm_num) hγ_le _,
    by norm_num, by norm_num, one_pos⟩

/-- Direct non-vacuity instantiation of the `v2` topology Remark (`proxDgd_topology_gap_midpoint`
across both `twoNodeMetroMatrix` with $\beta = 0$ and `twoNodeLazyMatrix` with $0 < \beta < 1$,
plus `metropolisMatrix_min_diag_eq`, `mixingBeta_metropolis_completeGraph`, `topology_gap_mono`,
and `proxDgdRate_midpoint_antitone`), Theorem 3 (`tendsto_asyncAdaptProxDgdIter_of_totalAsync`,
`tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync`, and
`tendsto_and_norm_asyncAdaptProxDgdLiteralIter_zeroReg`), and back-tracking termination
(`exists_backtrack_adaptStepCond`) with non-zero, heterogeneous fixed points on $K_2$. -/
theorem witness_adaptStep_instantiated (x₀ : NetState 2 1) :
    let wminM := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ twoNodeMetroMatrix i i)
    let wminL := Finset.univ.inf' Finset.univ_nonempty (fun i ↦ twoNodeLazyMatrix i i)
    let βM := mixingBeta twoNodeMetroMatrix isAveragingMatrix_twoNodeMetroMatrix.isHermitian
      (by decide)
    let βL := mixingBeta twoNodeLazyMatrix isAveragingMatrix_twoNodeLazyMatrix.isHermitian
      (by decide)
    let γ : Fin 2 → ℕ → ℝ := fun _ _ ↦ 1 / 3
    let γmin : Fin 2 → ℝ := fun _ ↦ 1 / 3
    (wminM = 1 / 2 ∧ βM = 0 ∧ wminL = 3 / 4 ∧ 0 < βL ∧ βL < 1 ∧
      wminM / (1 * (1 - βM)) ≤ wminL / (1 * (1 - βL)) ∧
      Real.sqrt (1 - 1 * wminL / 1) ≤ Real.sqrt (1 - 1 * wminM / 1)) ∧
    (∃ C₁ : ℝ, 0 ≤ C₁ ∧
      proxDgdStepCond twoNodeMetroMatrix (fun _ ↦ 1) (wminM / 1) ∧
      proxDgdRate twoNodeMetroMatrix (fun _ ↦ 1) (fun _ ↦ 1) (wminM / 1) =
        Real.sqrt (1 - 1 * wminM / 1) ∧
      0 ≤ 1 - 1 * wminM / 1 ∧ Real.sqrt (1 - 1 * wminM / 1) < 1 ∧
      (∃ xStar : NetState 2 1,
        proxDgdOp twoNodeMetroMatrix (wminM / 1) witnessSmooth witnessNonIdReg xStar = xStar ∧
        xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ consensusProj xStar ≠ 0 ∧
        (∀ y, proxDgdOp twoNodeMetroMatrix (wminM / 1) witnessSmooth witnessNonIdReg y = y →
          y = xStar) ∧
        ∀ k : ℕ, blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeMetroMatrix (wminM / 1)
          witnessSmooth witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
          (Real.sqrt (1 - 1 * wminM / 1)) ^ (k / 3) * blockMaxNorm (x₀ - xStar)) ∧
      ∀ xStar : NetState 2 1,
        proxDgdOp twoNodeMetroMatrix (wminM / 1) witnessSmooth witnessNonIdReg xStar = xStar →
        ∀ i, ‖xStar i - avgNode xStar‖ ≤ C₁ * Real.sqrt (wminM / (1 * (1 - βM)))) ∧
    (∃ C₁L : ℝ, 0 ≤ C₁L ∧
      proxDgdStepCond twoNodeLazyMatrix (fun _ ↦ 1) (wminL / 1) ∧
      proxDgdRate twoNodeLazyMatrix (fun _ ↦ 1) (fun _ ↦ 1) (wminL / 1) =
        Real.sqrt (1 - 1 * wminL / 1) ∧
      0 ≤ 1 - 1 * wminL / 1 ∧ Real.sqrt (1 - 1 * wminL / 1) < 1 ∧
      (∃ xStar : NetState 2 1,
        proxDgdOp twoNodeLazyMatrix (wminL / 1) witnessSmooth witnessNonIdReg xStar = xStar ∧
        xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ consensusProj xStar ≠ 0 ∧
        (∀ y, proxDgdOp twoNodeLazyMatrix (wminL / 1) witnessSmooth witnessNonIdReg y = y →
          y = xStar) ∧
        ∀ k : ℕ, blockMaxNorm (asyncProxDgdIter twoNodeGraph twoNodeLazyMatrix (wminL / 1)
          witnessSmooth witnessNonIdReg altActiveSet delayedThenCyclicTimestamp x₀ k - xStar) ≤
          (Real.sqrt (1 - 1 * wminL / 1)) ^ (k / 3) * blockMaxNorm (x₀ - xStar)) ∧
      ∀ xStar : NetState 2 1,
        proxDgdOp twoNodeLazyMatrix (wminL / 1) witnessSmooth witnessNonIdReg xStar = xStar →
        ∀ i, ‖xStar i - avgNode xStar‖ ≤ C₁L * Real.sqrt (wminL / (1 * (1 - βL)))) ∧
    (∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ xStar : NetState 2 1,
      proxDgdOp twoNodeLazyMatrix (wminL / 1) witnessSmooth witnessNonIdReg xStar = xStar →
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧
      ∀ i, ‖xStar i - avgNode xStar‖ ≤ C₂ * (wminL / (1 * (1 - βL)))) ∧
    (∃ zOpt : LocalSpace 1, zOpt ≠ 0 ∧
      IsMinOn (consensusObj witnessSmooth witnessIdReg) Set.univ zOpt ∧
      ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ xStar : NetState 2 1,
        proxDgdOp twoNodeLazyMatrix (wminL / 1) witnessSmooth witnessIdReg xStar = xStar →
        xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ consensusProj xStar ≠ 0 ∧
        (∀ i, ‖xStar i - avgNode xStar‖ ≤ C₃ * (wminL / (1 * (1 - βL)))) ∧
        netObj witnessSmooth witnessIdReg (consensusProj xStar) ≤
          (optVal witnessSmooth witnessIdReg zOpt : EReal) +
          (((wminL / (1 * (1 - βL)) + 1 * (wminL / 1) ^ 2 / (2 * (1 - βL) ^ 2)) * C₃ ^ 2 : ℝ) :
            EReal)) ∧
    (∃ xStar : NetState 2 1,
      proxDgdOp twoNodeMetroMatrix 1 witnessSmooth witnessIdReg xStar = xStar ∧
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      (∀ y, proxDgdOp twoNodeMetroMatrix 1 witnessSmooth witnessIdReg y = y → y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdIter twoNodeGraph twoNodeMetroMatrix 1 witnessSmooth
        witnessIdReg altActiveSet delayedThenCyclicTimestamp γ x₀) Filter.atTop (nhds xStar)) ∧
    (∃ xStar : NetState 2 1,
      proxDgdOp twoNodeMetroMatrix 1 witnessSmooth witnessNonIdReg xStar = xStar ∧
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      (∀ y, proxDgdOp twoNodeMetroMatrix 1 witnessSmooth witnessNonIdReg y = y → y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdIter twoNodeGraph twoNodeMetroMatrix 1 witnessSmooth
        witnessNonIdReg altActiveSet delayedThenCyclicTimestamp γ x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, blockMaxNorm (asyncAdaptProxDgdIter twoNodeGraph twoNodeMetroMatrix 1 witnessSmooth
        witnessNonIdReg altActiveSet delayedThenCyclicTimestamp γ x₀ k - xStar) ≤
        (adaptStepRate 1 γmin (fun _ ↦ 1)) ^ (k / 3) * blockMaxNorm (x₀ - xStar)) ∧
    (∃ xStar : NetState 2 1,
      proxDgdOp twoNodeMetroMatrix 1 witnessSmooth (fun _ _ ↦ 0) xStar = xStar ∧
      xStar ≠ 0 ∧ xStar 0 ≠ xStar 1 ∧ avgNode xStar ≠ 0 ∧ consensusProj xStar ≠ 0 ∧
      (∀ y, proxDgdOp twoNodeMetroMatrix 1 witnessSmooth (fun _ _ ↦ 0) y = y → y = xStar) ∧
      Filter.Tendsto (asyncAdaptProxDgdLiteralIter twoNodeGraph twoNodeMetroMatrix 1 witnessSmooth
        (fun _ _ ↦ 0) altActiveSet delayedThenCyclicTimestamp γ x₀) Filter.atTop (nhds xStar) ∧
      ∀ k : ℕ, blockMaxNorm (asyncAdaptProxDgdLiteralIter twoNodeGraph twoNodeMetroMatrix 1
        witnessSmooth (fun _ _ ↦ 0) altActiveSet delayedThenCyclicTimestamp γ x₀ k - xStar) ≤
        (adaptStepRate 1 γmin (fun _ ↦ 1)) ^ (k / 3) * blockMaxNorm (x₀ - xStar)) ∧
    (∀ i : Fin 2, ∃ m : ℕ,
      let γbt := backtrackUpdate twoNodeMetroMatrix 1 witnessSmooth witnessNonIdReg i x₀ (1 / 2) 1 m
      let xNext := adaptProxDgdBlockStep twoNodeMetroMatrix 1 witnessSmooth witnessNonIdReg
        (fun _ ↦ γbt) x₀ i
      0 < min (1 : ℝ) ((1 / 2 : ℝ) / (2 * 1 * 1 + 1 - twoNodeMetroMatrix i i)) ∧
      min (1 : ℝ) ((1 / 2 : ℝ) / (2 * 1 * 1 + 1 - twoNodeMetroMatrix i i)) ≤ γbt ∧
      γbt ≤ 1 / (2 * 1 * localSecantLip witnessSmooth i (x₀ i) xNext + 1 -
        twoNodeMetroMatrix i i)) := by
  intro wminM wminL βM βL γ γmin
  obtain ⟨_, hG, hWm, hWl, hpNonId, hpId, hp0, hsc, hStronger, hIdStrong, hTA, hPA, hα, hγmin_pos,
    hγmin_le, _, hcondNonId, hcondId, hcondLit, hc0, hc1, hγ₀⟩ :=
    joint_nonvacuity_adaptStep_witness
  have hwM : wminM = 1 / 2 := by
    have h1 := metropolisMatrix_min_diag_eq twoNodeGraph
    have hdeg : ∀ i : Fin 2, twoNodeGraph.degree i = 1 := fun i ↦ by fin_cases i <;> decide
    have hsup : Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 2 ↦ (twoNodeGraph.degree i : ℝ)) = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by rw [hdeg i]; norm_num)
        ((Finset.le_sup' (fun i : Fin 2 ↦ (twoNodeGraph.degree i : ℝ))
          (Finset.mem_univ (0 : Fin 2))).trans' (by rw [hdeg 0]; norm_num))
    change wminM = _ at h1; rw [h1, hsup]; norm_num
  have hβM : βM = 0 := mixingBeta_metropolis_completeGraph (n := 2) le_rfl
  have hwL : wminL = 3 / 4 := by
    refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans (by
      rw [twoNodeLazyMatrix_def, lazyMatrix_apply, twoNodeMetroMatrix_apply,
        Matrix.one_apply_eq]; norm_num))
      (Finset.le_inf' _ _ fun i _ ↦ by
        rw [twoNodeLazyMatrix_def, lazyMatrix_apply, twoNodeMetroMatrix_apply,
          Matrix.one_apply_eq]; norm_num)
  have hβL_pos : 0 < βL := mixingBeta_pos_of_posDef le_rfl hWl posDef_twoNodeLazyMatrix
  have hβL_lt : βL < 1 := mixingBeta_lt_one le_rfl hG hWl
  have hmono_gap := topology_gap_mono (by rw [hwM]; norm_num : 0 ≤ wminM)
    (by rw [hwM, hwL]; norm_num : wminM ≤ wminL)
    (by rw [hβM]; exact hβL_pos.le : βM ≤ βL) hβL_lt one_pos
  have hanti_rate := proxDgdRate_midpoint_antitone one_pos zero_le_one
    (by rw [hwM, hwL]; norm_num : wminM ≤ wminL)
  obtain ⟨⟨C₁, hC₁, htop₁⟩, htop₂, _⟩ :=
    proxDgd_topology_gap_midpoint (by decide) hG one_pos one_pos le_rfl hpNonId hsc
  obtain ⟨hstepM, hrateM, hnnM, hltM, hpaM, hgapM⟩ := htop₁ twoNodeMetroMatrix hWm
  obtain ⟨xM, hxM, hxM_uniq, hbdM⟩ := hpaM hPA x₀
  have hndM := proxDgd_nonId_nondeg hWm (by change 0 < wminM / 1; rw [hwM]; norm_num) hxM
  obtain ⟨hstepL, hrateL, hnnL, hltL, hpaL, hgapL⟩ := htop₁ twoNodeLazyMatrix hWl
  obtain ⟨xL, hxL, hxL_uniq, hbdL⟩ := hpaL hPA x₀
  have hndL := proxDgd_nonId_nondeg hWl (by change 0 < wminL / 1; rw [hwL]; norm_num) hxL
  obtain ⟨C₂, hC₂, hgap₂⟩ := htop₂ hStronger
  obtain ⟨zOptId, _, hzOptId⟩ := hpId.opt_nonempty
  have hzOptId_ne := zOpt_ne_zero_of_bound (a := fun _ ↦ 1) (by norm_num) witnessIdReg_coeff hzOptId
  obtain ⟨_, _, htop₃⟩ :=
    proxDgd_topology_gap_midpoint (by decide) hG one_pos one_pos le_rfl hpId hsc
  obtain ⟨C₃, hC₃, hgap₃⟩ := htop₃ hIdStrong hzOptId
  obtain ⟨xId, hxId, hxId_uniq, hlimId⟩ := tendsto_asyncAdaptProxDgdIter_of_totalAsync (by decide)
    hG hWm hpId hsc hTA hα hγmin_pos hγmin_le x₀ (hcondId x₀)
  obtain ⟨xNon, hxNon, hxNon_uniq, hlimNon, hrateNon⟩ :=
    tendsto_and_norm_asyncAdaptProxDgdIter_sub_le_of_partialAsync (by decide) hG hWm hpNonId hsc hPA
      hα hγmin_pos hγmin_le x₀ (hcondNonId x₀)
  obtain ⟨xLit, hxLit, hxLit_uniq, hlimLit, hrateLit⟩ :=
    tendsto_and_norm_asyncAdaptProxDgdLiteralIter_zeroReg (by decide) hG hWm hp0 hsc hPA hα
      hγmin_pos hγmin_le x₀ (hcondLit x₀)
  have hndId := proxDgd_id_nondeg hWm one_pos hxId
  have hndNon := proxDgd_nonId_nondeg hWm one_pos hxNon
  have hndLit := proxDgd_zero_nondeg hWm one_pos hxLit
  exact ⟨⟨hwM, hβM, hwL, hβL_pos, hβL_lt, hmono_gap, hanti_rate⟩,
    ⟨C₁, hC₁, hstepM, hrateM, hnnM, hltM,
      ⟨xM, hxM, hndM.1, hndM.2.1, hndM.2.2.2.1, hxM_uniq, hbdM⟩, hgapM⟩,
    ⟨C₁, hC₁, hstepL, hrateL, hnnL, hltL,
      ⟨xL, hxL, hndL.1, hndL.2.1, hndL.2.2.2.1, hxL_uniq, hbdL⟩, hgapL⟩,
    ⟨C₂, hC₂, fun xStar hxStar ↦
      let hnd := proxDgd_nonId_nondeg hWl (by rw [hwL]; norm_num) hxStar
      ⟨hnd.1, hnd.2.1, hgap₂ twoNodeLazyMatrix hWl xStar hxStar⟩⟩,
    ⟨zOptId, hzOptId_ne, hzOptId, C₃, hC₃, fun xStar hxStar ↦
      let hnd := proxDgd_id_nondeg hWl (by rw [hwL]; norm_num) hxStar
      let hg := hgap₃ twoNodeLazyMatrix hWl xStar hxStar
      ⟨hnd.1, hnd.2.1, hnd.2.2.2.1, hg.1, hg.2⟩⟩,
    ⟨xId, hxId, hndId.1, hndId.2.1, hndId.2.2.1, hndId.2.2.2.1, hxId_uniq, hlimId⟩,
    ⟨xNon, hxNon, hndNon.1, hndNon.2.1, hndNon.2.2.1, hndNon.2.2.2.1, hxNon_uniq, hlimNon,
      hrateNon⟩,
    ⟨xLit, hxLit, hndLit.1, hndLit.2.1, hndLit.2.2.1, hndLit.2.2.2.1, hxLit_uniq, hlimLit,
      hrateLit⟩,
    fun i ↦ exists_backtrack_adaptStepCond (by decide) hG hWm hα hpNonId i x₀ hc0 hc1 hγ₀⟩

end Papers.arxiv_2312_06508
