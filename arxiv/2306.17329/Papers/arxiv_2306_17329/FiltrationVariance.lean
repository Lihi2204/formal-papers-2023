module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sakshi Arya, Bharath K. Sriperumbudur,
   "Kernel $ε$-Greedy for Multi-Armed Bandits with Covariates", arXiv:2306.17329,
   https://arxiv.org/abs/2306.17329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2306_17329.FiltrationExpectations

/-!
# Filtration Variance Bounds for Covariance Deviation and IPW Noise

This module proves the martingale/filtration $L^2$ variance bounds and square-integrability from
Sections 7.1 and 7.2 of Arya and Sriperumbudur, *Kernel $\epsilon$-Greedy for Multi-Armed Bandits
with Covariates*, directly from `IsEpsGreedyMABCFiltration` under standard Lean axioms (with zero
expectation or variance callbacks):

* `IsEpsGreedyMABCFiltration.integrable_sq_hilbertSchmidtNorm_covDeviationOp`,
  `IsEpsGreedyMABCFiltration.integral_sq_hilbertSchmidtNorm_covDeviationOp_le`: integrability and
  variance bound for $\|B_t\|_{HS}^2$ (Section 7.1).
* `IsEpsGreedyMABCFiltration.integrable_sq_norm_covDeviationOp`,
  `IsEpsGreedyMABCFiltration.integral_sq_norm_covDeviationOp_le`: integrability and variance bound
  for $\|B_t\|^2$ via $\|B_t\| \le \|B_t\|_{HS}$.
* `IsEpsGreedyMABCFiltration.integrable_sq_norm_resolventSqrt_ipwNoiseVec`,
  `IsEpsGreedyMABCFiltration.integral_sq_norm_resolventSqrt_ipwNoiseVec_le`: square-integrability
  and martingale-orthogonality variance bound for
  $\|(\Sigma + \lambda I)^{-1/2} \frac{1}{t}\sum_{s=1}^t \hat{\tau}_{s,i} e_s k(\cdot, X_s)\|^2$
  (Section 7.2).

## Source correspondence

* Section 7.1 (`\label{eq: B_t_eq1}`–`\label{eq: EBt_HS_sq}`):
  `IsEpsGreedyMABCFiltration.integral_sq_hilbertSchmidtNorm_covDeviationOp_le`,
  `IsEpsGreedyMABCFiltration.integral_sq_norm_covDeviationOp_le`.
* Section 7.2 (`\label{eq: part2_term1_case1_bound}`–`\label{Eq:tempu}`):
  `IsEpsGreedyMABCFiltration.integral_sq_norm_resolventSqrt_ipwNoiseVec_le`.
-/

public section

open Filter Topology TopologicalSpace MeasureTheory ProbabilityTheory ContinuousLinearMap
  InnerProductSpace Set
open scoped InnerProductSpace RealInnerProductSpace InnerProduct ENNReal NNReal

namespace Papers.arxiv_2306_17329

private theorem indepFun_pair_of_indep
    {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} (mPast : MeasurableSpace Ω) (hmPast : mPast ≤ m₀)
    {w : Ω → ℝ} {v : Ω → H} {Y_cov : Ω → X}
    (hw_meas : Measurable[mPast] w) (hv_sm : StronglyMeasurable[mPast] v)
    (hindep : Indep mPast (MeasurableSpace.comap Y_cov inferInstance) μ) :
    @Measurable Ω (ℝ × H) m₀ _ (fun ω ↦ (w ω, v ω)) ∧
      @IndepFun Ω (ℝ × H) X m₀ _ _ (fun ω ↦ (w ω, v ω)) Y_cov μ := by
  have hZ : Measurable[mPast] (fun ω ↦ (w ω, v ω)) := hw_meas.prodMk hv_sm.measurable
  exact ⟨hZ.mono hmPast le_rfl, indep_of_indep_of_le_left hindep (measurable_iff_comap_le.mp hZ)⟩

private theorem integral_indep_prod_quad_eq
    {Ω X H : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ]
    [SeparableSpace H] [MeasurableSpace H] [BorelSpace H]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hFeat : ∀ f : H, Measurable (fun x : X ↦ f x))
    {w : Ω → ℝ} {v : Ω → H} {Y_cov : Ω → X}
    (hZ_meas : Measurable (fun ω ↦ (w ω, v ω))) (hY_meas : Measurable Y_cov)
    (hInd : IndepFun (fun ω ↦ (w ω, v ω)) Y_cov μ) {SigmaCov : H →L[ℝ] H}
    (hexp : ∀ f g : H, (∫ ω, f (Y_cov ω) * g (Y_cov ω) ∂μ) = ⟪SigmaCov f, g⟫_ℝ)
    {κ lam : ℝ} (hκ : IsBoundedRKHS H κ) {R : H →L[ℝ] H} (hR_sa : IsSelfAdjoint R)
    {Mw Mv : ℝ} (hMw : 0 ≤ Mw) (hMv : 0 ≤ Mv)
    (hw_bdd : ∀ ω, |w ω| ≤ Mw) (hv_bdd : ∀ ω, ‖v ω‖ ≤ Mv)
    (hOuter : (∫ ω, w ω * ⟪(R ∘L SigmaCov ∘L R) (v ω), v ω⟫_ℝ ∂μ) =
      effectiveDimTwo SigmaCov lam) :
    (∫ ω, w ω * ⟪R (rkhsFeature H (Y_cov ω)), v ω⟫_ℝ ^ 2 ∂μ) =
      effectiveDimTwo SigmaCov lam := by
  let Z : Ω → ℝ × H := fun ω ↦ (w ω, v ω)
  let Φ : (ℝ × H) × X → ℝ := fun p ↦
    if |p.1.1| ≤ Mw ∧ ‖p.1.2‖ ≤ Mv then p.1.1 * ⟪R (rkhsFeature H p.2), p.1.2⟫_ℝ ^ 2 else 0
  have hRx_meas : Measurable (fun x : X ↦ R (rkhsFeature H x)) :=
    (stronglyMeasurable_op_rkhsFeature hFeat measurable_id R).measurable
  have hΦ_meas : Measurable Φ := by
    have hcond : MeasurableSet {p : (ℝ × H) × X | |p.1.1| ≤ Mw ∧ ‖p.1.2‖ ≤ Mv} :=
      ((continuous_abs.measurable.comp (measurable_fst.comp measurable_fst))
        measurableSet_Iic).inter
        ((continuous_norm.measurable.comp (measurable_snd.comp measurable_fst)) measurableSet_Iic)
    have hval :
        Measurable (fun p : (ℝ × H) × X ↦ p.1.1 * ⟪R (rkhsFeature H p.2), p.1.2⟫_ℝ ^ 2) :=
      (measurable_fst.comp measurable_fst).mul
        ((continuous_inner.measurable.comp
          ((hRx_meas.comp measurable_snd).prodMk (measurable_snd.comp measurable_fst))).pow_const 2)
    exact Measurable.ite hcond hval measurable_const
  have hΦ_bdd : ∀ p : (ℝ × H) × X, |Φ p| ≤ Mw * (‖R‖ * Real.sqrt κ * Mv) ^ 2 := fun p ↦ by
    dsimp [Φ]; split_ifs with hp
    · rw [abs_mul, abs_pow]
      have hinner_le : |⟪R (rkhsFeature H p.2), p.1.2⟫_ℝ| ≤ ‖R‖ * Real.sqrt κ * Mv := by
        calc |⟪R (rkhsFeature H p.2), p.1.2⟫_ℝ|
            ≤ ‖R (rkhsFeature H p.2)‖ * ‖p.1.2‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖R‖ * ‖rkhsFeature H p.2‖) * Mv :=
              mul_le_mul (R.le_opNorm _) hp.2 (norm_nonneg _) (by positivity)
          _ ≤ (‖R‖ * Real.sqrt κ) * Mv :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (hκ.norm_rkhsFeature_le_sqrt p.2) (norm_nonneg R)) hMv
      exact mul_le_mul hp.1 (pow_le_pow_left₀ (abs_nonneg _) hinner_le 2) (sq_nonneg _) hMw
    · rw [abs_zero]; positivity
  have hmap_eq : Measure.map (fun ω ↦ (Z ω, Y_cov ω)) μ =
      (Measure.map Z μ).prod (Measure.map Y_cov μ) :=
    (indepFun_iff_map_prod_eq_prod_map_map hZ_meas.aemeasurable hY_meas.aemeasurable).mp hInd
  have hIsProbZ : IsProbabilityMeasure (Measure.map Z μ) :=
    (Measure.isProbabilityMeasure_map_iff hZ_meas.aemeasurable).mpr inferInstance
  have hIsProbY : IsProbabilityMeasure (Measure.map Y_cov μ) :=
    (Measure.isProbabilityMeasure_map_iff hY_meas.aemeasurable).mpr inferInstance
  have hΦ_int : Integrable Φ ((Measure.map Z μ).prod (Measure.map Y_cov μ)) :=
    Integrable.of_bound hΦ_meas.aestronglyMeasurable _ (Eventually.of_forall fun p ↦ by
      rw [Real.norm_eq_abs]; exact hΦ_bdd p)
  have hΦ_val : ∀ ω, w ω * ⟪R (rkhsFeature H (Y_cov ω)), v ω⟫_ℝ ^ 2 = Φ (Z ω, Y_cov ω) :=
    fun ω ↦ by
      dsimp [Φ, Z]; exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw_bdd ω, hv_bdd ω⟩ h).symm
  simp_rw [hΦ_val]
  have hstep1 : (∫ ω, Φ (Z ω, Y_cov ω) ∂μ) =
      ∫ z, (∫ x, Φ (z, x) ∂Measure.map Y_cov μ) ∂Measure.map Z μ := by
    rw [← integral_map (hZ_meas.prodMk hY_meas).aemeasurable hΦ_meas.aestronglyMeasurable,
      hmap_eq, integral_prod Φ hΦ_int]
  have houter_meas : AEStronglyMeasurable (fun z ↦ ∫ x, Φ (z, x) ∂Measure.map Y_cov μ)
      (Measure.map Z μ) := hΦ_int.integral_prod_left.aestronglyMeasurable
  rw [hstep1, integral_map hZ_meas.aemeasurable houter_meas]
  have hinner_eq : ∀ ω', (∫ x, Φ (Z ω', x) ∂Measure.map Y_cov μ) =
      w ω' * ⟪(R ∘L SigmaCov ∘L R) (v ω'), v ω'⟫_ℝ := fun ω' ↦ by
    have hmeas_x : AEStronglyMeasurable (fun x : X ↦ Φ (Z ω', x)) (Measure.map Y_cov μ) :=
      (hΦ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    rw [integral_map hY_meas.aemeasurable hmeas_x]
    have hpt : ∀ ω'', Φ (Z ω', Y_cov ω'') =
        w ω' * ((R (v ω')) (Y_cov ω'') * (R (v ω')) (Y_cov ω'')) := fun ω'' ↦ by
      dsimp [Φ, Z]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hw_bdd ω', hv_bdd ω'⟩ h,
        ← adjoint_inner_right R (rkhsFeature H (Y_cov ω'')) (v ω'),
        isSelfAdjoint_iff'.mp hR_sa, rkhsFeature_inner, sq]
    simp_rw [hpt, integral_const_mul, hexp (R (v ω')) (R (v ω'))]
    have hW_eq : ⟪SigmaCov (R (v ω')), R (v ω')⟫_ℝ = ⟪(R ∘L SigmaCov ∘L R) (v ω'), v ω'⟫_ℝ := by
      nth_rw 2 [← isSelfAdjoint_iff'.mp hR_sa]; rw [adjoint_inner_right R]; rfl
    rw [hW_eq]
  dsimp only [Z] at hinner_eq
  simp_rw [hinner_eq]
  exact hOuter

/-- Distributivity of $(\Sigma + \lambda I)^{-1/2}$ over the IPW noise vector. -/
theorem resolventSqrt_ipwNoiseVec_eq {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] (SigmaCov : H →L[ℝ] H) (lam : ℝ)
    {t : ℕ} (X_cov : Fin t → X) (w e : Fin t → ℝ) :
    resolventSqrt SigmaCov lam (ipwNoiseVec H X_cov w e) = (1 / (t : ℝ)) •
      ∑ s : Fin t, (w s * e s) • resolventSqrt SigmaCov lam (rkhsFeature H (X_cov s)) := by
  simp only [ipwNoiseVec_def, map_smul, map_sum]

private theorem norm_resolventSqrt_rkhsFeature_sq_eq {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) {lam : ℝ} (hlam : 0 < lam) (x : X) :
    ‖resolventSqrt SigmaCov lam (rkhsFeature H x)‖ ^ 2 =
      ⟪resolventOp SigmaCov lam (rkhsFeature H x), rkhsFeature H x⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, ← adjoint_inner_right (resolventSqrt SigmaCov lam),
    isSelfAdjoint_iff'.mp (isSelfAdjoint_resolventSqrt SigmaCov lam), ← comp_apply,
    resolventSqrt_comp_resolventSqrt hSigma hlam, real_inner_comm]

private theorem norm_resolventSqrt_rkhsFeature_sq_le {H X : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H X ℝ] {SigmaCov : H →L[ℝ] H}
    (hSigma : 0 ≤ SigmaCov) {κ lam : ℝ} (hκ : IsBoundedRKHS H κ) (hlam : 0 < lam) (x : X) :
    ‖resolventSqrt SigmaCov lam (rkhsFeature H x)‖ ^ 2 ≤ ‖resolventOp SigmaCov lam‖ * κ := by
  rw [norm_resolventSqrt_rkhsFeature_sq_eq hSigma hlam x]
  refine (real_inner_le_norm _ _).trans ?_
  calc ‖resolventOp SigmaCov lam (rkhsFeature H x)‖ * ‖rkhsFeature H x‖
      ≤ (‖resolventOp SigmaCov lam‖ * ‖rkhsFeature H x‖) * ‖rkhsFeature H x‖ :=
        mul_le_mul_of_nonneg_right ((resolventOp SigmaCov lam).le_opNorm _) (norm_nonneg _)
    _ = ‖resolventOp SigmaCov lam‖ * ‖rkhsFeature H x‖ ^ 2 := by ring
    _ ≤ ‖resolventOp SigmaCov lam‖ * κ :=
        mul_le_mul_of_nonneg_left (hκ.norm_rkhsFeature_sq_le x) (norm_nonneg _)

section FiltrationVarianceBounds

variable {Ω X : Type*} [m₀ : MeasurableSpace Ω] [MeasurableSpace X]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [RKHS ℝ H X ℝ]
variable {L T : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {ℱ : Filtration (Fin (T + 1)) m₀}
variable {X_cov : Fin T → Ω → X} {π : Fin T → Ω → Fin L → ℝ}
variable {A aHat : Fin T → Ω → Fin L} {ε : Fin T → ℝ} {e : Fin T → Ω → ℝ}
variable {SigmaCov : H →L[ℝ] H} {σSq : ℝ}

/-- Under `IsMABCFiltration` with $T > 0$, the conditional noise variance upper bound $\sigma^2$
is automatically nonnegative. -/
theorem IsMABCFiltration.sigmaSq_nonneg
    (h : IsMABCFiltration μ ℱ X_cov π aHat e SigmaCov σSq) (hT : 0 < T) : 0 ≤ σSq := by
  let s₀ : Fin T := ⟨0, hT⟩
  have h0 : 0 ≤ᵐ[μ] μ[fun ω ↦ (e s₀ ω) ^ 2 | stepArmSigmaAlg ℱ X_cov aHat s₀] :=
    condExp_nonneg (Eventually.of_forall fun ω ↦ sq_nonneg (e s₀ ω))
  obtain ⟨ω, hω0, hω1⟩ := (h0.and (h.condExp_noise_sq_le s₀)).exists
  exact hω0.trans hω1

private theorem integral_ipwWeight_sq_mul_norm_resolventSqrt_sq_le [SeparableSpace H]
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) (s : Fin T) (i : Fin L) {lam : ℝ} (hlam : 0 < lam) :
    let w : Ω → ℝ := fun ω ↦ ipwWeight (epsGreedyPropensity L (ε s) (A s ω)) (aHat s ω) i
    let v : Ω → H := fun ω ↦ resolventSqrt SigmaCov lam (rkhsFeature H (X_cov s ω))
    Integrable (fun ω ↦ w ω ^ 2 * ‖v ω‖ ^ 2) μ ∧
      (∫ ω, w ω ^ 2 * ‖v ω‖ ^ 2 ∂μ) ≤ (((L : ℝ) - 1) / ε s) * effectiveDimOne SigmaCov lam := by
  intro w v
  have hεs := h.eps_pos s
  have hm := stepCovSigmaAlg_le ℱ (h.base.cov_measurable s)
  have hw_nonneg : ∀ ω, 0 ≤ w ω := fun ω ↦ h.base.ipwWeight_nonneg s i ω
  have hw_bdd : ∀ ω, w ω ≤ ((L : ℝ) - 1) / ε s := fun ω ↦
    ipwWeight_le_of_epsGreedy h.two_le_arms hεs (h.eps_le s) (A s ω) (aHat s ω) i
  have hv_sq : ∀ ω, ‖v ω‖ ^ 2 =
      ⟪resolventOp SigmaCov lam (rkhsFeature H (X_cov s ω)), rkhsFeature H (X_cov s ω)⟫_ℝ :=
    fun ω ↦ norm_resolventSqrt_rkhsFeature_sq_eq hSigma hlam (X_cov s ω)
  have hv_bdd : ∀ ω, ‖v ω‖ ^ 2 ≤ ‖resolventOp SigmaCov lam‖ * κ := fun ω ↦
    norm_resolventSqrt_rkhsFeature_sq_le hSigma hκ hlam (X_cov s ω)
  have hsm_v : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s] (fun ω ↦ ‖v ω‖ ^ 2) :=
    ((stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
      (measurable_cov_stepCovSigmaAlg ℱ X_cov s) (resolventSqrt SigmaCov lam)).norm).pow 2
  have hw_meas : Measurable w := (h.base.measurable_ipwWeight s i).mono (ℱ.le s.succ) le_rfl
  have hvw_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2 * w ω ^ 2) μ := by
    refine Integrable.of_bound
      ((hsm_v.mono hm).aestronglyMeasurable.mul (hw_meas.pow_const 2).aestronglyMeasurable)
      ((‖resolventOp SigmaCov lam‖ * κ) * (((L : ℝ) - 1) / ε s) ^ 2)
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact mul_le_mul (hv_bdd ω) (pow_le_pow_left₀ (hw_nonneg ω) (hw_bdd ω) 2) (sq_nonneg _)
      (mul_nonneg (norm_nonneg _) hκ.kappa_nonneg)
  have hwv_int : Integrable (fun ω ↦ w ω ^ 2 * ‖v ω‖ ^ 2) μ := by
    simpa only [mul_comm] using hvw_int
  have hw2_int : Integrable (fun ω ↦ w ω ^ 2) μ :=
    Integrable.of_bound (hw_meas.pow_const 2).aestronglyMeasurable ((((L : ℝ) - 1) / ε s) ^ 2)
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hw_nonneg ω) (hw_bdd ω) 2)
  have hv_int : Integrable (fun ω ↦ ‖v ω‖ ^ 2) μ :=
    Integrable.of_bound (hsm_v.mono hm).aestronglyMeasurable (‖resolventOp SigmaCov lam‖ * κ)
      (Eventually.of_forall fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hv_bdd ω)
  have hcond_le : μ[fun ω ↦ ‖v ω‖ ^ 2 * w ω ^ 2 | stepCovSigmaAlg ℱ X_cov s] ≤ᵐ[μ]
      fun ω ↦ (((L : ℝ) - 1) / ε s) * ‖v ω‖ ^ 2 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hsm_v hvw_int hw2_int,
      h.condExp_ipwWeight_sq_le s i] with ω h1 h2
    change μ[(fun ω' ↦ ‖v ω'‖ ^ 2) * (fun ω' ↦ w ω' ^ 2) | stepCovSigmaAlg ℱ X_cov s] ω ≤ _
    rw [h1, Pi.mul_apply, mul_comm]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
  have hv_exp : (∫ ω, ‖v ω‖ ^ 2 ∂μ) = effectiveDimOne SigmaCov lam := by
    simp_rw [hv_sq]
    exact integral_inner_resolventOp_rkhsFeature_eq_effectiveDimOne h.base.feat_measurable
      ((h.base.cov_measurable s).mono (ℱ.le s.succ) le_rfl) hSigma hTr (h.base.cov_exp s)
      hκ hlam
  refine ⟨hwv_int, ?_⟩
  calc (∫ ω, w ω ^ 2 * ‖v ω‖ ^ 2 ∂μ)
      = ∫ ω, μ[fun ω' ↦ ‖v ω'‖ ^ 2 * w ω' ^ 2 | stepCovSigmaAlg ℱ X_cov s] ω ∂μ := by
        simp_rw [mul_comm (w _ ^ 2)]; exact (integral_condExp hm).symm
    _ ≤ ∫ ω, (((L : ℝ) - 1) / ε s) * ‖v ω‖ ^ 2 ∂μ :=
        integral_mono_ae integrable_condExp (hv_int.const_mul _) hcond_le
    _ = (((L : ℝ) - 1) / ε s) * effectiveDimOne SigmaCov lam := by
        rw [integral_const_mul, hv_exp]

/-! ### 1. Section 7.1 covariance-deviation variance bounds -/

private theorem covDeviationOp_hsNorm_sq_integrable_and_le [SeparableSpace H]
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L)
    {lam : ℝ} (hlam : 0 < lam) :
    let B : Ω → H →L[ℝ] H := fun ω ↦ covDeviationOp
      (empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
          (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i))
      SigmaCov lam
    Integrable (fun ω ↦ (B ω).hilbertSchmidtNorm ^ 2) μ ∧
      (∫ ω, (B ω).hilbertSchmidtNorm ^ 2 ∂μ) ≤
        (1 / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
          effectiveDimOne SigmaCov lam * (‖resolventOp SigmaCov lam‖ * κ) := by
  intro B
  have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast h.two_le_arms]
  let R := resolventSqrt SigmaCov lam
  let W := R ∘L SigmaCov ∘L R
  let w : Fin t → Ω → ℝ := fun s ω ↦
    ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω))
      (aHat (Fin.castLE ht_le s) ω) i
  let v : Fin t → Ω → H := fun s ω ↦ R (rkhsFeature H (X_cov (Fin.castLE ht_le s) ω))
  have hw_nonneg : ∀ s ω, 0 ≤ w s ω := fun s ω ↦ h.base.ipwWeight_nonneg _ i ω
  have hw_bdd : ∀ s ω, w s ω ≤ ((L : ℝ) - 1) / ε (Fin.castLE ht_le s) := fun s ω ↦
    ipwWeight_le_of_epsGreedy h.two_le_arms (h.eps_pos _) (h.eps_le _) _ _ i
  have hR_sa : IsSelfAdjoint R := isSelfAdjoint_resolventSqrt SigmaCov lam
  have hv_bdd : ∀ s ω, ‖v s ω‖ ^ 2 ≤ ‖resolventOp SigmaCov lam‖ * κ := fun s ω ↦
    norm_resolventSqrt_rkhsFeature_sq_le hSigma hκ hlam (X_cov (Fin.castLE ht_le s) ω)
  have hW_bdd : ∀ s ω, |⟪W (v s ω), v s ω⟫_ℝ| ≤ ‖W‖ * (‖resolventOp SigmaCov lam‖ * κ) :=
    fun s ω ↦
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_right (W.le_opNorm _) (norm_nonneg _)).trans
          (by rw [mul_assoc, ← sq]; exact mul_le_mul_of_nonneg_left (hv_bdd s ω) (norm_nonneg W)))
  have hlin_int : ∀ s : Fin t, Integrable (fun ω ↦ w s ω * ⟪W (v s ω), v s ω⟫_ℝ) μ := fun s ↦ by
    let s' := Fin.castLE ht_le s
    have hsm : StronglyMeasurable[m₀] (fun ω ↦ w s ω * ⟪W (v s ω), v s ω⟫_ℝ) :=
      (((h.base.measurable_ipwWeight s' i).mono (ℱ.le s'.succ) le_rfl).stronglyMeasurable).mul
        ((W.continuous.comp_stronglyMeasurable (stronglyMeasurable_op_rkhsFeature
          h.base.feat_measurable ((h.base.cov_measurable s').mono (ℱ.le s'.succ) le_rfl) R)).inner
          (stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
            ((h.base.cov_measurable s').mono (ℱ.le s'.succ) le_rfl) R))
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((((L : ℝ) - 1) / ε s') * (‖W‖ * (‖resolventOp SigmaCov lam‖ * κ)))
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nonneg s ω)]
    exact mul_le_mul (hw_bdd s ω) (hW_bdd s ω) (abs_nonneg _) (div_nonneg hL1 (h.eps_pos s').le)
  have hlin_val : ∀ s : Fin t,
      (∫ ω, w s ω * ⟪W (v s ω), v s ω⟫_ℝ ∂μ) = effectiveDimTwo SigmaCov lam := fun s ↦ by
    let s' := Fin.castLE ht_le s
    have hgm : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s'] (fun ω ↦ ⟪W (v s ω), v s ω⟫_ℝ) :=
      have hv_sc := stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
        (measurable_cov_stepCovSigmaAlg ℱ X_cov s') R
      (W.continuous.comp_stronglyMeasurable hv_sc).inner hv_sc
    rw [h.base.integral_ipwWeight_mul_of_stronglyMeasurable s' i hgm
      (C := ‖W‖ * (‖resolventOp SigmaCov lam‖ * κ)) (fun ω ↦ hW_bdd s ω)]
    exact integral_inner_whitened_rkhsFeature_eq_effectiveDimTwo h.base.feat_measurable
      ((h.base.cov_measurable s').mono (ℱ.le s'.succ) le_rfl) hSigma hTr (h.base.cov_exp s')
      hκ hlam
  have hquad_int : ∀ s ℓ : Fin t,
      Integrable (fun ω ↦ w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2) μ := fun s ℓ ↦ by
    let s' := Fin.castLE ht_le s; let ℓ' := Fin.castLE ht_le ℓ
    have hsm : StronglyMeasurable[m₀] (fun ω ↦ w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2) := by
      have hws := ((h.base.measurable_ipwWeight s' i).mono (ℱ.le s'.succ) le_rfl).stronglyMeasurable
      have hwℓ := ((h.base.measurable_ipwWeight ℓ' i).mono (ℱ.le ℓ'.succ) le_rfl).stronglyMeasurable
      have hvs := stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
        ((h.base.cov_measurable s').mono (ℱ.le s'.succ) le_rfl) R
      have hvℓ := stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
        ((h.base.cov_measurable ℓ').mono (ℱ.le ℓ'.succ) le_rfl) R
      exact (hws.mul hwℓ).mul ((hvs.inner hvℓ).pow 2)
    refine Integrable.of_bound hsm.aestronglyMeasurable
      ((((L : ℝ) - 1) / ε s') * (((L : ℝ) - 1) / ε ℓ') *
        (‖resolventOp SigmaCov lam‖ * κ) ^ 2) (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (hw_nonneg s ω) (hw_nonneg ℓ ω)) (sq_nonneg _))]
    have hinner_sq : ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ≤ (‖resolventOp SigmaCov lam‖ * κ) ^ 2 := by
      have hcs : ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ≤ ‖v s ω‖ ^ 2 * ‖v ℓ ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v s ω) (v ℓ ω)) 2
        rwa [sq_abs, mul_pow] at h1
      exact hcs.trans ((mul_le_mul (hv_bdd s ω) (hv_bdd ℓ ω) (sq_nonneg _)
        (mul_nonneg (norm_nonneg _) hκ.kappa_nonneg)).trans_eq (sq _).symm)
    exact mul_le_mul (mul_le_mul (hw_bdd s ω) (hw_bdd ℓ ω) (hw_nonneg ℓ ω)
      (div_nonneg hL1 (h.eps_pos s').le)) hinner_sq (sq_nonneg _)
      (mul_nonneg (div_nonneg hL1 (h.eps_pos s').le) (div_nonneg hL1 (h.eps_pos ℓ').le))
  have hdiag_le : ∀ s : Fin t,
      (∫ ω, w s ω * w s ω * ⟪v s ω, v s ω⟫_ℝ ^ 2 ∂μ) ≤
        (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
          effectiveDimOne SigmaCov lam * (‖resolventOp SigmaCov lam‖ * κ) := fun s ↦ by
    let s' := Fin.castLE ht_le s
    obtain ⟨hdiag_int, hdiag_exp⟩ :=
      integral_ipwWeight_sq_mul_norm_resolventSqrt_sq_le h hSigma hTr hκ s' i hlam
    have hpt : ∀ ω, w s ω * w s ω * ⟪v s ω, v s ω⟫_ℝ ^ 2 ≤
        (w s ω ^ 2 * ‖v s ω‖ ^ 2) * (‖resolventOp SigmaCov lam‖ * κ) := fun ω ↦ by
      rw [← sq, real_inner_self_eq_norm_sq, sq (‖v s ω‖ ^ 2), mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hv_bdd s ω) (sq_nonneg _))
        (sq_nonneg _)
    calc (∫ ω, w s ω * w s ω * ⟪v s ω, v s ω⟫_ℝ ^ 2 ∂μ)
        ≤ ∫ ω, (w s ω ^ 2 * ‖v s ω‖ ^ 2) * (‖resolventOp SigmaCov lam‖ * κ) ∂μ :=
          integral_mono (hquad_int s s) (hdiag_int.mul_const _) hpt
      _ = (∫ ω, w s ω ^ 2 * ‖v s ω‖ ^ 2 ∂μ) * (‖resolventOp SigmaCov lam‖ * κ) :=
          integral_mul_const _ _
      _ ≤ ((((L : ℝ) - 1) / ε s') * effectiveDimOne SigmaCov lam) *
            (‖resolventOp SigmaCov lam‖ * κ) :=
          mul_le_mul_of_nonneg_right hdiag_exp (mul_nonneg (norm_nonneg _) hκ.kappa_nonneg)
  have hoff_lt : ∀ {ℓ s : Fin t}, ℓ < s →
      (∫ ω, w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ∂μ) = effectiveDimTwo SigmaCov lam := by
    intro ℓ s hlt
    let s' := Fin.castLE ht_le s; let ℓ' := Fin.castLE ht_le ℓ
    have hlt' : ℓ' < s' := hlt
    have hm_ℓs : ℱ ℓ'.succ ≤ ℱ s'.castSucc := filtration_succ_le_castSucc_of_lt ℱ hlt'
    have hm_s : ℱ ℓ'.succ ≤ stepCovSigmaAlg ℱ X_cov s' :=
      hm_ℓs.trans (filtration_castSucc_le_stepCovSigmaAlg ℱ X_cov s')
    let g : Ω → ℝ := fun ω ↦ w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2
    have hg_sm : StronglyMeasurable[stepCovSigmaAlg ℱ X_cov s'] g := by
      have hwℓ := ((h.base.measurable_ipwWeight ℓ' i).mono hm_s le_rfl).stronglyMeasurable
      have hvℓ := (stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
        (h.base.cov_measurable ℓ') R).mono hm_s
      have hvs := stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
        (measurable_cov_stepCovSigmaAlg ℱ X_cov s') R
      exact hwℓ.mul ((hvs.inner hvℓ).pow 2)
    have hmul_eq : (fun ω ↦ w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2) =
        fun ω ↦ w s ω * g ω := funext fun ω ↦ by dsimp [g]; ring
    rw [hmul_eq, h.base.integral_ipwWeight_mul_of_stronglyMeasurable s' i hg_sm
        (C := (((L : ℝ) - 1) / ε ℓ') * (‖resolventOp SigmaCov lam‖ * κ) ^ 2) fun ω ↦ by
      dsimp [g]
      rw [abs_mul, abs_of_nonneg (hw_nonneg ℓ ω), abs_sq]
      have hcs : ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ≤ ‖v s ω‖ ^ 2 * ‖v ℓ ω‖ ^ 2 := by
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (v s ω) (v ℓ ω)) 2
        rwa [sq_abs, mul_pow] at h1
      have hinner_sq : ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ≤ (‖resolventOp SigmaCov lam‖ * κ) ^ 2 :=
        hcs.trans ((mul_le_mul (hv_bdd s ω) (hv_bdd ℓ ω) (sq_nonneg _)
          (mul_nonneg (norm_nonneg _) hκ.kappa_nonneg)).trans_eq (sq _).symm)
      exact mul_le_mul (hw_bdd ℓ ω) hinner_sq (sq_nonneg _) (div_nonneg hL1 (h.eps_pos ℓ').le)]
    obtain ⟨hZ_meas, hZ_ind⟩ := @indepFun_pair_of_indep Ω X H m₀ _ _ (borel H)
      (@BorelSpace.mk H _ (borel H) rfl) μ
      (ℱ s'.castSucc) (ℱ.le s'.castSucc) (w ℓ) (v ℓ) (X_cov s')
      ((h.base.measurable_ipwWeight ℓ' i).mono hm_ℓs le_rfl)
      ((stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
        (h.base.cov_measurable ℓ') R).mono hm_ℓs)
      (h.base.cov_indep s')
    exact @integral_indep_prod_quad_eq Ω X H m₀ _ _ _ _ _ _ (borel H)
      (@BorelSpace.mk H _ (borel H) rfl) μ _
      h.base.feat_measurable (w ℓ) (v ℓ) (X_cov s') hZ_meas
      ((h.base.cov_measurable s').mono (ℱ.le s'.succ) le_rfl) hZ_ind
      SigmaCov (h.base.cov_exp s') κ lam hκ R hR_sa (((L : ℝ) - 1) / ε ℓ')
      (Real.sqrt (‖resolventOp SigmaCov lam‖ * κ))
      (div_nonneg hL1 (h.eps_pos ℓ').le) (Real.sqrt_nonneg _)
      (fun ω ↦ by rw [abs_of_nonneg (hw_nonneg ℓ ω)]; exact hw_bdd ℓ ω)
      (fun ω ↦ by
        rw [← Real.sqrt_sq (norm_nonneg (v ℓ ω))]; exact Real.sqrt_le_sqrt (hv_bdd ℓ ω))
      (hlin_val ℓ)
  have hoff_all : ∀ p ∈ (Finset.univ : Finset (Fin t)).offDiag,
      (∫ ω, w p.1 ω * w p.2 ω * ⟪v p.1 ω, v p.2 ω⟫_ℝ ^ 2 ∂μ) = effectiveDimTwo SigmaCov lam := by
    rintro ⟨s, ℓ⟩ hp
    rcases lt_trichotomy ℓ s with hlt | rfl | hgt
    · exact hoff_lt hlt
    · exact absurd rfl (Finset.mem_offDiag.mp hp).2.2
    · have heq : (fun ω ↦ w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2) =
          fun ω ↦ w ℓ ω * w s ω * ⟪v ℓ ω, v s ω⟫_ℝ ^ 2 := by
        ext ω; rw [mul_comm (w s ω) (w ℓ ω), real_inner_comm (v s ω) (v ℓ ω)]
      rw [heq]; exact hoff_lt hgt
  have hpoint : ∀ ω, (B ω).hilbertSchmidtNorm ^ 2 =
      effectiveDimTwo SigmaCov lam -
        2 * ((1 / (t : ℝ)) * ∑ s : Fin t, w s ω * ⟪W (v s ω), v s ω⟫_ℝ) +
        (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∑ ℓ : Fin t, w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 :=
    fun ω ↦ by
      have h0 := sq_hilbertSchmidtNorm_covDeviationOp_eq
        (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω) (fun s ↦ w s ω) hSigma hTr hlam
      dsimp only at h0
      have hv_eq : ∀ s : Fin t, R (rkhsFeature H (prefixFin ht_le (fun r ω' ↦ X_cov r ω') s ω)) =
          v s ω := fun s ↦ by simp only [v, prefixFin_apply]
      simp_rw [show ∀ s : Fin t, resolventSqrt SigmaCov lam
          (rkhsFeature H (prefixFin ht_le (fun r ω' ↦ X_cov r ω') s ω)) = v s ω from hv_eq] at h0
      exact h0
  have hL1_int : Integrable (fun ω ↦ effectiveDimTwo SigmaCov lam -
      2 * ((1 / (t : ℝ)) * ∑ s : Fin t, w s ω * ⟪W (v s ω), v s ω⟫_ℝ)) μ :=
    (integrable_const _).sub
      (((integrable_finsetSum Finset.univ fun s _ ↦ hlin_int s).const_mul _).const_mul 2)
  have hQ_int : Integrable (fun ω ↦ (1 / (t : ℝ) ^ 2) *
      ∑ s : Fin t, ∑ ℓ : Fin t, w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun s _ ↦
      integrable_finsetSum Finset.univ fun ℓ _ ↦ hquad_int s ℓ).const_mul _
  refine ⟨(hL1_int.add hQ_int).congr (Eventually.of_forall fun ω ↦ (hpoint ω).symm), ?_⟩
  simp_rw [hpoint]
  rw [integral_add hL1_int hQ_int, integral_sub (integrable_const _)
      (((integrable_finsetSum Finset.univ fun s _ ↦ hlin_int s).const_mul _).const_mul 2),
    MeasureTheory.integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun s _ ↦ hlin_int s]
  simp_rw [hlin_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hQ_eq : (∫ ω, ∑ s : Fin t, ∑ ℓ : Fin t, w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ∂μ) =
      ∑ s : Fin t, ∑ ℓ : Fin t, ∫ ω, w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ∂μ := by
    rw [integral_finsetSum Finset.univ fun s _ ↦ integrable_finsetSum Finset.univ fun ℓ _ ↦
      hquad_int s ℓ]
    exact Finset.sum_congr rfl fun s _ ↦ integral_finsetSum Finset.univ fun ℓ _ ↦ hquad_int s ℓ
  rw [integral_const_mul, hQ_eq,
    sum_double_eq_diag_add_offDiag (fun s ℓ ↦ ∫ ω, w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ ^ 2 ∂μ),
    Finset.sum_congr rfl hoff_all, Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card,
    Finset.card_univ, Fintype.card_fin, Nat.cast_sub (Nat.le_mul_self t), Nat.cast_mul]
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hcancel : effectiveDimTwo SigmaCov lam -
      2 * ((1 / (t : ℝ)) * ((t : ℝ) * effectiveDimTwo SigmaCov lam)) +
      (1 / (t : ℝ) ^ 2) * ((∑ s : Fin t, ∫ ω, w s ω * w s ω * ⟪v s ω, v s ω⟫_ℝ ^ 2 ∂μ) +
        ((t : ℝ) * (t : ℝ) - (t : ℝ)) * effectiveDimTwo SigmaCov lam) =
      (1 / (t : ℝ) ^ 2) * (∑ s : Fin t, ∫ ω, w s ω * w s ω * ⟪v s ω, v s ω⟫_ℝ ^ 2 ∂μ) -
        effectiveDimTwo SigmaCov lam / (t : ℝ) := by field_simp [ht_ne]; ring
  rw [hcancel]
  refine (sub_le_self _
    (div_nonneg (effectiveDimTwo_nonneg SigmaCov lam) (Nat.cast_nonneg t))).trans ?_
  calc (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∫ ω, w s ω * w s ω * ⟪v s ω, v s ω⟫_ℝ ^ 2 ∂μ
      ≤ (1 / (t : ℝ) ^ 2) * ∑ s : Fin t,
          (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * effectiveDimOne SigmaCov lam *
            (‖resolventOp SigmaCov lam‖ * κ) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hdiag_le s) (by positivity)
    _ = (1 / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
          effectiveDimOne SigmaCov lam * (‖resolventOp SigmaCov lam‖ * κ) := by
        simp_rw [← Finset.sum_mul, mul_assoc]

/-- Square-integrability of $\|B_t\|_{HS}$ under `IsEpsGreedyMABCFiltration`. -/
theorem IsEpsGreedyMABCFiltration.integrable_sq_hilbertSchmidtNorm_covDeviationOp
    [SeparableSpace H] (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L)
    {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun ω ↦ (covDeviationOp
        (empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i))
        SigmaCov lam).hilbertSchmidtNorm ^ 2) μ :=
  (covDeviationOp_hsNorm_sq_integrable_and_le h hSigma hTr hκ ht ht_le i hlam).1

/-- **Section 7.1 Hilbert–Schmidt covariance deviation variance bound from
`IsEpsGreedyMABCFiltration`:**
$\mathbb{E}\|B_t\|_{HS}^2 \le \frac{1}{t^2} \left(\sum_{s=1}^t \frac{L-1}{\epsilon_s}\right)
N_{\Sigma,1}(\lambda) \|(\Sigma + \lambda I)^{-1}\| \kappa$. -/
theorem IsEpsGreedyMABCFiltration.integral_sq_hilbertSchmidtNorm_covDeviationOp_le
    [SeparableSpace H] (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ ω, (covDeviationOp
        (empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i))
        SigmaCov lam).hilbertSchmidtNorm ^ 2 ∂μ) ≤
      (1 / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
        effectiveDimOne SigmaCov lam * (‖resolventOp SigmaCov lam‖ * κ) :=
  (covDeviationOp_hsNorm_sq_integrable_and_le h hSigma hTr hκ ht ht_le i hlam).2

/-- Square-integrability of the operator norm $\|B_t\|$ under `IsEpsGreedyMABCFiltration`. -/
theorem IsEpsGreedyMABCFiltration.integrable_sq_norm_covDeviationOp
    [SeparableSpace H] (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht_le : t ≤ T) (i : Fin L) (lam : ℝ) :
    Integrable (fun ω ↦ ‖covDeviationOp
        (empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i))
        SigmaCov lam‖ ^ 2) μ := by
  have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast h.two_le_arms]
  let B : Ω → H →L[ℝ] H := fun ω ↦ covDeviationOp
    (empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
        (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i))
    SigmaCov lam
  have hB_sm : StronglyMeasurable[m₀] B :=
    (h.base.stronglyMeasurable_covDeviationOp_prefix ht_le i lam).mono (ℱ.le _)
  set C0 : ℝ := ‖resolventSqrt SigmaCov lam‖ ^ 2 *
    (‖SigmaCov‖ + (1 / (t : ℝ)) * ∑ s : Fin t, (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * κ)
  refine Integrable.of_bound (hB_sm.norm.pow 2).aestronglyMeasurable (C0 ^ 2)
    (Eventually.of_forall fun ω ↦ ?_)
  have hB_le : ‖B ω‖ ≤ C0 := by
    dsimp [B]; rw [covDeviationOp_def]
    refine ((opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
      (norm_nonneg _))).trans ?_
    have hemp_le : ‖empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
          (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)‖ ≤
        (1 / (t : ℝ)) * ∑ s : Fin t, (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * κ := by
      rw [empiricalCovOp_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_))
        (by positivity)
      rw [norm_smul, Real.norm_of_nonneg (h.base.ipwWeight_nonneg _ i ω)]
      exact mul_le_mul (ipwWeight_le_of_epsGreedy h.two_le_arms (h.eps_pos _) (h.eps_le _) _ _ i)
        (hκ.norm_rankOne_rkhsFeature_le _) (norm_nonneg _)
        (div_nonneg hL1 (h.eps_pos (Fin.castLE ht_le s)).le)
    calc ‖resolventSqrt SigmaCov lam‖ *
          (‖SigmaCov - empiricalCovOp H _ _‖ * ‖resolventSqrt SigmaCov lam‖)
        ≤ ‖resolventSqrt SigmaCov lam‖ *
            ((‖SigmaCov‖ + ‖empiricalCovOp H _ _‖) * ‖resolventSqrt SigmaCov lam‖) := by
          gcongr; exact norm_sub_le _ _
      _ ≤ ‖resolventSqrt SigmaCov lam‖ *
            ((‖SigmaCov‖ + (1 / (t : ℝ)) * ∑ s : Fin t,
              (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * κ) * ‖resolventSqrt SigmaCov lam‖) := by
          gcongr
      _ = C0 := by dsimp [C0]; ring
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (norm_nonneg _) hB_le 2

/-- **Section 7.1 operator-norm covariance deviation variance bound:**
$\mathbb{E}\|B_t\|^2 \le \frac{1}{t^2} \left(\sum_{s=1}^t \frac{L-1}{\epsilon_s}\right)
N_{\Sigma,1}(\lambda) \|(\Sigma + \lambda I)^{-1}\| \kappa$. -/
theorem IsEpsGreedyMABCFiltration.integral_sq_norm_covDeviationOp_le
    [SeparableSpace H] (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ ω, ‖covDeviationOp
        (empiricalCovOp H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i))
        SigmaCov lam‖ ^ 2 ∂μ) ≤
      (1 / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
        effectiveDimOne SigmaCov lam * (‖resolventOp SigmaCov lam‖ * κ) := by
  exact (integral_mono (h.integrable_sq_norm_covDeviationOp hκ ht_le i lam)
    (h.integrable_sq_hilbertSchmidtNorm_covDeviationOp hSigma hTr hκ ht ht_le i hlam)
    fun ω ↦ pow_le_pow_left₀ (norm_nonneg _) (norm_covDeviationOp_le_hilbertSchmidtNorm
      (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
      (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
        (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i) hTr lam) 2).trans
    (h.integral_sq_hilbertSchmidtNorm_covDeviationOp_le hSigma hTr hκ ht ht_le i hlam)

/-! ### 2. Section 7.2 whitened IPW noise variance bound -/

omit [IsProbabilityMeasure μ] in
private theorem integrable_ipwNoise_summand_inner [SeparableSpace H]
    (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht_le : t ≤ T) (i : Fin L) (lam : ℝ)
    (s ℓ : Fin t) :
    let R := resolventSqrt SigmaCov lam
    let Z : Fin t → Ω → H := fun r ω ↦
      (ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le r)) (A (Fin.castLE ht_le r) ω))
        (aHat (Fin.castLE ht_le r) ω) i * e (Fin.castLE ht_le r) ω) •
          R (rkhsFeature H (X_cov (Fin.castLE ht_le r) ω))
    Integrable (fun ω ↦ ⟪Z s ω, Z ℓ ω⟫_ℝ) μ := by
  intro R Z
  have hL1 : (0 : ℝ) ≤ (L : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ L by exact_mod_cast h.two_le_arms]
  let w : Fin t → Ω → ℝ := fun r ω ↦
    ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le r)) (A (Fin.castLE ht_le r) ω))
      (aHat (Fin.castLE ht_le r) ω) i
  let v : Fin t → Ω → H := fun r ω ↦ R (rkhsFeature H (X_cov (Fin.castLE ht_le r) ω))
  let s' := Fin.castLE ht_le s; let ℓ' := Fin.castLE ht_le ℓ
  have hZ_sm : ∀ r : Fin t, StronglyMeasurable[m₀] (Z r) := fun r ↦ by
    let r' := Fin.castLE ht_le r
    have hwm := ((h.base.measurable_ipwWeight r' i).mono (ℱ.le r'.succ) le_rfl).stronglyMeasurable
    have hem := ((h.base.noise_measurable r').mono (ℱ.le r'.succ) le_rfl).stronglyMeasurable
    have hvm := stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
      ((h.base.cov_measurable r').mono (ℱ.le r'.succ) le_rfl) R
    exact (hwm.mul hem).smul hvm
  have hsm_inner : StronglyMeasurable[m₀] (fun ω ↦ ⟪Z s ω, Z ℓ ω⟫_ℝ) :=
    (hZ_sm s).inner (hZ_sm ℓ)
  let C : ℝ := (((L : ℝ) - 1) / ε s') * (((L : ℝ) - 1) / ε ℓ') * (‖R‖ ^ 2 * κ)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (div_nonneg hL1 (h.eps_pos s').le)
    (div_nonneg hL1 (h.eps_pos ℓ').le)) (mul_nonneg (sq_nonneg _) hκ.kappa_nonneg)
  have hmaj : Integrable (fun ω ↦ (C / 2) * ((e s' ω) ^ 2 + (e ℓ' ω) ^ 2)) μ :=
    ((h.base.noise_sq_integrable s').add (h.base.noise_sq_integrable ℓ')).const_mul _
  refine hmaj.mono' hsm_inner.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hv_norm : ∀ r : Fin t, ‖v r ω‖ ≤ ‖R‖ * Real.sqrt κ := fun r ↦
    (R.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hκ.norm_rkhsFeature_le_sqrt _) (norm_nonneg R))
  have hw_abs : ∀ r : Fin t, |w r ω| ≤ ((L : ℝ) - 1) / ε (Fin.castLE ht_le r) := fun r ↦ by
    rw [abs_of_nonneg (h.base.ipwWeight_nonneg _ i ω)]
    exact ipwWeight_le_of_epsGreedy h.two_le_arms (h.eps_pos _) (h.eps_le _) _ _ i
  have hinner_eq : ⟪Z s ω, Z ℓ ω⟫_ℝ =
      (w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ) * (e s' ω * e ℓ' ω) := by
    dsimp [Z, w, v]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
  have hcoef_le : |w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ| ≤ C := by
    rw [abs_mul, abs_mul]
    have hvv : |⟪v s ω, v ℓ ω⟫_ℝ| ≤ ‖R‖ ^ 2 * κ := by
      calc |⟪v s ω, v ℓ ω⟫_ℝ| ≤ ‖v s ω‖ * ‖v ℓ ω‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖R‖ * Real.sqrt κ) * (‖R‖ * Real.sqrt κ) :=
            mul_le_mul (hv_norm s) (hv_norm ℓ) (norm_nonneg _)
              (mul_nonneg (norm_nonneg R) (Real.sqrt_nonneg κ))
        _ = ‖R‖ ^ 2 * (Real.sqrt κ * Real.sqrt κ) := by ring
        _ = ‖R‖ ^ 2 * κ := by rw [Real.mul_self_sqrt hκ.kappa_nonneg]
    exact mul_le_mul (mul_le_mul (hw_abs s) (hw_abs ℓ) (abs_nonneg _)
      (div_nonneg hL1 (h.eps_pos s').le)) hvv (abs_nonneg _)
      (mul_nonneg (div_nonneg hL1 (h.eps_pos s').le) (div_nonneg hL1 (h.eps_pos ℓ').le))
  have hee_le : |e s' ω * e ℓ' ω| ≤ ((e s' ω) ^ 2 + (e ℓ' ω) ^ 2) / 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|e s' ω| - |e ℓ' ω|), sq_abs (e s' ω), sq_abs (e ℓ' ω)]
  rw [Real.norm_eq_abs, hinner_eq, abs_mul]
  calc |w s ω * w ℓ ω * ⟪v s ω, v ℓ ω⟫_ℝ| * |e s' ω * e ℓ' ω|
      ≤ C * (((e s' ω) ^ 2 + (e ℓ' ω) ^ 2) / 2) :=
        mul_le_mul hcoef_le hee_le (abs_nonneg _) hC
    _ = (C / 2) * ((e s' ω) ^ 2 + (e ℓ' ω) ^ 2) := by ring

omit [IsProbabilityMeasure μ] in
/-- Square-integrability of $\|(\Sigma + \lambda I)^{-1/2} \text{noise}_t\|$ under
`IsEpsGreedyMABCFiltration`. -/
theorem IsEpsGreedyMABCFiltration.integrable_sq_norm_resolventSqrt_ipwNoiseVec
    [SeparableSpace H] (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht_le : t ≤ T) (i : Fin L) (lam : ℝ) :
    Integrable (fun ω ↦ ‖resolventSqrt SigmaCov lam
        (ipwNoiseVec H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
          (prefixFin ht_le (fun s ω' ↦ e s ω') · ω))‖ ^ 2) μ := by
  let R := resolventSqrt SigmaCov lam
  let w : Fin t → Ω → ℝ := fun s ω ↦
    ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω))
      (aHat (Fin.castLE ht_le s) ω) i
  let v : Fin t → Ω → H := fun s ω ↦ R (rkhsFeature H (X_cov (Fin.castLE ht_le s) ω))
  let Z : Fin t → Ω → H := fun s ω ↦ (w s ω * e (Fin.castLE ht_le s) ω) • v s ω
  have hint_Z : ∀ s ℓ : Fin t, Integrable (fun ω ↦ ⟪Z s ω, Z ℓ ω⟫_ℝ) μ :=
    integrable_ipwNoise_summand_inner h hκ ht_le i lam
  have heq : (fun ω ↦ ‖R (ipwNoiseVec H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ w s ω) (prefixFin ht_le (fun s ω' ↦ e s ω') · ω))‖ ^ 2) =
      fun ω ↦ (1 / (t : ℝ) ^ 2) * ((∑ s : Fin t, ‖Z s ω‖ ^ 2) +
        ∑ p ∈ (Finset.univ : Finset (Fin t)).offDiag, ⟪Z p.1 ω, Z p.2 ω⟫_ℝ) := funext fun ω ↦ by
    rw [resolventSqrt_ipwNoiseVec_eq]
    simpa only [prefixFin_apply] using norm_average_sq_eq_diag_add_offDiag (Z · ω)
  rw [heq]
  exact ((integrable_finsetSum Finset.univ fun s _ ↦ by
      simpa only [real_inner_self_eq_norm_sq] using hint_Z s s).add
    (integrable_finsetSum _ fun p _ ↦ hint_Z p.1 p.2)).const_mul _

/-- **Section 7.2 whitened IPW noise variance bound from `IsEpsGreedyMABCFiltration`:**
$\mathbb{E}\|(\Sigma + \lambda I)^{-1/2} \frac{1}{t}\sum_{s=1}^t \hat{\tau}_{s,i} e_s
k(\cdot, X_s)\|^2 \le \frac{\sigma^2}{t^2} \left(\sum_{s=1}^t \frac{L-1}{\epsilon_s}\right)
N_{\Sigma,1}(\lambda)$. -/
theorem IsEpsGreedyMABCFiltration.integral_sq_norm_resolventSqrt_ipwNoiseVec_le
    [SeparableSpace H] (h : IsEpsGreedyMABCFiltration μ ℱ X_cov A aHat ε e SigmaCov σSq)
    (hSigma : 0 ≤ SigmaCov) (hTr : Summable SigmaCov.singularValue)
    {κ : ℝ} (hκ : IsBoundedRKHS H κ) {t : ℕ} (ht : 0 < t) (ht_le : t ≤ T) (i : Fin L)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ ω, ‖resolventSqrt SigmaCov lam
        (ipwNoiseVec H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
          (fun s ↦ ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s))
            (A (Fin.castLE ht_le s) ω)) (aHat (Fin.castLE ht_le s) ω) i)
          (prefixFin ht_le (fun s ω' ↦ e s ω') · ω))‖ ^ 2 ∂μ) ≤
      (σSq / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
        effectiveDimOne SigmaCov lam := by
  have hσ : 0 ≤ σSq := h.base.sigmaSq_nonneg (ht.trans_le ht_le)
  let R := resolventSqrt SigmaCov lam
  let w : Fin t → Ω → ℝ := fun s ω ↦
    ipwWeight (epsGreedyPropensity L (ε (Fin.castLE ht_le s)) (A (Fin.castLE ht_le s) ω))
      (aHat (Fin.castLE ht_le s) ω) i
  let v : Fin t → Ω → H := fun s ω ↦ R (rkhsFeature H (X_cov (Fin.castLE ht_le s) ω))
  let Z : Fin t → Ω → H := fun s ω ↦ (w s ω * e (Fin.castLE ht_le s) ω) • v s ω
  have hint_Z : ∀ s ℓ : Fin t, Integrable (fun ω ↦ ⟪Z s ω, Z ℓ ω⟫_ℝ) μ :=
    integrable_ipwNoise_summand_inner h hκ ht_le i lam
  have horth_lt : ∀ {ℓ s : Fin t}, ℓ < s → (∫ ω, ⟪Z ℓ ω, Z s ω⟫_ℝ ∂μ) = 0 := by
    intro ℓ s hlt
    let ℓ' := Fin.castLE ht_le ℓ; let s' := Fin.castLE ht_le s
    have hlt' : ℓ' < s' := hlt
    have hm_ℓs := filtration_succ_le_stepArmSigmaAlg_of_lt ℱ X_cov aHat hlt'
    have hm_sc := stepCovSigmaAlg_le_stepArmSigmaAlg ℱ X_cov aHat s'
    have hm_s := stepArmSigmaAlg_le ℱ (h.base.cov_measurable s') (h.base.arm_measurable s')
    let g : Ω → ℝ := fun ω ↦ w ℓ ω * e ℓ' ω * w s ω * ⟪v ℓ ω, v s ω⟫_ℝ
    have hg_sm : StronglyMeasurable[stepArmSigmaAlg ℱ X_cov aHat s'] g :=
      ((((((h.base.measurable_ipwWeight ℓ' i).mono hm_ℓs le_rfl).stronglyMeasurable).mul
        (((h.base.noise_measurable ℓ').mono hm_ℓs le_rfl).stronglyMeasurable)).mul
        (h.base.measurable_ipwWeight_stepArm s' i).stronglyMeasurable).mul
        (((stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
          (h.base.cov_measurable ℓ') R).mono hm_ℓs).inner
          ((stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
            (measurable_cov_stepCovSigmaAlg ℱ X_cov s') R).mono hm_sc)))
    have hge_eq : (fun ω ↦ ⟪Z ℓ ω, Z s ω⟫_ℝ) = g * e s' := funext fun ω ↦ by
      dsimp [Z, g]; rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real]; ring
    have he_int : Integrable (e s') μ := by
      have hem : AEStronglyMeasurable (e s') μ :=
        ((h.base.noise_measurable s').mono (ℱ.le s'.succ) le_rfl).aestronglyMeasurable
      refine (((h.base.noise_sq_integrable s').add (integrable_const 1)).div_const 2).mono' hem
        (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|e s' ω| - 1), sq_abs (e s' ω)]
    have hce_zero : μ[g * e s' | stepArmSigmaAlg ℱ X_cov aHat s'] =ᵐ[μ] 0 := by
      filter_upwards [condExp_mul_of_stronglyMeasurable_left hg_sm (hge_eq ▸ hint_Z ℓ s) he_int,
        h.base.condExp_noise_zero s'] with ω h1 h2
      rw [h1, Pi.mul_apply, h2, Pi.zero_apply, mul_zero]
    rw [hge_eq, ← integral_condExp hm_s, integral_congr_ae hce_zero]
    simp only [Pi.zero_apply, integral_zero]
  have horth : ∀ p ∈ (Finset.univ : Finset (Fin t)).offDiag,
      (∫ ω, ⟪Z p.1 ω, Z p.2 ω⟫_ℝ ∂μ) = 0 := by
    rintro ⟨ℓ, s⟩ hp
    rcases lt_trichotomy ℓ s with hlt | rfl | hgt
    · exact horth_lt hlt
    · exact absurd rfl (Finset.mem_offDiag.mp hp).2.2
    · have hcomm : (fun ω ↦ ⟪Z ℓ ω, Z s ω⟫_ℝ) = fun ω ↦ ⟪Z s ω, Z ℓ ω⟫_ℝ :=
        funext fun ω ↦ real_inner_comm _ _
      rw [hcomm]; exact horth_lt hgt
  have hdiag_le : ∀ s : Fin t, (∫ ω, ‖Z s ω‖ ^ 2 ∂μ) ≤
      σSq * (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * effectiveDimOne SigmaCov lam := fun s ↦ by
    let s' := Fin.castLE ht_le s
    obtain ⟨hwv_int, hwv_le⟩ :=
      integral_ipwWeight_sq_mul_norm_resolventSqrt_sq_le h hSigma hTr hκ s' i hlam
    have hm_s := stepArmSigmaAlg_le ℱ (h.base.cov_measurable s') (h.base.arm_measurable s')
    have hm_sc := stepCovSigmaAlg_le_stepArmSigmaAlg ℱ X_cov aHat s'
    have hsm_wv : StronglyMeasurable[stepArmSigmaAlg ℱ X_cov aHat s']
        (fun ω ↦ w s ω ^ 2 * ‖v s ω‖ ^ 2) :=
      ((h.base.measurable_ipwWeight_stepArm s' i).pow_const 2 |>.stronglyMeasurable).mul
        (((stronglyMeasurable_op_rkhsFeature h.base.feat_measurable
          (measurable_cov_stepCovSigmaAlg ℱ X_cov s') R).mono hm_sc).norm.pow 2)
    have hZ_norm_sq : (fun ω ↦ ‖Z s ω‖ ^ 2) = fun ω ↦ (w s ω ^ 2 * ‖v s ω‖ ^ 2) * (e s' ω) ^ 2 :=
      funext fun ω ↦ by dsimp [Z]; rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_pow]; ring
    have hprod_int : Integrable (fun ω ↦ (w s ω ^ 2 * ‖v s ω‖ ^ 2) * (e s' ω) ^ 2) μ := by
      simpa only [← hZ_norm_sq, real_inner_self_eq_norm_sq] using hint_Z s s
    have hce :=
      condExp_mul_of_stronglyMeasurable_left hsm_wv hprod_int (h.base.noise_sq_integrable s')
    have hcond_le : μ[fun ω ↦ (w s ω ^ 2 * ‖v s ω‖ ^ 2) * (e s' ω) ^ 2 |
          stepArmSigmaAlg ℱ X_cov aHat s'] ≤ᵐ[μ] fun ω ↦ (w s ω ^ 2 * ‖v s ω‖ ^ 2) * σSq := by
      filter_upwards [hce, h.base.condExp_noise_sq_le s'] with ω h1 h2
      change μ[(fun ω' ↦ w s ω' ^ 2 * ‖v s ω'‖ ^ 2) * (fun ω' ↦ (e s' ω') ^ 2) |
        stepArmSigmaAlg ℱ X_cov aHat s'] ω ≤ _
      rw [h1, Pi.mul_apply]
      exact mul_le_mul_of_nonneg_left h2 (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    calc (∫ ω, ‖Z s ω‖ ^ 2 ∂μ)
        = ∫ ω, μ[fun ω' ↦ (w s ω' ^ 2 * ‖v s ω'‖ ^ 2) * (e s' ω') ^ 2 |
            stepArmSigmaAlg ℱ X_cov aHat s'] ω ∂μ := by
          simp_rw [hZ_norm_sq]; exact (integral_condExp hm_s).symm
      _ ≤ ∫ ω, (w s ω ^ 2 * ‖v s ω‖ ^ 2) * σSq ∂μ :=
          integral_mono_ae integrable_condExp (hwv_int.mul_const _) hcond_le
      _ = (∫ ω, w s ω ^ 2 * ‖v s ω‖ ^ 2 ∂μ) * σSq := integral_mul_const _ _
      _ ≤ σSq * (((L : ℝ) - 1) / ε s') * effectiveDimOne SigmaCov lam := by
          nlinarith [mul_le_mul_of_nonneg_right hwv_le hσ]
  have hnorm_eq : (fun ω ↦ ‖R (ipwNoiseVec H (prefixFin ht_le (fun s ω' ↦ X_cov s ω') · ω)
        (fun s ↦ w s ω) (prefixFin ht_le (fun s ω' ↦ e s ω') · ω))‖ ^ 2) =
      fun ω ↦ ‖(1 / (t : ℝ)) • ∑ s : Fin t, Z s ω‖ ^ 2 := funext fun ω ↦ by
    rw [resolventSqrt_ipwNoiseVec_eq]; simp only [prefixFin_apply, Z, w, v, R]
  rw [hnorm_eq, integral_norm_average_sq_of_orthogonal Z hint_Z horth]
  calc (1 / (t : ℝ) ^ 2) * ∑ s : Fin t, ∫ ω, ‖Z s ω‖ ^ 2 ∂μ
      ≤ (1 / (t : ℝ) ^ 2) * ∑ s : Fin t,
          σSq * (((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) * effectiveDimOne SigmaCov lam :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ hdiag_le s) (by positivity)
    _ = (σSq / (t : ℝ) ^ 2) * (∑ s : Fin t, ((L : ℝ) - 1) / ε (Fin.castLE ht_le s)) *
          effectiveDimOne SigmaCov lam := by
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]; ring

end FiltrationVarianceBounds

end Papers.arxiv_2306_17329
