module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Infinite
   Horizon Average Cost Optimality Criteria for Mean-Field Control", arXiv:2309.11744,
   https://arxiv.org/abs/2309.11744, DOI: https://doi.org/10.1137/23m1603649. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11744.SymmetricPolicies

/-!
# Symmetric Policy Near-Optimality Under Average Cost and Decentralized Policies

This module completes Section 4.3 of Bayraktar and Kara
(`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`) under standard Lean axioms:

1. **Theorem 7**: for any $\varepsilon > 0$ under `LipschitzRegularity`, for $\beta < 1$
   sufficiently close to $1$ and any optimal $\beta$-discounted infinite-population selector
   `(gβ, γ)` disintegrated via `γ`, there exists `N₀` such that for all `n ≥ N₀`, the
   symmetric policy achieves `ε`-optimal finite-population average cost uniformly over
   initial distributions `μN ∈ P_{n+1}(X)` (`exists_betaThreshold_nearOptimal_symEmpPolicyKernel`,
   `exists_nearOptimal_symDiscountedPolicy`, `exists_beta_nearOptimal_symEmpPolicyKernel`, and
   `exists_beta_nearOptimal_symTeamKernel`).
2. **Remark 6 (decentralized symmetric policies)**: fictitious infinite-population measure flow
   `decentralizedMeasureFlow` (Eq. `\ref{inf_pop_meas_flow}`), deterministic reduction without
   common noise (`infTransitionKernel_eq_dirac_of_subsingleton`,
   `decentralizedMeasureFlow_eq_const_of_subsingleton`), communication-free local-state step kernel
   `decentralizedStepTeamKernel` (`decentralizedStepTeamKernel_map_eval_eq`), and decentralized
   team policy `decentralizedTeamPolicy`.

## Source correspondence

- Section 4.3 Theorem 7: `exists_betaThreshold_nearOptimal_symEmpPolicyKernel`,
  `exists_nearOptimal_symDiscountedPolicy`, `exists_beta_nearOptimal_symEmpPolicyKernel`,
  `exists_beta_nearOptimal_symTeamKernel`.
- Section 4.3 Remark 6: `decentralizedMeasureFlow`, `decentralizedMeasureFlow_zero`,
  `decentralizedMeasureFlow_succ`, `measurable_decentralizedMeasureFlow`,
  `infTransitionKernel_eq_dirac_of_subsingleton`,
  `decentralizedMeasureFlow_eq_const_of_subsingleton`, `decentralizedStepTeamKernel`,
  `decentralizedStepTeamKernel_map_eval_eq`, `decentralizedTeamPolicy`,
  `isAdmissiblePolicy_decentralizedTeamPolicy`, `decentralizedTeamPolicy_eq_of_subsingleton`.

## Formalization Notes

None for Theorem 7 and Remark 6.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private lemma empBorelThree (N : ℕ) [NeZero N] {Y : Type*} [MetricSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] : BorelSpace ↥(empiricalSimplex N 1 Y) :=
  have : BorelSpace (TauCeti.WassersteinSpace 1 Y) := borelSpace_wassersteinSpace_one
  Subtype.borelSpace _

private lemma dirac_empStateMap {N : ℕ} [NeZero N] {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x₀ : X) :
    (empStateMap N (fun _ : Fin N ↦ x₀) : TauCeti.WassersteinSpace 1 X) =
      TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩
        (TauCeti.hasFiniteMoment_dirac 1 x₀) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  have : T1Space X := inferInstance
  have : MeasurableSingletonClass X := inferInstance
  rw [coe_empStateMap, coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
    Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 (NeZero.ne N)) (ENNReal.natCast_ne_top N),
    one_smul]
  exact (congrArg ProbabilityMeasure.toMeasure
    (TauCeti.WassersteinSpace.coe_mk (⟨Measure.dirac x₀, inferInstance⟩ : ProbabilityMeasure X)
      (TauCeti.hasFiniteMoment_dirac 1 x₀))).symm

private lemma measurable_uncurry_finiteStageCost''' {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U]
    [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) :
    Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) N c)) := by
  have : PolishSpace ↥(empiricalSimplex N 1 X) := polishSpace_empiricalSimplex_one N
  have : PolishSpace ↥(empiricalSimplex N 1 (U × X)) := polishSpace_empiricalSimplex_one N
  have : BorelSpace ↥(empiricalSimplex N 1 X) := empBorelThree N
  have : BorelSpace ↥(empiricalSimplex N 1 (U × X)) := empBorelThree N
  exact ((continuous_finiteStageCost N hLip).congr fun ⟨_, _⟩ ↦ rfl).measurable

end Helpers

/-! ### 1. Section 4.3 Theorem 7: Average-Cost Near-Optimality of Symmetric Policies -/

section Theorem7

variable {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
  [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [CompactSpace U] [Nonempty U]
  [MeasurableSpace U] [BorelSpace U] [MeasurableSpace W] (Pw : Measure W)
  [IsProbabilityMeasure Pw] [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
  (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
  (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
    f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
  {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}

/-- **Section 4.3 Theorem 7 (threshold form)**: under `LipschitzRegularity`, for any `ε > 0`,
there exists `β₀ ∈ (0, 1)` such that for every `β ∈ (β₀, 1)` and every disintegrated optimal
`β`-discounted infinite-population policy `(gβ, γ)`, there exists `N₀` such that for all
`n ≥ N₀` and `μN ∈ P_{n+1}(X)`, `|K_∞^{n+1}(μN, gβ) - j^{n+1}| ≤ ε`. -/
theorem exists_betaThreshold_nearOptimal_symEmpPolicyKernel
    (hLip : LipschitzRegularity f c Kf Kc) {ε : ℝ} (hε : 0 < ε) :
    ∃ β₀ ∈ Set.Ioo (0 : ℝ) 1, ∀ {β : ℝ}, β ∈ Set.Ioo β₀ 1 →
      ∀ {gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)}
        (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
        [ProbabilityTheory.IsMarkovKernel γ],
        (∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
          ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
            ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
              ∂((μ : ProbabilityMeasure X) : Measure X)) →
        (∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
          stageCost c μ (gβ μ) +
            β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
              (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
              ∂infTransitionKernel Pw P0 f hf (μ, gβ μ)) →
        ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
          |averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
              (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) μN -
            optAverageCost (finiteAdmissibleActions (U := U) (n + 1))
              (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) μN| ≤ ε := by
  let x₀ : X := Classical.arbitrary X
  let μ₀ : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 1 x₀)
  let M : ℝ := unifRelValBound X Kf Kc
  let j : ℝ := optAverageCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) μ₀
  have hlim_disc := tendsto_one_sub_mul_optDiscountedCost_inf Pw P0 f hf hLip μ₀
  have hlim_id : Tendsto (fun β : ℝ ↦ β) (𝓝[<] 1) (𝓝 1) :=
    continuousAt_id.tendsto.mono_left nhdsWithin_le_nhds
  have hlim_M : Tendsto (fun β : ℝ ↦ (1 - β) * M) (𝓝[<] 1) (𝓝 0) := by
    simpa only [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hlim_id).mul_const M
  let S : Set ℝ := {β : ℝ | 0 < β ∧ β < 1 ∧
    |(1 - β) * optDiscountedCost (infAdmissibleActions (U := U))
      (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₀ - j| < ε / 6 ∧
    (1 - β) * M < ε / 6}
  have hS_mem : S ∈ 𝓝[<] (1 : ℝ) := by
    have h1 : ∀ᶠ β : ℝ in 𝓝[<] 1, 0 < β ∧ β < 1 := Ioo_mem_nhdsLT zero_lt_one
    have h2 : ∀ᶠ β : ℝ in 𝓝[<] 1,
        |(1 - β) * optDiscountedCost (infAdmissibleActions (U := U))
          (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₀ - j| < ε / 6 := by
      simpa only [Metric.mem_ball, Real.dist_eq] using
        hlim_disc.eventually (Metric.ball_mem_nhds j (by positivity : (0 : ℝ) < ε / 6))
    have h3 : ∀ᶠ β : ℝ in 𝓝[<] 1, (1 - β) * M < ε / 6 :=
      hlim_M.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 6))
    filter_upwards [h1, h2, h3] with β h1β h2β h3β
    exact ⟨h1β.1, h1β.2, h2β, h3β⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.1 hS_mem
  let β₀ : ℝ := max (1 / 2) (1 - δ / 2)
  have hβ₀_mem : β₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) (by linarith)⟩
  refine ⟨β₀, hβ₀_mem, fun {β} hβ_Ioo {gβ} γ _ hγ_dis hgβ_min ↦ ?_⟩
  have hβ_in_ball : β ∈ Metric.ball (1 : ℝ) δ ∩ Set.Iio 1 := by
    refine ⟨?_, hβ_Ioo.2⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.2 hβ_Ioo.2)]
    linarith [le_max_right (1 / 2 : ℝ) (1 - δ / 2), hβ_Ioo.1]
  obtain ⟨hβ_pos, hβ₁, hβ_disc, hβ_M⟩ := hδ_sub hβ_in_ball
  have hβ₀ : 0 ≤ β := hβ_pos.le
  have h1β : 0 < 1 - β := sub_pos.mpr hβ₁
  let μ₀N : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) :=
    fun n ↦ empStateMap (n + 1) (fun _ : Fin (n + 1) ↦ x₀)
  have hμ₀N_coe : ∀ n, (μ₀N n : TauCeti.WassersteinSpace 1 X) = μ₀ :=
    fun n ↦ dirac_empStateMap x₀
  obtain ⟨N₁, hN₁⟩ := tendstoUniformly_iterate_symEvalOp Pw P0 f hf hLip hβ₀ hβ₁ γ hγ_dis
    hgβ_min 1 (ε := ε / 6) (by positivity)
  obtain ⟨N₂, hN₂⟩ := tendstoUniformly_optDiscountedCost_finite Pw P0 f hf hLip hβ₀ hβ₁
    (ε := ε / 6) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1
    (tendsto_optAverageCost_finite Pw P0 f hf hLip μ₀N μ₀) (ε / 6) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn μN ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : N₂ ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn3 : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have : BorelSpace ↥(empiricalSimplex (n + 1) 1 X) := empBorelThree (n + 1)
  have : BorelSpace ↥(empiricalSimplex (n + 1) 1 (U × X)) := empBorelThree (n + 1)
  obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
  obtain ⟨jN, -, -, -, -, -, -, -, -, -, hjN_const, -⟩ :=
    exists_vanishingDiscount_acoe_finite Pw P0 f hf hLip (n + 1)
  let η := finiteTransitionKernel (N := n + 1) Pw P0 f hf
  let γK := symEmpPolicyKernel (n + 1) γ
  let hN : ↥(empiricalSimplex (n + 1) 1 X) →ᵇ ℝ :=
    finiteRelDiscountedVal Pw P0 f hf hLip (n + 1) β (μ₀N n)
  let Vfin := optDiscountedCost (finiteAdmissibleActions (U := U) (n + 1)) η
    (finiteStageCost (n + 1) c) β
  let Vinf := optDiscountedCost (infAdmissibleActions (U := U))
    (infTransitionKernel Pw P0 f hf) (stageCost c) β
  have hVfin_meas : Measurable Vfin := measurable_optDiscountedCost_finite Pw P0 f hf hLip hβ₀ hβ₁
  have hVfin_bdd : ∀ ν, |Vfin ν| ≤ Ck / (1 - β) :=
    abs_optDiscountedCost_finite_le_div Pw P0 f hf hLip hk_c_bdd hβ₀ hβ₁
  have hhN_eq : ∀ ν, hN ν = Vfin ν - Vfin (μ₀N n) :=
    fun ν ↦ finiteRelDiscountedVal_apply Pw P0 f hf hLip (n + 1) hβ₀ hβ₁ (μ₀N n) ν
  have hk_meas : Measurable (Function.uncurry (finiteStageCost (U := U) (X := X) (n + 1) c)) :=
    measurable_uncurry_finiteStageCost''' hLip
  have hacoe_ge : ∀ ν, (∫ ΘN, finiteStageCost (n + 1) c ν ΘN ∂γK ν) +
      ∫ ΘN, (∫ μ₁, hN μ₁ ∂η (ν, ΘN)) ∂γK ν ≤ (jN + ε) + hN ν := by
    intro ν
    let IVN : ℝ := ∫ ΘN, (∫ μ₁, Vfin μ₁ ∂η (ν, ΘN)) ∂γK ν
    let IhN : ℝ := ∫ ΘN, (∫ μ₁, hN μ₁ ∂η (ν, ΘN)) ∂γK ν
    have hVfin_int : ∀ ΘN, Integrable Vfin (η (ν, ΘN)) := fun ΘN ↦
      Integrable.of_bound hVfin_meas.aestronglyMeasurable (Ck / (1 - β))
        (Eventually.of_forall fun μ₁ ↦ by simpa [Real.norm_eq_abs] using hVfin_bdd μ₁)
    have h_in : ∀ ΘN, ∫ μ₁, hN μ₁ ∂η (ν, ΘN) =
        (∫ μ₁, Vfin μ₁ ∂η (ν, ΘN)) - Vfin (μ₀N n) := fun ΘN ↦ by
      simp_rw [hhN_eq]
      rw [integral_sub (hVfin_int ΘN) (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have h_ker_meas : Measurable (fun ΘN ↦ ∫ μ₁, Vfin μ₁ ∂η (ν, ΘN)) :=
      hVfin_meas.stronglyMeasurable.integral_kernel.measurable.comp
        (measurable_const.prodMk measurable_id)
    have h_ker_int : Integrable (fun ΘN ↦ ∫ μ₁, Vfin μ₁ ∂η (ν, ΘN)) (γK ν) :=
      Integrable.of_bound h_ker_meas.aestronglyMeasurable (Ck / (1 - β))
        (Eventually.of_forall fun ΘN ↦ by
          simpa [Real.norm_eq_abs] using abs_integral_le_of_bound (η (ν, ΘN)) hVfin_bdd)
    have hIhN_eq : IhN = IVN - Vfin (μ₀N n) := by
      dsimp only [IhN, IVN]
      simp_rw [h_in]
      rw [integral_sub h_ker_int (integrable_const _), integral_const, probReal_univ,
        smul_eq_mul, one_mul]
    have hi1 : Integrable (fun ΘN ↦ finiteStageCost (n + 1) c ν ΘN) (γK ν) :=
      Integrable.of_bound ((hk_meas.comp (measurable_const.prodMk measurable_id)
        ).aestronglyMeasurable) Ck (Eventually.of_forall fun ΘN ↦ by
          simpa [Real.norm_eq_abs] using abs_finiteStageCost_le hk_c_bdd ν ΘN)
    have hT1 : symEvalOp Pw P0 f hf (n + 1) c γ β Vfin ν =
        (∫ ΘN, finiteStageCost (n + 1) c ν ΘN ∂γK ν) + β * IVN := by
      rw [symEvalOp_apply, integral_add hi1 (h_ker_int.const_mul β), integral_const_mul]
    have hIhN_bdd : |IhN| ≤ M :=
      abs_integral_le_of_bound (γK ν) fun ΘN ↦ abs_integral_le_of_bound (η (ν, ΘN))
        (abs_finiteRelDiscountedVal_le Pw P0 f hf hLip (n + 1) hβ₀ hβ₁ (μ₀N n))
    have tA : |symEvalOp Pw P0 f hf (n + 1) c γ β Vfin ν - Vinf ν.1| < ε / 6 := by
      simpa only [Function.iterate_one] using hN₁ n hn1 ν
    have tB : |Vinf ν.1 - Vfin ν| < ε / 6 := by
      rw [abs_sub_comm]; exact hN₂ n hn2 ν
    have tC : |(1 - β) * IhN| < ε / 6 := by
      rw [abs_mul, abs_of_nonneg h1β.le]
      exact (mul_le_mul_of_nonneg_left hIhN_bdd h1β.le).trans_lt hβ_M
    have tD : |(1 - β) * (Vfin (μ₀N n) - Vinf μ₀)| < ε / 6 := by
      rw [abs_mul, abs_of_nonneg h1β.le]
      calc (1 - β) * |Vfin (μ₀N n) - Vinf μ₀|
          ≤ 1 * |Vfin (μ₀N n) - Vinf (μ₀N n).1| := by
            rw [hμ₀N_coe n]
            exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
        _ < 1 * (ε / 6) := mul_lt_mul_of_pos_left (hN₂ n hn2 (μ₀N n)) zero_lt_one
        _ = ε / 6 := one_mul _
    have tF : |j - jN| < ε / 6 := by
      rw [abs_sub_comm, ← hjN_const (μ₀N n)]
      simpa only [Real.dist_eq] using hN₃ n hn3
    have hid : (∫ ΘN, finiteStageCost (n + 1) c ν ΘN ∂γK ν) + IhN - ((jN + ε) + hN ν) =
        ((symEvalOp Pw P0 f hf (n + 1) c γ β Vfin ν - Vinf ν.1) + (Vinf ν.1 - Vfin ν) +
          (1 - β) * IhN + (1 - β) * (Vfin (μ₀N n) - Vinf μ₀) +
          ((1 - β) * Vinf μ₀ - j) + (j - jN)) - ε := by
      rw [hT1, hIhN_eq, hhN_eq ν]; ring
    linarith [(abs_lt.mp tA).2, (abs_lt.mp tB).2, (abs_lt.mp tC).2, (abs_lt.mp tD).2,
      (abs_lt.mp hβ_disc).2, (abs_lt.mp tF).2]
  have h_ub : averageCost η (finiteStageCost (n + 1) c) (HistoryPolicy.ofKernel γK) μN ≤
      jN + ε :=
    averageCost_le_of_acoe_ge_ofKernel η hk_meas (abs_finiteStageCost_le hk_c_bdd) γK
      hN.continuous.measurable
      (abs_finiteRelDiscountedVal_le Pw P0 f hf hLip (n + 1) hβ₀ hβ₁ (μ₀N n)) hacoe_ge μN
  have h_lb : jN ≤ averageCost η (finiteStageCost (n + 1) c) (HistoryPolicy.ofKernel γK) μN := by
    rw [← hjN_const μN]
    exact optAverageCost_le_of_isAdmissiblePolicy η (abs_finiteStageCost_le hk_c_bdd)
      (isAdmissiblePolicy_ofKernel_symEmpPolicyKernel (U := U) (X := X) (N := n + 1) (γ := γ)) μN
  rw [hjN_const μN, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- **Section 4.3 Theorem 7 (combined MDP and team form)**: under `LipschitzRegularity`, for
any `ε > 0`, there exist `β ∈ (0, 1)`, a `β`-discounted optimal infinite-population selector `gβ`
with Markov disintegration `γ`, and `N₀` such that for all `n ≥ N₀`, the symmetric policy is
`ε`-optimal for the `(n + 1)`-population average-cost problem on both `P_{n+1}(X)` and
`Fin (n + 1) → X`. -/
theorem exists_nearOptimal_symDiscountedPolicy
    (hLip : LipschitzRegularity f c Kf Kc) {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
        (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U),
        Measurable gβ ∧ ProbabilityTheory.IsMarkovKernel γ ∧
        (∀ μ, gβ μ ∈ infAdmissibleActions (U := U) μ) ∧
        (∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
          stageCost c μ (gβ μ) +
            β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
              (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
              ∂infTransitionKernel Pw P0 f hf (μ, gβ μ)) ∧
        (∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
          ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
            ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
              ∂((μ : ProbabilityMeasure X) : Measure X)) ∧
        ∀ [ProbabilityTheory.IsMarkovKernel γ], ∃ N₀ : ℕ, ∀ n ≥ N₀,
          (∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
            |averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
                (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) μN -
              optAverageCost (finiteAdmissibleActions (U := U) (n + 1))
                (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) μN| ≤ ε) ∧
          (∀ (x₀ : Fin (n + 1) → X),
            |averageCost (vectorKernel Pw P0 f hf) (teamStageCost (n + 1) c)
                (HistoryPolicy.ofKernel (symTeamKernel (n + 1) γ)) x₀ -
              optAverageCost (fun _ ↦ Set.univ) (vectorKernel Pw P0 f hf)
                (teamStageCost (n + 1) c) x₀| ≤ ε) := by
  obtain ⟨β₀, hβ₀_mem, hthresh⟩ :=
    exists_betaThreshold_nearOptimal_symEmpPolicyKernel Pw P0 f hf hLip hε
  let β : ℝ := (β₀ + 1) / 2
  have hβ_Ioo : β ∈ Set.Ioo β₀ 1 :=
    ⟨by dsimp only [β]; linarith [hβ₀_mem.2], by dsimp only [β]; linarith [hβ₀_mem.2]⟩
  have hβ_unit : β ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_trans hβ₀_mem.1 hβ_Ioo.1, hβ_Ioo.2⟩
  obtain ⟨gβ, γ, hgβ_meas, hγ_mk, hgβ_mem, hgβ_min, hγ_dis⟩ :=
    exists_symDiscountedKernel Pw P0 f hf hLip hβ_unit.1.le hβ_unit.2
  refine ⟨β, hβ_unit, gβ, γ, hgβ_meas, hγ_mk, hgβ_mem, hgβ_min, hγ_dis, ?_⟩
  intro _
  obtain ⟨N₀, hN₀⟩ := hthresh hβ_Ioo γ hγ_dis hgβ_min
  obtain ⟨Ck, -, hk_c_bdd⟩ := exists_abs_c_le hLip
  have hc_meas := measurable_c hLip
  refine ⟨N₀, fun n hn ↦ ⟨hN₀ n hn, fun x₀ ↦ ?_⟩⟩
  rw [averageCost_symTeamKernel Pw P0 f hf hc_meas γ x₀,
    optAverageCost_team_eq_finite Pw P0 f hf hc_meas hk_c_bdd x₀]
  exact hN₀ n hn (empStateMap (n + 1) x₀)

/-- **Section 4.3 Theorem 7 (`symEmpPolicyKernel` form)**: existence of `β ∈ (0, 1)`, symmetric
policy `(gβ, γ)`, and population threshold `N₀` achieving `ε`-optimal average cost on `P_N(X)`. -/
theorem exists_beta_nearOptimal_symEmpPolicyKernel
    (hLip : LipschitzRegularity f c Kf Kc) {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
        (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U),
        Measurable gβ ∧ ProbabilityTheory.IsMarkovKernel γ ∧
        (∀ μ, gβ μ ∈ infAdmissibleActions (U := U) μ) ∧
        (∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
          stageCost c μ (gβ μ) +
            β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
              (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
              ∂infTransitionKernel Pw P0 f hf (μ, gβ μ)) ∧
        (∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
          ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
            ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
              ∂((μ : ProbabilityMeasure X) : Measure X)) ∧
        ∀ [ProbabilityTheory.IsMarkovKernel γ], ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∀ (μN : ↥(empiricalSimplex (n + 1) 1 X)),
            |averageCost (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c)
                (HistoryPolicy.ofKernel (symEmpPolicyKernel (n + 1) γ)) μN -
              optAverageCost (finiteAdmissibleActions (U := U) (n + 1))
                (finiteTransitionKernel Pw P0 f hf) (finiteStageCost (n + 1) c) μN| ≤ ε := by
  obtain ⟨β, hβ, gβ, γ, hgβ, hγ, hmem, hmin, hdis, hN₀⟩ :=
    exists_nearOptimal_symDiscountedPolicy Pw P0 f hf hLip hε
  refine ⟨β, hβ, gβ, γ, hgβ, hγ, hmem, hmin, hdis, ?_⟩
  intro _
  obtain ⟨N₀, hN⟩ := hN₀
  exact ⟨N₀, fun n hn ↦ (hN n hn).1⟩

/-- **Section 4.3 Theorem 7 (`symTeamKernel` form)**: existence of `β ∈ (0, 1)`, symmetric
policy `(gβ, γ)`, and population threshold `N₀` achieving `ε`-optimal agent-level team average
cost across all initial state profiles `x₀ : Fin (n + 1) → X`. -/
theorem exists_beta_nearOptimal_symTeamKernel
    (hLip : LipschitzRegularity f c Kf Kc) {ε : ℝ} (hε : 0 < ε) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 1,
      ∃ (gβ : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
        (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U),
        Measurable gβ ∧ ProbabilityTheory.IsMarkovKernel γ ∧
        (∀ μ, gβ μ ∈ infAdmissibleActions (U := U) μ) ∧
        (∀ μ, optDiscountedCost (infAdmissibleActions (U := U))
            (infTransitionKernel Pw P0 f hf) (stageCost c) β μ =
          stageCost c μ (gβ μ) +
            β * ∫ μ₁, optDiscountedCost (infAdmissibleActions (U := U))
              (infTransitionKernel Pw P0 f hf) (stageCost c) β μ₁
              ∂infTransitionKernel Pw P0 f hf (μ, gβ μ)) ∧
        (∀ (μ : TauCeti.WassersteinSpace 1 X) (φ : U × X →ᵇ ℝ),
          ∫ z : U × X, φ z ∂((gβ μ : ProbabilityMeasure (U × X)) : Measure (U × X)) =
            ∫ x : X, (∫ u : U, φ (u, x) ∂(γ (μ, x)))
              ∂((μ : ProbabilityMeasure X) : Measure X)) ∧
        ∀ [ProbabilityTheory.IsMarkovKernel γ], ∃ N₀ : ℕ, ∀ n ≥ N₀,
          ∀ (x₀ : Fin (n + 1) → X),
            |averageCost (vectorKernel Pw P0 f hf) (teamStageCost (n + 1) c)
                (HistoryPolicy.ofKernel (symTeamKernel (n + 1) γ)) x₀ -
              optAverageCost (fun _ ↦ Set.univ) (vectorKernel Pw P0 f hf)
                (teamStageCost (n + 1) c) x₀| ≤ ε := by
  obtain ⟨β, hβ, gβ, γ, hgβ, hγ, hmem, hmin, hdis, hN₀⟩ :=
    exists_nearOptimal_symDiscountedPolicy Pw P0 f hf hLip hε
  refine ⟨β, hβ, gβ, γ, hgβ, hγ, hmem, hmin, hdis, ?_⟩
  intro _
  obtain ⟨N₀, hN⟩ := hN₀
  exact ⟨N₀, fun n hn ↦ (hN n hn).2⟩

end Theorem7

/-! ### 2. Section 4.3 Remark 6: Decentralized Fictitious-Flow Symmetric Policies -/

section Remark6Decentralized

/-- Fictitious infinite-population measure flow along Eq. (`\ref{inf_pop_meas_flow}`) under a
selector `g : P₁(X) → P₁(U × X)` and common-noise sequence `w₀ : ℕ → W₀`. Each agent can evaluate
`decentralizedMeasureFlow ... μ₀ w₀ t` locally from `μ₀` and `w₀` without observing other agents'
states. -/
def decentralizedMeasureFlow {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSpace W₀] (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
    (μ₀ : TauCeti.WassersteinSpace 1 X) (w₀ : ℕ → W₀) : ℕ → TauCeti.WassersteinSpace 1 X
  | 0 => μ₀
  | t + 1 =>
    let μt := decentralizedMeasureFlow Pw f hf g μ₀ w₀ t
    infMeasureFlow Pw f hf μt (g μt) (w₀ t)

/-- Base step `t = 0` of `decentralizedMeasureFlow`. -/
@[simp, grind =]
theorem decentralizedMeasureFlow_zero {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSpace W₀] (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
    (μ₀ : TauCeti.WassersteinSpace 1 X) (w₀ : ℕ → W₀) :
    decentralizedMeasureFlow Pw f hf g μ₀ w₀ 0 = μ₀ := by rfl

/-- Recursive step `t + 1` of `decentralizedMeasureFlow`. -/
@[simp, grind =]
theorem decentralizedMeasureFlow_succ {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSpace W₀] (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
    (μ₀ : TauCeti.WassersteinSpace 1 X) (w₀ : ℕ → W₀) (t : ℕ) :
    decentralizedMeasureFlow Pw f hf g μ₀ w₀ (t + 1) =
      infMeasureFlow Pw f hf (decentralizedMeasureFlow Pw f hf g μ₀ w₀ t)
        (g (decentralizedMeasureFlow Pw f hf g μ₀ w₀ t)) (w₀ t) := by rfl

/-- Borel measurability of `w₀ ↦ decentralizedMeasureFlow Pw f hf g μ₀ w₀ t` whenever `g` is
measurable. -/
theorem measurable_decentralizedMeasureFlow {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U] [MeasurableSpace W]
    [MeasurableSpace W₀] (Pw : Measure W) [IsProbabilityMeasure Pw]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X)} (hg : Measurable g)
    (μ₀ : TauCeti.WassersteinSpace 1 X) (t : ℕ) :
    Measurable (fun w₀ : ℕ → W₀ ↦ decentralizedMeasureFlow Pw f hf g μ₀ w₀ t) := by
  induction t with
  | zero => exact measurable_const
  | succ t ih =>
    have hg_ih : Measurable (fun w₀ : ℕ → W₀ ↦
        g (decentralizedMeasureFlow Pw f hf g μ₀ w₀ t)) := hg.comp ih
    have h_eq : (fun w₀ : ℕ → W₀ ↦ decentralizedMeasureFlow Pw f hf g μ₀ w₀ (t + 1)) =
        (fun p : (TauCeti.WassersteinSpace 1 X × TauCeti.WassersteinSpace 1 (U × X)) × W₀ ↦
          infMeasureFlow Pw f hf p.1.1 p.1.2 p.2) ∘
          (fun w₀ ↦ ((decentralizedMeasureFlow Pw f hf g μ₀ w₀ t,
            g (decentralizedMeasureFlow Pw f hf g μ₀ w₀ t)), w₀ t)) := rfl
    rw [h_eq]
    exact (measurable_infMeasureFlow Pw f hf).comp
      ((ih.prodMk hg_ih).prodMk (measurable_pi_apply t))

/-- Without common noise (`[Subsingleton W₀]`), `infTransitionKernel` is deterministic. -/
theorem infTransitionKernel_eq_dirac_of_subsingleton {X U W W₀ : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace W₀] [Subsingleton W₀] (Pw : Measure W)
    [IsProbabilityMeasure Pw] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (μ : TauCeti.WassersteinSpace 1 X) (Θ : TauCeti.WassersteinSpace 1 (U × X)) (w₀ : W₀) :
    infTransitionKernel Pw P0 f hf (μ, Θ) =
      Measure.dirac (infMeasureFlow Pw f hf μ Θ w₀) := by
  have hP0 : P0 = Measure.dirac w₀ := by
    ext s hs
    by_cases hw : w₀ ∈ s
    · have huniv : s = Set.univ := Set.eq_univ_iff_forall.2 fun w ↦ Subsingleton.elim w w₀ ▸ hw
      rw [huniv, measure_univ, Measure.dirac_apply' _ MeasurableSet.univ,
        Set.indicator_of_mem (Set.mem_univ _), Pi.one_apply]
    · have hemp : s = ∅ := Set.eq_empty_iff_forall_notMem.2 fun w hws ↦
        hw (Subsingleton.elim w₀ w ▸ hws)
      rw [hemp, measure_empty, Measure.dirac_apply' _ MeasurableSet.empty,
        Set.indicator_of_notMem (Set.notMem_empty _)]
  rw [infTransitionKernel_apply, hP0,
    Measure.map_dirac' (measurable_infMeasureFlow_apply Pw hf μ Θ)]

/-- Without common noise (`[Subsingleton W₀]`), `decentralizedMeasureFlow` is a deterministic
sequence independent of `w₀`. -/
theorem decentralizedMeasureFlow_eq_const_of_subsingleton {X U W W₀ : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace W₀] [Subsingleton W₀] (Pw : Measure W)
    [IsProbabilityMeasure Pw] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
    (μ₀ : TauCeti.WassersteinSpace 1 X) (w₀ w₀' : ℕ → W₀) (t : ℕ) :
    decentralizedMeasureFlow Pw f hf g μ₀ w₀ t =
      decentralizedMeasureFlow Pw f hf g μ₀ w₀' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [decentralizedMeasureFlow_succ, ih, Subsingleton.elim (w₀ t) (w₀' t)]

/-- One-step communication-free agent-level Markov kernel using a deterministic or locally
estimated mean-field distribution `μ` and each agent's own local state `x i`. -/
def decentralizedStepTeamKernel (N : ℕ) {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    (μ : TauCeti.WassersteinSpace 1 X) :
    ProbabilityTheory.Kernel (Fin N → X) (Fin N → U) :=
  kernelFinPi N fun i ↦
    γ.comap (fun x : Fin N → X ↦ (μ, x i)) (measurable_const.prodMk (measurable_pi_apply i))

/-- Definitional formula for `decentralizedStepTeamKernel`. -/
theorem decentralizedStepTeamKernel_def (N : ℕ) {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    (μ : TauCeti.WassersteinSpace 1 X) :
    decentralizedStepTeamKernel N γ μ = kernelFinPi N fun i : Fin N ↦
      γ.comap (fun x : Fin N → X ↦ (μ, x i)) (measurable_const.prodMk (measurable_pi_apply i)) :=
  by rfl

/-- `decentralizedStepTeamKernel` is a Markov kernel whenever `γ` is a Markov kernel. -/
instance isMarkovKernel_decentralizedStepTeamKernel (N : ℕ) {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μ : TauCeti.WassersteinSpace 1 X) :
    ProbabilityTheory.IsMarkovKernel (decentralizedStepTeamKernel N γ μ) := by
  rw [decentralizedStepTeamKernel_def]; infer_instance

/-- Evaluation formula for `decentralizedStepTeamKernel`. -/
@[simp, grind =]
theorem decentralizedStepTeamKernel_apply (N : ℕ) {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μ : TauCeti.WassersteinSpace 1 X) (x : Fin N → X) :
    decentralizedStepTeamKernel N γ μ x = Measure.pi fun i ↦ γ (μ, x i) := by
  rw [decentralizedStepTeamKernel_def, kernelFinPi_apply]; rfl

/-- Under `decentralizedStepTeamKernel`, agent `i`'s marginal action law equals `γ (μ, x i)`,
depending strictly on `(μ, x i)` and independent of all other agents' states `x j` (`j ≠ i`). -/
theorem decentralizedStepTeamKernel_map_eval_eq (N : ℕ) {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μ : TauCeti.WassersteinSpace 1 X) (x : Fin N → X)
    (i : Fin N) :
    (decentralizedStepTeamKernel N γ μ x).map (fun u : Fin N → U ↦ u i) = γ (μ, x i) := by
  rw [decentralizedStepTeamKernel_apply]
  exact (measurePreserving_eval (fun j : Fin N ↦ γ (μ, x j)) i).map_eq

/-- Fully decentralized nonstationary team policy driven by an exogenous/locally computed
mean-field schedule `μflow : ℕ → P₁(X)` (such as `decentralizedMeasureFlow`). -/
def decentralizedTeamPolicy (N : ℕ) {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μflow : ℕ → TauCeti.WassersteinSpace 1 X) :
    HistoryPolicy (Fin N → X) (Fin N → U) where
  init := decentralizedStepTeamKernel N γ (μflow 0)
  instInit := inferInstance
  step n := (decentralizedStepTeamKernel N γ (μflow (n + 1))).comap Prod.snd measurable_snd
  instStep _ := inferInstance

/-- Initial action kernel of `decentralizedTeamPolicy`. -/
@[simp, grind =]
theorem decentralizedTeamPolicy_init (N : ℕ) {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μflow : ℕ → TauCeti.WassersteinSpace 1 X) :
    (decentralizedTeamPolicy N γ μflow).init = decentralizedStepTeamKernel N γ (μflow 0) := by rfl

/-- Step action kernel of `decentralizedTeamPolicy`. -/
@[simp, grind =]
theorem decentralizedTeamPolicy_step (N : ℕ) {X U : Type*} [MetricSpace X] [MeasurableSpace X]
    [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μflow : ℕ → TauCeti.WassersteinSpace 1 X) (n : ℕ) :
    (decentralizedTeamPolicy N γ μflow).step n =
      (decentralizedStepTeamKernel N γ (μflow (n + 1))).comap Prod.snd measurable_snd := by rfl

/-- Every decentralized team policy is an admissible team policy (`IsAdmissiblePolicy`). -/
theorem isAdmissiblePolicy_decentralizedTeamPolicy (N : ℕ) {X U : Type*} [MetricSpace X]
    [MeasurableSpace X] [MeasurableSpace U]
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μflow : ℕ → TauCeti.WassersteinSpace 1 X) :
    IsAdmissiblePolicy (fun _ ↦ Set.univ) (decentralizedTeamPolicy N γ μflow) :=
  isAdmissiblePolicy_univ _

/-- Without common noise (`[Subsingleton W₀]`), `decentralizedTeamPolicy` along
`decentralizedMeasureFlow` is independent of the common-noise path `w₀`. -/
theorem decentralizedTeamPolicy_eq_of_subsingleton (N : ℕ) {X U W W₀ : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace U] [MeasurableSpace U]
    [MeasurableSpace W] [MeasurableSpace W₀] [Subsingleton W₀] (Pw : Measure W)
    [IsProbabilityMeasure Pw] (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    (g : TauCeti.WassersteinSpace 1 X → TauCeti.WassersteinSpace 1 (U × X))
    (γ : ProbabilityTheory.Kernel (TauCeti.WassersteinSpace 1 X × X) U)
    [ProbabilityTheory.IsMarkovKernel γ] (μ₀ : TauCeti.WassersteinSpace 1 X) (w₀ w₀' : ℕ → W₀) :
    decentralizedTeamPolicy N γ (decentralizedMeasureFlow Pw f hf g μ₀ w₀) =
      decentralizedTeamPolicy N γ (decentralizedMeasureFlow Pw f hf g μ₀ w₀') := by
  have hflow : decentralizedMeasureFlow Pw f hf g μ₀ w₀ =
      decentralizedMeasureFlow Pw f hf g μ₀ w₀' :=
    funext fun t ↦ decentralizedMeasureFlow_eq_const_of_subsingleton Pw f hf g μ₀ w₀ w₀' t
  rw [hflow]

end Remark6Decentralized

end Papers.arxiv_2309_11744
