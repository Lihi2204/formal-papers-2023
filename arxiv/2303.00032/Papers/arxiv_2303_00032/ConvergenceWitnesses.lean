module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammed S. Al-Abiad, Md. Zoheb Hassan, Md.
   Jahangir Hossain, "Decentralized Model Dissemination Empowered Federated Learning in mmWave
   Aerial-Terrestrial Integrated Networks", arXiv:2303.00032 (v1),
   https://arxiv.org/abs/2303.00032v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00032.Convergence
import Mathlib.Analysis.Calculus.FDeriv.Add
import TauCeti.MeasureTheory.Function.ConditionalExpectation

/-!
# Genuine-Carrier Counterexamples and Joint Non-Vacuity Witness for FedMoD Convergence

Counterexample on a genuine 2-user, 2-dimensional finite-product filtered probability space to the
un-averaged stationarity formulation of Theorem 1, together with a 2-user, 2-dimensional, 2-step
stochastic FedMoD joint non-vacuity witness, from Section III-D of `arXiv:2303.00032v1` under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2303_00032.counterexample_literal_thm1_unaveraged`: on a 2-user (`Fin 2`),
  2-dimensional (`EuclideanSpace ℝ (Fin 2)`) heterogeneous FedMoD system (`m = (9 / 10, 1 / 10)`
  from finite datasets `Du 0 = Finset.range 9`, `Du 1 = {9}`, `Dtot = Finset.range 10`,
  `κ = 9 / 5 > 0`, `L = 1 > 0`, `σ = 1 > 0`, `lr = 1 / 2`, `T = 2`) with independent orthogonal
  Rademacher noises, the un-averaged RHS without `1 / T` is strictly negative (`-1 / 80 < 0`),
  refuting the un-averaged bound at every iterate `t < 2`.
* `Papers.arxiv_2303_00032.fedMoD_joint_nonvacuity_witness`: concrete 2-user, 2-dimensional,
  2-step witness jointly satisfying smoothness, martingale-difference noise, non-IID heterogeneity
  (`κ = 1`), full dissemination, and `ergodic_convergence_bound`.
* `Papers.arxiv_2303_00032.fedMoD_alg1_joint_nonvacuity_witness`: concrete 2-UAV, 2-UD,
  2-dimensional, 2-step hierarchical witness jointly satisfying all hypotheses and conclusions of
  `fedMoD_alg1_complete_graph_convergence`.

## Source correspondence

From `UAV_V5_archived.tex` (`arXiv:2303.00032v1`):

* Section III-C (Algorithm 2 , lines 496–523): `fedMoD_alg1_joint_nonvacuity_witness`.
* Section III-D, Theorem 1 (, , , lines 567–586):
  `counterexample_literal_thm1_unaveraged`, `fedMoD_joint_nonvacuity_witness`.

## Formalization notes

* Section III-D, Theorem 1 (, Equation (14), line 571, and ,
  Equation (17), line 584) omits the `1 / T` averaging factor when telescoping from step `t` to
  `0 .. T`, disproved on a heterogeneous 2-user system in `counterexample_literal_thm1_unaveraged`.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_00032

open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-! ### Genuine-Carrier Counterexample to Literal Theorem 1 and Joint Non-Vacuity Witness -/

private abbrev TwoCoin := Bool × Bool

private def twoCoinFiltration : Filtration ℕ (inferInstance : MeasurableSpace TwoCoin) where
  seq
    | 0 => ⊥
    | 1 => MeasurableSpace.comap Prod.fst (inferInstance : MeasurableSpace Bool)
    | _ + 2 => ⊤
  mono' := by
    have hstep : ∀ n,
        (match n with
          | 0 => (⊥ : MeasurableSpace TwoCoin)
          | 1 => MeasurableSpace.comap Prod.fst inferInstance
          | _ + 2 => ⊤) ≤
        (match n + 1 with
          | 0 => ⊥
          | 1 => MeasurableSpace.comap Prod.fst inferInstance
          | _ + 2 => ⊤) := by
      rintro (_ | _ | _)
      · exact bot_le
      · exact le_top
      · exact le_rfl
    exact monotone_nat_of_le_succ hstep
  le' := by
    rintro (_ | _ | _)
    · exact bot_le
    · exact measurable_fst.comap_le
    · intro _ _
      exact MeasurableSet.of_discrete

private def twoCoinMeasure : Measure TwoCoin :=
  (4⁻¹ : ENNReal) • Measure.dirac (false, false) +
    (4⁻¹ : ENNReal) • Measure.dirac (false, true) +
    (4⁻¹ : ENNReal) • Measure.dirac (true, false) +
    (4⁻¹ : ENNReal) • Measure.dirac (true, true)

private lemma isProbabilityMeasure_twoCoinMeasure : IsProbabilityMeasure twoCoinMeasure where
  measure_univ := by
    simp only [twoCoinMeasure, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul,
      mul_one]
    have h4 : (4⁻¹ : ENNReal) + 4⁻¹ + 4⁻¹ + 4⁻¹ = (2⁻¹ + 2⁻¹ : ENNReal) := by
      have h2 : (4⁻¹ : ENNReal) + 4⁻¹ = 2⁻¹ := by
        rw [show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (by left; norm_num)
          (by left; norm_num), ← mul_add, ENNReal.inv_two_add_inv_two, mul_one]
      rw [h2, add_assoc, h2]
    rw [h4, ENNReal.inv_two_add_inv_two]

private lemma integral_twoCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : TwoCoin → E) :
    ∫ ω, f ω ∂twoCoinMeasure =
      (1 / 4 : ℝ) • f (false, false) + (1 / 4 : ℝ) • f (false, true) +
        (1 / 4 : ℝ) • f (true, false) + (1 / 4 : ℝ) • f (true, true) := by
  have hint (p : TwoCoin) : Integrable f ((4⁻¹ : ENNReal) • Measure.dirac p) :=
    Integrable.smul_measure Integrable.of_finite (by simp)
  have h01 := hint (false, false)
  have h02 := hint (false, true)
  have h03 := hint (true, false)
  have h04 := hint (true, true)
  rw [twoCoinMeasure,
    integral_add_measure ((h01.add_measure h02).add_measure h03) h04,
    integral_add_measure (h01.add_measure h02) h03,
    integral_add_measure h01 h02]
  simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, one_div]

private lemma setIntegral_fst_twoCoinMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : Bool) (f : TwoCoin → E) :
    ∫ ω in Prod.fst ⁻¹' {b}, f ω ∂twoCoinMeasure =
      (1 / 4 : ℝ) • f (b, false) + (1 / 4 : ℝ) • f (b, true) := by
  have hs : MeasurableSet ((Prod.fst : TwoCoin → Bool) ⁻¹' ({b} : Set Bool)) :=
    measurable_fst (measurableSet_singleton b)
  rw [← integral_indicator hs, integral_twoCoinMeasure]
  cases b <;>
    simp [Set.indicator_of_mem, Set.indicator_of_notMem]

private def radSign (b : Bool) : ℝ :=
  if b then 1 else -1

private lemma radSign_sq (b : Bool) : radSign b ^ 2 = 1 := by
  cases b <;> norm_num [radSign]

private lemma stronglyMeasurable_comap_fst {E : Type*} [TopologicalSpace E] (h : Bool → E) :
    StronglyMeasurable[MeasurableSpace.comap (Prod.fst : TwoCoin → Bool) inferInstance]
      (fun ω : TwoCoin ↦ h ω.1) :=
  StronglyMeasurable.comp_measurable StronglyMeasurable.of_discrete
    (Measurable.of_comap_le le_rfl)

private lemma stronglyMeasurable_twoCoin_top {E : Type*} [TopologicalSpace E] (f : TwoCoin → E) :
    StronglyMeasurable[(⊤ : MeasurableSpace TwoCoin)] f := by
  have hf : StronglyMeasurable f := StronglyMeasurable.of_discrete
  exact hf.mono le_top

private lemma isMartingaleDifference_twoCoin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v₀ v₁ : E) :
    IsMartingaleDifference
      (fun t (ω : TwoCoin) ↦ match t with
        | 0 => radSign ω.1 • v₀
        | 1 => radSign ω.2 • v₁
        | _ + 2 => 0)
      twoCoinFiltration twoCoinMeasure := by
  let : IsProbabilityMeasure twoCoinMeasure := isProbabilityMeasure_twoCoinMeasure
  rw [isMartingaleDifference_iff]
  refine ⟨?_, fun _ ↦ Integrable.of_finite, ?_⟩
  · rintro (_ | _ | k)
    · exact stronglyMeasurable_comap_fst fun b ↦ radSign b • v₀
    · exact stronglyMeasurable_twoCoin_top _
    · exact stronglyMeasurable_zero
  · rintro (_ | _ | k)
    · change twoCoinMeasure[fun ω : TwoCoin ↦ radSign ω.1 • v₀ | ⊥] =ᵐ[twoCoinMeasure] 0
      rw [condExp_bot]
      refine Filter.Eventually.of_forall fun _ ↦ ?_
      rw [integral_twoCoinMeasure]
      simp only [radSign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, smul_neg,
        Pi.zero_apply]
      module
    · change twoCoinMeasure[fun ω : TwoCoin ↦ radSign ω.2 • v₁ |
        MeasurableSpace.comap Prod.fst inferInstance] =ᵐ[twoCoinMeasure] 0
      refine (TauCeti.MeasureTheory.ae_eq_condExp_of_forall_setIntegral_fiber_eq
        (μ := twoCoinMeasure) (X := Prod.fst) measurable_fst Integrable.of_finite
        (integrable_zero TwoCoin E _)
        stronglyMeasurable_zero.aestronglyMeasurable fun b ↦ ?_).symm
      rw [Pi.zero_def, integral_zero, setIntegral_fst_twoCoinMeasure]
      simp only [radSign, Bool.false_eq_true, ↓reduceIte, neg_smul, one_smul, smul_neg]
      module
    · change twoCoinMeasure[(0 : TwoCoin → E) | ⊤] =ᵐ[twoCoinMeasure] 0
      rw [condExp_zero]

/-- Shifted quadratic `x ↦ ‖x - c‖ ^ 2 / 2` is `1`-smooth with gradient `x ↦ x - c`. -/
private lemma hasLipschitzGrad_half_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (c : E) :
    TauCeti.HasLipschitzGrad 1 (fun x : E ↦ ‖x - c‖ ^ 2 / 2) (fun x : E ↦ x - c) := by
  rw [TauCeti.hasLipschitzGrad_iff]
  refine ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hbase := (TauCeti.hasLipschitzGrad_half_norm_sq (E := E)).hasFDerivAt (x - c)
    have hsub : HasFDerivAt (fun z : E ↦ z - c) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const c
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using hbase.comp x hsub
  · rw [sub_sub_sub_cancel_right, one_mul]

/-- **Un-Averaged Stationarity Counterexample:** on a genuine 2-user (`Fin 2`), 2-dimensional
(`EuclideanSpace ℝ (Fin 2)`), 4-outcome filtered probability space with finite local datasets
`Du 0 = Finset.range 9`, `Du 1 = {9}`, `Dtot = Finset.range 10`, sample-ratio weights
`m = (9 / 10, 1 / 10)`, heterogeneous empirical quadratics (`Fu 0 x = ‖x - e₀ / 5‖ ^ 2 / 2`,
`Fu 1 x = ‖x + (9 / 5) • e₀‖ ^ 2 / 2`, exact non-IID heterogeneity `κ = 9 / 5 > 0`), `L = 1 > 0`,
`lr = 1 / 2` (satisfying `0 < lr`, `0 ≤ 1 - lr * L = 1 / 2`, and `0 < 1 - 2 * lr ^ 2 * L ^ 2`),
`σ = 1 > 0`, `T = 2`, `w₀ = 0`, and orthogonal Rademacher gradient noises along `e₀` and `e₁`, all
smoothness, noise, heterogeneity, and full-dissemination FedMoD broadcast hypotheses hold, yet the
un-averaged telescoping RHS without `1 / T` equals `-1 / 80 < 0`, violating the un-averaged bound
at every iterate `t < 2`. -/
theorem counterexample_literal_thm1_unaveraged :
    let E := EuclideanSpace ℝ (Fin 2)
    let e0 : E := WithLp.toLp 2 ![1, 0]
    let Uinv : Finset (Fin 2) := Finset.univ
    let Du : Fin 2 → Finset ℕ := fun u ↦ if u = 0 then Finset.range 9 else {9}
    let Dtot : Finset ℕ := Finset.range 10
    let fi : ℕ → E → ℝ := fun i x ↦
      if i < 9 then ‖x - (1 / 5 : ℝ) • e0‖ ^ 2 / 2 else ‖x + (9 / 5 : ℝ) • e0‖ ^ 2 / 2
    let m : Fin 2 → ℝ := fun u ↦ if u = 0 then 9 / 10 else 1 / 10
    let Fu : Fin 2 → E → ℝ := fun u x ↦
      if u = 0 then ‖x - (1 / 5 : ℝ) • e0‖ ^ 2 / 2 else ‖x + (9 / 5 : ℝ) • e0‖ ^ 2 / 2
    let gradFu : Fin 2 → E → E := fun u x ↦
      if u = 0 then x - (1 / 5 : ℝ) • e0 else x + (9 / 5 : ℝ) • e0
    let L : ℝ := 1
    let lr : ℝ := 1 / 2
    let σ : ℝ := 1
    let κ : ℝ := 9 / 5
    let F := weightedLoss Uinv m Fu
    let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
    ∃ (μ : Measure (Bool × Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (w g : ℕ → Fin 2 → Bool × Bool → E),
      let uBar := fun t ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
      IsProbabilityMeasure μ ∧
        (∀ u ∈ Uinv, 0 ≤ m u) ∧ (∑ u ∈ Uinv, m u = 1) ∧
        (∀ u ∈ Uinv, m u = sampleRatio (Du u) Dtot) ∧
        (∀ u ∈ Uinv, ∀ x, Fu u x = empiricalLoss (Du u) fi x) ∧
        0 < L ∧ 0 < σ ∧
        (∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u)) ∧
        HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ ∧
        HasBoundedGradHeterogeneity Uinv m gradFu κ ∧
        ‖gradFu 1 0 - gradF 0‖ = κ ∧
        0 < lr ∧ 0 ≤ 1 - lr * L ∧ 0 < 1 - 2 * lr ^ 2 * L ^ 2 ∧
        (∀ t u ω,
          w (t + 1) u ω =
            weightedModelAvg Uinv m (fun v ↦ localSGDStep lr (w t v ω) (g t v ω))) ∧
        (∀ t, ∀ ω,
          uBar (t + 1) ω = uBar t ω - lr • weightedModelAvg Uinv m (fun u ↦ g t u ω)) ∧
        (∀ t, ∀ u ∈ Uinv, ∀ ω, w t u ω = uBar t ω) ∧
        2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar 2 ω) ∂μ) / lr +
          lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) = -1 / 80 ∧
        ∀ t < 2, ¬ (∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
          2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar 2 ω) ∂μ) / lr +
            lr * L * (∑ u ∈ Uinv, m u * σ ^ 2)) := by
  intro E e0 Uinv Du Dtot fi m Fu gradFu L lr σ κ F gradF
  let e1 : E := WithLp.toLp 2 ![0, 1]
  let μ := twoCoinMeasure
  let ℱ := twoCoinFiltration
  let : IsProbabilityMeasure μ := isProbabilityMeasure_twoCoinMeasure
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_two]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1, Fin.sum_univ_two]
  have he01_orth : ⟪e0, e1⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp [e0, e1, Fin.sum_univ_two]
  let ξ : Fin 2 → ℕ → TwoCoin → E := fun u t ω ↦
    let dir : E := if u = 0 then e0 else e1
    match t with
    | 0 => radSign ω.1 • dir
    | 1 => radSign ω.2 • dir
    | _ + 2 => 0
  let uBarSeq : ℕ → TwoCoin → E :=
    Nat.rec (fun _ ↦ 0) fun t ut ω ↦
      ut ω - lr • (ut ω + weightedModelAvg Uinv m (fun u ↦ ξ u t ω))
  let w : ℕ → Fin 2 → TwoCoin → E := fun t _ ω ↦ uBarSeq t ω
  let g : ℕ → Fin 2 → TwoCoin → E := fun t u ω ↦ gradFu u (w t u ω) + ξ u t ω
  have hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u := fun u _ ↦ by fin_cases u <;> norm_num [m]
  have hm_sum : ∑ u ∈ Uinv, m u = 1 := by
    simp only [Uinv, m, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
    norm_num
  have hm_ratio : ∀ u ∈ Uinv, m u = sampleRatio (Du u) Dtot := by
    intro u _
    fin_cases u <;> simp [m, sampleRatio_def, Du, Dtot]
  have hFu_emp : ∀ u ∈ Uinv, ∀ x, Fu u x = empiricalLoss (Du u) fi x := by
    intro u _ x
    fin_cases u
    · simp only [Fu, Du, Fin.zero_eta, ↓reduceIte, empiricalLoss_def, Finset.card_range]
      have hsum : (∑ i ∈ Finset.range 9, fi i x) =
          ∑ _i ∈ Finset.range 9, ‖x - (1 / 5 : ℝ) • e0‖ ^ 2 / 2 :=
        Finset.sum_congr rfl fun i hi ↦
          ite_eq_left_iff.mpr fun h ↦ (h (Finset.mem_range.1 hi)).elim
      rw [hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      norm_num
      ring
    · simp [Fu, Du, empiricalLoss_def, fi]
  have hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad L (Fu u) (gradFu u) := by
    intro u _
    fin_cases u
    · simpa [Fu, gradFu, L] using hasLipschitzGrad_half_norm_sub_sq ((1 / 5 : ℝ) • e0)
    · have h1 := hasLipschitzGrad_half_norm_sub_sq (-(9 / 5 : ℝ) • e0)
      simpa [Fu, gradFu, L, sub_neg_eq_add] using h1
  have hgradAvg : ∀ x : E, gradF x = x := fun x ↦ by
    simp only [gradF, weightedModelAvg_def, Uinv, m, gradFu, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero]
    module
  have hhet : HasBoundedGradHeterogeneity Uinv m gradFu κ := by
    rw [hasBoundedGradHeterogeneity_iff]
    refine ⟨by norm_num [κ], fun u _ x ↦ ?_⟩
    rw [show weightedModelAvg Uinv m (fun v ↦ gradFu v x) = x from hgradAvg x]
    fin_cases u
    · change ‖(x - (1 / 5 : ℝ) • e0) - x‖ ≤ 9 / 5
      rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm]
      norm_num
    · change ‖(x + (9 / 5 : ℝ) • e0) - x‖ ≤ 9 / 5
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have hhet_exact : ‖gradFu 1 0 - gradF 0‖ = κ := by
    rw [hgradAvg 0]
    change ‖((0 : E) + (9 / 5 : ℝ) • e0) - 0‖ = 9 / 5
    rw [zero_add, sub_zero, norm_smul, Real.norm_of_nonneg (by norm_num), he0_norm, mul_one]
  have huBar_avg : ∀ t ω, weightedModelAvg Uinv m (fun v ↦ w t v ω) = uBarSeq t ω := fun t ω ↦ by
    rw [weightedModelAvg_def]
    simp only [w, ← Finset.sum_smul, hm_sum, one_smul]
  have hconst_avg : ∀ (c : E), weightedModelAvg Uinv m (fun _ ↦ c) = c := fun c ↦ by
    rw [weightedModelAvg_def, ← Finset.sum_smul, hm_sum, one_smul]
  have hg_avg : ∀ t ω, weightedModelAvg Uinv m (fun u ↦ g t u ω) =
      uBarSeq t ω + weightedModelAvg Uinv m (fun u ↦ ξ u t ω) := fun t ω ↦ by
    simp only [g, w, weightedModelAvg_def, smul_add, Finset.sum_add_distrib]
    congr 1
    simpa only [gradF, weightedModelAvg_def] using hgradAvg (uBarSeq t ω)
  have hevol_w : ∀ t u ω,
      w (t + 1) u ω = weightedModelAvg Uinv m (fun v ↦ localSGDStep lr (w t v ω) (g t v ω)) := by
    intro t u ω
    rw [weightedModelAvg_localSGDStep, huBar_avg t ω, hg_avg t ω]
  have hevol_uBar : ∀ t ω,
      weightedModelAvg Uinv m (fun u ↦ w (t + 1) u ω) =
        weightedModelAvg Uinv m (fun u ↦ w t u ω) -
          lr • weightedModelAvg Uinv m (fun u ↦ g t u ω) := by
    intro t ω
    rw [huBar_avg (t + 1) ω, huBar_avg t ω, hg_avg t ω]
  have hdiss : ∀ t, ∀ u ∈ Uinv, ∀ ω,
      w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω) := fun t _ _ ω ↦ (huBar_avg t ω).symm
  have hnoise : HasClientNoiseAssumptions ℱ μ Uinv gradFu w g σ := by
    rw [hasClientNoiseAssumptions_iff]
    have hdiff_eq : ∀ u t ω, g t u ω - gradFu u (w t u ω) = ξ u t ω :=
      fun _ _ _ ↦ add_sub_cancel_left _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _ | k) u _
      · exact stronglyMeasurable_const
      · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (uBarSeq 1)
        have hfn : uBarSeq 1 = fun ω : TwoCoin ↦
            (0 : E) - lr • ((0 : E) + ((9 / 10 : ℝ) • (radSign ω.1 • e0) +
              (1 / 10 : ℝ) • (radSign ω.1 • e1))) := funext fun ω ↦ by
          change (0 : E) - lr • ((0 : E) + weightedModelAvg Uinv m (fun u ↦ ξ u 0 ω)) = _
          rw [weightedModelAvg_def, Fin.sum_univ_two]
          rfl
        rw [hfn]
        exact stronglyMeasurable_comap_fst fun b ↦
          (0 : E) - lr • ((0 : E) + ((9 / 10 : ℝ) • (radSign b • e0) +
            (1 / 10 : ℝ) • (radSign b • e1)))
      · exact stronglyMeasurable_twoCoin_top _
    · intro _ _ _; exact MemLp.of_discrete
    · rintro (_ | k) u _
      · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (g 0 u)
        let dir : E := if u = 0 then e0 else e1
        have hfn : g 0 u = fun ω : TwoCoin ↦ gradFu u 0 + radSign ω.1 • dir := funext fun _ ↦ rfl
        rw [hfn]
        exact stronglyMeasurable_comap_fst fun b ↦ gradFu u 0 + radSign b • dir
      · exact stronglyMeasurable_twoCoin_top _
    · intro _ _ _; exact MemLp.of_discrete
    · intro u _
      simp_rw [hdiff_eq u]
      exact isMartingaleDifference_twoCoin (if u = 0 then e0 else e1) (if u = 0 then e0 else e1)
    · rintro (_ | _ | k) u _
      · simp_rw [hdiff_eq u]
        have hsq : ∀ ω, ‖ξ u 0 ω‖ ^ 2 = 1 := fun ω ↦ by
          fin_cases u <;>
            simp [ξ, norm_smul, Real.norm_eq_abs, sq_abs, radSign_sq, he0_norm, he1_norm]
        simp_rw [hsq]; simp [σ]
      · simp_rw [hdiff_eq u]
        have hsq : ∀ ω, ‖ξ u 1 ω‖ ^ 2 = 1 := fun ω ↦ by
          fin_cases u <;>
            simp [ξ, norm_smul, Real.norm_eq_abs, sq_abs, radSign_sq, he0_norm, he1_norm]
        simp_rw [hsq]; simp [σ]
      · simp_rw [hdiff_eq u]
        simp [ξ, σ]
    · intro t u _ v _ huv
      simp_rw [hdiff_eq]
      have hpt_zero : ∀ ω, ⟪ξ u t ω, ξ v t ω⟫ = 0 := fun ω ↦ by
        rcases t with _ | _ | k
        · fin_cases u <;> fin_cases v
          · exact (huv rfl).elim
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, he01_orth]
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1, he01_orth]
          · exact (huv rfl).elim
        · fin_cases u <;> fin_cases v
          · exact (huv rfl).elim
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, he01_orth]
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1, he01_orth]
          · exact (huv rfl).elim
        · simp [ξ]
      simp_rw [hpt_zero, integral_zero]
  have hF_eval : ∀ x : E, F x = ‖x‖ ^ 2 / 2 + 9 / 50 := fun x ↦ by
    have he0_sq : ‖e0‖ ^ 2 = 1 := by rw [he0_norm, one_pow]
    have h0 : ‖x - (1 / 5 : ℝ) • e0‖ ^ 2 = ‖x‖ ^ 2 - (2 / 5 : ℝ) * ⟪x, e0⟫ + 1 / 25 := by
      rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_right,
        he0_norm]
      ring
    have h1 : ‖x + (9 / 5 : ℝ) • e0‖ ^ 2 = ‖x‖ ^ 2 + (18 / 5 : ℝ) * ⟪x, e0⟫ + 81 / 25 := by
      rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), real_inner_smul_right,
        he0_norm]
      ring
    simp only [F, weightedLoss_def, Uinv, m, Fu, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      one_ne_zero, h0, h1]
    ring
  have hrhs :
      2 * (∫ ω, F (weightedModelAvg Uinv m (fun u ↦ w 0 u ω)) ∂μ -
          ∫ ω, F (weightedModelAvg Uinv m (fun u ↦ w 2 u ω)) ∂μ) / lr +
        lr * L * (∑ u ∈ Uinv, m u * σ ^ 2) = -1 / 80 := by
    let dirSum : E := (9 / 10 : ℝ) • e0 + (1 / 10 : ℝ) • e1
    have hdir_sq : ‖dirSum‖ ^ 2 = 41 / 50 := by
      simp only [dirSum]
      rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num),
        Real.norm_of_nonneg (by norm_num), he0_norm, he1_norm, real_inner_smul_left,
        real_inner_smul_right, he01_orth]
      norm_num
    have hxi_eval : ∀ (b : Bool),
        weightedModelAvg Uinv m (fun u ↦ radSign b • (if u = 0 then e0 else e1)) =
          radSign b • dirSum := fun b ↦ by
      simp only [weightedModelAvg_def, Uinv, m, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        one_ne_zero]
      simp only [dirSum]
      module
    have hu1 : ∀ ω : TwoCoin, uBarSeq 1 ω = (-(1 / 2 : ℝ) * radSign ω.1) • dirSum := fun ω ↦ by
      change (0 : E) - (1 / 2 : ℝ) • ((0 : E) +
        weightedModelAvg Uinv m (fun u ↦ radSign ω.1 • (if u = 0 then e0 else e1))) = _
      rw [hxi_eval ω.1, zero_add, zero_sub, smul_smul, neg_mul, neg_smul]
    have hu2 : ∀ ω : TwoCoin,
        uBarSeq 2 ω = (-(1 / 4 : ℝ) * radSign ω.1 - (1 / 2 : ℝ) * radSign ω.2) • dirSum :=
      fun ω ↦ by
        change uBarSeq 1 ω - (1 / 2 : ℝ) • (uBarSeq 1 ω +
          weightedModelAvg Uinv m (fun u ↦ radSign ω.2 • (if u = 0 then e0 else e1))) = _
        rw [hu1 ω, hxi_eval ω.2]
        module
    have hu0_int : ∫ ω, F (weightedModelAvg Uinv m (fun u ↦ w 0 u ω)) ∂μ = 9 / 50 := by
      have hconst : ∀ ω, F (weightedModelAvg Uinv m (fun u ↦ w 0 u ω)) = 9 / 50 := fun ω ↦ by
        rw [huBar_avg 0 ω, show uBarSeq 0 ω = 0 from rfl, hF_eval 0, norm_zero]
        norm_num
      simp_rw [hconst, integral_const]
      simp
    have hu2_int : ∫ ω, F (weightedModelAvg Uinv m (fun u ↦ w 2 u ω)) ∂μ = 9 / 50 + 41 / 320 := by
      have hval : ∀ ω : TwoCoin, F (weightedModelAvg Uinv m (fun u ↦ w 2 u ω)) =
          ((-(1 / 4 : ℝ) * radSign ω.1 - (1 / 2 : ℝ) * radSign ω.2) ^ 2 * (41 / 50)) / 2 +
            9 / 50 := fun ω ↦ by
        rw [huBar_avg 2 ω, hu2 ω, hF_eval, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hdir_sq]
      simp_rw [hval]
      rw [integral_twoCoinMeasure]
      norm_num [radSign]
    rw [hu0_int, hu2_int]
    simp only [Uinv, m, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero, lr, L, σ]
    norm_num
  refine ⟨μ, ℱ, w, g, this, hm_nonneg, hm_sum, hm_ratio, hFu_emp, by norm_num [L], by norm_num [σ],
    hsmooth, hnoise, hhet, hhet_exact, by norm_num, by norm_num, by norm_num, hevol_w, hevol_uBar,
    hdiss, hrhs, ?_⟩
  intro t _ hcontra
  have hnonneg : 0 ≤ ∫ ω, ‖gradF (weightedModelAvg Uinv m (fun u ↦ w t u ω))‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  rw [hrhs] at hcontra
  linarith

private abbrev witnessE := EuclideanSpace ℝ (Fin 2)
private abbrev witnessE0 : witnessE := WithLp.toLp 2 ![1, 0]
private abbrev witnessM : Fin 2 → ℝ := fun _ ↦ 1 / 2
private abbrev witnessFu : Fin 2 → witnessE → ℝ := fun u x ↦
  if u = 0 then ‖x - witnessE0‖ ^ 2 / 2 else ‖x + witnessE0‖ ^ 2 / 2
private abbrev witnessGradFu : Fin 2 → witnessE → witnessE := fun u x ↦
  if u = 0 then x - witnessE0 else x + witnessE0

private lemma twoUserWitnessCore :
    ∃ (w g : ℕ → Fin 2 → TwoCoin → witnessE),
      (∀ u ∈ (Finset.univ : Finset (Fin 2)), 0 ≤ witnessM u) ∧
      (∑ u ∈ (Finset.univ : Finset (Fin 2)), witnessM u = 1) ∧
      (∀ u ∈ (Finset.univ : Finset (Fin 2)),
        TauCeti.HasLipschitzGrad 1 (witnessFu u) (witnessGradFu u)) ∧
      HasClientNoiseAssumptions twoCoinFiltration twoCoinMeasure Finset.univ witnessGradFu w g 1 ∧
      HasBoundedGradHeterogeneity Finset.univ witnessM witnessGradFu 1 ∧
      ‖witnessGradFu 0 0 - weightedModelAvg Finset.univ witnessM (fun v ↦ witnessGradFu v 0)‖ = 1 ∧
      (∀ u ∈ (Finset.univ : Finset (Fin 2)), ∀ ω, w 0 u ω = (0 : witnessE)) ∧
      (∀ t u ω,
        w (t + 1) u ω =
          weightedModelAvg Finset.univ witnessM
            (fun v ↦ localSGDStep (1 / 2 : ℝ) (w t v ω) (g t v ω))) ∧
      (∀ t < 2, ∀ u ∈ (Finset.univ : Finset (Fin 2)), ∀ ω,
        w t u ω = weightedModelAvg Finset.univ witnessM (fun v ↦ w t v ω)) ∧
      (∀ t < 2, ∀ ω,
        weightedModelAvg Finset.univ witnessM (fun u ↦ w (t + 1) u ω) =
          weightedModelAvg Finset.univ witnessM (fun u ↦ w t u ω) -
            (1 / 2 : ℝ) • weightedModelAvg Finset.univ witnessM (fun u ↦ g t u ω)) := by
  let E := witnessE
  let e0 : E := witnessE0
  let Uinv : Finset (Fin 2) := Finset.univ
  let m : Fin 2 → ℝ := witnessM
  let Fu : Fin 2 → E → ℝ := witnessFu
  let gradFu : Fin 2 → E → E := witnessGradFu
  let e1 : E := WithLp.toLp 2 ![0, 1]
  let : IsProbabilityMeasure twoCoinMeasure := isProbabilityMeasure_twoCoinMeasure
  have he0_norm : ‖e0‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e0, Fin.sum_univ_two]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e1, Fin.sum_univ_two]
  have he01_orth : ⟪e0, e1⟫ = 0 := by
    rw [PiLp.inner_apply]
    simp [e0, e1, Fin.sum_univ_two]
  let ξ : Fin 2 → ℕ → TwoCoin → E := fun u t ω ↦
    let dir : E := if u = 0 then e0 else e1
    match t with
    | 0 => radSign ω.1 • dir
    | 1 => radSign ω.2 • dir
    | _ + 2 => 0
  let lr : ℝ := 1 / 2
  let uBarSeq : ℕ → TwoCoin → E :=
    Nat.rec (fun _ ↦ 0) fun t ut ω ↦
      ut ω - lr • (ut ω + weightedModelAvg Uinv m (fun u ↦ ξ u t ω))
  let w : ℕ → Fin 2 → TwoCoin → E := fun t _ ω ↦ uBarSeq t ω
  let g : ℕ → Fin 2 → TwoCoin → E := fun t u ω ↦ gradFu u (w t u ω) + ξ u t ω
  have hm_nonneg : ∀ u ∈ Uinv, 0 ≤ m u := fun _ _ ↦ by norm_num [m]
  have hm_sum : ∑ u ∈ Uinv, m u = 1 := by simp [Uinv, m]
  have hsmooth : ∀ u ∈ Uinv, TauCeti.HasLipschitzGrad 1 (Fu u) (gradFu u) := by
    intro u _
    fin_cases u
    · exact hasLipschitzGrad_half_norm_sub_sq e0
    · change TauCeti.HasLipschitzGrad 1 (fun x ↦ ‖x + e0‖ ^ 2 / 2) (fun x ↦ x + e0)
      simpa only [sub_neg_eq_add] using hasLipschitzGrad_half_norm_sub_sq (-e0)
  have hgradAvg : ∀ x : E, weightedModelAvg Uinv m (fun v ↦ gradFu v x) = x := fun x ↦ by
    rw [weightedModelAvg_def]
    simp only [Uinv, m, gradFu, witnessM, witnessGradFu, Fin.sum_univ_two, Fin.isValue,
      ↓reduceIte, one_ne_zero]
    module
  have hhet : HasBoundedGradHeterogeneity Uinv m gradFu 1 := by
    rw [hasBoundedGradHeterogeneity_iff]
    refine ⟨by norm_num, fun u _ x ↦ ?_⟩
    rw [hgradAvg x]
    fin_cases u
    · change ‖(x - e0) - x‖ ≤ 1
      rw [sub_sub_cancel_left, norm_neg, he0_norm]
    · change ‖(x + e0) - x‖ ≤ 1
      rw [add_sub_cancel_left, he0_norm]
  have hhet_exact : ‖gradFu 0 0 - weightedModelAvg Uinv m (fun v ↦ gradFu v 0)‖ = 1 := by
    rw [hgradAvg 0]
    change ‖((0 : E) - e0) - 0‖ = 1
    rw [sub_zero, zero_sub, norm_neg, he0_norm]
  have huBar_avg : ∀ t ω, weightedModelAvg Uinv m (fun v ↦ w t v ω) = uBarSeq t ω := fun t ω ↦ by
    rw [weightedModelAvg_def]
    simp only [w, ← Finset.sum_smul, hm_sum, one_smul]
  have hg_avg : ∀ t ω, weightedModelAvg Uinv m (fun u ↦ g t u ω) =
      uBarSeq t ω + weightedModelAvg Uinv m (fun u ↦ ξ u t ω) := fun t ω ↦ by
    simp only [g, w, weightedModelAvg_def, smul_add, Finset.sum_add_distrib]
    congr 1
    simpa only [weightedModelAvg_def] using hgradAvg (uBarSeq t ω)
  have hw0 : ∀ u ∈ Uinv, ∀ ω, w 0 u ω = (0 : E) := fun _ _ _ ↦ rfl
  have hw_step : ∀ t u ω,
      w (t + 1) u ω = weightedModelAvg Uinv m (fun v ↦ localSGDStep lr (w t v ω) (g t v ω)) := by
    intro t u ω
    rw [weightedModelAvg_localSGDStep, huBar_avg t ω, hg_avg t ω]
  have hdiss : ∀ t < 2, ∀ u ∈ Uinv, ∀ ω,
      w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω) := fun t _ _ _ ω ↦ (huBar_avg t ω).symm
  have hevol : ∀ t < 2, ∀ ω,
      weightedModelAvg Uinv m (fun u ↦ w (t + 1) u ω) =
        weightedModelAvg Uinv m (fun u ↦ w t u ω) -
          lr • weightedModelAvg Uinv m (fun u ↦ g t u ω) := by
    intro t _ ω
    rw [huBar_avg (t + 1) ω, huBar_avg t ω, hg_avg t ω]
  have hnoise : HasClientNoiseAssumptions twoCoinFiltration twoCoinMeasure Uinv gradFu w g 1 := by
    rw [hasClientNoiseAssumptions_iff]
    have hdiff_eq : ∀ u t ω, g t u ω - gradFu u (w t u ω) = ξ u t ω :=
      fun _ _ _ ↦ add_sub_cancel_left _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (_ | _ | k) u _
      · exact stronglyMeasurable_const
      · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (uBarSeq 1)
        have hfn : uBarSeq 1 = fun ω : TwoCoin ↦
            (0 : E) - lr • ((0 : E) + ((1 / 2 : ℝ) • (radSign ω.1 • e0) +
              (1 / 2 : ℝ) • (radSign ω.1 • e1))) := funext fun ω ↦ by
          change (0 : E) - lr • ((0 : E) + weightedModelAvg Uinv m (fun u ↦ ξ u 0 ω)) = _
          rw [weightedModelAvg_def, Fin.sum_univ_two]
          rfl
        rw [hfn]
        exact stronglyMeasurable_comap_fst fun b ↦
          (0 : E) - lr • ((0 : E) + ((1 / 2 : ℝ) • (radSign b • e0) +
            (1 / 2 : ℝ) • (radSign b • e1)))
      · exact stronglyMeasurable_twoCoin_top _
    · intro _ _ _; exact MemLp.of_discrete
    · rintro (_ | k) u _
      · change StronglyMeasurable[MeasurableSpace.comap Prod.fst inferInstance] (g 0 u)
        let dir : E := if u = 0 then e0 else e1
        have hfn : g 0 u = fun ω : TwoCoin ↦ gradFu u 0 + radSign ω.1 • dir := funext fun _ ↦ rfl
        rw [hfn]
        exact stronglyMeasurable_comap_fst fun b ↦ gradFu u 0 + radSign b • dir
      · exact stronglyMeasurable_twoCoin_top _
    · intro _ _ _; exact MemLp.of_discrete
    · intro u _
      simp_rw [hdiff_eq u]
      exact isMartingaleDifference_twoCoin (if u = 0 then e0 else e1) (if u = 0 then e0 else e1)
    · rintro (_ | _ | k) u _
      · simp_rw [hdiff_eq u]
        have hsq : ∀ ω, ‖ξ u 0 ω‖ ^ 2 = 1 := fun ω ↦ by
          fin_cases u <;>
            simp [ξ, norm_smul, Real.norm_eq_abs, sq_abs, radSign_sq, he0_norm, he1_norm]
        simp_rw [hsq]; simp
      · simp_rw [hdiff_eq u]
        have hsq : ∀ ω, ‖ξ u 1 ω‖ ^ 2 = 1 := fun ω ↦ by
          fin_cases u <;>
            simp [ξ, norm_smul, Real.norm_eq_abs, sq_abs, radSign_sq, he0_norm, he1_norm]
        simp_rw [hsq]; simp
      · simp_rw [hdiff_eq u]
        simp [ξ]
    · intro t u _ v _ huv
      simp_rw [hdiff_eq]
      have hpt_zero : ∀ ω, ⟪ξ u t ω, ξ v t ω⟫ = 0 := fun ω ↦ by
        rcases t with _ | _ | k
        · fin_cases u <;> fin_cases v
          · exact (huv rfl).elim
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, he01_orth]
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1, he01_orth]
          · exact (huv rfl).elim
        · fin_cases u <;> fin_cases v
          · exact (huv rfl).elim
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, he01_orth]
          · simp [ξ, real_inner_smul_left, real_inner_smul_right, real_inner_comm e0 e1, he01_orth]
          · exact (huv rfl).elim
        · simp [ξ]
      simp_rw [hpt_zero, integral_zero]
  exact ⟨w, g, hm_nonneg, hm_sum, hsmooth, hnoise, hhet, hhet_exact, hw0, hw_step, hdiss, hevol⟩

/-- **Intended-Domain Joint Non-Vacuity Witness:** a genuine 2-user (`Fin 2`), 2-dimensional
(`EuclideanSpace ℝ (Fin 2)`), 2-step (`T = 2`) stochastic FedMoD system with heterogeneous local
quadratics `Fu 0 x = ‖x - e₀‖ ^ 2 / 2` and `Fu 1 x = ‖x + e₀‖ ^ 2 / 2` (exact non-IID
heterogeneity `κ = 1 > 0`) and orthogonal Rademacher gradient noises along `e₀` and `e₁`
(`σ = 1 > 0`) jointly satisfies all smoothness, martingale-difference noise, heterogeneity, and
ergodic convergence hypotheses. -/
theorem fedMoD_joint_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e0 : E := WithLp.toLp 2 ![1, 0]
    let Uinv : Finset (Fin 2) := Finset.univ
    let m : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Fu : Fin 2 → E → ℝ := fun u x ↦
      if u = 0 then ‖x - e0‖ ^ 2 / 2 else ‖x + e0‖ ^ 2 / 2
    let gradFu : Fin 2 → E → E := fun u x ↦
      if u = 0 then x - e0 else x + e0
    ∃ (μ : Measure (Bool × Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (w g : ℕ → Fin 2 → Bool × Bool → E),
      IsProbabilityMeasure μ ∧
      (∀ u ∈ Uinv, 0 ≤ m u) ∧ (∑ u ∈ Uinv, m u = 1) ∧
      (∀ u ∈ Uinv, TauCeti.HasLipschitzGrad 1 (Fu u) (gradFu u)) ∧
      HasClientNoiseAssumptions ℱ μ Uinv gradFu w g 1 ∧
      HasBoundedGradHeterogeneity Uinv m gradFu 1 ∧
      ‖gradFu 0 0 - weightedModelAvg Uinv m (fun v ↦ gradFu v 0)‖ = 1 ∧
      (∀ t < 2, ∀ u ∈ Uinv, ∀ ω, w t u ω = weightedModelAvg Uinv m (fun v ↦ w t v ω)) ∧
      (∀ t < 2, ∀ ω,
        weightedModelAvg Uinv m (fun u ↦ w (t + 1) u ω) =
          weightedModelAvg Uinv m (fun u ↦ w t u ω) -
            (1 / 2 : ℝ) • weightedModelAvg Uinv m (fun u ↦ g t u ω)) ∧
      ((2 : ℝ))⁻¹ * ∑ t ∈ Finset.range 2,
          ∫ ω, ‖weightedModelAvg Uinv m
            (fun u ↦ gradFu u (weightedModelAvg Uinv m (fun v ↦ w t v ω)))‖ ^ 2 ∂μ ≤
        2 * (∫ ω, weightedLoss Uinv m Fu (weightedModelAvg Uinv m (fun v ↦ w 0 v ω)) ∂μ -
            ∫ ω, weightedLoss Uinv m Fu (weightedModelAvg Uinv m (fun v ↦ w 2 v ω)) ∂μ) /
            ((1 / 2 : ℝ) * (2 : ℝ)) +
          (1 / 2 : ℝ) * 1 * (∑ u ∈ Uinv, m u * 1 ^ 2) := by
  let : IsProbabilityMeasure twoCoinMeasure := isProbabilityMeasure_twoCoinMeasure
  obtain ⟨w, g, hm_nonneg, hm_sum, hsmooth, hnoise, hhet, hhet_exact, _, _, hdiss, hevol⟩ :=
    twoUserWitnessCore
  refine ⟨twoCoinMeasure, twoCoinFiltration, w, g,
    this, hm_nonneg, hm_sum, hsmooth, hnoise, hhet, hhet_exact, hdiss, hevol, ?_⟩
  exact ergodic_convergence_bound hm_nonneg hm_sum (by norm_num) hsmooth hnoise
    (by norm_num) (by norm_num) (by decide) hdiss hevol

/-- **End-to-End Algorithm 2 Joint Non-Vacuity Witness:** a concrete 2-UAV (`Fin 2`), 2-UD
(`Fin 2`), 2-dimensional (`EuclideanSpace ℝ (Fin 2)`), 2-step (`T = 2`) stochastic FedMoD system
with disjoint singleton UAV clusters `Uk k = {k}`, hierarchical weights
`m u = mTilde k * mHat k u = 1 / 2`, heterogeneous quadratics (`κ = 1`), orthogonal Rademacher
noises (`σ = 1`), and complete-graph dissemination (`e = Equiv.refl (Fin 2)`, `k₀ = 0`) jointly
satisfying all hypotheses and conclusions of `fedMoD_alg1_complete_graph_convergence`. -/
theorem fedMoD_alg1_joint_nonvacuity_witness :
    let E := EuclideanSpace ℝ (Fin 2)
    let e0 : E := WithLp.toLp 2 ![1, 0]
    let Uk : Fin 2 → Finset (Fin 2) := fun k ↦ {k}
    let Uinv : Finset (Fin 2) := Finset.univ
    let mTilde : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let mHat : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1
    let m : Fin 2 → ℝ := fun _ ↦ 1 / 2
    let Fu : Fin 2 → E → ℝ := fun u x ↦
      if u = 0 then ‖x - e0‖ ^ 2 / 2 else ‖x + e0‖ ^ 2 / 2
    let gradFu : Fin 2 → E → E := fun u x ↦
      if u = 0 then x - e0 else x + e0
    let e : Fin (Fintype.card (Fin 2)) ≃ Fin 2 := Equiv.refl (Fin 2)
    let k₀ : Fin 2 := 0
    ∃ (μ : Measure (Bool × Bool))
      (ℱ : Filtration ℕ (inferInstance : MeasurableSpace (Bool × Bool)))
      (w g : ℕ → Fin 2 → Bool × Bool → E)
      (w₀ : Bool × Bool → E),
      let F := weightedLoss Uinv m Fu
      let gradF := fun x ↦ weightedModelAvg Uinv m (fun u ↦ gradFu u x)
      let uBar := fun t ω ↦ weightedModelAvg Uinv m (fun u ↦ w t u ω)
      IsProbabilityMeasure μ ∧
      ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint Uk ∧
      Finset.univ.biUnion Uk = Uinv ∧
      (∀ u ∈ Uinv, 0 ≤ m u) ∧ (∑ u ∈ Uinv, m u = 1) ∧
      (∀ k : Fin 2, ∀ u ∈ Uk k, m u = mTilde k * mHat k u) ∧
      (∀ u ∈ Uinv, TauCeti.HasLipschitzGrad 1 (Fu u) (gradFu u)) ∧
      HasClientNoiseAssumptions ℱ μ Uinv gradFu w g 1 ∧
      HasBoundedGradHeterogeneity Uinv m gradFu 1 ∧
      (∀ u ∈ Uinv, ∀ ω, w 0 u ω = w₀ ω) ∧
      (∀ t < 2, ∀ u ∈ Uinv, ∀ ω,
        w (t + 1) u ω = weightedModelAvg
          (seqBroadcastState (⊤ : SimpleGraph (Fin 2)) initKnownModels (List.ofFn e) k₀) mTilde
          (fun k ↦ weightedModelAvg (Uk k) (mHat k)
            (fun u' ↦ localSGDStep (1 / 2 : ℝ) (w t u' ω) (g t u' ω)))) ∧
      (∀ t < 2, ∀ ω, consensusDeviation Uinv m (fun u ↦ w t u ω) = 0) ∧
      ((2 : ℝ))⁻¹ * ∑ t ∈ Finset.range 2, ∫ ω, ‖gradF (uBar t ω)‖ ^ 2 ∂μ ≤
        2 * (∫ ω, F (uBar 0 ω) ∂μ - ∫ ω, F (uBar 2 ω) ∂μ) / ((1 / 2 : ℝ) * (2 : ℝ)) +
          (1 / 2 : ℝ) * 1 * (∑ u ∈ Uinv, m u * 1 ^ 2) := by
  intro E e0 Uk Uinv mTilde mHat m Fu gradFu e k₀
  let : IsProbabilityMeasure twoCoinMeasure := isProbabilityMeasure_twoCoinMeasure
  obtain ⟨w, g, hm_nonneg, hm_sum, hsmooth, hnoise, hhet, _, hw0, hw_step, _, _⟩ :=
    twoUserWitnessCore
  let w₀ : TwoCoin → E := fun _ ↦ 0
  have hdisj : ((Finset.univ : Finset (Fin 2)) : Set (Fin 2)).PairwiseDisjoint Uk :=
    fun _ _ _ _ hij ↦ Finset.disjoint_singleton.2 hij
  have hpart : Finset.univ.biUnion Uk = Uinv := by
    ext u
    simp [Uk, Uinv]
  have hm_factor : ∀ k : Fin 2, ∀ u ∈ Uk k, m u = mTilde k * mHat k u :=
    fun _ _ _ ↦ by norm_num [m, mTilde, mHat]
  have hall :
      seqBroadcastState (⊤ : SimpleGraph (Fin 2)) initKnownModels (List.ofFn e) k₀ =
        Finset.univ :=
    hasAllModels_iff.1 (hasAllModels_seqBroadcastState_top e k₀).2.1
  have hbroadcast : ∀ t < 2, ∀ u ∈ Uinv, ∀ ω,
      w (t + 1) u ω = weightedModelAvg
        (seqBroadcastState (⊤ : SimpleGraph (Fin 2)) initKnownModels (List.ofFn e) k₀) mTilde
        (fun k ↦ weightedModelAvg (Uk k) (mHat k)
          (fun u' ↦ localSGDStep (1 / 2 : ℝ) (w t u' ω) (g t u' ω))) := by
    intro t _ u _ ω
    rw [hall, hierarchical_model_aggregation hdisj hpart (fun k _ u' hu' ↦ hm_factor k u' hu')]
    exact hw_step t u ω
  obtain ⟨hcons, herg⟩ :=
    fedMoD_alg1_complete_graph_convergence hdisj hpart hm_nonneg hm_sum hm_factor (by norm_num)
      hsmooth hnoise (by norm_num) (by norm_num) (by decide) hw0 e k₀ hbroadcast
  exact ⟨twoCoinMeasure, twoCoinFiltration, w, g, w₀,
    this, hdisj, hpart, hm_nonneg, hm_sum, hm_factor, hsmooth, hnoise, hhet, hw0, hbroadcast,
    hcons, herg⟩

end Papers.arxiv_2303_00032
