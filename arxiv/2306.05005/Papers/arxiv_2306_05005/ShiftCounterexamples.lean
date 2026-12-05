module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiao Yang, Ercai Chen, Xiaoyao Zhou,
   "Non-dense orbit sets carry full metric mean dimension", arXiv:2306.05005 (v2),
   https://arxiv.org/abs/2306.05005v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2306_05005/README.md.
-/

public import Papers.arxiv_2306_05005.ShiftExplicitShadow

/-!
# Concrete Two-Sided Shift Counterexamples to Compiled-Source Discrepancies

This module provides explicit compiling counterexamples on positive-dimension two-sided full shift
systems refuting three compiled statements of `arXiv:2306.05005` under **all** standing and local
hypotheses of Section 3.1 (including `(3.3)`, `(3.4)`, `(3.5)`, and `(3.6)`). Verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2306_05005.erratum1_weakStar_not_convergent`: compact shift counterexample to
  full-sequence weak$^*$ convergence (`main.tex:387–391`).
- `Papers.arxiv_2306_05005.iInter_closure_cylinderShadowSet_eq_empty`: general emptiness of the
  intersection over level-`k` cylinder closures whenever `2 ≤ Fintype.card (G.Prefix k)`.
- `Papers.arxiv_2306_05005.erratum2_moranLevel_iInter_eq_empty`: compact shift counterexample for
  the intersection level-set formula (`main.tex:324`).
- `Papers.arxiv_2306_05005.erratum3_mistakeRatio_counterexample`: explicit refutation of
  `(3.6) ⟹ C * b_n / n < γ`.
- `Papers.arxiv_2306_05005.erratum3_bowenBall_decay_counterexample`: full compact shift
  counterexample with maximal separated sets refuting `Lemma 3.5` and `Lemma 3.6`
  (`main.tex:287–291, 449–477, 544–549`).
-/

public section

namespace Papers.arxiv_2306_05005

open Dynamics MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

attribute [local instance] alphFinDiscreteMetricSpace

private def shiftCounterexampleProp : Prop :=
  ∃ (K : Type) (_ : MetricSpace K) (_ : CompactSpace K) (k₀ : K),
    let α := ShiftAlph K
    let X := ℤ → α
    let m' : MetricSpace X := scaledShiftMetricSpace K
    let t' : TopologicalSpace X := m'.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    let f : X → X := twoSidedShift α
    let z₀ : X := Function.const ℤ (shiftAlphZero k₀)
    let y : X := Function.const ℤ (shiftAlphOne k₀)
    let G : MoranSchedule X := buildShiftSchedule k₀
    ∃ _hS : ∀ i, (G.S i).Nonempty,
      @upperMetricMeanDim X m'.toPseudoMetricSpace f Set.univ = 1 ∧
      ¬ @IsTransitivePoint X t' f z₀ ∧
      0 < shiftEps₀ ∧ 0 < shiftEps ∧ shiftEps < shiftEps₀ ∧ 7 * shiftEps < 1 ∧
      (∀ q : ℕ, 2 * shiftEps₀ ≤ @dist X m'.toDist y (f^[q] z₀)) ∧
      0 < shiftParamGamma ∧ 2 * shiftParamGamma < shiftParamC ∧
      ENNReal.ofReal shiftParamC < @upperMetricMeanDim X m'.toPseudoMetricSpace f Set.univ ∧
      @bowenCarathScaleEntropy X m'.toPseudoMetricSpace f
        (@nonDenseOrbitSet X t' f z₀) shiftEps /
        ENNReal.ofReal (-Real.log shiftEps) ≤
        @bowenUpperMetricMeanDim X m'.toPseudoMetricSpace f
          (@nonDenseOrbitSet X t' f z₀) + ENNReal.ofReal shiftParamGamma ∧
      (@bowenUpperMetricMeanDim X m'.toPseudoMetricSpace f
        (@nonDenseOrbitSet X t' f z₀) + ENNReal.ofReal shiftParamGamma) *
        ENNReal.ofReal ((-Real.log shiftEps) / (-Real.log (7 * shiftEps))) ≤
        @bowenUpperMetricMeanDim X m'.toPseudoMetricSpace f
          (@nonDenseOrbitSet X t' f z₀) +
          ENNReal.ofReal (2 * shiftParamGamma) ∧
      @HasGapShadowing X m'.toPseudoMetricSpace f shiftEps (fun _ ↦ G.m) ∧
      1 ≤ G.M ∧ (∀ i, G.M < G.n i) ∧ StrictMono G.n ∧
      (∀ i, 1 ≤ G.N i) ∧ StrictMono G.N ∧
      (2 * (G.m : ℝ) * shiftParamC / ((G.M : ℝ) + 2 * (G.m : ℝ)) < shiftParamGamma) ∧
      (∀ i, @IsMetricSeparated X m'.toPseudoMetricSpace f Set.univ (G.n i) (7 * shiftEps) (G.S i)) ∧
      (∀ i x, @IsMetricSeparated X m'.toPseudoMetricSpace
        f Set.univ (G.n i) (7 * shiftEps) (insert x ↑(G.S i)) → x ∈ G.S i) ∧
      (∀ i, (G.S i).card ≤ (2 ^ 800) ^ (G.n i + 6)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) *
        ((shiftParamC - shiftParamGamma) * (-Real.log (7 * shiftEps)))) ≤
        ((G.S i).card : ℝ)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * (shiftParamC - shiftParamGamma)) *
        (-Real.log (7 * shiftEps)) ≤ ((G.S i).card : ℝ))

private lemma exists_shiftCounterexampleSystem : shiftCounterexampleProp := by
  obtain ⟨K, _, _, ⟨k₀⟩, hdim_base⟩ := exists_shiftAlph_dim_one
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  obtain ⟨hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap, hM, hn, hn_sm, hN, hN_sm, h36,
    hS, hS_sep, hS_max, hS_ub, hcard_exp, hcard_lit⟩ := scaledShift_standing_props k₀ hdim_base
  exact ⟨K, inferInstance, inferInstance, k₀, hS, hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt,
    h7eps_lt, hy_dist, hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap, hM, hn, hn_sm, hN, hN_sm, h36,
    hS_sep, hS_max, hS_ub, hcard_exp, hcard_lit⟩

private lemma compactSpace_shiftSeq (K : Type*) [MetricSpace K] [CompactSpace K] :
    @CompactSpace (ℤ → ShiftAlph K)
      (scaledShiftMetricSpace K).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  let _ : MetricSpace (ℤ → ShiftAlph K) := scaledShiftMetricSpace K
  have hcomp_sc : CompactSpace (Metric.ScaledMetric (alphScaleCoeff K) K) := by
    have hr : Set.range (Metric.ScaledMetric.ofVal (alphScaleCoeff K) :
        K → Metric.ScaledMetric (alphScaleCoeff K) K) = Set.univ :=
      Set.range_eq_univ.mpr fun ⟨y⟩ ↦ ⟨y, rfl⟩
    exact ⟨by
      rw [← hr, ← Set.image_univ]
      exact isCompact_univ.image (Metric.ScaledMetric.continuous_ofVal _)⟩
  have hcomp_prod : CompactSpace (ShiftAlph K) :=
    @instCompactSpaceProd AlphFin (Metric.ScaledMetric (alphScaleCoeff K) K) _ _ _ hcomp_sc
  exact @Pi.compactSpace ℤ (fun _ ↦ ShiftAlph K) (fun _ ↦ inferInstance) (fun _ ↦ hcomp_prod)

private lemma shiftAlternatingShadow_exists_bcf {K : Type*} [MetricSpace K] [CompactSpace K]
    (k₀ : K) (hS : ∀ i, ((buildShiftSchedule k₀).S i).Nonempty) :
    let X := ℤ → ShiftAlph K
    let m' : MetricSpace X := scaledShiftMetricSpace K
    let _ : MetricSpace X := m'
    let _ : MeasurableSpace X := borel X
    let G := buildShiftSchedule k₀
    let y : X := Function.const ℤ (shiftAlphOne k₀)
    let z : (k : ℕ) → G.Prefix k → X := fun k w ↦
      explicitShadowList (shiftLevelList G y k w) 8
        (if k % 2 = 0 then shiftAlphZero k₀ else shiftAlphOne k₀)
    ∃ bcf : BoundedContinuousFunction X ℝ,
      (∀ k : ℕ, (∫ ω, bcf ω ∂(moranProbMeasureWith G hS z (2 * k) : Measure X)) = 0) ∧
      (∀ k : ℕ, (∫ ω, bcf ω ∂(moranProbMeasureWith G hS z (2 * k + 1) : Measure X)) = 1) := by
  intro X m' _ _ G y z
  have hborel : BorelSpace X := ⟨rfl⟩
  have hopens : OpensMeasurableSpace X := BorelSpace.opensMeasurable
  let ind : AlphFin → ℝ := fun a ↦ if a = 1 then 1 else 0
  have hg_cont : Continuous fun x : X ↦ ind (shiftAlphFst (x (-9))) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    have hex : ∃ δ : ℝ, 0 < δ ∧ ∀ x' : X, dist x' x < δ → shiftAlphFst (x' (-9)) =
        shiftAlphFst (x (-9)) := by
      refine ⟨(shiftLam : ℝ) * (1 / 2) / 2 ^ 9,
        by have : (0 : ℝ) < shiftLam := shiftLam_pos; positivity, fun x' hx' ↦ ?_⟩
      by_contra hne
      have h1 : (1 : ℝ) ≤ dist (x' (-9)) (x (-9)) := by
        simp only [shiftAlphFst_def] at hne
        rw [Prod.dist_eq, alphFin_dist, ite_eq_right hne]
        exact le_max_left 1 _
      have hcoord : dist (x' (-9)) (x (-9)) / (2 : ℝ) ^ ((-9 : ℤ).natAbs) ≤
          shiftWeightedDist x' x :=
        let _ : MetricSpace X := shiftWeightedMetricSpace (ShiftAlph K)
        div_two_pow_le_shiftWeightedDist x' x (-9)
      change (shiftLam : ℝ) * shiftWeightedDist x' x < (shiftLam : ℝ) * (1 / 2) / 2 ^ 9 at hx'
      have h9 : ((-9 : ℤ).natAbs) = 9 := rfl
      rw [h9] at hcoord
      have h2 : (1 : ℝ) / 2 ^ 9 ≤ shiftWeightedDist x' x := by
        calc (1 : ℝ) / 2 ^ 9 = 1 / (2 : ℝ) ^ 9 := rfl
          _ ≤ dist (x' (-9)) (x (-9)) / (2 : ℝ) ^ 9 := by gcongr
          _ ≤ shiftWeightedDist x' x := hcoord
      have hlt : shiftWeightedDist x' x < (1 / 2) / 2 ^ 9 := by
        have hlam : (0 : ℝ) < shiftLam := shiftLam_pos
        rw [show (shiftLam : ℝ) * (1 / 2) / 2 ^ 9 = (shiftLam : ℝ) * ((1 / 2) / 2 ^ 9) by ring]
          at hx'
        exact (mul_lt_mul_iff_right₀ hlam).mp hx'
      linarith
    obtain ⟨δ, hδ, hconst⟩ := hex
    exact ⟨δ, hδ, fun x' hx' ↦ by rw [hconst x' hx', dist_self]; exact hε⟩
  let gMap : C(X, ℝ) := ⟨fun x ↦ ind (shiftAlphFst (x (-9))), hg_cont⟩
  let bcf : BoundedContinuousFunction X ℝ :=
    ⟨gMap, ⟨1, fun x y ↦ by
      dsimp only [gMap, ContinuousMap.coe_mk, ind]
      rw [Real.dist_eq]
      split_ifs <;> norm_num⟩⟩
  refine ⟨bcf, fun k ↦ ?_, fun k ↦ ?_⟩
  · refine moranMeasureWith_integral_eq_const G hS z (2 * k) bcf 0 fun w ↦ ?_
    have hmod : (2 * k) % 2 = 0 := Nat.mul_mod_right 2 k
    have hz : z (2 * k) w (-9) = shiftAlphZero k₀ := by
      dsimp only [z]
      rw [explicitShadowList_moran_eq_fallback_neg G y _ w (i := -9) (by omega),
        ite_eq_left hmod]
    simp only [bcf, BoundedContinuousFunction.coe_mk, gMap,
      hz, shiftAlphFst_zero, ind, ite_eq_right alphFin_zero_ne_one]
  · refine moranMeasureWith_integral_eq_const G hS z (2 * k + 1) bcf 1 fun w ↦ ?_
    have hmod : ¬ ((2 * k + 1) % 2 = 0) := by omega
    have hz : z (2 * k + 1) w (-9) = shiftAlphOne k₀ := by
      dsimp only [z]
      rw [explicitShadowList_moran_eq_fallback_neg G y _ w (i := -9) (by omega),
        ite_eq_right hmod]
    simp only [bcf, BoundedContinuousFunction.coe_mk, gMap,
      hz, shiftAlphFst_one, ind, ↓reduceIte]

/-- **Weak$^*$ convergence counterexample**: there exists a compact metric two-sided full shift
`(X, f)` satisfying all standing and local hypotheses of Section 3.1 (including `(3.3)`, `(3.4)`,
`(3.5)`, and `(3.6)`) and valid cylinder witnesses `z k w ∈ cylinderShadowSet G f ε y w` such
that `(fun k ↦ moranProbMeasureWith G hS z k)` fails to converge weak$^*$ in
`ProbabilityMeasure X`. -/
theorem erratum1_weakStar_not_convergent :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (f : X → X) (_ : Continuous f) (_ : HasSpecification f)
      (z₀ y : X) (ε₀ ε C γ : ℝ) (G : MoranSchedule X)
      (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X),
      upperMetricMeanDim f Set.univ = 1 ∧
      ¬ IsTransitivePoint f z₀ ∧
      0 < ε₀ ∧ 0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      (∀ q : ℕ, 2 * ε₀ ≤ dist y (f^[q] z₀)) ∧
      0 < γ ∧ 2 * γ < C ∧ ENNReal.ofReal C < upperMetricMeanDim f Set.univ ∧
      bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) ε / ENNReal.ofReal (-Real.log ε) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal γ ∧
      (bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal γ) *
        ENNReal.ofReal ((-Real.log ε) / (-Real.log (7 * ε))) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal (2 * γ) ∧
      HasGapShadowing f ε (fun _ ↦ G.m) ∧
      1 ≤ G.M ∧ (∀ i, G.M < G.n i) ∧ StrictMono G.n ∧
      (∀ i, 1 ≤ G.N i) ∧ StrictMono G.N ∧
      (2 * (G.m : ℝ) * C / ((G.M : ℝ) + 2 * (G.m : ℝ)) < γ) ∧
      (∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i)) ∧
      (∀ i x, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (insert x ↑(G.S i)) → x ∈ G.S i) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * ((C - γ) * (-Real.log (7 * ε)))) ≤ ((G.S i).card : ℝ)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * (C - γ)) * (-Real.log (7 * ε)) ≤ ((G.S i).card : ℝ)) ∧
      (∀ k w, z k w ∈ cylinderShadowSet G f ε y w) ∧
      (∀ μ : ProbabilityMeasure X,
        ¬ Tendsto (fun k ↦ moranProbMeasureWith G hS z k) atTop (𝓝 μ)) := by
  obtain ⟨K, _, _, k₀, hS, hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap, hM, hn, hn_sm, hN, hN_sm, h36,
    hS_sep, hS_max, _, hcard_exp, hcard_lit⟩ := exists_shiftCounterexampleSystem
  let α := ShiftAlph K
  let X := ℤ → α
  let m' : MetricSpace X := scaledShiftMetricSpace K
  let _ : MetricSpace X := m'
  let _ : MeasurableSpace X := borel X
  have hborel : BorelSpace X := ⟨rfl⟩
  have hcomp_pi : CompactSpace X := compactSpace_shiftSeq K
  let f : X → X := twoSidedShift α
  let z₀ : X := Function.const ℤ (shiftAlphZero k₀)
  let y : X := Function.const ℤ (shiftAlphOne k₀)
  let G : MoranSchedule X := buildShiftSchedule k₀
  let z : (k : ℕ) → G.Prefix k → X := fun k w ↦
    explicitShadowList (shiftLevelList G y k w) 8
      (if k % 2 = 0 then shiftAlphZero k₀ else shiftAlphOne k₀)
  have hz_mem : ∀ k w, z k w ∈ cylinderShadowSet G f shiftEps y w := fun k w ↦
    moranExplicitShadow_mem_scaled G y _ rfl hM hn hN w
  have hnot_lim : ∀ μ : ProbabilityMeasure X,
      ¬ Tendsto (fun k ↦ moranProbMeasureWith G hS z k) atTop (𝓝 μ) := by
    intro μ hlim
    obtain ⟨bcf, heven_eq, hodd_eq⟩ := shiftAlternatingShadow_exists_bcf k₀ hS
    have htend := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto
      (μs := fun k ↦ moranProbMeasureWith G hS z k) (μ := μ) (F := atTop)).mp hlim bcf
    have heven := htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop)
    have hodd := htend.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩ :
      Tendsto (fun k : ℕ ↦ 2 * k + 1) atTop atTop)
    dsimp only [Function.comp_def] at heven hodd
    have heven_fun : (fun k : ℕ ↦
        ∫ ω : X, bcf ω ∂(moranProbMeasureWith G hS z (2 * k) : Measure X)) = fun _ ↦ 0 :=
      funext heven_eq
    have hodd_fun : (fun k : ℕ ↦
        ∫ ω : X, bcf ω ∂(moranProbMeasureWith G hS z (2 * k + 1) : Measure X)) = fun _ ↦ 1 :=
      funext hodd_eq
    rw [heven_fun] at heven; rw [hodd_fun] at hodd
    exact zero_ne_one ((tendsto_nhds_unique heven tendsto_const_nhds).symm.trans
      (tendsto_nhds_unique hodd tendsto_const_nhds))
  exact ⟨X, m', hcomp_pi, borel X, hborel, f, (twoSidedShift α).continuous,
    @hasSpecification_scaledMetricSpace X (shiftWeightedMetricSpace α) shiftLam shiftLam_pos _
      (hasSpecification_twoSidedShift_weighted α),
    z₀, y, shiftEps₀, shiftEps, shiftParamC, shiftParamGamma,
    G, hS, z, hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap,
    hM, hn, hn_sm, hN, hN_sm, h36, hS_sep, hS_max, hcard_exp, hcard_lit, hz_mem, hnot_lim⟩

/-- **General emptiness of intersection over closed cylinder shadows**: whenever `0 < ε`,
`1 ≤ G.M`, every `G.S i` is `(G.n i, 7 * ε)`-separated, and `2 ≤ Fintype.card (G.Prefix k)`, the
intersection `⋂ w : G.Prefix k, closure (cylinderShadowSet G f ε y w)` is empty. -/
theorem iInter_closure_cylinderShadowSet_eq_empty {X : Type*} [PseudoMetricSpace X]
    {f : X → X} (hf : Continuous f) {G : MoranSchedule X} {ε : ℝ} (hε : 0 < ε) (y : X)
    (hM : 1 ≤ G.M) (hS_sep : ∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i))
    {k : ℕ} (hcard : 2 ≤ Fintype.card (G.Prefix k)) :
    (⋂ w : G.Prefix k, closure (cylinderShadowSet G f ε y w)) = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  have hnt : Nontrivial (G.Prefix k) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w₁, w₂, hne⟩ := exists_pair_ne (G.Prefix k)
  rw [mem_iInter] at hx
  exact (disjoint_closure_cylinderShadowSet hf hε hM hS_sep hne).notMem_of_mem_left (hx w₁)
    (hx w₂)

/-- **Level-set intersection counterexample**: there exists a compact metric two-sided full shift
`(X, f)` satisfying all standing and local hypotheses of Section 3.1 (including `(3.3)`, `(3.4)`,
`(3.5)`, and `(3.6)`) such that for every `k ≥ 1`,
`⋂ w : G.Prefix k, closure (cylinderShadowSet G f ε y w) = ∅` while
`(moranLevel G f ε y k).Nonempty`. -/
theorem erratum2_moranLevel_iInter_eq_empty :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (f : X → X) (_ : Continuous f)
      (_ : HasSpecification f) (z₀ y : X) (ε₀ ε C γ : ℝ) (G : MoranSchedule X),
      upperMetricMeanDim f Set.univ = 1 ∧
      ¬ IsTransitivePoint f z₀ ∧
      0 < ε₀ ∧ 0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      (∀ q : ℕ, 2 * ε₀ ≤ dist y (f^[q] z₀)) ∧
      0 < γ ∧ 2 * γ < C ∧ ENNReal.ofReal C < upperMetricMeanDim f Set.univ ∧
      bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) ε / ENNReal.ofReal (-Real.log ε) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal γ ∧
      (bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal γ) *
        ENNReal.ofReal ((-Real.log ε) / (-Real.log (7 * ε))) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal (2 * γ) ∧
      HasGapShadowing f ε (fun _ ↦ G.m) ∧
      1 ≤ G.M ∧ (∀ i, G.M < G.n i) ∧ StrictMono G.n ∧
      (∀ i, 1 ≤ G.N i) ∧ StrictMono G.N ∧
      (2 * (G.m : ℝ) * C / ((G.M : ℝ) + 2 * (G.m : ℝ)) < γ) ∧
      (∀ i, (G.S i).Nonempty) ∧
      (∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i)) ∧
      (∀ i x, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (insert x ↑(G.S i)) → x ∈ G.S i) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * ((C - γ) * (-Real.log (7 * ε)))) ≤ ((G.S i).card : ℝ)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * (C - γ)) * (-Real.log (7 * ε)) ≤ ((G.S i).card : ℝ)) ∧
      (∀ k ≥ 1, (⋂ w : G.Prefix k, closure (cylinderShadowSet G f ε y w)) = ∅ ∧
        (moranLevel G f ε y k).Nonempty) := by
  obtain ⟨K, _, _, k₀, hS, hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap, hM, hn, hn_sm, hN, hN_sm, h36,
    hS_sep, hS_max, _, hcard_exp, hcard_lit⟩ := exists_shiftCounterexampleSystem
  let α := ShiftAlph K
  let X := ℤ → α
  let _ : MetricSpace X := scaledShiftMetricSpace K
  have hcomp_pi : CompactSpace X := compactSpace_shiftSeq K
  let f : X → X := twoSidedShift α
  let z₀ : X := Function.const ℤ (shiftAlphZero k₀)
  let y : X := Function.const ℤ (shiftAlphOne k₀)
  let G : MoranSchedule X := buildShiftSchedule k₀
  have hres : ∀ k ≥ 1, (⋂ w : G.Prefix k, closure (cylinderShadowSet G f shiftEps y w)) = ∅ ∧
      (moranLevel G f shiftEps y k).Nonempty := fun k hk ↦ by
    have h2 : 2 ≤ Fintype.card (G.Prefix k) := by
      rw [G.card_prefix_eq]
      let i₀ : Fin k := ⟨0, hk⟩
      have hsub : Finset.prod ({i₀} : Finset (Fin k)) (fun i ↦ (G.S i).card ^ G.N i) ≤
          ∏ i : Fin k, (G.S i).card ^ G.N i :=
        Finset.prod_le_prod_of_subset_of_one_le (fun _ _ ↦ Finset.mem_univ _)
          fun i _ _ ↦ Nat.one_le_pow _ _ (Finset.card_pos.mpr (hS i.1))
      rw [Finset.prod_singleton] at hsub
      have hcard0_real : (2 : ℝ) ≤ ((G.S 0).card : ℝ) := by
        have hce := hcard_exp 0
        have heq0 : (G.n 0 : ℝ) *
            ((shiftParamC - shiftParamGamma) * (-Real.log (7 * shiftEps))) =
            ((G.n 0 * 800 : ℕ) : ℝ) * Real.log 2 := by
          have h800 : ((800 : ℕ) : ℝ) = 800 := rfl
          rw [shiftParam_props.2.2.2.2.1, Nat.cast_mul, h800]; ring
        rw [heq0, Real.exp_nat_mul, Real.exp_log two_pos] at hce
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (G.n 0 * 800) := by
          have hM_le : 1 ≤ G.n 0 * 800 :=
            Nat.mul_pos (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans hM (hn 0).le))
              (by norm_num)
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hM_le
        exact h2pow.trans hce
      have hcard0 : 2 ≤ (G.S 0).card := by exact_mod_cast hcard0_real
      have hi0 : i₀.1 = 0 := rfl
      rw [hi0] at hsub
      have hpow0 : (G.S 0).card ^ G.N 0 = (G.S 0).card := pow_one _
      exact (hcard0.trans_eq hpow0.symm).trans hsub
    refine ⟨iInter_closure_cylinderShadowSet_eq_empty (twoSidedShift α).continuous heps_pos
      y hM hS_sep h2, ?_⟩
    obtain ⟨x_frac, hx_frac⟩ :=
      @nonempty_moranFractal X (scaledShiftMetricSpace K).toPseudoMetricSpace hcomp_pi
        G f shiftEps y hgap hM hn hN hS
    exact ⟨x_frac, (mem_moranFractal_iff.mp hx_frac) k⟩
  exact ⟨X, scaledShiftMetricSpace K, hcomp_pi, f, (twoSidedShift α).continuous,
    @hasSpecification_scaledMetricSpace X (shiftWeightedMetricSpace α) shiftLam shiftLam_pos _
      (hasSpecification_twoSidedShift_weighted α),
    z₀, y, shiftEps₀, shiftEps, shiftParamC, shiftParamGamma, G,
    hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap,
    hM, hn, hn_sm, hN, hN_sm, h36, hS, hS_sep, hS_max, hcard_exp, hcard_lit, hres⟩

/-- **Algebraic mistake-ratio counterexample**: there exist explicit integers `1 ≤ M`, `m`, strictly
increasing sequences `nFun` and `NFun` (`M < nFun i`, `1 ≤ NFun i`), and parameters `0 < γ`,
`2 * γ < C < 1` satisfying `2 * m * C / (M + 2 * m) < γ` while `γ < C * b_k / n_k` for every
`k ≥ 1`, where `n_k = ∑ i < k, NFun i * (nFun i + ((nFun i - 1) / M) * (2 * m + 1) + m)` and
`b_k = n_k - ∑ i < k, NFun i * nFun i`. -/
theorem erratum3_mistakeRatio_counterexample :
    ∃ (M m : ℕ) (nFun NFun : ℕ → ℕ) (C γ : ℝ),
      1 ≤ M ∧ (∀ i, M < nFun i) ∧ StrictMono nFun ∧ (∀ i, 1 ≤ NFun i) ∧ StrictMono NFun ∧
      0 < γ ∧ 2 * γ < C ∧ C < 1 ∧
      2 * (m : ℝ) * C / ((M : ℝ) + 2 * (m : ℝ)) < γ ∧
      ∀ k ≥ 1,
        let n_k := ∑ i ∈ Finset.range k, NFun i * (nFun i + ((nFun i - 1) / M) * (2 * m + 1) + m)
        let b_k := n_k - ∑ i ∈ Finset.range k, NFun i * nFun i
        γ < C * (b_k : ℝ) / (n_k : ℝ) := by
  obtain ⟨hγ_pos, h2γ_lt, hC_lt, h36, _, _, _⟩ := shiftParam_props
  refine ⟨5000, 17, fun i ↦ (10000 + i) * 5000 + 1, fun i ↦ i + 1, shiftParamC, shiftParamGamma,
    by norm_num, fun i ↦ by nlinarith,
    fun i j hij ↦ Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_right
      (Nat.add_lt_add_left hij 10000) (by norm_num)) 1,
    fun i ↦ Nat.succ_pos i, fun i j hij ↦ Nat.add_lt_add_right hij 1,
    hγ_pos, h2γ_lt, hC_lt, by simpa using h36, fun k hk ↦ ?_⟩
  intro n_k b_k
  have hn_pos : 0 < (n_k : ℝ) := Nat.cast_pos.mpr (by
    have hsplit : k = (k - 1) + 1 := by omega
    dsimp only [n_k]; rw [hsplit, Finset.sum_range_succ]
    exact Nat.add_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.add_pos_right _ (by norm_num))))
  rw [lt_div_iff₀ hn_pos]
  have hterm : ∀ i : ℕ,
      17 * ((i + 1) * (((10000 + i) * 5000 + 1) +
        (((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17)) <
      2500 * ((i + 1) * ((((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17)) := fun i ↦ by
    rw [Nat.add_sub_cancel, Nat.mul_div_left _ (by norm_num)]
    set b := 10000 + i
    have hlin : 17 * (b * 5000 + 1 + b * 35 + 17) < 2500 * (b * 35 + 17) := by omega
    simpa only [mul_left_comm (17 : ℕ) (i + 1), mul_left_comm (2500 : ℕ) (i + 1)] using
      Nat.mul_lt_mul_of_pos_left hlin (Nat.succ_pos i)
  have hle_b : ∑ i ∈ Finset.range k, (i + 1) * ((((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17) =
      b_k := by
    dsimp only [b_k, n_k]
    have hsum_le : ∑ i ∈ Finset.range k, (i + 1) * ((10000 + i) * 5000 + 1) ≤
        ∑ i ∈ Finset.range k, (i + 1) * (((10000 + i) * 5000 + 1) +
          (((10000 + i) * 5000 + 1 - 1) / 5000) * 35 + 17) :=
      Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (by omega)
    rw [eq_tsub_iff_add_eq_of_le hsum_le, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsum_lt : 17 * n_k < 2500 * b_k := by
    rw [← hle_b, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_lt_sum (fun i _ ↦ (hterm i).le) ⟨0, Finset.mem_range.mpr hk, hterm 0⟩
  have hsum_real : (17 : ℝ) * (n_k : ℝ) < (2500 : ℝ) * (b_k : ℝ) := by exact_mod_cast hsum_lt
  change shiftParamGamma * (n_k : ℝ) < shiftParamC * (b_k : ℝ)
  rw [shiftParamGamma_def]; nlinarith

/-- **Bowen ball decay counterexample for growing schedules**: there exists a compact metric
two-sided full shift `(X, f)` satisfying all standing and local hypotheses of Section 3.1
(including `(3.3)`, `(3.4)`, `(3.5)`, and `(3.6)`) and valid cylinder witnesses converging
weak$^*$ to `(μ, φ)` with `(μ : Measure X) (moranFractal G f ε y) = 1` yet failing Bowen ball
decay at rate `(C - 2 * γ) * (-Real.log (7 * ε))` for some `q ∈ moranFractal G f ε y` and
arbitrarily large `n`. -/
theorem erratum3_bowenBall_decay_counterexample :
    ∃ (X : Type) (_ : MetricSpace X) (_ : CompactSpace X) (_ : MeasurableSpace X)
      (_ : BorelSpace X) (f : X → X) (_ : Continuous f) (_ : HasSpecification f)
      (z₀ y : X) (ε₀ ε C γ : ℝ) (G : MoranSchedule X)
      (hS : ∀ i, (G.S i).Nonempty) (z : (k : ℕ) → G.Prefix k → X)
      (μ : ProbabilityMeasure X) (φ : ℕ → ℕ),
      upperMetricMeanDim f Set.univ = 1 ∧
      ¬ IsTransitivePoint f z₀ ∧
      0 < ε₀ ∧ 0 < ε ∧ ε < ε₀ ∧ 7 * ε < 1 ∧
      (∀ q : ℕ, 2 * ε₀ ≤ dist y (f^[q] z₀)) ∧
      0 < γ ∧ 2 * γ < C ∧ ENNReal.ofReal C < upperMetricMeanDim f Set.univ ∧
      bowenCarathScaleEntropy f (nonDenseOrbitSet f z₀) ε / ENNReal.ofReal (-Real.log ε) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal γ ∧
      (bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal γ) *
        ENNReal.ofReal ((-Real.log ε) / (-Real.log (7 * ε))) ≤
        bowenUpperMetricMeanDim f (nonDenseOrbitSet f z₀) + ENNReal.ofReal (2 * γ) ∧
      HasGapShadowing f ε (fun _ ↦ G.m) ∧
      1 ≤ G.M ∧ (∀ i, G.M < G.n i) ∧ StrictMono G.n ∧
      (∀ i, 1 ≤ G.N i) ∧ StrictMono G.N ∧
      (2 * (G.m : ℝ) * C / ((G.M : ℝ) + 2 * (G.m : ℝ)) < γ) ∧
      (∀ i, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (G.S i)) ∧
      (∀ i x, IsMetricSeparated f Set.univ (G.n i) (7 * ε) (insert x ↑(G.S i)) → x ∈ G.S i) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * ((C - γ) * (-Real.log (7 * ε)))) ≤ ((G.S i).card : ℝ)) ∧
      (∀ i, Real.exp ((G.n i : ℝ) * (C - γ)) * (-Real.log (7 * ε)) ≤ ((G.S i).card : ℝ)) ∧
      (∀ k w, z k w ∈ cylinderShadowSet G f ε y w) ∧
      StrictMono φ ∧ Tendsto (fun r ↦ moranProbMeasureWith G hS z (φ r)) atTop (𝓝 μ) ∧
      (μ : Measure X) (moranFractal G f ε y) = 1 ∧
      ∃ q ∈ moranFractal G f ε y, ∀ N : ℕ, ∃ n ≥ N,
        (bowenBall f n q ε ∩ moranFractal G f ε y).Nonempty ∧
        ENNReal.ofReal (Real.exp (-((n : ℝ) * ((C - 2 * γ) * (-Real.log (7 * ε)))))) <
          (μ : Measure X) (bowenBall f n q ε) := by
  obtain ⟨K, _, _, k₀, hS, hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt, hy_dist,
    hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap, hM, hn, hn_sm, hN, hN_sm, h36,
    hS_sep, hS_max, hS_ub, hcard_exp, hcard_lit⟩ := exists_shiftCounterexampleSystem
  let α := ShiftAlph K
  let X := ℤ → α
  let m' : MetricSpace X := scaledShiftMetricSpace K
  let _ : MetricSpace X := m'
  let _ : MeasurableSpace X := borel X
  have hborel : BorelSpace X := ⟨rfl⟩
  have hcomp_pi : CompactSpace X := compactSpace_shiftSeq K
  let z : (k : ℕ) → (buildShiftSchedule k₀).Prefix k → X := fun k w ↦
    explicitShadowList (shiftLevelList (buildShiftSchedule k₀)
      (Function.const ℤ (shiftAlphOne k₀)) k w) 8 (shiftAlphZero k₀)
  have hz_mem : ∀ k w, z k w ∈ cylinderShadowSet (buildShiftSchedule k₀)
      (twoSidedShift α) shiftEps (Function.const ℤ (shiftAlphOne k₀)) w := fun k w ↦
    moranExplicitShadow_mem_scaled (buildShiftSchedule k₀) (Function.const ℤ (shiftAlphOne k₀))
      (shiftAlphZero k₀) rfl hM hn hN w
  obtain ⟨μ, φ, hφ, hlim⟩ :=
    @exists_strictMono_tendsto_moranProbMeasureWith X m' hcomp_pi (borel X) hborel
      (buildShiftSchedule k₀) hS z
  have hμ_frac : (μ : Measure X) (moranFractal (buildShiftSchedule k₀)
      (twoSidedShift α) shiftEps (Function.const ℤ (shiftAlphOne k₀))) = 1 :=
    measure_moranFractal_eq_one_of_tendsto hS hz_mem hφ.tendsto_atTop hlim
  let w_star : (k : ℕ) → (buildShiftSchedule k₀).Prefix k :=
    fun _ i _ ↦ ⟨(hS i.1).choose, (hS i.1).choose_spec⟩
  let q_star : X := fun i ↦ z (i.natAbs + 1) (w_star (i.natAbs + 1)) i
  obtain ⟨hq_agree, hq_frac⟩ := shift_qStar_mem_moranFractal k₀ hS
  exact ⟨X, m', hcomp_pi, borel X, hborel,
    twoSidedShift α, (twoSidedShift α).continuous,
    @hasSpecification_scaledMetricSpace X (shiftWeightedMetricSpace α) shiftLam shiftLam_pos _
      (hasSpecification_twoSidedShift_weighted α),
    Function.const ℤ (shiftAlphZero k₀), Function.const ℤ (shiftAlphOne k₀),
    shiftEps₀, shiftEps, shiftParamC, shiftParamGamma,
    buildShiftSchedule k₀, hS, z, μ, φ, hdim_X, hz₀, heps₀_pos, heps_pos, heps_lt, h7eps_lt,
    hy_dist, hγ_pos, h2γ_lt, hC_enn, h34, h35, hgap,
    hM, hn, hn_sm, hN, hN_sm, h36, hS_sep, hS_max, hcard_exp, hcard_lit,
    hz_mem, hφ, hlim, hμ_frac, q_star, hq_frac,
    shift_bowenBall_decay_violated k₀ hborel hS hS_ub hφ hlim w_star q_star hq_agree hq_frac⟩

end Papers.arxiv_2306_05005
