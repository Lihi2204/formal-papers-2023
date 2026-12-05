module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Kühn, Christopher Lorenz,
   "Insider trading in discrete time Kyle games", arXiv:2312.00904 (v1),
   https://arxiv.org/abs/2312.00904v1, DOI: https://doi.org/10.1007/s11579-024-00376-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_00904.ContinuousDefs

import all Papers.arxiv_2312_00904.ContinuousBridge
import all Papers.arxiv_2312_00904.ContinuousDefs

import PaperLib.MeasureTheory.Function.ForwardConvexCombination
import PaperLib.MeasureTheory.Measure.WeakStrongCompactness
import Papers.arxiv_2312_00904.ContinuousConvergence

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.PiSystem
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableIntegral

/-!
# Continuous-State Single-Period Kyle Game

This file formalizes the main continuous-state equilibrium existence theorem (Section 4.1–4.2) and
the multi-period continuity obstruction remark from Kühn and Lorenz, *Insider trading in discrete
time Kyle games* (`arXiv:2312.00904v1`):

- **Existence of continuous Kyle equilibrium**:
  `theorem_continuous_trade`, extracting a Young-measure limit `ξ⋆` via Balder's $ws$-compactness
  and standard-Borel disintegration, a Komlós forward-convex-combination limit `S⋆` for prices,
  insider optimality via `lemma_approximation_narrow_topology` and `lemma_convergence_utilities`,
  and market-maker rational pricing via Dynkin's `π`-`λ` theorem on dyadic intervals and Rao's
  uniform weak-convergence theorem.
- **Non-vacuity witness**: `uniformKyleModel` and `exists_continuousKyleModel`.
- **Multi-period obstruction remark**:
  `remark_17_6_2024_1_discontinuous_period2`.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology BoundedContinuousFunction ENNReal

namespace Papers.arxiv_2312_00904

open ContinuousKyleModel

private lemma contEV_def : contEV = Set.Icc (0 : ℝ) 1 := rfl
private lemma contEZ_def : contEZ = Set.Icc (-1 : ℝ) 1 := rfl
private lemma EX_def (M : ContinuousKyleModel) : M.EX = Set.Icc (M.xLo : ℝ) (M.xHi : ℝ) := rfl
private lemma EY_def (M : ContinuousKyleModel) :
    M.EY = Set.Icc ((M.xLo : ℝ) - 1) ((M.xHi : ℝ) + 1) := rfl

/-! ### 1. Young-Measure Compactness and Komlós Price Extraction (Step 1) -/

section StepOneCompactness

private lemma seq_compact_youngMeasure (M : ContinuousKyleModel)
    (ξs : ℕ → ℝ → Measure ℝ) (hξs : ∀ n, M.IsContinuousStrategy (ξs n)) :
    ∃ (ξStar : ℝ → Measure ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      M.IsContinuousStrategy ξStar ∧ M.NarrowTendsto (fun j ↦ ξs (φ j)) ξStar := by
  let EXSub := ↥M.EX
  have : CompactSpace EXSub := isCompact_iff_compactSpace.1 M.isCompact_EX
  have : PolishSpace EXSub := isClosed_Icc.polishSpace
  have : Nonempty EXSub := M.EX_nonempty.coe_sort
  let emb : MeasurableEmbedding (Subtype.val : EXSub → ℝ) :=
    MeasurableEmbedding.subtype_coe M.measurableSet_EX
  let subKernel : ∀ (η : ℝ → Measure ℝ), M.IsContinuousStrategy η →
      ProbabilityTheory.Kernel ℝ EXSub := fun η hη ↦
    { toFun := fun v ↦ (η v).comap Subtype.val
      measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
        simp_rw [emb.comap_apply]
        exact hη.1.measurable_apply (emb.measurableSet_image.2 hs) }
  have hsubMarkov : ∀ (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η),
      ProbabilityTheory.IsMarkovKernel (subKernel η hη) := fun η hη ↦ ⟨fun v ↦ ⟨by
    change (η v).comap Subtype.val Set.univ = 1
    rw [emb.comap_apply, Set.image_univ, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    have := hη.1.isProbabilityMeasure v
    rw [← add_zero (η v M.EX), ← hη.2 v,
      ← measure_union disjoint_compl_right M.measurableSet_EX.compl,
      Set.union_compl_self, measure_univ]⟩⟩
  have hsubMap : ∀ (η : ℝ → Measure ℝ) (hη : M.IsContinuousStrategy η) (v : ℝ),
      (subKernel η hη v).map Subtype.val = η v := fun η hη v ↦ by
    change ((η v).comap Subtype.val).map Subtype.val = η v
    rw [emb.map_comap, Subtype.range_coe_subtype, Set.ofPred_mem_eq]
    refine Measure.ext fun s hs ↦ ?_
    rw [Measure.restrict_apply hs]
    have h0 : η v (s \ M.EX) = 0 := measure_mono_null (fun _ hx ↦ hx.2) (hη.2 v)
    have hdisj : Disjoint (s ∩ M.EX) (s \ M.EX) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
    rw [← add_zero (η v (s ∩ M.EX)), ← h0,
      ← measure_union hdisj (hs.diff M.measurableSet_EX), Set.inter_union_sdiff]
  let nuFin : FiniteMeasure ℝ := ⟨M.nu, inferInstance⟩
  let μ : ℕ → FiniteMeasure (ℝ × EXSub) := fun n ↦
    ⟨Measure.compProd M.nu (subKernel (ξs n) (hξs n)), by
      have := hsubMarkov (ξs n) (hξs n); infer_instance⟩
  have hμ_fst : ∀ n, (μ n).fst = nuFin := fun n ↦ by
    ext s hs
    have := hsubMarkov (ξs n) (hξs n)
    rw [FiniteMeasure.coe_fst]
    change (Measure.compProd M.nu (subKernel (ξs n) (hξs n))).fst s = M.nu s
    rw [Measure.fst_compProd]
  have h_fst_compact :
      IsCompact (closure (toSetwiseMeasure '' Set.range fun n ↦ (μ n).fst)) := by
    have hsub : toSetwiseMeasure '' Set.range (fun n ↦ (μ n).fst) ⊆
        ({toSetwiseMeasure nuFin} : Set (SetwiseMeasure ℝ)) := by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
      exact Set.mem_singleton_iff.2 (congrArg toSetwiseMeasure (hμ_fst n))
    exact isCompact_singleton.of_isClosed_subset isClosed_closure
      (closure_minimal hsub isClosed_singleton)
  obtain ⟨ν, φ, hφ, hws⟩ := seq_relCompact_weakStrong_of_fst_setwise μ h_fst_compact
  have hν_fst_sw : toSetwiseMeasure ν.fst = toSetwiseMeasure nuFin := by
    have h1 : Tendsto (fun j ↦ (toWeakStrongMeasure (μ (φ j))).fst) atTop
        (𝓝 (toWeakStrongMeasure ν).fst) :=
      (WeakStrongMeasure.continuous_fst.tendsto (toWeakStrongMeasure ν)).comp hws
    have h2 : (fun j ↦ (toWeakStrongMeasure (μ (φ j))).fst) =
        fun _ ↦ toSetwiseMeasure nuFin :=
      funext fun j ↦ by rw [WeakStrongMeasure.fst_toWeakStrongMeasure, hμ_fst (φ j)]
    rw [h2, WeakStrongMeasure.fst_toWeakStrongMeasure] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  have hν_fst : (ν : Measure (ℝ × EXSub)).fst = M.nu := by
    rw [← FiniteMeasure.coe_fst, toSetwiseMeasure_injective hν_fst_sw]; rfl
  let κ_lim : ProbabilityTheory.Kernel ℝ EXSub := (ν : Measure (ℝ × EXSub)).condKernel
  let ξStar : ℝ → Measure ℝ := fun v ↦ (κ_lim v).map Subtype.val
  have hξStar : M.IsContinuousStrategy ξStar := by
    refine ⟨⟨fun v ↦ ⟨by
      rw [Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩, fun s hs ↦ ?_⟩, fun v ↦ ?_⟩
    · simp_rw [ξStar, Measure.map_apply measurable_subtype_coe hs]
      exact κ_lim.measurable_coe (measurable_subtype_coe hs)
    · dsimp only [ξStar]
      rw [Measure.map_apply measurable_subtype_coe M.measurableSet_EX.compl]
      have hemp : (Subtype.val ⁻¹' M.EXᶜ : Set EXSub) = ∅ := by ext ⟨x, hx⟩; simp [hx]
      rw [hemp, measure_empty]
  refine ⟨ξStar, φ, hφ, hξStar, fun A hA_meas _ f ↦ ?_⟩
  let F : BoundedCaratheodory ℝ EXSub :=
    { toFun := fun v x ↦ A.indicator (fun _ ↦ f x.1) v
      measurable_left := fun _ ↦ measurable_const.indicator hA_meas
      continuous_right := fun v ↦ by
        by_cases hv : v ∈ A
        · simp only [Set.indicator_of_mem hv]; exact f.continuous.comp continuous_subtype_val
        · simp only [Set.indicator_of_notMem hv]; exact continuous_const
      bdd := ⟨‖f‖, fun v x ↦ by
        by_cases hv : v ∈ A
        · simp only [Set.indicator_of_mem hv]; exact f.norm_coe_le_norm x.1
        · simp only [Set.indicator_of_notMem hv, abs_zero]; exact norm_nonneg _⟩ }
  have hcomp_int (κ : ProbabilityTheory.Kernel ℝ EXSub) [ProbabilityTheory.IsMarkovKernel κ] :
      (∫ p : ℝ × EXSub, F p.1 p.2 ∂(Measure.compProd M.nu κ)) =
        ∫ v : ℝ, A.indicator (fun _ ↦ ∫ x : ℝ, f x ∂((κ v).map Subtype.val)) v ∂M.nu := by
    change (∫ p : ℝ × EXSub, Function.uncurry F p ∂(Measure.compProd M.nu κ)) = _
    rw [Measure.integral_compProd (F.integrable_of_isFiniteMeasure (M.nu.compProd κ))]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hFv : (fun b : EXSub ↦ F v b) = fun b ↦ A.indicator (fun _ ↦ f b.1) v := rfl
    dsimp only [Function.uncurry]
    rw [hFv]
    by_cases hv : v ∈ A
    · simp only [Set.indicator_of_mem hv]
      exact (integral_map measurable_subtype_coe.aemeasurable
        f.continuous.aestronglyMeasurable).symm
    · simp only [Set.indicator_of_notMem hv, integral_zero]
  have h_seq_eq : ∀ j,
      (∫ p : ℝ × EXSub, F p.1 p.2 ∂(μ (φ j) : Measure (ℝ × EXSub))) =
        ∫ v : ℝ, A.indicator (fun _ ↦ ∫ x : ℝ, f x ∂(ξs (φ j) v)) v ∂M.nu := fun j ↦ by
    have := hsubMarkov (ξs (φ j)) (hξs (φ j))
    change (∫ p : ℝ × EXSub, F p.1 p.2
      ∂(Measure.compProd M.nu (subKernel (ξs (φ j)) (hξs (φ j))))) = _
    rw [hcomp_int]
    simp_rw [hsubMap (ξs (φ j)) (hξs (φ j))]
  have h_lim_eq :
      (∫ p : ℝ × EXSub, F p.1 p.2 ∂(ν : Measure (ℝ × EXSub))) =
        ∫ v : ℝ, A.indicator (fun _ ↦ ∫ x : ℝ, f x ∂(ξStar v)) v ∂M.nu := by
    have hdis : Measure.compProd M.nu κ_lim = (ν : Measure (ℝ × EXSub)) := by
      rw [← hν_fst]; exact Measure.disintegrate _ κ_lim
    rw [← hdis, hcomp_int]
  have ht := (WeakStrongMeasure.tendsto_iff_forall_boundedCaratheodory_integral_tendsto.1 hws) F
  simp_rw [WeakStrongMeasure.toMeasure_toWeakStrongMeasure, h_seq_eq, h_lim_eq] at ht
  exact ht

private lemma komlos_price_extraction (M : ContinuousKyleModel)
    (Ss : ℕ → ℝ → ℝ) (hSs : ∀ n, IsContinuousPrice (Ss n)) :
    ∃ (s : ℕ → Finset ℕ) (w : ℕ → ℕ → ℝ) (SStar : ℝ → ℝ),
      IsForwardConvexWeightSeq s w ∧ IsContinuousPrice SStar ∧
        ∀ᵐ y ∂(volume.restrict M.EY),
          Tendsto (fun n ↦ forwardConvexComb s w Ss n y) atTop (𝓝 (SStar y)) := by
  let μY : Measure ℝ := volume.restrict M.EY
  have : IsFiniteMeasure μY := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
    exact M.isCompact_EY.measure_lt_top⟩
  have hSs_int : ∀ n, Integrable (Ss n) μY := fun n ↦
    (integrable_const (1 : ℝ)).mono' (hSs n).1.aestronglyMeasurable
      (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le
        (abs_le.2 ⟨by linarith [((hSs n).2 y).1], ((hSs n).2 y).2⟩))
  have hSs_l1 : ∀ n, ∫ y, |Ss n y| ∂μY ≤ μY.real Set.univ := fun n ↦
    (integral_mono (hSs_int n).abs (integrable_const (1 : ℝ)) fun y ↦
      abs_le.2 ⟨by linarith [((hSs n).2 y).1], ((hSs n).2 y).2⟩).trans_eq (by simp)
  obtain ⟨s, w, fLim, hw, hfLim_meas, -, -, hae_conv⟩ :=
    exists_forwardConvexWeightSeq_ae_tendsto_of_l1_bounded hSs_int hSs_l1
  let SStar : ℝ → ℝ := fun y ↦ max 0 (min 1 (fLim y))
  have hSStar : IsContinuousPrice SStar := by
    refine ⟨measurable_const.max (measurable_const.min hfLim_meas), fun y ↦ ?_⟩
    rw [contEV_def]
    exact ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  refine ⟨s, w, SStar, hw, hSStar, ?_⟩
  filter_upwards [hae_conv] with y hy
  have h_nn : 0 ≤ fLim y := ge_of_tendsto hy (Eventually.of_forall fun n ↦ by
    rw [forwardConvexComb_apply, ← forwardConvexComb_def (f := fun k ↦ Ss k y)]
    exact hw.forwardConvexComb_nonneg (f := fun k ↦ Ss k y) (fun k ↦ ((hSs k).2 y).1) n)
  have h_le : fLim y ≤ 1 := le_of_tendsto hy (Eventually.of_forall fun n ↦ by
    rw [forwardConvexComb_apply, ← forwardConvexComb_def (f := fun k ↦ Ss k y)]
    exact (hw.forwardConvexComb_mono (f₁ := fun k ↦ Ss k y) (f₂ := fun _ ↦ (1 : ℝ))
      (fun k ↦ ((hSs k).2 y).2) n).trans_eq (congrFun (hw.forwardConvexComb_const (1 : ℝ)) n))
  have h_eq : SStar y = fLim y := by
    dsimp [SStar]
    rw [min_eq_right h_le, max_eq_right h_nn]
  rwa [h_eq]

end StepOneCompactness

/-! ### 2. Rational Pricing Limit via Dynkin π-λ and Rao's Theorem (Step 3) -/

section StepThreeRationalPricing

private def ratPricingLHS (M : ContinuousKyleModel) (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ)
    (A : Set ℝ) : ℝ :=
  ∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator S (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu

private def ratPricingRHS (M : ContinuousKyleModel) (ξ : ℝ → Measure ℝ) (A : Set ℝ) : ℝ :=
  ∫ v : ℝ, (∫ x : ℝ, (∫ z : ℝ, A.indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu

private lemma stronglyMeasurable_zeta_shift_indicator (M : ContinuousKyleModel)
    {E : Set ℝ} (hE : MeasurableSet E) {g : ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (_hg_bd : ∀ y, |g y| ≤ C) :
    StronglyMeasurable (fun x : ℝ ↦ ∫ z : ℝ, E.indicator g (x + z) ∂M.zeta) := by
  let κ : ProbabilityTheory.Kernel ℝ ℝ := ProbabilityTheory.Kernel.const ℝ M.zeta
  have hsm : StronglyMeasurable (Function.uncurry fun x z : ℝ ↦ E.indicator g (x + z)) :=
    ((hg.indicator hE).comp measurable_add).stronglyMeasurable
  exact hsm.integral_kernel_prod_right (κ := κ)

private lemma integrable_ratPricing_outer (M : ContinuousKyleModel)
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {E : Set ℝ} (hE : MeasurableSet E) {g : ℝ → ℝ} (hg : Measurable g)
    (hg_bd : ∀ y, |g y| ≤ 1) :
    Integrable (fun v : ℝ ↦ ∫ x : ℝ, (∫ z : ℝ, E.indicator g (x + z) ∂M.zeta) ∂(ξ v)) M.nu := by
  have hsm := stronglyMeasurable_zeta_shift_indicator M hE hg hg_bd
  have hsm_v : StronglyMeasurable
      (fun v : ℝ ↦ ∫ x : ℝ, (∫ z : ℝ, E.indicator g (x + z) ∂M.zeta) ∂(ξ v)) := by
    simpa only [youngPairing_apply] using hξ.1.stronglyMeasurable_youngPairing hsm
  refine (integrable_const (1 : ℝ)).mono' hsm_v.aestronglyMeasurable
    (Eventually.of_forall fun v ↦ ?_)
  have := hξ.1.isProbabilityMeasure v
  refine (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦ ?_)).trans_eq
    (by simp [Measure.real])
  exact (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
    (Real.norm_eq_abs _).trans_le
      (by by_cases hz : x + z ∈ E <;> simp [hz, hg_bd]))).trans_eq (by simp [Measure.real])

private lemma ratPricingLHS_sdiff (M : ContinuousKyleModel)
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {S : ℝ → ℝ} (hS : IsContinuousPrice S)
    {B : Set ℝ} (hB_meas : MeasurableSet B) (hB_sub : B ⊆ M.EY) :
    ratPricingLHS M ξ S (M.EY \ B) = ratPricingLHS M ξ S M.EY - ratPricingLHS M ξ S B := by
  have hS_bd : ∀ y, |S y| ≤ 1 := fun y ↦ abs_le.2 ⟨by linarith [(hS.2 y).1], (hS.2 y).2⟩
  have h_pt : ∀ y, (M.EY \ B).indicator S y = M.EY.indicator S y - B.indicator S y := fun y ↦ by
    by_cases hyE : y ∈ M.EY <;> by_cases hyB : y ∈ B
    · simp [hyE, hyB]
    · simp [hyE, hyB]
    · exact absurd (hB_sub hyB) hyE
    · simp [hyE, hyB]
  have hint_z : ∀ (E : Set ℝ) (hE : MeasurableSet E) (x : ℝ),
      Integrable (fun z ↦ E.indicator S (x + z)) M.zeta := fun E hE x ↦
    (integrable_const (1 : ℝ)).mono'
      (((hS.1.indicator hE).comp (measurable_const.add measurable_id)).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
        (by by_cases hz : x + z ∈ E <;> simp [hz, hS_bd]))
  have hint_x : ∀ (E : Set ℝ) (hE : MeasurableSet E) (v : ℝ),
      Integrable (fun x ↦ ∫ z, E.indicator S (x + z) ∂M.zeta) (ξ v) := fun E hE v ↦ by
    have := hξ.1.isProbabilityMeasure v
    refine (integrable_const (1 : ℝ)).mono'
      (stronglyMeasurable_zeta_shift_indicator M hE hS.1 hS_bd).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ (norm_integral_le_of_norm_le_const (C := 1)
        (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
          (by by_cases hz : x + z ∈ E <;> simp [hz, hS_bd]))).trans_eq
        (by simp [Measure.real]))
  have h_mid : ∀ v,
      (∫ x, (∫ z, (M.EY \ B).indicator S (x + z) ∂M.zeta) ∂(ξ v)) =
        (∫ x, (∫ z, M.EY.indicator S (x + z) ∂M.zeta) ∂(ξ v)) -
          (∫ x, (∫ z, B.indicator S (x + z) ∂M.zeta) ∂(ξ v)) := fun v ↦ by
    have hz_eq : ∀ x, (∫ z, (M.EY \ B).indicator S (x + z) ∂M.zeta) =
        (∫ z, M.EY.indicator S (x + z) ∂M.zeta) - (∫ z, B.indicator S (x + z) ∂M.zeta) := fun x ↦ by
      simp_rw [h_pt]
      exact integral_sub (hint_z M.EY M.measurableSet_EY x) (hint_z B hB_meas x)
    simp_rw [hz_eq]
    exact integral_sub (hint_x M.EY M.measurableSet_EY v) (hint_x B hB_meas v)
  dsimp [ratPricingLHS]
  simp_rw [h_mid]
  exact integral_sub (integrable_ratPricing_outer M hξ M.measurableSet_EY hS.1 hS_bd)
    (integrable_ratPricing_outer M hξ hB_meas hS.1 hS_bd)

private lemma ratPricingRHS_sdiff (M : ContinuousKyleModel)
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {B : Set ℝ} (hB_meas : MeasurableSet B) (hB_sub : B ⊆ M.EY) :
    ratPricingRHS M ξ (M.EY \ B) = ratPricingRHS M ξ M.EY - ratPricingRHS M ξ B := by
  have h_pt : ∀ v y : ℝ, (M.EY \ B).indicator (fun _ ↦ v) y =
      M.EY.indicator (fun _ ↦ v) y - B.indicator (fun _ ↦ v) y := fun v y ↦ by
    by_cases hyE : y ∈ M.EY <;> by_cases hyB : y ∈ B
    · simp [hyE, hyB]
    · simp [hyE, hyB]
    · exact absurd (hB_sub hyB) hyE
    · simp [hyE, hyB]
  have hint_z : ∀ (E : Set ℝ) (hE : MeasurableSet E) (v x : ℝ),
      Integrable (fun z ↦ E.indicator (fun _ ↦ v) (x + z)) M.zeta := fun E hE v x ↦
    (integrable_const (|v|)).mono'
      (((measurable_const.indicator hE).comp (measurable_const.add measurable_id)
        ).aestronglyMeasurable)
      (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
        (by by_cases hz : x + z ∈ E <;> simp [hz]))
  have hint_x : ∀ (E : Set ℝ) (hE : MeasurableSet E) (v : ℝ),
      Integrable (fun x ↦ ∫ z, E.indicator (fun _ ↦ v) (x + z) ∂M.zeta) (ξ v) := fun E hE v ↦ by
    have := hξ.1.isProbabilityMeasure v
    have h_eq : (fun x ↦ ∫ z, E.indicator (fun _ ↦ v) (x + z) ∂M.zeta) =
        fun x ↦ v * ∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta := funext fun x ↦ by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
      by_cases hz : x + z ∈ E <;> simp [hz]
    rw [h_eq]
    exact (integrable_const (|v|)).mono'
      ((stronglyMeasurable_zeta_shift_indicator M hE measurable_one
        (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)).const_mul v).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans_eq (mul_one _)
        exact (Real.norm_eq_abs _).symm.trans_le
          ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le (by by_cases hz : x + z ∈ E <;> simp [hz]))).trans_eq
            (by simp [Measure.real])))
  have hint_v : ∀ (E : Set ℝ) (hE : MeasurableSet E),
      Integrable (fun v ↦ ∫ x, (∫ z, E.indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) M.nu :=
    fun E hE ↦ by
      have h_eq : (fun v ↦ ∫ x, (∫ z, E.indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) =
          fun v ↦ v * ∫ x, (∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v) :=
        funext fun v ↦ by
          have h1 : (fun x ↦ ∫ z, E.indicator (fun _ ↦ v) (x + z) ∂M.zeta) =
              fun x ↦ v * ∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta := funext fun x ↦ by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            by_cases hz : x + z ∈ E <;> simp [hz]
          rw [h1, integral_const_mul]
      rw [h_eq]
      have hsm := stronglyMeasurable_zeta_shift_indicator M hE measurable_one
        (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
      have hsm_v : StronglyMeasurable
          (fun v ↦ ∫ x, (∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)) := by
        simpa only [youngPairing_apply] using hξ.1.stronglyMeasurable_youngPairing hsm
      refine (integrable_const (1 : ℝ)).mono'
        (measurable_id.aestronglyMeasurable.mul hsm_v.aestronglyMeasurable) ?_
      filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
      simp only [contEV_def, Set.mem_compl_iff, not_not] at hv
      have := hξ.1.isProbabilityMeasure v
      rw [Real.norm_eq_abs, abs_mul]
      have hv1 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
      have hx1 : |∫ x, (∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)| ≤ 1 :=
        (Real.norm_eq_abs _).symm.trans_le
          ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
            (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
              (Real.norm_eq_abs _).trans_le
                (by by_cases hz : x + z ∈ E <;> simp [hz]))).trans_eq
              (by simp [Measure.real]))).trans_eq (by simp [Measure.real]))
      exact (mul_le_mul hv1 hx1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h_mid : ∀ v,
      (∫ x, (∫ z, (M.EY \ B).indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) =
        (∫ x, (∫ z, M.EY.indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) -
          (∫ x, (∫ z, B.indicator (fun _ ↦ v) (x + z) ∂M.zeta) ∂(ξ v)) := fun v ↦ by
    have hz_eq : ∀ x, (∫ z, (M.EY \ B).indicator (fun _ ↦ v) (x + z) ∂M.zeta) =
        (∫ z, M.EY.indicator (fun _ ↦ v) (x + z) ∂M.zeta) -
          (∫ z, B.indicator (fun _ ↦ v) (x + z) ∂M.zeta) := fun x ↦ by
      simp_rw [h_pt]
      exact integral_sub (hint_z M.EY M.measurableSet_EY v x) (hint_z B hB_meas v x)
    simp_rw [hz_eq]
    exact integral_sub (hint_x M.EY M.measurableSet_EY v) (hint_x B hB_meas v)
  dsimp [ratPricingRHS]
  simp_rw [h_mid]
  exact integral_sub (hint_v M.EY M.measurableSet_EY) (hint_v B hB_meas)

private lemma tendsto_finsetSum_indicator_of_pairwiseDisjoint
    {A : ℕ → Set ℝ} (hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (g : ℝ → ℝ) (y : ℝ) :
    Tendsto (fun N ↦ ∑ k ∈ Finset.range N, (A k).indicator g y)
      atTop (𝓝 ((⋃ k, A k).indicator g y)) := by
  by_cases hy : y ∈ ⋃ k, A k
  · obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.1 hy
    rw [Set.indicator_of_mem hy]
    refine tendsto_atTop_of_eventually_const (i₀ := k₀ + 1) fun N hN ↦ ?_
    rw [Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem hk₀ g
    · intro k _ hkk₀
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (hA_disj hkk₀.symm) hk₀) g
    · intro hk₀_mem
      exact absurd (Finset.mem_range.2 (Nat.lt_of_lt_of_le (Nat.lt_succ_self k₀) hN)) hk₀_mem
  · rw [Set.indicator_of_notMem hy]
    have h_zero : ∀ N, (∑ k ∈ Finset.range N, (A k).indicator g y) = 0 := fun N ↦
      Finset.sum_eq_zero fun k _ ↦
        Set.indicator_of_notMem (fun hyk ↦ hy (Set.mem_iUnion.2 ⟨k, hyk⟩)) g
    simp_rw [h_zero]
    exact tendsto_const_nhds

private lemma abs_finsetSum_indicator_le
    {A : ℕ → Set ℝ} (hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (hg : ∀ y, |g y| ≤ C) (N : ℕ) (y : ℝ) :
    |∑ k ∈ Finset.range N, (A k).indicator g y| ≤ C := by
  by_cases hy : ∃ k ∈ Finset.range N, y ∈ A k
  · obtain ⟨k₀, hk₀_mem, hk₀⟩ := hy
    rw [Finset.sum_eq_single k₀]
    · rw [Set.indicator_of_mem hk₀]; exact hg y
    · intro k _ hkk₀
      exact Set.indicator_of_notMem (Set.disjoint_left.1 (hA_disj hkk₀.symm) hk₀) g
    · intro hk₀_n; exact absurd hk₀_mem hk₀_n
  · push Not at hy
    rw [Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hy k hk) g, abs_zero]
    exact hC

private lemma ratPricing_iUnion_eq (M : ContinuousKyleModel)
    {ξ : ℝ → Measure ℝ} (hξ : M.IsContinuousStrategy ξ)
    {S : ℝ → ℝ} (hS : IsContinuousPrice S)
    {A : ℕ → Set ℝ} (hA_disj : Pairwise (fun i j ↦ Disjoint (A i) (A j)))
    (hA_meas : ∀ k, MeasurableSet (A k))
    (hEq : ∀ k, ratPricingLHS M ξ S (A k) = ratPricingRHS M ξ (A k)) :
    ratPricingLHS M ξ S (⋃ k, A k) = ratPricingRHS M ξ (⋃ k, A k) := by
  have hS_bd : ∀ y, |S y| ≤ 1 := fun y ↦ abs_le.2 ⟨by linarith [(hS.2 y).1], (hS.2 y).2⟩
  have hU_meas : MeasurableSet (⋃ k, A k) := MeasurableSet.iUnion hA_meas
  have hsm_sum : ∀ (g : ℝ → ℝ) (_ : Measurable g) (N : ℕ),
      StronglyMeasurable
        (fun x : ℝ ↦ ∫ z : ℝ, (∑ k ∈ Finset.range N, (A k).indicator g (x + z)) ∂M.zeta) := by
    intro g hg N
    have hsm : StronglyMeasurable
        (Function.uncurry fun x z : ℝ ↦ ∑ k ∈ Finset.range N, (A k).indicator g (x + z)) :=
      (Finset.measurable_sum (Finset.range N) fun k _ ↦
        (hg.indicator (hA_meas k)).comp measurable_add).stronglyMeasurable
    exact hsm.integral_kernel_prod_right (κ := ProbabilityTheory.Kernel.const ℝ M.zeta)
  have h_lhs_tend :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ratPricingLHS M ξ S (A k))
        atTop (𝓝 (ratPricingLHS M ξ S (⋃ k, A k))) := by
    have hsum_eq : ∀ N, (∑ k ∈ Finset.range N, ratPricingLHS M ξ S (A k)) =
        ∫ v, (∫ x, (∫ z, (∑ k ∈ Finset.range N, (A k).indicator S (x + z)) ∂M.zeta)
          ∂(ξ v)) ∂M.nu := fun N ↦ by
      dsimp [ratPricingLHS]
      rw [← integral_finsetSum (Finset.range N) (fun k _ ↦
        integrable_ratPricing_outer M hξ (hA_meas k) hS.1 hS_bd)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      have := hξ.1.isProbabilityMeasure v
      have hint_x : ∀ k, Integrable (fun x ↦ ∫ z, (A k).indicator S (x + z) ∂M.zeta) (ξ v) :=
        fun k ↦ (integrable_const (1 : ℝ)).mono'
          (stronglyMeasurable_zeta_shift_indicator M (hA_meas k) hS.1 hS_bd).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ (norm_integral_le_of_norm_le_const (C := 1)
            (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
              (by by_cases hz : x + z ∈ A k <;> simp [hz, hS_bd]))).trans_eq
            (by simp [Measure.real]))
      rw [← integral_finsetSum (Finset.range N) (fun k _ ↦ hint_x k)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hint_z : ∀ k, Integrable (fun z ↦ (A k).indicator S (x + z)) M.zeta := fun k ↦
        (integrable_const (1 : ℝ)).mono'
          (((hS.1.indicator (hA_meas k)).comp (measurable_const.add measurable_id)
            ).aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
            (by by_cases hz : x + z ∈ A k <;> simp [hz, hS_bd]))
      rw [← integral_finsetSum (Finset.range N) (fun k _ ↦ hint_z k)]
    simp_rw [hsum_eq]
    have h_mid_tend : ∀ v,
        Tendsto (fun N ↦ ∫ x, (∫ z, (∑ k ∈ Finset.range N, (A k).indicator S (x + z)) ∂M.zeta)
          ∂(ξ v))
          atTop (𝓝 (∫ x, (∫ z, (⋃ k, A k).indicator S (x + z) ∂M.zeta) ∂(ξ v))) := fun v ↦ by
      have := hξ.1.isProbabilityMeasure v
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun N ↦ (hsm_sum S hS.1 N).aestronglyMeasurable)
        (integrable_const 1)
        (fun N ↦ Eventually.of_forall fun x ↦
          (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le
              (abs_finsetSum_indicator_le hA_disj zero_le_one hS_bd N _))).trans_eq
            (by simp [Measure.real]))
        (Eventually.of_forall fun x ↦
          tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
            (fun N ↦ (Finset.measurable_sum (Finset.range N) fun k _ ↦
              (hS.1.indicator (hA_meas k)).comp (measurable_const.add measurable_id)
              ).aestronglyMeasurable)
            (integrable_const 1)
            (fun N ↦ Eventually.of_forall fun z ↦
              (Real.norm_eq_abs _).trans_le
                (abs_finsetSum_indicator_le hA_disj zero_le_one hS_bd N _))
            (Eventually.of_forall fun z ↦
              tendsto_finsetSum_indicator_of_pairwiseDisjoint hA_disj S (x + z)))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ by
        simpa only [youngPairing_apply] using
          (hξ.1.stronglyMeasurable_youngPairing (hsm_sum S hS.1 N)).aestronglyMeasurable)
      (integrable_const 1)
      (fun N ↦ Eventually.of_forall fun v ↦ by
        have := hξ.1.isProbabilityMeasure v
        exact (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
          (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le
              (abs_finsetSum_indicator_le hA_disj zero_le_one hS_bd N _))).trans_eq
            (by simp [Measure.real]))).trans_eq (by simp [Measure.real]))
      (Eventually.of_forall h_mid_tend)
  have h_rhs_tend :
      Tendsto (fun N ↦ ∑ k ∈ Finset.range N, ratPricingRHS M ξ (A k))
        atTop (𝓝 (ratPricingRHS M ξ (⋃ k, A k))) := by
    have h_eq : ∀ (E : Set ℝ) (hE : MeasurableSet E),
        ratPricingRHS M ξ E =
          ∫ v, v * (∫ x, (∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu :=
      fun E _ ↦ by
        dsimp [ratPricingRHS]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only
        have h1 : (fun x ↦ ∫ z, E.indicator (fun _ ↦ v) (x + z) ∂M.zeta) =
            fun x ↦ v * ∫ z, E.indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta := funext fun x ↦ by
          rw [← integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
          by_cases hz : x + z ∈ E <;> simp [hz]
        rw [h1, integral_const_mul]
    rw [h_eq (⋃ k, A k) hU_meas]
    have hsum_eq : ∀ N, (∑ k ∈ Finset.range N, ratPricingRHS M ξ (A k)) =
        ∫ v, v * (∫ x, (∫ z, (∑ k ∈ Finset.range N, (A k).indicator (1 : ℝ → ℝ) (x + z))
          ∂M.zeta) ∂(ξ v)) ∂M.nu := fun N ↦ by
      simp_rw [fun k ↦ h_eq (A k) (hA_meas k)]
      have hint_v : ∀ k, Integrable
          (fun v ↦ v * ∫ x, (∫ z, (A k).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)) M.nu :=
        fun k ↦ by
          have hsm := stronglyMeasurable_zeta_shift_indicator M (hA_meas k) measurable_one
            (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
          have hsm_v : StronglyMeasurable
              (fun v ↦ ∫ x, (∫ z, (A k).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)) := by
            simpa only [youngPairing_apply] using hξ.1.stronglyMeasurable_youngPairing hsm
          refine (integrable_const (1 : ℝ)).mono'
            (measurable_id.aestronglyMeasurable.mul hsm_v.aestronglyMeasurable) ?_
          filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
          simp only [contEV_def, Set.mem_compl_iff, not_not] at hv
          have := hξ.1.isProbabilityMeasure v
          rw [Real.norm_eq_abs, abs_mul]
          have hv1 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
          have hx1 : |∫ x, (∫ z, (A k).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)| ≤ 1 :=
            (Real.norm_eq_abs _).symm.trans_le
              ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
                (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
                  (Real.norm_eq_abs _).trans_le
                    (by by_cases hz : x + z ∈ A k <;> simp [hz]))).trans_eq
                  (by simp [Measure.real]))).trans_eq (by simp [Measure.real]))
          exact (mul_le_mul hv1 hx1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [← integral_finsetSum (Finset.range N) (fun k _ ↦ hint_v k)]
      refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
      dsimp only
      rw [← Finset.mul_sum]
      congr 1
      have := hξ.1.isProbabilityMeasure v
      have hint_x : ∀ k, Integrable
          (fun x ↦ ∫ z, (A k).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) (ξ v) := fun k ↦
        (integrable_const (1 : ℝ)).mono'
          (stronglyMeasurable_zeta_shift_indicator M (hA_meas k) measurable_one
            (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)).aestronglyMeasurable
          (Eventually.of_forall fun x ↦ (norm_integral_le_of_norm_le_const (C := 1)
            (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
              (by by_cases hz : x + z ∈ A k <;> simp [hz]))).trans_eq (by simp [Measure.real]))
      rw [← integral_finsetSum (Finset.range N) (fun k _ ↦ hint_x k)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      have hint_z : ∀ k, Integrable (fun z ↦ (A k).indicator (1 : ℝ → ℝ) (x + z)) M.zeta :=
        fun k ↦ (integrable_const (1 : ℝ)).mono'
          (((measurable_one.indicator (hA_meas k)).comp (measurable_const.add measurable_id)
            ).aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le
            (by by_cases hz : x + z ∈ A k <;> simp [hz]))
      rw [← integral_finsetSum (Finset.range N) (fun k _ ↦ hint_z k)]
    simp_rw [hsum_eq]
    have h1_bd : ∀ y : ℝ, |(1 : ℝ → ℝ) y| ≤ 1 := fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩
    have h_mid_tend : ∀ v,
        Tendsto (fun N ↦ v * ∫ x, (∫ z, (∑ k ∈ Finset.range N, (A k).indicator (1 : ℝ → ℝ) (x + z))
          ∂M.zeta) ∂(ξ v))
          atTop (𝓝 (v * ∫ x, (∫ z, (⋃ k, A k).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v))) :=
      fun v ↦ by
        refine tendsto_const_nhds.mul ?_
        have := hξ.1.isProbabilityMeasure v
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun N ↦ (hsm_sum 1 measurable_one N).aestronglyMeasurable)
          (integrable_const 1)
          (fun N ↦ Eventually.of_forall fun x ↦
            (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
              (Real.norm_eq_abs _).trans_le
                (abs_finsetSum_indicator_le hA_disj zero_le_one h1_bd N _))).trans_eq
              (by simp [Measure.real]))
          (Eventually.of_forall fun x ↦
            tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
              (fun N ↦ (Finset.measurable_sum (Finset.range N) fun k _ ↦
                (measurable_one.indicator (hA_meas k)).comp (measurable_const.add measurable_id)
                ).aestronglyMeasurable)
              (integrable_const 1)
              (fun N ↦ Eventually.of_forall fun z ↦
                (Real.norm_eq_abs _).trans_le
                  (abs_finsetSum_indicator_le hA_disj zero_le_one h1_bd N _))
              (Eventually.of_forall fun z ↦
                tendsto_finsetSum_indicator_of_pairwiseDisjoint hA_disj 1 (x + z)))
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ measurable_id.aestronglyMeasurable.mul (by
        simpa only [youngPairing_apply] using
          (hξ.1.stronglyMeasurable_youngPairing (hsm_sum 1 measurable_one N)).aestronglyMeasurable))
      (integrable_const 1)
      (fun N ↦ ?_)
      (Eventually.of_forall h_mid_tend)
    filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
    simp only [contEV_def, Set.mem_compl_iff, not_not] at hv
    have := hξ.1.isProbabilityMeasure v
    rw [Real.norm_eq_abs, abs_mul]
    have hv1 : |v| ≤ 1 := abs_le.2 ⟨by linarith [hv.1], hv.2⟩
    have hx1 : |∫ x, (∫ z, (∑ k ∈ Finset.range N, (A k).indicator (1 : ℝ → ℝ) (x + z)) ∂M.zeta)
        ∂(ξ v)| ≤ 1 :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
          (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le
              (abs_finsetSum_indicator_le hA_disj zero_le_one h1_bd N _))).trans_eq
            (by simp [Measure.real]))).trans_eq (by simp [Measure.real]))
    exact (mul_le_mul hv1 hx1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  simp_rw [hEq] at h_lhs_tend
  exact tendsto_nhds_unique h_lhs_tend h_rhs_tend

private lemma ratPricing_singleton (M : ContinuousKyleModel)
    (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ) (c : ℝ) :
    ratPricingLHS M ξ S {c} = ratPricingRHS M ξ {c} := by
  have hzero (g : ℝ → ℝ) (x : ℝ) : (∫ z : ℝ, ({c} : Set ℝ).indicator g (x + z) ∂M.zeta) = 0 := by
    have hnull : M.zeta {c - x} = 0 := M.zeta_ac Real.volume_singleton
    have hae : (fun z : ℝ ↦ ({c} : Set ℝ).indicator g (x + z)) =ᵐ[M.zeta] fun _ ↦ 0 := by
      filter_upwards [compl_mem_ae_iff.2 hnull] with z hz
      rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
      have hne : x + z ≠ c := fun h ↦ hz (by linarith)
      simp [hne]
    rw [integral_congr_ae hae, integral_zero]
  dsimp [ratPricingLHS, ratPricingRHS]
  simp_rw [hzero]

private lemma dyadic_Ico_indicator_sum (n : ℕ) (k : ℤ) (d : ℕ) (g : ℝ → ℝ) (y : ℝ) :
    (Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k + d : ℤ) : ℝ) / (2 : ℝ) ^ n)).indicator g y =
      ∑ j ∈ Finset.Ico k (k + d),
        (Set.Ico ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)).indicator g y := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hle : k ≤ k + (d : ℤ) := by omega
    have hIco : Finset.Ico k (k + ((d + 1 : ℕ) : ℤ)) =
        insert (k + (d : ℤ)) (Finset.Ico k (k + (d : ℤ))) := by
      ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hIco, Finset.sum_insert (by simp), ← ih]
    have h2 : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have ha : (k : ℝ) / (2 : ℝ) ^ n ≤ ((k + (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by exact_mod_cast hle) h2.le
    have hb : ((k + (d : ℤ) : ℤ) : ℝ) / (2 : ℝ) ^ n ≤
        (((k + (d : ℤ) : ℤ) : ℝ) + 1) / (2 : ℝ) ^ n :=
      div_le_div_of_nonneg_right (by linarith) h2.le
    have htop : ((k + ((d + 1 : ℕ) : ℤ) : ℤ) : ℝ) = ((k + (d : ℤ) : ℤ) : ℝ) + 1 := by
      push_cast; ring
    rw [htop, ← Set.Ico_union_Ico_eq_Ico ha hb,
      Set.indicator_union_of_disjoint (Set.Ico_disjoint_Ico_same)]
    exact add_comm _ _

private lemma discRationalPricing_Ico (M : ContinuousKyleModel) (n : ℕ)
    {ξ : ℝ → Measure ℝ} (hξ : ξ ∈ M.XiDisc n)
    {S : ℝ → ℝ} (hS : S ∈ M.PriceDisc n)
    (hrat : M.IsDiscRationalPricing n ξ S)
    {k l : ℤ} (hk : (M.xLo - 1) * (2 ^ n : ℤ) ≤ k) (hkl : k < l)
    (hl : l ≤ (M.xHi + 1) * (2 ^ n : ℤ)) :
    let A : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ n) ((l : ℝ) / (2 : ℝ) ^ n)
    (∫ v, (∫ x, (∫ z, A.indicator S (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) =
      ∫ v, (∫ x, (∫ z, A.indicator (fun _ ↦ dyadicFloor n v) (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu := by
  intro A
  obtain ⟨d, hd⟩ : ∃ d : ℕ, l = k + d := ⟨(l - k).toNat, by omega⟩
  subst hd
  have hS_bd : ∀ y, |S y| ≤ 1 := fun y ↦ abs_le.2 ⟨by linarith [(hS.1.2 y).1], (hS.1.2 y).2⟩
  let cell : ℤ → Set ℝ := fun j ↦ Set.Ico ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n)
  have hcell_m : ∀ j, MeasurableSet (cell j) := fun _ ↦ measurableSet_Ico
  have hA_eq : ∀ g y, A.indicator g y = ∑ j ∈ Finset.Ico k (k + d), (cell j).indicator g y :=
    fun g y ↦ dyadic_Ico_indicator_sum n k d g y
  have hcell_eq : ∀ j ∈ Finset.Ico k (k + d),
      (∫ v, (∫ x, (∫ z, (cell j).indicator S (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) =
        ∫ v, (∫ x, (∫ z, (cell j).indicator (fun _ ↦ dyadicFloor n v) (x + z) ∂M.zeta)
          ∂(ξ v)) ∂M.nu := fun j hj ↦ by
    rw [Finset.mem_Ico] at hj
    exact hrat j (hk.trans hj.1) (by omega)
  have h_sum_fn : ∀ (F : ℝ → ℝ → ℝ) (hF_m : ∀ v, Measurable (F v))
      (C : ℝ → ℝ) (hF_bd : ∀ v y, |F v y| ≤ C v) (hF_meas_v : ∀ j, Integrable
        (fun v ↦ ∫ x, (∫ z, (cell j).indicator (F v) (x + z) ∂M.zeta) ∂(ξ v)) M.nu),
      (∫ v, (∫ x, (∫ z, A.indicator (F v) (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu) =
        ∑ j ∈ Finset.Ico k (k + d),
          ∫ v, (∫ x, (∫ z, (cell j).indicator (F v) (x + z) ∂M.zeta) ∂(ξ v)) ∂M.nu := by
    intro F hF_m C hF_bd hF_meas_v
    rw [← integral_finsetSum (Finset.Ico k (k + d)) (fun j _ ↦ hF_meas_v j)]
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    dsimp only
    have := hξ.1.1.isProbabilityMeasure v
    have hC : 0 ≤ C v := (abs_nonneg (F v 0)).trans (hF_bd v 0)
    have hint_x : ∀ j, Integrable
        (fun x ↦ ∫ z, (cell j).indicator (F v) (x + z) ∂M.zeta) (ξ v) := fun j ↦
      (integrable_const (C v)).mono'
        (stronglyMeasurable_zeta_shift_indicator M (hcell_m j) (hF_m v) (hF_bd v)
          ).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (norm_integral_le_of_norm_le_const (C := C v)
          (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (by
            by_cases hz : x + z ∈ cell j
            · simp [hz, hF_bd v _]
            · simp [hz, hC]))).trans_eq (by simp [Measure.real]))
    rw [← integral_finsetSum (Finset.Ico k (k + d)) (fun j _ ↦ hint_x j)]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    have hint_z : ∀ j, Integrable (fun z ↦ (cell j).indicator (F v) (x + z)) M.zeta := fun j ↦
      (integrable_const (C v)).mono'
        (((hF_m v).indicator (hcell_m j)).comp (measurable_const.add measurable_id)
          ).aestronglyMeasurable
        (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (by
          by_cases hz : x + z ∈ cell j
          · simp [hz, hF_bd v _]
          · simp [hz, hC]))
    rw [← integral_finsetSum (Finset.Ico k (k + d)) (fun j _ ↦ hint_z j)]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    exact hA_eq (F v) (x + z)
  have hint_lhs : ∀ j, Integrable
      (fun v ↦ ∫ x, (∫ z, (cell j).indicator S (x + z) ∂M.zeta) ∂(ξ v)) M.nu :=
    fun j ↦ integrable_ratPricing_outer M hξ.1 (hcell_m j) hS.1.1 hS_bd
  have hint_rhs : ∀ j, Integrable
      (fun v ↦ ∫ x, (∫ z, (cell j).indicator (fun _ ↦ dyadicFloor n v) (x + z) ∂M.zeta)
        ∂(ξ v)) M.nu := fun j ↦ by
    have h_eq : (fun v ↦ ∫ x, (∫ z, (cell j).indicator (fun _ ↦ dyadicFloor n v) (x + z) ∂M.zeta)
        ∂(ξ v)) =
        fun v ↦ dyadicFloor n v *
          ∫ x, (∫ z, (cell j).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v) :=
      funext fun v ↦ by
        have h1 : (fun x ↦ ∫ z, (cell j).indicator (fun _ ↦ dyadicFloor n v) (x + z) ∂M.zeta) =
            fun x ↦ dyadicFloor n v * ∫ z, (cell j).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta :=
          funext fun x ↦ by
            rw [← integral_const_mul]
            refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
            by_cases hz : x + z ∈ cell j <;> simp [hz]
        rw [h1, integral_const_mul]
    rw [h_eq]
    have hsm := stronglyMeasurable_zeta_shift_indicator M (hcell_m j) measurable_one
      (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
    have hsm_v : StronglyMeasurable
        (fun v ↦ ∫ x, (∫ z, (cell j).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)) := by
      simpa only [youngPairing_apply] using hξ.1.1.stronglyMeasurable_youngPairing hsm
    refine (integrable_const (1 : ℝ)).mono'
      ((measurable_dyadicFloor n).aestronglyMeasurable.mul hsm_v.aestronglyMeasurable) ?_
    filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
    simp only [contEV_def, Set.mem_compl_iff, not_not] at hv
    have := hξ.1.1.isProbabilityMeasure v
    rw [Real.norm_eq_abs, abs_mul]
    have hm := dyadicFloor_mem_contEV (n := n) hv
    rw [contEV_def] at hm
    have hfl : |dyadicFloor n v| ≤ 1 := abs_le.2 ⟨by linarith [hm.1], hm.2⟩
    have hx1 : |∫ x, (∫ z, (cell j).indicator (1 : ℝ → ℝ) (x + z) ∂M.zeta) ∂(ξ v)| ≤ 1 :=
      (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
          (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le
              (by by_cases hz : x + z ∈ cell j <;> simp [hz]))).trans_eq
            (by simp [Measure.real]))).trans_eq (by simp [Measure.real]))
    exact (mul_le_mul hfl hx1 (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  rw [h_sum_fn (fun _ ↦ S) (fun _ ↦ hS.1.1) (fun _ ↦ 1) (fun _ ↦ hS_bd) hint_lhs,
    Finset.sum_congr rfl hcell_eq,
    ← h_sum_fn (fun v _ ↦ dyadicFloor n v) (fun _ ↦ measurable_const)
      (fun v ↦ |dyadicFloor n v|) (fun _ _ ↦ le_rfl) hint_rhs]

private lemma ratPricingLHS_eq_integral_sndProbMeasure (M : ContinuousKyleModel)
    {η : ℝ → Measure ℝ} (hη : M.IsContinuousStrategy η)
    {E : Set ℝ} (hE : MeasurableSet E)
    {g : ℝ → ℝ} (hg : Measurable g) (hg_bd : ∀ y, |g y| ≤ 1) :
    ratPricingLHS M η g E =
      ∫ x, (1 : ℝ) * (∫ z, E.indicator g (exClamp M x + z) ∂M.zeta)
        ∂(M.sndProbMeasure hη : Measure ℝ) := by
  let Φ : ℝ → ℝ := fun x ↦ (1 : ℝ) * ∫ z, E.indicator g (exClamp M x + z) ∂M.zeta
  have hΦ_cont : Continuous Φ :=
    (M.equicontinuous_zeta_smooth_mul (fun _ ↦ (1 : ℝ)) continuous_const
      (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
      (fun _ : Unit ↦ E.indicator g) (fun _ ↦ hg.indicator hE)
      (B := 1) (fun _ y ↦ by by_cases hy : y ∈ E <;> simp [hy, hg_bd y])).continuous ()
  have hΦ_bd : ∀ x, |Φ x| ≤ 1 := fun x ↦ by
    dsimp [Φ]
    rw [one_mul]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
        (Real.norm_eq_abs _).trans_le (by
          by_cases hz : exClamp M x + z ∈ E <;> simp [hz, hg_bd _]))).trans_eq
        (by simp [Measure.real]))
  rw [M.integral_sndProbMeasure hη hΦ_cont.measurable hΦ_bd]
  dsimp [ratPricingLHS]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (hη.2 v)] with x hx
  simp only [Set.mem_compl_iff, not_not] at hx
  simp only [Φ, one_mul, exClamp_eq_self hx]

private lemma ratPricing_rhsWeight_eq (M : ContinuousKyleModel)
    {η : ℝ → Measure ℝ} (hη : M.IsContinuousStrategy η)
    {E : Set ℝ} (_hE : MeasurableSet E) (ψ : ℝ → ℝ) :
    (∫ v, (∫ x, (∫ z, E.indicator (fun _ ↦ ψ v) (x + z) ∂M.zeta) ∂(η v)) ∂M.nu) =
      ∫ v, ψ v * (∫ x, ((1 : ℝ) * ∫ z, E.indicator (1 : ℝ → ℝ) (exClamp M x + z) ∂M.zeta)
        ∂(η v)) ∂M.nu := by
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  dsimp only
  have h_ae : (fun x ↦ ∫ z, E.indicator (fun _ ↦ ψ v) (x + z) ∂M.zeta) =ᵐ[η v]
      fun x ↦ ψ v * ((1 : ℝ) * ∫ z, E.indicator (1 : ℝ → ℝ) (exClamp M x + z) ∂M.zeta) := by
    filter_upwards [compl_mem_ae_iff.2 (hη.2 v)] with x hx
    simp only [Set.mem_compl_iff, not_not] at hx
    rw [exClamp_eq_self hx, one_mul, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
    by_cases hz : x + z ∈ E <;> simp [hz]
  rw [integral_congr_ae h_ae, integral_const_mul]

private lemma ratPricing_eq_of_dyadic_Ico (M : ContinuousKyleModel)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ξs : ℕ → ℝ → Measure ℝ} {ξStar : ℝ → Measure ℝ}
    (hξs : ∀ k, ξs k ∈ M.XiDisc (φ k)) (hξStar : M.IsContinuousStrategy ξStar)
    (hNarrow : M.NarrowTendsto ξs ξStar)
    {Ss : ℕ → ℝ → ℝ} {SStar : ℝ → ℝ}
    (hSs : ∀ k, Ss k ∈ M.PriceDisc (φ k)) (hSStar : IsContinuousPrice SStar)
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    (hS_conv : ∀ᵐ y ∂(volume.restrict M.EY),
      Tendsto (fun n ↦ forwardConvexComb s w Ss n y) atTop (𝓝 (SStar y)))
    (hrat : ∀ k, M.IsDiscRationalPricing (φ k) (ξs k) (Ss k))
    (m : ℕ) (k l : ℤ) (hk : (M.xLo - 1) * (2 ^ m : ℤ) ≤ k) (hkl : k < l)
    (hl : l ≤ (M.xHi + 1) * (2 ^ m : ℤ)) :
    let A : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m)
    ratPricingLHS M ξStar SStar A = ratPricingRHS M ξStar A := by
  intro A
  have hSStar_bd : ∀ y, |SStar y| ≤ 1 :=
    fun y ↦ abs_le.2 ⟨by linarith [(hSStar.2 y).1], (hSStar.2 y).2⟩
  have hSs_bd : ∀ j y, |Ss j y| ≤ 1 :=
    fun j y ↦ abs_le.2 ⟨by linarith [((hSs j).1.2 y).1], ((hSs j).1.2 y).2⟩
  let lhsSeq : ℕ → ℝ := fun j ↦ ratPricingLHS M (ξs j) (Ss j) A
  let rhsDiscSeq : ℕ → ℝ := fun j ↦
    ∫ v, (∫ x, (∫ z, A.indicator (fun _ ↦ dyadicFloor (φ j) v) (x + z) ∂M.zeta)
      ∂(ξs j v)) ∂M.nu
  have h_disc_eq : ∀ j, m ≤ j → lhsSeq j = rhsDiscSeq j := fun j hmj' ↦ by
    have hmj : m ≤ φ j := hmj'.trans (hφ.id_le j)
    let k' : ℤ := k * (2 ^ (φ j - m) : ℤ)
    let l' : ℤ := l * (2 ^ (φ j - m) : ℤ)
    have hpow : (2 ^ (φ j) : ℤ) = (2 ^ m : ℤ) * (2 ^ (φ j - m) : ℤ) := by
      rw [← pow_add, Nat.add_sub_of_le hmj]
    have hk' : (M.xLo - 1) * (2 ^ (φ j) : ℤ) ≤ k' := by
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hk (by positivity)
    have hkl' : k' < l' := mul_lt_mul_of_pos_right hkl (by positivity)
    have hl' : l' ≤ (M.xHi + 1) * (2 ^ (φ j) : ℤ) := by
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    have hA_lift : A = Set.Ico ((k' : ℝ) / (2 : ℝ) ^ (φ j)) ((l' : ℝ) / (2 : ℝ) ^ (φ j)) := by
      dsimp [A, k', l']
      rw [← dyadic_lift_eq m (φ j) hmj k, ← dyadic_lift_eq m (φ j) hmj l]
    dsimp [lhsSeq, rhsDiscSeq, ratPricingLHS]
    rw [hA_lift]
    exact discRationalPricing_Ico M (φ j) (hξs j) (hSs j) (hrat j) hk' hkl' hl'
  let gA : ℝ → ℝ := fun x ↦ (1 : ℝ) * ∫ z, A.indicator (1 : ℝ → ℝ) (exClamp M x + z) ∂M.zeta
  have hgA_cont : Continuous gA :=
    (M.equicontinuous_zeta_smooth_mul (fun _ ↦ (1 : ℝ)) continuous_const
      (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
      (fun _ : Unit ↦ A.indicator (1 : ℝ → ℝ)) (fun _ ↦ measurable_one.indicator measurableSet_Ico)
      (B := 1) (fun _ y ↦ by by_cases hy : y ∈ A <;> simp [hy])).continuous ()
  have hgA_bd : ∀ x, |gA x| ≤ 1 := fun x ↦ by
    dsimp [gA]
    rw [one_mul]
    exact (Real.norm_eq_abs _).symm.trans_le
      ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
        (Real.norm_eq_abs _).trans_le (by
          by_cases hz : exClamp M x + z ∈ A <;> simp [hz]))).trans_eq (by simp [Measure.real]))
  have h_rhs_lim : Tendsto rhsDiscSeq atTop (𝓝 (ratPricingRHS M ξStar A)) := by
    let u_val : ℕ → ℝ := fun j ↦ ∫ v, dyadicFloor (φ j) v * (∫ x, gA x ∂(ξs j v)) ∂M.nu
    let u_val' : ℕ → ℝ := fun j ↦ ∫ v, v * (∫ x, gA x ∂(ξs j v)) ∂M.nu
    have hrhs_eq : rhsDiscSeq = u_val := funext fun j ↦
      ratPricing_rhsWeight_eq M (hξs j).1 measurableSet_Ico (dyadicFloor (φ j))
    have hlim_eq : ratPricingRHS M ξStar A = ∫ v, v * (∫ x, gA x ∂(ξStar v)) ∂M.nu :=
      ratPricing_rhsWeight_eq M hξStar measurableSet_Ico id
    have hu_val'_lim : Tendsto u_val' atTop (𝓝 (ratPricingRHS M ξStar A)) := by
      rw [hlim_eq]
      exact M.tendsto_narrow_fst_mul_snd (fun j ↦ (hξs j).1) hξStar hNarrow
        id measurable_id (C := 1) (fun v hv ↦ abs_le.2 ⟨by dsimp; linarith [hv.1], hv.2⟩)
        gA hgA_cont (B := 1) (fun x _ ↦ hgA_bd x)
    have hu_val_diff : Tendsto (fun j ↦ u_val j - u_val' j) atTop (𝓝 0) := by
      have h_int1 : ∀ j, Integrable (fun v ↦ dyadicFloor (φ j) v * (∫ x, gA x ∂(ξs j v)))
          M.nu := fun j ↦ by
        have hsm : StronglyMeasurable (fun v ↦ ∫ x, gA x ∂(ξs j v)) := by
          simpa only [youngPairing_apply] using
            (hξs j).1.1.stronglyMeasurable_youngPairing hgA_cont.stronglyMeasurable
        refine (integrable_const (1 : ℝ)).mono'
          ((measurable_dyadicFloor (φ j)).aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
        filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
        simp only [contEV_def, Set.mem_compl_iff, not_not] at hv
        have := (hξs j).1.1.isProbabilityMeasure v
        have hfl := dyadicFloor_mem_contEV (n := φ j) hv
        rw [contEV_def] at hfl
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (abs_le.2 ⟨by linarith [hfl.1], hfl.2⟩) ?_ (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
        exact (Real.norm_eq_abs _).symm.trans_le
          ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
            (Real.norm_eq_abs _).trans_le (hgA_bd x))).trans_eq (by simp [Measure.real]))
      have h_int2 : ∀ j, Integrable (fun v ↦ v * (∫ x, gA x ∂(ξs j v))) M.nu := fun j ↦ by
        have hsm : StronglyMeasurable (fun v ↦ ∫ x, gA x ∂(ξs j v)) := by
          simpa only [youngPairing_apply] using
            (hξs j).1.1.stronglyMeasurable_youngPairing hgA_cont.stronglyMeasurable
        refine (integrable_const (1 : ℝ)).mono'
          (measurable_id.aestronglyMeasurable.mul hsm.aestronglyMeasurable) ?_
        filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v hv
        simp only [contEV_def, Set.mem_compl_iff, not_not] at hv
        have := (hξs j).1.1.isProbabilityMeasure v
        rw [Real.norm_eq_abs, abs_mul]
        refine (mul_le_mul (abs_le.2 ⟨by linarith [hv.1], hv.2⟩) ?_ (abs_nonneg _)
          zero_le_one).trans_eq (one_mul _)
        exact (Real.norm_eq_abs _).symm.trans_le
          ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
            (Real.norm_eq_abs _).trans_le (hgA_bd x))).trans_eq (by simp [Measure.real]))
      have h_bd : ∀ j, ‖u_val j - u_val' j‖ ≤ (1 / 2 : ℝ) ^ j := fun j ↦ by
        dsimp [u_val, u_val']
        rw [← integral_sub (h_int1 j) (h_int2 j), ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans ?_
        have h_ae : (fun v ↦ ‖dyadicFloor (φ j) v * (∫ x, gA x ∂(ξs j v)) -
            v * (∫ x, gA x ∂(ξs j v))‖) ≤ᵐ[M.nu] fun _ ↦ (1 / 2 : ℝ) ^ j := by
          filter_upwards [compl_mem_ae_iff.2 M.nu_support] with v _
          have := (hξs j).1.1.isProbabilityMeasure v
          rw [← sub_mul, Real.norm_eq_abs, abs_mul]
          have hfl : |dyadicFloor (φ j) v - v| ≤ (1 / 2 : ℝ) ^ j := by
            refine (abs_dyadicFloor_sub_le (φ j) v).trans ?_
            rw [one_div, one_div, inv_pow]
            exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (hφ.id_le j))
          have hx : |∫ x, gA x ∂(ξs j v)| ≤ 1 :=
            (Real.norm_eq_abs _).symm.trans_le
              ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun x ↦
                (Real.norm_eq_abs _).trans_le (hgA_bd x))).trans_eq (by simp [Measure.real]))
          exact (mul_le_mul hfl hx (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
        exact (integral_mono_ae ((h_int1 j).sub (h_int2 j)).norm (integrable_const _)
          h_ae).trans_eq (by simp)
      exact squeeze_zero_norm h_bd
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [hrhs_eq]
    simpa only [zero_add, sub_add_cancel] using hu_val_diff.add hu_val'_lim
  have h_conv_rhs : Tendsto (forwardConvexComb s w rhsDiscSeq) atTop
      (𝓝 (ratPricingRHS M ξStar A)) :=
    hw.tendsto h_rhs_lim
  have h_conv_lhs : Tendsto (forwardConvexComb s w lhsSeq) atTop
      (𝓝 (ratPricingLHS M ξStar SStar A)) := by
    let f_seq : ℕ → ℝ → ℝ := fun k x ↦
      (1 : ℝ) * ∫ z, A.indicator (Ss k) (exClamp M x + z) ∂M.zeta
    let f_lim : ℝ → ℝ := fun x ↦
      (1 : ℝ) * ∫ z, A.indicator SStar (exClamp M x + z) ∂M.zeta
    have hf_seq_bd : ∀ k x, |f_seq k x| ≤ 1 := fun k x ↦ by
      dsimp [f_seq]
      rw [one_mul]
      exact (Real.norm_eq_abs _).symm.trans_le
        ((norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
          (Real.norm_eq_abs _).trans_le (by
            by_cases hz : exClamp M x + z ∈ A <;> simp [hz, hSs_bd k _]))).trans_eq
          (by simp [Measure.real]))
    have hf_seq_equi : Equicontinuous f_seq :=
      M.equicontinuous_zeta_smooth_mul (fun _ ↦ (1 : ℝ)) continuous_const
        (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
        (fun k ↦ A.indicator (Ss k)) (fun k ↦ (hSs k).1.1.indicator measurableSet_Ico)
        (B := 1) (fun k y ↦ by by_cases hy : y ∈ A <;> simp [hy, hSs_bd k y])
    have hsnd_lim := M.tendsto_sndProbMeasure_of_narrow (fun k ↦ (hξs k).1) hξStar hNarrow
    have hlhs_eq : ∀ k, lhsSeq k =
        ∫ x, f_seq k x ∂(M.sndProbMeasure (hξs k).1 : Measure ℝ) := fun k ↦
      ratPricingLHS_eq_integral_sndProbMeasure M (hξs k).1 measurableSet_Ico
        (hSs k).1.1 (hSs_bd k)
    have hlim_eq : ratPricingLHS M ξStar SStar A =
        ∫ x, f_lim x ∂(M.sndProbMeasure hξStar : Measure ℝ) :=
      ratPricingLHS_eq_integral_sndProbMeasure M hξStar measurableSet_Ico hSStar.1 hSStar_bd
    let p_ξ : ℕ → ℝ := fun k ↦ ∫ x, f_seq k x ∂(M.sndProbMeasure hξStar : Measure ℝ)
    have hp_ξ_lim : Tendsto (forwardConvexComb s w p_ξ) atTop
        (𝓝 (ratPricingLHS M ξStar SStar A)) := by
      let S_comb : ℕ → ℝ → ℝ := forwardConvexComb s w Ss
      have hS_comb_meas : ∀ n, Measurable (S_comb n) :=
        fun n ↦ measurable_forwardConvexComb s w (fun k ↦ (hSs k).1.1) n
      have hS_comb_bd : ∀ n y, |S_comb n y| ≤ 1 := fun n y ↦ by
        have h2 := hw.norm_forwardConvexComb_le_of_le (f := fun k ↦ Ss k y) (fun k ↦ hSs_bd k y) n
        rw [Real.norm_eq_abs, forwardConvexComb_def] at h2
        dsimp only [S_comb]
        rw [forwardConvexComb_apply]
        exact h2
      have hcomb_eq : ∀ n, forwardConvexComb s w p_ξ n =
          ∫ x, (1 : ℝ) * (∫ z, A.indicator (S_comb n) (exClamp M x + z) ∂M.zeta)
            ∂(M.sndProbMeasure hξStar : Measure ℝ) := fun n ↦ by
        have hf_seq_int : ∀ k, Integrable (f_seq k) (M.sndProbMeasure hξStar : Measure ℝ) :=
          fun k ↦ (integrable_const (1 : ℝ)).mono'
            (hf_seq_equi.continuous k).aestronglyMeasurable
            (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hf_seq_bd k x))
        rw [← integral_forwardConvexComb s w hf_seq_int n]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        have hSs_int : ∀ k, Integrable (fun z ↦ A.indicator (Ss k) (exClamp M x + z)) M.zeta :=
          fun k ↦ (integrable_const (1 : ℝ)).mono'
            (((hSs k).1.1.indicator measurableSet_Ico).comp
              (measurable_const.add measurable_id)).aestronglyMeasurable
            (Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (by
              by_cases hz : exClamp M x + z ∈ A <;> simp [hz, hSs_bd k _]))
        simp only [forwardConvexComb_apply, smul_eq_mul, f_seq, one_mul]
        simp_rw [← integral_const_mul]
        rw [← integral_finsetSum (s n) (fun i _ ↦ (hSs_int (n + i)).const_mul _)]
        refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
        dsimp only
        by_cases hz : exClamp M x + z ∈ A
        · simp only [Set.indicator_of_mem hz, S_comb, forwardConvexComb_apply, smul_eq_mul]
        · simp [hz]
      rw [hlim_eq, funext hcomb_eq]
      have h_inner_tend : ∀ x : ℝ,
          Tendsto (fun n ↦ (1 : ℝ) * ∫ z, A.indicator (S_comb n) (exClamp M x + z) ∂M.zeta)
            atTop (𝓝 (f_lim x)) := fun x ↦ by
        dsimp [f_lim]
        refine tendsto_const_nhds.mul ?_
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
          (fun n ↦ (((hS_comb_meas n).indicator measurableSet_Ico).comp
            (measurable_const.add measurable_id)).aestronglyMeasurable)
          (integrable_const 1)
          (fun n ↦ Eventually.of_forall fun z ↦ (Real.norm_eq_abs _).trans_le (by
            by_cases hz : exClamp M x + z ∈ A <;> simp [hz, hS_comb_bd n _]))
          ?_
        filter_upwards [ae_tendsto_zeta_shift M hS_conv (exClamp M x) (exClamp_mem_EX M x)]
          with z hz
        by_cases hzA : exClamp M x + z ∈ A
        · simp only [Set.indicator_of_mem hzA]; exact hz
        · simp only [Set.indicator_of_notMem hzA, tendsto_const_nhds]
      have hS_comb_equi : Equicontinuous
          (fun n x ↦ (1 : ℝ) * ∫ z, A.indicator (S_comb n) (exClamp M x + z) ∂M.zeta) :=
        M.equicontinuous_zeta_smooth_mul (fun _ ↦ (1 : ℝ)) continuous_const
          (C := 1) (fun _ ↦ abs_le.2 ⟨by norm_num, le_rfl⟩)
          (fun n ↦ A.indicator (S_comb n))
          (fun n ↦ (hS_comb_meas n).indicator measurableSet_Ico)
          (B := 1) (fun n y ↦ by by_cases hy : y ∈ A <;> simp [hy, hS_comb_bd n y])
      exact tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (hS_comb_equi.continuous n).aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ Eventually.of_forall fun x ↦ by
          rw [one_mul]
          exact (norm_integral_le_of_norm_le_const (C := 1) (Eventually.of_forall fun z ↦
            (Real.norm_eq_abs _).trans_le (by
              by_cases hz : exClamp M x + z ∈ A <;> simp [hz, hS_comb_bd n _]))).trans_eq
            (by simp [Measure.real]))
        (Eventually.of_forall h_inner_tend)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.1
      (lemma_rao_theorem_uniform hsnd_lim f_seq hf_seq_bd hf_seq_equi (ε / 4) (by positivity))
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hp_ξ_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hdiff_n : |forwardConvexComb s w lhsSeq n - forwardConvexComb s w p_ξ n| < ε / 2 := by
      have heq_sub : forwardConvexComb s w lhsSeq n - forwardConvexComb s w p_ξ n =
          ∑ i ∈ s n, w n i * (lhsSeq (n + i) - p_ξ (n + i)) := by
        simp only [forwardConvexComb_def, smul_eq_mul, ← Finset.sum_sub_distrib, mul_sub]
      rw [heq_sub]
      calc
        |∑ i ∈ s n, w n i * (lhsSeq (n + i) - p_ξ (n + i))|
            ≤ ∑ i ∈ s n, |w n i * (lhsSeq (n + i) - p_ξ (n + i))| :=
              Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ s n, w n i * |lhsSeq (n + i) - p_ξ (n + i)| := by
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              rw [abs_mul, abs_of_nonneg (hw.nonneg hi)]
        _ ≤ ∑ i ∈ s n, w n i * (ε / 4) := by
              refine Finset.sum_le_sum fun i hi ↦ ?_
              have hni : N₁ ≤ n + i := (le_max_left _ _).trans (hn.trans (Nat.le_add_right n i))
              have hrao := hN₁ (n + i) hni (n + i)
              rw [← hlhs_eq (n + i)] at hrao
              exact mul_le_mul_of_nonneg_left hrao.le (hw.nonneg hi)
        _ = ε / 4 := by rw [← Finset.sum_mul, hw.sum_eq_one n, one_mul]
        _ < ε / 2 := by linarith
    have hp_n : |forwardConvexComb s w p_ξ n - ratPricingLHS M ξStar SStar A| < ε / 2 := by
      simpa only [Real.dist_eq] using hN₂ n ((le_max_right _ _).trans hn)
    rw [Real.dist_eq]
    calc
      |forwardConvexComb s w lhsSeq n - ratPricingLHS M ξStar SStar A|
          = |(forwardConvexComb s w lhsSeq n - forwardConvexComb s w p_ξ n) +
              (forwardConvexComb s w p_ξ n - ratPricingLHS M ξStar SStar A)| := by ring_nf
      _ ≤ |forwardConvexComb s w lhsSeq n - forwardConvexComb s w p_ξ n| +
            |forwardConvexComb s w p_ξ n - ratPricingLHS M ξStar SStar A| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hdiff_n hp_n
      _ = ε := add_halves ε
  have h_conv_rhs' : Tendsto (forwardConvexComb s w lhsSeq) atTop
      (𝓝 (ratPricingRHS M ξStar A)) := by
    refine h_conv_rhs.congr' (eventually_atTop.2 ⟨m, fun n hn ↦ ?_⟩)
    simp only [forwardConvexComb_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [h_disc_eq (n + i) (hn.trans (Nat.le_add_right n i))]
  exact tendsto_nhds_unique h_conv_lhs h_conv_rhs'

private lemma ratPricing_eq_of_dyadic_Icc (M : ContinuousKyleModel)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ξs : ℕ → ℝ → Measure ℝ} {ξStar : ℝ → Measure ℝ}
    (hξs : ∀ k, ξs k ∈ M.XiDisc (φ k)) (hξStar : M.IsContinuousStrategy ξStar)
    (hNarrow : M.NarrowTendsto ξs ξStar)
    {Ss : ℕ → ℝ → ℝ} {SStar : ℝ → ℝ}
    (hSs : ∀ k, Ss k ∈ M.PriceDisc (φ k)) (hSStar : IsContinuousPrice SStar)
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    (hS_conv : ∀ᵐ y ∂(volume.restrict M.EY),
      Tendsto (fun n ↦ forwardConvexComb s w Ss n y) atTop (𝓝 (SStar y)))
    (hrat : ∀ k, M.IsDiscRationalPricing (φ k) (ξs k) (Ss k))
    (m : ℕ) (k : ℤ) (hk_lo : (M.xLo - 1) * (2 ^ m : ℤ) ≤ k)
    (hk_hi : k ≤ (M.xHi + 1) * (2 ^ m : ℤ)) :
    let A : Set ℝ := Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) ((M.xHi : ℝ) + 1)
    ratPricingLHS M ξStar SStar A = ratPricingRHS M ξStar A := by
  intro A
  rcases eq_or_lt_of_le hk_hi with hk_eq | hkl
  · have hdiv : ((k : ℝ) / (2 : ℝ) ^ m) = (M.xHi : ℝ) + 1 := by
      rw [hk_eq]; push_cast; rw [mul_div_cancel_right₀ _ (by positivity)]
    have hA : A = {(M.xHi : ℝ) + 1} := by dsimp [A]; rw [hdiv, Set.Icc_self]
    rw [hA]
    exact ratPricing_singleton M ξStar SStar ((M.xHi : ℝ) + 1)
  · let l : ℤ := (M.xHi + 1) * (2 ^ m : ℤ)
    have hl_div : (l : ℝ) / (2 : ℝ) ^ m = (M.xHi : ℝ) + 1 := by
      dsimp [l]; push_cast; rw [mul_div_cancel_right₀ _ (by positivity)]
    have hab : (k : ℝ) / (2 : ℝ) ^ m ≤ (l : ℝ) / (2 : ℝ) ^ m :=
      div_le_div_of_nonneg_right (by exact_mod_cast hkl.le) (by positivity)
    let E₁ : Set ℝ := Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m)
    let E₂ : Set ℝ := {(l : ℝ) / (2 : ℝ) ^ m}
    have hA_eq : A = E₁ ∪ E₂ := by
      dsimp [A, E₁, E₂]; rw [← hl_div, ← Set.Ico_union_right hab]
    have hdisj : Disjoint E₁ E₂ := Set.disjoint_singleton_right.2 (fun h ↦ h.2.ne rfl)
    let seq : ℕ → Set ℝ
      | 0 => E₁
      | 1 => E₂
      | _ + 2 => ∅
    have h_pw : Pairwise (fun i j ↦ Disjoint (seq i) (seq j)) := by
      rintro (_ | _ | i) (_ | _ | j) hij <;>
        first | exact absurd rfl hij | exact hdisj | exact hdisj.symm
              | exact disjoint_empty _ | exact empty_disjoint _
    have h_meas : ∀ n, MeasurableSet (seq n) := by
      rintro (_ | _ | n)
      · exact measurableSet_Ico
      · exact measurableSet_singleton _
      · exact MeasurableSet.empty
    have h_eq : ∀ n, ratPricingLHS M ξStar SStar (seq n) = ratPricingRHS M ξStar (seq n) := by
      rintro (_ | _ | n)
      · exact ratPricing_eq_of_dyadic_Ico M hφ hξs hξStar hNarrow hSs hSStar hw hS_conv hrat
          m k l hk_lo hkl le_rfl
      · exact ratPricing_singleton M ξStar SStar _
      · simp [seq, ratPricingLHS, ratPricingRHS]
    have h_union : (⋃ n, seq n) = A := by
      rw [hA_eq]; ext y; simp only [Set.mem_iUnion, Set.mem_union]
      refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ h.elim (fun h ↦ ⟨0, h⟩) (fun h ↦ ⟨1, h⟩)⟩
      rcases n with _ | _ | n
      · exact Or.inl hn
      · exact Or.inr hn
      · exact False.elim hn
    rw [← h_union]
    exact ratPricing_iUnion_eq M hξStar hSStar h_pw h_meas h_eq

private lemma ratPricing_of_dyadic_limit (M : ContinuousKyleModel)
    {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {ξs : ℕ → ℝ → Measure ℝ} {ξStar : ℝ → Measure ℝ}
    (hξs : ∀ k, ξs k ∈ M.XiDisc (φ k)) (hξStar : M.IsContinuousStrategy ξStar)
    (hNarrow : M.NarrowTendsto ξs ξStar)
    {Ss : ℕ → ℝ → ℝ} {SStar : ℝ → ℝ}
    (hSs : ∀ k, Ss k ∈ M.PriceDisc (φ k)) (hSStar : IsContinuousPrice SStar)
    {s : ℕ → Finset ℕ} {w : ℕ → ℕ → ℝ} (hw : IsForwardConvexWeightSeq s w)
    (hS_conv : ∀ᵐ y ∂(volume.restrict M.EY),
      Tendsto (fun n ↦ forwardConvexComb s w Ss n y) atTop (𝓝 (SStar y)))
    (hrat : ∀ k, M.IsDiscRationalPricing (φ k) (ξs k) (Ss k)) :
    M.IsContinuousRationalPricing ξStar SStar := by
  intro A hA_meas hA_sub
  let a : ℤ := M.xLo - 1
  let b : ℤ := M.xHi + 1
  have hab : a < b := by have := M.xLo_neg; have := M.xHi_pos; omega
  have hEY_eq : M.EY = Set.Icc (a : ℝ) (b : ℝ) := by rw [EY_def]; push_cast [a, b]; rfl
  let S_ey : Set ↥(Set.Icc (a : ℝ) (b : ℝ)) := Subtype.val ⁻¹' A
  have hS_meas : MeasurableSet S_ey := hA_meas.preimage measurable_subtype_coe
  have hS_img : Subtype.val '' S_ey = A := by
    ext y
    refine ⟨fun ⟨_, hyA, hyeq⟩ ↦ hyeq ▸ hyA, fun hyA ↦ ⟨⟨y, ?_⟩, hyA, rfl⟩⟩
    exact hEY_eq ▸ hA_sub hyA
  have hEY_rat : ratPricingLHS M ξStar SStar M.EY = ratPricingRHS M ξStar M.EY := by
    have hEY_icc : M.EY = Set.Icc (((a : ℤ) : ℝ) / (2 : ℝ) ^ 0) ((M.xHi : ℝ) + 1) := by
      rw [EY_def]; push_cast [a]; simp
    rw [hEY_icc]
    exact ratPricing_eq_of_dyadic_Icc M hφ hξs hξStar hNarrow hSs hSStar hw hS_conv hrat
      0 a (by simp [a]) (by simp [a]; omega)
  have h_ind : ∀ (S : Set ↥(Set.Icc (a : ℝ) (b : ℝ))), MeasurableSet S →
      ratPricingLHS M ξStar SStar (Subtype.val '' S) =
        ratPricingRHS M ξStar (Subtype.val '' S) := by
    refine MeasurableSpace.induction_on_inter
      (m := inferInstance) (s := dyadicPiSystem a b)
      (C := fun S _ ↦ ratPricingLHS M ξStar SStar (Subtype.val '' S) =
        ratPricingRHS M ξStar (Subtype.val '' S))
      (generateFrom_dyadicPiSystem hab) (isPiSystem_dyadicPiSystem a b) ?_ ?_ ?_ ?_
    · simp [ratPricingLHS, ratPricingRHS]
    · intro S₀ hS₀
      rcases hS₀ with (rfl | ⟨m, k, l, ha, hkl, hb, rfl⟩) | ⟨m, k, ha, hb, rfl⟩
      · simp [ratPricingLHS, ratPricingRHS]
      · have hsub_Ico : Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m) ⊆
            Set.Icc (a : ℝ) (b : ℝ) := fun y ⟨hy1, hy2⟩ ↦ by
          have ha' : (a : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ m := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast ha
          have hb' : (l : ℝ) / (2 : ℝ) ^ m ≤ (b : ℝ) := by
            rw [div_le_iff₀ (by positivity)]; exact_mod_cast hb
          exact ⟨ha'.trans hy1, hy2.le.trans hb'⟩
        have himg : Subtype.val '' (Subtype.val ⁻¹'
            Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m) :
            Set ↥(Set.Icc (a : ℝ) (b : ℝ))) =
            Set.Ico ((k : ℝ) / (2 : ℝ) ^ m) ((l : ℝ) / (2 : ℝ) ^ m) :=
          Subtype.coe_image_of_subset hsub_Ico
        rw [himg]
        exact ratPricing_eq_of_dyadic_Ico M hφ hξs hξStar hNarrow hSs hSStar hw hS_conv hrat
          m k l ha hkl hb
      · have hsub_Icc : Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (b : ℝ) ⊆
            Set.Icc (a : ℝ) (b : ℝ) := fun y ⟨hy1, hy2⟩ ↦ by
          have ha' : (a : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ m := by
            rw [le_div_iff₀ (by positivity)]; exact_mod_cast ha
          exact ⟨ha'.trans hy1, hy2⟩
        have himg : Subtype.val '' (Subtype.val ⁻¹'
            Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) (b : ℝ) :
            Set ↥(Set.Icc (a : ℝ) (b : ℝ))) =
            Set.Icc ((k : ℝ) / (2 : ℝ) ^ m) ((M.xHi : ℝ) + 1) :=
          (Subtype.coe_image_of_subset hsub_Icc).trans (by push_cast [b]; rfl)
        rw [himg]
        exact ratPricing_eq_of_dyadic_Icc M hφ hξs hξStar hNarrow hSs hSStar hw hS_conv hrat
          m k ha hb
    · intro S hS hEq
      let B := Subtype.val '' S
      have hB_m : MeasurableSet B :=
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 hS
      have hB_sub : B ⊆ M.EY := by
        rintro _ ⟨⟨x, hx⟩, _, rfl⟩
        rw [hEY_eq]; exact hx
      have hB_eq : Subtype.val '' Sᶜ = M.EY \ B := by
        ext y
        constructor
        · rintro ⟨⟨x, hx⟩, hxS, rfl⟩
          refine ⟨by rwa [hEY_eq], ?_⟩
          rintro ⟨z, hzS, hzy⟩
          exact hxS (Subtype.ext hzy ▸ hzS)
        · rintro ⟨hy, hyB⟩
          exact ⟨⟨y, hEY_eq ▸ hy⟩, fun hyS ↦ hyB ⟨_, hyS, rfl⟩, rfl⟩
      rw [hB_eq, ratPricingLHS_sdiff M hξStar hSStar hB_m hB_sub,
        ratPricingRHS_sdiff M hξStar hB_m hB_sub, hEY_rat, hEq]
    · intro S hSdisj hSm hEq
      let A_seq : ℕ → Set ℝ := fun n ↦ Subtype.val '' (S n)
      have hA_disj : Pairwise (fun i j ↦ Disjoint (A_seq i) (A_seq j)) := fun i j hij ↦
        Set.disjoint_image_of_injective Subtype.val_injective (hSdisj hij)
      have hA_m : ∀ n, MeasurableSet (A_seq n) := fun n ↦
        (MeasurableEmbedding.subtype_coe measurableSet_Icc).measurableSet_image.2 (hSm n)
      rw [Set.image_iUnion]
      exact ratPricing_iUnion_eq M hξStar hSStar hA_disj hA_m hEq
  exact hS_img ▸ h_ind S_ey hS_meas

end StepThreeRationalPricing

/-! ### 3. Main Existence Theorem and Non-Vacuity Witness -/

section MainTheoremAndWitness

/-- **Existence of continuous Kyle equilibrium** (`\label{theorem:continuous_trade}`,
`main.tex:1410-1412, 1536-1592`):
every continuous-state single-period Kyle model `M` admits a Kyle equilibrium `(ξ⋆, S⋆)`. -/
theorem theorem_continuous_trade (M : ContinuousKyleModel) :
    ∃ (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ), M.IsContinuousKyleEquilibrium ξ S := by
  choose ξ_disc S_disc hξ_disc hS_disc hopt_disc hrat_disc using
    fun n : ℕ ↦ M.discGame_equilibrium_embed n
  obtain ⟨ξStar, φ, hφ, hξStar, hNarrow⟩ :=
    seq_compact_youngMeasure M ξ_disc (fun n ↦ (hξ_disc n).1)
  obtain ⟨s, w, SStar, hw, hSStar, hS_conv⟩ :=
    komlos_price_extraction M (fun k ↦ S_disc (φ k)) (fun k ↦ (hS_disc (φ k)).1)
  refine ⟨ξStar, SStar, hξStar, hSStar, ?_, ?_⟩
  · intro ξ₀ hξ₀
    obtain ⟨ξ₀_disc, hξ₀_mem, hNarrow₀⟩ := lemma_approximation_narrow_topology M hξ₀
    have hNarrow₀_sub : M.NarrowTendsto (fun k ↦ ξ₀_disc (φ k)) ξ₀ :=
      fun A hA_meas hA_sub f ↦ (hNarrow₀ A hA_meas hA_sub f).comp hφ.tendsto_atTop
    have h_lim₀ : Tendsto
        (fun n ↦ forwardConvexComb s w
          (fun k ↦ M.discExpectedUtility (φ k) (ξ₀_disc (φ k)) (S_disc (φ k))) n)
        atTop (𝓝 (M.contExpectedUtility ξ₀ SStar)) :=
      lemma_convergence_utilities M hφ (fun k ↦ hξ₀_mem (φ k)) hξ₀ hNarrow₀_sub
        (fun k ↦ hS_disc (φ k)) hSStar hw hS_conv
    have h_limStar : Tendsto
        (fun n ↦ forwardConvexComb s w
          (fun k ↦ M.discExpectedUtility (φ k) (ξ_disc (φ k)) (S_disc (φ k))) n)
        atTop (𝓝 (M.contExpectedUtility ξStar SStar)) :=
      lemma_convergence_utilities M hφ (fun k ↦ hξ_disc (φ k)) hξStar hNarrow
        (fun k ↦ hS_disc (φ k)) hSStar hw hS_conv
    have h_mono : ∀ n : ℕ,
        forwardConvexComb s w
          (fun k ↦ M.discExpectedUtility (φ k) (ξ₀_disc (φ k)) (S_disc (φ k))) n ≤
        forwardConvexComb s w
          (fun k ↦ M.discExpectedUtility (φ k) (ξ_disc (φ k)) (S_disc (φ k))) n :=
      hw.forwardConvexComb_mono fun k ↦ hopt_disc (φ k) (ξ₀_disc (φ k)) (hξ₀_mem (φ k))
    exact le_of_tendsto_of_tendsto' h_lim₀ h_limStar h_mono
  · exact ratPricing_of_dyadic_limit M hφ (fun k ↦ hξ_disc (φ k)) hξStar hNarrow
      (fun k ↦ hS_disc (φ k)) hSStar hw hS_conv (fun k ↦ hrat_disc (φ k))

/-- Canonical uniform continuous-state single-period Kyle model with `E_X = [-1, 1]`,
`ν = Unif([0, 1])`, and `ζ = Unif([-1, 1])`. -/
def uniformKyleModel : ContinuousKyleModel where
  xLo := -1
  xHi := 1
  xLo_neg := by decide
  xHi_pos := by decide
  nu := volume.restrict (Set.Icc (0 : ℝ) 1)
  nu_prob := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
    norm_num⟩
  nu_support := by
    rw [contEV_def, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty]
  zeta := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
  zeta_prob := ⟨by
    rw [smul_apply, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      Real.volume_Icc, smul_eq_mul]
    norm_num
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩
  zeta_support := by
    rw [contEZ_def, smul_apply, Measure.restrict_apply measurableSet_Icc.compl,
      Set.compl_inter_self, measure_empty, smul_zero]
  zeta_ac := Measure.smul_absolutelyContinuous.trans
    (Measure.AbsolutelyContinuous.mk fun s _ hs ↦
      le_antisymm ((Measure.restrict_le_self s).trans_eq hs) zero_le)

/-- Non-vacuity witness: `uniformKyleModel` satisfies all `ContinuousKyleModel` hypotheses and
admits a continuous Kyle equilibrium. -/
theorem exists_continuousKyleModel :
    ∃ (M : ContinuousKyleModel) (ξ : ℝ → Measure ℝ) (S : ℝ → ℝ),
      M.IsContinuousKyleEquilibrium ξ S :=
  ⟨uniformKyleModel, theorem_continuous_trade uniformKyleModel⟩

end MainTheoremAndWitness

/-! ### 4. Multi-Period Continuity Obstruction Remark -/

section MultiPeriodRemark

/-- **Multi-period continuity obstruction remark** (`\label{17.6.2024.1}`,
`main.tex:1594-1606`):
1. In the single-period continuous model `M`, averaging over the absolutely continuous noise
   demand `M.zeta` makes `(v, x) ↦ ∫ z, x * (v - S (x + z)) ∂M.zeta` continuous on `ℝ × M.EX` for
   every `IsContinuousPrice S`.
2. In a two-period setting with `ζ = (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)` and
   `S₂ y₁ y₂ = if 0 ≤ y₁ then (1 : ℝ) else 0`, the period-2 expected gain
   `(v, x₁, z₁, x₂) ↦ ∫ z₂, x₂ * (v - S₂ (x₁ + z₁) (x₂ + z₂)) ∂ζ` is discontinuous on
   `contEV ×ˢ contEZ ×ˢ contEZ ×ˢ contEZ`, whereas at `v = 1 / 2, x₁ = 0` a `z₁`-conditioned
   period-2 order `x₂(z₁) ∈ contEZ` achieves expected period-2 profit `1 / 2 > 0`, strictly
   exceeding the expected profit `0` of every fixed unconditioned order `x₂ ∈ contEZ`. -/
theorem remark_17_6_2024_1_discontinuous_period2 :
    (∀ (M : ContinuousKyleModel) {S : ℝ → ℝ}, IsContinuousPrice S →
      Continuous (fun p : ℝ × M.EX ↦ ∫ z : ℝ, (p.2 : ℝ) * (p.1 - S ((p.2 : ℝ) + z)) ∂M.zeta)) ∧
    (let ζ : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
     let S₂ : ℝ → ℝ → ℝ := fun y₁ _ ↦ if 0 ≤ y₁ then (1 : ℝ) else 0
     ¬ ContinuousOn
       (fun p : ℝ × ℝ × ℝ × ℝ ↦
         ∫ z₂ : ℝ, p.2.2.2 * (p.1 - S₂ (p.2.1 + p.2.2.1) (p.2.2.2 + z₂)) ∂ζ)
       (contEV ×ˢ contEZ ×ˢ contEZ ×ˢ contEZ) ∧
     ∃ x₂ : ℝ → ℝ, Measurable x₂ ∧ (∀ z₁ : ℝ, x₂ z₁ ∈ contEZ) ∧
       (∫ z₁ : ℝ, (∫ z₂ : ℝ, x₂ z₁ * (1 / 2 - S₂ (0 + z₁) (x₂ z₁ + z₂)) ∂ζ) ∂ζ) = 1 / 2 ∧
       ∀ x₂_fix ∈ contEZ,
         (∫ z₁ : ℝ, (∫ z₂ : ℝ, x₂_fix * (1 / 2 - S₂ (0 + z₁) (x₂_fix + z₂)) ∂ζ) ∂ζ) = 0) := by
  refine ⟨?_, ?_⟩
  · intro M S hS
    let fS : ℝ → ℝ := fun x ↦ exClamp M x * ∫ z, S (exClamp M x + z) ∂M.zeta
    have hfS_cont : Continuous fS :=
      (M.equicontinuous_zeta_smooth_mul (exClamp M) (continuous_exClamp M)
        (abs_exClamp_le M) (fun _ : Unit ↦ S) (fun _ ↦ hS.1)
        (fun _ y ↦ abs_le.2 ⟨by linarith [(hS.2 y).1], (hS.2 y).2⟩)).continuous ()
    have h_eq : (fun p : ℝ × M.EX ↦ ∫ z : ℝ, (p.2 : ℝ) * (p.1 - S ((p.2 : ℝ) + z)) ∂M.zeta) =
        fun p : ℝ × M.EX ↦ p.1 * exClamp M (p.2 : ℝ) - fS (p.2 : ℝ) := by
      ext ⟨v, x, hx⟩
      have h1 : Integrable (fun _ : ℝ ↦ v * x) M.zeta := integrable_const _
      have h2 : Integrable (fun z ↦ S (x + z) * x) M.zeta :=
        (integrable_const (|x|)).mono'
          (((hS.1.comp (measurable_const.add measurable_id)).mul_const x).aestronglyMeasurable)
          (Eventually.of_forall fun z ↦ by
            rw [Real.norm_eq_abs, abs_mul]
            exact (mul_le_mul_of_nonneg_right
              (abs_le.2 ⟨by linarith [(hS.2 (x + z)).1], (hS.2 (x + z)).2⟩)
              (abs_nonneg _)).trans_eq (one_mul _))
      have hsub : (fun z ↦ x * (v - S (x + z))) = fun z ↦ v * x - S (x + z) * x :=
        funext fun z ↦ by ring
      rw [hsub, integral_sub h1 h2, integral_const, smul_eq_mul, probReal_univ,
        one_mul, integral_mul_const, exClamp_eq_self hx]
      dsimp [fS]; rw [exClamp_eq_self hx]; ring
    rw [h_eq]
    exact (continuous_fst.mul
      ((continuous_exClamp M).comp (continuous_subtype_val.comp continuous_snd))).sub
      (hfS_cont.comp (continuous_subtype_val.comp continuous_snd))
  · dsimp only
    let ζ : Measure ℝ := (1 / 2 : ℝ≥0∞) • volume.restrict (Set.Icc (-1 : ℝ) 1)
    let S₂ : ℝ → ℝ → ℝ := fun y₁ _ ↦ if 0 ≤ y₁ then (1 : ℝ) else 0
    have : IsProbabilityMeasure ζ := uniformKyleModel.zeta_prob
    let G₂ : ℝ × ℝ × ℝ × ℝ → ℝ := fun p ↦
      ∫ z₂ : ℝ, p.2.2.2 * (p.1 - S₂ (p.2.1 + p.2.2.1) (p.2.2.2 + z₂)) ∂ζ
    have hG₂_eval : ∀ v x₁ z₁ x₂ : ℝ,
        G₂ (v, x₁, z₁, x₂) = x₂ * (v - (if 0 ≤ x₁ + z₁ then (1 : ℝ) else 0)) :=
      fun v x₁ z₁ x₂ ↦ by
        dsimp [G₂, S₂]
        rw [integral_const, probReal_univ, one_smul]
    refine ⟨?_, ?_⟩
    · intro hcont
      let D : Set (ℝ × ℝ × ℝ × ℝ) := contEV ×ˢ contEZ ×ˢ contEZ ×ˢ contEZ
      let p₀ : ℝ × ℝ × ℝ × ℝ := (1, 0, 0, 1)
      have hp₀ : p₀ ∈ D :=
        ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩,
          ⟨by norm_num, by norm_num⟩, ⟨by norm_num, le_rfl⟩⟩
      let u : ℕ → ℝ × ℝ × ℝ × ℝ := fun n ↦ (1, 0, -(1 / ((n : ℝ) + 1)), 1)
      have hu_mem : ∀ n : ℕ, u n ∈ D := fun n ↦ by
        have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        have hle : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hpos.le
        exact ⟨⟨zero_le_one, le_rfl⟩, ⟨by norm_num, by norm_num⟩,
          ⟨by linarith, by linarith [div_pos one_pos hpos]⟩, ⟨by norm_num, le_rfl⟩⟩
      have hu_lim : Tendsto u atTop (𝓝 p₀) := by
        have h_inv : Tendsto (fun n : ℕ ↦ -(1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
          simpa only [neg_zero] using
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add
                (tendsto_const_nhds (x := (1 : ℝ))))).neg
        exact tendsto_const_nhds.prodMk_nhds
          (tendsto_const_nhds.prodMk_nhds (h_inv.prodMk_nhds tendsto_const_nhds))
      have hG_lim : Tendsto (G₂ ∘ u) atTop (𝓝 (G₂ p₀)) :=
        (hcont p₀ hp₀).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
            (Eventually.of_forall hu_mem))
      have hGu_eq : (G₂ ∘ u) = fun _ ↦ (1 : ℝ) := funext fun n ↦ by
        dsimp [Function.comp, u]
        rw [hG₂_eval]
        have hneg : ¬ (0 ≤ (0 : ℝ) + -(1 / ((n : ℝ) + 1))) := by
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hneg]; ring
      have hGp₀ : G₂ p₀ = 0 := by dsimp [p₀]; rw [hG₂_eval]; simp
      rw [hGu_eq, hGp₀] at hG_lim
      exact zero_ne_one (tendsto_nhds_unique hG_lim tendsto_const_nhds)
    · let x₂ : ℝ → ℝ := fun z₁ ↦ if 0 ≤ z₁ then (-1 : ℝ) else 1
      refine ⟨x₂, Measurable.ite measurableSet_Ici measurable_const measurable_const,
        fun z₁ ↦ ?_, ?_, ?_⟩
      · dsimp [x₂]
        by_cases hz : 0 ≤ z₁ <;> simp [hz, contEZ_def]
      · have h_in : ∀ z₁ : ℝ,
            (∫ z₂ : ℝ, x₂ z₁ * (1 / 2 - S₂ (0 + z₁) (x₂ z₁ + z₂)) ∂ζ) = 1 / 2 := fun z₁ ↦ by
          dsimp [x₂, S₂]
          rw [zero_add, integral_const, probReal_univ, one_smul]
          by_cases hz : 0 ≤ z₁ <;> simp [hz]; norm_num
        refine (integral_congr_ae (Eventually.of_forall h_in)).trans ?_
        rw [integral_const, probReal_univ, one_smul]
      · intro x₂_fix _
        have hint_ind : (∫ z₁ : ℝ, (if 0 ≤ z₁ then (1 : ℝ) else 0) ∂ζ) = 1 / 2 := by
          have h_eq : (fun z₁ : ℝ ↦ if 0 ≤ z₁ then (1 : ℝ) else 0) =
              (Set.Ici (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) := by
            ext z₁; by_cases hz : 0 ≤ z₁ <;> simp [hz]
          rw [h_eq, integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_one]
          have hinter : Set.Ici (0 : ℝ) ∩ Set.Icc (-1 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
            ext z₁
            simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Icc]
            exact ⟨fun ⟨h0, _, h1⟩ ↦ ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨h0, by linarith, h1⟩⟩
          rw [Measure.real, smul_apply, Measure.restrict_apply measurableSet_Ici, hinter,
            Real.volume_Icc, smul_eq_mul]
          norm_num
        have h_in : ∀ z₁ : ℝ,
            (∫ z₂ : ℝ, x₂_fix * (1 / 2 - S₂ (0 + z₁) (x₂_fix + z₂)) ∂ζ) =
              x₂_fix * (1 / 2 - (if 0 ≤ z₁ then (1 : ℝ) else 0)) := fun z₁ ↦ by
          dsimp [S₂]
          rw [zero_add, integral_const, probReal_univ, one_smul]
        refine (integral_congr_ae (Eventually.of_forall h_in)).trans ?_
        have hint_ite : Integrable (fun z₁ : ℝ ↦ if 0 ≤ z₁ then (1 : ℝ) else 0) ζ :=
          (integrable_const (1 : ℝ)).mono'
            (Measurable.ite measurableSet_Ici measurable_const measurable_const
              ).aestronglyMeasurable
            (Eventually.of_forall fun z₁ ↦ by by_cases hz : 0 ≤ z₁ <;> simp [hz])
        have h_sub : (fun z₁ : ℝ ↦ x₂_fix * (1 / 2 - (if 0 ≤ z₁ then (1 : ℝ) else 0))) =
            fun z₁ ↦ (x₂_fix / 2) - x₂_fix * (if 0 ≤ z₁ then (1 : ℝ) else 0) :=
          funext fun z₁ ↦ by ring
        rw [h_sub, integral_sub (integrable_const _) (hint_ite.const_mul x₂_fix),
          integral_const, probReal_univ, one_smul, integral_const_mul, hint_ind]
        ring

end MultiPeriodRemark

end Papers.arxiv_2312_00904
