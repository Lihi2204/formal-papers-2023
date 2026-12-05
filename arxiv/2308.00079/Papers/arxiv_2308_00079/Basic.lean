module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Kenis, Emanuel Laude, Panagiotis
   Patrinos, "Convex relaxations for large-scale graphically structured nonconvex problems with
   spherical constraints: An optimal transport approach", arXiv:2308.00079,
   https://arxiv.org/abs/2308.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_00079.Defs

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Basic Relaxation Ordering, Weak Duality, and Unconstrained Reformulation

This file proves the basic structural relations between the primal, global marginal, local
marginal, general dual, and polynomial dual problems of `arXiv:2308.00079`:

* `globalMarginalVal_eq_mrfPrimalVal` and `localMarginalVal_le_globalMarginalVal`:
  `(R-P) ≤ global = (P)` (`content.tex` eq. (5)).
* `localMarginalDualVal_le_localMarginalVal`: weak duality `(R-D) ≤ (R-P)`.
* `localMarginalDualVal_eq_unconstrainedDualVal` and
  `polyDualVal_eq_unconstrainedPolyDualVal`: unconstrained slack reformulations
  (`content.tex` eqs. (14)–(15)).
* `mrfPrimalVal_ne_top` and `localMarginalVal_ne_top_and_ne_bot`: finiteness bounds.
-/

public section

noncomputable section

open scoped BigOperators ENNReal Topology
open MeasureTheory Set Filter

namespace Papers.arxiv_2308_00079

private lemma real_iInf_add_const {ι : Type*} [Nonempty ι] {f : ι → ℝ} (hbd : BddBelow (range f))
    (c : ℝ) : (⨅ i, (f i + c)) = (⨅ i, f i) + c := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_ciInf fun i ↦ sub_le_iff_le_add.mpr ?_
    exact ciInf_le (by
      obtain ⟨m, hm⟩ := hbd
      exact ⟨m + c, forall_mem_range.mpr fun j ↦ add_le_add_left (hm ⟨j, rfl⟩) c⟩) i
  · refine le_ciInf fun i ↦ add_le_add_left (ciInf_le hbd i) c

private lemma integrable_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, (∑ i ∈ s, f i x) ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a t))
      (integrable_finset_sum_aux t fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma ereal_coe_le_sub_coe {a b : ℝ} {z : EReal}
    (h : (a : EReal) + (b : EReal) ≤ z) : (a : EReal) ≤ z - (b : EReal) := by
  cases z with
  | bot => rw [← EReal.coe_add] at h; exact absurd h (by simp)
  | top => simp [sub_eq_add_neg]
  | coe r =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith

/-- Relaxation ordering `global = (P)` (`content.tex` eq. (5)). -/
theorem globalMarginalVal_eq_mrfPrimalVal {V Ω : Type*} [Fintype V] [MetricSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    globalMarginalVal E fV fE = mrfPrimalVal E fV fE := by
  have hF_eq : mrfEnergy E fV fE =
      fun x ↦ ∑ u : V, fV u (x u) + ∑ e ∈ E, fE e (x e.1, x e.2) :=
    funext (mrfEnergy_def E fV fE)
  have hF_meas : Measurable (mrfEnergy E fV fE) := by
    rw [hF_eq]
    refine (Finset.measurable_sum _ fun u _ ↦ (measurable_of_lsc (hfV u)).comp
      (measurable_pi_apply u)).add
      (Finset.measurable_sum _ fun e he ↦ (measurable_of_lsc (hfE e he)).comp
        ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)))
  rw [globalMarginalVal_def, mrfPrimalVal_def]
  refine le_antisymm ?_ ?_
  · refine le_iInf fun x ↦ ?_
    refine (iInf_le _ ⟨Measure.dirac x, inferInstance⟩).trans ?_
    simp
  · refine le_iInf fun μ ↦ ?_
    have hF_lsc : LowerSemicontinuous (mrfEnergy E fV fE) := by
      rw [hF_eq]
      refine (lowerSemicontinuous_finset_sum _ _ fun u _ ↦
        (hfV u).comp (continuous_apply u)).add
        (lowerSemicontinuous_finset_sum _ _ fun e he ↦
          (hfE e he).comp ((continuous_apply e.1).prodMk (continuous_apply e.2)))
    obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hF_lsc
    exact (iInf_le _ x₀).trans (coe_le_erealIntegral hF_meas hx₀)

/-- Relaxation inequality `(R-P) ≤ global` (`content.tex` eq. (5)). -/
theorem localMarginalVal_le_globalMarginalVal {V Ω : Type*} [Fintype V] [MetricSpace Ω]
    [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V)) {fV : V → Ω → ℝ}
    {fE : V × V → Ω × Ω → ℝ} (hfV : ∀ u, LowerSemicontinuous (fV u))
    (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    localMarginalVal E fV fE ≤ globalMarginalVal E fV fE := by
  rw [localMarginalVal_def, globalMarginalVal_def]
  refine le_iInf fun μ ↦ ?_
  let μV : V → ProbabilityMeasure Ω := fun u ↦ μ.map (fun x : V → Ω ↦ x u)
  refine (iInf_le _ μV).trans ?_
  rw [localMarginalEnergy_def]
  have hμV_to : ∀ u, (μV u).toMeasure = μ.toMeasure.map (fun x : V → Ω ↦ x u) := fun u ↦
    ProbabilityMeasure.toMeasure_map μ
  have htermV : ∀ u, erealIntegral (μV u).toMeasure (fV u) =
      erealIntegral μ.toMeasure (fun x ↦ fV u (x u)) := fun u ↦ by
    rw [hμV_to u, erealIntegral_map (measurable_pi_apply u) (measurable_of_lsc (hfV u))]
    rfl
  have htermE : ∀ e ∈ E, otCost (fE e) (μV e.1) (μV e.2) ≤
      erealIntegral μ.toMeasure (fun x ↦ fE e (x e.1, x e.2)) := by
    intro e he
    rw [otCost_def]
    let πe : ProbabilityMeasure (Ω × Ω) := μ.map (fun x : V → Ω ↦ (x e.1, x e.2))
    have hπe_coup : TauCeti.IsCoupling πe.toMeasure (μV e.1).toMeasure (μV e.2).toMeasure := by
      rw [hμV_to e.1, hμV_to e.2, ProbabilityMeasure.toMeasure_map]
      exact TauCeti.isCoupling_map_prodMk_of_aemeasurable
        (measurable_pi_apply e.1).aemeasurable (measurable_pi_apply e.2).aemeasurable rfl rfl
    refine (iInf₂_le πe hπe_coup).trans ?_
    rw [ProbabilityMeasure.toMeasure_map,
      erealIntegral_map ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))
        (measurable_of_lsc (hfE e he))]
    rfl
  have hsum_le :
      ∑ u : V, erealIntegral (μV u).toMeasure (fV u) + ∑ e ∈ E, otCost (fE e) (μV e.1) (μV e.2) ≤
        ∑ u : V, erealIntegral μ.toMeasure (fun x ↦ fV u (x u)) +
          ∑ e ∈ E, erealIntegral μ.toMeasure (fun x ↦ fE e (x e.1, x e.2)) := by
    refine add_le_add (le_of_eq (Finset.sum_congr rfl fun u _ ↦ htermV u))
      (Finset.sum_le_sum fun e he ↦ htermE e he)
  refine hsum_le.trans (le_of_eq ?_)
  have hbV : ∀ u ∈ (Finset.univ : Finset V), ∃ c : ℝ, ∀ x : V → Ω, c ≤ fV u (x u) := by
    intro u _
    obtain ⟨c, hc⟩ := bddBelow_of_lsc (hfV u)
    exact ⟨c, fun x ↦ hc (x u)⟩
  have hbE : ∀ e ∈ E, ∃ c : ℝ, ∀ x : V → Ω, c ≤ fE e (x e.1, x e.2) := by
    intro e he
    obtain ⟨c, hc⟩ := bddBelow_of_lsc (hfE e he)
    exact ⟨c, fun x ↦ hc (x e.1, x e.2)⟩
  have h1 := erealIntegral_finset_sum Finset.univ (μ := μ.toMeasure)
    (fun u x ↦ fV u (x u))
    (fun u _ ↦ (measurable_of_lsc (hfV u)).comp (measurable_pi_apply u)) hbV
  have h2 := erealIntegral_finset_sum E (μ := μ.toMeasure)
    (fun e x ↦ fE e (x e.1, x e.2))
    (fun e he ↦ (measurable_of_lsc (hfE e he)).comp
      ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))) hbE
  rw [← h1, ← h2]
  choose cV hcV using fun u : V ↦ bddBelow_of_lsc (hfV u)
  choose cE hcE using fun e : E ↦ bddBelow_of_lsc (hfE e.1 e.2)
  have hadd := erealIntegral_add (μ := μ.toMeasure)
    (Finset.measurable_sum _ fun u _ ↦ (measurable_of_lsc (hfV u)).comp (measurable_pi_apply u))
    (Finset.measurable_sum _ fun e he ↦ (measurable_of_lsc (hfE e he)).comp
      ((measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2)))
    (cf := ∑ u : V, cV u) (fun x ↦ Finset.sum_le_sum fun u _ ↦ hcV u (x u))
    (cg := ∑ e ∈ E.attach, cE e) (fun x ↦ by
      change (∑ e ∈ E.attach, cE e) ≤ ∑ e ∈ E, fE e (x e.1, x e.2)
      rw [← Finset.sum_attach E (fun e ↦ fE e (x e.1, x e.2))]
      exact Finset.sum_le_sum fun e _ ↦ hcE e (x e.1.1, x e.1.2))
  have hF_eq : mrfEnergy E fV fE =
      fun x ↦ ∑ u : V, fV u (x u) + ∑ e ∈ E, fE e (x e.1, x e.2) :=
    funext (mrfEnergy_def E fV fE)
  rw [hF_eq]
  exact hadd.symm

/-- Shifting `φ_e` by a constant `ξ_e` changes `dualLinearOp` by subtracting `∑_{e.1=u} ξ_e`. -/
theorem dualLinearOp_add_const_left {V Ω : Type*} [DecidableEq V] [TopologicalSpace Ω]
    (E : Finset (V × V)) (γ ψ : V × V → C(Ω, ℝ)) (ξ : V × V → ℝ) (u : V) (x : Ω) :
    dualLinearOp E (fun e ↦ γ e + ContinuousMap.const Ω (ξ e)) ψ u x =
      dualLinearOp E γ ψ u x - ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e := by
  simp [dualLinearOp_apply, Finset.sum_add_distrib]
  ring

/-- Double-sum reindexing identity connecting `dualLinearOp` to edge sums. -/
theorem sum_dualLinearOp_integral {V Ω : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) (φ ψ : V × V → C(Ω, ℝ)) (μ : V → ProbabilityMeasure Ω) :
    ∑ u : V, (-(∫ x, dualLinearOp E φ ψ u x ∂(μ u).toMeasure)) =
      ∑ e ∈ E, (∫ x, φ e x ∂(μ e.1).toMeasure + ∫ y, ψ e y ∂(μ e.2).toMeasure) := by
  have hint : ∀ (u : V) (g : C(Ω, ℝ)), Integrable g (μ u).toMeasure := fun u g ↦
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hstep : ∀ u : V, -(∫ x, dualLinearOp E φ ψ u x ∂(μ u).toMeasure) =
      ∑ e ∈ E.filter (fun e ↦ e.1 = u), ∫ x, φ e x ∂(μ u).toMeasure +
        ∑ e ∈ E.filter (fun e ↦ e.2 = u), ∫ x, ψ e x ∂(μ u).toMeasure := by
    intro u
    have hfun : (fun x ↦ dualLinearOp E φ ψ u x) =
        fun x ↦ -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e x) -
          ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e x := funext (dualLinearOp_apply E φ ψ u)
    have hi1 : Integrable (fun x ↦ -(∑ e ∈ E.filter (fun e ↦ e.1 = u), φ e x)) (μ u).toMeasure :=
      (integrable_finset_sum_aux _ fun e _ ↦ hint u (φ e)).neg
    have hi2 : Integrable (fun x ↦ ∑ e ∈ E.filter (fun e ↦ e.2 = u), ψ e x) (μ u).toMeasure :=
      integrable_finset_sum_aux _ fun e _ ↦ hint u (ψ e)
    rw [hfun, integral_sub hi1 hi2, integral_neg,
      integral_finset_sum_aux _ fun e _ ↦ hint u (φ e),
      integral_finset_sum_aux _ fun e _ ↦ hint u (ψ e)]
    ring
  simp_rw [hstep, Finset.sum_add_distrib]
  have h1 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), ∫ x, φ e x ∂(μ u).toMeasure =
      ∑ e ∈ E, ∫ x, φ e x ∂(μ e.1).toMeasure := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  have h2 : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.2 = u), ∫ x, ψ e x ∂(μ u).toMeasure =
      ∑ e ∈ E, ∫ x, ψ e x ∂(μ e.2).toMeasure := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.snd) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun e he ↦ ?_
    rw [(Finset.mem_filter.mp he).2]
  rw [h1, h2, ← Finset.sum_add_distrib]

/-- Weak duality `(R-D) ≤ (R-P)` (`content.tex` §2.2). -/
theorem localMarginalDualVal_le_localMarginalVal {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    localMarginalDualVal E fV fE ≤ localMarginalVal E fV fE := by
  rw [localMarginalDualVal_def, localMarginalVal_def]
  refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hfeas ↦ le_iInf fun μ ↦ ?_
  rw [dualObjective_def, localMarginalEnergy_def]
  have hterm : ∀ u : V,
      -(probSupportFun (fun x ↦ dualLinearOp E φ ψ u x - fV u x)) ≤
        erealIntegral (μ u).toMeasure (fV u) -
          ((∫ x, dualLinearOp E φ ψ u x ∂(μ u).toMeasure : ℝ) : EReal) := by
    intro u
    rw [neg_probSupportFun_eq_negSupportReal _ (hfV u)]
    have hdiff_lsc : LowerSemicontinuous (fun x ↦ fV u x - dualLinearOp E φ ψ u x) := by
      simpa [sub_eq_add_neg] using
        (hfV u).add (dualLinearOp E φ ψ u).continuous.neg.lowerSemicontinuous
    have hle : ∀ x : Ω, negSupportReal (dualLinearOp E φ ψ u) (fV u) ≤
        fV u x - dualLinearOp E φ ψ u x := fun x ↦ by
      rw [negSupportReal_def]
      obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hdiff_lsc
      exact ciInf_le ⟨fV u x₀ - dualLinearOp E φ ψ u x₀, forall_mem_range.mpr hx₀⟩ x
    have hint_A : Integrable (fun x ↦ dualLinearOp E φ ψ u x) (μ u).toMeasure :=
      (dualLinearOp E φ ψ u).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hadd_f : ∀ x, negSupportReal (dualLinearOp E φ ψ u) (fV u) +
        dualLinearOp E φ ψ u x ≤ fV u x := fun x ↦ by linarith [hle x]
    have hmono := erealIntegral_mono (μ := (μ u).toMeasure)
      (f := fun x ↦ negSupportReal (dualLinearOp E φ ψ u) (fV u) + dualLinearOp E φ ψ u x)
      (measurable_const.add (dualLinearOp E φ ψ u).continuous.measurable)
      (measurable_of_lsc (hfV u)) hadd_f
      (c := negSupportReal (dualLinearOp E φ ψ u) (fV u) + (-‖dualLinearOp E φ ψ u‖))
      (fun x ↦ by
        have h1 := ContinuousMap.norm_coe_le_norm (dualLinearOp E φ ψ u) x
        rw [Real.norm_eq_abs] at h1
        linarith [neg_abs_le (dualLinearOp E φ ψ u x)])
    have hint_sum : Integrable
        (fun x ↦ negSupportReal (dualLinearOp E φ ψ u) (fV u) + dualLinearOp E φ ψ u x)
        (μ u).toMeasure := (integrable_const _).add hint_A
    rw [erealIntegral_eq_integral hint_sum,
      integral_add (integrable_const _) hint_A, integral_const] at hmono
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, EReal.coe_add] at hmono
    exact ereal_coe_le_sub_coe hmono
  have hot : ∀ e ∈ E,
      ((∫ x, φ e x ∂(μ e.1).toMeasure + ∫ y, ψ e y ∂(μ e.2).toMeasure : ℝ) : EReal) ≤
        otCost (fE e) (μ e.1) (μ e.2) := by
    intro e he
    rw [otCost_def]
    refine le_iInf₂ fun π hπ ↦ ?_
    have hφi : Integrable (φ e) (μ e.1).toMeasure :=
      (φ e).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hψi : Integrable (ψ e) (μ e.2).toMeasure :=
      (ψ e).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hsum_int : ∫ x, φ e x ∂(μ e.1).toMeasure + ∫ y, ψ e y ∂(μ e.2).toMeasure =
        ∫ z, (φ e z.1 + ψ e z.2) ∂π.toMeasure := by
      rw [integral_add (hπ.integrable_comp_fst hφi) (hπ.integrable_comp_snd hψi),
        hπ.integral_comp_fst hφi.aestronglyMeasurable,
        hπ.integral_comp_snd hψi.aestronglyMeasurable]
    rw [hsum_int, ← erealIntegral_eq_integral (hπ.integrable_add_split hφi hψi)]
    obtain ⟨c, hc⟩ := bddBelow_of_lsc
      (((φ e).continuous.comp continuous_fst).add
        ((ψ e).continuous.comp continuous_snd)).lowerSemicontinuous
    exact erealIntegral_mono
      (((φ e).continuous.comp continuous_fst).measurable.add
        ((ψ e).continuous.comp continuous_snd).measurable)
      (measurable_of_lsc (hfE e he)) (fun z ↦ (mem_dualConstraintSet.mp (hfeas e he)) z.1 z.2) hc
  have hsum_V :
      ∑ u : V, -(probSupportFun (fun x ↦ dualLinearOp E φ ψ u x - fV u x)) ≤
        ∑ u : V, erealIntegral (μ u).toMeasure (fV u) +
          ∑ u : V, ((-(∫ x, dualLinearOp E φ ψ u x ∂(μ u).toMeasure) : ℝ) : EReal) := by
    calc ∑ u : V, -(probSupportFun (fun x ↦ dualLinearOp E φ ψ u x - fV u x))
        ≤ ∑ u : V, (erealIntegral (μ u).toMeasure (fV u) +
            ((-(∫ x, dualLinearOp E φ ψ u x ∂(μ u).toMeasure) : ℝ) : EReal)) := by
          refine Finset.sum_le_sum fun u _ ↦ ?_
          simpa [sub_eq_add_neg, EReal.coe_neg] using hterm u
      _ = ∑ u : V, erealIntegral (μ u).toMeasure (fV u) +
            ∑ u : V, ((-(∫ x, dualLinearOp E φ ψ u x ∂(μ u).toMeasure) : ℝ) : EReal) := by
          rw [Finset.sum_add_distrib]
  refine hsum_V.trans (add_le_add_right ?_ _)
  rw [← ereal_coe_finset_sum, sum_dualLinearOp_integral, ereal_coe_finset_sum]
  exact Finset.sum_le_sum hot

/-- Equality between constrained `(R-D)` and unconstrained dual (`content.tex` eq. (14)). -/
theorem localMarginalDualVal_eq_unconstrainedDualVal {V Ω : Type*} [Fintype V] [DecidableEq V]
    [MetricSpace Ω] [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω]
    (E : Finset (V × V)) {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    localMarginalDualVal E fV fE = unconstrainedDualVal E fV fE := by
  refine le_antisymm ?_ ?_
  · rw [localMarginalDualVal_def, unconstrainedDualVal_def]
    refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hfeas ↦ ?_
    refine le_trans ?_ (le_iSup₂ (f := fun (γ ψ : V × V → C(Ω, ℝ)) ↦
      (unconstrainedDualObjective E fV fE γ ψ : EReal)) φ ψ)
    rw [dualObjective_def, unconstrainedDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ ψ u) (hfV u)]
    rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff]
    simp_rw [negSupportReal_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun e he ↦ ?_)
    exact le_ciInf fun p ↦ by linarith [(mem_dualConstraintSet.mp (hfeas e he)) p.1 p.2]
  · rw [unconstrainedDualVal_def]
    refine iSup₂_le fun γ ψ ↦ ?_
    let ξ : V × V → ℝ := fun e ↦ ⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2)
    let φ : V × V → C(Ω, ℝ) := fun e ↦ γ e + ContinuousMap.const Ω (ξ e)
    have hfeas : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e) := by
      intro e he
      rw [mem_dualConstraintSet]
      intro x y
      have hlsc_e : LowerSemicontinuous (fun p : Ω × Ω ↦ fE e p - γ e p.1 - ψ e p.2) := by
        have h1 : LowerSemicontinuous (fun p : Ω × Ω ↦ fE e p + (-(γ e p.1) + -(ψ e p.2))) :=
          (hfE e he).add (((γ e).continuous.comp continuous_fst).neg.add
            ((ψ e).continuous.comp continuous_snd).neg).lowerSemicontinuous
        simpa [sub_eq_add_neg, add_assoc] using h1
      obtain ⟨p₀, hp₀⟩ := exists_isMinOn_of_lsc hlsc_e
      have hξ : ξ e ≤ fE e (x, y) - γ e x - ψ e y :=
        ciInf_le ⟨fE e p₀ - γ e p₀.1 - ψ e p₀.2, forall_mem_range.mpr hp₀⟩ (x, y)
      dsimp only [φ, ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith
    have hsup_ge : dualObjective E fV φ ψ ≤ localMarginalDualVal E fV fE := by
      rw [localMarginalDualVal_def]
      exact le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hfeas le_rfl))
    refine le_trans ?_ hsup_ge
    rw [dualObjective_def, unconstrainedDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ ψ u) (hfV u)]
    rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff]
    have hterm : ∀ u : V,
        negSupportReal (dualLinearOp E φ ψ u) (fV u) =
          (⨅ x : Ω, (fV u x - dualLinearOp E γ ψ u x)) +
            ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e := by
      intro u
      rw [negSupportReal_def]
      have hfun : (fun x : Ω ↦ fV u x - dualLinearOp E φ ψ u x) =
          fun x ↦ (fV u x - dualLinearOp E γ ψ u x) + ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e := by
        ext x
        rw [dualLinearOp_add_const_left]
        ring
      rw [hfun]
      have hdiff_lsc : LowerSemicontinuous (fun x ↦ fV u x - dualLinearOp E γ ψ u x) := by
        simpa [sub_eq_add_neg] using
          (hfV u).add (dualLinearOp E γ ψ u).continuous.neg.lowerSemicontinuous
      obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hdiff_lsc
      exact real_iInf_add_const
        ⟨fV u x₀ - dualLinearOp E γ ψ u x₀, forall_mem_range.mpr hx₀⟩ _
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_ξ : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e = ∑ e ∈ E, ξ e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    rw [hsum_ξ]

/-- Equality between constrained `(R-D^n)` and unconstrained polynomial dual
(`content.tex` eq. (15)). -/
theorem polyDualVal_eq_unconstrainedPolyDualVal {V : Type*} [Fintype V] [DecidableEq V]
    {M : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin M))} [CompactSpace Ω] [Nonempty Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) (n : ℕ) :
    polyDualVal E fV fE n = unconstrainedPolyDualVal E fV fE n := by
  refine le_antisymm ?_ ?_
  · rw [polyDualVal_def]
    refine iSup_le fun φ ↦ iSup_le fun ψ ↦ iSup_le fun hpoly ↦ iSup_le fun hfeas ↦ ?_
    have hsup_ge : (unconstrainedDualObjective E fV fE φ ψ : EReal) ≤
        unconstrainedPolyDualVal E fV fE n := by
      rw [unconstrainedPolyDualVal_def]
      exact le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hpoly le_rfl))
    refine le_trans ?_ hsup_ge
    rw [dualObjective_def, unconstrainedDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ ψ u) (hfV u)]
    rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff]
    simp_rw [negSupportReal_def]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun e he ↦ ?_)
    exact le_ciInf fun p ↦ by linarith [(mem_dualConstraintSet.mp (hfeas e he)) p.1 p.2]
  · rw [unconstrainedPolyDualVal_def]
    refine iSup_le fun γ ↦ iSup_le fun ψ ↦ iSup_le fun hpoly ↦ ?_
    let ξ : V × V → ℝ := fun e ↦ ⨅ p : Ω × Ω, (fE e p - γ e p.1 - ψ e p.2)
    let φ : V × V → C(Ω, ℝ) := fun e ↦ γ e + ContinuousMap.const Ω (ξ e)
    have hpoly' : ∀ e ∈ E, IsPolyOfDegreeLe n (φ e) ∧ IsPolyOfDegreeLe n (ψ e) := fun e he ↦
      ⟨(hpoly e he).1.add_const (ξ e), (hpoly e he).2⟩
    have hfeas : ∀ e ∈ E, (φ e, ψ e) ∈ dualConstraintSet (fE e) := by
      intro e he
      rw [mem_dualConstraintSet]
      intro x y
      have hlsc_e : LowerSemicontinuous (fun p : Ω × Ω ↦ fE e p - γ e p.1 - ψ e p.2) := by
        have h1 : LowerSemicontinuous (fun p : Ω × Ω ↦ fE e p + (-(γ e p.1) + -(ψ e p.2))) :=
          (hfE e he).add (((γ e).continuous.comp continuous_fst).neg.add
            ((ψ e).continuous.comp continuous_snd).neg).lowerSemicontinuous
        simpa [sub_eq_add_neg, add_assoc] using h1
      obtain ⟨p₀, hp₀⟩ := exists_isMinOn_of_lsc hlsc_e
      have hξ : ξ e ≤ fE e (x, y) - γ e x - ψ e y :=
        ciInf_le ⟨fE e p₀ - γ e p₀.1 - ψ e p₀.2, forall_mem_range.mpr hp₀⟩ (x, y)
      dsimp only [φ, ContinuousMap.add_apply, ContinuousMap.const_apply]
      linarith
    have hsup_ge : dualObjective E fV φ ψ ≤ polyDualVal E fV fE n := by
      rw [polyDualVal_def]
      exact le_iSup_of_le φ (le_iSup_of_le ψ (le_iSup_of_le hpoly' (le_iSup_of_le hfeas le_rfl)))
    refine le_trans ?_ hsup_ge
    rw [dualObjective_def, unconstrainedDualObjective_def]
    simp_rw [fun u ↦ neg_probSupportFun_eq_negSupportReal (dualLinearOp E φ ψ u) (hfV u)]
    rw [← ereal_coe_finset_sum, EReal.coe_le_coe_iff]
    have hterm : ∀ u : V,
        negSupportReal (dualLinearOp E φ ψ u) (fV u) =
          (⨅ x : Ω, (fV u x - dualLinearOp E γ ψ u x)) +
            ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e := by
      intro u
      rw [negSupportReal_def]
      have hfun : (fun x : Ω ↦ fV u x - dualLinearOp E φ ψ u x) =
          fun x ↦ (fV u x - dualLinearOp E γ ψ u x) + ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e := by
        ext x
        rw [dualLinearOp_add_const_left]
        ring
      rw [hfun]
      have hdiff_lsc : LowerSemicontinuous (fun x ↦ fV u x - dualLinearOp E γ ψ u x) := by
        simpa [sub_eq_add_neg] using
          (hfV u).add (dualLinearOp E γ ψ u).continuous.neg.lowerSemicontinuous
      obtain ⟨x₀, hx₀⟩ := exists_isMinOn_of_lsc hdiff_lsc
      exact real_iInf_add_const
        ⟨fV u x₀ - dualLinearOp E γ ψ u x₀, forall_mem_range.mpr hx₀⟩ _
    simp_rw [hterm, Finset.sum_add_distrib]
    have hsum_ξ : ∑ u : V, ∑ e ∈ E.filter (fun e ↦ e.1 = u), ξ e = ∑ e ∈ E, ξ e := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
    rw [hsum_ξ]

/-- `mrfPrimalVal` is not `⊤` whenever `Ω` is nonempty. -/
theorem mrfPrimalVal_ne_top {V Ω : Type*} [Fintype V] [Nonempty Ω] (E : Finset (V × V))
    (fV : V → Ω → ℝ) (fE : V × V → Ω × Ω → ℝ) :
    mrfPrimalVal E fV fE ≠ ⊤ := by
  rw [mrfPrimalVal_def]
  obtain ⟨x₀⟩ := ‹Nonempty Ω›
  exact ne_top_of_le_ne_top (EReal.coe_ne_top _) (iInf_le _ (fun _ ↦ x₀))

/-- `localMarginalVal` is finite (`≠ ⊤` and `≠ ⊥`) for compact nonempty `Ω` and lsc `fV, fE`. -/
theorem localMarginalVal_ne_top_and_ne_bot {V Ω : Type*} [Fintype V] [MetricSpace Ω]
    [CompactSpace Ω] [Nonempty Ω] [MeasurableSpace Ω] [BorelSpace Ω] (E : Finset (V × V))
    {fV : V → Ω → ℝ} {fE : V × V → Ω × Ω → ℝ}
    (hfV : ∀ u, LowerSemicontinuous (fV u)) (hfE : ∀ e ∈ E, LowerSemicontinuous (fE e)) :
    localMarginalVal E fV fE ≠ ⊤ ∧ localMarginalVal E fV fE ≠ ⊥ := by
  have hle_P : localMarginalVal E fV fE ≤ mrfPrimalVal E fV fE :=
    (localMarginalVal_le_globalMarginalVal E hfV hfE).trans
      (le_of_eq (globalMarginalVal_eq_mrfPrimalVal E hfV hfE))
  refine ⟨ne_top_of_le_ne_top (mrfPrimalVal_ne_top E fV fE) hle_P, ?_⟩
  choose cV hcV using fun u : V ↦ bddBelow_of_lsc (hfV u)
  choose cE hcE using fun e : E ↦ bddBelow_of_lsc (hfE e.1 e.2)
  have hlb : ((∑ u : V, cV u + ∑ e ∈ E.attach, cE e : ℝ) : EReal) ≤ localMarginalVal E fV fE := by
    rw [localMarginalVal_def]
    refine le_iInf fun μ ↦ ?_
    rw [localMarginalEnergy_def, EReal.coe_add, ereal_coe_finset_sum, ereal_coe_finset_sum]
    refine add_le_add (Finset.sum_le_sum fun u _ ↦
      coe_le_erealIntegral (measurable_of_lsc (hfV u)) (hcV u)) ?_
    rw [← Finset.sum_attach E (fun e ↦ otCost (fE e) (μ e.1) (μ e.2))]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    rw [otCost_def]
    exact le_iInf₂ fun π _ ↦ coe_le_erealIntegral (measurable_of_lsc (hfE e.1 e.2)) (hcE e)
  exact ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) hlb

end Papers.arxiv_2308_00079

end
