module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bojiang Li, Wen Chen, Zhendong Li, Qingqing
   Wu, Nan Cheng, Changle Li, Linglong Dai, "Robust Weighted Sum-Rate Maximization for
   Transmissive RIS Transmitter Enabled RSMA Networks", arXiv:2307.12307 (v1),
   https://arxiv.org/abs/2307.12307v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_12307/README.md.
-/

public import Papers.arxiv_2307_12307.StochasticProblem
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Product-Space Imperfect CSI Bridge to Problem (P1)

Bridge connecting the conditional-expectation ER–AR formulation (`ImperfectCSIModel`,
`avgCommonRate`, `avgPrivateRate`, `wesr`, `wasrFromCondExp`) to the conditional-law Problem `(P1)`
formulation (`condChannelLaw`, `condAvgCommonRate`, `condAvgPrivateRate`, `wasr`, `IsP1Feasible`,
`p1FeasibleSet`) from `arXiv:2307.12307v1` (Section II.A–II.B, Eqs. (5)–(7f)):

- **Conditional expectation evaluation on `ImperfectCSIModel.ofProd`**:
  `avgCommonRate_ofProd_ae` and `avgPrivateRate_ofProd_ae` prove that for independent channel
  estimates `estLaw` and estimation errors `errLaw`, the conditional expectations `avgCommonRate`
  and `avgPrivateRate` agree `a.e.` with `condAvgCommonRate` and `condAvgPrivateRate` on
  `condChannelLaw errLaw ω.1`.
- **Feasibility and WESR–WASR bridge**: `isP1Feasible_condChannelLaw_iff_avgRate_ae`,
  `wesr_policy_ofProd_eq_integral_wasr`, `wesr_ofProd_eq_integral_wasr`,
  `wesr_ofProd_le_upperBound`, and `wesr_policy_ofProd_le_of_isMaxOn_p1`, together with CSCG
  specializations (`avgCommonRate_ofProd_cscg_ae`, `avgPrivateRate_ofProd_cscg_ae`,
  `wesr_ofProd_cscg_eq_integral_wasr`).
- **Non-degenerate multi-user imperfect-CSI witness**: `exists_nondegenerate_imperfectCSIModel`
  instantiates `ImperfectCSIModel.ofProd` (`N = 2`, `K = 2`) with strict sub-σ-algebra
  `estimateSubAlgebra < mΩ`, non-zero channel estimate, non-constant error, `(P1)` feasibility,
  a.e. `avgCommonRate`/`avgPrivateRate` feasibility, and strictly positive `wesr = wasrFromCondExp`.

## Main declarations

- `avgCommonRate_ofProd_ae`, `avgPrivateRate_ofProd_ae`,
  `isP1Feasible_condChannelLaw_iff_avgRate_ae`, `wesr_policy_ofProd_eq_integral_wasr`,
  `wesr_ofProd_eq_integral_wasr`, `wesr_ofProd_le_upperBound`,
  `wesr_policy_ofProd_le_of_isMaxOn_p1`, `avgCommonRate_ofProd_cscg_ae`,
  `avgPrivateRate_ofProd_cscg_ae`, `wesr_ofProd_cscg_eq_integral_wasr`,
  `exists_nondegenerate_imperfectCSIModel`.

## Source correspondence

- `arXiv:2307.12307v1`, Section II.A–II.B, Eqs. (5)–(7): `avgCommonRate_ofProd_ae`,
  `avgPrivateRate_ofProd_ae`, `isP1Feasible_condChannelLaw_iff_avgRate_ae`,
  `wesr_policy_ofProd_eq_integral_wasr`, `wesr_ofProd_eq_integral_wasr`,
  `wesr_ofProd_le_upperBound`, `wesr_policy_ofProd_le_of_isMaxOn_p1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_12307

noncomputable section

open MeasureTheory
open scoped ENNReal InnerProductSpace Papers.arxiv_2307_12307

/-! ### Conditional Expectation vs. Product Marginal Integration -/

private lemma condExp_comap_fst_prod_ae {α β : Type*} [mα : MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : α × β → ℝ}
    (hf : Integrable f (μ.prod ν)) :
    MeasureTheory.condExp (MeasurableSpace.comap Prod.fst mα) (μ.prod ν) f
      =ᵐ[μ.prod ν] fun ω => ∫ y, f (ω.1, y) ∂ν := by
  let g : α × β → ℝ := fun ω => ∫ y, f (ω.1, y) ∂ν
  have hg_left : Integrable (fun x => ∫ y, f (x, y) ∂ν) μ := hf.integral_prod_left
  have hg_int : Integrable g (μ.prod ν) := hg_left.comp_fst ν
  rcases hf.1.integral_prod_right' with ⟨φ, hφ_sm, hφ_ae⟩
  have hg_sm : AEStronglyMeasurable[MeasurableSpace.comap Prod.fst mα] g (μ.prod ν) :=
    ⟨φ ∘ Prod.fst, hφ_sm.comp_measurable (comap_measurable Prod.fst),
      (measurePreserving_fst (μ := μ) (ν := ν)).quasiMeasurePreserving.ae hφ_ae⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq measurable_fst.comap_le hf
    (fun _ _ _ => hg_int.integrableOn) ?_ hg_sm).symm
  rintro s hs _
  rcases hs with ⟨A, hA, rfl⟩
  have hpre : (Prod.fst ⁻¹' A : Set (α × β)) = A ×ˢ Set.univ := by
    ext ⟨x, y⟩
    simp
  rw [hpre, setIntegral_prod f hf.integrableOn, setIntegral_prod g hg_int.integrableOn]
  refine setIntegral_congr_fun hA fun x _ => ?_
  simp_rw [setIntegral_univ]
  dsimp only [g]
  rw [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]

private lemma integrable_commonRate_ofProd {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    Integrable (fun ω =>
      commonRate σ2 ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω) p F)
      (estLaw.prod errLaw) :=
  integrable_commonRate_of_secondMoment hσ hp hF
    ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel_measurable k).aemeasurable
    (integrable_trueChannel_sq_ofProd estLaw errLaw hest_mom herr_mom k)

private lemma integrable_privateRate_ofProd {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    Integrable (fun ω =>
      privateRate σ2 ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω) p F k)
      (estLaw.prod errLaw) :=
  integrable_privateRate_of_secondMoment hσ hp hF
    ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel_measurable k).aemeasurable
    (integrable_trueChannel_sq_ofProd estLaw errLaw hest_mom herr_mom k) k

private lemma measurable_condAvgCommonRate {N K : ℕ} (σ2 : ℝ)
    (errLaw : Measure (ChannelEnsemble N K)) [SFinite errLaw]
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    Measurable fun hHat => condAvgCommonRate σ2 (condChannelLaw errLaw hHat) p F k := by
  simp_rw [condAvgCommonRate_condChannelLaw_eq]
  have hm : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      commonRate σ2 (ω.1 k + ω.2 k) p F) :=
    (measurable_commonRate σ2 p F).comp
      (((measurable_pi_apply k).comp measurable_fst).add
        ((measurable_pi_apply k).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

private lemma measurable_condAvgPrivateRate {N K : ℕ} (σ2 : ℝ)
    (errLaw : Measure (ChannelEnsemble N K)) [SFinite errLaw]
    (p : PowerAllocation K) (F : RISPrecoder N K) (k : Fin K) :
    Measurable fun hHat => condAvgPrivateRate σ2 (condChannelLaw errLaw hHat) p F k := by
  simp_rw [condAvgPrivateRate_condChannelLaw_eq]
  have hm : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      privateRate σ2 (ω.1 k + ω.2 k) p F k) :=
    (measurable_privateRate σ2 p F k).comp
      (((measurable_pi_apply k).comp measurable_fst).add
        ((measurable_pi_apply k).comp measurable_snd))
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

/-- On `ImperfectCSIModel.ofProd N K estLaw errLaw`, the conditional-expectation common rate
`avgCommonRate` agrees `a.e.` with `condAvgCommonRate` evaluated on `condChannelLaw errLaw ω.1`. -/
theorem avgCommonRate_ofProd_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    avgCommonRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k
      =ᵐ[(ImperfectCSIModel.ofProd N K estLaw errLaw).measure]
      fun ω => condAvgCommonRate σ2 (condChannelLaw errLaw ω.1) p F k := by
  have hint := integrable_commonRate_ofProd hσ estLaw errLaw hest_mom herr_mom hp hF k
  have hce := condExp_comap_fst_prod_ae estLaw errLaw hint
  filter_upwards [hce] with ω hω
  rw [avgCommonRate_def, ImperfectCSIModel.ofProd_estimateSubAlgebra,
    ImperfectCSIModel.ofProd_measure, hω, condAvgCommonRate_condChannelLaw_eq]
  simp_rw [ImperfectCSIModel.ofProd_trueChannel]

/-- On `ImperfectCSIModel.ofProd N K estLaw errLaw`, the conditional-expectation private rate
`avgPrivateRate` agrees `a.e.` with `condAvgPrivateRate` evaluated on
`condChannelLaw errLaw ω.1`. -/
theorem avgPrivateRate_ofProd_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    avgPrivateRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k
      =ᵐ[(ImperfectCSIModel.ofProd N K estLaw errLaw).measure]
      fun ω => condAvgPrivateRate σ2 (condChannelLaw errLaw ω.1) p F k := by
  have hint := integrable_privateRate_ofProd hσ estLaw errLaw hest_mom herr_mom hp hF k
  have hce := condExp_comap_fst_prod_ae estLaw errLaw hint
  filter_upwards [hce] with ω hω
  rw [avgPrivateRate_def, ImperfectCSIModel.ofProd_estimateSubAlgebra,
    ImperfectCSIModel.ofProd_measure, hω, condAvgPrivateRate_condChannelLaw_eq]
  simp_rw [ImperfectCSIModel.ofProd_trueChannel]

/-- Almost-everywhere `(P1)` feasibility under `condChannelLaw errLaw hHat` is equivalent to
almost-everywhere `(P1)` feasibility expressed through `avgCommonRate` and `avgPrivateRate` on
`ImperfectCSIModel.ofProd`. -/
theorem isP1Feasible_condChannelLaw_iff_avgRate_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (qos : Fin K → ℝ) (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    (p : PowerAllocation K) (F : RISPrecoder N K) (c : CommonRateAllocation K) :
    (∀ᵐ hHat ∂estLaw,
      (p, F, c) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat)) ↔
    (∀ᵐ ω ∂(ImperfectCSIModel.ofProd N K estLaw errLaw).measure,
      (∀ k, c.total ≤ avgCommonRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k ω) ∧
      (∀ k, qos k ≤ c.rate k +
        avgPrivateRate (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 p F k ω) ∧
      c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus) := by
  let csi := ImperfectCSIModel.ofProd N K estLaw errLaw
  have hfmp : MeasurePreserving (Prod.fst : ChannelEnsemble N K × ChannelEnsemble N K → _)
      (estLaw.prod errLaw) estLaw := measurePreserving_fst
  constructor
  · intro hae
    have hae_prod : ∀ᵐ ω ∂csi.measure,
        (p, F, c) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw ω.1) :=
      hfmp.quasiMeasurePreserving.ae hae
    have hc_base : c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus := by
      rcases hae.exists with ⟨_, hmem⟩
      rw [mem_p1FeasibleSet_iff, isP1Feasible_iff] at hmem
      exact ⟨hmem.2.2.1, hmem.2.2.2.1, hmem.2.2.2.2⟩
    have hcomm : ∀ k, avgCommonRate csi σ2 p F k =ᵐ[csi.measure]
        fun ω => condAvgCommonRate σ2 (condChannelLaw errLaw ω.1) p F k :=
      fun k => avgCommonRate_ofProd_ae hσ estLaw errLaw hest_mom herr_mom hc_base.2.1
        hc_base.2.2 k
    have hpriv : ∀ k, avgPrivateRate csi σ2 p F k =ᵐ[csi.measure]
        fun ω => condAvgPrivateRate σ2 (condChannelLaw errLaw ω.1) p F k :=
      fun k => avgPrivateRate_ofProd_ae hσ estLaw errLaw hest_mom herr_mom hc_base.2.1
        hc_base.2.2 k
    filter_upwards [hae_prod, ae_all_iff.2 hcomm, ae_all_iff.2 hpriv] with ω hω h1 h2
    rw [mem_p1FeasibleSet_iff, isP1Feasible_iff] at hω
    refine ⟨fun k => ?_, fun k => ?_, hω.2.2.1, hω.2.2.2.1, hω.2.2.2.2⟩
    · rw [h1 k]
      exact hω.1 k
    · rw [h2 k]
      exact hω.2.1 k
  · intro hae
    have hc_base : c.IsNonneg ∧ p.IsFeasible P_t ∧ F.IsUnitModulus := by
      rcases hae.exists with ⟨_, _, _, hc, hp, hF⟩
      exact ⟨hc, hp, hF⟩
    have hcomm : ∀ k, avgCommonRate csi σ2 p F k =ᵐ[csi.measure]
        fun ω => condAvgCommonRate σ2 (condChannelLaw errLaw ω.1) p F k :=
      fun k => avgCommonRate_ofProd_ae hσ estLaw errLaw hest_mom herr_mom hc_base.2.1
        hc_base.2.2 k
    have hpriv : ∀ k, avgPrivateRate csi σ2 p F k =ᵐ[csi.measure]
        fun ω => condAvgPrivateRate σ2 (condChannelLaw errLaw ω.1) p F k :=
      fun k => avgPrivateRate_ofProd_ae hσ estLaw errLaw hest_mom herr_mom hc_base.2.1
        hc_base.2.2 k
    have hae_prod : ∀ᵐ ω ∂csi.measure,
        (p, F, c) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw ω.1) := by
      filter_upwards [hae, ae_all_iff.2 hcomm, ae_all_iff.2 hpriv] with ω hω h1 h2
      rw [mem_p1FeasibleSet_iff, isP1Feasible_iff]
      refine ⟨fun k => ?_, fun k => ?_, hω.2.2.1, hω.2.2.2.1, hω.2.2.2.2⟩
      · rw [← h1 k]
        exact hω.1 k
      · rw [← h2 k]
        exact hω.2.1 k
    have hae_fst : ∀ᵐ hHat ∂(csi.measure.map Prod.fst),
        (p, F, c) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat) := by
      refine (ae_map_iff measurable_fst.aemeasurable ?_).mpr hae_prod
      have hset : {hHat : ChannelEnsemble N K |
          (p, F, c) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat)} =
          (⋂ k : Fin K, {hHat | c.total ≤
            condAvgCommonRate σ2 (condChannelLaw errLaw hHat) p F k}) ∩
          (⋂ k : Fin K, {hHat | qos k ≤ c.rate k +
            condAvgPrivateRate σ2 (condChannelLaw errLaw hHat) p F k}) := by
        ext hHat
        simp only [mem_p1FeasibleSet_iff, isP1Feasible_iff, Set.mem_inter_iff,
          Set.mem_iInter, Set.mem_ofPred_eq]
        exact ⟨fun h => ⟨h.1, h.2.1⟩,
          fun h => ⟨h.1, h.2, hc_base.1, hc_base.2.1, hc_base.2.2⟩⟩
      rw [hset]
      exact (MeasurableSet.iInter fun k =>
          measurableSet_le measurable_const (measurable_condAvgCommonRate σ2 errLaw p F k)).inter
        (MeasurableSet.iInter fun k =>
          measurableSet_le measurable_const
            (measurable_const.add (measurable_condAvgPrivateRate σ2 errLaw p F k)))
    change ∀ᵐ hHat ∂(estLaw.prod errLaw).map Prod.fst, _ at hae_fst
    rw [hfmp.map_eq] at hae_fst
    exact hae_fst

private lemma integrable_wasr_policy_ofProd {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : ChannelEnsemble N K → PowerAllocation K} (hp_meas : Measurable p)
    (hp_feas : ∀ hHat, (p hHat).IsFeasible P_t)
    {F : ChannelEnsemble N K → RISPrecoder N K} (hF_meas : Measurable F)
    (hF_unit : ∀ hHat, (F hHat).IsUnitModulus)
    {c : ChannelEnsemble N K → CommonRateAllocation K} (hc_meas : Measurable c)
    (hc_nonneg : ∀ hHat, (c hHat).IsNonneg)
    (hc_comm : ∀ hHat k, (c hHat).total ≤
      condAvgCommonRate σ2 (condChannelLaw errLaw hHat) (p hHat) (F hHat) k) :
    (∀ k, Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      privateRate σ2 ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω)
        (p ω.1) (F ω.1) k) (estLaw.prod errLaw)) ∧
    (∀ k, Integrable (fun hHat => (c hHat).rate k) estLaw) ∧
    Integrable (fun hHat =>
      wasr σ2 u (condChannelLaw errLaw hHat) (p hHat) (F hHat) (c hHat)) estLaw := by
  let csi := ImperfectCSIModel.ofProd N K estLaw errLaw
  have hp_fst : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K => p ω.1) :=
    hp_meas.comp measurable_fst
  have hF_fst : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K => F ω.1) :=
    hF_meas.comp measurable_fst
  have hpriv_int : ∀ k, Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      privateRate σ2 (csi.trueChannel k ω) (p ω.1) (F ω.1) k) (estLaw.prod errLaw) :=
    fun k => integrable_privateRate_policy_of_secondMoment hσ hp_fst (fun ω => hp_feas ω.1)
      hF_fst (fun ω => hF_unit ω.1) (csi.trueChannel_measurable k)
      (integrable_trueChannel_sq_ofProd estLaw errLaw hest_mom herr_mom k) k
  have hcomm_int_prod : ∀ k, Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      commonRate σ2 (csi.trueChannel k ω) (p ω.1) (F ω.1)) (estLaw.prod errLaw) := by
    intro k
    have hmeas : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
        commonRate σ2 (csi.trueChannel k ω) (p ω.1) (F ω.1)) := by
      have hm1 : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
          commonSignalPower (csi.trueChannel k ω) (p ω.1) (F ω.1)) := by
        simp only [commonSignalPower_def]
        exact ((PowerAllocation.continuous_common.measurable.comp hp_fst).mul
          (Complex.continuous_normSq.measurable.comp
            (continuous_inner.measurable.comp ((csi.trueChannel_measurable k).prodMk
              (RISPrecoder.continuous_common.measurable.comp hF_fst)))))
      have hm2 : Measurable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
          interfCommonPower σ2 (csi.trueChannel k ω) (p ω.1) (F ω.1)) := by
        simp only [interfCommonPower_def]
        refine Measurable.add ?_ measurable_const
        exact Finset.measurable_sum Finset.univ fun j _ =>
          ((PowerAllocation.continuous_priv j).measurable.comp hp_fst).mul
            (Complex.continuous_normSq.measurable.comp
              (continuous_inner.measurable.comp ((csi.trueChannel_measurable k).prodMk
                ((RISPrecoder.continuous_priv j).measurable.comp hF_fst))))
      simp only [commonRate_def, Real.logb, commonSINR_def]
      exact (Real.measurable_log.comp (measurable_const.add (hm1.div hm2))).div_const _
    have hdom : Integrable (fun ω => (P_t * N / (σ2 * Real.log 2)) *
        ‖csi.trueChannel k ω‖ ^ 2) (estLaw.prod errLaw) :=
      (integrable_trueChannel_sq_ofProd estLaw errLaw hest_mom herr_mom k).const_mul _
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_of_nonneg (commonRate_nonneg hσ.le _ (hp_feas ω.1).1 (hp_feas ω.1).2.1 (F ω.1))]
    calc commonRate σ2 (csi.trueChannel k ω) (p ω.1) (F ω.1)
        ≤ P_t * N * ‖csi.trueChannel k ω‖ ^ 2 / (σ2 * Real.log 2) :=
          commonRate_le_linear_bound hσ _ (hp_feas ω.1) (hF_unit ω.1)
      _ = (P_t * N / (σ2 * Real.log 2)) * ‖csi.trueChannel k ω‖ ^ 2 := by ring
  have hc_int : ∀ k, Integrable (fun hHat => (c hHat).rate k) estLaw := by
    intro k
    have havg_int : Integrable (fun hHat =>
        condAvgCommonRate σ2 (condChannelLaw errLaw hHat) (p hHat) (F hHat) k) estLaw := by
      simp_rw [condAvgCommonRate_condChannelLaw_eq]
      exact (hcomm_int_prod k).integral_prod_left
    have hm : Measurable (fun hHat => (c hHat).rate k) :=
      (CommonRateAllocation.continuous_rate k).measurable.comp hc_meas
    refine havg_int.mono' hm.aestronglyMeasurable ?_
    filter_upwards with hHat
    rw [Real.norm_of_nonneg (hc_nonneg hHat k)]
    have hle : (c hHat).rate k ≤ (c hHat).total := by
      rw [CommonRateAllocation.total_def]
      exact Finset.single_le_sum (fun j _ => hc_nonneg hHat j) (Finset.mem_univ k)
    exact hle.trans (hc_comm hHat k)
  have hwasr_int : Integrable (fun hHat =>
      wasr σ2 u (condChannelLaw errLaw hHat) (p hHat) (F hHat) (c hHat)) estLaw := by
    simp_rw [wasr_def, condAvgPrivateRate_condChannelLaw_eq]
    refine integrable_finsetSum Finset.univ fun k _ => ?_
    exact ((hpriv_int k).integral_prod_left.add (hc_int k)).const_mul (u k)
  exact ⟨hpriv_int, hc_int, hwasr_int⟩

/-- On `ImperfectCSIModel.ofProd N K estLaw errLaw`, the policy WESR equals the integral over
`estLaw` of the conditional-law Problem `(P1)` objective `wasr σ2 u (condChannelLaw errLaw hHat)`.
-/
theorem wesr_policy_ofProd_eq_integral_wasr {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : ChannelEnsemble N K → PowerAllocation K} (hp_meas : Measurable p)
    (hp_feas : ∀ hHat, (p hHat).IsFeasible P_t)
    {F : ChannelEnsemble N K → RISPrecoder N K} (hF_meas : Measurable F)
    (hF_unit : ∀ hHat, (F hHat).IsUnitModulus)
    {c : ChannelEnsemble N K → CommonRateAllocation K} (hc_meas : Measurable c)
    (hc_nonneg : ∀ hHat, (c hHat).IsNonneg)
    (hc_comm : ∀ hHat k, (c hHat).total ≤
      condAvgCommonRate σ2 (condChannelLaw errLaw hHat) (p hHat) (F hHat) k) :
    (∑ k : Fin K, u k * ∫ ω, (privateRate σ2
        ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω) (p ω.1) (F ω.1) k +
        (c ω.1).rate k) ∂(ImperfectCSIModel.ofProd N K estLaw errLaw).measure) =
      ∫ hHat, wasr σ2 u (condChannelLaw errLaw hHat) (p hHat) (F hHat) (c hHat) ∂estLaw := by
  rcases integrable_wasr_policy_ofProd hσ u estLaw errLaw hest_mom herr_mom hp_meas hp_feas
    hF_meas hF_unit hc_meas hc_nonneg hc_comm with ⟨hpriv_int, hc_int, _⟩
  simp_rw [wasr_def, condAvgPrivateRate_condChannelLaw_eq]
  have hterm_int : ∀ k ∈ Finset.univ, Integrable (fun hHat =>
      u k * ((∫ e, privateRate σ2 (hHat k + e k) (p hHat) (F hHat) k ∂errLaw) +
        (c hHat).rate k)) estLaw :=
    fun k _ => ((hpriv_int k).integral_prod_left.add (hc_int k)).const_mul (u k)
  rw [integral_finsetSum Finset.univ hterm_int]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  congr 1
  have hc_prod : Integrable (fun ω : ChannelEnsemble N K × ChannelEnsemble N K =>
      (c ω.1).rate k) (estLaw.prod errLaw) := (hc_int k).comp_fst errLaw
  have h1_int : Integrable (fun a : ChannelEnsemble N K =>
      ∫ e : ChannelEnsemble N K, privateRate σ2 (a k + e k) (p a) (F a) k ∂errLaw) estLaw :=
    (hpriv_int k).integral_prod_left
  rw [show (ImperfectCSIModel.ofProd N K estLaw errLaw).measure = estLaw.prod errLaw from rfl]
  rw [integral_add (hpriv_int k) hc_prod, integral_add h1_int (hc_int k)]
  congr 1
  · exact integral_prod _ (hpriv_int k)
  · rw [integral_prod _ hc_prod]
    simp_rw [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, smul_eq_mul,
      one_mul]

/-- Constant-policy specialization: `wesr (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 u p F c`
equals `∫ hHat, wasr σ2 u (condChannelLaw errLaw hHat) p F c ∂estLaw`. -/
theorem wesr_ofProd_eq_integral_wasr {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus)
    {c : CommonRateAllocation K} (hc_nonneg : c.IsNonneg)
    (hc_comm : ∀ hHat k, c.total ≤
      condAvgCommonRate σ2 (condChannelLaw errLaw hHat) p F k) :
    wesr (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 u p F c =
      ∫ hHat, wasr σ2 u (condChannelLaw errLaw hHat) p F c ∂estLaw := by
  rw [wesr_def]
  exact wesr_policy_ofProd_eq_integral_wasr hσ u estLaw errLaw hest_mom herr_mom
    measurable_const (fun _ => hp) measurable_const (fun _ => hF)
    measurable_const (fun _ => hc_nonneg) hc_comm

/-- Pointwise `(P1)` optimality of a measurable policy `(p_star, F_star, c_star)` on
`condChannelLaw errLaw hHat` implies global WESR optimality over any `(P1)`-feasible policy
`(p, F, c)` on `ImperfectCSIModel.ofProd N K estLaw errLaw`. -/
theorem wesr_policy_ofProd_le_of_isMaxOn_p1 {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    {u qos : Fin K → ℝ} (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : ChannelEnsemble N K → PowerAllocation K} (hp_meas : Measurable p)
    {F : ChannelEnsemble N K → RISPrecoder N K} (hF_meas : Measurable F)
    {c : ChannelEnsemble N K → CommonRateAllocation K} (hc_meas : Measurable c)
    (hfeas : ∀ hHat,
      (p hHat, F hHat, c hHat) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat))
    {p_star : ChannelEnsemble N K → PowerAllocation K} (hp_star : Measurable p_star)
    {F_star : ChannelEnsemble N K → RISPrecoder N K} (hF_star : Measurable F_star)
    {c_star : ChannelEnsemble N K → CommonRateAllocation K} (hc_star : Measurable c_star)
    (hfeas_star : ∀ hHat,
      (p_star hHat, F_star hHat, c_star hHat) ∈
        p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat))
    (hmax : ∀ᵐ hHat ∂estLaw, IsMaxOn
      (fun q : PowerAllocation K × RISPrecoder N K × CommonRateAllocation K =>
        wasr σ2 u (condChannelLaw errLaw hHat) q.1 q.2.1 q.2.2)
      (p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat))
      (p_star hHat, F_star hHat, c_star hHat)) :
    (∑ k : Fin K, u k * ∫ ω, (privateRate σ2
        ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω) (p ω.1) (F ω.1) k +
        (c ω.1).rate k) ∂(ImperfectCSIModel.ofProd N K estLaw errLaw).measure) ≤
      (∑ k : Fin K, u k * ∫ ω, (privateRate σ2
        ((ImperfectCSIModel.ofProd N K estLaw errLaw).trueChannel k ω)
          (p_star ω.1) (F_star ω.1) k +
        (c_star ω.1).rate k) ∂(ImperfectCSIModel.ofProd N K estLaw errLaw).measure) := by
  have h1 : ∀ hHat, (∀ k, (c hHat).total ≤
      condAvgCommonRate σ2 (condChannelLaw errLaw hHat) (p hHat) (F hHat) k) ∧
      (c hHat).IsNonneg ∧ (p hHat).IsFeasible P_t ∧ (F hHat).IsUnitModulus := fun hHat => by
    have h := (mem_p1FeasibleSet_iff σ2 P_t qos (condChannelLaw errLaw hHat)
      (p hHat, F hHat, c hHat)).mp (hfeas hHat)
    rw [isP1Feasible_iff] at h
    exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have h2 : ∀ hHat, (∀ k, (c_star hHat).total ≤
      condAvgCommonRate σ2 (condChannelLaw errLaw hHat) (p_star hHat) (F_star hHat) k) ∧
      (c_star hHat).IsNonneg ∧ (p_star hHat).IsFeasible P_t ∧ (F_star hHat).IsUnitModulus :=
    fun hHat => by
      have h := (mem_p1FeasibleSet_iff σ2 P_t qos (condChannelLaw errLaw hHat)
        (p_star hHat, F_star hHat, c_star hHat)).mp (hfeas_star hHat)
      rw [isP1Feasible_iff] at h
      exact ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩
  have hint1 := (integrable_wasr_policy_ofProd hσ u estLaw errLaw hest_mom herr_mom hp_meas
    (fun hHat => (h1 hHat).2.2.1) hF_meas (fun hHat => (h1 hHat).2.2.2) hc_meas
    (fun hHat => (h1 hHat).2.1) (fun hHat => (h1 hHat).1)).2.2
  have hint2 := (integrable_wasr_policy_ofProd hσ u estLaw errLaw hest_mom herr_mom hp_star
    (fun hHat => (h2 hHat).2.2.1) hF_star (fun hHat => (h2 hHat).2.2.2) hc_star
    (fun hHat => (h2 hHat).2.1) (fun hHat => (h2 hHat).1)).2.2
  have heq1 := wesr_policy_ofProd_eq_integral_wasr hσ u estLaw errLaw hest_mom herr_mom hp_meas
    (fun hHat => (h1 hHat).2.2.1) hF_meas (fun hHat => (h1 hHat).2.2.2) hc_meas
    (fun hHat => (h1 hHat).2.1) (fun hHat => (h1 hHat).1)
  have heq2 := wesr_policy_ofProd_eq_integral_wasr hσ u estLaw errLaw hest_mom herr_mom hp_star
    (fun hHat => (h2 hHat).2.2.1) hF_star (fun hHat => (h2 hHat).2.2.2) hc_star
    (fun hHat => (h2 hHat).2.1) (fun hHat => (h2 hHat).1)
  rw [heq1, heq2]
  refine integral_mono_ae hint1 hint2 ?_
  filter_upwards [hmax] with hHat hHat_max
  exact isMaxOn_iff.mp hHat_max (p hHat, F hHat, c hHat) (hfeas hHat)

/-- Finite second-moment upper bound on `wesr` on `ImperfectCSIModel.ofProd N K estLaw errLaw`
for any `(P1)`-feasible point `(p, F, c)` under `condChannelLaw errLaw hHat`. -/
theorem wesr_ofProd_le_upperBound {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2) (hPt : 0 ≤ P_t)
    {u qos : Fin K → ℝ} (hu : ∀ k, 0 ≤ u k)
    (estLaw errLaw : Measure (ChannelEnsemble N K))
    [IsProbabilityMeasure estLaw] [IsProbabilityMeasure errLaw]
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    (herr_mom : ∀ k, Integrable (fun e => ‖e k‖ ^ 2) errLaw)
    {p : PowerAllocation K} {F : RISPrecoder N K} {c : CommonRateAllocation K}
    (hfeas : ∀ hHat, (p, F, c) ∈ p1FeasibleSet σ2 P_t qos (condChannelLaw errLaw hHat)) :
    wesr (ImperfectCSIModel.ofProd N K estLaw errLaw) σ2 u p F c ≤
      ∑ k : Fin K, 2 * u k * Real.logb 2 (1 + P_t * N *
        (2 * (∫ hHat, ‖hHat k‖ ^ 2 ∂estLaw) + 2 * (∫ e, ‖e k‖ ^ 2 ∂errLaw)) / σ2) := by
  have hc_nonneg : c.IsNonneg := (hfeas 0).2.2.1
  have hp_feas : p.IsFeasible P_t := (hfeas 0).2.2.2.1
  have hF_unit : F.IsUnitModulus := (hfeas 0).2.2.2.2
  rw [wesr_ofProd_eq_integral_wasr hσ u estLaw errLaw hest_mom herr_mom hp_feas hF_unit hc_nonneg
    (fun hHat => (hfeas hHat).1)]
  have hint_wasr : Integrable (fun hHat =>
      wasr σ2 u (condChannelLaw errLaw hHat) p F c) estLaw :=
    (integrable_wasr_policy_ofProd hσ u estLaw errLaw hest_mom herr_mom measurable_const
      (fun _ => hp_feas) measurable_const (fun _ => hF_unit) measurable_const
      (fun _ => hc_nonneg) (fun hHat => (hfeas hHat).1)).2.2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let g : Fin K → ChannelEnsemble N K → ℝ := fun k hHat =>
    1 + P_t * N * (2 * ‖hHat k‖ ^ 2 + 2 * ∫ e, ‖e k‖ ^ 2 ∂errLaw) / σ2
  have hg_ge : ∀ k hHat, 1 ≤ g k hHat := fun k hHat => by
    have he_nn : 0 ≤ ∫ e, ‖e k‖ ^ 2 ∂errLaw := integral_nonneg fun _ => sq_nonneg _
    have hnn : 0 ≤ P_t * N * (2 * ‖hHat k‖ ^ 2 + 2 * ∫ e, ‖e k‖ ^ 2 ∂errLaw) / σ2 :=
      div_nonneg (mul_nonneg (mul_nonneg hPt (Nat.cast_nonneg N))
        (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
          (mul_nonneg zero_le_two he_nn))) hσ.le
    dsimp only [g]
    linarith
  have hg_int : ∀ k, Integrable (g k) estLaw := fun k => by
    have h1 : Integrable (fun hHat : ChannelEnsemble N K =>
        1 + P_t * N * (2 * ∫ e, ‖e k‖ ^ 2 ∂errLaw) / σ2 +
          (2 * P_t * N / σ2) * ‖hHat k‖ ^ 2) estLaw :=
      (integrable_const _).add ((hest_mom k).const_mul _)
    convert h1 using 1
    ext hHat
    dsimp only [g]
    ring
  have hlog_int : ∀ k, Integrable (Real.log ∘ g k) estLaw := fun k => by
    refine (hg_int k).mono' ?_ ?_
    · exact (Real.measurable_log.comp_aemeasurable (hg_int k).aemeasurable).aestronglyMeasurable
    · filter_upwards with hHat
      have hpos : 0 < g k hHat := lt_of_lt_of_le zero_lt_one (hg_ge k hHat)
      have hnn : 0 ≤ Real.log (g k hHat) := Real.log_nonneg (hg_ge k hHat)
      rw [Function.comp_apply, Real.norm_of_nonneg hnn]
      linarith [Real.log_le_sub_one_of_pos hpos, hg_ge k hHat]
  have hlogb_int : ∀ k, Integrable (fun hHat => 2 * u k * Real.logb 2 (g k hHat)) estLaw :=
    fun k => by
      have hdiv : Integrable (fun hHat => Real.log (g k hHat) / Real.log 2) estLaw :=
        (hlog_int k).div_const _
      simpa [Real.logb, Function.comp] using hdiv.const_mul (2 * u k)
  have hub_int : Integrable (fun hHat => ∑ k : Fin K, 2 * u k * Real.logb 2 (g k hHat)) estLaw :=
    integrable_finsetSum Finset.univ fun k _ => hlogb_int k
  have hmono : (∫ hHat, wasr σ2 u (condChannelLaw errLaw hHat) p F c ∂estLaw) ≤
      ∫ hHat, ∑ k : Fin K, 2 * u k * Real.logb 2 (g k hHat) ∂estLaw := by
    refine integral_mono hint_wasr hub_int fun hHat => ?_
    refine (wasr_le_upperBound_of_secondMoment hσ hu
      (fun k => isProbabilityMeasure_condChannelLaw errLaw hHat k)
      (fun k => integrable_sq_condChannelLaw errLaw herr_mom hHat k) (hfeas hHat)).trans ?_
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (hu k))
    have hmom_nn : 0 ≤ ∫ h_k, ‖h_k‖ ^ 2 ∂(condChannelLaw errLaw hHat k) :=
      integral_nonneg fun _ => sq_nonneg _
    have harg_pos : 0 < 1 + P_t * N *
        (∫ h_k, ‖h_k‖ ^ 2 ∂(condChannelLaw errLaw hHat k)) / σ2 := by
      have h1 : 0 ≤ P_t * N * (∫ h_k, ‖h_k‖ ^ 2 ∂(condChannelLaw errLaw hHat k)) / σ2 :=
        div_nonneg (mul_nonneg (mul_nonneg hPt (Nat.cast_nonneg N)) hmom_nn) hσ.le
      linarith
    have hmom_le : (∫ h_k, ‖h_k‖ ^ 2 ∂(condChannelLaw errLaw hHat k)) ≤
        2 * ‖hHat k‖ ^ 2 + 2 * ∫ e, ‖e k‖ ^ 2 ∂errLaw := by
      rw [condChannelLaw_def]
      have hf_sm : AEStronglyMeasurable (fun h_k : EuclideanSpace ℂ (Fin N) => ‖h_k‖ ^ 2)
          (Measure.map (fun e : ChannelEnsemble N K => hHat k + e k) errLaw) :=
        ((continuous_norm.pow 2).measurable.aestronglyMeasurable)
      rw [integral_map (f := fun h_k : EuclideanSpace ℂ (Fin N) => ‖h_k‖ ^ 2)
        (φ := fun e : ChannelEnsemble N K => hHat k + e k)
        ((measurable_const_add (hHat k)).comp (measurable_pi_apply k)).aemeasurable hf_sm]
      have hint_sq : Integrable (fun e : ChannelEnsemble N K => ‖hHat k + e k‖ ^ 2) errLaw := by
        have hdom_e : Integrable (fun e : ChannelEnsemble N K =>
            2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2) errLaw :=
          (integrable_const _).add ((herr_mom k).const_mul 2)
        refine hdom_e.mono' ((continuous_norm.pow 2).measurable.comp
          ((measurable_const_add (hHat k)).comp (measurable_pi_apply k))).aestronglyMeasurable ?_
        filter_upwards with e
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have htri : ‖hHat k + e k‖ ≤ ‖hHat k‖ + ‖e k‖ := norm_add_le _ _
        have hsq : (‖hHat k‖ + ‖e k‖) ^ 2 ≤ 2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2 := by
          nlinarith [sq_nonneg (‖hHat k‖ - ‖e k‖)]
        exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
      have hdom_int : Integrable (fun e : ChannelEnsemble N K =>
          2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2) errLaw :=
        (integrable_const _).add ((herr_mom k).const_mul 2)
      calc ∫ e, ‖hHat k + e k‖ ^ 2 ∂errLaw
          ≤ ∫ e, (2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2) ∂errLaw := by
            refine integral_mono hint_sq hdom_int fun e => ?_
            have htri : ‖hHat k + e k‖ ≤ ‖hHat k‖ + ‖e k‖ := norm_add_le _ _
            have hsq : (‖hHat k‖ + ‖e k‖) ^ 2 ≤ 2 * ‖hHat k‖ ^ 2 + 2 * ‖e k‖ ^ 2 := by
              nlinarith [sq_nonneg (‖hHat k‖ - ‖e k‖)]
            exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
        _ = 2 * ‖hHat k‖ ^ 2 + 2 * ∫ e, ‖e k‖ ^ 2 ∂errLaw := by
            rw [integral_add (integrable_const _) ((herr_mom k).const_mul 2),
              integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
              one_mul, integral_const_mul]
    refine Real.logb_le_logb_of_le (by norm_num) harg_pos ?_
    dsimp only [g]
    gcongr
  refine hmono.trans ?_
  rw [integral_finsetSum Finset.univ fun k _ => hlogb_int k]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [integral_const_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg zero_le_two (hu k))
  have hconcave : ConcaveOn ℝ (Set.Ici (1 : ℝ)) Real.log :=
    ConcaveOn.subset strictConcaveOn_log_Ioi.concaveOn
      (Set.Ici_subset_Ioi.2 zero_lt_one) (convex_Ici 1)
  have hcont : ContinuousOn Real.log (Set.Ici (1 : ℝ)) :=
    Real.continuousOn_log.mono fun x hx => ne_of_gt (lt_of_lt_of_le zero_lt_one hx)
  have hjensen := hconcave.le_map_integral hcont isClosed_Ici
    (Filter.Eventually.of_forall (hg_ge k)) (hg_int k) (hlog_int k)
  have hg_integral : ∫ hHat, g k hHat ∂estLaw =
      1 + P_t * N * (2 * (∫ hHat, ‖hHat k‖ ^ 2 ∂estLaw) + 2 * (∫ e, ‖e k‖ ^ 2 ∂errLaw)) / σ2 := by
    have h_eq : (fun hHat => g k hHat) = fun hHat =>
        (1 + P_t * N * (2 * ∫ e, ‖e k‖ ^ 2 ∂errLaw) / σ2) +
          (2 * P_t * N / σ2) * ‖hHat k‖ ^ 2 := by
      ext hHat
      dsimp only [g]
      ring
    rw [h_eq, integral_add (integrable_const _) ((hest_mom k).const_mul _),
      integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_const_mul]
    ring
  rw [hg_integral] at hjensen
  simp only [Real.logb]
  rw [integral_div]
  exact div_le_div_of_nonneg_right hjensen hlog2.le

/-! ### CSCG Specializations -/

/-- CSCG specialization of `avgCommonRate_ofProd_ae` under `errLaw = cscgChannelLaw N σ_err2`. -/
theorem avgCommonRate_ofProd_cscg_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (estLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure estLaw]
    (σ_err2 : Fin K → ℝ)
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    let : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
      isProbabilityMeasure_cscgChannelLaw N σ_err2
    avgCommonRate (ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)) σ2 p F k
      =ᵐ[(ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)).measure]
      fun ω => condAvgCommonRate σ2 (condChannelLaw (cscgChannelLaw N σ_err2) ω.1) p F k := by
  have : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
    isProbabilityMeasure_cscgChannelLaw N σ_err2
  exact avgCommonRate_ofProd_ae hσ estLaw (cscgChannelLaw N σ_err2) hest_mom
    (integrable_cscgChannelLaw_sq N σ_err2) hp hF k

/-- CSCG specialization of `avgPrivateRate_ofProd_ae` under `errLaw = cscgChannelLaw N σ_err2`. -/
theorem avgPrivateRate_ofProd_cscg_ae {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (estLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure estLaw]
    (σ_err2 : Fin K → ℝ)
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus) (k : Fin K) :
    let : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
      isProbabilityMeasure_cscgChannelLaw N σ_err2
    avgPrivateRate (ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)) σ2 p F k
      =ᵐ[(ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)).measure]
      fun ω => condAvgPrivateRate σ2 (condChannelLaw (cscgChannelLaw N σ_err2) ω.1) p F k := by
  have : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
    isProbabilityMeasure_cscgChannelLaw N σ_err2
  exact avgPrivateRate_ofProd_ae hσ estLaw (cscgChannelLaw N σ_err2) hest_mom
    (integrable_cscgChannelLaw_sq N σ_err2) hp hF k

/-- CSCG specialization of `wesr_ofProd_eq_integral_wasr` under
`errLaw = cscgChannelLaw N σ_err2`. -/
theorem wesr_ofProd_cscg_eq_integral_wasr {N K : ℕ} {σ2 P_t : ℝ} (hσ : 0 < σ2)
    (u : Fin K → ℝ) (estLaw : Measure (ChannelEnsemble N K)) [IsProbabilityMeasure estLaw]
    (σ_err2 : Fin K → ℝ)
    (hest_mom : ∀ k, Integrable (fun h => ‖h k‖ ^ 2) estLaw)
    {p : PowerAllocation K} (hp : p.IsFeasible P_t)
    {F : RISPrecoder N K} (hF : F.IsUnitModulus)
    {c : CommonRateAllocation K} (hc_nonneg : c.IsNonneg)
    (hc_comm : ∀ hHat k, c.total ≤
      condAvgCommonRate σ2 (condChannelLaw (cscgChannelLaw N σ_err2) hHat) p F k) :
    let : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
      isProbabilityMeasure_cscgChannelLaw N σ_err2
    wesr (ImperfectCSIModel.ofProd N K estLaw (cscgChannelLaw N σ_err2)) σ2 u p F c =
      ∫ hHat, wasr σ2 u (condChannelLaw (cscgChannelLaw N σ_err2) hHat) p F c ∂estLaw := by
  have : IsProbabilityMeasure (cscgChannelLaw N σ_err2) :=
    isProbabilityMeasure_cscgChannelLaw N σ_err2
  exact wesr_ofProd_eq_integral_wasr hσ u estLaw (cscgChannelLaw N σ_err2) hest_mom
    (integrable_cscgChannelLaw_sq N σ_err2) hp hF hc_nonneg hc_comm

/-! ### Non-Degenerate Imperfect-CSI Witness -/

private def stdBasis2 (k : Fin 2) : EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℂ).symm (fun n => if n = k then 1 else 0)

private lemma stdBasis2_apply (k n : Fin 2) :
    stdBasis2 k n = if n = k then 1 else 0 := rfl

private lemma stdBasis2_inner (j k : Fin 2) :
    ⟪stdBasis2 j, stdBasis2 k⟫_ℂ = if j = k then 1 else 0 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [stdBasis2_apply]
  fin_cases j <;> fin_cases k <;> norm_num

private lemma privateRate_scaledBasis (k : Fin 2) (α : ℂ) :
    privateRate (1 : ℝ) (stdBasis2 k + α • stdBasis2 k)
      ⟨0, fun _ => 1⟩ ⟨stdBasis2 0, stdBasis2⟩ k =
      Real.logb 2 (1 + Complex.normSq (1 + α)) := by
  rw [privateRate_def, privateSINR_def, privateSignalPower_def, interfPrivatePower_def]
  have hvec : stdBasis2 k + α • stdBasis2 k = ((1 + α) • stdBasis2 k) := by
    rw [add_smul, one_smul]
  rw [hvec]
  have hself : ⟪(1 + α) • stdBasis2 k, stdBasis2 k⟫_ℂ = star (1 + α) := by
    rw [inner_smul_left, stdBasis2_inner]
    simp
  have herase : ∑ j ∈ Finset.univ.erase k,
      (1 : ℝ) * Complex.normSq ⟪(1 + α) • stdBasis2 k, stdBasis2 j⟫_ℂ = 0 := by
    have hzero : ∀ j ∈ Finset.univ.erase k, ⟪(1 + α) • stdBasis2 k, stdBasis2 j⟫_ℂ = 0 :=
      fun j hj => by
        simp [inner_smul_left, stdBasis2_inner, (Finset.ne_of_mem_erase hj).symm]
    exact Finset.sum_eq_zero fun j hj => by rw [hzero j hj, Complex.normSq_zero, mul_zero]
  change Real.logb 2 (1 + (1 : ℝ) * Complex.normSq ⟪(1 + α) • stdBasis2 k, stdBasis2 k⟫_ℂ /
    ((∑ j ∈ Finset.univ.erase k,
      (1 : ℝ) * Complex.normSq ⟪(1 + α) • stdBasis2 k, stdBasis2 j⟫_ℂ) + 1)) =
    Real.logb 2 (1 + Complex.normSq (1 + α))
  rw [hself, herase, Complex.star_def, Complex.normSq_conj]
  norm_num

/-- Non-vacuity witness on a non-degenerate `2`-subarray, `2`-user imperfect-CSI model
(`N = 2`, `K = 2`, `σ^2 = 1`, `P_t = 2`, `R_k^{th} = 1/2`, `u_k = 1`): strict sub-σ-algebra
`csi.estimateSubAlgebra < mΩ`, non-zero channel estimate, non-constant error, finite second
moments, `(P1)` feasibility under `condChannelLaw`, `a.e.` conditional-expectation feasibility,
and strictly positive `wesr = wasrFromCondExp`. -/
theorem exists_nondegenerate_imperfectCSIModel :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (csi : ImperfectCSIModel Ω 2 2)
      (condLaw : Fin 2 → Measure (EuclideanSpace ℂ (Fin 2)))
      (p : PowerAllocation 2) (F : RISPrecoder 2 2) (c : CommonRateAllocation 2),
      csi.estimateSubAlgebra < mΩ ∧
      (∀ k, ∃ ω, csi.channelEst k ω ≠ 0) ∧
      (∀ k c₀, ¬ ∀ᵐ ω ∂csi.measure, csi.channelErr k ω = c₀) ∧
      (∀ k, Integrable (fun ω => ‖csi.trueChannel k ω‖ ^ 2) csi.measure) ∧
      (∀ k, IsProbabilityMeasure (condLaw k)) ∧
      (p, F, c) ∈ p1FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) condLaw ∧
      (∀ k, ∀ᵐ ω ∂csi.measure, c.total ≤ avgCommonRate csi 1 p F k ω) ∧
      (∀ k, ∀ᵐ ω ∂csi.measure, (1 / 2 : ℝ) ≤ c.rate k + avgPrivateRate csi 1 p F k ω) ∧
      0 < wesr csi (1 : ℝ) (fun _ => (1 : ℝ)) p F c ∧
      wesr csi (1 : ℝ) (fun _ => (1 : ℝ)) p F c =
        wasrFromCondExp csi (1 : ℝ) (fun _ => (1 : ℝ)) p F c := by
  let e : ChannelEnsemble 2 2 := stdBasis2
  let errPos : ChannelEnsemble 2 2 := fun k => (1 / 2 : ℂ) • stdBasis2 k
  let errNeg : ChannelEnsemble 2 2 := fun k => (-1 / 2 : ℂ) • stdBasis2 k
  let estLaw : Measure (ChannelEnsemble 2 2) := Measure.dirac e
  let errLaw : Measure (ChannelEnsemble 2 2) :=
    (1 / 2 : ℝ≥0∞) • Measure.dirac errPos + (1 / 2 : ℝ≥0∞) • Measure.dirac errNeg
  have herr_prob : IsProbabilityMeasure errLaw := by
    refine ⟨?_⟩
    simp only [errLaw, add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    exact ENNReal.add_halves 1
  let csi := ImperfectCSIModel.ofProd 2 2 estLaw errLaw
  let condLaw := condChannelLaw errLaw e
  let p : PowerAllocation 2 := ⟨0, fun _ => 1⟩
  let F : RISPrecoder 2 2 := ⟨stdBasis2 0, stdBasis2⟩
  let c : CommonRateAllocation 2 := ⟨fun _ => 0⟩
  have hsub_lt : csi.estimateSubAlgebra <
      (inferInstance : MeasurableSpace (ChannelEnsemble 2 2 × ChannelEnsemble 2 2)) := by
    refine lt_of_le_of_ne csi.subAlgebra_le ?_
    intro heq
    let S : Set (ChannelEnsemble 2 2 × ChannelEnsemble 2 2) := {ω | ω.2 0 0 = (1 / 2 : ℂ)}
    have hS_amb : MeasurableSet S := by
      have hm : Measurable (fun ω : ChannelEnsemble 2 2 × ChannelEnsemble 2 2 => ω.2 0 0) :=
        (PiLp.continuous_apply 2 (fun _ => ℂ) 0).measurable.comp
          ((measurable_pi_apply 0).comp measurable_snd)
      exact hm (measurableSet_singleton (1 / 2 : ℂ))
    have hS_est : MeasurableSet[csi.estimateSubAlgebra] S := by
      rw [heq]
      exact hS_amb
    rcases hS_est with ⟨A, _, hA⟩
    have h1 : (e, errPos) ∈ S := by
      simp [S, errPos, stdBasis2_apply]
    have h2 : (e, errNeg) ∉ S := by
      simp [S, errNeg, stdBasis2_apply]
      norm_num
    have h1A : e ∈ A := by
      rw [← hA] at h1
      exact h1
    have h2A : (e, errNeg) ∈ Prod.fst ⁻¹' A := h1A
    rw [hA] at h2A
    exact h2 h2A
  have hest_nz : ∀ k, ∃ ω, csi.channelEst k ω ≠ 0 := fun k => by
    refine ⟨(e, errPos), fun h0 => ?_⟩
    have hval := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v k) h0
    change e k k = 0 at hval
    simp [e, stdBasis2_apply] at hval
  have herr_nc : ∀ k c₀, ¬ ∀ᵐ ω ∂csi.measure, csi.channelErr k ω = c₀ := by
    intro k c₀ hae
    have hpt1 : csi.measure {(e, errPos)} ≠ 0 := by
      have hset : ({(e, errPos)} : Set (ChannelEnsemble 2 2 × ChannelEnsemble 2 2)) =
          {e} ×ˢ {errPos} := Set.singleton_prod_singleton.symm
      change (estLaw.prod errLaw) {(e, errPos)} ≠ 0
      rw [hset, Measure.prod_prod]
      have he1 : estLaw {e} = 1 := by simp [estLaw]
      have herr1 : errLaw {errPos} ≥ 1 / 2 := by
        simp only [errLaw, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        simp
      have hpos : 0 < (estLaw {e}) * (errLaw {errPos}) := by
        rw [he1, one_mul]
        exact lt_of_lt_of_le (by norm_num) herr1
      exact hpos.ne'
    have hpt2 : csi.measure {(e, errNeg)} ≠ 0 := by
      have hset : ({(e, errNeg)} : Set (ChannelEnsemble 2 2 × ChannelEnsemble 2 2)) =
          {e} ×ˢ {errNeg} := Set.singleton_prod_singleton.symm
      change (estLaw.prod errLaw) {(e, errNeg)} ≠ 0
      rw [hset, Measure.prod_prod]
      have he1 : estLaw {e} = 1 := by simp [estLaw]
      have herr2 : errLaw {errNeg} ≥ 1 / 2 := by
        simp only [errLaw, add_apply, smul_apply, smul_eq_mul,
          Measure.dirac_apply' _ (measurableSet_singleton _)]
        exact le_add_of_nonneg_of_le bot_le (by simp)
      have hpos : 0 < (estLaw {e}) * (errLaw {errNeg}) := by
        rw [he1, one_mul]
        exact lt_of_lt_of_le (by norm_num) herr2
      exact hpos.ne'
    have hmem_ae : ∀ {ω}, csi.measure {ω} ≠ 0 → csi.channelErr k ω = c₀ := fun {ω} hnz => by
      by_contra hne
      have hsub : ({ω} : Set _) ⊆ {x | csi.channelErr k x ≠ c₀} := Set.singleton_subset_iff.mpr hne
      exact hnz (measure_mono_null hsub (ae_iff.mp hae))
    have hc1 : errPos k = c₀ := hmem_ae hpt1
    have hc2 : errNeg k = c₀ := hmem_ae hpt2
    have heq := congrArg (fun v : EuclideanSpace ℂ (Fin 2) => v k) (hc1.trans hc2.symm)
    fin_cases k <;> simp [errPos, errNeg, stdBasis2_apply] at heq <;> norm_num at heq
  have hest_mom : ∀ k, Integrable (fun h : ChannelEnsemble 2 2 => ‖h k‖ ^ 2) estLaw := fun k =>
    integrable_dirac (by simp)
  have hc_top : (1 / 2 : ℝ≥0∞) ≠ ⊤ := by simp
  have herr_mom : ∀ k, Integrable (fun x : ChannelEnsemble 2 2 => ‖x k‖ ^ 2) errLaw := fun k =>
    ((integrable_dirac (by simp)).smul_measure hc_top).add_measure
      ((integrable_dirac (by simp)).smul_measure hc_top)
  have hmom : ∀ k, Integrable (fun ω => ‖csi.trueChannel k ω‖ ^ 2) csi.measure :=
    integrable_trueChannel_sq_ofProd estLaw errLaw hest_mom herr_mom
  have hcond_prob : ∀ k, IsProbabilityMeasure (condLaw k) :=
    fun k => isProbabilityMeasure_condChannelLaw errLaw e k
  have hpriv_avg : ∀ k : Fin 2, condAvgPrivateRate (1 : ℝ) condLaw p F k =
      (1 / 2 : ℝ) * (Real.logb 2 (13 / 4) + Real.logb 2 (5 / 4)) := fun k => by
    rw [condAvgPrivateRate_condChannelLaw_eq]
    have hint1 : Integrable (fun x : ChannelEnsemble 2 2 => privateRate (1 : ℝ) (e k + x k) p F k)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac errPos) :=
      (integrable_dirac (by simp)).smul_measure hc_top
    have hint2 : Integrable (fun x : ChannelEnsemble 2 2 => privateRate (1 : ℝ) (e k + x k) p F k)
        ((1 / 2 : ℝ≥0∞) • Measure.dirac errNeg) :=
      (integrable_dirac (by simp)).smul_measure hc_top
    dsimp only [errLaw]
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    have hpos_rate : privateRate (1 : ℝ) (e k + errPos k) p F k = Real.logb 2 (13 / 4) := by
      have h1 := privateRate_scaledBasis k (1 / 2 : ℂ)
      have hns : Complex.normSq ((1 : ℂ) + 1 / 2) = 9 / 4 := by
        have hcast : (1 : ℂ) + 1 / 2 = ((3 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.normSq_ofReal]
        norm_num
      change privateRate (1 : ℝ) (stdBasis2 k + (1 / 2 : ℂ) • stdBasis2 k)
          ⟨0, fun _ => 1⟩ ⟨stdBasis2 0, stdBasis2⟩ k = Real.logb 2 (13 / 4)
      rw [h1, hns]
      norm_num
    have hneg_rate : privateRate (1 : ℝ) (e k + errNeg k) p F k = Real.logb 2 (5 / 4) := by
      have h1 := privateRate_scaledBasis k (-1 / 2 : ℂ)
      have hns : Complex.normSq ((1 : ℂ) + -1 / 2) = 1 / 4 := by
        have hcast : (1 : ℂ) + -1 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.normSq_ofReal]
        norm_num
      change privateRate (1 : ℝ) (stdBasis2 k + (-1 / 2 : ℂ) • stdBasis2 k)
          ⟨0, fun _ => 1⟩ ⟨stdBasis2 0, stdBasis2⟩ k = Real.logb 2 (5 / 4)
      rw [h1, hns]
      norm_num
    rw [hpos_rate, hneg_rate]
    ring
  have hlog_gt : (1 : ℝ) < (1 / 2 : ℝ) * (Real.logb 2 (13 / 4) + Real.logb 2 (5 / 4)) := by
    have h2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hmul : Real.logb 2 (13 / 4) + Real.logb 2 (5 / 4) = Real.logb 2 (65 / 16) := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]
      norm_num
    rw [hmul]
    have hlt : (2 : ℝ) < Real.logb 2 (65 / 16) := by
      have hlog4 : Real.logb 2 4 = 2 := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb, Real.log_pow,
          Nat.cast_ofNat, mul_div_cancel_right₀ _ h2pos.ne']
      nth_rw 1 [← hlog4]
      rw [Real.logb, Real.logb]
      exact div_lt_div_of_pos_right
        (Real.log_lt_log (by norm_num : (0 : ℝ) < 4) (by norm_num : (4 : ℝ) < 65 / 16)) h2pos
    linarith
  have hp_feas : p.IsFeasible 2 := ⟨le_rfl, fun _ => zero_le_one, by simp [p]⟩
  have hF_unit : F.IsUnitModulus := ⟨fun n => by fin_cases n <;> simp [F, stdBasis2_apply],
    fun k n => by fin_cases k <;> fin_cases n <;> simp [F, stdBasis2_apply]⟩
  have hc_nonneg : c.IsNonneg := fun _ => le_rfl
  have hp1_feas : (p, F, c) ∈ p1FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ)) condLaw := by
    rw [mem_p1FeasibleSet_iff, isP1Feasible_iff]
    refine ⟨fun k => ?_, fun k => ?_, hc_nonneg, hp_feas, hF_unit⟩
    · rw [CommonRateAllocation.total_def]
      simp only [c, Finset.sum_const_zero, condAvgCommonRate_def]
      exact integral_nonneg fun h_k => commonRate_nonneg zero_le_one h_k le_rfl
        (fun _ => zero_le_one) F
    · simp only [c, hpriv_avg]
      linarith
  have hae_feas : (∀ k, ∀ᵐ ω ∂csi.measure, c.total ≤ avgCommonRate csi 1 p F k ω) ∧
      (∀ k, ∀ᵐ ω ∂csi.measure, (1 / 2 : ℝ) ≤ c.rate k + avgPrivateRate csi 1 p F k ω) := by
    have hae_est : ∀ᵐ hHat ∂estLaw,
        (p, F, c) ∈ p1FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ))
          (condChannelLaw errLaw hHat) := by
      rw [ae_dirac_iff]
      · exact hp1_feas
      · have hset : {hHat : ChannelEnsemble 2 2 |
            (p, F, c) ∈ p1FeasibleSet (1 : ℝ) (2 : ℝ) (fun _ => (1 / 2 : ℝ))
              (condChannelLaw errLaw hHat)} =
            (⋂ k : Fin 2, {hHat | c.total ≤
              condAvgCommonRate (1 : ℝ) (condChannelLaw errLaw hHat) p F k}) ∩
            (⋂ k : Fin 2, {hHat | (1 / 2 : ℝ) ≤ c.rate k +
              condAvgPrivateRate (1 : ℝ) (condChannelLaw errLaw hHat) p F k}) := by
          ext hHat
          simp only [mem_p1FeasibleSet_iff, isP1Feasible_iff, Set.mem_inter_iff,
            Set.mem_iInter, Set.mem_ofPred_eq]
          exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hc_nonneg, hp_feas, hF_unit⟩⟩
        rw [hset]
        exact (MeasurableSet.iInter fun k =>
            measurableSet_le measurable_const
              (measurable_condAvgCommonRate (1 : ℝ) errLaw p F k)).inter
          (MeasurableSet.iInter fun k =>
            measurableSet_le measurable_const
              (measurable_const.add (measurable_condAvgPrivateRate (1 : ℝ) errLaw p F k)))
    have hae_all := (isP1Feasible_condChannelLaw_iff_avgRate_ae zero_lt_one
      (fun _ => (1 / 2 : ℝ)) estLaw errLaw hest_mom herr_mom p F c).mp hae_est
    refine ⟨fun k => ?_, fun k => ?_⟩
    · filter_upwards [hae_all] with ω hω
      exact hω.1 k
    · filter_upwards [hae_all] with ω hω
      exact hω.2.1 k
  have hwesr_eq_wasr : wesr csi (1 : ℝ) (fun _ => (1 : ℝ)) p F c =
      wasr (1 : ℝ) (fun _ => (1 : ℝ)) condLaw p F c := by
    rw [wesr_ofProd_eq_integral_wasr zero_lt_one (fun _ => (1 : ℝ)) estLaw errLaw hest_mom
      herr_mom hp_feas hF_unit hc_nonneg fun hHat k => by
        rw [CommonRateAllocation.total_def]
        simp only [c, Finset.sum_const_zero, condAvgCommonRate_def]
        exact integral_nonneg fun h_k => commonRate_nonneg zero_le_one h_k le_rfl
          (fun _ => zero_le_one) F]
    simp only [estLaw, integral_dirac, condLaw]
  have hwesr_pos : 0 < wesr csi (1 : ℝ) (fun _ => (1 : ℝ)) p F c := by
    rw [hwesr_eq_wasr, wasr_def]
    simp only [c, hpriv_avg, one_mul, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith
  exact ⟨ChannelEnsemble 2 2 × ChannelEnsemble 2 2, inferInstance, csi, condLaw, p, F, c,
    hsub_lt, hest_nz, herr_nc, hmom, hcond_prob, hp1_feas, hae_feas.1, hae_feas.2, hwesr_pos,
    wesr_eq_wasrFromCondExp csi zero_lt_one (fun _ => (1 : ℝ)) hp_feas hF_unit c hmom⟩

end

end Papers.arxiv_2307_12307
