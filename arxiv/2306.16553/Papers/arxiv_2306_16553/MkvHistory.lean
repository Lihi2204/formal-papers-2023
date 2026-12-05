module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Delia Coculescu, Médéric Motte, Huyên Pham,
   "Opinion dynamics in communities with major influencers and implicit social influence via
   mean-field approximation", arXiv:2306.16553, https://arxiv.org/abs/2306.16553. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.16553/README.md.
-/

public import Papers.arxiv_2306_16553.CanonicalModel

import Mathlib.Probability.Independence.Integration

/-!
# McKean--Vlasov Deterministic History Representation

This module formalizes conditional expectations against the finite-partition influencer
filtration, the deterministic recursive history maps $f_t$ and $p^{\mathrm{det}}_t$ from Appendix
A.1 (`\eqref{eq-H}`--`\eqref{eq-fn}`), and agent-invariance of the conditional community opinion
proportions (`\eqref{tildeMKV}`) in `arXiv:2306.16553v1` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2306.16553».condExp_influencerFiltration_ae_eq`: conditional expectation against
  the finite-partition $\sigma$-algebra `influencerFiltration X0 t` for bounded functions of an
  `X0`-independent variable and the influencer prefix.
* `Papers.«arxiv-2306.16553».mkvDetOpinion`,
  `Papers.«arxiv-2306.16553».mkvDetPublicOpinion`: deterministic recursive maps $f_t$ and
  $p^{\mathrm{det}}_t$ from Appendix A.1 (`\eqref{eq-fn}`).
* `Papers.«arxiv-2306.16553».hasLaw_agent_clocks_prefix`: joint product law and `X0`-independence
  of `(χ n, (B s n)_{s < t})`.
* `Papers.«arxiv-2306.16553».mkvOpinion_ae_eq_mkvDetOpinion`,
  `Papers.«arxiv-2306.16553».mkvPublicOpinion_ae_eq_mkvDetPublicOpinion`,
  `Papers.«arxiv-2306.16553».condExp_mkvOpinion_agent_ae_eq`,
  `Papers.«arxiv-2306.16553».mkvPublicOpinion_zero_ae_eq`: almost sure agreement between
  `mkvOpinion` / `mkvPublicOpinion` and their deterministic history representations,
  agent-invariance across `n : Fin N`, and initial community expectations.

## Source correspondence

* Subsection 2.3 (`\eqref{tildeMKV}`, lines 658--684): agent-independence of
  $\mathbb{E}[\tilde{X}_n(t)\mathbf{1}_{\kappa_n = k} \mid \mathcal{F}^0_t]$.
* Appendix A.1 (`\label{proof:theo-loc}`, `\eqref{eq-H}`--`\eqref{eq-fn}`, lines 1854--1888):
  recursive history representation $\tilde{X}_n(t) = f_t(H_n(t - 1))$ a.s.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_16553

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology

private lemma fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> simp

/-! ### Finite-partition conditional expectation on `influencerFiltration` -/

section InfluencerCondExp

/-- Conditional expectation with respect to `influencerFiltration X0 t` of a bounded measurable
function `g (U ω) (fun s : Fin (t + 1) ↦ X0 s.1 ω)` where `U` is independent of the influencer
trajectory `X0`. -/
theorem condExp_influencerFiltration_ae_eq {Ω α : Type*} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace α] {M₀ : ℕ} {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → α} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    (hU : Measurable U) (hX0 : ∀ s, Measurable (X0 s))
    (hindep : IndepFun U (fun ω s ↦ X0 s ω) P) (t : ℕ)
    (g : α → (Fin (t + 1) → Fin M₀ → Fin 2) → ℝ)
    (hg : Measurable (Function.uncurry g))
    {C : ℝ} (hbdd : ∀ a w, |g a w| ≤ C) :
    P[fun ω ↦ g (U ω) (fun s : Fin (t + 1) ↦ X0 s.1 ω) | influencerFiltration X0 t] =ᵐ[P]
      fun ω ↦ ∫ ω', g (U ω') (fun s : Fin (t + 1) ↦ X0 s.1 ω) ∂P := by
  classical
  let W : Ω → Fin (t + 1) → Fin M₀ → Fin 2 := fun ω s ↦ X0 s.1 ω
  have hW_m : Measurable W := measurable_pi_iff.mpr fun s ↦ hX0 s.1
  have hUW : IndepFun U W P :=
    hindep.comp measurable_id
      (measurable_pi_iff.mpr fun s : Fin (t + 1) ↦ measurable_pi_apply s.1)
  have hm : influencerFiltration X0 t ≤ mΩ := influencerFiltration_le hX0 t
  let h : (Fin (t + 1) → Fin M₀ → Fin 2) → ℝ := fun w ↦ ∫ ω', g (U ω') w ∂P
  have hh_m : Measurable h := .of_discrete
  have h_filt_m : Measurable[influencerFiltration X0 t] (fun ω ↦ h (W ω)) :=
    hh_m.comp (Measurable.of_comap_le le_rfl)
  have hg_int_w (w : Fin (t + 1) → Fin M₀ → Fin 2) : Integrable (fun ω ↦ g (U ω) w) P := by
    refine Integrable.of_bound ((hg.comp (hU.prodMk measurable_const)).aestronglyMeasurable)
      (max C 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact (hbdd (U ω) w).trans (le_max_left C 0)
  have hZ_int : Integrable (fun ω ↦ g (U ω) (W ω)) P := by
    refine Integrable.of_bound ((hg.comp (hU.prodMk hW_m)).aestronglyMeasurable)
      (max C 0) (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; exact (hbdd (U ω) (W ω)).trans (le_max_left C 0)
  have hhW_int : Integrable (fun ω ↦ h (W ω)) P := by
    refine Integrable.of_bound ((hh_m.comp hW_m).aestronglyMeasurable) (max C 0)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    calc
      |∫ ω', g (U ω') (W ω) ∂P| ≤ ∫ ω', |g (U ω') (W ω)| ∂P := abs_integral_le_integral_abs
      _ ≤ ∫ _ω', max C 0 ∂P := integral_mono (hg_int_w (W ω)).abs (integrable_const _)
          fun ω' ↦ (hbdd (U ω') (W ω)).trans (le_max_left C 0)
      _ = max C 0 := by simp
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hZ_int
    (fun s _ _ ↦ hhW_int.integrableOn) (fun s hs _ ↦ ?_)
    h_filt_m.aestronglyMeasurable
  rcases hs with ⟨B, _, rfl⟩
  have hpart (F : Ω → ℝ) (hF : Integrable F P) :
      ∫ ω in W ⁻¹' B, F ω ∂P =
        ∑ w ∈ Finset.univ.filter (fun w ↦ w ∈ B), ∫ ω in W ⁻¹' {w}, F ω ∂P := by
    rw [← integral_indicator (hW_m (.of_discrete))]
    have hsum_ind : (W ⁻¹' B).indicator F =
        fun ω ↦ ∑ w ∈ Finset.univ.filter (fun w ↦ w ∈ B), (W ⁻¹' {w}).indicator F ω := by
      ext ω
      by_cases hB : W ω ∈ B
      · have hpre : ω ∈ W ⁻¹' B := hB
        rw [Set.indicator_of_mem hpre, Finset.sum_eq_single (W ω)]
        · exact (Set.indicator_of_mem (show ω ∈ W ⁻¹' {W ω} from rfl) F).symm
        · intro w _ hw
          exact Set.indicator_of_notMem
            (fun (hmem : ω ∈ W ⁻¹' {w}) ↦ hw (Set.mem_singleton_iff.mp hmem).symm) F
        · intro habs
          exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩) habs
      · have hpre : ω ∉ W ⁻¹' B := hB
        rw [Set.indicator_of_notMem hpre, Finset.sum_eq_zero]
        intro w hw
        exact Set.indicator_of_notMem (fun (hmem : ω ∈ W ⁻¹' {w}) ↦
          hB ((Set.mem_singleton_iff.mp hmem).symm ▸ (Finset.mem_filter.mp hw).2)) F
    rw [hsum_ind, integral_finsetSum _ fun w _ ↦ hF.indicator (hW_m (measurableSet_singleton w))]
    exact Finset.sum_congr rfl fun w _ ↦ integral_indicator (hW_m (measurableSet_singleton w))
  rw [hpart _ hhW_int, hpart _ hZ_int]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hw_m : MeasurableSet (W ⁻¹' {w}) := hW_m (measurableSet_singleton w)
  have hleft : ∫ ω in W ⁻¹' {w}, h (W ω) ∂P = h w * P.real (W ⁻¹' {w}) := by
    have hcongr : Set.EqOn (fun ω ↦ h (W ω)) (fun _ ↦ h w) (W ⁻¹' {w}) := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]
    rw [setIntegral_congr_fun hw_m hcongr, setIntegral_const, smul_eq_mul, mul_comm]
  have hright : ∫ ω in W ⁻¹' {w}, g (U ω) (W ω) ∂P = h w * P.real (W ⁻¹' {w}) := by
    have hcongr : Set.EqOn (fun ω ↦ g (U ω) (W ω)) (fun ω ↦ g (U ω) w) (W ⁻¹' {w}) :=
      fun ω hω ↦ by simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω; simp [hω]
    rw [setIntegral_congr_fun hw_m hcongr, ← integral_indicator hw_m]
    have hrew : (W ⁻¹' {w}).indicator (fun ω ↦ g (U ω) w) =
        fun ω ↦ (g (U ω) w) * ((({w} : Set _).indicator (fun _ ↦ (1 : ℝ))) (W ω)) := by
      ext ω; by_cases hω : W ω = w <;> simp [Set.indicator, hω]
    rw [hrew]
    have hgU_m : Measurable (fun a : α ↦ g a w) :=
      hg.comp (measurable_id.prodMk (measurable_const (a := w)))
    have hiW_m : Measurable (({w} : Set (Fin (t + 1) → Fin M₀ → Fin 2)).indicator
        (fun _ ↦ (1 : ℝ))) := measurable_const.indicator (measurableSet_singleton w)
    have hind_mul := (hUW.comp hgU_m hiW_m).integral_mul_eq_mul_integral
      (hgU_m.comp hU).aestronglyMeasurable (hiW_m.comp hW_m).aestronglyMeasurable
    have hind_val : ∫ ω, (({w} : Set (Fin (t + 1) → Fin M₀ → Fin 2)).indicator
        (fun _ ↦ (1 : ℝ))) (W ω) ∂P = P.real (W ⁻¹' {w}) := by
      have hpre_ind : (fun ω ↦ (({w} : Set (Fin (t + 1) → Fin M₀ → Fin 2)).indicator
          (fun _ ↦ (1 : ℝ))) (W ω)) = (W ⁻¹' {w}).indicator (fun _ ↦ (1 : ℝ)) := rfl
      rw [hpre_ind, integral_indicator_const _ hw_m, smul_eq_mul, mul_one]
    rw [← hind_val]
    simpa [Function.comp_def, h] using hind_mul
  rw [hleft, hright]

end InfluencerCondExp

/-! ### Appendix A.1 history representation and agent invariance -/

section MkvRepresentation

/-- Deterministic recursive history representation $f_t$ (coupled with deterministic community
opinion functional $p^{\mathrm{det}}_t$) from Appendix A.1 (`\eqref{eq-fn}`). Given single-agent
law `μ_χ` and clock rate `h`, `mkvDetPair c μ_χ h t` returns `(f_t, p^{\mathrm{det}}_t)`. -/
def mkvDetPair {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval) :
    (t : ℕ) → (AgentFeatures K M₀ × (Fin t → Fin 2 × (Fin M₀ → Fin 2)) → Fin 2) ×
      ((Fin t → Fin M₀ → Fin 2) → Fin K → ℝ)
  | 0 =>
      (fun q ↦ q.1.initOpinion,
       fun _ k ↦ μ_χ.real {f | f.initOpinion = 1 ∧ f.community = k})
  | t + 1 =>
      let prev := mkvDetPair c μ_χ h t
      let f_prev := prev.1
      let p_prev := prev.2
      let f_next : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2 × (Fin M₀ → Fin 2)) → Fin 2 :=
        fun ⟨feat, hist⟩ ↦
          let last := hist (Fin.last t)
          let initHist : Fin t → Fin 2 × (Fin M₀ → Fin 2) := fun s ↦ hist s.castSucc
          let initX0 : Fin t → Fin M₀ → Fin 2 := fun s ↦ (hist s.castSucc).2
          if last.1 = 1 then
            if opinionScore c feat (p_prev initX0) last.2 > feat.threshold then 1 else 0
          else
            f_prev (feat, initHist)
      let p_next : (Fin (t + 1) → Fin M₀ → Fin 2) → Fin K → ℝ :=
        fun w k ↦
          (μ_χ.prod (Measure.pi fun _ : Fin (t + 1) ↦ bernoulliMeasure (1 : Fin 2) 0 h)).real
            { fb | f_next (fb.1, fun s ↦ (fb.2 s, w s)) = 1 ∧ fb.1.community = k }
      (f_next, p_next)

/-- Deterministic individual history map
$f_t : \mathcal{X} \times (\{0, 1\} \times \{0, 1\}^{M_0})^t \to \{0, 1\}$ from `\eqref{eq-fn}`. -/
def mkvDetOpinion {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval) (t : ℕ) :
    AgentFeatures K M₀ × (Fin t → Fin 2 × (Fin M₀ → Fin 2)) → Fin 2 :=
  (mkvDetPair c μ_χ h t).1

/-- Deterministic functional $p^{\mathrm{det}}_t : (\{0, 1\}^{M_0})^t \to \mathbb{R}^K$ giving the
McKean--Vlasov public opinion along any influencer prefix `w : Fin t → Fin M₀ → Fin 2`. -/
def mkvDetPublicOpinion {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval) (t : ℕ) :
    (Fin t → Fin M₀ → Fin 2) → Fin K → ℝ :=
  (mkvDetPair c μ_χ h t).2

@[simp, grind =] lemma mkvDetOpinion_zero {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval)
    (q : AgentFeatures K M₀ × (Fin 0 → Fin 2 × (Fin M₀ → Fin 2))) :
    mkvDetOpinion c μ_χ h 0 q = q.1.initOpinion := rfl

lemma mkvDetPublicOpinion_zero {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval)
    (w : Fin 0 → Fin M₀ → Fin 2) (k : Fin K) :
    mkvDetPublicOpinion c μ_χ h 0 w k =
      μ_χ.real {f | f.initOpinion = 1 ∧ f.community = k} := rfl

lemma mkvDetOpinion_succ {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval) (t : ℕ)
    (feat : AgentFeatures K M₀) (hist : Fin (t + 1) → Fin 2 × (Fin M₀ → Fin 2)) :
    mkvDetOpinion c μ_χ h (t + 1) (feat, hist) =
      if (hist (Fin.last t)).1 = 1 then
        if opinionScore c feat
            (mkvDetPublicOpinion c μ_χ h t (fun s ↦ (hist s.castSucc).2))
            (hist (Fin.last t)).2 > feat.threshold
        then 1 else 0
      else mkvDetOpinion c μ_χ h t (feat, fun s ↦ hist s.castSucc) := rfl

lemma mkvDetPublicOpinion_succ {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval) (t : ℕ)
    (w : Fin (t + 1) → Fin M₀ → Fin 2) (k : Fin K) :
    mkvDetPublicOpinion c μ_χ h (t + 1) w k =
      (μ_χ.prod (Measure.pi fun _ : Fin (t + 1) ↦ bernoulliMeasure (1 : Fin 2) 0 h)).real
        { fb | mkvDetOpinion c μ_χ h (t + 1) (fb.1, fun s ↦ (fb.2 s, w s)) = 1 ∧
          fb.1.community = k } := rfl

@[fun_prop] theorem measurable_mkvDetOpinion {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h : unitInterval) (t : ℕ) :
    Measurable (mkvDetOpinion c μ_χ h t) := by
  induction t with
  | zero => exact AgentFeatures.measurable_initOpinion.comp measurable_fst
  | succ t ih =>
      have hlast : Measurable fun q : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2 × (Fin M₀ → Fin 2))
          ↦ q.2 (Fin.last t) := (measurable_pi_apply (Fin.last t)).comp measurable_snd
      have hinit : Measurable fun q : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2 × (Fin M₀ → Fin 2))
          ↦ (q.1, fun s : Fin t ↦ q.2 s.castSucc) :=
        measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
          (measurable_pi_apply s.castSucc).comp measurable_snd)
      have hp : Measurable fun q : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2 × (Fin M₀ → Fin 2))
          ↦ mkvDetPublicOpinion c μ_χ h t (fun s ↦ (q.2 s.castSucc).2) :=
        (Measurable.of_discrete (f := mkvDetPublicOpinion c μ_χ h t)).comp
          (measurable_pi_iff.mpr fun s ↦
            measurable_snd.comp ((measurable_pi_apply s.castSucc).comp measurable_snd))
      have hupd : Measurable fun q : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2 × (Fin M₀ → Fin 2))
          ↦ if opinionScore c q.1 (mkvDetPublicOpinion c μ_χ h t (fun s ↦ (q.2 s.castSucc).2))
              (q.2 (Fin.last t)).2 > q.1.threshold then (1 : Fin 2) else 0 :=
        measurable_const.ite (measurableSet_lt
          (AgentFeatures.measurable_threshold.comp measurable_fst)
          (measurable_opinionScore c measurable_fst hp (measurable_snd.comp hlast)))
          measurable_const
      have hfun : mkvDetOpinion c μ_χ h (t + 1) = fun q ↦
          if (q.2 (Fin.last t)).1 = 1 then
            if opinionScore c q.1 (mkvDetPublicOpinion c μ_χ h t (fun s ↦ (q.2 s.castSucc).2))
                (q.2 (Fin.last t)).2 > q.1.threshold then (1 : Fin 2) else 0
          else mkvDetOpinion c μ_χ h t (q.1, fun s ↦ q.2 s.castSucc) := by
        ext ⟨feat, hist⟩; rfl
      rw [hfun]
      exact hupd.ite (measurableSet_eq_fun (measurable_fst.comp hlast) measurable_const)
        (ih.comp hinit)

/-- `mkvDetPublicOpinion` always takes values in `communitySimplex K`. -/
theorem mkvDetPublicOpinion_mem_communitySimplex {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) [IsProbabilityMeasure μ_χ]
    (h : unitInterval) (t : ℕ) (w : Fin t → Fin M₀ → Fin 2) :
    mkvDetPublicOpinion c μ_χ h t w ∈ communitySimplex K := by
  cases t with
  | zero =>
      refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K))
          (fun k ↦ {f : AgentFeatures K M₀ | f.initOpinion = 1 ∧ f.community = k}) := by
        intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
        rintro f ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      have hm (k : Fin K) :
          MeasurableSet {f : AgentFeatures K M₀ | f.initOpinion = 1 ∧ f.community = k} :=
        (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
          (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
      simp only [mkvDetPublicOpinion_zero]
      rw [← measureReal_biUnion_finset hdisj fun k _ ↦ hm k]
      exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le
  | succ t =>
      refine ⟨fun _ ↦ measureReal_nonneg, ?_⟩
      have hm_f (k : Fin K) : MeasurableSet
          {fb : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) |
            mkvDetOpinion c μ_χ h (t + 1) (fb.1, fun s ↦ (fb.2 s, w s)) = 1 ∧
              fb.1.community = k} := by
        have hcomp : Measurable fun fb : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) ↦
            mkvDetOpinion c μ_χ h (t + 1) (fb.1, fun s ↦ (fb.2 s, w s)) :=
          (measurable_mkvDetOpinion c μ_χ h (t + 1)).comp (measurable_fst.prodMk
            (measurable_pi_iff.mpr fun s ↦
              ((measurable_pi_apply s).comp measurable_snd).prodMk measurable_const))
        exact (measurableSet_eq_fun hcomp measurable_const).inter
          (measurableSet_eq_fun (AgentFeatures.measurable_community.comp measurable_fst)
            measurable_const)
      have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin K)) (fun k ↦
          {fb : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) |
            mkvDetOpinion c μ_χ h (t + 1) (fb.1, fun s ↦ (fb.2 s, w s)) = 1 ∧
              fb.1.community = k}) := by
        intro k₁ _ k₂ _ hne; change Disjoint _ _; rw [Set.disjoint_left]
        rintro fb ⟨_, h1⟩ ⟨_, h2⟩; exact hne (h1.symm.trans h2)
      simp only [mkvDetPublicOpinion_succ]
      rw [← measureReal_biUnion_finset hdisj fun k _ ↦ hm_f k]
      exact (measureReal_mono (Set.subset_univ _)).trans probReal_univ.le

/-- The activation rate `h ∈ (0, 1]` packaged in `unitInterval`. -/
def IsAsyncBernoulliClocks.rateUnitInterval {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) : unitInterval :=
  ⟨h, (Set.mem_Ioc.mp ((isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks).1).1.le,
    (Set.mem_Ioc.mp ((isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks).1).2⟩

@[simp]
lemma IsAsyncBernoulliClocks.coe_rateUnitInterval {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} {h : ℝ} {χ : Fin N → Ω → AgentFeatures K M₀}
    {X0 : ℕ → Ω → Fin M₀ → Fin 2} {B : ℕ → Fin N → Ω → Fin 2}
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) :
    (hclocks.rateUnitInterval : ℝ) = h := rfl

private lemma hasLaw_clock_bernoulli {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2} (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (t : ℕ) (n : Fin N) :
    HasLaw (B t n) (bernoulliMeasure (1 : Fin 2) 0 hclocks.rateUnitInterval) P := by
  obtain ⟨hh, hBm, _, hBp, _⟩ := (isAsyncBernoulliClocks_def P h χ X0 B).mp hclocks
  obtain ⟨hh0, hh1⟩ := Set.mem_Ioc.mp hh
  let h_ui : unitInterval := hclocks.rateUnitInterval
  refine ⟨(hBm t n).aemeasurable, Measure.ext_of_singleton fun b ↦ ?_⟩
  rw [Measure.map_apply (hBm t n) (measurableSet_singleton b)]
  have hp1 : P {ω | B t n ω = 1} = ENNReal.ofReal h := by
    rw [← hBp t n, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]
  rcases fin2_eq_zero_or_one b with rfl | rfl
  · have hm1 : MeasurableSet {ω | B t n ω = 1} :=
      measurableSet_eq_fun (hBm t n) measurable_const
    have hcompl : (B t n ⁻¹' {(0 : Fin 2)}) = {ω | B t n ω = 1}ᶜ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff,
        Set.mem_ofPred_eq]
      rcases fin2_eq_zero_or_one (B t n ω) with hb | hb <;> simp [hb]
    rw [hcompl, prob_compl_eq_one_sub hm1, hp1]
    have hber0 : bernoulliMeasure (1 : Fin 2) 0 h_ui {0} = ENNReal.ofReal (1 - h) := by
      classical
      rw [ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hh1),
        bernoulliMeasure_apply h_ui (measurableSet_singleton 0)]
      simp only [Set.mem_singleton_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      rfl
    rw [hber0, ENNReal.ofReal_sub _ hh0.le, ENNReal.ofReal_one]
  · classical
    rw [show B t n ⁻¹' {(1 : Fin 2)} = {ω | B t n ω = 1} from rfl, hp1,
      ENNReal.ofReal_eq_coe_nnreal hh0.le,
      bernoulliMeasure_apply h_ui (measurableSet_singleton 1)]
    simp only [Set.mem_singleton_iff, ↓reduceIte, Fin.zero_eq_one_iff, OfNat.ofNat_ne_one]
    rfl

/-- Joint product law and `X0`-independence of `(χ n, (B s n)_{s < t})` for a single agent `n`. -/
theorem hasLaw_agent_clocks_prefix {Ω : Type*} [MeasurableSpace Ω] {N K M₀ : ℕ}
    [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P] {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (n : Fin N) (t : ℕ) :
    let h_ui : unitInterval := hclocks.rateUnitInterval
    HasLaw (fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω))
      ((P.map (χ 0)).prod (Measure.pi fun _ : Fin t ↦ bernoulliMeasure (1 : Fin 2) 0 h_ui)) P ∧
    IndepFun (fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω)) (fun ω s ↦ X0 s ω) P := by
  intro h_ui
  have hBm_fin : Measurable fun ω (s : Fin t) ↦ B s.1 n ω :=
    measurable_pi_iff.mpr fun s : Fin t ↦ hclocks.2.1 s.1 n
  have h_inj : Function.Injective (fun s : Fin t ↦ (s.1, n)) :=
    fun s₁ s₂ hs ↦ Fin.ext (congrArg Prod.fst hs)
  have hB_fin_indep : iIndepFun (fun s : Fin t ↦ B s.1 n) P :=
    hclocks.2.2.1.precomp h_inj
  have hB_tuple_law : HasLaw (fun ω (s : Fin t) ↦ B s.1 n ω)
      (Measure.pi fun _ : Fin t ↦ bernoulliMeasure (1 : Fin 2) 0 h_ui) P := by
    refine ⟨hBm_fin.aemeasurable, ?_⟩
    rw [(iIndepFun_iff_map_fun_eq_pi_map
      fun s : Fin t ↦ (hclocks.2.1 s.1 n).aemeasurable).mp hB_fin_indep]
    congr 1; funext s; exact (hasLaw_clock_bernoulli hclocks s.1 n).map_eq
  have hχn_law : HasLaw (χ n) (P.map (χ 0)) P :=
    ⟨(hiid.1 n).aemeasurable, (hiid.2.2.2.1 n 0).map_eq⟩
  have hind_B_χn : IndepFun (χ n) (fun ω (s : Fin t) ↦ B s.1 n ω) P :=
    hclocks.2.2.2.2.symm.comp
      ((measurable_pi_apply n).comp measurable_fst)
      (measurable_pi_iff.mpr fun s : Fin t ↦ measurable_pi_apply (s.1, n))
  have hpair_law : HasLaw (fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω))
      ((P.map (χ 0)).prod (Measure.pi fun _ : Fin t ↦ bernoulliMeasure (1 : Fin 2) 0 h_ui)) P := by
    refine ⟨((hiid.1 n).prodMk hBm_fin).aemeasurable, ?_⟩
    rw [hind_B_χn.map_prod_eq_prod_map_map (hiid.1 n).aemeasurable hBm_fin.aemeasurable,
      hχn_law.map_eq, hB_tuple_law.map_eq]
  have hmχ : Measurable fun ω i ↦ χ i ω := measurable_pi_iff.mpr hiid.1
  have hmX0 : Measurable fun ω s ↦ X0 s ω := measurable_pi_iff.mpr hiid.2.1
  have hmB : Measurable fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω :=
    measurable_pi_iff.mpr fun p ↦ hclocks.2.1 p.1 p.2
  have hjoint_map :
      P.map (fun ω ↦ (fun p : ℕ × Fin N ↦ B p.1 p.2 ω, (fun i ↦ χ i ω, fun s ↦ X0 s ω))) =
        (P.map fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω).prod
          ((P.map fun ω i ↦ χ i ω).prod (P.map fun ω s ↦ X0 s ω)) := by
    rw [hclocks.2.2.2.2.map_prod_eq_prod_map_map hmB.aemeasurable (hmχ.prodMk hmX0).aemeasurable,
      hiid.2.2.2.2.map_prod_eq_prod_map_map hmχ.aemeasurable hmX0.aemeasurable]
  let φ₁ : ((ℕ × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2))) →
      AgentFeatures K M₀ × (Fin t → Fin 2) :=
    fun q ↦ (q.2.1 n, fun s ↦ q.1 (s.1, n))
  let φ₂ : ((ℕ × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2))) →
      (ℕ → Fin M₀ → Fin 2) := fun q ↦ q.2.2
  have hφ₁ : Measurable φ₁ :=
    ((measurable_pi_apply n).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply (s.1, n)).comp measurable_fst)
  have hφ₂ : Measurable φ₂ := measurable_snd.comp measurable_snd
  let Ψ : Ω → (ℕ × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2)) :=
    fun ω ↦ (fun p : ℕ × Fin N ↦ B p.1 p.2 ω, (fun i ↦ χ i ω, fun s ↦ X0 s ω))
  let ν := (P.map fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω).prod
    ((P.map fun ω i ↦ χ i ω).prod (P.map fun ω s ↦ X0 s ω))
  have hmp : MeasurePreserving Ψ P ν := ⟨hmB.prodMk (hmχ.prodMk hmX0), hjoint_map⟩
  let e : ((ℕ × Fin N → Fin 2) × (Fin N → AgentFeatures K M₀)) × (ℕ → Fin M₀ → Fin 2) ≃ᵐ
      (ℕ × Fin N → Fin 2) × ((Fin N → AgentFeatures K M₀) × (ℕ → Fin M₀ → Fin 2)) :=
    MeasurableEquiv.prodAssoc
  have hmp_e : MeasurePreserving e
      (((P.map fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω).prod (P.map fun ω i ↦ χ i ω)).prod
        (P.map fun ω s ↦ X0 s ω)) ν :=
    measurePreserving_prodAssoc _ _ _
  have hind_ν : IndepFun φ₁ φ₂ ν := by
    have hind_assoc : IndepFun (φ₁ ∘ e) (φ₂ ∘ e)
        (((P.map fun ω (p : ℕ × Fin N) ↦ B p.1 p.2 ω).prod (P.map fun ω i ↦ χ i ω)).prod
          (P.map fun ω s ↦ X0 s ω)) := by
      have h1 : φ₁ ∘ e = (fun ab : (ℕ × Fin N → Fin 2) × (Fin N → AgentFeatures K M₀) ↦
          (ab.2 n, fun s : Fin t ↦ ab.1 (s.1, n))) ∘ Prod.fst := rfl
      have h2 : φ₂ ∘ e = Prod.snd := rfl
      rw [h1, h2]
      exact (indepFun_prod measurable_id measurable_id).comp
        (((measurable_pi_apply n).comp measurable_snd).prodMk
          (measurable_pi_iff.mpr fun s ↦ (measurable_pi_apply (s.1, n)).comp measurable_fst))
        measurable_id
    rw [indepFun_iff_map_prod_eq_prod_map_map hφ₁.aemeasurable hφ₂.aemeasurable]
    have hpush := hind_assoc.map_prod_eq_prod_map_map (hφ₁.comp e.measurable).aemeasurable
      (hφ₂.comp e.measurable).aemeasurable
    rw [← hmp_e.map_eq, Measure.map_map (hφ₁.prodMk hφ₂) e.measurable,
      Measure.map_map hφ₁ e.measurable, Measure.map_map hφ₂ e.measurable]
    exact hpush
  have hpair_m : Measurable fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω) :=
    (hiid.1 n).prodMk hBm_fin
  have hind_P : IndepFun (fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω)) (fun ω s ↦ X0 s ω) P := by
    refine (indepFun_iff_map_prod_eq_prod_map_map hpair_m.aemeasurable hmX0.aemeasurable).mpr ?_
    have hc12 : (fun ω ↦ ((χ n ω, fun s : Fin t ↦ B s.1 n ω), fun s ↦ X0 s ω)) =
        (fun q ↦ (φ₁ q, φ₂ q)) ∘ Ψ := rfl
    have hc1 : (fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω)) = φ₁ ∘ Ψ := rfl
    have hc2 : (fun ω s ↦ X0 s ω) = φ₂ ∘ Ψ := rfl
    rw [hc12, hc1, hc2, ← Measure.map_map (hφ₁.prodMk hφ₂) hmp.measurable,
      ← Measure.map_map hφ₁ hmp.measurable, ← Measure.map_map hφ₂ hmp.measurable, hmp.map_eq]
    exact hind_ν.map_prod_eq_prod_map_map hφ₁.aemeasurable hφ₂.aemeasurable
  exact ⟨hpair_law, hind_P⟩

/-- Measurability of the uncurried community-restricted deterministic history indicator. -/
lemma measurable_mkvDetIndicator {K M₀ : ℕ} (c : Matrix (Fin K) (Fin K) ℝ)
    (μ_χ : Measure (AgentFeatures K M₀)) (h_ui : unitInterval) (t : ℕ) (k : Fin K) :
    Measurable (Function.uncurry fun (fb : AgentFeatures K M₀ × (Fin t → Fin 2))
        (w : Fin (t + 1) → Fin M₀ → Fin 2) ↦
      if fb.1.community = k then
        opinionVal (mkvDetOpinion c μ_χ h_ui t (fb.1, fun s : Fin t ↦ (fb.2 s, w s.castSucc)))
      else 0) := by
  have harg : Measurable fun p :
      (AgentFeatures K M₀ × (Fin t → Fin 2)) × (Fin (t + 1) → Fin M₀ → Fin 2) ↦
      (p.1.1, fun s : Fin t ↦ (p.1.2 s, p.2 s.castSucc)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun s ↦
      ((measurable_pi_apply s).comp (measurable_snd.comp measurable_fst)).prodMk
        ((measurable_pi_apply s.castSucc).comp measurable_snd))
  exact Measurable.ite
    (measurableSet_eq_fun
      (AgentFeatures.measurable_community.comp (measurable_fst.comp measurable_fst))
      measurable_const)
    (measurable_opinionVal.comp ((measurable_mkvDetOpinion c μ_χ h_ui t).comp harg))
    measurable_const

/-- Joint Appendix A.1 representation theorem: almost surely, both
$\tilde{X}_n(t) = f_t(\chi_n, (B_n(s), X^0(s))_{s < t})$ for all $n \in \mathrm{Fin}\,N$ and
$P^{\mathrm{MKV}}(t) = p^{\mathrm{det}}_t((X^0(s))_{s < t})$. -/
theorem mkvOpinion_and_publicOpinion_ae_eq_det {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (t : ℕ) :
    let h_ui : unitInterval := hclocks.rateUnitInterval
    (∀ n : Fin N, ∀ᵐ ω ∂P,
      mkvOpinion P c χ X0 B t n ω =
        mkvDetOpinion c (P.map (χ 0)) h_ui t
          (χ n ω, fun s : Fin t ↦ (B s.1 n ω, X0 s.1 ω))) ∧
    (∀ᵐ ω ∂P,
      mkvPublicOpinion P c χ X0 B t ω =
        mkvDetPublicOpinion c (P.map (χ 0)) h_ui t (fun s : Fin t ↦ X0 s.1 ω)) := by
  intro h_ui
  induction t with
  | zero =>
      refine ⟨fun _ ↦ Filter.Eventually.of_forall fun _ ↦ rfl, ?_⟩
      have hall : ∀ k : Fin K, ∀ᵐ ω ∂P,
          mkvPublicOpinion P c χ X0 B 0 ω k =
            mkvDetPublicOpinion c (P.map (χ 0)) h_ui 0 (fun s : Fin 0 ↦ X0 s.1 ω) k := by
        intro k
        let g : AgentFeatures K M₀ → (Fin 1 → Fin M₀ → Fin 2) → ℝ :=
          fun f _ ↦ if f.community = k then opinionVal f.initOpinion else 0
        have hg : Measurable (Function.uncurry g) :=
          Measurable.ite
            (measurableSet_eq_fun (AgentFeatures.measurable_community.comp measurable_fst)
              measurable_const)
            (measurable_opinionVal.comp (AgentFeatures.measurable_initOpinion.comp measurable_fst))
            measurable_const
        have hind0 : IndepFun (χ 0) (fun ω s ↦ X0 s ω) P :=
          hiid.2.2.2.2.comp (measurable_pi_apply 0) measurable_id
        have hcond := condExp_influencerFiltration_ae_eq (P := P) (hiid.1 0) hiid.2.1 hind0 0 g hg
          (C := 1) (fun a _ ↦ by
            simp only [g]; split_ifs
            · rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
            · norm_num)
        filter_upwards [hcond] with ω hω
        rw [mkvPublicOpinion_def]
        refine hω.trans ?_
        have hset : MeasurableSet {f : AgentFeatures K M₀ | f.initOpinion = 1 ∧ f.community = k} :=
          (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
            (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
        have hind_eq : (fun ω' ↦ g (χ 0 ω') (fun s : Fin 1 ↦ X0 s.1 ω)) =
            (χ 0 ⁻¹' {f | f.initOpinion = 1 ∧ f.community = k}).indicator (fun _ ↦ (1 : ℝ)) := by
          ext ω'; simp only [g, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq]
          rcases fin2_eq_zero_or_one (χ 0 ω').initOpinion with h0 | h1 <;> split_ifs <;> simp_all
        rw [hind_eq, integral_indicator ((hiid.1 0) hset), setIntegral_const, smul_eq_mul, mul_one,
          mkvDetPublicOpinion_zero, map_measureReal_apply (hiid.1 0) hset]
      filter_upwards [ae_all_iff.mpr hall] with ω hω
      ext k; exact hω k
  | succ t ih =>
      have hX_succ (n : Fin N) : ∀ᵐ ω ∂P,
          mkvOpinion P c χ X0 B (t + 1) n ω =
            mkvDetOpinion c (P.map (χ 0)) h_ui (t + 1)
              (χ n ω, fun s : Fin (t + 1) ↦ (B s.1 n ω, X0 s.1 ω)) := by
        filter_upwards [ih.1 n, ih.2] with ω hXn hP
        rw [mkvOpinion_succ, mkvDetOpinion_succ, hP, hXn]
        rfl
      refine ⟨hX_succ, ?_⟩
      obtain ⟨hlaw0, hind0⟩ := hasLaw_agent_clocks_prefix hiid hclocks 0 (t + 1)
      have hall : ∀ k : Fin K, ∀ᵐ ω ∂P,
          mkvPublicOpinion P c χ X0 B (t + 1) ω k =
            mkvDetPublicOpinion c (P.map (χ 0)) h_ui (t + 1)
              (fun s : Fin (t + 1) ↦ X0 s.1 ω) k := by
        intro k
        let g : (AgentFeatures K M₀ × (Fin (t + 1) → Fin 2)) →
            (Fin (t + 2) → Fin M₀ → Fin 2) → ℝ :=
          fun fb w ↦ if fb.1.community = k then
            opinionVal (mkvDetOpinion c (P.map (χ 0)) h_ui (t + 1)
              (fb.1, fun s : Fin (t + 1) ↦ (fb.2 s, w s.castSucc)))
          else 0
        have hg : Measurable (Function.uncurry g) :=
          measurable_mkvDetIndicator c (P.map (χ 0)) h_ui (t + 1) k
        have hU_m : Measurable fun ω ↦ (χ 0 ω, fun s : Fin (t + 1) ↦ B s.1 0 ω) :=
          (hiid.1 0).prodMk (measurable_pi_iff.mpr fun s : Fin (t + 1) ↦ hclocks.2.1 s.1 0)
        have hcond := condExp_influencerFiltration_ae_eq (P := P) hU_m hiid.2.1 hind0 (t + 1) g hg
          (C := 1) (fun fb w ↦ by
            simp only [g]; split_ifs
            · rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
            · norm_num)
        have hcongr_in :
            (fun ω' ↦ if (χ 0 ω').community = k
              then opinionVal (mkvOpinion P c χ X0 B (t + 1) 0 ω') else 0) =ᵐ[P]
            (fun ω' ↦ g (χ 0 ω', fun s : Fin (t + 1) ↦ B s.1 0 ω')
              (fun s : Fin (t + 2) ↦ X0 s.1 ω')) := by
          filter_upwards [hX_succ 0] with ω' hω'
          simp only [g, hω', Fin.val_castSucc]
        have hce_congr := condExp_congr_ae (m := influencerFiltration X0 (t + 1)) hcongr_in
        filter_upwards [hce_congr, hcond] with ω h1 h2
        rw [mkvPublicOpinion_def, h1, h2, mkvDetPublicOpinion_succ]
        let S : Set (AgentFeatures K M₀ × (Fin (t + 1) → Fin 2)) :=
          {fb | mkvDetOpinion c (P.map (χ 0)) h_ui (t + 1)
            (fb.1, fun s : Fin (t + 1) ↦ (fb.2 s, X0 s.1 ω)) = 1 ∧ fb.1.community = k}
        have hS_m : MeasurableSet S := by
          have hcomp : Measurable fun fb : AgentFeatures K M₀ × (Fin (t + 1) → Fin 2) ↦
              mkvDetOpinion c (P.map (χ 0)) h_ui (t + 1)
                (fb.1, fun s : Fin (t + 1) ↦ (fb.2 s, X0 s.1 ω)) :=
            (measurable_mkvDetOpinion c (P.map (χ 0)) h_ui (t + 1)).comp
              (measurable_fst.prodMk (measurable_pi_iff.mpr fun s ↦
                ((measurable_pi_apply s).comp measurable_snd).prodMk measurable_const))
          exact (measurableSet_eq_fun hcomp measurable_const).inter
            (measurableSet_eq_fun (AgentFeatures.measurable_community.comp measurable_fst)
              measurable_const)
        have hind_eq : (fun ω' ↦ g (χ 0 ω', fun s : Fin (t + 1) ↦ B s.1 0 ω')
            (fun s : Fin (t + 2) ↦ X0 s.1 ω)) =
            ((fun ω' ↦ (χ 0 ω', fun s : Fin (t + 1) ↦ B s.1 0 ω')) ⁻¹' S).indicator
              (fun _ ↦ (1 : ℝ)) := by
          ext ω'
          simp only [g, S, Fin.val_castSucc, Set.indicator, Set.mem_preimage, Set.mem_ofPred_eq]
          rcases fin2_eq_zero_or_one (mkvDetOpinion c (P.map (χ 0)) h_ui (t + 1)
            (χ 0 ω', fun s : Fin (t + 1) ↦ (B s.1 0 ω', X0 s.1 ω))) with h0 | h1' <;>
            split_ifs <;> simp_all
        rw [hind_eq, integral_indicator (hU_m hS_m), setIntegral_const, smul_eq_mul, mul_one,
          ← hlaw0.measureReal_eq hS_m]
        rfl
      filter_upwards [ae_all_iff.mpr hall] with ω hω
      ext k; exact hω k

/-- Appendix A.1 (`\eqref{eq-fn}`): each agent's McKean--Vlasov opinion $\tilde{X}_n(t)$ agrees
almost surely with `mkvDetOpinion` applied to `(χ_n, (B_n(s), X^0(s))_{s < t})`. -/
theorem mkvOpinion_ae_eq_mkvDetOpinion {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (t : ℕ) (n : Fin N) :
    ∀ᵐ ω ∂P, mkvOpinion P c χ X0 B t n ω =
      mkvDetOpinion c (P.map (χ 0)) hclocks.rateUnitInterval t
        (χ n ω, fun s : Fin t ↦ (B s.1 n ω, X0 s.1 ω)) :=
  (mkvOpinion_and_publicOpinion_ae_eq_det c hiid hclocks t).1 n

/-- Almost sure agreement of `mkvPublicOpinion` with `mkvDetPublicOpinion`. -/
theorem mkvPublicOpinion_ae_eq_mkvDetPublicOpinion {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (t : ℕ) :
    ∀ᵐ ω ∂P, mkvPublicOpinion P c χ X0 B t ω =
      mkvDetPublicOpinion c (P.map (χ 0)) hclocks.rateUnitInterval t
        (fun s : Fin t ↦ X0 s.1 ω) :=
  (mkvOpinion_and_publicOpinion_ae_eq_det c hiid hclocks t).2

/-- Almost surely, `mkvPublicOpinion P c χ X0 B t ω` belongs to `communitySimplex K`. -/
theorem mkvPublicOpinion_ae_mem_communitySimplex {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) (t : ℕ) :
    ∀ᵐ ω ∂P, mkvPublicOpinion P c χ X0 B t ω ∈ communitySimplex K := by
  filter_upwards [mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks t] with ω hω
  rw [hω]
  exact mkvDetPublicOpinion_mem_communitySimplex c (P.map (χ 0)) _ t _

/-- Agent-invariance of `\eqref{tildeMKV}`: for every agent `n : Fin N`, the conditional community
expectation $\mathbb{E}[\tilde{X}_n(t)\mathbf{1}_{\kappa_n = k} \mid \mathcal{F}^0_t]$ coincides
almost surely with `mkvPublicOpinion P c χ X0 B t · k`. -/
theorem condExp_mkvOpinion_agent_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B)
    (t : ℕ) (n : Fin N) (k : Fin K) :
    P[fun ω' ↦ if (χ n ω').community = k
      then opinionVal (mkvOpinion P c χ X0 B t n ω') else 0
      | influencerFiltration X0 t] =ᵐ[P]
    fun ω ↦ mkvPublicOpinion P c χ X0 B t ω k := by
  let h_ui : unitInterval := hclocks.rateUnitInterval
  obtain ⟨hlawn, hindn⟩ := hasLaw_agent_clocks_prefix hiid hclocks n t
  obtain ⟨hlaw0, hind0⟩ := hasLaw_agent_clocks_prefix hiid hclocks 0 t
  let g : (AgentFeatures K M₀ × (Fin t → Fin 2)) → (Fin (t + 1) → Fin M₀ → Fin 2) → ℝ :=
    fun fb w ↦ if fb.1.community = k then
      opinionVal (mkvDetOpinion c (P.map (χ 0)) h_ui t
        (fb.1, fun s : Fin t ↦ (fb.2 s, w s.castSucc)))
    else 0
  have hg : Measurable (Function.uncurry g) :=
    measurable_mkvDetIndicator c (P.map (χ 0)) h_ui t k
  have hUn_m : Measurable fun ω ↦ (χ n ω, fun s : Fin t ↦ B s.1 n ω) :=
    (hiid.1 n).prodMk (measurable_pi_iff.mpr fun s : Fin t ↦ hclocks.2.1 s.1 n)
  have hU0_m : Measurable fun ω ↦ (χ 0 ω, fun s : Fin t ↦ B s.1 0 ω) :=
    (hiid.1 0).prodMk (measurable_pi_iff.mpr fun s : Fin t ↦ hclocks.2.1 s.1 0)
  have hbdd (fb : AgentFeatures K M₀ × (Fin t → Fin 2)) (w : Fin (t + 1) → Fin M₀ → Fin 2) :
      |g fb w| ≤ 1 := by
    simp only [g]; split_ifs
    · rw [abs_of_nonneg (opinionVal_nonneg _)]; exact opinionVal_le_one _
    · norm_num
  have hcn := condExp_influencerFiltration_ae_eq (P := P) hUn_m hiid.2.1 hindn t g hg hbdd
  have hc0 := condExp_influencerFiltration_ae_eq (P := P) hU0_m hiid.2.1 hind0 t g hg hbdd
  have hae_n : (fun ω' ↦ if (χ n ω').community = k
      then opinionVal (mkvOpinion P c χ X0 B t n ω') else 0) =ᵐ[P]
      (fun ω' ↦ g (χ n ω', fun s : Fin t ↦ B s.1 n ω') (fun s : Fin (t + 1) ↦ X0 s.1 ω')) := by
    filter_upwards [mkvOpinion_ae_eq_mkvDetOpinion c hiid hclocks t n] with ω' hω'
    simp [g, h_ui, hω', Fin.val_castSucc]
  have hae_0 : (fun ω' ↦ if (χ 0 ω').community = k
      then opinionVal (mkvOpinion P c χ X0 B t 0 ω') else 0) =ᵐ[P]
      (fun ω' ↦ g (χ 0 ω', fun s : Fin t ↦ B s.1 0 ω') (fun s : Fin (t + 1) ↦ X0 s.1 ω')) := by
    filter_upwards [mkvOpinion_ae_eq_mkvDetOpinion c hiid hclocks t 0] with ω' hω'
    simp [g, h_ui, hω', Fin.val_castSucc]
  have hid : IdentDistrib (fun ω' ↦ (χ n ω', fun s : Fin t ↦ B s.1 n ω'))
      (fun ω' ↦ (χ 0 ω', fun s : Fin t ↦ B s.1 0 ω')) P P :=
    hlawn.identDistrib hlaw0
  filter_upwards [condExp_congr_ae hae_n, condExp_congr_ae hae_0, hcn, hc0] with ω hn1 h01 hn2 h02
  rw [mkvPublicOpinion_def, hn1, hn2, h01, h02]
  have hgm (w : Fin (t + 1) → Fin M₀ → Fin 2) : Measurable fun fb ↦ g fb w :=
    hg.comp (measurable_id.prodMk (measurable_const (a := w)))
  exact (hid.comp (hgm (fun s ↦ X0 s.1 ω))).integral_eq

/-- Initial value of `mkvPublicOpinion`: almost surely,
$P^{\mathrm{MKV}}_k(0) = \mathbb{P}(\xi_0 = 1 \wedge \kappa_0 = k)$. -/
theorem mkvPublicOpinion_zero_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {N K M₀ : ℕ} [NeZero N] {P : Measure Ω} [IsProbabilityMeasure P]
    (c : Matrix (Fin K) (Fin K) ℝ) {h : ℝ}
    {χ : Fin N → Ω → AgentFeatures K M₀} {X0 : ℕ → Ω → Fin M₀ → Fin 2}
    {B : ℕ → Fin N → Ω → Fin 2}
    (hiid : IsIIDFeaturesIndepInfluencers P χ X0)
    (hclocks : IsAsyncBernoulliClocks P h χ X0 B) :
    ∀ᵐ ω ∂P, ∀ k : Fin K,
      mkvPublicOpinion P c χ X0 B 0 ω k =
        P.real {ω' | (χ 0 ω').initOpinion = 1 ∧ (χ 0 ω').community = k} := by
  filter_upwards [mkvPublicOpinion_ae_eq_mkvDetPublicOpinion c hiid hclocks 0] with ω hω k
  rw [hω, mkvDetPublicOpinion_zero]
  have hset : MeasurableSet {f : AgentFeatures K M₀ | f.initOpinion = 1 ∧ f.community = k} :=
    (measurableSet_eq_fun AgentFeatures.measurable_initOpinion measurable_const).inter
      (measurableSet_eq_fun AgentFeatures.measurable_community measurable_const)
  exact map_measureReal_apply (hiid.1 0) hset

end MkvRepresentation

end Papers.arxiv_2306_16553
