module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Milad Sefidgaran, Abdellatif Zaidi,
   "Data-Dependent Generalization Bounds via Variable-Size Compressibility", arXiv:2303.05369,
   https://arxiv.org/abs/2303.05369, DOI: https://doi.org/10.1109/tit.2024.3414266. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_05369.GeneralTailBounds

import PaperLib.InformationTheory.Renyi.Kernel
import PaperLib.MeasureTheory.Constructions.FilippovSelection
import PaperLib.MeasureTheory.Constructions.MeasurableProjection
import PaperLib.MeasureTheory.Constructions.SuslinProbability
import Mathlib.Analysis.PSeries
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Finite
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# General Expectation Tail Bounds, In-Expectation Bounds, and Witnesses

Uniform-over-posteriors expectation tail bounds (`th:generalTailExp` Parts i & ii, domain-restricted
variants, and lossless eq. `(27)`), in-expectation KL and Rényi bounds (`th:expectation` Parts i
& ii, plus recovery of Xu–Raginsky `[Theorem 1]`), guard-sharpness counterexamples
(`Real.log 0 = 0` and `⊤ - ⊤ = ⊥`), and a joint `[Nontrivial Bool]` non-vacuity witness for
`main.tex`.

## Main declarations

* `Papers.«arxiv-2303.05369».prob_forall_expectation_le_of_kl_on`,
  `prob_forall_expectation_le_of_kl_on_nonneg`, `prob_forall_expectation_le_of_kl`,
  `prob_forall_expectation_le_of_lossless_kl`, `prob_forall_expectation_le_of_alpha_on`,
  `prob_forall_expectation_le_of_alpha`: uniform-over-posteriors tail bounds on expectations
  (domain-restricted and unrestricted Parts i & ii, plus lossless eq. `(27)`).
* `Papers.«arxiv-2303.05369».expectation_le_of_kl`,
  `expectation_genError_le_xuRaginsky`, `abs_expectation_genError_le_xuRaginsky`,
  `log_expectation_le_of_renyi`, `real_log_expectation_le_of_renyi`: in-expectation KL and Rényi
  bounds (`th:expectation` Parts i & ii) and Xu–Raginsky mutual-information generalization bound.
* `Papers.«arxiv-2303.05369».telescopingNatMeasure`, `telescopingNatMeasure_def`,
  `guard_sharpness_delta_zero_generalTail`, `guard_sharpness_nonintegrable_generalTail`,
  `exists_nontrivial_generalBounds_witness`: telescoping probability measure on `ℕ`,
  guard-sharpness counterexamples, and `[Nontrivial Bool]` joint non-vacuity witness across all
  main theorems in `GeneralTailBounds` and `GeneralBounds`.

## Source correspondence

* `\label{th:generalTailExp}` (`main.tex`, eqs. `(24)`–`(27)`, ll. 271–296; proof Appendix E.4,
  ll. 923–964): `prob_forall_expectation_le_of_kl_on`,
  `prob_forall_expectation_le_of_kl_on_nonneg`, `prob_forall_expectation_le_of_kl`,
  `prob_forall_expectation_le_of_lossless_kl`, `prob_forall_expectation_le_of_alpha_on`,
  `prob_forall_expectation_le_of_alpha`.
* `\label{th:expectation}` (`main.tex`, ll. 305–321; proof Appendix E.5, ll. 971–998):
  `expectation_le_of_kl`, `expectation_genError_le_xuRaginsky`,
  `abs_expectation_genError_le_xuRaginsky`, `log_expectation_le_of_renyi`,
  `real_log_expectation_le_of_renyi`.
-/

public section

namespace Papers.arxiv_2303_05369

open MeasureTheory InformationTheory ProbabilityTheory Set
open scoped ENNReal NNReal

section SelectorHelper

private lemma filippov_expectation_selector {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {Dom : S → ProbabilityMeasure W → Prop}
    (hDom : MeasurableSet {p : S × ProbabilityMeasure W | Dom p.1 p.2}) :
    let Φ : S → Set (ProbabilityMeasure W) :=
      fun s ↦ {π | Dom s π ∧ Integrable (f s) (π : Measure W) ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)}
    NullMeasurableSet (SetValuedMap.dom Φ) P ∧
      ∃ π : S → ProbabilityMeasure W, Measurable π ∧
        ∀ᵐ s ∂P, s ∈ SetValuedMap.dom Φ → π s ∈ Φ s := by
  intro Φ
  let κ_eval : Kernel (S × ProbabilityMeasure W) W :=
    ⟨fun p ↦ (p.2 : Measure W), measurable_subtype_coe.comp measurable_snd⟩
  have : IsMarkovKernel κ_eval := ⟨fun p ↦ p.2.prop⟩
  let f' : (S × ProbabilityMeasure W) → W → ℝ := fun p w ↦ f p.1 w
  have hf' : StronglyMeasurable (Function.uncurry f') :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).stronglyMeasurable
  have hInt_meas := ProbabilityTheory.measurableSet_kernel_integrable (κ := κ_eval) hf'
  have hint_meas :=
    (MeasureTheory.StronglyMeasurable.integral_kernel_prod_right (κ := κ_eval) hf').measurable
  have hG : MeasurableSet (SetValuedMap.graph Φ) := by
    have heq : SetValuedMap.graph Φ = {p : S × ProbabilityMeasure W | Dom p.1 p.2} ∩
        ({p : S × ProbabilityMeasure W | Integrable (f p.1) (p.2 : Measure W)} ∩
          {p : S × ProbabilityMeasure W | Δ p.1 p.2 < ∫ w, f p.1 w ∂(p.2 : Measure W)}) := by
      ext ⟨s, π⟩; simp [Φ, SetValuedMap.mem_graph_iff]
    rw [heq]; exact hDom.inter (hInt_meas.inter (measurableSet_lt hΔ hint_meas))
  let _ : TopologicalSpace W := (upgradeStandardBorel W).toTopologicalSpace
  have : PolishSpace W := (upgradeStandardBorel W).toPolishSpace
  have : BorelSpace W := ⟨eq_borel_upgradeStandardBorel W⟩
  have : IsSuslinSpace W := IsSuslinSpace.of_polishSpace W
  have : IsSuslinSpace (ProbabilityMeasure W) := IsSuslinSpace.probabilityMeasure W
  have : BorelSpace (ProbabilityMeasure W) := ⟨ProbabilityMeasure.measurableSpace_eq_borel W⟩
  have : Nonempty (ProbabilityMeasure W) := ⟨⟨Measure.dirac (Classical.arbitrary W), inferInstance⟩⟩
  exact ⟨nullMeasurableSet_dom_of_measurableSet_graph P hG,
    exists_measurable_ae_mem_dom_of_measurableSet_graph P hG⟩

end SelectorHelper

section GeneralTailExp

/-- **Domain-restricted expectation tail bound, Part i** (`th:generalTailExp` Part i,
eqs. `(24)`–`(25)`). -/
theorem prob_forall_expectation_le_of_kl_on {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    {Dom : S → ProbabilityMeasure W → Prop}
    (hDom : MeasurableSet {p : S × ProbabilityMeasure W | Dom p.1 p.2})
    {δ ε : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (π : S → ProbabilityMeasure W), Measurable π →
      ∀ (ν : ProbabilityMeasure S),
        (ν : Measure S) ∈ gDeltaSet P δ ∩
          fSupportSet (fun s ↦ ∫ w, f s w ∂(π s : Measure W) - Δ s (π s)) →
        (∀ᵐ s ∂(ν : Measure S), Dom s (π s) ∧ Integrable (f s) (π s : Measure W)) →
        (⨅ (p : Kernel S Wh) (_ : p ∈ tailExpDistortionSet (ν : Measure S) π Δ g ε)
          (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
          frakTEReal 1 P (ν : Measure S) p q (fun s wh ↦ lam * g s wh) -
            ((lam * (∫ s, Δ s (π s) ∂(ν : Measure S) - ε) : ℝ) : EReal)) ≤
          (Real.log δ : EReal)) :
    P {s : S | ∃ π : ProbabilityMeasure W,
        Dom s π ∧ Integrable (f s) (π : Measure W) ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  obtain ⟨hdom_null, π_sel, hπ_meas, hπ_ae⟩ := filippov_expectation_selector P hf hΔ hDom
  let B : Set S := SetValuedMap.dom (fun s ↦
    {π : ProbabilityMeasure W | Dom s π ∧ Integrable (f s) (π : Measure W) ∧
      Δ s π < ∫ w, f s w ∂(π : Measure W)})
  change P B ≤ ENNReal.ofReal δ
  refine prob_le_of_forall_log_add P hδ fun η hη ↦ ?_
  by_cases hPB : P B = 0
  · rw [hPB, ENNReal.log_zero]; exact bot_le
  obtain ⟨-, hkl_log⟩ := klDiv_cond_eq_of_nullMeasurableSet P hdom_null hPB
  let νm : Measure S := P[|B]
  have hν_prob : IsProbabilityMeasure νm := cond_isProbabilityMeasure hPB
  let ν : ProbabilityMeasure S := ⟨νm, hν_prob⟩
  by_cases hδ_mem : (klDiv νm P : EReal) ≤ Real.log (1 / δ)
  · have hν_ac : ∀ᵐ s ∂νm, s ∈ B → π_sel s ∈ {π | Dom s π ∧ Integrable (f s) (π : Measure W) ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)} := cond_absolutelyContinuous.ae_le hπ_ae
    have hν_dom : ∀ᵐ s ∂νm, Dom s (π_sel s) ∧ Integrable (f s) (π_sel s : Measure W) ∧
        Δ s (π_sel s) < ∫ w, f s w ∂(π_sel s : Measure W) := by
      filter_upwards [ae_cond_mem₀ hdom_null, hν_ac] with s hs1 hs2
      exact hs2 hs1
    have hν_mem : νm ∈ gDeltaSet P δ ∩
        fSupportSet (fun s ↦ ∫ w, f s w ∂(π_sel s : Measure W) - Δ s (π_sel s)) :=
      ⟨mem_gDeltaSet_iff.mpr ⟨hν_prob, hδ_mem⟩,
        mem_fSupportSet_iff.mpr ⟨hν_prob, hν_dom.mono fun _ h ↦ sub_pos.2 h.2.2⟩⟩
    have hlt := (hcond π_sel hπ_meas ν hν_mem (hν_dom.mono fun _ h ↦ ⟨h.1, h.2.1⟩)).trans_lt
      (EReal.coe_lt_coe_iff.2 (by linarith : Real.log δ < Real.log δ + η))
    simp only [iInf_lt_iff] at hlt
    obtain ⟨p, hp, q, hq, lam, hlam, hval_lt⟩ := hlt
    have hkl_ne_top : klDiv νm P ≠ ⊤ := klDiv_ne_top_of_mem_gDeltaSet hν_mem.1
    have : IsMarkovKernel p := (mem_tailExpDistortionSet_iff.1 hp).1
    have hvar := frakTEReal_one_lt_variational hkl_ne_top hg
      (mem_tailExpDistortionSet_iff.1 hp).2.2.2.1 hval_lt
    have hdist := (mem_tailExpDistortionSet_iff.1 hp).2.2.2.2
    rw [integral_sub_eq_of_mem_tailExpDistortionSet hp] at hdist
    have hvar' : lam * ∫ z : S × Wh, g z.1 z.2 ∂(νm ⊗ₘ p) - (klDiv νm P).toReal <
        Real.log δ + η + lam * (∫ s, Δ s (π_sel s) ∂νm - ε) := hvar
    have hdist' : ∫ s, Δ s (π_sel s) ∂νm - ∫ z : S × Wh, g z.1 z.2 ∂(νm ⊗ₘ p) ≤ ε := hdist
    have hdist_mul := mul_le_mul_of_nonneg_left hdist' hlam.le
    rw [← hkl_log, ← ENNReal.ofReal_toReal hkl_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    linarith
  · push Not at hδ_mem
    have hlog_inv : (Real.log (1 / δ) : EReal) = -(Real.log δ : EReal) := by
      rw [one_div, Real.log_inv, EReal.coe_neg]
    rw [hlog_inv] at hδ_mem
    have hlt := EReal.neg_lt_neg_iff.2 hδ_mem
    rw [neg_neg, hkl_log] at hlt
    exact hlt.le.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- **Domain-restricted nonnegative expectation tail bound, Part i**. -/
theorem prob_forall_expectation_le_of_kl_on_nonneg {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {Dom : S → ProbabilityMeasure W → Prop}
    (hDom : MeasurableSet {p : S × ProbabilityMeasure W | Dom p.1 p.2})
    (hΔ0 : ∀ s π, Dom s π → 0 ≤ Δ s π) {δ ε : ℝ} (hδ : 0 < δ)
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    (hcond : ∀ (π : S → ProbabilityMeasure W), Measurable π →
      ∀ (ν : ProbabilityMeasure S),
        (ν : Measure S) ∈ gDeltaSet P δ ∩
          fSupportSet (fun s ↦ ∫ w, f s w ∂(π s : Measure W) - Δ s (π s)) →
        (∀ᵐ s ∂(ν : Measure S), Dom s (π s)) →
        (⨅ (p : Kernel S Wh) (_ : p ∈ tailExpDistortionSet (ν : Measure S) π Δ g ε)
          (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
          frakTEReal 1 P (ν : Measure S) p q (fun s wh ↦ lam * g s wh) -
            ((lam * (∫ s, Δ s (π s) ∂(ν : Measure S) - ε) : ℝ) : EReal)) ≤
          (Real.log δ : EReal)) :
    P {s : S | ∃ π : ProbabilityMeasure W, Dom s π ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  have heq : {s : S | ∃ π : ProbabilityMeasure W, Dom s π ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} =
      {s : S | ∃ π : ProbabilityMeasure W,
        Dom s π ∧ Integrable (f s) (π : Measure W) ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} := by
    ext s; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨π, hD, hlt⟩ ↦ ⟨π, hD, ?_, hlt⟩, fun ⟨π, hD, _, hlt⟩ ↦ ⟨π, hD, hlt⟩⟩
    by_contra hnot; linarith [integral_undef hnot, hΔ0 s π hD]
  rw [heq]
  exact prob_forall_expectation_le_of_kl_on P hf hΔ hg hDom hδ fun π hπ ν hν hdom ↦
    hcond π hπ ν hν (hdom.mono fun _ h ↦ h.1)

/-- **Uniform-over-posteriors expectation tail bound, Part i** (`th:generalTailExp` Part i,
eqs. `(24)`–`(25)`). -/
theorem prob_forall_expectation_le_of_kl {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    (hΔ0 : ∀ s π, 0 ≤ Δ s π) {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g))
    {δ ε : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (π : S → ProbabilityMeasure W), Measurable π →
      ∀ (ν : ProbabilityMeasure S),
        (ν : Measure S) ∈ gDeltaSet P δ ∩
          fSupportSet (fun s ↦ ∫ w, f s w ∂(π s : Measure W) - Δ s (π s)) →
        (⨅ (p : Kernel S Wh) (_ : p ∈ tailExpDistortionSet (ν : Measure S) π Δ g ε)
          (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
          frakTEReal 1 P (ν : Measure S) p q (fun s wh ↦ lam * g s wh) -
            ((lam * (∫ s, Δ s (π s) ∂(ν : Measure S) - ε) : ℝ) : EReal)) ≤
          (Real.log δ : EReal)) :
    P {s : S | ∃ π : ProbabilityMeasure W, Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  have heq : {s : S | ∃ π : ProbabilityMeasure W, Δ s π < ∫ w, f s w ∂(π : Measure W)} =
      {s : S | ∃ π : ProbabilityMeasure W, True ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} := by
    ext s; simp
  rw [heq]
  exact prob_forall_expectation_le_of_kl_on_nonneg P hf hΔ MeasurableSet.univ
    (fun s π _ ↦ hΔ0 s π) hδ hg fun π hπ ν hν _ ↦ hcond π hπ ν hν

/-- **Lossless uniform-over-posteriors KL tail bound** (`main.tex` eq. `(27)`
`\label{eq:ConditionTailExpSimp}`). -/
theorem prob_forall_expectation_le_of_lossless_kl {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    (hΔ0 : ∀ s π, 0 ≤ Δ s π) {δ : ℝ} (hδ : 0 < δ)
    (hcond : ∀ (π : S → ProbabilityMeasure W) (hπ : Measurable π)
      (ν : ProbabilityMeasure S),
      (ν : Measure S) ∈ gDeltaSet P δ ∩
          fSupportSet (fun s ↦ ∫ w, f s w ∂(π s : Measure W) - Δ s (π s)) →
      (⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam)
        (_ : Integrable (fun s ↦ Δ s (π s)) (ν : Measure S))
        (_ : Integrable (Function.uncurry f) ((ν : Measure S) ⊗ₘ probMeasureKernel π hπ)),
        frakTEReal 1 P (ν : Measure S) (probMeasureKernel π hπ) q (fun s w ↦ lam * f s w) -
          ((lam * ∫ s, Δ s (π s) ∂(ν : Measure S) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {s : S | ∃ π : ProbabilityMeasure W, Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  refine prob_forall_expectation_le_of_kl P hf hΔ hΔ0 hf (ε := 0) hδ fun π hπ ν hν ↦ ?_
  let νm : Measure S := (ν : Measure S)
  refine le_trans ?_ (hcond π hπ ν hν)
  refine le_iInf₂ fun q hq ↦ le_iInf₂ fun lam hlam ↦
    le_iInf fun hΔ_int ↦ le_iInf fun hf_int ↦ ?_
  let p := probMeasureKernel π hπ
  have hfst : (νm ⊗ₘ p).map Prod.fst = νm := Measure.fst_compProd νm p
  have hΔm : Integrable (fun s ↦ Δ s (π s)) ((νm ⊗ₘ p).map Prod.fst) := by rw [hfst]; exact hΔ_int
  have hΔ_prod := (integrable_map_measure hΔm.aestronglyMeasurable
    measurable_fst.aemeasurable).mp hΔm
  have hmem : p ∈ tailExpDistortionSet νm π Δ f 0 := by
    refine mem_tailExpDistortionSet_iff.mpr ⟨inferInstance, hΔ_prod.sub hf_int, hΔ_int, hf_int, ?_⟩
    have hΔ_eq : ∫ z : S × W, Δ z.1 (π z.1) ∂(νm ⊗ₘ p) = ∫ s : S, Δ s (π s) ∂νm := by
      calc ∫ z : S × W, (fun s ↦ Δ s (π s)) (Prod.fst z) ∂(νm ⊗ₘ p)
          = ∫ s : S, Δ s (π s) ∂((νm ⊗ₘ p).map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable hΔm.aestronglyMeasurable).symm
        _ = ∫ s : S, Δ s (π s) ∂νm := by rw [hfst]
    have hsub_eq := integral_sub hΔ_prod hf_int
    dsimp only [Function.comp_apply, Function.uncurry] at hsub_eq
    have hf_int' : Integrable (Function.uncurry f) (νm ⊗ₘ p) := hf_int
    have hΔ_int' : Integrable (fun s ↦ Δ s (π s)) νm := hΔ_int
    have hcomp_eq : ∫ z : S × W, f z.1 z.2 ∂(νm ⊗ₘ p) =
        ∫ s : S, ∫ w : W, f s w ∂(p s) ∂νm := Measure.integral_compProd hf_int'
    change ∫ z : S × W, (Δ z.1 (π z.1) - f z.1 z.2) ∂(νm ⊗ₘ p) ≤ 0
    rw [hsub_eq, hΔ_eq, hcomp_eq]
    have hpt_le : ∀ᵐ s ∂νm, Δ s (π s) ≤ ∫ w : W, f s w ∂(p s) :=
      (mem_fSupportSet_iff.1 hν.2).2.mono fun s hs ↦ by
        dsimp only [p]; rw [probMeasureKernel_apply]
        change 0 < ∫ w, f s w ∂(π s : Measure W) - Δ s (π s) at hs
        linarith
    have hle := integral_mono_ae hΔ_int' hf_int'.integral_compProd
      (hpt_le.mono fun s hs ↦ by
        simpa only [Kernel.prodMkLeft_apply, Function.uncurry] using hs)
    dsimp only [Kernel.prodMkLeft_apply, Function.uncurry] at hle
    linarith
  refine iInf_le_of_le p (iInf_le_of_le hmem (iInf_le_of_le q (iInf_le_of_le hq
    (iInf_le_of_le lam (iInf_le_of_le hlam ?_)))))
  simp only [sub_zero]; exact le_rfl

/-- **Domain-restricted uniform-over-posteriors expectation tail bound, Part ii**
(`th:generalTailExp` Part ii, eq. `(26)`). -/
theorem prob_forall_expectation_le_of_alpha_on {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    {Dom : S → ProbabilityMeasure W → Prop}
    (hDom : MeasurableSet {p : S × ProbabilityMeasure W | Dom p.1 p.2})
    (hΔ0 : ∀ s π, Dom s π → 0 ≤ Δ s π) {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hcond : ∀ (π : S → ProbabilityMeasure W) (hπ : Measurable π) (ν : ProbabilityMeasure S),
      (ν : Measure S) ∈ gDeltaSet P δ ∩
          fSupportSet (fun s ↦ ∫ w, f s w ∂(π s : Measure W) - Δ s (π s)) →
      (∀ᵐ s ∂(ν : Measure S), Dom s (π s)) →
      (⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : α / (α - 1) ≤ lam)
        (_ : ∀ᵐ s ∂(ν : Measure S), 0 < Δ s (π s))
        (_ : Integrable (fun s ↦ Real.log (Δ s (π s))) (ν : Measure S)),
        frakTRpowEReal (ENNReal.ofReal α) P (ν : Measure S) (probMeasureKernel π hπ) q f lam -
          ((lam * ∫ s, Real.log (Δ s (π s)) ∂(ν : Measure S) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {s : S | ∃ π : ProbabilityMeasure W, Dom s π ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  have heq : {s : S | ∃ π : ProbabilityMeasure W, Dom s π ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} =
      {s : S | ∃ π : ProbabilityMeasure W,
        Dom s π ∧ Integrable (f s) (π : Measure W) ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} := by
    ext s; simp only [mem_ofPred_eq]
    refine ⟨fun ⟨π, hD, hlt⟩ ↦ ⟨π, hD, ?_, hlt⟩, fun ⟨π, hD, _, hlt⟩ ↦ ⟨π, hD, hlt⟩⟩
    by_contra hnot; linarith [integral_undef hnot, hΔ0 s π hD]
  rw [heq]
  obtain ⟨hdom_null, π_sel, hπ_meas, hπ_ae⟩ := filippov_expectation_selector P hf hΔ hDom
  let B : Set S := SetValuedMap.dom (fun s ↦
    {π : ProbabilityMeasure W | Dom s π ∧ Integrable (f s) (π : Measure W) ∧
      Δ s π < ∫ w, f s w ∂(π : Measure W)})
  change P B ≤ ENNReal.ofReal δ
  refine prob_le_of_forall_log_add P hδ fun η hη ↦ ?_
  by_cases hPB : P B = 0
  · rw [hPB, ENNReal.log_zero]; exact bot_le
  obtain ⟨-, hkl_log⟩ := klDiv_cond_eq_of_nullMeasurableSet P hdom_null hPB
  let νm : Measure S := P[|B]
  have hν_prob : IsProbabilityMeasure νm := cond_isProbabilityMeasure hPB
  let ν : ProbabilityMeasure S := ⟨νm, hν_prob⟩
  by_cases hδ_mem : (klDiv νm P : EReal) ≤ Real.log (1 / δ)
  · have hν_ac : ∀ᵐ s ∂νm, s ∈ B → π_sel s ∈ {π | Dom s π ∧ Integrable (f s) (π : Measure W) ∧
        Δ s π < ∫ w, f s w ∂(π : Measure W)} := cond_absolutelyContinuous.ae_le hπ_ae
    have hν_dom : ∀ᵐ s ∂νm, Dom s (π_sel s) ∧ Integrable (f s) (π_sel s : Measure W) ∧
        Δ s (π_sel s) < ∫ w, f s w ∂(π_sel s : Measure W) := by
      filter_upwards [ae_cond_mem₀ hdom_null, hν_ac] with s hs1 hs2
      exact hs2 hs1
    have hν_mem : νm ∈ gDeltaSet P δ ∩
        fSupportSet (fun s ↦ ∫ w, f s w ∂(π_sel s : Measure W) - Δ s (π_sel s)) :=
      ⟨mem_gDeltaSet_iff.mpr ⟨hν_prob, hδ_mem⟩,
        mem_fSupportSet_iff.mpr ⟨hν_prob, hν_dom.mono fun _ h ↦ sub_pos.2 h.2.2⟩⟩
    have hlt := (hcond π_sel hπ_meas ν hν_mem (hν_dom.mono fun _ h ↦ h.1)).trans_lt
      (EReal.coe_lt_coe_iff.2 (by linarith : Real.log δ < Real.log δ + η))
    simp only [iInf_lt_iff] at hlt
    obtain ⟨q, hq, lam, hlam, hΔ_pos, hΔ_log, hval_lt⟩ := hlt
    have hkl_ne_top : klDiv νm P ≠ ⊤ := klDiv_ne_top_of_mem_gDeltaSet hν_mem.1
    obtain ⟨hf_log_int, hvar⟩ := frakTRpowEReal_lt_variational hkl_ne_top hα hlam hf
      hΔ_pos hΔ_log (hν_dom.mono fun _ h ↦ by rw [probMeasureKernel_apply]; exact h.2.1)
      (hν_dom.mono fun _ h ↦ by rw [probMeasureKernel_apply]; exact h.2.2.le) hval_lt
    have hΔ_le_f : ∫ s, Real.log (Δ s (π_sel s)) ∂νm ≤
        ∫ s, Real.log (∫ w, f s w ∂(probMeasureKernel π_sel hπ_meas s)) ∂νm := by
      simp_rw [probMeasureKernel_apply] at hf_log_int ⊢
      exact integral_mono_ae hΔ_log hf_log_int
        (hΔ_pos.mp (hν_dom.mono fun _ h1 h0 ↦ Real.log_le_log h0 h1.2.2.le))
    have hvar' : lam * ∫ s, Real.log (∫ w, f s w ∂(probMeasureKernel π_sel hπ_meas s)) ∂νm -
        (klDiv νm P).toReal <
        Real.log δ + η + lam * ∫ s, Real.log (Δ s (π_sel s)) ∂νm := hvar
    have hlam_pos : 0 < lam := (div_pos (zero_lt_one.trans hα) (sub_pos.2 hα)).trans_le hlam
    rw [← hkl_log, ← ENNReal.ofReal_toReal hkl_ne_top, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_neg, EReal.coe_le_coe_iff]
    nlinarith
  · push Not at hδ_mem
    have hlog_inv : (Real.log (1 / δ) : EReal) = -(Real.log δ : EReal) := by
      rw [one_div, Real.log_inv, EReal.coe_neg]
    rw [hlog_inv] at hδ_mem
    have hlt := EReal.neg_lt_neg_iff.2 hδ_mem
    rw [neg_neg, hkl_log] at hlt
    exact hlt.le.trans (EReal.coe_le_coe_iff.2 (by linarith))

/-- **Uniform-over-posteriors expectation tail bound, Part ii** (`th:generalTailExp` Part ii,
eq. `(26)`). -/
theorem prob_forall_expectation_le_of_alpha {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    (P : Measure S) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {Δ : S → ProbabilityMeasure W → ℝ} (hΔ : Measurable (Function.uncurry Δ))
    (hΔ0 : ∀ s π, 0 ≤ Δ s π) {α δ : ℝ} (hα : 1 < α) (hδ : 0 < δ)
    (hcond : ∀ (π : S → ProbabilityMeasure W) (hπ : Measurable π) (ν : ProbabilityMeasure S),
      (ν : Measure S) ∈ gDeltaSet P δ ∩
          fSupportSet (fun s ↦ ∫ w, f s w ∂(π s : Measure W) - Δ s (π s)) →
      (⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : α / (α - 1) ≤ lam)
        (_ : ∀ᵐ s ∂(ν : Measure S), 0 < Δ s (π s))
        (_ : Integrable (fun s ↦ Real.log (Δ s (π s))) (ν : Measure S)),
        frakTRpowEReal (ENNReal.ofReal α) P (ν : Measure S) (probMeasureKernel π hπ) q f lam -
          ((lam * ∫ s, Real.log (Δ s (π s)) ∂(ν : Measure S) : ℝ) : EReal)) ≤
        (Real.log δ : EReal)) :
    P {s : S | ∃ π : ProbabilityMeasure W, Δ s π < ∫ w, f s w ∂(π : Measure W)} ≤
      ENNReal.ofReal δ := by
  have heq : {s : S | ∃ π : ProbabilityMeasure W, Δ s π < ∫ w, f s w ∂(π : Measure W)} =
      {s : S | ∃ π : ProbabilityMeasure W, True ∧ Δ s π < ∫ w, f s w ∂(π : Measure W)} := by
    ext s; simp
  rw [heq]
  exact prob_forall_expectation_le_of_alpha_on P hf hΔ MeasurableSet.univ
    (fun s π _ ↦ hΔ0 s π) hα hδ fun π hπ ν hν _ ↦ hcond π hπ ν hν

end GeneralTailExp

section ExpectationBounds

/-- **In-expectation KL bound** (`th:expectation` Part i). -/
theorem expectation_le_of_kl {S W Wh : Type*}
    [MeasurableSpace S] [MeasurableSpace W] [MeasurableSpace Wh]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {g : S → Wh → ℝ} (hg : Measurable (Function.uncurry g)) (ε : ℝ) :
    ((∫ z : S × W, f z.1 z.2 ∂P : ℝ) : EReal) ≤
      (⨅ (p : Kernel S Wh) (_ : p ∈ tailDistortionSet P f g ε)
        (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        ((lam⁻¹ : ℝ) : EReal) * frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam * g s wh)) +
        (ε : EReal) := by
  have _ := hf
  by_contra! hlt
  have hlt_sub : (⨅ (p : Kernel S Wh) (_ : p ∈ tailDistortionSet P f g ε)
      (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
      ((lam⁻¹ : ℝ) : EReal) * frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam * g s wh)) <
      ((∫ z : S × W, f z.1 z.2 ∂P - ε : ℝ) : EReal) := by
    cases hX : (⨅ (p : Kernel S Wh) (_ : p ∈ tailDistortionSet P f g ε)
        (q : Kernel S Wh) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
        ((lam⁻¹ : ℝ) : EReal) * frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam * g s wh)) with
    | bot => exact EReal.bot_lt_coe _
    | top => rw [hX, EReal.top_add_coe] at hlt; exact absurd hlt (not_lt_of_ge le_top)
    | coe r =>
      rw [hX, ← EReal.coe_add, EReal.coe_lt_coe_iff] at hlt
      rw [EReal.coe_lt_coe_iff]; linarith
  simp only [iInf_lt_iff] at hlt_sub
  obtain ⟨p, hp, q, hq, lam, hlam, hlt_pq⟩ := hlt_sub
  obtain ⟨b, hb1, hb2⟩ := EReal.exists_between_coe_real hlt_pq
  have hval_lt : frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam * g s wh) - (0 : ℝ) <
      ((lam * b : ℝ) : EReal) := by
    rw [EReal.coe_zero, sub_zero]
    cases hF : frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam * g s wh) with
    | bot => exact EReal.bot_lt_coe _
    | top =>
      rw [hF, EReal.coe_mul_top_of_pos (inv_pos.2 hlam)] at hb1
      exact absurd hb1 (not_lt_of_ge le_top)
    | coe r =>
      rw [hF, ← EReal.coe_mul, EReal.coe_lt_coe_iff] at hb1
      rw [EReal.coe_lt_coe_iff]
      exact (inv_mul_lt_iff₀ hlam).1 hb1
  have : IsMarkovKernel p := (mem_tailDistortionSet_iff.1 hp).1
  have hvar := frakTEReal_one_lt_variational (klDiv_self P.fst ▸ ENNReal.zero_ne_top) hg
    (mem_tailDistortionSet_iff.1 hp).2.2.2.1 hval_lt
  rw [klDiv_self, ENNReal.toReal_zero, sub_zero, add_zero] at hvar
  have hdist := (mem_tailDistortionSet_iff.1 hp).2.2.2.2
  rw [integral_sub_eq_of_mem_tailDistortionSet hp] at hdist
  have hmul_b := mul_lt_mul_of_pos_left (EReal.coe_lt_coe_iff.1 hb2) hlam
  have hvar' : ∫ z : S × Wh, g z.1 z.2 ∂(P.fst ⊗ₘ p) < ∫ z : S × W, f z.1 z.2 ∂P - ε :=
    lt_of_mul_lt_mul_left (hvar.trans hmul_b) hlam.le
  linarith

/-- **In-expectation Rényi bound** (`th:expectation` Part ii) in `EReal` (`ENNReal.log`), guarded
against `⊤ + ⊥ = ⊥` when $D_\alpha(P \Vert P_S \otimes q) = \infty$. -/
theorem log_expectation_le_of_renyi {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    {α : ℝ} (hα : 1 < α) :
    ENNReal.log (∫⁻ z : S × W, ENNReal.ofReal (f z.1 z.2) ∂P) ≤
      ⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : α / (α - 1) ≤ lam),
        if renyiDiv (ENNReal.ofReal α) P (P.fst ⊗ₘ q) = ⊤ then ⊤
        else ((lam⁻¹ : ℝ) : EReal) *
          ((renyiDiv (ENNReal.ofReal α) P (P.fst ⊗ₘ q) : EReal) +
            ENNReal.log (∫⁻ z : S × W, ENNReal.ofReal (f z.1 z.2) ^ lam ∂(P.fst ⊗ₘ q))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hsub : 0 < α - 1 := sub_pos.2 hα
  refine le_iInf₂ fun q hq ↦ le_iInf₂ fun lam hlam ↦ ?_
  by_cases hD : renyiDiv (ENNReal.ofReal α) P (P.fst ⊗ₘ q) = ⊤
  · simp only [hD, ↓reduceIte]; exact le_top
  simp only [hD, ↓reduceIte]
  let r : ℝ := lam * ((α - 1) / α)
  have hr1 : 1 ≤ r := by
    dsimp [r]; calc 1 = (α / (α - 1)) * ((α - 1) / α) := by field_simp [hα0.ne', hsub.ne']
      _ ≤ lam * ((α - 1) / α) := mul_le_mul_of_nonneg_right hlam (div_pos hsub hα0).le
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  let u : (S × W) → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (f z.1 z.2)
  have hu_meas : Measurable u := hf.ennreal_ofReal
  have hjensen : (∫⁻ z : S × W, u z ∂P) ^ r ≤ ∫⁻ z : S × W, u z ^ r ∂P := by
    rcases hr1.eq_or_lt with h1 | hr_lt
    · rw [← h1]; simp
    have hq_r : r.HolderConjugate (r / (r - 1)) :=
      (Real.holderConjugate_iff_eq_conjExponent hr_lt).2 rfl
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq P hq_r hu_meas.aemeasurable
      (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [ENNReal.one_rpow, lintegral_one, measure_univ, mul_one] at hholder
    have hpow := ENNReal.rpow_le_rpow hholder hr_pos.le
    simp only [Pi.mul_apply, mul_one] at hpow
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hr_pos.ne', ENNReal.rpow_one] at hpow
  have hvar := ennrealLog_lintegral_le_of_renyiDiv_ne_top (μ := P) (ν := P.fst ⊗ₘ q) hα
    ((hu_meas.pow_const r).aemeasurable) hD
  have hr_pow : (fun z : S × W ↦ (u z ^ r) ^ (α / (α - 1))) = fun z : S × W ↦ u z ^ lam := by
    ext z; rw [← ENNReal.rpow_mul]; congr 1; dsimp only [r]; field_simp [hα0.ne', hsub.ne']
  rw [hr_pow] at hvar
  have hlog_le : ((r : ℝ) : EReal) * ENNReal.log (∫⁻ z : S × W, u z ∂P) ≤
      (((α - 1) / α : ℝ) : EReal) *
        ((renyiDiv (ENNReal.ofReal α) P (P.fst ⊗ₘ q) : EReal) +
          ENNReal.log (∫⁻ z : S × W, u z ^ lam ∂(P.fst ⊗ₘ q))) := by
    rw [← ENNReal.log_rpow]; exact (ENNReal.log_monotone hjensen).trans hvar
  have hmul := mul_le_mul_of_nonneg_left hlog_le (EReal.coe_nonneg.2 (inv_nonneg.2 hr_pos.le))
  rw [← mul_assoc, ← EReal.coe_mul, inv_mul_cancel₀ hr_pos.ne', EReal.coe_one, one_mul,
    ← mul_assoc, ← EReal.coe_mul] at hmul
  have hcoef : r⁻¹ * ((α - 1) / α) = lam⁻¹ := by dsimp only [r]; field_simp [hα0.ne', hsub.ne']
  rwa [hcoef] at hmul

/-- Real-logarithm corollary of `log_expectation_le_of_renyi` for nonnegative `P`-integrable `f`
with `0 < ∫ f ∂P`. -/
theorem real_log_expectation_le_of_renyi {S W : Type*}
    [MeasurableSpace S] [MeasurableSpace W]
    (P : Measure (S × W)) [IsProbabilityMeasure P]
    {f : S → W → ℝ} (hf : Measurable (Function.uncurry f))
    (hf0 : ∀ s w, 0 ≤ f s w) (hf_int : Integrable (Function.uncurry f) P)
    (hpos : 0 < ∫ z : S × W, f z.1 z.2 ∂P) {α : ℝ} (hα : 1 < α) :
    (Real.log (∫ z : S × W, f z.1 z.2 ∂P) : EReal) ≤
      ⨅ (q : Kernel S W) (_ : IsMarkovKernel q) (lam : ℝ) (_ : α / (α - 1) ≤ lam),
        if renyiDiv (ENNReal.ofReal α) P (P.fst ⊗ₘ q) = ⊤ then ⊤
        else ((lam⁻¹ : ℝ) : EReal) *
          ((renyiDiv (ENNReal.ofReal α) P (P.fst ⊗ₘ q) : EReal) +
            ENNReal.log (∫⁻ z : S × W, ENNReal.ofReal (f z.1 z.2) ^ lam ∂(P.fst ⊗ₘ q))) := by
  have h := log_expectation_le_of_renyi P hf hα
  have heq : (∫ z : S × W, f z.1 z.2 ∂P) = ∫ z : S × W, Function.uncurry f z ∂P := rfl
  rw [heq, ← ENNReal.log_ofReal_of_pos (heq ▸ hpos),
    ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ fun p ↦ hf0 p.1 p.2)]
  exact h

private lemma measurable_genError_gb {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    {n : ℕ} (μ : Measure Z) [SFinite μ] {ℓ : Z → W → ℝ}
    (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (genError (n := n) μ ℓ)) := by
  have heq : Function.uncurry (genError (n := n) μ ℓ) =
      fun p : (Fin n → Z) × W ↦ popRisk μ ℓ p.2 - empRisk ℓ p.1 p.2 := by
    ext ⟨s, w⟩; exact genError_def μ ℓ s w
  have hpop : Measurable (fun w : W ↦ popRisk μ ℓ w) := by
    simpa only [popRisk_def] using (hℓ.stronglyMeasurable.integral_prod_left (μ := μ)).measurable
  have hemp : Measurable (Function.uncurry (empRisk (n := n) ℓ)) := by
    have heq' : Function.uncurry (empRisk (n := n) ℓ) =
        fun p : (Fin n → Z) × W ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ (p.1 i) p.2 := by
      ext ⟨s, w⟩; exact empRisk_def ℓ s w
    rw [heq']
    have hcoord : ∀ i : Fin n, Measurable (fun p : (Fin n → Z) × W ↦ (p.1 i, p.2)) :=
      fun i ↦ ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ hℓ.comp (hcoord i))
  rw [heq]
  exact (hpop.comp measurable_snd).sub hemp

private lemma integrable_exp_genError_prod_gb {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    {μ : Measure Z} [IsProbabilityMeasure μ] {ℓ : Z → W → ℝ} {σ : ℝ≥0}
    (hℓ : Measurable (Function.uncurry ℓ))
    (hsubG : ∀ w, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (P : Measure (Fin n → Z)) [IsProbabilityMeasure P]
    (hPfst : P = Measure.pi fun _ : Fin n ↦ μ)
    (Q : Measure W) [IsProbabilityMeasure Q] (lam : ℝ) :
    Integrable (fun p : (Fin n → Z) × W ↦ Real.exp (lam * genError μ ℓ p.1 p.2)) (P.prod Q) := by
  have hmeas : StronglyMeasurable
      (fun p : (Fin n → Z) × W ↦ Real.exp (lam * genError μ ℓ p.1 p.2)) :=
    (measurable_const.mul (measurable_genError_gb μ hℓ)).exp.stronglyMeasurable
  rw [integrable_prod_iff' hmeas.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun w ↦ ?_, ?_⟩
  · rw [hPfst]; exact (genError_hasSubgaussianMGF hn (hsubG w)).integrable_exp_mul lam
  · refine Integrable.mono' (integrable_const (Real.exp ((σ : ℝ) ^ 2 / n * lam ^ 2 / 2)))
      (hmeas.norm.prod_swap.integral_prod_right' (ν := P)).aestronglyMeasurable
      (ae_of_all _ fun w ↦ ?_)
    have heq_pos : ∫ s : Fin n → Z, ‖Real.exp (lam * genError μ ℓ s w)‖ ∂P =
        mgf (fun s : Fin n → Z ↦ genError μ ℓ s w) P lam := by
      rw [mgf]; refine integral_congr_ae (ae_of_all _ fun s ↦ ?_)
      dsimp only; rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _), heq_pos, hPfst]
    have hmgf := (genError_hasSubgaussianMGF hn (hsubG w)).mgf_le lam
    simpa [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast] using hmgf

private lemma integrable_genError_of_mutualInfo_ne_top_gb {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {σ : ℝ≥0}
    (hsubG : ∀ w : W, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (hmi : mutualInfo P ≠ ⊤) :
    Integrable (Function.uncurry (genError (n := n) μ ℓ)) P := by
  have hkl : klDiv P (P.fst.prod P.snd) ≠ ⊤ := by rwa [← mutualInfo_def]
  obtain ⟨hνP, hllr⟩ := klDiv_ne_top_iff.1 hkl
  have hexp_pos := integrable_exp_genError_prod_gb hn hℓ hsubG P.fst hPfst P.snd 1
  have hexp_neg := integrable_exp_genError_prod_gb hn hℓ hsubG P.fst hPfst P.snd (-1)
  simp only [one_mul, neg_one_mul] at hexp_pos hexp_neg
  have hf_meas := measurable_genError_gb (n := n) μ hℓ
  have hexp_abs : Integrable (fun x : (Fin n → Z) × W ↦
      Real.exp |Function.uncurry (genError (n := n) μ ℓ) x|) (P.fst.prod P.snd) := by
    refine (hexp_pos.add hexp_neg).mono' hf_meas.norm.exp.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    rcases le_total 0 (Function.uncurry (genError (n := n) μ ℓ) x) with h | h
    · rw [abs_of_nonneg h]; dsimp only [Pi.add_apply, Function.uncurry]
      linarith [Real.exp_pos (-genError μ ℓ x.1 x.2)]
    · rw [abs_of_nonpos h]; dsimp only [Pi.add_apply, Function.uncurry]
      linarith [Real.exp_pos (genError μ ℓ x.1 x.2)]
  have h_abs : Integrable (fun x : (Fin n → Z) × W ↦
      |Function.uncurry (genError (n := n) μ ℓ) x|) P := by
    refine (integrable_toReal_rnDeriv_mul_iff hνP).1 <|
      (((integrable_klFun_rnDeriv_iff hνP).2 hllr).add hexp_abs).mono'
      (((Measure.measurable_rnDeriv P (P.fst.prod P.snd)).ennreal_toReal.mul
        hf_meas.norm).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg (abs_nonneg _))]
    have hfy := TauCeti.mul_sub_exp_sub_one_le_klFun
      (x := (P.rnDeriv (P.fst.prod P.snd) x).toReal) ENNReal.toReal_nonneg
      |Function.uncurry (genError (n := n) μ ℓ) x|
    dsimp only [Pi.add_apply]; linarith
  exact h_abs.mono'
    (hf_meas.aemeasurable.mono_ac hνP).aestronglyMeasurable (ae_of_all _ fun _ ↦ le_rfl)

/-- **Xu–Raginsky mutual-information generalization bound** (`main.tex`, l. 321;
`[xu2017information, Theorem 1]`), recovered from `expectation_le_of_kl` (`th:expectation` Part i)
with $\hat{W} = W$, $p_{\hat{W}|S} = P_{W|S}$, $q_{\hat{W}|S} = P_W$, and $g = f = \mathrm{gen}$. -/
theorem expectation_genError_le_xuRaginsky {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {σ : ℝ≥0}
    (hsubG : ∀ w : W, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (hmi : mutualInfo P ≠ ⊤) :
    ∫ p : (Fin n → Z) × W, genError μ ℓ p.1 p.2 ∂P ≤
      Real.sqrt (2 * (σ : ℝ) ^ 2 * (mutualInfo P).toReal / n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hgen_meas : Measurable (Function.uncurry (genError (n := n) μ ℓ)) :=
    measurable_genError_gb μ hℓ
  have hgen_int : Integrable (Function.uncurry (genError (n := n) μ ℓ)) P :=
    integrable_genError_of_mutualInfo_ne_top_gb hn P hPfst hℓ hsubG hmi
  let S_sp := (Fin n → Z)
  let p_ker : Kernel S_sp W := P.condKernel
  let q_ker : Kernel S_sp W := Kernel.const S_sp P.snd
  have hp_dis : P.fst ⊗ₘ p_ker = P := P.disintegrate P.condKernel
  have hq_prod : P.fst ⊗ₘ q_ker = P.fst.prod P.snd := Measure.compProd_const
  have hp_mem : p_ker ∈ tailDistortionSet P (genError μ ℓ) (genError μ ℓ) 0 := by
    let μ3 : Measure ((S_sp × W) × W) := P ⊗ₘ (p_ker.comap Prod.fst measurable_fst)
    have hfst3 : μ3.map Prod.fst = P := Measure.fst_compProd P _
    have h13 : μ3.map (fun z : (S_sp × W) × W ↦ (z.1.1, z.2)) = P := by
      have hproj : Measurable (fun z : (S_sp × W) × W ↦ (z.1.1, z.2)) :=
        measurable_fst.fst.prodMk measurable_snd
      calc μ3.map (fun z : (S_sp × W) × W ↦ (z.1.1, z.2))
          = P.fst ⊗ₘ p_ker := by
            ext A hA
            rw [Measure.map_apply hproj hA, Measure.compProd_apply (hproj hA),
              Measure.compProd_apply hA, Measure.fst,
              lintegral_map (Kernel.measurable_kernel_prodMk_left hA) measurable_fst]
            exact lintegral_congr fun _ ↦ by rw [Kernel.comap_apply]; rfl
        _ = P := hp_dis
    have hproj13_meas : Measurable (fun z : (S_sp × W) × W ↦ (z.1.1, z.2)) :=
      measurable_fst.fst.prodMk measurable_snd
    have hm1 : Integrable (Function.uncurry (genError (n := n) μ ℓ)) (μ3.map Prod.fst) := by
      rwa [hfst3]
    have hm2 : Integrable (Function.uncurry (genError (n := n) μ ℓ))
        (μ3.map fun z : (S_sp × W) × W ↦ (z.1.1, z.2)) := by rwa [h13]
    have hint1 : Integrable (fun z : (S_sp × W) × W ↦ genError μ ℓ z.1.1 z.1.2) μ3 :=
      (integrable_map_measure hm1.aestronglyMeasurable measurable_fst.aemeasurable).mp hm1
    have hint2 : Integrable (fun z : (S_sp × W) × W ↦ genError μ ℓ z.1.1 z.2) μ3 :=
      (integrable_map_measure hm2.aestronglyMeasurable hproj13_meas.aemeasurable).mp hm2
    have heq1 : ∫ z : (S_sp × W) × W, genError μ ℓ z.1.1 z.1.2 ∂μ3 =
        ∫ z : S_sp × W, genError μ ℓ z.1 z.2 ∂P := by
      calc ∫ z : (S_sp × W) × W, Function.uncurry (genError (n := n) μ ℓ) (Prod.fst z) ∂μ3
          = ∫ z : S_sp × W, Function.uncurry (genError (n := n) μ ℓ) z ∂(μ3.map Prod.fst) :=
            (integral_map measurable_fst.aemeasurable hm1.aestronglyMeasurable).symm
        _ = ∫ z : S_sp × W, genError μ ℓ z.1 z.2 ∂P := by rw [hfst3]; rfl
    have heq2 : ∫ z : (S_sp × W) × W, genError μ ℓ z.1.1 z.2 ∂μ3 =
        ∫ z : S_sp × W, genError μ ℓ z.1 z.2 ∂P := by
      calc ∫ z : (S_sp × W) × W,
              Function.uncurry (genError (n := n) μ ℓ) ((fun q ↦ (q.1.1, q.2)) z) ∂μ3
          = ∫ z : S_sp × W, Function.uncurry (genError (n := n) μ ℓ) z
              ∂(μ3.map fun q ↦ (q.1.1, q.2)) :=
            (integral_map hproj13_meas.aemeasurable hm2.aestronglyMeasurable).symm
        _ = ∫ z : S_sp × W, genError μ ℓ z.1 z.2 ∂P := by rw [h13]; rfl
    have hgen_int' : Integrable (Function.uncurry (genError (n := n) μ ℓ)) (P.fst ⊗ₘ p_ker) := by
      rwa [hp_dis]
    refine mem_tailDistortionSet_iff.mpr
      ⟨inferInstance, hint1.sub hint2, hgen_int, hgen_int', ?_⟩
    change ∫ z : (S_sp × W) × W, (genError μ ℓ z.1.1 z.1.2 - genError μ ℓ z.1.1 z.2) ∂μ3 ≤ 0
    rw [integral_sub hint1 hint2, heq1, heq2, sub_self]
  have hdiv_eq : ∫⁻ s, renyiDiv 1 (p_ker s) (q_ker s) ∂P.fst = mutualInfo P := by
    simp_rw [renyiDiv_one]
    rw [← TauCeti.klDiv_compProd_right, hp_dis, hq_prod, mutualInfo_def]
  have hlam_bound : ∀ lam : ℝ, 0 < lam →
      ∫ p : S_sp × W, genError μ ℓ p.1 p.2 ∂P ≤
        (mutualInfo P).toReal / lam + lam * (σ : ℝ) ^ 2 / (2 * n) := by
    intro lam hlam
    have hkl_exp := expectation_le_of_kl P hgen_meas hgen_meas 0
    have hinf_le :
        (⨅ (p : Kernel S_sp W) (_ : p ∈ tailDistortionSet P (genError μ ℓ) (genError μ ℓ) 0)
          (q : Kernel S_sp W) (_ : IsMarkovKernel q) (lam' : ℝ) (_ : 0 < lam'),
          ((lam'⁻¹ : ℝ) : EReal) *
            frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam' * genError μ ℓ s wh)) ≤
        ((lam⁻¹ : ℝ) : EReal) *
          frakTEReal 1 P.fst P.fst p_ker q_ker (fun s wh ↦ lam * genError μ ℓ s wh) :=
      iInf_le_of_le p_ker (iInf_le_of_le hp_mem (iInf_le_of_le q_ker
        (iInf_le_of_le inferInstance (iInf_le_of_le lam (iInf_le_of_le hlam le_rfl)))))
    have hbound_er := hkl_exp.trans (add_le_add hinf_le (le_refl ((0 : ℝ) : EReal)))
    rw [EReal.coe_zero, add_zero, frakTEReal_of_ne_top _ (hdiv_eq ▸ hmi), hdiv_eq] at hbound_er
    have hint_exp := integrable_exp_genError_prod_gb hn hℓ hsubG P.fst hPfst P.snd lam
    have hexp_eq : (fun x : S_sp × W ↦ EReal.exp ((lam * genError μ ℓ x.1 x.2 : ℝ) : EReal)) =
        fun x ↦ ENNReal.ofReal (Real.exp (lam * genError μ ℓ x.1 x.2)) := by
      ext x; rw [EReal.exp_coe]
    have hlog_le :
        ENNReal.log (∫⁻ x : S_sp × W, EReal.exp ((lam * genError μ ℓ x.1 x.2 : ℝ) : EReal)
            ∂(P.fst ⊗ₘ q_ker)) ≤
          ((lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) : ℝ) : EReal) := by
      rw [hq_prod, hexp_eq,
        ← ofReal_integral_eq_lintegral_ofReal hint_exp (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.log_ofReal_of_pos (integral_exp_pos hint_exp), EReal.coe_le_coe_iff]
      have hswap : ∫ p : S_sp × W, Real.exp (lam * genError μ ℓ p.1 p.2) ∂(P.fst.prod P.snd) =
          ∫ w : W, ∫ s : S_sp, Real.exp (lam * genError μ ℓ s w) ∂P.fst ∂P.snd :=
        integral_prod_symm _ hint_exp
      have hpt : ∀ w : W, ∫ s : S_sp, Real.exp (lam * genError μ ℓ s w) ∂P.fst ≤
          Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) := fun w ↦ by
        rw [hPfst]
        have hmgf := (genError_hasSubgaussianMGF hn (hsubG w)).mgf_le lam
        rw [mgf] at hmgf
        have hpar : (((σ ^ 2 / (n : ℝ≥0) : ℝ≥0) : ℝ) * lam ^ 2 / 2) =
            lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n) := by
          rw [NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]; ring
        rwa [hpar] at hmgf
      have hInt_bound : ∫ w : W, ∫ s : S_sp, Real.exp (lam * genError μ ℓ s w) ∂P.fst ∂P.snd ≤
          Real.exp (lam ^ 2 * (σ : ℝ) ^ 2 / (2 * n)) := by
        simpa [integral_const, probReal_univ] using
          integral_mono_ae hint_exp.integral_prod_right (integrable_const _) (ae_of_all _ hpt)
      rw [hswap]
      exact (Real.log_le_log (hswap ▸ integral_exp_pos hint_exp) hInt_bound).trans
        (by rw [Real.log_exp])
    have hmul_le := mul_le_mul_of_nonneg_left
      (add_le_add (le_refl ((mutualInfo P : ℝ≥0∞) : EReal)) hlog_le)
      (EReal.coe_nonneg.2 (inv_nonneg.2 hlam.le))
    have hfin := hbound_er.trans hmul_le
    rw [← ENNReal.ofReal_toReal hmi, EReal.coe_ennreal_ofReal,
      max_eq_left ENNReal.toReal_nonneg, ← EReal.coe_add, ← EReal.coe_mul,
      EReal.coe_le_coe_iff] at hfin
    refine hfin.trans_eq ?_
    field_simp [hlam.ne', hn_pos.ne']
  by_cases hσ0 : (σ : ℝ) = 0
  · rw [hσ0, zero_pow two_ne_zero, mul_zero, zero_mul, zero_div, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    let lam : ℝ := ((mutualInfo P).toReal + 1) / η
    have hlam_pos : 0 < lam := div_pos (by linarith [ENNReal.toReal_nonneg (a := mutualInfo P)]) hη
    have hb := hlam_bound lam hlam_pos
    rw [hσ0, zero_pow two_ne_zero, mul_zero, zero_div, add_zero] at hb
    refine hb.trans ?_
    have hle1 : (mutualInfo P).toReal ≤ (mutualInfo P).toReal + 1 := by linarith
    have hdiv_le : (mutualInfo P).toReal / lam ≤ η := by
      dsimp only [lam]
      rw [div_div_eq_mul_div, div_le_iff₀
        (by linarith [ENNReal.toReal_nonneg (a := mutualInfo P)] : 0 < (mutualInfo P).toReal + 1)]
      nlinarith [hη.le]
    exact hdiv_le
  have hσ_pos : 0 < (σ : ℝ) := lt_of_le_of_ne σ.coe_nonneg (Ne.symm hσ0)
  by_cases hmi0 : (mutualInfo P).toReal = 0
  · rw [hmi0, mul_zero, zero_div, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    let lam : ℝ := 2 * n * η / (σ : ℝ) ^ 2
    have hlam_pos : 0 < lam := by positivity
    have hb := hlam_bound lam hlam_pos
    rw [hmi0, zero_div, zero_add] at hb
    refine hb.trans_eq ?_
    dsimp only [lam]; field_simp [hσ_pos.ne', hn_pos.ne']
  have hmi_pos : 0 < (mutualInfo P).toReal :=
    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hmi0)
  let lam : ℝ := Real.sqrt (2 * n * (mutualInfo P).toReal / (σ : ℝ) ^ 2)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  refine (hlam_bound lam hlam_pos).trans_eq ?_
  have hlam_sq : lam ^ 2 = 2 * n * (mutualInfo P).toReal / (σ : ℝ) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hrhs_pos : 0 ≤ 2 * (σ : ℝ) ^ 2 * (mutualInfo P).toReal / n := by positivity
  have hprod_eq : ((mutualInfo P).toReal / lam + lam * (σ : ℝ) ^ 2 / (2 * n)) ^ 2 =
      2 * (σ : ℝ) ^ 2 * (mutualInfo P).toReal / n := by
    have hcross : 2 * ((mutualInfo P).toReal / lam) * (lam * (σ : ℝ) ^ 2 / (2 * n)) =
        (σ : ℝ) ^ 2 * (mutualInfo P).toReal / n := by
      field_simp [hlam_pos.ne', hn_pos.ne']
    have hsq1 : ((mutualInfo P).toReal / lam) ^ 2 =
        (σ : ℝ) ^ 2 * (mutualInfo P).toReal / (2 * n) := by
      rw [div_pow, hlam_sq]
      field_simp [hσ_pos.ne', hn_pos.ne', hmi_pos.ne']
    have hsq2 : (lam * (σ : ℝ) ^ 2 / (2 * n)) ^ 2 =
        (σ : ℝ) ^ 2 * (mutualInfo P).toReal / (2 * n) := by
      rw [div_pow, mul_pow, hlam_sq]
      field_simp [hσ_pos.ne', hn_pos.ne']
    calc ((mutualInfo P).toReal / lam + lam * (σ : ℝ) ^ 2 / (2 * n)) ^ 2
        = ((mutualInfo P).toReal / lam) ^ 2 + (lam * (σ : ℝ) ^ 2 / (2 * n)) ^ 2 +
            2 * ((mutualInfo P).toReal / lam) * (lam * (σ : ℝ) ^ 2 / (2 * n)) := by ring
      _ = 2 * (σ : ℝ) ^ 2 * (mutualInfo P).toReal / n := by rw [hsq1, hsq2, hcross]; ring
  have hnn : 0 ≤ (mutualInfo P).toReal / lam + lam * (σ : ℝ) ^ 2 / (2 * n) := by positivity
  rw [← hprod_eq, Real.sqrt_sq hnn]

/-- **Two-sided Xu–Raginsky mutual-information generalization bound** (`main.tex`, l. 321;
`[xu2017information, Theorem 1]`), recovered from `expectation_le_of_kl` with both
$f = g = \mathrm{gen}$ and $f = g = -\mathrm{gen}$:
`|\mathbb{E}_{P_{S,W}}[\mathrm{gen}(S, W)]| \le \sqrt{2 \sigma^2 I(S; W) / n}`. -/
theorem abs_expectation_genError_le_xuRaginsky {Z W : Type*}
    [MeasurableSpace Z] [MeasurableSpace W] [StandardBorelSpace W] [Nonempty W]
    {n : ℕ} (hn : 1 ≤ n)
    (P : Measure ((Fin n → Z) × W)) [IsProbabilityMeasure P]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    (hPfst : P.fst = Measure.pi fun _ : Fin n ↦ μ)
    {ℓ : Z → W → ℝ} (hℓ : Measurable (Function.uncurry ℓ))
    {σ : ℝ≥0}
    (hsubG : ∀ w : W, HasSubgaussianMGF (fun z ↦ ℓ z w - popRisk μ ℓ w) (σ ^ 2) μ)
    (hmi : mutualInfo P ≠ ⊤) :
    |∫ p : (Fin n → Z) × W, genError μ ℓ p.1 p.2 ∂P| ≤
      Real.sqrt (2 * (σ : ℝ) ^ 2 * (mutualInfo P).toReal / n) := by
  have hpos := expectation_genError_le_xuRaginsky hn P hPfst hℓ hsubG hmi
  have hℓ_neg : Measurable (Function.uncurry (fun z w ↦ -ℓ z w)) := hℓ.neg
  have hpop_neg : ∀ w, popRisk μ (fun z w ↦ -ℓ z w) w = -popRisk μ ℓ w := fun w ↦ by
    simp only [popRisk_def, integral_neg]
  have hsubG_neg : ∀ w : W,
      HasSubgaussianMGF (fun z ↦ -ℓ z w - popRisk μ (fun z w ↦ -ℓ z w) w) (σ ^ 2) μ := by
    intro w
    have heq : (fun z ↦ -ℓ z w - popRisk μ (fun z w ↦ -ℓ z w) w) =
        fun z ↦ -(ℓ z w - popRisk μ ℓ w) := by
      ext z; rw [hpop_neg w]; ring
    rw [heq]
    exact (hsubG w).neg
  have hneg := expectation_genError_le_xuRaginsky hn P hPfst hℓ_neg hsubG_neg hmi
  have hgen_neg : (fun p : (Fin n → Z) × W ↦ genError μ (fun z w ↦ -ℓ z w) p.1 p.2) =
      fun p : (Fin n → Z) × W ↦ -genError μ ℓ p.1 p.2 := by
    ext ⟨s, w⟩
    rw [genError_def, genError_def, hpop_neg w, empRisk_def, empRisk_def]
    simp only [Finset.sum_neg_distrib, mul_neg]
    ring
  rw [hgen_neg, integral_neg] at hneg
  exact abs_le.mpr ⟨by linarith, hpos⟩

end ExpectationBounds

section Witnesses

private lemma bool_uniform_prod_condKernel :
    (uniformBoolMeasure.prod uniformBoolMeasure).condKernel =ᵐ[uniformBoolMeasure]
      Kernel.const Bool uniformBoolMeasure := by
  have hprod : uniformBoolMeasure ⊗ₘ Kernel.const Bool uniformBoolMeasure =
      uniformBoolMeasure.prod uniformBoolMeasure := Measure.compProd_const
  simpa only [hprod] using
    condKernel_compProd uniformBoolMeasure (Kernel.const Bool uniformBoolMeasure)

private lemma bool_uniform_prod_singleton (a b : Bool) :
    (uniformBoolMeasure.prod uniformBoolMeasure) {(a, b)} = (4 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformBoolMeasure_singleton,
    uniformBoolMeasure_singleton, ← ENNReal.mul_inv (by simp) (by simp)]
  norm_num

private lemma bool_klDiv_diag_uniform_prod (ν : Measure (Bool × Bool))
    [IsProbabilityMeasure ν] (hdiag : ∀ᵐ p ∂ν, p.1 = p.2) :
    klDiv ν (ν.fst.prod uniformBoolMeasure) = ENNReal.ofReal (Real.log 2) := by
  classical
  have h0_off : ∀ a b : Bool, a ≠ b → ν {(a, b)} = 0 := fun a b hab ↦
    measure_mono_null (fun p hp ↦ by simp_all) (ae_iff.1 hdiag)
  have hfst_eq : ∀ b : Bool, ν.fst {b} = ν {(b, b)} := fun b ↦ by
    rw [Measure.fst_apply MeasurableSet.of_discrete]
    have huniv : Prod.fst ⁻¹' {b} = {(b, b)} ∪ {(b, !b)} := by
      ext ⟨x, y⟩; cases x <;> cases y <;> cases b <;> simp
    rw [huniv, measure_union (by simp) MeasurableSet.of_discrete,
      h0_off b (!b) (by cases b <;> simp), add_zero]
  have hμ_sing : ∀ p : Bool × Bool, (ν.fst.prod uniformBoolMeasure) {p} =
      ν {(p.1, p.1)} * (2 : ℝ≥0∞)⁻¹ := fun ⟨a, b⟩ ↦ by
    rw [← Set.singleton_prod_singleton, Measure.prod_prod, hfst_eq a, uniformBoolMeasure_singleton]
  have hac : ν ≪ ν.fst.prod uniformBoolMeasure := Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
    have hpt : ∀ p ∈ A, ν {p} = 0 := fun ⟨a, b⟩ hp ↦ by
      by_cases hab : a = b
      · subst hab
        have h0 := measure_mono_null (Set.singleton_subset_iff.2 hp) hA
        rw [hμ_sing (a, a), mul_eq_zero] at h0
        exact h0.resolve_right (by simp)
      · exact h0_off a b hab
    have hs : (↑(Finset.univ.filter (· ∈ A)) : Set (Bool × Bool)) = A := by ext p; simp
    have hsum : ν A = ∑ p ∈ Finset.univ.filter (· ∈ A), ν {p} := by
      rw [sum_measure_singleton, hs]
    rw [hsum, Finset.sum_eq_zero fun p hp ↦ hpt p (Finset.mem_filter.1 hp).2]
  rw [klDiv_of_ac_of_integrable hac Integrable.of_finite,
    integral_fintype (f := llr ν (ν.fst.prod uniformBoolMeasure)) Integrable.of_finite,
    probReal_univ, probReal_univ, add_sub_cancel_right]
  have hsum : ∑ p : Bool × Bool, ν.real {p} • llr ν (ν.fst.prod uniformBoolMeasure) p =
      Real.log 2 := by
    have hterm : ∀ p : Bool × Bool,
        ν.real {p} • llr ν (ν.fst.prod uniformBoolMeasure) p = ν.real {p} * Real.log 2 := by
      rintro ⟨a, b⟩
      simp only [smul_eq_mul]
      by_cases hab : a = b
      · subst hab
        by_cases h0 : ν {(a, a)} = 0
        · simp [Measure.real, h0]
        · have hμ_ne : (ν.fst.prod uniformBoolMeasure) {(a, a)} ≠ 0 := by
            rw [hμ_sing (a, a)]; exact mul_ne_zero h0 (by simp)
          simp only [llr]
          rw [Measure.rnDeriv_eq_measure_singleton_div hμ_ne (measure_ne_top _ _),
            ENNReal.toReal_div]
          have hne : ν.real {(a, a)} ≠ 0 := (ENNReal.toReal_pos h0 (measure_ne_top ν _)).ne'
          have hμr : ((ν.fst.prod uniformBoolMeasure) {(a, a)}).toReal = ν.real {(a, a)} * 2⁻¹ := by
            rw [hμ_sing (a, a), ENNReal.toReal_mul, ENNReal.toReal_inv]
            change ν.real {(a, a)} * ((2 : ℝ≥0∞).toReal)⁻¹ = _
            norm_num
          rw [hμr]
          change ν.real {(a, a)} * Real.log (ν.real {(a, a)} / (ν.real {(a, a)} * 2⁻¹)) = _
          rw [div_mul_eq_div_div, div_self hne, one_div, inv_inv]
      · simp [Measure.real, h0_off a b hab]
    simp_rw [hterm, ← Finset.sum_mul]
    have htot : ∑ p : Bool × Bool, ν.real {p} = 1 := by
      simp only [Measure.real, ← ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top ν _),
        sum_measure_singleton, Finset.coe_univ, measure_univ, ENNReal.toReal_one]
    rw [htot, one_mul]
  rw [hsum]

/-- **Guard-sharpness for `Real.log 0 = 0`**: on `Bool × Bool`, with `Δ ≡ 0` and `f ≡ 1 / 2`,
the guarded Part ii infimum evaluates to `⊤` and cannot falsely pass `≤ Real.log (1 / 2)`. -/
theorem guard_sharpness_delta_zero_generalTail :
    let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
    let f : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
    let Δ : Bool → Bool → ℝ := fun _ _ ↦ 0
    let ν : ProbabilityMeasure (Bool × Bool) := ⟨P, inferInstance⟩
    (ν : Measure (Bool × Bool)) ∈ fDeltaSet P (1 / 2) f Δ ∧
      ¬ (⨅ (q : Kernel Bool Bool) (_ : IsMarkovKernel q) (lam : ℝ) (_ : (2 : ℝ) / (2 - 1) ≤ lam)
          (_ : ∀ᵐ s ∂(ν : Measure (Bool × Bool)).fst,
            0 < ∫ w, Δ s w ∂((ν : Measure (Bool × Bool)).condKernel s))
          (_ : Integrable (Function.uncurry Δ) (ν : Measure (Bool × Bool)))
          (_ : Integrable (fun s ↦
            Real.log (∫ w, Δ s w ∂((ν : Measure (Bool × Bool)).condKernel s)))
            (ν : Measure (Bool × Bool)).fst),
          frakTRpowEReal (ENNReal.ofReal 2) P.fst (ν : Measure (Bool × Bool)).fst
              (ν : Measure (Bool × Bool)).condKernel q f lam -
            ((klDiv (ν : Measure (Bool × Bool))
              ((ν : Measure (Bool × Bool)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
            ((lam * ∫ s, Real.log (∫ w, Δ s w ∂((ν : Measure (Bool × Bool)).condKernel s))
              ∂(ν : Measure (Bool × Bool)).fst : ℝ) : EReal)) ≤
        (Real.log (1 / 2) : EReal) := by
  intro P f Δ ν
  refine ⟨mem_fDeltaSet_iff.mpr ⟨inferInstance, ?_, ae_of_all _ fun _ ↦ by norm_num [f, Δ]⟩,
      fun hle ↦ ?_⟩
  · change (klDiv P P : EReal) ≤ _
    rw [klDiv_self]
    change ((0 : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff]
    norm_num
    exact Real.log_nonneg one_le_two
  · have htop : (⨅ (q : Kernel Bool Bool) (_ : IsMarkovKernel q) (lam : ℝ)
        (_ : (2 : ℝ) / (2 - 1) ≤ lam)
        (_ : ∀ᵐ s ∂(ν : Measure (Bool × Bool)).fst,
          0 < ∫ w, Δ s w ∂((ν : Measure (Bool × Bool)).condKernel s))
        (_ : Integrable (Function.uncurry Δ) (ν : Measure (Bool × Bool)))
        (_ : Integrable (fun s ↦
          Real.log (∫ w, Δ s w ∂((ν : Measure (Bool × Bool)).condKernel s)))
          (ν : Measure (Bool × Bool)).fst),
        frakTRpowEReal (ENNReal.ofReal 2) P.fst (ν : Measure (Bool × Bool)).fst
            (ν : Measure (Bool × Bool)).condKernel q f lam -
          ((klDiv (ν : Measure (Bool × Bool))
            ((ν : Measure (Bool × Bool)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * ∫ s, Real.log (∫ w, Δ s w ∂((ν : Measure (Bool × Bool)).condKernel s))
            ∂(ν : Measure (Bool × Bool)).fst : ℝ) : EReal)) = ⊤ := by
      refine eq_top_iff.2 (le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun lam ↦ le_iInf fun _ ↦
        le_iInf fun hpos ↦ ?_)
      exfalso; obtain ⟨s, hs⟩ := hpos.exists; simp [Δ] at hs
    rw [htop] at hle
    exact (EReal.coe_lt_top (Real.log (1 / 2))).not_ge hle

/-- Telescoping probability measure on `ℕ` assigning mass `1 / ((k + 1) * (k + 2))` to `k`. -/
noncomputable def telescopingNatMeasure : Measure ℕ :=
  Measure.sum fun k : ℕ ↦ ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac k

/-- Definitional unfolding of `telescopingNatMeasure`. -/
theorem telescopingNatMeasure_def :
    telescopingNatMeasure =
      Measure.sum fun k : ℕ ↦
        ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) • Measure.dirac k := (rfl)

/-- `telescopingNatMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureTelescopingNatMeasure :
    IsProbabilityMeasure telescopingNatMeasure := by
  refine ⟨?_⟩
  have hpartial : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) =
      1 - 1 / ((N : ℝ) + 1) := by
    intro N; induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]; push_cast
      have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
  have htsum_real : HasSum (fun k : ℕ ↦ 1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity)]
    simp_rw [hpartial]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  rw [telescopingNatMeasure, Measure.sum_apply _ MeasurableSet.univ]
  simp only [smul_apply, smul_eq_mul, measure_univ, mul_one]
  conv_rhs => rw [← ENNReal.ofReal_one, ← htsum_real.tsum_eq]
  exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) htsum_real.summable).symm

/-- **Guard-sharpness for `⊤ - ⊤ = ⊥`**: on `ℕ × Bool` with telescoping probability measure
$P(\{k\} \times \{b\}) = \frac{1}{2(k+1)(k+2)}$, `Δ(k, _) = exp (k + 1)`, and
`f(k, _) = 2 * exp (k + 1)`, `log ∫ Δ` is not integrable, so the guarded infimum evaluates to `⊤`
and cannot falsely pass `≤ Real.log (1 / 2)`. -/
theorem guard_sharpness_nonintegrable_generalTail :
    let P : Measure (ℕ × Bool) := telescopingNatMeasure.prod uniformBoolMeasure
    let f : ℕ → Bool → ℝ := fun k _ ↦ 2 * Real.exp ((k : ℝ) + 1)
    let Δ : ℕ → Bool → ℝ := fun k _ ↦ Real.exp ((k : ℝ) + 1)
    P {p : ℕ × Bool | Δ p.1 p.2 < f p.1 p.2} = 1 ∧
      ∃ ν : ProbabilityMeasure (ℕ × Bool), (ν : Measure (ℕ × Bool)) ∈ fDeltaSet P (1 / 2) f Δ ∧
        ¬ (⨅ (q : Kernel ℕ Bool) (_ : IsMarkovKernel q) (lam : ℝ) (_ : (2 : ℝ) / (2 - 1) ≤ lam)
            (_ : ∀ᵐ s ∂(ν : Measure (ℕ × Bool)).fst,
              0 < ∫ b, Δ s b ∂((ν : Measure (ℕ × Bool)).condKernel s))
            (_ : Integrable (Function.uncurry Δ) (ν : Measure (ℕ × Bool)))
            (_ : Integrable (fun s ↦
              Real.log (∫ b, Δ s b ∂((ν : Measure (ℕ × Bool)).condKernel s)))
              (ν : Measure (ℕ × Bool)).fst),
            frakTRpowEReal (ENNReal.ofReal 2) P.fst (ν : Measure (ℕ × Bool)).fst
                (ν : Measure (ℕ × Bool)).condKernel q f lam -
              ((klDiv (ν : Measure (ℕ × Bool))
                ((ν : Measure (ℕ × Bool)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
              ((lam * ∫ s, Real.log (∫ b, Δ s b ∂((ν : Measure (ℕ × Bool)).condKernel s))
                ∂(ν : Measure (ℕ × Bool)).fst : ℝ) : EReal)) ≤
          (Real.log (1 / 2) : EReal) := by
  intro P f Δ
  have hP_all : P {p : ℕ × Bool | Δ p.1 p.2 < f p.1 p.2} = 1 := by
    have huniv : {p : ℕ × Bool | Δ p.1 p.2 < f p.1 p.2} = Set.univ := by
      ext ⟨k, _⟩; simp [f, Δ, Real.exp_pos]
    rw [huniv, measure_univ]
  let ν₀ : ProbabilityMeasure (ℕ × Bool) := ⟨P, inferInstance⟩
  refine ⟨hP_all, ν₀, mem_fDeltaSet_iff.mpr ⟨inferInstance, ?_,
    ae_of_all _ fun ⟨k, _⟩ ↦ by simp [f, Δ, Real.exp_pos]⟩, fun hle ↦ ?_⟩
  · change (klDiv P P : EReal) ≤ _
    rw [klDiv_self]
    change ((0 : ℝ) : EReal) ≤ _
    rw [EReal.coe_le_coe_iff]
    norm_num
    exact Real.log_nonneg one_le_two
  · have htop : (⨅ (q : Kernel ℕ Bool) (_ : IsMarkovKernel q) (lam : ℝ)
        (_ : (2 : ℝ) / (2 - 1) ≤ lam)
        (_ : ∀ᵐ s ∂(ν₀ : Measure (ℕ × Bool)).fst,
          0 < ∫ b, Δ s b ∂((ν₀ : Measure (ℕ × Bool)).condKernel s))
        (_ : Integrable (Function.uncurry Δ) (ν₀ : Measure (ℕ × Bool)))
        (_ : Integrable (fun s ↦
          Real.log (∫ b, Δ s b ∂((ν₀ : Measure (ℕ × Bool)).condKernel s)))
          (ν₀ : Measure (ℕ × Bool)).fst),
        frakTRpowEReal (ENNReal.ofReal 2) P.fst (ν₀ : Measure (ℕ × Bool)).fst
            (ν₀ : Measure (ℕ × Bool)).condKernel q f lam -
          ((klDiv (ν₀ : Measure (ℕ × Bool))
            ((ν₀ : Measure (ℕ × Bool)).fst ⊗ₘ P.condKernel) : ℝ≥0∞) : EReal) -
          ((lam * ∫ s, Real.log (∫ b, Δ s b ∂((ν₀ : Measure (ℕ × Bool)).condKernel s))
            ∂(ν₀ : Measure (ℕ × Bool)).fst : ℝ) : EReal)) = ⊤ := by
      refine eq_top_iff.2 (le_iInf fun q ↦ le_iInf fun _ ↦ le_iInf fun lam ↦ le_iInf fun _ ↦
        le_iInf fun _ ↦ le_iInf fun _ ↦ le_iInf fun hlog_int ↦ ?_)
      exfalso
      have hlog_S : Integrable (fun k : ℕ ↦ (k : ℝ) + 1) telescopingNatMeasure := by
        change Integrable (fun s ↦ Real.log (∫ b, Δ s b ∂(P.condKernel s))) P.fst at hlog_int
        rw [Measure.fst_prod] at hlog_int
        refine hlog_int.congr (ae_of_all _ fun k ↦ ?_)
        dsimp only [Δ]
        rw [integral_const, probReal_univ, smul_eq_mul, one_mul, Real.log_exp]
      have hsum_bd : Summable fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2) := by
        have hsingle : ∀ k : ℕ, telescopingNatMeasure {k} =
            ENNReal.ofReal (1 / (((k : ℝ) + 1) * ((k : ℝ) + 2))) := fun k ↦ by
          rw [telescopingNatMeasure, Measure.sum_apply _ (MeasurableSet.singleton k)]
          simp only [smul_apply, smul_eq_mul]
          rw [tsum_eq_single k (fun j hj ↦ by
            simp [Measure.dirac_apply' _ (MeasurableSet.singleton k), hj])]
          simp [Measure.dirac_apply' _ (MeasurableSet.singleton k)]
        refine summable_of_sum_le (c := ∫ k, ((k : ℝ) + 1) ∂telescopingNatMeasure)
          (fun _ ↦ by positivity) fun F ↦ ?_
        have hF : ∑ k ∈ F, (1 : ℝ) / ((k : ℝ) + 2) =
            ∫ k in F, ((k : ℝ) + 1) ∂telescopingNatMeasure := by
          rw [MeasureTheory.setIntegral_finset (μ := telescopingNatMeasure) F hlog_S.integrableOn]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Measure.real, hsingle k, ENNReal.toReal_ofReal (by positivity)]
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          simp only [smul_eq_mul]; field_simp [hk1]
        rw [hF]
        exact setIntegral_le_integral hlog_S (ae_of_all _ fun k ↦ by positivity)
      have hharm : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := by
        rw [← summable_nat_add_iff 1]
        refine hsum_bd.congr_cofinite (Filter.Eventually.of_forall fun k ↦ ?_)
        push_cast; simp only [one_div]; ring_nf
      have hnat : Summable fun k : ℕ ↦ ((k : ℝ)⁻¹) := (summable_nat_add_iff 1).1 hharm
      exact Real.not_summable_natCast_inv hnat
    rw [htop] at hle
    exact (EReal.coe_lt_top (Real.log (1 / 2))).not_ge hle

/-- **Joint `[Nontrivial Bool]` non-vacuity witness** exercising the main theorems in
`GeneralTailBounds` and `GeneralBounds` on non-Dirac `Bool` measures and non-constant functions,
including non-empty `fDeltaSet` equality witnesses (`prob_le_of_cond_renyi_kl`), positive tail
probability witnesses (`prob_le_of_cond_renyi_alpha`, `prob_le_of_lossless_kl`,
`prob_le_of_lossless_kl_llr`, `prob_le_of_cond_renyi_alpha_with_rand`), a Bégin-style non-vacuous
`prob_forall_expectation_le_of_alpha` witness, `th:expectation` bounds, and the recovered
Xu–Raginsky bound `abs_expectation_genError_le_xuRaginsky`. -/
theorem exists_nontrivial_generalBounds_witness :
    Nontrivial Bool ∧
      (let P : Measure (Bool × Bool) := uniformBoolMeasure.prod uniformBoolMeasure
       let f₁ : Bool → Bool → ℝ := fun s w ↦ if s = w then 2 else 0
       let Δ₁ : Bool → Bool → ℝ := fun _ _ ↦ 1
       let f₂ : Bool → Bool → ℝ := fun s w ↦ if s ∧ w then 2 else 0
       let f₃ : Bool → Bool → ℝ := fun s w ↦ if s = w then 2 else 1
       let Δ_b : Bool → ProbabilityMeasure Bool → ℝ := fun _ π ↦
         Real.exp ((1 / 2 : ℝ) * ((renyiDiv (ENNReal.ofReal 2) (π : Measure Bool)
           uniformBoolMeasure).toReal + Real.log (5 / 2) + Real.log 2))
       let P_xu : Measure ((Fin 1 → Bool) × Bool) :=
         (Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure).map fun s ↦ (s, s 0)
       0 < P {p : Bool × Bool | Δ₁ p.1 p.2 < f₁ p.1 p.2} ∧
       diagonalBoolMeasure ∈ fDeltaSet P (1 / 2) f₁ Δ₁ ∧
       P {p : Bool × Bool | Δ₁ p.1 p.2 < f₁ p.1 p.2} ≤ ENNReal.ofReal (1 / 2) ∧
       0 < P {p : Bool × Bool | Δ₁ p.1 p.2 < f₂ p.1 p.2} ∧
       P {p : Bool × Bool | Δ₁ p.1 p.2 < f₂ p.1 p.2} ≤ ENNReal.ofReal (1 / 2) ∧
       uniformBoolMeasure {s : Bool | ∃ π : ProbabilityMeasure Bool,
         Δ_b s π < ∫ w, f₃ s w ∂(π : Measure Bool)} ≤ ENNReal.ofReal (1 / 2) ∧
       (∫ z : Bool × Bool, f₃ z.1 z.2 ∂P = 3 / 2) ∧
       ((∫ z : Bool × Bool, f₃ z.1 z.2 ∂P : ℝ) : EReal) ≤
         (⨅ (p : Kernel Bool Bool) (_ : p ∈ tailDistortionSet P f₃ f₃ 0)
           (q : Kernel Bool Bool) (_ : IsMarkovKernel q) (lam : ℝ) (_ : 0 < lam),
           ((lam⁻¹ : ℝ) : EReal) * frakTEReal 1 P.fst P.fst p q (fun s wh ↦ lam * f₃ s wh)) +
           (0 : EReal) ∧
       (Real.log (∫ z : Bool × Bool, f₃ z.1 z.2 ∂P) : EReal) ≤
         (⨅ (q : Kernel Bool Bool) (_ : IsMarkovKernel q) (lam : ℝ) (_ : (2 : ℝ) / (2 - 1) ≤ lam),
           if renyiDiv (ENNReal.ofReal 2) P (P.fst ⊗ₘ q) = ⊤ then ⊤
           else ((lam⁻¹ : ℝ) : EReal) *
             ((renyiDiv (ENNReal.ofReal 2) P (P.fst ⊗ₘ q) : EReal) +
               ENNReal.log
                 (∫⁻ z : Bool × Bool, ENNReal.ofReal (f₃ z.1 z.2) ^ lam ∂(P.fst ⊗ₘ q)))) ∧
       0 < mutualInfo P_xu ∧
       mutualInfo P_xu ≠ ⊤ ∧
       |∫ p : (Fin 1 → Bool) × Bool, genError uniformBoolMeasure f₃ p.1 p.2 ∂P_xu| = 1 / 2 ∧
       |∫ p : (Fin 1 → Bool) × Bool, genError uniformBoolMeasure f₃ p.1 p.2 ∂P_xu| ≤
         Real.sqrt (2 * ((1 / 2 : ℝ≥0) : ℝ) ^ 2 * (mutualInfo P_xu).toReal / 1)) := by
  refine ⟨inferInstance, ?_⟩
  intro P f₁ Δ₁ f₂ f₃ Δ_b P_xu
  have hP_diag : P {p : Bool × Bool | Δ₁ p.1 p.2 < f₁ p.1 p.2} = 1 / 2 := by
    have hset : {p : Bool × Bool | Δ₁ p.1 p.2 < f₁ p.1 p.2} =
        {(true, true)} ∪ {(false, false)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> norm_num [f₁, Δ₁]
    rw [hset, measure_union (by simp) MeasurableSet.of_discrete, bool_uniform_prod_singleton,
      bool_uniform_prod_singleton, ← ENNReal.toReal_eq_toReal_iff'
        (ENNReal.add_ne_top.2 ⟨by simp, by simp⟩) (by simp),
      ENNReal.toReal_add (by simp) (by simp)]
    norm_num
  have hP_diag_pos : 0 < P {p : Bool × Bool | Δ₁ p.1 p.2 < f₁ p.1 p.2} := by
    rw [hP_diag]; norm_num
  have hdiag_kl : klDiv diagonalBoolMeasure P = ENNReal.ofReal (Real.log 2) := by
    simpa [mutualInfo_def, fst_diagonalBoolMeasure, snd_diagonalBoolMeasure] using
      mutualInfo_diagonalBoolMeasure
  have hdiag_mem : diagonalBoolMeasure ∈ fDeltaSet P (1 / 2) f₁ Δ₁ := by
    rw [mem_fDeltaSet_iff, hdiag_kl, EReal.coe_ennreal_ofReal,
      max_eq_left (Real.log_nonneg (by norm_num))]
    refine ⟨inferInstance, by norm_num, ?_⟩
    rw [diagonalBoolMeasure_def, ae_map_iff (by fun_prop) MeasurableSet.of_discrete]
    exact ae_of_all _ fun b ↦ by norm_num [f₁, Δ₁]
  have htail1 : P {p : Bool × Bool | Δ₁ p.1 p.2 < f₁ p.1 p.2} ≤ ENNReal.ofReal (1 / 2) := by
    let g₁ : Bool → Bool → ℝ := fun s wh ↦ if s = wh then 1 else 0
    refine prob_le_of_cond_renyi_kl P (g := g₁) Measurable.of_discrete Measurable.of_discrete
      Measurable.of_discrete (δ := 1 / 2) (ε := 0) (by norm_num) fun ν hν ↦ ?_
    let νm : Measure (Bool × Bool) := (ν : Measure (Bool × Bool))
    have hdiag : ∀ᵐ p ∂νm, p.1 = p.2 := by
      filter_upwards [(mem_fDeltaSet_iff.1 hν).2.2] with ⟨a, b⟩ hab
      cases a <;> cases b <;> simp [f₁, Δ₁] at hab ⊢ <;> linarith
    have hmem_dist : Kernel.id ∈ tailDistortionSet νm Δ₁ g₁ 0 := by
      refine mem_tailDistortionSet_iff.mpr
        ⟨inferInstance, Integrable.of_finite, Integrable.of_finite, Integrable.of_finite, ?_⟩
      let κ_id : Kernel (Bool × Bool) Bool :=
        (Kernel.id : Kernel Bool Bool).comap Prod.fst measurable_fst
      have hμ : ∫ z : (Bool × Bool) × Bool, (Δ₁ z.1.1 z.1.2 - g₁ z.1.1 z.2) ∂(νm ⊗ₘ κ_id) = 0 := by
        rw [Measure.integral_compProd (μ := νm) (κ := κ_id) Integrable.of_finite]
        refine integral_eq_zero_of_ae (hdiag.mono fun ⟨a, b⟩ hab ↦ ?_)
        have hκ : κ_id (a, b) = Measure.dirac a := rfl
        dsimp only [Pi.zero_apply] at hab ⊢
        rw [hκ, integral_dirac _ a]
        simp [Δ₁, g₁, hab]
      exact hμ.le
    refine iInf_le_of_le Kernel.id (iInf_le_of_le hmem_dist (iInf_le_of_le Kernel.id
      (iInf_le_of_le inferInstance (iInf_le_of_le 1 (iInf_le_of_le one_pos ?_)))))
    have hT : frakTEReal 1 P.fst νm.fst Kernel.id Kernel.id (fun s wh ↦ 1 * g₁ s wh) = 1 := by
      have hdiv0 : ∫⁻ s, renyiDiv 1 (Kernel.id s) (Kernel.id s) ∂νm.fst = 0 := by simp
      rw [frakTEReal_of_ne_top _ (by rw [hdiv0]; exact ENNReal.zero_ne_top), hdiv0,
        EReal.coe_ennreal_zero, zero_add]
      have hexp_eq : ∫⁻ x : Bool × Bool, EReal.exp ((1 * g₁ x.1 x.2 : ℝ) : EReal)
          ∂(P.fst ⊗ₘ Kernel.id) = ENNReal.ofReal (Real.exp 1) := by
        have h1 : (fun x : Bool × Bool ↦ EReal.exp ((1 * g₁ x.1 x.2 : ℝ) : EReal)) =
            fun x : Bool × Bool ↦ ENNReal.ofReal (Real.exp (1 * g₁ x.1 x.2)) := by
          ext x; rw [EReal.exp_coe]
        rw [h1, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)]
        congr 1; rw [Measure.integral_compProd Integrable.of_finite]
        have hid : ∀ a : Bool, ∫ b : Bool, Real.exp (if a = b then 1 else 0) ∂Kernel.id a =
            Real.exp 1 := fun a ↦ by
          rw [Kernel.id_apply, integral_dirac _ a]; simp
        simp only [one_mul, g₁, hid, integral_const]
        rw [probReal_univ, smul_eq_mul, one_mul]
      rw [hexp_eq, ENNReal.log_ofReal_of_pos (Real.exp_pos 1), Real.log_exp]; rfl
    have hkl_cond : klDiv νm (νm.fst ⊗ₘ P.condKernel) = ENNReal.ofReal (Real.log 2) := by
      have hkl_full := klDiv_ne_top_of_mem_gDeltaSet (fDeltaSet_subset_gDeltaSet P (1 / 2) f₁ Δ₁ hν)
      have hν_fst_ac : νm.fst ≪ uniformBoolMeasure := by
        have hPfst : P.fst = uniformBoolMeasure := Measure.fst_prod
        exact hPfst ▸ (klDiv_ne_top_iff.1 hkl_full).1.map measurable_fst
      have hcomp_eq : νm.fst ⊗ₘ P.condKernel = νm.fst.prod uniformBoolMeasure := by
        rw [Measure.compProd_congr (hν_fst_ac.ae_le bool_uniform_prod_condKernel),
          Measure.compProd_const]
      rw [hcomp_eq, bool_klDiv_diag_uniform_prod νm hdiag]
    have hΔ_int : ∫ z : Bool × Bool, Δ₁ z.1 z.2 ∂νm = 1 := by simp [Δ₁]
    rw [hT, hkl_cond, hΔ_int, EReal.coe_ennreal_ofReal,
      max_eq_left (Real.log_nonneg (by norm_num)), sub_zero, one_mul,
      ← EReal.coe_one, ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff, one_div,
      Real.log_inv]
    linarith
  have hP_tt : P {p : Bool × Bool | Δ₁ p.1 p.2 < f₂ p.1 p.2} = 1 / 4 := by
    have hset : {p : Bool × Bool | Δ₁ p.1 p.2 < f₂ p.1 p.2} = {(true, true)} := by
      ext ⟨a, b⟩; cases a <;> cases b <;> norm_num [f₂, Δ₁]
    rw [hset, bool_uniform_prod_singleton]; norm_num
  have hP_tt_pos : 0 < P {p : Bool × Bool | Δ₁ p.1 p.2 < f₂ p.1 p.2} := by
    rw [hP_tt]; norm_num
  have h_empty_f2 : ∀ ν : ProbabilityMeasure (Bool × Bool),
      ¬ (ν : Measure (Bool × Bool)) ∈ fDeltaSet P (1 / 2) f₂ Δ₁ := fun ν hν ↦ by
    have h_ae : ∀ᵐ p ∂(ν : Measure (Bool × Bool)), p = (true, true) := by
      filter_upwards [(mem_fDeltaSet_iff.1 hν).2.2] with ⟨a, b⟩ hab
      cases a <;> cases b <;> simp [f₂, Δ₁] at hab ⊢ <;> linarith
    have hν_dirac : (ν : Measure (Bool × Bool)) = Measure.dirac (true, true) := by
      ext A _
      have h1 : (ν : Measure (Bool × Bool)) A = (ν : Measure (Bool × Bool)) (A ∩ {(true, true)}) :=
        (measure_inter_conull (ae_iff.1 h_ae)).symm
      by_cases hmem : (true, true) ∈ A
      · have heq : (ν : Measure (Bool × Bool)) {(true, true)} = 1 := by
          rw [← prob_compl_eq_zero_iff (MeasurableSet.singleton (true, true))]
          exact ae_iff.1 h_ae
        rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_mem hmem,
          Pi.one_apply, h1, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 hmem), heq]
      · rw [Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_of_notMem hmem,
          h1, Set.inter_singleton_eq_empty.2 hmem, measure_empty]
    have hkl := (mem_fDeltaSet_iff.1 hν).2.1
    rw [hν_dirac] at hkl
    have hkl_dirac : klDiv (Measure.dirac (true, true)) P = ENNReal.ofReal (Real.log 4) := by
      have hP_ne : ∀ x : Bool × Bool, P {x} ≠ 0 := fun ⟨a, b⟩ ↦ by
        rw [bool_uniform_prod_singleton]; simp
      rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton hP_ne, probReal_univ, probReal_univ,
        add_sub_cancel_right]
      have hsum : ∑ x : Bool × Bool, (Measure.dirac (true, true)).real {x} *
          Real.log ((Measure.dirac (true, true)).real {x} / P.real {x}) = Real.log 4 := by
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_bool]
        have hPtt : P.real {(true, true)} = 1 / 4 := by
          rw [Measure.real, bool_uniform_prod_singleton, ENNReal.toReal_inv]; norm_num
        have hd_tt : (Measure.dirac (true, true)).real {(true, true)} = 1 := by
          simp [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        have hd_tf : (Measure.dirac (true, true)).real {(true, false)} = 0 := by
          simp [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        have hd_ft : (Measure.dirac (true, true)).real {(false, true)} = 0 := by
          simp [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        have hd_ff : (Measure.dirac (true, true)).real {(false, false)} = 0 := by
          simp [Measure.real, Measure.dirac_apply' _ MeasurableSet.of_discrete]
        rw [hd_tt, hd_tf, hd_ft, hd_ff, hPtt]
        simp only [zero_mul, add_zero, one_mul, one_div, inv_inv]
      rw [hsum]
    rw [hkl_dirac, EReal.coe_ennreal_ofReal, max_eq_left (Real.log_nonneg (by norm_num)),
      EReal.coe_le_coe_iff] at hkl
    have hexp := Real.exp_le_exp.2 hkl
    rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num)] at hexp
    norm_num at hexp
  have htail2_alpha : P {p : Bool × Bool | Δ₁ p.1 p.2 < f₂ p.1 p.2} ≤ ENNReal.ofReal (1 / 2) :=
    prob_le_of_cond_renyi_alpha P Measurable.of_discrete Measurable.of_discrete
      (fun _ _ ↦ by norm_num [Δ₁]) (by norm_num : (1 : ℝ) < 2) (by norm_num)
      fun ν hν ↦ absurd hν (h_empty_f2 ν)
  have hΔb_meas : Measurable (Function.uncurry Δ_b) := by
    let κ_eval : Kernel (Bool × ProbabilityMeasure Bool) Bool :=
      ⟨fun p ↦ (p.2 : Measure Bool), measurable_subtype_coe.comp measurable_snd⟩
    have : IsMarkovKernel κ_eval := ⟨fun p ↦ p.2.prop⟩
    let η_eval : Kernel (Bool × ProbabilityMeasure Bool) Bool :=
      Kernel.const (Bool × ProbabilityMeasure Bool) uniformBoolMeasure
    have hD := Kernel.measurable_renyiDiv κ_eval η_eval (ENNReal.ofReal 2)
    exact ((hD.ennreal_toReal.add measurable_const).add measurable_const |>.const_mul _).exp
  have hbegin : uniformBoolMeasure {s : Bool | ∃ π : ProbabilityMeasure Bool,
      Δ_b s π < ∫ w, f₃ s w ∂(π : Measure Bool)} ≤ ENNReal.ofReal (1 / 2) := by
    refine prob_forall_expectation_le_of_alpha uniformBoolMeasure Measurable.of_discrete hΔb_meas
      (fun _ _ ↦ (Real.exp_pos _).le) (by norm_num : (1 : ℝ) < 2) (by norm_num)
      fun π hπ ν hν ↦ ?_
    let q : Kernel Bool Bool := Kernel.const Bool uniformBoolMeasure
    refine iInf_le_of_le q (iInf_le_of_le inferInstance (iInf_le_of_le 2
      (iInf_le_of_le (by norm_num) (iInf_le_of_le (ae_of_all _ fun _ ↦ Real.exp_pos _)
        (iInf_le_of_le Integrable.of_finite ?_)))))
    have hD_le : ∀ μ : ProbabilityMeasure Bool,
        renyiDiv (ENNReal.ofReal 2) (μ : Measure Bool) uniformBoolMeasure ≤
          ENNReal.ofReal (Real.log 2) := fun μ ↦ by
      have hac : (μ : Measure Bool) ≪ uniformBoolMeasure :=
        Measure.AbsolutelyContinuous.mk fun A _ hA ↦ by
          have hempty : A = ∅ := Set.eq_empty_iff_forall_notMem.2 fun b hb ↦ by
            have h0 := measure_mono_null (Set.singleton_subset_iff.2 hb) hA
            simp [uniformBoolMeasure_singleton] at h0
          rw [hempty, measure_empty]
      have hH_le : hellingerIntegral 2 (μ : Measure Bool) uniformBoolMeasure ≤ 2 := by
        rw [hellingerIntegral_fintype_of_ac (by norm_num) hac,
          Finset.filter_true_of_mem (fun b _ ↦ by simp [uniformBoolMeasure_singleton]),
          Fintype.sum_bool]
        simp only [uniformBoolMeasure_singleton, show (1 - 2 : ℝ) = -1 by norm_num,
          ENNReal.rpow_neg_one, ENNReal.rpow_two]
        have hle1 : ∀ b : Bool, (μ : Measure Bool) {b} ≤ 1 := fun _ ↦ prob_le_one
        have hsum : (μ : Measure Bool) {true} + (μ : Measure Bool) {false} = 1 := by
          rw [← measure_union (by simp) MeasurableSet.of_discrete,
            show ({true} ∪ {false} : Set Bool) = Set.univ by ext b; cases b <;> simp,
            measure_univ]
        calc (μ : Measure Bool) {true} ^ 2 * ((2 : ℝ≥0∞)⁻¹)⁻¹ +
              (μ : Measure Bool) {false} ^ 2 * ((2 : ℝ≥0∞)⁻¹)⁻¹
            ≤ ((μ : Measure Bool) {true} * 1) * 2 + ((μ : Measure Bool) {false} * 1) * 2 := by
              simp only [inv_inv, sq]; gcongr <;> exact hle1 _
          _ = 2 * ((μ : Measure Bool) {true} + (μ : Measure Bool) {false}) := by ring
          _ = 2 := by rw [hsum, mul_one]
      rw [renyiDiv_ofReal (by norm_num) (by norm_num)]
      have hlog_le : ENNReal.log (hellingerIntegral 2 (μ : Measure Bool) uniformBoolMeasure) ≤
          (Real.log 2 : EReal) := by
        calc ENNReal.log (hellingerIntegral 2 (μ : Measure Bool) uniformBoolMeasure)
            ≤ ENNReal.log 2 := ENNReal.log_monotone hH_le
          _ = (Real.log 2 : EReal) := by
            rw [← ENNReal.ofReal_ofNat, ENNReal.log_ofReal_of_pos zero_lt_two]
      rw [show (2 - 1 : ℝ)⁻¹ = 1 by norm_num, EReal.coe_one, one_mul]
      have hto := EReal.toENNReal_le_toENNReal hlog_le
      simpa [EReal.toENNReal_coe] using hto
    have hD_pt : (fun s ↦ renyiDiv (ENNReal.ofReal 2) (probMeasureKernel π hπ s) (q s)) =
        fun s ↦ renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure := by
      ext s; rw [probMeasureKernel_apply]; rfl
    have hdiv_ne_top : ∫⁻ s, renyiDiv (ENNReal.ofReal 2) (probMeasureKernel π hπ s) (q s)
        ∂(ν : Measure Bool) ≠ ⊤ := by
      rw [hD_pt]
      have hle : ∫⁻ s, renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure
          ∂(ν : Measure Bool) ≤ ENNReal.ofReal (Real.log 2) :=
        (lintegral_mono fun s ↦ hD_le (π s)).trans (by rw [lintegral_const, measure_univ, mul_one])
      exact (hle.trans_lt ENNReal.ofReal_lt_top).ne
    have hpow : ∫⁻ x : Bool × Bool, ENNReal.ofReal (f₃ x.1 x.2) ^ (2 : ℝ)
        ∂(uniformBoolMeasure ⊗ₘ q) = ENNReal.ofReal (5 / 2) := by
      have hprod : uniformBoolMeasure ⊗ₘ q = uniformBoolMeasure.prod uniformBoolMeasure := by
        rw [Measure.compProd_const]
      rw [hprod]
      have hofR : (fun x : Bool × Bool ↦ ENNReal.ofReal (f₃ x.1 x.2) ^ (2 : ℝ)) =
          fun x : Bool × Bool ↦ ENNReal.ofReal (f₃ x.1 x.2 ^ (2 : ℝ)) := by
        ext x; exact ENNReal.ofReal_rpow_of_nonneg (by cases x.1 <;> cases x.2 <;> norm_num [f₃])
          (by norm_num)
      rw [hofR, ← ofReal_integral_eq_lintegral_ofReal Integrable.of_finite
        (ae_of_all _ fun _ ↦ by positivity)]
      congr 1
      rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
        Fintype.sum_bool]
      have hp : ∀ a b : Bool, (uniformBoolMeasure.prod uniformBoolMeasure).real {(a, b)} = 1 / 4 :=
        fun a b ↦ by
          rw [Measure.real, bool_uniform_prod_singleton, ENNReal.toReal_inv]; norm_num
      simp [f₃, smul_eq_mul, hp]; norm_num
    rw [frakTRpowEReal_of_ne_top _ _ hdiv_ne_top, hpow,
      ENNReal.log_ofReal_of_pos (by norm_num)]
    have hD_int : ∫⁻ s, renyiDiv (ENNReal.ofReal 2) (probMeasureKernel π hπ s) (q s)
        ∂(ν : Measure Bool) = ENNReal.ofReal (∫ s, (renyiDiv (ENNReal.ofReal 2)
          (π s : Measure Bool) uniformBoolMeasure).toReal ∂(ν : Measure Bool)) := by
      have hmeas : Measurable fun s ↦
          renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure := by
        simpa only [← hD_pt] using
          Kernel.measurable_renyiDiv (probMeasureKernel π hπ) q (ENNReal.ofReal 2)
      have hae : ∀ᵐ s ∂(ν : Measure Bool),
          renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure < ∞ :=
        ae_of_all _ fun s ↦ (hD_le (π s)).trans_lt ENNReal.ofReal_lt_top
      have hdiv_ne_top' : ∫⁻ s, renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure
          ∂(ν : Measure Bool) ≠ ⊤ := by simpa only [← hD_pt] using hdiv_ne_top
      have h1 : ∫⁻ s, renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure
            ∂(ν : Measure Bool) =
          ∫⁻ s, ENNReal.ofReal (renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool)
            uniformBoolMeasure).toReal ∂(ν : Measure Bool) :=
        lintegral_congr_ae (hae.mono fun s hs ↦ (ENNReal.ofReal_toReal hs.ne).symm)
      rw [hD_pt, h1, ← ofReal_integral_eq_lintegral_ofReal
        (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hdiv_ne_top')
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
    rw [hD_int, EReal.coe_ennreal_ofReal,
      max_eq_left (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)]
    have hΔ_int : 2 * ∫ s, Real.log (Δ_b s (π s)) ∂(ν : Measure Bool) =
        ∫ s, (renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure).toReal
          ∂(ν : Measure Bool) + Real.log (5 / 2) + Real.log 2 := by
      have hpt : (fun s ↦ Real.log (Δ_b s (π s))) = fun s ↦ (1 / 2 : ℝ) *
          ((renyiDiv (ENNReal.ofReal 2) (π s : Measure Bool) uniformBoolMeasure).toReal +
            Real.log (5 / 2) + Real.log 2) := by
        ext s; dsimp [Δ_b]; rw [Real.log_exp]
      rw [hpt, integral_const_mul, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
        integral_add Integrable.of_finite (integrable_const _),
        integral_add Integrable.of_finite (integrable_const _), integral_const, integral_const,
        probReal_univ, smul_eq_mul, one_mul, smul_eq_mul, one_mul]
    rw [← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff, hΔ_int, one_div, Real.log_inv]
    linarith
  have hf3_int : ∫ z : Bool × Bool, f₃ z.1 z.2 ∂P = 3 / 2 := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type, Fintype.sum_bool,
      Fintype.sum_bool]
    have hp : ∀ a b : Bool, P.real {(a, b)} = 1 / 4 := fun a b ↦ by
      rw [Measure.real, bool_uniform_prod_singleton, ENNReal.toReal_inv]; norm_num
    simp [f₃, smul_eq_mul, hp]; norm_num
  let μ₁ : Measure (Fin 1 → Bool) := Measure.pi fun _ : Fin 1 ↦ uniformBoolMeasure
  let emb : Bool → (Fin 1 → Bool) := fun b _ ↦ b
  let proj : (Fin 1 → Bool) → Bool := fun s ↦ s 0
  have hP_xu_prob : IsProbabilityMeasure P_xu :=
    ⟨by rw [show P_xu = μ₁.map fun s ↦ (s, s 0) from rfl,
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have hP_xu_fst : P_xu.fst = μ₁ := by
    rw [Measure.fst, show P_xu = μ₁.map fun s ↦ (s, s 0) from rfl,
      Measure.map_map measurable_fst .of_discrete]
    exact Measure.map_id
  have hproj_map : μ₁.map proj = uniformBoolMeasure :=
    (measurePreserving_eval (fun _ : Fin 1 ↦ uniformBoolMeasure) 0).map_eq
  have hemb_proj : emb ∘ proj = id := by
    funext s; funext i; fin_cases i; rfl
  have hμ₁_eq : μ₁ = uniformBoolMeasure.map emb := by
    calc μ₁ = μ₁.map id := Measure.map_id.symm
      _ = μ₁.map (emb ∘ proj) := by rw [hemb_proj]
      _ = (μ₁.map proj).map emb := (Measure.map_map .of_discrete .of_discrete).symm
      _ = uniformBoolMeasure.map emb := by rw [hproj_map]
  have hP_xu_eq : P_xu = diagonalBoolMeasure.map (Prod.map emb id) := by
    rw [diagonalBoolMeasure_def, Measure.map_map .of_discrete .of_discrete,
      show P_xu = μ₁.map fun s ↦ (s, s 0) from rfl, hμ₁_eq,
      Measure.map_map .of_discrete .of_discrete]
    rfl
  have hdiag_eq : diagonalBoolMeasure = P_xu.map (Prod.map proj id) := by
    rw [hP_xu_eq, Measure.map_map .of_discrete .of_discrete]
    have hcomp : Prod.map proj id ∘ Prod.map emb id = (id : Bool × Bool → Bool × Bool) := by
      ext ⟨a, b⟩ <;> rfl
    rw [hcomp, Measure.map_id]
  have hmi_xu : mutualInfo P_xu = ENNReal.ofReal (Real.log 2) := by
    refine le_antisymm ?_ ?_
    · rw [hP_xu_eq, ← mutualInfo_diagonalBoolMeasure]
      exact mutualInfo_map_prodMap_le diagonalBoolMeasure .of_discrete .of_discrete
    · rw [← mutualInfo_diagonalBoolMeasure, hdiag_eq]
      exact mutualInfo_map_prodMap_le P_xu .of_discrete .of_discrete
  have hmi_pos : 0 < mutualInfo P_xu := by
    rw [hmi_xu, ENNReal.ofReal_pos]
    exact Real.log_pos one_lt_two
  have hmi_ne_top : mutualInfo P_xu ≠ ⊤ := by
    rw [hmi_xu]; exact ENNReal.ofReal_ne_top
  have hsubG_f3 : ∀ w : Bool,
      HasSubgaussianMGF (fun z ↦ f₃ z w - popRisk uniformBoolMeasure f₃ w)
        ((1 / 2 : ℝ≥0) ^ 2) uniformBoolMeasure := fun w ↦ by
    have h := hasSubgaussianMGF_of_mem_Icc (μ := uniformBoolMeasure) (X := fun z ↦ f₃ z w)
      (a := 1) (b := 2) (Measurable.of_discrete).aemeasurable
      (ae_of_all _ fun z ↦ by cases z <;> cases w <;> norm_num [f₃])
    have hσ_eq : ((‖(2 : ℝ) - 1‖₊ / 2) ^ 2 : ℝ≥0) = (1 / 2 : ℝ≥0) ^ 2 := by
      ext; push_cast; norm_num
    simp_rw [popRisk_def]; rwa [hσ_eq] at h
  have hpop_f3 : ∀ w : Bool, popRisk uniformBoolMeasure f₃ w = 3 / 2 := fun w ↦ by
    rw [popRisk_def, integral_fintype Integrable.of_finite, Fintype.sum_bool]
    cases w <;> simp [f₃, Measure.real, uniformBoolMeasure_singleton, smul_eq_mul] <;> norm_num
  have hgen_eq : |∫ p : (Fin 1 → Bool) × Bool, genError uniformBoolMeasure f₃ p.1 p.2 ∂P_xu| =
      1 / 2 := by
    rw [show P_xu = μ₁.map fun s ↦ (s, s 0) from rfl,
      integral_map (Measurable.of_discrete).aemeasurable
        StronglyMeasurable.of_discrete.aestronglyMeasurable]
    have hpt : (fun s : Fin 1 → Bool ↦ genError uniformBoolMeasure f₃ s (s 0)) =
        fun _ ↦ (-1 / 2 : ℝ) := by
      ext s
      rw [genError_def, hpop_f3 (s 0), empRisk_def]
      simp [f₃]; norm_num
    rw [hpt, integral_const, probReal_univ, smul_eq_mul, one_mul]
    norm_num
  have hxu := abs_expectation_genError_le_xuRaginsky (n := 1) le_rfl P_xu hP_xu_fst
    Measurable.of_discrete hsubG_f3 hmi_ne_top
  refine ⟨hP_diag_pos, hdiag_mem, htail1, hP_tt_pos, htail2_alpha, hbegin, hf3_int,
    expectation_le_of_kl P Measurable.of_discrete Measurable.of_discrete 0,
    real_log_expectation_le_of_renyi P Measurable.of_discrete
      (fun a b ↦ by cases a <;> cases b <;> norm_num [f₃]) Integrable.of_finite
      (by rw [hf3_int]; norm_num) (by norm_num),
    hmi_pos, hmi_ne_top, hgen_eq, by simpa using hxu⟩

end Witnesses

end Papers.arxiv_2303_05369
