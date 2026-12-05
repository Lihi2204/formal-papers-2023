module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. Fatehi, Y. N. Kyrychko, K. B. Blyuss, "A
   new approach to simulating stochastic delayed systems", arXiv:2305.04056 (v1),
   https://arxiv.org/abs/2305.04056v1, DOI: https://doi.org/10.1016/j.mbs.2020.108327. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_04056.Defs

import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.VectorIto

/-!
# First and Second Kramers–Moyal Coefficients for Itô SDDEs

Formalization of the first and second Kramers–Moyal jump-moment expansions (`\label{KM coeff}`,
`paper.tex:169-180`) in `arXiv:2305.04056v1`:
1. `kramersMoyal_first` and `kramersMoyal_first_setIntegral`: `D^{(1)}_i = f_i` in `L¹(P)` and on
   every `A ∈ ℱ t`.
2. `kramersMoyal_second` and `kramersMoyal_second_setIntegral`: `D^{(2)}_{ij} = (1/2) (G Gᵀ)_{ij}`
   in `L¹(P)` and on every `A ∈ ℱ t`.
3. `kramersMoyal_second_typo_witness`: counterexample documenting the `m` vs. `M` upper-limit typo
   at `paper.tex:177`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_04056

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology Matrix

private lemma nnvolume_Iic_eq_Ioc_union (s t : ℝ≥0) (hst : s ≤ t) :
    Iic t = Iic s ∪ Ioc s t := by
  ext u
  simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
  exact ⟨fun hu ↦ by rcases le_or_gt u s with h | h <;> [exact Or.inl h; exact Or.inr ⟨h, hu⟩],
    fun h ↦ by rcases h with h1 | h2 <;> [exact h1.trans hst; exact h2.2]⟩

private lemma integral_Iic_sub_eq_Ioc {g : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (hg : IntegrableOn g (Iic t) nnvolume) :
    (∫ u in Iic t, g u ∂nnvolume) - ∫ u in Iic s, g u ∂nnvolume =
      ∫ u in Ioc s t, g u ∂nnvolume := by
  have hdisj : Disjoint (Iic s) (Ioc s t) := Set.disjoint_left.mpr fun u h1 h2 ↦ h2.1.not_ge h1
  have hu := setIntegral_union hdisj measurableSet_Ioc
    (hg.mono_set (Iic_subset_Iic.mpr hst)) (hg.mono_set Ioc_subset_Iic_self)
  rw [← nnvolume_Iic_eq_Ioc_union s t hst] at hu
  linarith

private lemma brownianIntegrable_ite_le_of_memLp_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) {T : ℝ≥0} {K : Ω → ℝ} (hK : MemLp K 2 P)
    (hbdd : ∀ᵐ ω ∂P, ∀ s ≤ T, |H s ω| ≤ K ω) :
    BrownianIntegrable ℱ P (fun s ω ↦ if s ≤ T then H s ω else 0) := by
  refine ⟨(hH.ite_le_const T).isStronglyPredictable, fun S ↦ ?_⟩
  rw [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def]
  have hK_prod : Integrable (fun p : ℝ≥0 × Ω ↦ (K p.2) ^ 2) ((timeMeasure S).prod P) :=
    hK.integrable_sq.comp_snd (timeMeasure S)
  have hK_lp : MemLp (fun p : ℝ≥0 × Ω ↦ K p.2) 2 ((timeMeasure S).prod P) :=
    (memLp_two_iff_integrable_sq (hK.aestronglyMeasurable.comp_snd)).mpr hK_prod
  have hsm : AEStronglyMeasurable
      (Function.uncurry fun s ω ↦ if s ≤ T then H s ω else 0) ((timeMeasure S).prod P) :=
    ((hH.ite_le_const T).isStronglyPredictable.mono ℱ.predictable_le_prod).aestronglyMeasurable
  refine hK_lp.mono' hsm ?_
  have hnull : ((timeMeasure S).prod P)
      {p : ℝ≥0 × Ω | ¬ ∀ s ≤ T, |H s p.2| ≤ K p.2} = 0 := by
    rw [show {p : ℝ≥0 × Ω | ¬ ∀ s ≤ T, |H s p.2| ≤ K p.2} =
        Set.univ ×ˢ {ω : Ω | ¬ ∀ s ≤ T, |H s ω| ≤ K ω} by ext ⟨s, ω⟩; simp,
      Measure.prod_prod, ae_iff.mp hbdd, mul_zero]
  filter_upwards [ae_iff.mpr hnull] with p hp
  dsimp only [Function.uncurry, Real.norm_eq_abs]
  by_cases hpT : p.1 ≤ T
  · rw [ite_eq_left hpT]; exact hp p.1 hpT
  · rw [ite_eq_right hpT, abs_zero]
    exact (abs_nonneg (H 0 p.2)).trans (hp 0 bot_le)

private lemma ae_continuous_delayedEval_of_sol {N M q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0)) :
    ∀ᵐ ω ∂P, Continuous (fun t ↦ delayedEval τ φ Y t ω) := by
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  filter_upwards [hY'.2.1, hY'.2.2.1] with ω hc h0
  exact delayedEval_continuous τ hc hφ h0

private lemma aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {g : ℝ≥0 → Ω → ℝ} (hg_ad : Adapted ℱ g)
    (hg_cont : ∀ᵐ ω ∂P, Continuous (fun t ↦ g t ω)) (a b : ℝ≥0) :
    AEStronglyMeasurable (fun ω ↦ ∫ u in Ioc a b, g u ω ∂nnvolume) P := by
  have hpred := isStronglyPredictable_predictableLeftSample fun t ↦ (hg_ad t).stronglyMeasurable
  have hsm : StronglyMeasurable (Function.uncurry (predictableLeftSample g)) :=
    hpred.mono ℱ.predictable_le_prod
  have hint_sm : StronglyMeasurable
      (fun ω ↦ ∫ u in Ioc a b, predictableLeftSample g u ω ∂nnvolume) := by
    simpa only [← nnvolume_def] using
      hsm.integral_prod_left (μ := nnvolume.restrict (Ioc a b))
  refine hint_sm.aestronglyMeasurable.congr ?_
  filter_upwards [hg_cont] with ω hc
  exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦
    predictableLeftSample_eq_of_continuous hc u

private lemma multiLocalItoIntegral_ae_eq_indepMultiIto_Iic {N M q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T)
    (hG_bi : ∀ i k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s i k else 0)) :
    ∀ i, ∀ᵐ ω ∂P, ∀ s ≤ T,
      multiLocalItoIntegral hB
          (fun k u ω' ↦ G (Y u ω') (delayedEval τ φ Y u ω') u i k) s ω =
        indepMultiIto hB (fun k u ω' ↦ if u ≤ T then
          G (Y u ω') (delayedEval τ φ Y u ω') u i k else 0) s ω := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  intro i
  have hk (k : Fin M) :
      stoppedProcess ((hB.coord_isFilteredPreBrownianReal k).localItoIntegral
        (fun u ω' ↦ G (Y u ω') (delayedEval τ φ Y u ω') u i k))
        (fun _ ↦ (T : WithTop ℝ≥0)) ≡ᵐ[P]
      (hB.coord_isFilteredPreBrownianReal k).itoIntegral
        (fun u ω' ↦ if u ≤ T then G (Y u ω') (delayedEval τ φ Y u ω') u i k else 0) := by
    have hstop := (hB.coord_isFilteredPreBrownianReal
      k).stoppedProcess_localItoIntegral_eq_itoIntegral_indist
      (hcB k) (hY'.2.2.2.1 i k) (isStoppingTime_const ℱ T) (by
        simpa only [WithTop.coe_le_coe] using hG_bi i k)
    simpa only [WithTop.coe_le_coe] using hstop
  filter_upwards [ae_all_iff.mpr hk] with ω hω s hs
  simp only [multiLocalItoIntegral_apply, indepMultiIto_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hsk := hω k s
  rw [stoppedProcess_eq_of_le (τ := fun _ ↦ (T : WithTop ℝ≥0))
    (WithTop.coe_le_coe.mpr hs)] at hsk
  exact hsk

private lemma sdde_increment_ae_eq {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P}
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T)
    (hG_bi : ∀ i k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s i k else 0)) :
    ∀ i, ∀ᵐ ω ∂P, ∀ t s : ℝ≥0, t ≤ s → s ≤ T →
      (Y s ω).ofLp i - (Y t ω).ofLp i =
        (indepMultiIto hB (fun k u ω' ↦ if u ≤ T then
            G (Y u ω') (delayedEval τ φ Y u ω') u i k else 0) s ω -
          indepMultiIto hB (fun k u ω' ↦ if u ≤ T then
            G (Y u ω') (delayedEval τ φ Y u ω') u i k else 0) t ω) +
        ∫ u in Ioc t s, (f (Y u ω) (delayedEval τ φ Y u ω) u).ofLp i ∂nnvolume := by
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  intro i
  filter_upwards [hY'.2.2.2.2.1 i, hY'.2.2.2.2.2 i,
    multiLocalItoIntegral_ae_eq_indepMultiIto_Iic hcB hY hG_bi i]
    with ω hfi hYi hGi t s hts hsT
  have h1 := hYi s hsT
  have h2 := hYi t (hts.trans hsT)
  rw [hGi s hsT] at h1
  rw [hGi t (hts.trans hsT)] at h2
  have hsub_int := integral_Iic_sub_eq_Ioc hts (hfi.mono_set (Iic_subset_Iic.mpr hsT))
  linarith

private lemma condExp_indepMultiIto_sub_eq_zero {ι Ω : Type*} [Fintype ι]
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : ι → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {H : ι → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k))
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ indepMultiIto hB H t ω - indepMultiIto hB H s ω | ℱ s] =ᵐ[P] 0 := by
  have := hB.isProbabilityMeasure
  have hM := hB.martingale_indepMultiIto hcB hH
  filter_upwards [condExp_sub (m := ℱ s) (hM.integrable t) (hM.integrable s),
    hM.condExp_ae_eq hst] with ω h1 h2
  rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM.stronglyAdapted s) (hM.integrable s)] at h1
  have h1' : P[fun ω' ↦ indepMultiIto hB H t ω' - indepMultiIto hB H s ω' | ℱ s] ω =
      P[indepMultiIto hB H t | ℱ s] ω - indepMultiIto hB H s ω := h1
  dsimp only [Pi.zero_apply] at h2 ⊢
  linarith

private lemma condExp_itoIntegral_sub_mul_self {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ W s ω))
    {H K : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) (hK : BrownianIntegrable ℱ P K)
    {s t : ℝ≥0} (hst : s ≤ t) :
    P[fun ω ↦ (hW.itoIntegral H t ω - hW.itoIntegral H s ω) *
        (hW.itoIntegral K t ω - hW.itoIntegral K s ω) | ℱ s] =ᵐ[P]
      P[fun ω ↦ itoCovariation H K t ω - itoCovariation H K s ω | ℱ s] := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  let M₁ := hW.itoIntegral H
  let M₂ := hW.itoIntegral K
  let C := itoCovariation H K
  have hM₁ := hW.martingale_itoIntegral hc hH
  have hM₂ := hW.martingale_itoIntegral hc hK
  have hMC := hW.martingale_itoIntegral_mul_sub_itoCovariation hc hH hK
  have hS₁ : MemLp (M₁ s) 2 P := hW.memLp_itoIntegral hc hH s
  have hS₂ : MemLp (M₂ s) 2 P := hW.memLp_itoIntegral hc hK s
  have hD₁ : MemLp (M₁ t - M₁ s) 2 P := (hW.memLp_itoIntegral hc hH t).sub hS₁
  have hD₂ : MemLp (M₂ t - M₂ s) 2 P := (hW.memLp_itoIntegral hc hK t).sub hS₂
  have hC_sa : StronglyAdapted ℱ C :=
    (isStronglyPredictable_itoCovariation hH.isStronglyPredictable
      hK.isStronglyPredictable).stronglyAdapted
  have hC_int (u : ℝ≥0) : Integrable (C u) P := by
    have h1 := ((hW.memLp_itoIntegral hc hH u).integrable_mul (hW.memLp_itoIntegral hc hK u))
    have h2 := hMC.integrable u
    have heq : C u = fun ω ↦ M₁ u ω * M₂ u ω - (M₁ u ω * M₂ u ω - C u ω) := by ext ω; ring
    rw [heq]; exact h1.sub h2
  have hD₁0 : P[M₁ t - M₁ s | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (m := ℱ s) (hM₁.integrable t) (hM₁.integrable s),
      hM₁.condExp_ae_eq hst] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM₁.stronglyAdapted s) (hM₁.integrable s)] at h1
    dsimp [M₁] at h1 h2 ⊢; linarith
  have hD₂0 : P[M₂ t - M₂ s | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_sub (m := ℱ s) (hM₂.integrable t) (hM₂.integrable s),
      hM₂.condExp_ae_eq hst] with ω h1 h2
    rw [condExp_of_stronglyMeasurable (ℱ.le s) (hM₂.stronglyAdapted s) (hM₂.integrable s)] at h1
    dsimp [M₂] at h1 h2 ⊢; linarith
  have hcr1 : P[M₁ s * (M₂ t - M₂ s) | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM₁.stronglyAdapted s)
      (hS₁.integrable_mul hD₂) ((hM₂.integrable t).sub (hM₂.integrable s)), hD₂0] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hcr2 : P[M₂ s * (M₁ t - M₁ s) | ℱ s] =ᵐ[P] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left (m := ℱ s) (hM₂.stronglyAdapted s)
      (hS₂.integrable_mul hD₁) ((hM₁.integrable t).sub (hM₁.integrable s)), hD₁0] with ω hp hz
    rw [hp, Pi.mul_apply, hz, Pi.zero_apply, mul_zero]
  have hdecomp : (fun ω ↦ (M₁ t ω - M₁ s ω) * (M₂ t ω - M₂ s ω)) =
      (fun ω ↦ M₁ t ω * M₂ t ω) -
        (M₁ s * M₂ s + M₁ s * (M₂ t - M₂ s) + M₂ s * (M₁ t - M₁ s)) := by
    ext ω; simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]; ring
  have hInt_tt : Integrable (fun ω ↦ M₁ t ω * M₂ t ω) P :=
    (hW.memLp_itoIntegral hc hH t).integrable_mul (hW.memLp_itoIntegral hc hK t)
  have hInt_ss : Integrable (M₁ s * M₂ s) P := hS₁.integrable_mul hS₂
  have hInt_12 : Integrable (M₁ s * (M₂ t - M₂ s)) P := hS₁.integrable_mul hD₂
  have hInt_21 : Integrable (M₂ s * (M₁ t - M₁ s)) P := hS₂.integrable_mul hD₁
  have hsm_ss : P[M₁ s * M₂ s | ℱ s] = M₁ s * M₂ s :=
    condExp_of_stronglyMeasurable (ℱ.le s)
      ((hM₁.stronglyAdapted s).mul (hM₂.stronglyAdapted s)) hInt_ss
  have hsm_Cs : P[C s | ℱ s] = C s :=
    condExp_of_stronglyMeasurable (ℱ.le s) (hC_sa s) (hC_int s)
  rw [hdecomp]
  filter_upwards [condExp_sub (m := ℱ s) hInt_tt ((hInt_ss.add hInt_12).add hInt_21),
    condExp_add (m := ℱ s) (hInt_ss.add hInt_12) hInt_21,
    condExp_add (m := ℱ s) hInt_ss hInt_12, hcr1, hcr2,
    hMC.condExp_ae_eq hst, condExp_sub (m := ℱ s) hInt_tt (hC_int t),
    condExp_sub (m := ℱ s) (hC_int t) (hC_int s)]
    with ω hsub hadd1 hadd2 hc1 hc2 hmc hmcs hcs
  have hsub_L : P[(fun ω' ↦ M₁ t ω' * M₂ t ω') -
      (M₁ s * M₂ s + M₁ s * (M₂ t - M₂ s) + M₂ s * (M₁ t - M₁ s)) | ℱ s] ω =
      P[fun ω' ↦ M₁ t ω' * M₂ t ω' | ℱ s] ω - M₁ s ω * M₂ s ω := by
    rw [hsub, Pi.sub_apply, hadd1, Pi.add_apply, hadd2, Pi.add_apply, hsm_ss, Pi.mul_apply,
      hc1, hc2, Pi.zero_apply, add_zero, add_zero]
  have hsub_MC : P[fun ω' ↦ M₁ t ω' * M₂ t ω' | ℱ s] ω - P[C t | ℱ s] ω =
      M₁ s ω * M₂ s ω - C s ω := by
    have h1 : P[(fun ω' ↦ M₁ t ω' * M₂ t ω') - C t | ℱ s] ω = M₁ s ω * M₂ s ω - C s ω := hmc
    rwa [hmcs, Pi.sub_apply] at h1
  have hsub_C : P[fun ω' ↦ C t ω' - C s ω' | ℱ s] ω = P[C t | ℱ s] ω - C s ω := by
    have h1 : P[C t - C s | ℱ s] ω = P[C t | ℱ s] ω - P[C s | ℱ s] ω := hcs
    rwa [hsm_Cs] at h1
  rw [hsub_L, hsub_C]
  linarith [hsub_MC]

private lemma condExp_finsetSum_apply {ι Ω : Type*} [Fintype ι] {m m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : ι → Ω → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i : ι, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i : ι, μ[f i | m] ω := by
  have h := condExp_finsetSum (μ := μ) (m := m) (s := Finset.univ) fun i _ ↦ hf i
  have heq : (∑ i : ι, f i) = fun ω ↦ ∑ i : ι, f i ω := funext fun ω ↦ Finset.sum_apply ω _ _
  rw [heq] at h
  exact h.mono fun ω hω ↦ by simpa only [Finset.sum_apply] using hω

private lemma condExp_const_mul_apply {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} (c : ℝ) (f : Ω → ℝ) :
    μ[fun ω ↦ c * f ω | m] =ᵐ[μ] fun ω ↦ c * μ[f | m] ω := by
  have h := condExp_smul (μ := μ) c f m
  rw [show c • f = fun ω ↦ c * f ω from rfl] at h
  exact h.mono fun ω hω ↦ by simpa only [Pi.smul_apply, smul_eq_mul] using hω

private lemma condExp_add_apply {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω + g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω + μ[g | m] ω :=
  condExp_add hf hg m

private lemma condExp_sub_apply {Ω : Type*} {m : MeasurableSpace Ω} [MeasurableSpace Ω]
    {μ : Measure Ω} {f g : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    μ[fun ω ↦ f ω - g ω | m] =ᵐ[μ] fun ω ↦ μ[f | m] ω - μ[g | m] ω :=
  condExp_sub hf hg m

private lemma eLpNorm_one_le_integral_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : AEStronglyMeasurable f P) (hg : Integrable g P)
    (hle : ∀ᵐ ω ∂P, |f ω| ≤ g ω) :
    eLpNorm f 1 P ≤ ENNReal.ofReal (∫ ω, g ω ∂P) := by
  rw [eLpNorm_one_eq_lintegral_eNorm hf]
  calc ∫⁻ ω, ‖f ω‖ₑ ∂P
      ≤ ∫⁻ ω, ENNReal.ofReal (g ω) ∂P := lintegral_mono_ae (hle.mono fun ω hω ↦ by
          rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal hω)
    _ = ENNReal.ofReal (∫ ω, g ω ∂P) :=
        (ofReal_integral_eq_lintegral_ofReal hg
          (hle.mono fun ω hω ↦ (abs_nonneg _).trans hω)).symm

private lemma tendsto_eLpNorm_one_avg_integral_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : ℝ≥0 → Ω → ℝ} {f K : Ω → ℝ} {t T : ℝ≥0}
    (ht : t < T) (hK : Integrable K P) (hf_int : Integrable f P)
    (hg_cont : ∀ᵐ ω ∂P, Continuous (fun u ↦ g u ω))
    (hg_bound : ∀ᵐ ω ∂P, ∀ u ≤ T, |g u ω| ≤ K ω)
    (hg_eq : ∀ᵐ ω ∂P, g t ω = f ω)
    (hA_meas : ∀ h ∈ Ioo (0 : ℝ≥0) (T - t),
      AEStronglyMeasurable (fun ω ↦ ∫ u in Ioc t (t + h), g u ω ∂nnvolume) P) :
    Tendsto (fun h : ℝ≥0 ↦ eLpNorm (fun ω ↦
        (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g u ω ∂nnvolume) - f ω) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
  let diff (h : ℝ≥0) (ω : Ω) : ℝ :=
    (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g u ω ∂nnvolume) - f ω
  have hmem : Ioo (0 : ℝ≥0) (T - t) ∈ 𝓝[>] (0 : ℝ≥0) := Ioo_mem_nhdsGT (tsub_pos_of_lt ht)
  have hdiff_meas : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0),
      AEStronglyMeasurable (fun ω ↦ |diff h ω|) P := by
    filter_upwards [hmem] with h hh
    exact continuous_abs.comp_aestronglyMeasurable
      (((hA_meas h hh).const_mul (1 / (h : ℝ))).sub hf_int.aestronglyMeasurable)
  have hdiff_le : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), ∀ᵐ ω ∂P, ‖|diff h ω|‖ ≤ 2 * K ω := by
    filter_upwards [hmem] with h hh
    have hpos : (0 : ℝ) < (h : ℝ) := hh.1
    have htT : t + h ≤ T := add_le_of_le_tsub_left_of_le ht.le hh.2.le
    filter_upwards [hg_cont, hg_bound, hg_eq] with ω hc hb heq
    rw [Real.norm_eq_abs, abs_abs]
    have hgi : IntegrableOn (fun u ↦ g u ω) (Ioc t (t + h)) nnvolume :=
      (hc.continuousOn.integrableOn_Icc (a := t) (b := t + h)).mono_set Ioc_subset_Icc_self
    have hvol : nnvolume.real (Ioc t (t + h)) = (h : ℝ) := by
      rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, add_tsub_cancel_left]
    have hrew : diff h ω =
        (1 / (h : ℝ)) * ∫ u in Ioc t (t + h), (g u ω - f ω) ∂nnvolume := by
      dsimp only [diff]
      rw [integral_sub hgi (integrableOn_const (by simp [nnvolume_Ioc])),
        setIntegral_const, hvol, smul_eq_mul]
      field_simp [hpos.ne']
    rw [hrew, abs_mul, abs_of_pos (div_pos one_pos hpos)]
    calc (1 / (h : ℝ)) * |∫ u in Ioc t (t + h), (g u ω - f ω) ∂nnvolume|
        ≤ (1 / (h : ℝ)) * ∫ u in Ioc t (t + h), |g u ω - f ω| ∂nnvolume :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ ≤ (1 / (h : ℝ)) * ∫ _ in Ioc t (t + h), (2 * K ω) ∂nnvolume := by
          refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
            (.of_forall fun _ ↦ abs_nonneg _)
            (integrableOn_const (by simp [nnvolume_Ioc])) ?_) (by positivity)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have huT : u ≤ T := hu.2.trans htT
          have h1 := hb u huT
          have h2 := heq ▸ hb t ht.le
          exact (abs_sub _ _).trans (by linarith)
      _ = 2 * K ω := by
          rw [setIntegral_const, hvol, smul_eq_mul]
          field_simp [hpos.ne']
  have hdiff_lim : ∀ᵐ ω ∂P, Tendsto (fun h ↦ |diff h ω|) (𝓝[>] 0) (𝓝 0) := by
    filter_upwards [hg_cont, hg_eq] with ω hc heq
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hc.continuousAt (ε / 2) (half_pos hε)
    have hmem2 : Ioo (0 : ℝ≥0) (min (T - t) ⟨δ / 2, by positivity⟩) ∈ 𝓝[>] (0 : ℝ≥0) :=
      Ioo_mem_nhdsGT (lt_min (tsub_pos_of_lt ht) (Subtype.mk_lt_mk.mpr (half_pos hδ_pos)))
    filter_upwards [hmem2] with h hh
    have hpos : (0 : ℝ) < (h : ℝ) := hh.1
    have hδh : (h : ℝ) < δ :=
      lt_of_lt_of_le (NNReal.coe_lt_coe.mpr (hh.2.trans_le (min_le_right _ _)))
        (half_le_self hδ_pos.le)
    have hgi : IntegrableOn (fun u ↦ g u ω) (Ioc t (t + h)) nnvolume :=
      (hc.continuousOn.integrableOn_Icc (a := t) (b := t + h)).mono_set Ioc_subset_Icc_self
    have hvol : nnvolume.real (Ioc t (t + h)) = (h : ℝ) := by
      rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, add_tsub_cancel_left]
    have hrew : diff h ω =
        (1 / (h : ℝ)) * ∫ u in Ioc t (t + h), (g u ω - g t ω) ∂nnvolume := by
      dsimp only [diff]
      rw [heq, integral_sub hgi (integrableOn_const (by simp [nnvolume_Ioc])),
        setIntegral_const, hvol, smul_eq_mul]
      field_simp [hpos.ne']
    rw [Real.dist_eq, sub_zero, abs_abs, hrew, abs_mul, abs_of_pos (div_pos one_pos hpos)]
    calc (1 / (h : ℝ)) * |∫ u in Ioc t (t + h), (g u ω - g t ω) ∂nnvolume|
        ≤ (1 / (h : ℝ)) * ∫ u in Ioc t (t + h), |g u ω - g t ω| ∂nnvolume :=
          mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by positivity)
      _ ≤ (1 / (h : ℝ)) * ∫ _ in Ioc t (t + h), (ε / 2) ∂nnvolume := by
          refine mul_le_mul_of_nonneg_left (integral_mono_of_nonneg
            (.of_forall fun _ ↦ abs_nonneg _)
            (integrableOn_const (by simp [nnvolume_Ioc])) ?_) (by positivity)
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          have hdist : dist u t < δ := by
            rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hu.1.le))]
            have hle : (u : ℝ) ≤ (t : ℝ) + (h : ℝ) := by
              simpa [NNReal.coe_add] using NNReal.coe_le_coe.mpr hu.2
            linarith
          exact (hδ hdist).le
      _ = ε / 2 := by
          rw [setIntegral_const, hvol, smul_eq_mul]
          field_simp [hpos.ne']
      _ < ε := half_lt_self hε
  have hlim_int : Tendsto (fun h ↦ ∫ ω, |diff h ω| ∂P) (𝓝[>] 0) (𝓝 0) := by
    simpa only [integral_zero] using
      tendsto_integral_filter_of_dominated_convergence (fun ω ↦ 2 * K ω)
        hdiff_meas hdiff_le (hK.const_mul 2) hdiff_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((ENNReal.tendsto_ofReal hlim_int).trans_eq (by simp))
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hmem, hdiff_le] with h hh hle
  have hm : AEStronglyMeasurable (diff h) P :=
    ((hA_meas h hh).const_mul (1 / (h : ℝ))).sub hf_int.aestronglyMeasurable
  have hnorm_int : Integrable (fun ω ↦ |diff h ω|) P :=
    (hK.const_mul 2).mono' (continuous_abs.comp_aestronglyMeasurable hm) hle
  exact eLpNorm_one_le_integral_of_bound hm hnorm_int (.of_forall fun _ ↦ le_rfl)

private lemma itoCovariation_sub_eq_Ioc {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {H K : ℝ≥0 → Ω → ℝ}
    (hH : LocallyBrownianIntegrable ℱ P H) (hK : LocallyBrownianIntegrable ℱ P K)
    {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, itoCovariation H K t ω - itoCovariation H K s ω =
      ∫ u in Ioc s t, H u ω * K u ω ∂nnvolume := by
  filter_upwards [hH.ae_integrableOn_sq, hK.ae_integrableOn_sq] with ω hHs hKs
  have hint_t : IntegrableOn (fun u ↦ H u ω * K u ω) (Ioc 0 t) nnvolume := by
    have h2 : IntegrableOn (fun u ↦ (H u ω) ^ 2 + (K u ω) ^ 2) (Ioc 0 t) nnvolume :=
      (hHs t).add (hKs t)
    have hH_sm : StronglyMeasurable (fun u ↦ H u ω) :=
      (hH.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)
    have hK_sm : StronglyMeasurable (fun u ↦ K u ω) :=
      (hK.isStronglyPredictable.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_id.prodMk measurable_const)
    refine h2.mono' (hH_sm.mul hK_sm).aestronglyMeasurable.restrict (.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_nonneg (|H u ω| - |K u ω|), sq_abs (H u ω), sq_abs (K u ω)]
  have hdisj : Disjoint (Ioc 0 s) (Ioc s t) := Set.disjoint_left.mpr fun u h1 h2 ↦ h1.2.not_gt h2.1
  have hu := setIntegral_union hdisj measurableSet_Ioc
    (hint_t.mono_set (Ioc_subset_Ioc_right hst)) (hint_t.mono_set (Ioc_subset_Ioc_left zero_le))
  rw [Set.Ioc_union_Ioc_eq_Ioc zero_le hst] at hu
  simp only [itoCovariation_apply]
  linarith

private lemma rpow_abs_sum_fin_le {n m : ℕ} (hm : 0 < m) (c : Fin n → ℝ) :
    (∑ k : Fin n, |c k|) ^ (m : ℝ) ≤ (n : ℝ) ^ (m : ℝ) * ∑ k : Fin n, |c k| ^ (m : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [Real.zero_rpow (Nat.cast_ne_zero.mpr hm.ne')]
  have hn : 0 < n := Nat.pos_of_ne_zero hn0
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_mem_eq_sup' hne (fun k : Fin n ↦ |c k|)
  have hle : ∀ k : Fin n, |c k| ≤ |c k₀| := fun k ↦ by
    simpa [hk₀] using Finset.le_sup' (fun k : Fin n ↦ |c k|) (Finset.mem_univ k)
  calc (∑ k : Fin n, |c k|) ^ (m : ℝ)
      ≤ (∑ _ : Fin n, |c k₀|) ^ (m : ℝ) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.sum_le_sum fun k _ ↦ hle k) (by positivity)
    _ = ((n : ℝ) * |c k₀|) ^ (m : ℝ) := by simp
    _ = (n : ℝ) ^ (m : ℝ) * |c k₀| ^ (m : ℝ) :=
        Real.mul_rpow (Nat.cast_nonneg _) (abs_nonneg _)
    _ ≤ (n : ℝ) ^ (m : ℝ) * ∑ k : Fin n, |c k| ^ (m : ℝ) :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun k _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ k₀))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma adapted_eval_of_continuous {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T)
    {Φ : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 → ℝ}
    (hΦ : Continuous Φ) :
    Adapted ℱ (fun s ω ↦ Φ (Y s ω, delayedEval τ φ Y s ω, s)) := by
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  intro s
  let _ : MeasurableSpace Ω := ℱ s
  exact hΦ.measurable.comp ((hY'.1 s).prodMk ((delayedEval_adapted τ φ hY'.1 s).prodMk
    measurable_const))

private lemma ae_continuous_eval_of_continuous {N M q : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    {Φ : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 → ℝ}
    (hΦ : Continuous Φ) :
    ∀ᵐ ω ∂P, Continuous (fun s ↦ Φ (Y s ω, delayedEval τ φ Y s ω, s)) := by
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  filter_upwards [hY'.2.1, ae_continuous_delayedEval_of_sol hY hφ] with ω hYc hdYc
  exact hΦ.comp (hYc.prodMk (hdYc.prodMk continuous_id))

private lemma abs_integral_Ioc_le_mul_of_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : ℝ≥0 → Ω → ℝ} {K : Ω → ℝ} {t h T : ℝ≥0} (htT : t + h ≤ T)
    (hg_bdd : ∀ᵐ ω ∂P, ∀ u ≤ T, |g u ω| ≤ K ω) :
    ∀ᵐ ω ∂P, |∫ u in Ioc t (t + h), g u ω ∂nnvolume| ≤ (h : ℝ) * K ω := by
  filter_upwards [hg_bdd] with ω hω
  have hvol : nnvolume.real (Ioc t (t + h)) = (h : ℝ) := by
    rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, add_tsub_cancel_left]
  calc |∫ u in Ioc t (t + h), g u ω ∂nnvolume|
      ≤ ∫ u in Ioc t (t + h), |g u ω| ∂nnvolume := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Ioc t (t + h), K ω ∂nnvolume :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ abs_nonneg _)
          (integrableOn_const (by simp [nnvolume_Ioc]))
          (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
              exact hω u (hu.2.trans htT))
    _ = (h : ℝ) * K ω := by rw [setIntegral_const, hvol, smul_eq_mul]

private lemma memLp_sdde_dI_two {M : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {H : Fin M → ℝ≥0 → Ω → ℝ} (hH : ∀ k, BrownianIntegrable ℱ P (H k)) (t h : ℝ≥0) :
    MemLp (fun ω ↦ indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω) 2 P := by
  have hsm : (fun ω ↦ indepMultiIto hB H (t + h) ω - indepMultiIto hB H t ω) = fun ω ↦
      ∑ k : Fin M, ((hB.coord_isFilteredPreBrownianReal k).itoIntegral (H k) (t + h) ω -
        (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H k) t ω) := by
    ext ω; simp only [indepMultiIto_apply, ← Finset.sum_sub_distrib]
  rw [hsm]
  refine memLp_finsetSum Finset.univ fun k _ ↦ ?_
  exact ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k) (hH k) (t + h)).sub
    ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k) (hH k) t)

private lemma memLp_sdde_dD {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    {Kf : Ω → ℝ} {p : ℝ≥0∞} (hKf_lp : MemLp Kf p P)
    (hKf_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i, |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    {t h : ℝ≥0} (htT : t + h ≤ T) (r : Fin N) :
    MemLp (fun ω ↦ ∫ u in Ioc t (t + h),
      (f (Y u ω) (delayedEval τ φ Y u ω) u).ofLp r ∂nnvolume) p P := by
  have := hB.isProbabilityMeasure
  have hfr_cont : Continuous (fun q :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
        (f q.1 q.2.1 q.2.2).ofLp r) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) r).comp hf_cont
  have hmeas := aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous
    (adapted_eval_of_continuous hY hfr_cont) (ae_continuous_eval_of_continuous hY hφ hfr_cont)
    t (t + h)
  have hle := abs_integral_Ioc_le_mul_of_bound htT (hKf_bdd.mono fun ω hω u hu ↦ hω u hu r)
  exact (hKf_lp.const_mul (h : ℝ)).mono' hmeas
    (hle.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)

private lemma memLp_sdde_inc_two {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    {Kf : Ω → ℝ} (hKf_lp : MemLp Kf 2 P)
    (hKf_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i, |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bi : ∀ r k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s r k else 0))
    {t h : ℝ≥0} (htT : t + h ≤ T) (r : Fin N) :
    MemLp (fun ω ↦ (Y (t + h) ω).ofLp r - (Y t ω).ofLp r) 2 P := by
  have hI := memLp_sdde_dI_two hB hcB (hG_bi r) t h
  have hD := memLp_sdde_dD hY hφ hf_cont hKf_lp hKf_bdd htT r
  exact (hI.add hD).ae_eq ((sdde_increment_ae_eq hcB hY hG_bi r).mono fun ω hω ↦
    (hω t (t + h) le_self_add htT).symm)

private lemma tendsto_setIntegral_of_tendsto_eLpNorm_condExp {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {t : ℝ≥0} {X : ℝ≥0 → Ω → ℝ} {g : Ω → ℝ}
    (hL1 : Tendsto (fun h ↦ eLpNorm (fun ω ↦ P[X h | ℱ t] ω - g ω) 1 P) (𝓝[>] 0) (𝓝 0))
    (hX_int : ∀ᶠ h in 𝓝[>] (0 : ℝ≥0), Integrable (X h) P) (hg_int : Integrable g P)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Tendsto (fun h ↦ ∫ ω in A, X h ω ∂P) (𝓝[>] 0) (𝓝 (∫ ω in A, g ω ∂P)) := by
  have hL1_real : Tendsto (fun h : ℝ≥0 ↦
      (eLpNorm (fun ω ↦ P[X h | ℱ t] ω - g ω) 1 P).toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal (by simp)).tendsto.comp hL1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hL1_real
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hX_int] with h hXh
  have hset := setIntegral_condExp (ℱ.le t) hXh hA
  have hdiff_int : Integrable (fun ω ↦ P[X h | ℱ t] ω - g ω) P := integrable_condExp.sub hg_int
  rw [← hset, ← integral_sub integrable_condExp.integrableOn hg_int.integrableOn, Real.norm_eq_abs]
  calc |∫ ω in A, (P[X h | ℱ t] ω - g ω) ∂P|
      ≤ ∫ ω in A, |P[X h | ℱ t] ω - g ω| ∂P := abs_integral_le_integral_abs
    _ ≤ ∫ ω, |P[X h | ℱ t] ω - g ω| ∂P :=
        setIntegral_le_integral hdiff_int.abs (.of_forall fun _ ↦ abs_nonneg _)
    _ = (eLpNorm (fun ω ↦ P[X h | ℱ t] ω - g ω) 1 P).toReal := by
        rw [eLpNorm_one_eq_lintegral_eNorm hdiff_int.aestronglyMeasurable,
          integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ ↦ abs_nonneg _)
            hdiff_int.abs.aestronglyMeasurable]
        congr 2 with ω; rw [Real.eNorm_eq_ofReal_abs]

private lemma integral_sq_itoIntegral_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ W s ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {K : Ω → ℝ} (hK : MemLp K 2 P) {t h : ℝ≥0}
    (hbdd : ∀ᵐ ω ∂P, ∀ u ∈ Ioc t (t + h), |H u ω| ≤ K ω) :
    ∫ ω, (hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω) ^ 2 ∂P ≤
      (h : ℝ) * ∫ ω, (K ω) ^ 2 ∂P := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hiso := hW.integral_sq_itoIntegral_sub hc hH (le_self_add : t ≤ t + h)
  have hmem1 : MemLp (Function.uncurry H) 2 ((timeMeasure (t + h)).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp (t + h)
  have hmem0 : MemLp (Function.uncurry H) 2 ((timeMeasure t).prod P) := by
    simpa only [NNReal.comap_volume_restrict_Ioc, ← timeMeasure_def] using hH.memLp t
  have hI1 := hmem1.integrable_sq
  have hI0 := hmem0.integrable_sq
  have hae_sub : (fun ω ↦ (∫ x, (H x ω) ^ 2 ∂timeMeasure (t + h)) -
      ∫ x, (H x ω) ^ 2 ∂timeMeasure t) =ᵐ[P]
      fun ω ↦ ∫ u in Ioc t (t + h), (H u ω) ^ 2 ∂nnvolume := by
    filter_upwards [hH.locallyBrownianIntegrable.ae_integrableOn_sq] with ω hsqω
    have h1 : IntegrableOn (fun u ↦ (H u ω) ^ 2) (Ioc 0 (t + h)) nnvolume := hsqω (t + h)
    have hdisj : Disjoint (Ioc (0 : ℝ≥0) t) (Ioc t (t + h)) :=
      Set.disjoint_left.mpr fun _ ha hb ↦ ha.2.not_gt hb.1
    have hu := setIntegral_union hdisj measurableSet_Ioc
      (h1.mono_set (Ioc_subset_Ioc_right le_self_add))
      (h1.mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))
    rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) (le_self_add : t ≤ t + h)] at hu
    simp only [timeMeasure_def, ← nnvolume_def]; linarith
  have hI1' : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure (t + h)).prod P) := hI1
  have hI0' : Integrable (fun p : ℝ≥0 × Ω ↦ (H p.1 p.2) ^ 2) ((timeMeasure t).prod P) := hI0
  have hdiff_p : (∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure (t + h)).prod P)) -
      ∫ p, (H p.1 p.2) ^ 2 ∂((timeMeasure t).prod P) =
      ∫ ω, ∫ u in Ioc t (t + h), (H u ω) ^ 2 ∂nnvolume ∂P := by
    rw [integral_prod_symm _ hI1', integral_prod_symm _ hI0',
      ← integral_sub hI1'.integral_prod_right hI0'.integral_prod_right]
    exact integral_congr_ae hae_sub
  have hint_loc : Integrable (fun ω ↦ ∫ u in Ioc t (t + h), (H u ω) ^ 2 ∂nnvolume) P :=
    (hI1'.integral_prod_right.sub hI0'.integral_prod_right).congr hae_sub
  rw [hiso, hdiff_p, ← integral_const_mul]
  refine integral_mono_ae hint_loc (hK.integrable_sq.const_mul (h : ℝ)) ?_
  filter_upwards [hbdd] with ω hω
  have hvol : nnvolume.real (Ioc t (t + h)) = (h : ℝ) := by
    rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, add_tsub_cancel_left]
  calc ∫ u in Ioc t (t + h), (H u ω) ^ 2 ∂nnvolume
      ≤ ∫ _ in Ioc t (t + h), (K ω) ^ 2 ∂nnvolume := by
        refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
          (integrableOn_const (by simp [nnvolume_Ioc])) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact sq_le_sq.mpr (by
          rw [abs_of_nonneg ((abs_nonneg _).trans (hω u hu))]; exact hω u hu)
    _ = (h : ℝ) * (K ω) ^ 2 := by rw [setIntegral_const, hvol, smul_eq_mul]

private lemma sdde_cov_props {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    {hB : IsFilteredIndepPreBrownian ℱ B P} {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    {KG : Ω → ℝ} (hKG_lp : MemLp KG 2 P)
    (hKG_bdd : ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k, |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    (i j : Fin N) :
    let g_cov (s : ℝ≥0) (ω : Ω) : ℝ :=
      (1 / 2 : ℝ) * ((G (Y s ω) (delayedEval τ φ Y s ω) s *
        (G (Y s ω) (delayedEval τ φ Y s ω) s)ᵀ) i j)
    Adapted ℱ g_cov ∧ (∀ᵐ ω ∂P, Continuous (fun s ↦ g_cov s ω)) ∧
      Integrable (fun ω ↦ (1 / 2 : ℝ) * (M : ℝ) * (KG ω) ^ 2) P ∧
      (∀ᵐ ω ∂P, ∀ u ≤ T, |g_cov u ω| ≤ (1 / 2 : ℝ) * (M : ℝ) * (KG ω) ^ 2) ∧
      (∀ t ≤ T, Integrable (g_cov t) P) := by
  have := hB.isProbabilityMeasure
  have hcov_cont_fn : Continuous (fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
        (1 / 2 : ℝ) * ((G p.1 p.2.1 p.2.2 * (G p.1 p.2.1 p.2.2)ᵀ) i j)) := by
    have heq : (fun p : EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
        (1 / 2 : ℝ) * ((G p.1 p.2.1 p.2.2 * (G p.1 p.2.1 p.2.2)ᵀ) i j)) = fun p ↦
        (1 / 2 : ℝ) * ∑ k : Fin M, G p.1 p.2.1 p.2.2 i k * G p.1 p.2.1 p.2.2 j k := by
      ext p; simp [Matrix.mul_apply, Matrix.transpose_apply]
    rw [heq]
    exact continuous_const.mul (continuous_finsetSum Finset.univ fun k _ ↦
      ((continuous_apply k).comp ((continuous_apply i).comp hG_cont)).mul
        ((continuous_apply k).comp ((continuous_apply j).comp hG_cont)))
  have hcov_ad := adapted_eval_of_continuous hY hcov_cont_fn
  have hKcov_int : Integrable (fun ω ↦ (1 / 2 : ℝ) * (M : ℝ) * (KG ω) ^ 2) P :=
    (hKG_lp.integrable_sq.const_mul ((1 / 2 : ℝ) * (M : ℝ))).congr
      (.of_forall fun _ ↦ by simp only [mul_assoc])
  have hcov_bdd : ∀ᵐ ω ∂P, ∀ u ≤ T,
      |(1 / 2 : ℝ) * ((G (Y u ω) (delayedEval τ φ Y u ω) u *
        (G (Y u ω) (delayedEval τ φ Y u ω) u)ᵀ) i j)| ≤ (1 / 2 : ℝ) * (M : ℝ) * (KG ω) ^ 2 := by
    filter_upwards [hKG_bdd] with ω hω u hu
    rw [Matrix.mul_apply, abs_mul, abs_of_nonneg (by positivity)]
    simp_rw [Matrix.transpose_apply]
    have hle (k : Fin M) : |G (Y u ω) (delayedEval τ φ Y u ω) u i k *
        G (Y u ω) (delayedEval τ φ Y u ω) u j k| ≤ (KG ω) ^ 2 := by
      rw [abs_mul, sq]
      exact mul_le_mul (hω u hu i k) (hω u hu j k) (abs_nonneg _)
        ((abs_nonneg _).trans (hω u hu i k))
    have hsum : |∑ k : Fin M, G (Y u ω) (delayedEval τ φ Y u ω) u i k *
        G (Y u ω) (delayedEval τ φ Y u ω) u j k| ≤ (M : ℝ) * (KG ω) ^ 2 :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum fun k _ ↦ hle k).trans (by simp))
    nlinarith
  refine ⟨hcov_ad, ae_continuous_eval_of_continuous hY hφ hcov_cont_fn, hKcov_int, hcov_bdd,
    fun t ht ↦ hKcov_int.mono' ((hcov_ad t).stronglyMeasurable.mono (ℱ.le t)).aestronglyMeasurable
      (hcov_bdd.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω t ht)⟩

/-! ### 1. Kramers–Moyal Jump-Moment Limits -/

/-- **First Kramers–Moyal coefficient (`D^{(1)}_i = f_i`)**: conditional drift limit in
`L¹(P)` as `h → 0⁺`. -/
theorem kramersMoyal_first {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_bi : ∀ i k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s i k else 0))
    (hf_bound : ∃ Kf : Ω → ℝ, Integrable Kf P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    {t : ℝ≥0} (ht : t < T) (i : Fin N) :
    Tendsto (fun h : ℝ≥0 ↦ eLpNorm (fun ω ↦
        P[fun ω' ↦ (1 / (h : ℝ)) * ((Y (t + h) ω').ofLp i - (Y t ω').ofLp i) | ℱ t] ω -
        (f (Y t ω) (delayedEval τ φ Y t ω) t).ofLp i) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
  have := hB.isProbabilityMeasure
  obtain ⟨Kf, hKf_int, hKf_bdd⟩ := hf_bound
  let g (s : ℝ≥0) (ω : Ω) : ℝ := (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i
  have hfi_cont : Continuous (fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
        (f p.1 p.2.1 p.2.2).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp hf_cont
  have hg_ad : Adapted ℱ g := adapted_eval_of_continuous hY hfi_cont
  have hg_cont : ∀ᵐ ω ∂P, Continuous (fun s ↦ g s ω) :=
    ae_continuous_eval_of_continuous hY hφ hfi_cont
  have hg_int : Integrable (g t) P :=
    hKf_int.mono' ((hg_ad t).stronglyMeasurable.mono (ℱ.le t)).aestronglyMeasurable
      (hKf_bdd.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω t ht.le i)
  have h_avg_lim := tendsto_eLpNorm_one_avg_integral_Ioc ht hKf_int hg_int hg_cont
    (hKf_bdd.mono fun ω hω u hu ↦ hω u hu i) (.of_forall fun _ ↦ rfl)
    (fun h _ ↦ aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous hg_ad hg_cont t (t + h))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_avg_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (tsub_pos_of_lt ht)] with h hh
  have htT : t + h ≤ T := add_le_of_le_tsub_left_of_le ht.le hh.2.le
  let H_i (k : Fin M) (u : ℝ≥0) (ω : Ω) : ℝ :=
    if u ≤ T then G (Y u ω) (delayedEval τ φ Y u ω) u i k else 0
  let D_i (ω : Ω) : ℝ := ∫ u in Ioc t (t + h), g u ω ∂nnvolume
  have hI_mart := hB.martingale_indepMultiIto hcB (hG_bi i)
  have hI_int : Integrable (fun ω ↦ indepMultiIto hB H_i (t + h) ω - indepMultiIto hB H_i t ω) P :=
    (hI_mart.integrable (t + h)).sub (hI_mart.integrable t)
  have hD_int : Integrable D_i P :=
    (hKf_int.const_mul (h : ℝ)).mono'
      (aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous hg_ad hg_cont t (t + h))
      ((abs_integral_Ioc_le_mul_of_bound htT (hKf_bdd.mono fun ω hω u hu ↦ hω u hu i)).mono
        fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  have hinc_ae : (fun ω ↦ (Y (t + h) ω).ofLp i - (Y t ω).ofLp i) =ᵐ[P]
      fun ω ↦ (indepMultiIto hB H_i (t + h) ω - indepMultiIto hB H_i t ω) + D_i ω :=
    (sdde_increment_ae_eq hcB hY hG_bi i).mono fun ω hω ↦ hω t (t + h) le_self_add htT
  have hcongr : P[fun ω' ↦ (1 / (h : ℝ)) * ((Y (t + h) ω').ofLp i - (Y t ω').ofLp i) | ℱ t] =ᵐ[P]
      P[fun ω' ↦ (1 / (h : ℝ)) *
        ((indepMultiIto hB H_i (t + h) ω' - indepMultiIto hB H_i t ω') + D_i ω') | ℱ t] :=
    condExp_congr_ae (hinc_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
  have hcond_gt : P[g t | ℱ t] = g t :=
    condExp_of_stronglyMeasurable (ℱ.le t) (hg_ad t).stronglyMeasurable hg_int
  have hcond_eq : (fun ω ↦ P[fun ω' ↦ (1 / (h : ℝ)) *
        ((Y (t + h) ω').ofLp i - (Y t ω').ofLp i) | ℱ t] ω - g t ω) =ᵐ[P]
      P[fun ω ↦ (1 / (h : ℝ)) * D_i ω - g t ω | ℱ t] := by
    filter_upwards [hcongr,
      condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (h : ℝ)) _,
      condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (h : ℝ)) D_i,
      condExp_add_apply (μ := P) (m := ℱ t) hI_int hD_int,
      condExp_sub_apply (μ := P) (m := ℱ t) (hD_int.const_mul (1 / (h : ℝ))) hg_int,
      condExp_indepMultiIto_sub_eq_zero hB hcB (hG_bi i) le_self_add]
      with ω hc1 hs1 hs2 ha hsb hi0
    dsimp only [Pi.zero_apply] at hs1 hs2 ha hsb hi0
    rw [hc1, hs1, ha, hi0, zero_add, ← hs2, hsb, hcond_gt]
  rw [eLpNorm_congr_ae hcond_eq]
  exact eLpNorm_condExp_le_eLpNorm _ le_rfl

/-- **First Kramers–Moyal coefficient (`D^{(1)}_i = f_i`) in `ℱ t`-set-integral form**:
for every `A ∈ ℱ t`, the conditional set integral of `(Y_i(t + h) - Y_i(t)) / h` converges to
`∫ ω in A, f_i(Y_t, Y_{t-τ}, t) dP` as `h → 0⁺`. -/
theorem kramersMoyal_first_setIntegral {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_bi : ∀ i k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s i k else 0))
    (hf_bound : ∃ Kf : Ω → ℝ, Integrable Kf P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    {t : ℝ≥0} (ht : t < T) (i : Fin N) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Tendsto (fun h : ℝ≥0 ↦ ∫ ω in A,
        (1 / (h : ℝ)) * ((Y (t + h) ω).ofLp i - (Y t ω).ofLp i) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω in A, (f (Y t ω) (delayedEval τ φ Y t ω) t).ofLp i ∂P)) := by
  have := hB.isProbabilityMeasure
  obtain ⟨Kf, hKf_int, hKf_bdd⟩ := hf_bound
  let g (s : ℝ≥0) (ω : Ω) : ℝ := (f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i
  have hfi_cont : Continuous (fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
        (f p.1 p.2.1 p.2.2).ofLp i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i).comp hf_cont
  have hg_ad := adapted_eval_of_continuous hY hfi_cont
  have hg_cont := ae_continuous_eval_of_continuous hY hφ hfi_cont
  have hg_int : Integrable (g t) P :=
    hKf_int.mono' ((hg_ad t).stronglyMeasurable.mono (ℱ.le t)).aestronglyMeasurable
      (hKf_bdd.mono fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω t ht.le i)
  refine tendsto_setIntegral_of_tendsto_eLpNorm_condExp
    (kramersMoyal_first hB hcB hY hφ hf_cont hG_bi ⟨Kf, hKf_int, hKf_bdd⟩ ht i) ?_ hg_int hA
  filter_upwards [Ioo_mem_nhdsGT (tsub_pos_of_lt ht)] with h hh
  have htT : t + h ≤ T := add_le_of_le_tsub_left_of_le ht.le hh.2.le
  have hI_int : Integrable (fun ω ↦
      indepMultiIto hB (fun k u ω' ↦ if u ≤ T then
        G (Y u ω') (delayedEval τ φ Y u ω') u i k else 0) (t + h) ω -
      indepMultiIto hB (fun k u ω' ↦ if u ≤ T then
        G (Y u ω') (delayedEval τ φ Y u ω') u i k else 0) t ω) P :=
    let hM := hB.martingale_indepMultiIto hcB (hG_bi i)
    (hM.integrable (t + h)).sub (hM.integrable t)
  have hD_int : Integrable (fun ω ↦ ∫ u in Ioc t (t + h), g u ω ∂nnvolume) P :=
    (hKf_int.const_mul (h : ℝ)).mono'
      (aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous hg_ad hg_cont t (t + h))
      ((abs_integral_Ioc_le_mul_of_bound htT (hKf_bdd.mono fun ω hω u hu ↦ hω u hu i)).mono
        fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω)
  exact ((hI_int.add hD_int).const_mul (1 / (h : ℝ))).congr
    ((sdde_increment_ae_eq hcB hY hG_bi i).mono fun ω hω ↦ by
      dsimp only [Pi.add_apply, g]; rw [hω t (t + h) le_self_add htT])

/-- **Second Kramers–Moyal coefficient (`D^{(2)}_{ij} = (1/2) (G Gᵀ)_{ij}`)**: conditional
quadratic increment limit in `L¹(P)` as `h → 0⁺`. -/
theorem kramersMoyal_second {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    (hf_bound : ∃ Kf : Ω → ℝ, MemLp Kf 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bound : ∃ KG : Ω → ℝ, MemLp KG 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {t : ℝ≥0} (ht : t < T) (i j : Fin N) :
    Tendsto (fun h : ℝ≥0 ↦ eLpNorm (fun ω ↦
        P[fun ω' ↦ (1 / (2 * (h : ℝ))) *
          (((Y (t + h) ω').ofLp i - (Y t ω').ofLp i) *
            ((Y (t + h) ω').ofLp j - (Y t ω').ofLp j)) | ℱ t] ω -
        (1 / 2 : ℝ) * ((G (Y t ω) (delayedEval τ φ Y t ω) t *
          (G (Y t ω) (delayedEval τ φ Y t ω) t)ᵀ) i j)) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨Kf, hKf_lp, hKf_bdd⟩ := hf_bound
  obtain ⟨KG, hKG_lp, hKG_bdd⟩ := hG_bound
  have hG_bi : ∀ r k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s r k else 0) := fun r k ↦
    brownianIntegrable_ite_le_of_memLp_bound (hY'.2.2.2.1 r k) hKG_lp
      (hKG_bdd.mono fun ω hω s hs ↦ hω s hs r k)
  let H_trunc (r : Fin N) (k : Fin M) (u : ℝ≥0) (ω : Ω) : ℝ :=
    if u ≤ T then G (Y u ω) (delayedEval τ φ Y u ω) u r k else 0
  let g_cov (s : ℝ≥0) (ω : Ω) : ℝ :=
    (1 / 2 : ℝ) * ((G (Y s ω) (delayedEval τ φ Y s ω) s *
      (G (Y s ω) (delayedEval τ φ Y s ω) s)ᵀ) i j)
  obtain ⟨hcov_ad, hcov_cont, hKcov_int, hcov_bdd, hcov_int⟩ :=
    sdde_cov_props hY hφ hG_cont hKG_lp hKG_bdd i j
  have h_main_lim := tendsto_eLpNorm_one_avg_integral_Ioc ht hKcov_int (hcov_int t ht.le) hcov_cont
    hcov_bdd (.of_forall fun _ ↦ rfl)
    (fun h _ ↦ aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous hcov_ad hcov_cont t
      (t + h))
  have h_cross_lim : Tendsto (fun h : ℝ≥0 ↦
      ENNReal.ofReal (Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) +
        (h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P)) (𝓝[>] 0) (𝓝 0) := by
    have hcont : Continuous (fun h : ℝ≥0 ↦
        Real.sqrt (h : ℝ) *
          (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) +
          (h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P) :=
      ((Real.continuous_sqrt.comp NNReal.continuous_coe).mul continuous_const).add
        ((NNReal.continuous_coe.div_const 2).mul continuous_const)
    have h0 : Tendsto (fun h : ℝ≥0 ↦ Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) +
        (h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ENNReal.tendsto_ofReal h0).trans_eq (by simp)
  have h_sum_lim : Tendsto (fun h : ℝ≥0 ↦
      eLpNorm (fun ω ↦ (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g_cov u ω ∂nnvolume) -
        g_cov t ω) 1 P +
      ENNReal.ofReal (Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) +
        (h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [add_zero] using h_main_lim.add h_cross_lim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_sum_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (tsub_pos_of_lt ht)] with h hh
  have hpos : (0 : ℝ) < (h : ℝ) := hh.1
  have htT : t + h ≤ T := add_le_of_le_tsub_left_of_le ht.le hh.2.le
  let dI (r : Fin N) (ω : Ω) : ℝ :=
    indepMultiIto hB (H_trunc r) (t + h) ω - indepMultiIto hB (H_trunc r) t ω
  let dD (r : Fin N) (ω : Ω) : ℝ :=
    ∫ u in Ioc t (t + h), (f (Y u ω) (delayedEval τ φ Y u ω) u).ofLp r ∂nnvolume
  have hdI_mem2 (r : Fin N) : MemLp (dI r) 2 P := memLp_sdde_dI_two hB hcB (hG_bi r) t h
  have hdD_le (r : Fin N) : ∀ᵐ ω ∂P, |dD r ω| ≤ (h : ℝ) * Kf ω :=
    abs_integral_Ioc_le_mul_of_bound htT (hKf_bdd.mono fun ω hω u hu ↦ hω u hu r)
  have hdD_mem2 (r : Fin N) : MemLp (dD r) 2 P :=
    memLp_sdde_dD hY hφ hf_cont hKf_lp hKf_bdd htT r
  let dIk (r : Fin N) (k : Fin M) (ω : Ω) : ℝ :=
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc r k) (t + h) ω -
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc r k) t ω
  have hmem_dIk (r : Fin N) (k : Fin M) : MemLp (dIk r k) 2 P :=
    ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k) (hG_bi r k) (t + h)).sub
      ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k) (hG_bi r k) t)
  have hdI_sq_int (r : Fin N) :
      ∫ ω, (dI r ω) ^ 2 ∂P ≤ (h : ℝ) * ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) := by
    have hdI_eq : dI r = fun ω ↦ ∑ k : Fin M, dIk r k ω := by
      ext ω; simp only [dI, dIk, indepMultiIto_apply, ← Finset.sum_sub_distrib]
    have hsq_le (ω : Ω) : (dI r ω) ^ 2 ≤ (M : ℝ) ^ 2 * ∑ k : Fin M, (dIk r k ω) ^ 2 := by
      rw [hdI_eq, ← sq_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 2).trans
        (by simpa [sq_abs] using rpow_abs_sum_fin_le (n := M) (m := 2) zero_lt_two (dIk r · ω))
    have hdIk_sq (k : Fin M) : ∫ ω, (dIk r k ω) ^ 2 ∂P ≤ (h : ℝ) * ∫ ω, (KG ω) ^ 2 ∂P :=
      integral_sq_itoIntegral_sub_le (hB.coord_isFilteredPreBrownianReal k) (hcB k) (hG_bi r k)
        hKG_lp (hKG_bdd.mono fun ω hω u hu ↦ by
          rw [ite_eq_left (hu.2.trans htT)]
          exact hω u (hu.2.trans htT) r k)
    calc ∫ ω, (dI r ω) ^ 2 ∂P
        ≤ ∫ ω, (M : ℝ) ^ 2 * ∑ k : Fin M, (dIk r k ω) ^ 2 ∂P :=
          integral_mono (hdI_mem2 r).integrable_sq
            ((integrable_finsetSum Finset.univ fun k _ ↦
              (hmem_dIk r k).integrable_sq).const_mul ((M : ℝ) ^ 2)) hsq_le
      _ = (M : ℝ) ^ 2 * ∑ k : Fin M, ∫ ω, (dIk r k ω) ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦
            (hmem_dIk r k).integrable_sq]
      _ ≤ (M : ℝ) ^ 2 * ∑ _ : Fin M, ((h : ℝ) * ∫ ω, (KG ω) ^ 2 ∂P) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hdIk_sq k) (sq_nonneg _)
      _ = (h : ℝ) * ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdD_sq_int (r : Fin N) : ∫ ω, (dD r ω) ^ 2 ∂P ≤ (h : ℝ) ^ 2 * ∫ ω, (Kf ω) ^ 2 ∂P := by
    calc ∫ ω, (dD r ω) ^ 2 ∂P
        ≤ ∫ ω, ((h : ℝ) * Kf ω) ^ 2 ∂P :=
          integral_mono_ae (hdD_mem2 r).integrable_sq
            ((hKf_lp.integrable_sq.const_mul ((h : ℝ) ^ 2)).congr (.of_forall fun ω ↦ by ring))
            ((hdD_le r).mono fun ω hω ↦ sq_le_sq.mpr (by
              have hnn : 0 ≤ Kf ω := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hω) hpos
              rwa [abs_of_nonneg (mul_nonneg hpos.le hnn)]))
      _ = (h : ℝ) ^ 2 * ∫ ω, (Kf ω) ^ 2 ∂P := by
          rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by ring)
  have hcross_bound (r s : Fin N) :
      eLpNorm (fun ω ↦ (1 / (2 * (h : ℝ))) * (dI r ω * dD s ω)) 1 P ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
          (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P))) := by
    have hconj : Real.HolderConjugate 2 2 := by rw [Real.holderConjugate_iff]; norm_num
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
      (.of_forall fun ω ↦ abs_nonneg (dI r ω)) (.of_forall fun ω ↦ abs_nonneg (dD s ω))
      (h2 ▸ (hdI_mem2 r).abs) (h2 ▸ (hdD_mem2 s).abs)
    have hcs' : ∫ ω, |dI r ω * dD s ω| ∂P ≤
        Real.sqrt (∫ ω, (dI r ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (dD s ω) ^ 2 ∂P) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
      simpa only [abs_mul, Real.rpow_two, sq_abs] using hcs
    have hprod_le : ∫ ω, (1 / (2 * (h : ℝ))) * |dI r ω * dD s ω| ∂P ≤
        (1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
          (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) := by
      rw [integral_const_mul]
      calc (1 / (2 * (h : ℝ))) * ∫ ω, |dI r ω * dD s ω| ∂P
          ≤ (1 / (2 * (h : ℝ))) *
              (Real.sqrt (∫ ω, (dI r ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (dD s ω) ^ 2 ∂P)) :=
            mul_le_mul_of_nonneg_left hcs' (by positivity)
        _ ≤ (1 / (2 * (h : ℝ))) *
              ((Real.sqrt (h : ℝ) * Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P)) *
                ((h : ℝ) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P))) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
              (by positivity : 0 ≤ Real.sqrt (h : ℝ) *
                Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P))) (by positivity)
            · calc Real.sqrt (∫ ω, (dI r ω) ^ 2 ∂P)
                  ≤ Real.sqrt ((h : ℝ) * ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P)) :=
                    Real.sqrt_le_sqrt (hdI_sq_int r)
                _ = Real.sqrt (h : ℝ) * Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) :=
                    Real.sqrt_mul hpos.le _
            · calc Real.sqrt (∫ ω, (dD s ω) ^ 2 ∂P)
                  ≤ Real.sqrt ((h : ℝ) ^ 2 * ∫ ω, (Kf ω) ^ 2 ∂P) :=
                    Real.sqrt_le_sqrt (hdD_sq_int s)
                _ = (h : ℝ) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P) := by
                    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
        _ = (1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
              (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) := by
            field_simp [hpos.ne']
    have hint_m : Integrable (fun ω ↦ (1 / (2 * (h : ℝ))) * |dI r ω * dD s ω|) P :=
      (((hdI_mem2 r).integrable_mul (hdD_mem2 s)).abs).const_mul _
    have haesm_m : AEStronglyMeasurable (fun ω ↦ (1 / (2 * (h : ℝ))) * (dI r ω * dD s ω)) P :=
      ((hdI_mem2 r).integrable_mul (hdD_mem2 s)).aestronglyMeasurable.const_mul _
    exact (eLpNorm_one_le_integral_of_bound haesm_m hint_m (.of_forall fun ω ↦ by
      rw [abs_mul, abs_of_pos (by positivity)])).trans (ENNReal.ofReal_le_ofReal hprod_le)
  have hDD_bound :
      eLpNorm (fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dD j ω)) 1 P ≤
        ENNReal.ofReal ((h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P) := by
    have haesm_dd : AEStronglyMeasurable (fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dD j ω)) P :=
      ((hdD_mem2 i).integrable_mul (hdD_mem2 j)).aestronglyMeasurable.const_mul _
    refine (eLpNorm_one_le_integral_of_bound haesm_dd (hKf_lp.integrable_sq.const_mul ((h : ℝ) / 2))
      ?_).trans (by rw [integral_const_mul])
    filter_upwards [hdD_le i, hdD_le j] with ω hi hj
    rw [abs_mul, abs_of_pos (by positivity), abs_mul]
    have hKf_nn : 0 ≤ Kf ω := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hi) hpos
    calc (1 / (2 * (h : ℝ))) * (|dD i ω| * |dD j ω|)
        ≤ (1 / (2 * (h : ℝ))) * (((h : ℝ) * Kf ω) * ((h : ℝ) * Kf ω)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hi hj (abs_nonneg _) (mul_nonneg hpos.le hKf_nn))
            (by positivity)
      _ = (h : ℝ) / 2 * (Kf ω) ^ 2 := by field_simp [hpos.ne']
  have hII_cond : P[fun ω ↦ dI i ω * dI j ω | ℱ t] =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ ∫ u in Ioc t (t + h), (G (Y u ω') (delayedEval τ φ Y u ω') u *
        (G (Y u ω') (delayedEval τ φ Y u ω') u)ᵀ) i j ∂nnvolume | ℱ t] ω := by
    have hprod_eq : (fun ω ↦ dI i ω * dI j ω) =
        fun ω ↦ ∑ k : Fin M, ∑ l : Fin M, dIk i k ω * dIk j l ω := by
      ext ω; simp only [dI, dIk, indepMultiIto_apply, ← Finset.sum_sub_distrib, Finset.sum_mul_sum]
    have hsum1 := condExp_finsetSum_apply (μ := P) (m := ℱ t)
      (f := fun k ω ↦ ∑ l : Fin M, dIk i k ω * dIk j l ω) fun k ↦
        integrable_finsetSum Finset.univ fun l _ ↦ (hmem_dIk i k).integrable_mul (hmem_dIk j l)
    have hsum2 (k : Fin M) := condExp_finsetSum_apply (μ := P) (m := ℱ t)
      (f := fun l ω ↦ dIk i k ω * dIk j l ω) fun l ↦ (hmem_dIk i k).integrable_mul (hmem_dIk j l)
    have hterm_ne (k l : Fin M) (hkl : k ≠ l) : P[fun ω ↦ dIk i k ω * dIk j l ω | ℱ t] =ᵐ[P] 0 :=
      hB.condExp_itoIntegral_sub_mul_of_ne hkl (hcB k) (hcB l) (hG_bi i k) (hG_bi j l) le_self_add
    have hterm_eq (k : Fin M) : P[fun ω ↦ dIk i k ω * dIk j k ω | ℱ t] =ᵐ[P]
        P[fun ω ↦ ∫ u in Ioc t (t + h), G (Y u ω) (delayedEval τ φ Y u ω) u i k *
          G (Y u ω) (delayedEval τ φ Y u ω) u j k ∂nnvolume | ℱ t] := by
      refine (condExp_itoIntegral_sub_mul_self (hB.coord_isFilteredPreBrownianReal k) (hcB k)
        (hG_bi i k) (hG_bi j k) (le_self_add : t ≤ t + h)).trans (condExp_congr_ae ?_)
      filter_upwards [itoCovariation_sub_eq_Ioc (hG_bi i k).locallyBrownianIntegrable
        (hG_bi j k).locallyBrownianIntegrable (le_self_add : t ≤ t + h)] with ω hcov
      rw [hcov]
      exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by
        simp only [ite_eq_left (hu.2.trans htT)]
    have hGG_int (k : Fin M) : Integrable (fun ω ↦ ∫ u in Ioc t (t + h),
        G (Y u ω) (delayedEval τ φ Y u ω) u i k *
          G (Y u ω) (delayedEval τ φ Y u ω) u j k ∂nnvolume) P := by
      have hGk_cont_fn : Continuous (fun p :
          EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦
            G p.1 p.2.1 p.2.2 i k * G p.1 p.2.1 p.2.2 j k) :=
        ((continuous_apply k).comp ((continuous_apply i).comp hG_cont)).mul
          ((continuous_apply k).comp ((continuous_apply j).comp hG_cont))
      refine (hKG_lp.integrable_sq.const_mul (h : ℝ)).mono'
        (aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous
          (adapted_eval_of_continuous hY hGk_cont_fn)
          (ae_continuous_eval_of_continuous hY hφ hGk_cont_fn) t (t + h)) ?_
      refine (abs_integral_Ioc_le_mul_of_bound htT (hKG_bdd.mono fun ω hω u hu ↦ ?_)).mono
        fun ω hω ↦ by simpa only [Real.norm_eq_abs] using hω
      rw [abs_mul, sq]
      exact mul_le_mul (hω u hu i k) (hω u hu j k) (abs_nonneg _)
        ((abs_nonneg _).trans (hω u hu i k))
    have hsum_gg := condExp_finsetSum_apply (μ := P) (m := ℱ t)
      (f := fun k ω ↦ ∫ u in Ioc t (t + h), G (Y u ω) (delayedEval τ φ Y u ω) u i k *
        G (Y u ω) (delayedEval τ φ Y u ω) u j k ∂nnvolume) hGG_int
    have hfin_int : ∀ᵐ ω ∂P, ∀ k : Fin M, IntegrableOn (fun u ↦
        G (Y u ω) (delayedEval τ φ Y u ω) u i k *
          G (Y u ω) (delayedEval τ φ Y u ω) u j k) (Ioc t (t + h)) nnvolume := by
      rw [ae_all_iff]; intro k
      filter_upwards [hY'.2.1, ae_continuous_delayedEval_of_sol hY hφ] with ω hYc hdYc
      have hGk_c : Continuous (fun u ↦ G (Y u ω) (delayedEval τ φ Y u ω) u i k *
          G (Y u ω) (delayedEval τ φ Y u ω) u j k) :=
        (((continuous_apply k).comp ((continuous_apply i).comp hG_cont)).mul
          ((continuous_apply k).comp ((continuous_apply j).comp hG_cont))).comp
            (hYc.prodMk (hdYc.prodMk continuous_id))
      exact (hGk_c.continuousOn.integrableOn_Icc (a := t) (b := t + h)).mono_set
        Ioc_subset_Icc_self
    have h_ae_ne : ∀ᵐ ω ∂P, ∀ k l : Fin M, k ≠ l →
        P[fun ω' ↦ dIk i k ω' * dIk j l ω' | ℱ t] ω = 0 := by
      rw [ae_all_iff]; intro k; rw [ae_all_iff]; intro l
      by_cases hkl : k = l
      · exact .of_forall fun _ hne ↦ absurd hkl hne
      · exact (hterm_ne k l hkl).mono fun ω hω _ ↦ hω
    have hcon_cov : P[fun ω ↦ ∑ k : Fin M, ∫ u in Ioc t (t + h),
        G (Y u ω) (delayedEval τ φ Y u ω) u i k *
          G (Y u ω) (delayedEval τ φ Y u ω) u j k ∂nnvolume | ℱ t] =ᵐ[P]
        P[fun ω ↦ ∫ u in Ioc t (t + h), (G (Y u ω) (delayedEval τ φ Y u ω) u *
          (G (Y u ω) (delayedEval τ φ Y u ω) u)ᵀ) i j ∂nnvolume | ℱ t] :=
      condExp_congr_ae (hfin_int.mono fun ω hω ↦ by
        dsimp only
        rw [← integral_finsetSum Finset.univ fun k _ ↦ hω k]
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
          simp only [Matrix.mul_apply, Matrix.transpose_apply])
    rw [hprod_eq]
    filter_upwards [hsum1, ae_all_iff.mpr hsum2, h_ae_ne, ae_all_iff.mpr hterm_eq,
      hsum_gg, hcon_cov] with ω hs1 hs2 hne heq hsg hcon
    rw [hs1]
    have hdiag : (∑ k : Fin M, P[fun ω' ↦ ∑ l : Fin M, dIk i k ω' * dIk j l ω' | ℱ t] ω) =
        ∑ k : Fin M, P[fun ω' ↦ ∫ u in Ioc t (t + h),
          G (Y u ω') (delayedEval τ φ Y u ω') u i k *
            G (Y u ω') (delayedEval τ φ Y u ω') u j k ∂nnvolume | ℱ t] ω := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hs2 k, Finset.sum_eq_single k (fun l _ hlk ↦ hne k l hlk.symm)
        (fun hkm ↦ absurd (Finset.mem_univ k) hkm)]
      exact heq k
    rw [hdiag, ← hsg, hcon]
  have hcov_diff_eq : (fun ω ↦ (1 / (2 * (h : ℝ))) *
        P[fun ω' ↦ ∫ u in Ioc t (t + h), (G (Y u ω') (delayedEval τ φ Y u ω') u *
          (G (Y u ω') (delayedEval τ φ Y u ω') u)ᵀ) i j ∂nnvolume | ℱ t] ω - g_cov t ω) =ᵐ[P]
      P[fun ω ↦ (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g_cov u ω ∂nnvolume) - g_cov t ω | ℱ t] := by
    have hg_I_int : Integrable (fun ω ↦ ∫ u in Ioc t (t + h), g_cov u ω ∂nnvolume) P :=
      (hKcov_int.const_mul (h : ℝ)).mono'
        (aestronglyMeasurable_integral_Ioc_of_adapted_ae_continuous hcov_ad hcov_cont t (t + h))
        ((abs_integral_Ioc_le_mul_of_bound htT hcov_bdd).mono fun ω hω ↦ by
          simpa only [Real.norm_eq_abs] using hω)
    have hcond_gt : P[g_cov t | ℱ t] = g_cov t :=
      condExp_of_stronglyMeasurable (ℱ.le t) (hcov_ad t).stronglyMeasurable (hcov_int t ht.le)
    have hcongr : P[fun ω ↦ (1 / (2 * (h : ℝ))) * ∫ u in Ioc t (t + h),
        (G (Y u ω) (delayedEval τ φ Y u ω) u *
          (G (Y u ω) (delayedEval τ φ Y u ω) u)ᵀ) i j ∂nnvolume | ℱ t] =ᵐ[P]
        P[fun ω ↦ (1 / (h : ℝ)) * ∫ u in Ioc t (t + h), g_cov u ω ∂nnvolume | ℱ t] :=
      condExp_congr_ae (.of_forall fun ω ↦ by
        dsimp only
        rw [← integral_const_mul (1 / (2 * (h : ℝ))), ← integral_const_mul (1 / (h : ℝ))]
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by dsimp only [g_cov]; ring)
    filter_upwards [condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (2 * (h : ℝ))) _,
      condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (h : ℝ)) _,
      condExp_sub_apply (μ := P) (m := ℱ t) (hg_I_int.const_mul (1 / (h : ℝ))) (hcov_int t ht.le),
      hcongr] with ω hs1 hs2 hsb hc
    rw [← hs1, hc, hs2]; rw [hsb, hs2, hcond_gt]
  have hdecomp : (fun ω ↦ P[fun ω' ↦ (1 / (2 * (h : ℝ))) *
        (((Y (t + h) ω').ofLp i - (Y t ω').ofLp i) *
          ((Y (t + h) ω').ofLp j - (Y t ω').ofLp j)) | ℱ t] ω - g_cov t ω) =ᵐ[P]
      (fun ω ↦ P[fun ω' ↦ (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g_cov u ω' ∂nnvolume) -
          g_cov t ω' | ℱ t] ω) +
      (P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dI i ω * dD j ω) | ℱ t] +
        P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dI j ω) | ℱ t] +
        P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dD j ω) | ℱ t]) := by
    have hinc_ae : (fun ω ↦ ((Y (t + h) ω).ofLp i - (Y t ω).ofLp i) *
          ((Y (t + h) ω).ofLp j - (Y t ω).ofLp j)) =ᵐ[P]
        fun ω ↦ dI i ω * dI j ω + dI i ω * dD j ω + dD i ω * dI j ω + dD i ω * dD j ω := by
      filter_upwards [sdde_increment_ae_eq hcB hY hG_bi i,
        sdde_increment_ae_eq hcB hY hG_bi j] with ω hi hj
      rw [hi t (t + h) le_self_add htT, hj t (t + h) le_self_add htT]; ring
    have hint1 : Integrable (fun ω ↦ dI i ω * dI j ω) P := (hdI_mem2 i).integrable_mul (hdI_mem2 j)
    have hint2 : Integrable (fun ω ↦ dI i ω * dD j ω) P := (hdI_mem2 i).integrable_mul (hdD_mem2 j)
    have hint3 : Integrable (fun ω ↦ dD i ω * dI j ω) P := (hdD_mem2 i).integrable_mul (hdI_mem2 j)
    have hint4 : Integrable (fun ω ↦ dD i ω * dD j ω) P := (hdD_mem2 i).integrable_mul (hdD_mem2 j)
    have hcongr : P[fun ω' ↦ (1 / (2 * (h : ℝ))) * (((Y (t + h) ω').ofLp i - (Y t ω').ofLp i) *
        ((Y (t + h) ω').ofLp j - (Y t ω').ofLp j)) | ℱ t] =ᵐ[P]
        P[fun ω' ↦ (1 / (2 * (h : ℝ))) *
          (dI i ω' * dI j ω' + dI i ω' * dD j ω' + dD i ω' * dI j ω' + dD i ω' * dD j ω') |
          ℱ t] := condExp_congr_ae (hinc_ae.mono fun ω hω ↦ by dsimp only at hω ⊢; rw [hω])
    filter_upwards [hcongr, condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (2 * (h : ℝ))) _,
      condExp_add ((hint1.add hint2).add hint3) hint4 (ℱ t),
      condExp_add (hint1.add hint2) hint3 (ℱ t),
      condExp_add hint1 hint2 (ℱ t),
      condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (2 * (h : ℝ))) (fun ω ↦ dI i ω * dD j ω),
      condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (2 * (h : ℝ))) (fun ω ↦ dD i ω * dI j ω),
      condExp_const_mul_apply (μ := P) (m := ℱ t) (1 / (2 * (h : ℝ))) (fun ω ↦ dD i ω * dD j ω),
      hII_cond, hcov_diff_eq] with ω hc hsa ha1 ha2 ha3 hs2 hs3 hs4 hii hcov
    have ha1' : P[fun ω ↦ dI i ω * dI j ω + dI i ω * dD j ω + dD i ω * dI j ω +
        dD i ω * dD j ω | ℱ t] ω =
        P[(fun ω ↦ dI i ω * dI j ω) + (fun ω ↦ dI i ω * dD j ω) +
          (fun ω ↦ dD i ω * dI j ω) | ℱ t] ω + P[fun ω ↦ dD i ω * dD j ω | ℱ t] ω := ha1
    have ha2' : P[(fun ω ↦ dI i ω * dI j ω) + (fun ω ↦ dI i ω * dD j ω) +
        (fun ω ↦ dD i ω * dI j ω) | ℱ t] ω =
        P[(fun ω ↦ dI i ω * dI j ω) + (fun ω ↦ dI i ω * dD j ω) | ℱ t] ω +
          P[fun ω ↦ dD i ω * dI j ω | ℱ t] ω := ha2
    have ha3' : P[(fun ω ↦ dI i ω * dI j ω) + (fun ω ↦ dI i ω * dD j ω) | ℱ t] ω =
        P[fun ω ↦ dI i ω * dI j ω | ℱ t] ω + P[fun ω ↦ dI i ω * dD j ω | ℱ t] ω := ha3
    dsimp only [Pi.add_apply] at hs2 hs3 hs4 hii hcov ⊢
    rw [hc, hsa, ha1', ha2', ha3', mul_add, mul_add, mul_add, ← hs2, ← hs3, ← hs4, hii]
    linarith [hcov]
  rw [eLpNorm_congr_ae hdecomp]
  have he1 : eLpNorm (fun ω ↦ P[fun ω' ↦ (1 / (h : ℝ)) *
      (∫ u in Ioc t (t + h), g_cov u ω' ∂nnvolume) - g_cov t ω' | ℱ t] ω) 1 P ≤
      eLpNorm (fun ω ↦ (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g_cov u ω ∂nnvolume) -
        g_cov t ω) 1 P := eLpNorm_condExp_le_eLpNorm _ le_rfl
  have he2 : eLpNorm (P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dI i ω * dD j ω) | ℱ t]) 1 P ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P))) :=
    (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (hcross_bound i j)
  have he3 : eLpNorm (P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dI j ω) | ℱ t]) 1 P ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P))) := by
    have heq : (fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dI j ω)) =
        fun ω ↦ (1 / (2 * (h : ℝ))) * (dI j ω * dD i ω) := by ext ω; ring
    rw [heq]; exact (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans (hcross_bound j i)
  have he4 : eLpNorm (P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dD j ω) | ℱ t]) 1 P ≤
      ENNReal.ofReal ((h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P) :=
    (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans hDD_bound
  have htri1 := eLpNorm_add_le (μ := P) (p := 1)
    (f := fun ω ↦ P[fun ω' ↦ (1 / (h : ℝ)) * (∫ u in Ioc t (t + h), g_cov u ω' ∂nnvolume) -
      g_cov t ω' | ℱ t] ω)
    (g := P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dI i ω * dD j ω) | ℱ t] +
      P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dI j ω) | ℱ t] +
      P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dD j ω) | ℱ t]) le_rfl
  have htri2 := eLpNorm_add_le (μ := P) (p := 1)
    (f := P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dI i ω * dD j ω) | ℱ t] +
      P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dI j ω) | ℱ t])
    (g := P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dD j ω) | ℱ t]) le_rfl
  have htri3 := eLpNorm_add_le (μ := P) (p := 1)
    (f := P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dI i ω * dD j ω) | ℱ t])
    (g := P[fun ω ↦ (1 / (2 * (h : ℝ))) * (dD i ω * dI j ω) | ℱ t]) le_rfl
  have hbound_sum : ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
      (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P))) +
      ENNReal.ofReal ((1 / 2 : ℝ) * Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P))) +
      ENNReal.ofReal ((h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P) =
      ENNReal.ofReal (Real.sqrt (h : ℝ) *
        (Real.sqrt ((M : ℝ) ^ 3 * ∫ ω, (KG ω) ^ 2 ∂P) * Real.sqrt (∫ ω, (Kf ω) ^ 2 ∂P)) +
        (h : ℝ) / 2 * ∫ ω, (Kf ω) ^ 2 ∂P) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc eLpNorm _ 1 P
      ≤ eLpNorm _ 1 P + eLpNorm _ 1 P := htri1
    _ ≤ eLpNorm _ 1 P + (eLpNorm _ 1 P + eLpNorm _ 1 P) := add_le_add le_rfl htri2
    _ ≤ eLpNorm _ 1 P + ((eLpNorm _ 1 P + eLpNorm _ 1 P) + eLpNorm _ 1 P) :=
        add_le_add le_rfl (add_le_add htri3 le_rfl)
    _ ≤ _ := by rw [← hbound_sum]; exact add_le_add he1 (add_le_add (add_le_add he2 he3) he4)

/-- **Second Kramers–Moyal coefficient (`D^{(2)}_{ij} = (1/2) (G Gᵀ)_{ij}`) in `ℱ t`-set-integral
form**: for every `A ∈ ℱ t`, the conditional set integral of `((Y_i(t+h) - Y_i(t))(Y_j(t+h) -
Y_j(t))) / (2h)` converges to `(1/2) ∫ ω in A, (G Gᵀ)_{ij}(Y_t, Y_{t-τ}, t) dP` as `h → 0⁺`. -/
theorem kramersMoyal_second_setIntegral {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : Fin M → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredIndepPreBrownian ℱ B P)
    (hcB : ∀ k, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω))
    {τ : Fin q → ℝ≥0} {φ : ℝ → EuclideanSpace ℝ (Fin N)}
    {f : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      EuclideanSpace ℝ (Fin N)}
    {G : EuclideanSpace ℝ (Fin N) → (Fin q → EuclideanSpace ℝ (Fin N)) → ℝ≥0 →
      Matrix (Fin N) (Fin M) ℝ}
    {Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin N)} {T : ℝ≥0}
    (hY : IsItoSDDESolution hB τ φ f G Y T) (hφ : ContinuousOn φ (Set.Iic 0))
    (hf_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ f p.1 p.2.1 p.2.2)
    (hG_cont : Continuous fun p :
      EuclideanSpace ℝ (Fin N) × (Fin q → EuclideanSpace ℝ (Fin N)) × ℝ≥0 ↦ G p.1 p.2.1 p.2.2)
    (hf_bound : ∃ Kf : Ω → ℝ, MemLp Kf 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bound : ∃ KG : Ω → ℝ, MemLp KG 2 P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {t : ℝ≥0} (ht : t < T) (i j : Fin N) {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    Tendsto (fun h : ℝ≥0 ↦ ∫ ω in A, (1 / (2 * (h : ℝ))) *
        (((Y (t + h) ω).ofLp i - (Y t ω).ofLp i) *
          ((Y (t + h) ω).ofLp j - (Y t ω).ofLp j)) ∂P)
      (𝓝[>] 0) (𝓝 (∫ ω in A, (1 / 2 : ℝ) * ((G (Y t ω) (delayedEval τ φ Y t ω) t *
        (G (Y t ω) (delayedEval τ φ Y t ω) t)ᵀ) i j) ∂P)) := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨Kf, hKf_lp, hKf_bdd⟩ := hf_bound
  obtain ⟨KG, hKG_lp, hKG_bdd⟩ := hG_bound
  have hG_bi : ∀ r k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s r k else 0) := fun r k ↦
    brownianIntegrable_ite_le_of_memLp_bound (hY'.2.2.2.1 r k) hKG_lp
      (hKG_bdd.mono fun ω hω s hs ↦ hω s hs r k)
  obtain ⟨_, _, _, _, hcov_int⟩ := sdde_cov_props hY hφ hG_cont hKG_lp hKG_bdd i j
  refine tendsto_setIntegral_of_tendsto_eLpNorm_condExp
    (kramersMoyal_second hB hcB hY hφ hf_cont hG_cont ⟨Kf, hKf_lp, hKf_bdd⟩
      ⟨KG, hKG_lp, hKG_bdd⟩ ht i j) ?_ (hcov_int t ht.le) hA
  filter_upwards [Ioo_mem_nhdsGT (tsub_pos_of_lt ht)] with h hh
  have htT : t + h ≤ T := add_le_of_le_tsub_left_of_le ht.le hh.2.le
  exact ((memLp_sdde_inc_two hB hcB hY hφ hf_cont hKf_lp hKf_bdd hG_bi htT i).integrable_mul
    (memLp_sdde_inc_two hB hcB hY hφ hf_cont hKf_lp hKf_bdd hG_bi htT j)).const_mul _

/-- **Typo witness for `paper.tex:177`**: `D^{(2)}_{00}` for a `1`-dimensional SDDE driven by
`M = 2` independent Brownian motions equals `(1/2) ∑_{k < 2} G_{0k}^2 = 1`, whereas truncating the
sum at `m = 1` gives `1/2 ≠ 1`. -/
theorem kramersMoyal_second_typo_witness :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (P : @Measure Ω mΩ)
      (_ : @IsProbabilityMeasure Ω mΩ P) (ℱ : Filtration ℝ≥0 mΩ)
      (B : Fin 2 → ℝ≥0 → Ω → ℝ) (hB : IsFilteredIndepPreBrownian ℱ B P)
      (G : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
        Matrix (Fin 1) (Fin 2) ℝ)
      (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1)),
      let m : ℕ := 1
      let φ : ℝ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
      IsItoSDDESolution hB (fun _ ↦ 1) φ 0 G Y 1 ∧
      Tendsto (fun h : ℝ≥0 ↦ eLpNorm (fun ω ↦
          P[fun ω' ↦ (1 / (2 * (h : ℝ))) *
            (((Y ((1 / 2 : ℝ≥0) + h) ω').ofLp 0 - (Y (1 / 2 : ℝ≥0) ω').ofLp 0) *
              ((Y ((1 / 2 : ℝ≥0) + h) ω').ofLp 0 - (Y (1 / 2 : ℝ≥0) ω').ofLp 0)) | ℱ (1 / 2)] ω -
          1) 1 P) (𝓝[>] 0) (𝓝 0) ∧
      ((1 / 2 : ℝ) * ∑ k : Fin m,
        G (WithLp.toLp 2 fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 0) (1 / 2) 0 ⟨k.1, by omega⟩ *
        G (WithLp.toLp 2 fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 0) (1 / 2) 0
          ⟨k.1, by omega⟩) = (1 / 2 : ℝ) ∧
      ((1 / 2 : ℝ) * ∑ k : Fin m,
        G (WithLp.toLp 2 fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 0) (1 / 2) 0 ⟨k.1, by omega⟩ *
        G (WithLp.toLp 2 fun _ ↦ 0) (fun _ ↦ WithLp.toLp 2 fun _ ↦ 0) (1 / 2) 0
          ⟨k.1, by omega⟩) ≠ 1 := by
  let Ω := MultiWienerSpace (Fin 2); let P := multiWienerMeasure (Fin 2)
  let ℱ := multiWienerFiltration (Fin 2); let B : Fin 2 → ℝ≥0 → Ω → ℝ := multiWienerCoord
  have hB : IsFilteredIndepPreBrownian ℱ B P :=
    ProbabilityTheory.isFilteredIndepPreBrownian_multiWiener (Fin 2)
  have hcB : ∀ k : Fin 2, ∀ᵐ ω ∂P, Continuous (fun s ↦ B k s ω) := fun k ↦
    .of_forall (continuous_multiWienerCoord k)
  let G : EuclideanSpace ℝ (Fin 1) → (Fin 1 → EuclideanSpace ℝ (Fin 1)) → ℝ≥0 →
      Matrix (Fin 1) (Fin 2) ℝ := fun _ _ _ ↦ Matrix.of fun _ _ ↦ (1 : ℝ)
  let Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun t ω ↦ WithLp.toLp 2 fun _ ↦ B 0 t ω + B 1 t ω
  have hsol : IsItoSDDESolution hB (fun _ ↦ 1) (fun _ ↦ 0) 0 G Y 1 := by
    rw [isItoSDDESolution_iff]
    refine ⟨fun t ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).measurable.comp (by
        let _ : MeasurableSpace Ω := ℱ t
        exact measurable_pi_iff.mpr fun _ ↦
          (adapted_multiWienerCoord 0 t).add (adapted_multiWienerCoord 1 t)),
      .of_forall fun ω ↦ (PiLp.continuous_toLp 2 (fun _ : Fin 1 ↦ ℝ)).comp (continuous_pi fun _ ↦
        (continuous_multiWienerCoord 0 ω).add (continuous_multiWienerCoord 1 ω)),
      .of_forall fun ω ↦ by ext i; simp [Y, B, multiWienerCoord_zero],
      fun _ _ ↦ (locallyBrownianIntegrable_const_iff (P := P)).mpr stronglyMeasurable_const,
      fun _ ↦ .of_forall fun _ ↦ integrableOn_zero,
      fun i ↦ ?_⟩
    have h0 := (hB.coord_isFilteredPreBrownianReal 0).localItoIntegral_one_indist (hcB 0)
    have h1 := (hB.coord_isFilteredPreBrownianReal 1).localItoIntegral_one_indist (hcB 1)
    filter_upwards [h0, h1] with ω h0ω h1ω t _
    have hG0 (k : Fin 2) :
        (fun s ω' ↦ G (Y s ω') (delayedEval (fun _ ↦ 1) (fun _ ↦ 0) Y s ω') s i k) =
        (1 : ℝ≥0 → Ω → ℝ) := rfl
    rw [multiLocalItoIntegral_apply, Fin.sum_univ_two, hG0 0, hG0 1, h0ω t, h1ω t]
    simp [Y, B, multiWienerCoord_zero]
  have hkm := kramersMoyal_second hB hcB hsol continuousOn_const continuous_const continuous_const
    ⟨fun _ ↦ 0, memLp_const 0, .of_forall fun _ _ _ _ ↦ by simp⟩
    ⟨fun _ ↦ 1, memLp_const 1, .of_forall fun _ _ _ _ _ ↦ by simp [G]⟩
    (by norm_num : (1 / 2 : ℝ≥0) < 1) 0 0
  have hcov_one : ∀ s ω, (1 / 2 : ℝ) * ((G (Y s ω) (delayedEval (fun _ ↦ 1) (fun _ ↦ 0) Y s ω) s *
      (G (Y s ω) (delayedEval (fun _ ↦ 1) (fun _ ↦ 0) Y s ω) s)ᵀ) 0 0) = 1 := fun _ _ ↦ by
    simp [G, Matrix.mul_apply]
  simp_rw [hcov_one] at hkm
  refine ⟨Ω, inferInstance, P, inferInstance, ℱ, B, hB, G, Y, hsol, hkm, ?_, ?_⟩
  · simp [G]
  · simp [G]

end Papers.arxiv_2305_04056

end
end
