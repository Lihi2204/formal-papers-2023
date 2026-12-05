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

import PaperLib.Probability.StochasticCalculus.ItoIntegral.BurkholderDavisGundy
import PaperLib.Probability.StochasticCalculus.ItoIntegral.Elementary
import PaperLib.Probability.StochasticCalculus.LocalIntegral.Localization
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx

/-!
# Vanishing of Higher-Order Kramers–Moyal Coefficients (`υ ≥ 3`)

Formalization of the third- and higher-order Kramers–Moyal jump-moment limit
(`D^{(υ)}_{j₁…j_υ} = 0`, `paper.tex:178`) for multidimensional Itô SDDEs via the continuous-time
Burkholder–Davis–Gundy inequality (`kramersMoyal_higher`).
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


private lemma itoIntegral_sub_eq_Ioc_indist {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H) {s t : ℝ≥0} (hst : s ≤ t) :
    hW.itoIntegral (fun u ω ↦
        (if u ≤ t then H u ω else 0) - (if u ≤ s then H u ω else 0)) t =ᵐ[P]
      fun ω ↦ hW.itoIntegral H t ω - hW.itoIntegral H s ω := by
  have ht_bi := hH.ite_le_const t
  have hs_bi := hH.ite_le_const s
  filter_upwards [(hW.itoIntegral_sub_indist hc ht_bi hs_bi).ae_eq_eval t,
    (hW.itoIntegral_indicator_Iic_indist hc hH t).ae_eq_eval t,
    (hW.itoIntegral_indicator_Iic_indist hc hH s).ae_eq_eval t] with ω hsub ht_eq hs_eq
  have hsub' : hW.itoIntegral (fun u ω' ↦ (if u ≤ t then H u ω' else 0) -
      (if u ≤ s then H u ω' else 0)) t ω =
      hW.itoIntegral (fun u ω' ↦ if u ≤ t then H u ω' else 0) t ω -
        hW.itoIntegral (fun u ω' ↦ if u ≤ s then H u ω' else 0) t ω := hsub
  rw [hsub', ht_eq, hs_eq, min_self, min_eq_right hst]

private lemma abs_prod_fin_le_sum_rpow {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    |∏ r : Fin n, a r| ≤ ∑ r : Fin n, |a r| ^ (n : ℝ) := by
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne (fun r : Fin n ↦ |a r|)
  have hle : ∀ r : Fin n, |a r| ≤ |a r₀| := fun r ↦ by
    simpa [hr₀] using Finset.le_sup' (fun r : Fin n ↦ |a r|) (Finset.mem_univ r)
  calc |∏ r : Fin n, a r|
      = ∏ r : Fin n, |a r| := Finset.abs_prod Finset.univ a
    _ ≤ ∏ _ : Fin n, |a r₀| :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun r _ ↦ hle r
    _ = |a r₀| ^ n := by simp
    _ = |a r₀| ^ (n : ℝ) := (Real.rpow_natCast |a r₀| n).symm
    _ ≤ ∑ r : Fin n, |a r| ^ (n : ℝ) :=
        Finset.single_le_sum (fun r _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ r₀)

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

private lemma rpow_add_nonneg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℝ} (hp : 0 ≤ p) :
    (a + b) ^ p ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
  have hm : a + b ≤ 2 * max a b := by
    have := le_max_left a b; have := le_max_right a b; linarith
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := Real.rpow_le_rpow (add_nonneg ha hb) hm hp
    _ = (2 : ℝ) ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ (2 : ℝ) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg zero_le_two _)
        rcases le_total a b with h | h
        · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha p]
        · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb p]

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


private lemma integral_rpow_itoIntegral_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun s ↦ W s ω))
    {H : ℝ≥0 → Ω → ℝ} (hH : BrownianIntegrable ℱ P H)
    {K : Ω → ℝ} {p : ℝ} (hp : 2 ≤ p) (hK_pow : Integrable (fun ω ↦ |K ω| ^ p) P)
    {t h : ℝ≥0} (hbdd : ∀ᵐ ω ∂P, ∀ u ∈ Ioc t (t + h), |H u ω| ≤ K ω) :
    Integrable (fun ω ↦ |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ^ p) P ∧
    ∫ ω, |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ^ p ∂P ≤
      brownianBdgConst p * ((h : ℝ) ^ (p / 2) * ∫ ω, |K ω| ^ p ∂P) := by
  have := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_two hp
  let Hh : ℝ≥0 → Ω → ℝ := fun u ω ↦
    (if u ≤ t + h then H u ω else 0) - (if u ≤ t then H u ω else 0)
  have hHh_bi : BrownianIntegrable ℱ P Hh :=
    (hH.ite_le_const (t + h)).sub (hH.ite_le_const t)
  have hHh_eq := itoIntegral_sub_eq_Ioc_indist hW hc hH (le_self_add : t ≤ t + h)
  have hHh_sm : StronglyMeasurable (Function.uncurry fun s ω ↦ (Hh s ω) ^ 2) :=
    (continuous_pow 2).comp_stronglyMeasurable
      (hHh_bi.isStronglyPredictable.mono ℱ.predictable_le_prod)
  have hQ_aem : AEStronglyMeasurable
      (fun ω ↦ (∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P := by
    have hsm : StronglyMeasurable (fun ω ↦ ∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume) := by
      simpa only [← nnvolume_def] using
        hHh_sm.integral_prod_left (μ := nnvolume.restrict (Ioc 0 (t + h)))
    exact (hsm.aemeasurable.pow_const (p / 2)).aestronglyMeasurable
  have hQ_le : ∀ᵐ ω ∂P,
      (∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume) ^ (p / 2) ≤
        (h : ℝ) ^ (p / 2) * |K ω| ^ p := by
    filter_upwards [hbdd, hHh_bi.locallyBrownianIntegrable.ae_integrableOn_sq]
      with ω hω hsq
    have hvol : nnvolume.real (Ioc t (t + h)) = (h : ℝ) := by
      rw [Measure.real_def, nnvolume_Ioc, ENNReal.coe_toReal, add_tsub_cancel_left]
    have hsq_all : IntegrableOn (fun s ↦ (Hh s ω) ^ 2) (Ioc 0 (t + h)) nnvolume := hsq (t + h)
    have hdisj : Disjoint (Ioc (0 : ℝ≥0) t) (Ioc t (t + h)) :=
      Set.disjoint_left.mpr fun _ a b ↦ a.2.not_gt b.1
    have hu := setIntegral_union hdisj measurableSet_Ioc
      (hsq_all.mono_set (Ioc_subset_Ioc_right le_self_add))
      (hsq_all.mono_set (Ioc_subset_Ioc_left (zero_le : (0 : ℝ≥0) ≤ t)))
    rw [Set.Ioc_union_Ioc_eq_Ioc (zero_le : (0 : ℝ≥0) ≤ t) (le_self_add : t ≤ t + h)] at hu
    have h0 : ∫ s in Ioc 0 t, (Hh s ω) ^ 2 ∂nnvolume = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
        simp [Hh, hs.2, hs.2.trans le_self_add]
    have hsub_le : ∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume ≤ (h : ℝ) * (K ω) ^ 2 := by
      calc ∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume
          = ∫ s in Ioc t (t + h), (Hh s ω) ^ 2 ∂nnvolume := by linarith
        _ ≤ ∫ _ in Ioc t (t + h), (K ω) ^ 2 ∂nnvolume := by
            refine integral_mono_of_nonneg (.of_forall fun _ ↦ sq_nonneg _)
              (integrableOn_const (by simp [nnvolume_Ioc])) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            rw [show Hh s ω = H s ω by simp [Hh, hs.2, not_le.mpr hs.1]]
            exact sq_le_sq.mpr (by
              rw [abs_of_nonneg ((abs_nonneg _).trans (hω s hs))]; exact hω s hs)
        _ = (h : ℝ) * (K ω) ^ 2 := by rw [setIntegral_const, hvol, smul_eq_mul]
    calc (∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume) ^ (p / 2)
        ≤ ((h : ℝ) * (K ω) ^ 2) ^ (p / 2) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hsub_le (by positivity)
      _ = (h : ℝ) ^ (p / 2) * ((K ω) ^ 2) ^ (p / 2) :=
          Real.mul_rpow h.coe_nonneg (sq_nonneg _)
      _ = (h : ℝ) ^ (p / 2) * |K ω| ^ p := by
          congr 1; rw [← sq_abs (K ω), ← Real.rpow_natCast |K ω| 2, Nat.cast_ofNat,
            ← Real.rpow_mul (abs_nonneg _), show (2 : ℝ) * (p / 2) = p by ring]
  have hQ_int : Integrable
      (fun ω ↦ (∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume) ^ (p / 2)) P :=
    (hK_pow.const_mul ((h : ℝ) ^ (p / 2))).mono' hQ_aem (hQ_le.mono fun ω hω ↦ by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _)])
  let S (ω : Ω) : ℝ := sSup ((fun s ↦ |hW.itoIntegral Hh s ω|) '' Set.Icc 0 (t + h))
  have hS_lp : MemLp S (ENNReal.ofReal p) P :=
    hW.memLp_sSup_abs_itoIntegral_ofReal hc hHh_bi (t + h) hp hQ_int
  have hS_pow_int : Integrable (fun ω ↦ (S ω) ^ p) P := by
    have hS_nn : ∀ᵐ ω ∂P, 0 ≤ S ω := (hW.ae_continuous_itoIntegral hc hHh_bi).mono fun ω _ ↦
      Real.sSup_nonneg' ⟨|hW.itoIntegral Hh 0 ω|, ⟨0, ⟨le_rfl, zero_le⟩, rfl⟩, abs_nonneg _⟩
    have h1 : Integrable (fun ω ↦ ‖S ω‖ ^ p) P := by
      simpa only [ENNReal.toReal_ofReal hp0.le] using
        hS_lp.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    exact h1.congr (hS_nn.mono fun ω hω ↦ by simp [Real.norm_of_nonneg hω])
  have hd_le_S : ∀ᵐ ω ∂P, |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ≤ S ω := by
    filter_upwards [hW.ae_continuous_itoIntegral hc hHh_bi, hHh_eq] with ω hcI heq
    have hbdd' : BddAbove ((fun s ↦ |hW.itoIntegral Hh s ω|) '' Set.Icc 0 (t + h)) :=
      (isCompact_Icc.image hcI.abs).bddAbove
    rw [← heq]
    exact le_csSup hbdd' ⟨t + h, ⟨zero_le, le_rfl⟩, rfl⟩
  have hd_aem : AEStronglyMeasurable
      (fun ω ↦ |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ^ p) P := by
    have hm := ((hW.memLp_itoIntegral hc hH (t + h)).sub
      (hW.memLp_itoIntegral hc hH t)).aestronglyMeasurable
    exact (hm.aemeasurable.norm.pow_const p).aestronglyMeasurable
  have hd_pow_le : ∀ᵐ ω ∂P,
      |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ^ p ≤ (S ω) ^ p :=
    hd_le_S.mono fun ω hω ↦ Real.rpow_le_rpow (abs_nonneg _) hω hp0.le
  have hd_pow_int : Integrable
      (fun ω ↦ |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ^ p) P :=
    hS_pow_int.mono' hd_aem (hd_pow_le.mono fun ω hω ↦ by
      rwa [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)])
  refine ⟨hd_pow_int, ?_⟩
  calc ∫ ω, |hW.itoIntegral H (t + h) ω - hW.itoIntegral H t ω| ^ p ∂P
      ≤ ∫ ω, (S ω) ^ p ∂P := integral_mono_ae hd_pow_int hS_pow_int hd_pow_le
    _ ≤ brownianBdgConst p *
          ∫ ω, (∫ s in Ioc 0 (t + h), (Hh s ω) ^ 2 ∂nnvolume) ^ (p / 2) ∂P :=
        hW.integral_rpow_sSup_abs_itoIntegral_le hc hHh_bi (t + h) hp hQ_int
    _ ≤ brownianBdgConst p * ((h : ℝ) ^ (p / 2) * ∫ ω, |K ω| ^ p ∂P) := by
        refine mul_le_mul_of_nonneg_left ?_ (brownianBdgConst_pos (by linarith)).le
        rw [← integral_const_mul]
        exact integral_mono_ae hQ_int (hK_pow.const_mul _) hQ_le


/-- **Higher Kramers–Moyal coefficients (`D^{(υ)}_{j₁…j_υ} = 0`, `υ ≥ 3`)**: conditional
increment product limit in `L¹(P)` as `h → 0⁺`, proved via the continuous-time
Burkholder–Davis–Gundy inequality. -/
theorem kramersMoyal_higher {N M q : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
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
    {υ : ℕ} (hυ : 3 ≤ υ)
    (hf_bound : ∃ Kf : Ω → ℝ, MemLp Kf υ P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i,
      |(f (Y s ω) (delayedEval τ φ Y s ω) s).ofLp i| ≤ Kf ω)
    (hG_bound : ∃ KG : Ω → ℝ, MemLp KG υ P ∧ ∀ᵐ ω ∂P, ∀ s ≤ T, ∀ i k,
      |G (Y s ω) (delayedEval τ φ Y s ω) s i k| ≤ KG ω)
    {t : ℝ≥0} (ht : t < T) (j : Fin υ → Fin N) :
    Tendsto (fun h : ℝ≥0 ↦ eLpNorm (P[fun ω' ↦ (1 / ((υ.factorial : ℝ) * (h : ℝ))) *
        ∏ r : Fin υ, ((Y (t + h) ω').ofLp (j r) - (Y t ω').ofLp (j r)) | ℱ t]) 1 P)
      (𝓝[>] 0) (𝓝 0) := by
  have := hB.isProbabilityMeasure
  have hY' := (isItoSDDESolution_iff hB τ φ f G Y T).mp hY
  obtain ⟨Kf, hKf_lp, hKf_bdd⟩ := hf_bound
  obtain ⟨KG, hKG_lp, hKG_bdd⟩ := hG_bound
  have h2υ : (2 : ℝ≥0∞) ≤ (υ : ℝ≥0∞) := Nat.cast_le.mpr (by omega : 2 ≤ υ)
  have hυ_pos : 0 < υ := by omega
  have hυ2 : (2 : ℝ) ≤ (υ : ℝ) := by exact_mod_cast (by omega : 2 ≤ υ)
  have hG_bi : ∀ r k, BrownianIntegrable ℱ P
      (fun s ω ↦ if s ≤ T then G (Y s ω) (delayedEval τ φ Y s ω) s r k else 0) := fun r k ↦
    brownianIntegrable_ite_le_of_memLp_bound (hY'.2.2.2.1 r k) (hKG_lp.mono_exponent h2υ)
      (hKG_bdd.mono fun ω hω s hs ↦ hω s hs r k)
  let H_trunc (r : Fin N) (k : Fin M) (u : ℝ≥0) (ω : Ω) : ℝ :=
    if u ≤ T then G (Y u ω) (delayedEval τ φ Y u ω) u r k else 0
  let C_const : ℝ := (υ : ℝ) * (2 : ℝ) ^ (υ : ℝ) *
    ((M : ℝ) ^ (υ : ℝ) * (M : ℝ) * (brownianBdgConst (υ : ℝ) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P) +
      ((T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P)) / (υ.factorial : ℝ)
  have hKf_pow : Integrable (fun ω ↦ |Kf ω| ^ (υ : ℝ)) P := by
    simpa only [ENNReal.toReal_natCast, Real.norm_eq_abs] using
      hKf_lp.integrable_norm_rpow (by positivity) (by simp)
  have hKG_pow : Integrable (fun ω ↦ |KG ω| ^ (υ : ℝ)) P := by
    simpa only [ENNReal.toReal_natCast, Real.norm_eq_abs] using
      hKG_lp.integrable_norm_rpow (by positivity) (by simp)
  have h_lim : Tendsto (fun h : ℝ≥0 ↦
      ENNReal.ofReal (C_const * (h : ℝ) ^ ((υ : ℝ) / 2 - 1))) (𝓝[>] 0) (𝓝 0) := by
    have hpow_pos : (0 : ℝ) < (υ : ℝ) / 2 - 1 := by
      have : (3 : ℝ) ≤ (υ : ℝ) := Nat.cast_le.mpr hυ; linarith
    have hcont : Continuous (fun h : ℝ≥0 ↦ C_const * (h : ℝ) ^ ((υ : ℝ) / 2 - 1)) :=
      continuous_const.mul (NNReal.continuous_coe.rpow_const fun _ ↦ Or.inr hpow_pos.le)
    have h0 : Tendsto (fun h : ℝ≥0 ↦ C_const * (h : ℝ) ^ ((υ : ℝ) / 2 - 1)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow hpow_pos.ne'] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (ENNReal.tendsto_ofReal h0).trans_eq (by simp)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_lim
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [Ioo_mem_nhdsGT (tsub_pos_of_lt ht)] with h hh
  have hpos : (0 : ℝ) < (h : ℝ) := hh.1
  have htT : t + h ≤ T := add_le_of_le_tsub_left_of_le ht.le hh.2.le
  let dIk (r : Fin N) (k : Fin M) (ω : Ω) : ℝ :=
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc r k) (t + h) ω -
    (hB.coord_isFilteredPreBrownianReal k).itoIntegral (H_trunc r k) t ω
  let dI (r : Fin N) (ω : Ω) : ℝ := ∑ k : Fin M, dIk r k ω
  let dD (r : Fin N) (ω : Ω) : ℝ :=
    ∫ u in Ioc t (t + h), (f (Y u ω) (delayedEval τ φ Y u ω) u).ofLp r ∂nnvolume
  have hdIk_bdg (r : Fin N) (k : Fin M) := integral_rpow_itoIntegral_sub_le
    (hB.coord_isFilteredPreBrownianReal k) (hcB k) (hG_bi r k) hυ2 hKG_pow
    (hKG_bdd.mono fun ω hω u hu ↦ by
      rw [ite_eq_left (hu.2.trans htT)]
      exact hω u (hu.2.trans htT) r k)
  have hdI_pow (r : Fin N) :
      Integrable (fun ω ↦ |dI r ω| ^ (υ : ℝ)) P ∧
      ∫ ω, |dI r ω| ^ (υ : ℝ) ∂P ≤ (M : ℝ) ^ (υ : ℝ) * (M : ℝ) *
        (brownianBdgConst (υ : ℝ) * ((h : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P)) := by
    have haes : AEStronglyMeasurable (fun ω ↦ |dI r ω| ^ (υ : ℝ)) P := by
      have hm := Finset.aestronglyMeasurable_fun_sum Finset.univ fun k _ ↦
        (((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral (hcB k) (hG_bi r k) (t + h)).sub
          ((hB.coord_isFilteredPreBrownianReal k).memLp_itoIntegral
            (hcB k) (hG_bi r k) t)).aestronglyMeasurable
      exact (hm.aemeasurable.norm.pow_const (υ : ℝ)).aestronglyMeasurable
    have hle (ω : Ω) :
        |dI r ω| ^ (υ : ℝ) ≤ (M : ℝ) ^ (υ : ℝ) * ∑ k : Fin M, |dIk r k ω| ^ (υ : ℝ) :=
      (Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans
        (rpow_abs_sum_fin_le (n := M) (m := υ) hυ_pos fun k ↦ dIk r k ω)
    have hsum_int : Integrable
        (fun ω ↦ (M : ℝ) ^ (υ : ℝ) * ∑ k : Fin M, |dIk r k ω| ^ (υ : ℝ)) P :=
      (integrable_finsetSum Finset.univ fun k _ ↦ (hdIk_bdg r k).1).const_mul _
    have hint_dI : Integrable (fun ω ↦ |dI r ω| ^ (υ : ℝ)) P :=
      hsum_int.mono' haes (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hle ω)
    refine ⟨hint_dI, ?_⟩
    calc ∫ ω, |dI r ω| ^ (υ : ℝ) ∂P
        ≤ ∫ ω, (M : ℝ) ^ (υ : ℝ) * ∑ k : Fin M, |dIk r k ω| ^ (υ : ℝ) ∂P :=
          integral_mono hint_dI hsum_int hle
      _ = (M : ℝ) ^ (υ : ℝ) * ∑ k : Fin M, ∫ ω, |dIk r k ω| ^ (υ : ℝ) ∂P := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ (hdIk_bdg r k).1]
      _ ≤ (M : ℝ) ^ (υ : ℝ) * ∑ _ : Fin M,
            (brownianBdgConst (υ : ℝ) * ((h : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hdIk_bdg r k).2) (by positivity)
      _ = (M : ℝ) ^ (υ : ℝ) * (M : ℝ) *
            (brownianBdgConst (υ : ℝ) * ((h : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hdD_pow (r : Fin N) :
      Integrable (fun ω ↦ |dD r ω| ^ (υ : ℝ)) P ∧
      ∫ ω, |dD r ω| ^ (υ : ℝ) ∂P ≤
        (h : ℝ) ^ ((υ : ℝ) / 2) * ((T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P) := by
    have hmem_dD : MemLp (dD r) υ P := memLp_sdde_dD hY hφ hf_cont hKf_lp hKf_bdd htT r
    have hint_dD : Integrable (fun ω ↦ |dD r ω| ^ (υ : ℝ)) P := by
      simpa only [ENNReal.toReal_natCast, Real.norm_eq_abs] using
        hmem_dD.integrable_norm_rpow (by positivity) (by simp)
    have hle : ∀ᵐ ω ∂P, |dD r ω| ^ (υ : ℝ) ≤ (h : ℝ) ^ (υ : ℝ) * |Kf ω| ^ (υ : ℝ) := by
      filter_upwards [abs_integral_Ioc_le_mul_of_bound htT
        (hKf_bdd.mono fun ω hω u hu ↦ hω u hu r)] with ω hω
      calc |dD r ω| ^ (υ : ℝ)
          ≤ ((h : ℝ) * |Kf ω|) ^ (υ : ℝ) :=
            Real.rpow_le_rpow (abs_nonneg _) (hω.trans (mul_le_mul_of_nonneg_left (le_abs_self _)
              hpos.le)) (by positivity)
        _ = (h : ℝ) ^ (υ : ℝ) * |Kf ω| ^ (υ : ℝ) := Real.mul_rpow hpos.le (abs_nonneg _)
    have hpow_le : (h : ℝ) ^ (υ : ℝ) ≤ (h : ℝ) ^ ((υ : ℝ) / 2) * (T : ℝ) ^ ((υ : ℝ) / 2) := by
      have h_eq : (h : ℝ) ^ (υ : ℝ) = (h : ℝ) ^ ((υ : ℝ) / 2) * (h : ℝ) ^ ((υ : ℝ) / 2) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      rw [h_eq]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le
        (NNReal.coe_le_coe.mpr ((le_add_self : h ≤ t + h).trans htT)) (by positivity))
        (by positivity)
    refine ⟨hint_dD, ?_⟩
    calc ∫ ω, |dD r ω| ^ (υ : ℝ) ∂P
        ≤ ∫ ω, (h : ℝ) ^ (υ : ℝ) * |Kf ω| ^ (υ : ℝ) ∂P :=
          integral_mono_ae hint_dD (hKf_pow.const_mul _) hle
      _ = (h : ℝ) ^ (υ : ℝ) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P := integral_const_mul _ _
      _ ≤ (h : ℝ) ^ ((υ : ℝ) / 2) * (T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P :=
          mul_le_mul_of_nonneg_right hpow_le
            (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      _ = (h : ℝ) ^ ((υ : ℝ) / 2) * ((T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P) := by
          ring
  have hprod_bound : ∀ᵐ ω ∂P,
      |(1 / ((υ.factorial : ℝ) * (h : ℝ))) *
          ∏ r : Fin υ, ((Y (t + h) ω).ofLp (j r) - (Y t ω).ofLp (j r))| ≤
        (1 / ((υ.factorial : ℝ) * (h : ℝ))) * ∑ r : Fin υ, (2 : ℝ) ^ (υ : ℝ) *
          (|dI (j r) ω| ^ (υ : ℝ) + |dD (j r) ω| ^ (υ : ℝ)) := by
    have h_ae := ae_all_iff.mpr fun r : Fin υ ↦ sdde_increment_ae_eq hcB hY hG_bi (j r)
    filter_upwards [h_ae] with ω hω
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (abs_prod_fin_le_sum_rpow hυ_pos _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
    have heq : (Y (t + h) ω).ofLp (j r) - (Y t ω).ofLp (j r) = dI (j r) ω + dD (j r) ω := by
      simpa only [dI, dIk, H_trunc, indepMultiIto_apply, Finset.sum_sub_distrib] using
        hω r t (t + h) le_self_add htT
    rw [heq]
    calc |dI (j r) ω + dD (j r) ω| ^ (υ : ℝ)
        ≤ (|dI (j r) ω| + |dD (j r) ω|) ^ (υ : ℝ) :=
          Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ (υ : ℝ) * (|dI (j r) ω| ^ (υ : ℝ) + |dD (j r) ω| ^ (υ : ℝ)) :=
          rpow_add_nonneg_le (abs_nonneg _) (abs_nonneg _) (by positivity)
  let term (r : Fin υ) (ω : Ω) : ℝ :=
    (2 : ℝ) ^ (υ : ℝ) * (|dI (j r) ω| ^ (υ : ℝ) + |dD (j r) ω| ^ (υ : ℝ))
  let G_dom (ω : Ω) : ℝ := (1 / ((υ.factorial : ℝ) * (h : ℝ))) * ∑ r : Fin υ, term r ω
  have hterm_int (r : Fin υ) : Integrable (term r) P :=
    ((hdI_pow (j r)).1.add (hdD_pow (j r)).1).const_mul _
  have hG_dom_int : Integrable G_dom P :=
    (integrable_finsetSum Finset.univ fun r _ ↦ hterm_int r).const_mul _
  have h_int_le : ∫ ω, G_dom ω ∂P ≤ C_const * (h : ℝ) ^ ((υ : ℝ) / 2 - 1) := by
    have hrpow_div : (h : ℝ) ^ ((υ : ℝ) / 2) / (h : ℝ) = (h : ℝ) ^ ((υ : ℝ) / 2 - 1) := by
      rw [Real.rpow_sub_one hpos.ne']
    have hsum_le : ∑ r : Fin υ, ∫ ω, term r ω ∂P ≤ (υ : ℝ) * (2 : ℝ) ^ (υ : ℝ) *
        ((h : ℝ) ^ ((υ : ℝ) / 2) *
          ((M : ℝ) ^ (υ : ℝ) * (M : ℝ) * (brownianBdgConst (υ : ℝ) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P) +
            (T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P)) := by
      have hterm (r : Fin υ) : ∫ ω, term r ω ∂P ≤ (2 : ℝ) ^ (υ : ℝ) * ((h : ℝ) ^ ((υ : ℝ) / 2) *
          ((M : ℝ) ^ (υ : ℝ) * (M : ℝ) * (brownianBdgConst (υ : ℝ) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P) +
            (T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P)) := by
        dsimp only [term]
        rw [integral_const_mul, integral_add (hdI_pow (j r)).1 (hdD_pow (j r)).1]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        linarith [(hdI_pow (j r)).2, (hdD_pow (j r)).2]
      calc ∑ r : Fin υ, ∫ ω, term r ω ∂P
          ≤ ∑ _ : Fin υ, (2 : ℝ) ^ (υ : ℝ) * ((h : ℝ) ^ ((υ : ℝ) / 2) *
              ((M : ℝ) ^ (υ : ℝ) * (M : ℝ) * (brownianBdgConst (υ : ℝ) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P) +
                (T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P)) :=
            Finset.sum_le_sum fun r _ ↦ hterm r
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    dsimp only [G_dom]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun r _ ↦ hterm_int r]
    calc (1 / ((υ.factorial : ℝ) * (h : ℝ))) * ∑ r : Fin υ, ∫ ω, term r ω ∂P
        ≤ (1 / ((υ.factorial : ℝ) * (h : ℝ))) * ((υ : ℝ) * (2 : ℝ) ^ (υ : ℝ) *
            ((h : ℝ) ^ ((υ : ℝ) / 2) *
              ((M : ℝ) ^ (υ : ℝ) * (M : ℝ) * (brownianBdgConst (υ : ℝ) * ∫ ω, |KG ω| ^ (υ : ℝ) ∂P) +
                (T : ℝ) ^ ((υ : ℝ) / 2) * ∫ ω, |Kf ω| ^ (υ : ℝ) ∂P))) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = C_const * ((h : ℝ) ^ ((υ : ℝ) / 2) / (h : ℝ)) := by dsimp only [C_const]; ring
      _ = C_const * (h : ℝ) ^ ((υ : ℝ) / 2 - 1) := by rw [hrpow_div]
  have hprod_aem : AEStronglyMeasurable (fun ω ↦ (1 / ((υ.factorial : ℝ) * (h : ℝ))) *
      ∏ r : Fin υ, ((Y (t + h) ω).ofLp (j r) - (Y t ω).ofLp (j r))) P := by
    refine StronglyMeasurable.aestronglyMeasurable ?_
    refine stronglyMeasurable_const.mul
      (Finset.stronglyMeasurable_fun_prod Finset.univ fun r _ ↦ ?_)
    have hY_sm (s : ℝ≥0) : StronglyMeasurable (fun ω ↦ (Y s ω).ofLp (j r)) :=
      ((PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) (j r)).measurable.comp
        ((hY'.1 s).mono (ℱ.le s) le_rfl)).stronglyMeasurable
    exact (hY_sm (t + h)).sub (hY_sm t)
  exact (eLpNorm_condExp_le_eLpNorm _ le_rfl).trans
    ((eLpNorm_one_le_integral_of_bound hprod_aem hG_dom_int hprod_bound).trans
      (ENNReal.ofReal_le_ofReal h_int_le))

end Papers.arxiv_2305_04056

end
end
