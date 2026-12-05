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

public import Papers.arxiv_2309_11744.VanishingDiscount

import PaperLib.Dynamics.Ergodic.OccupationWeakConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Empirical
import TauCeti.Probability.Independence.InfinitePi

/-!
# Empirical $N \to \infty$ Convergence of Value Functions and Optimal State-Action Flows

This module formalizes empirical coupling lifts and Appendix B Lemma 1 of Bayraktar and Kara
(`arXiv:2309.11744`, SICON 2024, DOI `10.1137/23m1603649`) under standard Lean axioms:

1. **Empirical lifting along subsequences**: `exists_empiricalSimplex_prod_snd_tendsto_of_tendsto`
   lifting $W_1$-convergent empirical state measures $\mu^N \to \mu$ to joint empirical measures
   $\Theta^N \to \Theta$ with exact second marginals.
2. **Appendix B Lemma 1**:
   `tendsto_integral_finiteTransitionKernel_of_lipschitz` (and its subsequence form
   `tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto`), together with the
   bounded-continuous corollary `tendsto_integral_finiteTransitionKernel_of_continuous_of_tendsto`
   and uniform convergence over empirical joint laws
   `tendstoUniformly_integral_finiteTransitionKernel_of_continuous`.

## Source correspondence

- Appendix B:
  `tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto`,
  `tendsto_integral_finiteTransitionKernel_of_lipschitz`,
  `tendsto_integral_finiteTransitionKernel_of_continuous_of_tendsto`, and
  `tendstoUniformly_integral_finiteTransitionKernel_of_continuous`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2309_11744

open Filter Finset MeasureTheory PaperLib.MeasureTheory ProbabilityTheory Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

section Helpers

private def empSubtypeMap (N : ℕ) [NeZero N] {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] : (Fin N → X) → ↥(empiricalSimplex N 1 X) :=
  fun x' ↦ ⟨empiricalMeasureToWassersteinSpace 1 x',
    empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 x'⟩

private lemma measurable_empSubtypeMap (N : ℕ) [NeZero N] {X : Type*} [MetricSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] :
    Measurable (empSubtypeMap N (X := X)) := by
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  exact (measurable_empiricalMeasureToWassersteinSpace 1).subtype_mk

private lemma empSubtypeMap_const_val {N : ℕ} [NeZero N] {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (x₀ : X) :
    (empSubtypeMap N (fun _ : Fin N ↦ x₀) : TauCeti.WassersteinSpace 1 X) =
      TauCeti.WassersteinSpace.mk (⟨Measure.dirac x₀, inferInstance⟩ : ProbabilityMeasure X)
        (TauCeti.hasFiniteMoment_dirac 1 x₀) := by
  apply TauCeti.WassersteinSpace.ext
  apply ProbabilityMeasure.toMeasure_injective
  dsimp only [empSubtypeMap]
  rw [coe_empiricalMeasureToWassersteinSpace,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin,
    Finset.sum_const, Finset.card_fin]
  have hmk :
      (((TauCeti.WassersteinSpace.mk (⟨Measure.dirac x₀, inferInstance⟩ : ProbabilityMeasure X)
        (TauCeti.hasFiniteMoment_dirac 1 x₀) : TauCeti.WassersteinSpace 1 X) :
          ProbabilityMeasure X) : Measure X) = Measure.dirac x₀ :=
    congrArg ProbabilityMeasure.toMeasure (TauCeti.WassersteinSpace.coe_mk _ _)
  rw [hmk]
  have hN0 : ((N : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hNtop : ((N : ℕ) : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top N
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0∞, smul_smul, ENNReal.mul_inv_cancel hN0 hNtop, one_smul]

private lemma dist_sndMarginal_le {U X : Type*} [MetricSpace U] [MetricSpace X]
    [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U] [StandardBorelSpace U]
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [StandardBorelSpace X]
    (Θ₁ Θ₂ : TauCeti.WassersteinSpace 1 (U × X)) :
    dist (sndMarginal Θ₁) (sndMarginal Θ₂) ≤ dist Θ₁ Θ₂ := by
  rw [dist_edist, dist_edist]
  refine ENNReal.toReal_mono ?_ ?_
  · rw [TauCeti.WassersteinSpace.edist_def]
    exact TauCeti.WassersteinSpace.wassersteinEDist_ne_top measurable_edist Θ₁ Θ₂
  · simpa using lipschitzWith_one_sndMarginal Θ₁ Θ₂

private lemma empiricalMeasure_toMeasure_eq_ofFintype {α : Type*} [MeasurableSpace α]
    (ω : ℕ → α) (n : ℕ) :
    (TauCeti.Probability.empiricalMeasure ω n : Measure α) =
      (TauCeti.Probability.empiricalMeasureOfFintype (fun i : Fin (n + 1) ↦ ω i) : Measure α) := by
  rw [TauCeti.Probability.empiricalMeasure_toMeasure,
    TauCeti.Probability.empiricalMeasureOfFintype_toMeasure, Fintype.card_fin]
  exact (Fin.sum_univ_eq_sum_range
    (fun i ↦ (((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • Measure.dirac (ω i))) (n + 1)).symm

private lemma lintegral_pi_prod_eq_prod_lintegral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] :
    ∀ (m : ℕ) (g : Fin m → α → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin m → α, (∏ i : Fin m, g i (x i)) ∂(Measure.pi fun _ ↦ μ) =
        ∏ i : Fin m, ∫⁻ y : α, g i y ∂μ
  | 0, _, _ => by simp
  | m + 1, g, hg => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ α) 0
    have hmp : MeasurePreserving e (Measure.pi fun _ : Fin (m + 1) ↦ μ)
        (μ.prod (Measure.pi fun _ : Fin m ↦ μ)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ μ) 0
    let F : α × (Fin m → α) → ℝ≥0∞ := fun p ↦ g 0 p.1 * ∏ i : Fin m, g i.succ (p.2 i)
    have hrew : (fun x : Fin (m + 1) → α ↦ ∏ i : Fin (m + 1), g i (x i)) = fun x ↦ F (e x) := by
      funext x
      rw [Fin.prod_univ_succ]
      rfl
    have hprod_meas : Measurable (fun y : Fin m → α ↦ ∏ i : Fin m, g i.succ (y i)) :=
      Finset.measurable_prod Finset.univ fun i _ ↦ (hg i.succ).comp (measurable_pi_apply i)
    rw [hrew, hmp.lintegral_comp_emb e.measurableEmbedding F]
    rw [lintegral_prod_mul (hg 0).aemeasurable hprod_meas.aemeasurable]
    rw [lintegral_pi_prod_eq_prod_lintegral μ m (fun i ↦ g i.succ) (fun i ↦ hg i.succ),
      Fin.prod_univ_succ]

private lemma pi_map_prod_eq_prod_pi {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [IsProbabilityMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (m : ℕ) :
    ((Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂)).map
        (fun p : (Fin m → α) × (Fin m → β) ↦ fun i : Fin m ↦ (p.1 i, p.2 i)) =
      Measure.pi fun _ : Fin m ↦ μ₁.prod μ₂ := by
  let Φ : (Fin m → α) × (Fin m → β) → (Fin m → α × β) := fun p i ↦ (p.1 i, p.2 i)
  have hΦ : Measurable Φ :=
    measurable_pi_iff.2 fun i ↦
      ((measurable_pi_apply i).comp measurable_fst).prodMk
        ((measurable_pi_apply i).comp measurable_snd)
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hΦ (MeasurableSet.univ_pi hs),
    Measure.prod_apply (hΦ (MeasurableSet.univ_pi hs))]
  have h_inner : ∀ a : Fin m → α,
      (Measure.pi fun _ : Fin m ↦ μ₂)
          (Prod.mk a ⁻¹' (Φ ⁻¹' (Set.univ.pi s))) =
        ∏ i : Fin m, μ₂ (Prod.mk (a i) ⁻¹' s i) := fun a ↦ by
    have hpre : Prod.mk a ⁻¹' (Φ ⁻¹' (Set.univ.pi s)) =
        Set.univ.pi fun i : Fin m ↦ Prod.mk (a i) ⁻¹' s i := by
      ext b; simp [Φ, Set.mem_pi]
    rw [hpre, Measure.pi_pi]
  simp_rw [h_inner]
  have hg : ∀ i : Fin m, Measurable (fun x : α ↦ μ₂ (Prod.mk x ⁻¹' s i)) := fun i ↦
    measurable_measure_prodMk_left (hs i)
  rw [lintegral_pi_prod_eq_prod_lintegral μ₁ m _ hg]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Measure.prod_apply (hs i)).symm

private lemma infinitePi_map_fin_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) [IsProbabilityMeasure μ₁] (μ₂ : Measure β) [IsProbabilityMeasure μ₂]
    (m : ℕ) :
    (Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂).map
        (fun ω : ℕ → α × β ↦ (fun i : Fin m ↦ (ω i.1).1, fun i : Fin m ↦ (ω i.1).2)) =
      (Measure.pi fun _ : Fin m ↦ μ₁).prod (Measure.pi fun _ : Fin m ↦ μ₂) := by
  let P : Measure (ℕ → α × β) := Measure.infinitePi fun _ : ℕ ↦ μ₁.prod μ₂
  let e : (Fin m → α × β) ≃ᵐ (Fin m → α) × (Fin m → β) :=
    { toFun := fun z ↦ (fun i ↦ (z i).1, fun i ↦ (z i).2)
      invFun := fun p i ↦ (p.1 i, p.2 i)
      left_inv := fun _ ↦ rfl
      right_inv := fun p ↦ Prod.ext rfl rfl
      measurable_toFun :=
        (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i)).prodMk
          (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i))
      measurable_invFun :=
        measurable_pi_iff.2 fun i ↦
          ((measurable_pi_apply i).comp measurable_fst).prodMk
            ((measurable_pi_apply i).comp measurable_snd) }
  have hfin : P.map (fun ω : ℕ → α × β ↦ fun i : Fin m ↦ ω i.1) =
      Measure.pi fun _ : Fin m ↦ μ₁.prod μ₂ := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    have hm : Measurable (fun ω : ℕ → α × β ↦ fun i : Fin m ↦ ω i.1) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1
    rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
    let t : ℕ → Set (α × β) := fun k ↦ if hk : k < m then s ⟨k, hk⟩ else Set.univ
    have ht_val : ∀ (k : ℕ) (hk : k < m), t k = s ⟨k, hk⟩ := fun k hk ↦ by
      simp only [t, hk, ↓reduceDIte]
    have hpre : (fun ω : ℕ → α × β ↦ fun i : Fin m ↦ ω i.1) ⁻¹' Set.univ.pi s =
        ((Finset.range m : Finset ℕ) : Set ℕ).pi t := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.mem_coe, Finset.mem_range]
      exact ⟨fun h i hi ↦ by rw [ht_val i hi]; exact h ⟨i, hi⟩,
        fun h ⟨i, hi⟩ ↦ by rw [← ht_val i hi]; exact h i hi⟩
    rw [hpre, Measure.infinitePi_pi _ fun i hi ↦ by
      simp only [Finset.mem_range] at hi
      rw [ht_val i hi]; exact hs ⟨i, hi⟩]
    rw [← Fin.prod_univ_eq_prod_range (fun i ↦ (μ₁.prod μ₂) (t i)) m]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [ht_val i.1 i.2]
  have hcomp : (fun ω : ℕ → α × β ↦
      (fun i : Fin m ↦ (ω i.1).1, fun i : Fin m ↦ (ω i.1).2)) =
      e ∘ (fun ω : ℕ → α × β ↦ fun i : Fin m ↦ ω i.1) := rfl
  rw [hcomp, ← Measure.map_map e.measurable (measurable_pi_iff.2 fun i ↦ measurable_pi_apply i.1),
    hfin, ← pi_map_prod_eq_prod_pi μ₁ μ₂ m]
  change (((Measure.pi fun _ ↦ μ₁).prod (Measure.pi fun _ ↦ μ₂)).map e.symm).map e = _
  rw [Measure.map_map e.measurable e.symm.measurable, e.self_comp_symm, Measure.map_id]

private lemma exists_lipschitz_approx_of_continuous {Y : Type*} [MetricSpace Y] [CompactSpace Y]
    [Nonempty Y] (φ : Y →ᵇ ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (L : ℝ) (ψ : Y → ℝ), 0 ≤ L ∧ (∀ y₁ y₂, |ψ y₁ - ψ y₂| ≤ L * dist y₁ y₂) ∧
      ∀ y, |φ y - ψ y| ≤ ε := by
  have huc := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous φ.continuous)
  obtain ⟨δ, hδ, hδ_spec⟩ := huc ε hε
  let L : ℝ := 2 * ‖φ‖ / δ
  have hL : 0 ≤ L := div_nonneg (mul_nonneg zero_le_two (norm_nonneg φ)) hδ.le
  let ψ : Y → ℝ := fun y ↦ sInf (Set.range fun z : Y ↦ φ z + L * dist y z)
  have hbdd : ∀ y : Y, BddBelow (Set.range fun z : Y ↦ φ z + L * dist y z) := fun y ↦
    ⟨-‖φ‖, by
      rintro _ ⟨z, rfl⟩
      have hz := (abs_le.1 (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm z)).1
      linarith [mul_nonneg hL (dist_nonneg (x := y) (y := z))]⟩
  refine ⟨L, ψ, hL, fun y₁ y₂ ↦ ?_, fun y ↦ ?_⟩
  · have h_one : ∀ a b : Y, ψ a ≤ ψ b + L * dist a b := fun a b ↦ by
      have hle : ψ a - L * dist a b ≤ ψ b := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨z, rfl⟩
        have ha := csInf_le (hbdd a) ⟨z, rfl⟩
        have htri : L * dist a z ≤ L * dist b z + L * dist a b := by
          rw [← mul_add, add_comm (dist b z) (dist a b)]
          exact mul_le_mul_of_nonneg_left (dist_triangle a b z) hL
        linarith
      linarith
    have h12 := h_one y₁ y₂
    have h21 := h_one y₂ y₁
    rw [dist_comm y₂ y₁] at h21
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h_upper : ψ y ≤ φ y := by
      have hle := csInf_le (hbdd y) ⟨y, rfl⟩
      simpa using hle
    have h_lower : φ y - ε ≤ ψ y := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨z, rfl⟩
      dsimp only
      by_cases hyz : dist y z < δ
      · have hdiff := hδ_spec hyz
        rw [Real.dist_eq] at hdiff
        linarith [(abs_lt.1 hdiff).2, mul_nonneg hL (dist_nonneg (x := y) (y := z))]
      · push Not at hyz
        have hφy := abs_le.1 (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm y)
        have hφz := abs_le.1 (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm z)
        have hLmul : 2 * ‖φ‖ ≤ L * dist y z := by
          calc 2 * ‖φ‖ = L * δ := by dsimp [L]; field_simp [hδ.ne']
            _ ≤ L * dist y z := mul_le_mul_of_nonneg_left hyz hL
        linarith
    exact abs_le.2 ⟨by linarith, by linarith⟩

private lemma dist_empirical_vectorNextState_le' {N : ℕ} [NeZero N] {X U W W₀ : Type*}
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    {f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X}
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc)
    (x x' : Fin N → X) (u u' : Fin N → U) (w : Fin N → W) (w₀ : W₀) :
    dist (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x u w w₀))
        (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x' u' w w₀)) ≤
      Kf * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) +
        (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i) (u' i) +
        dist (empiricalMeasureToWassersteinSpace 1 x)
          (empiricalMeasureToWassersteinSpace 1 x')) := by
  have : StandardBorelSpace X := standardBorel_of_polish
  have hle : dist (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x u w w₀))
      (empiricalMeasureToWassersteinSpace 1 (vectorNextState f x' u' w w₀)) ≤
      (N : ℝ)⁻¹ * ∑ i : Fin N,
        dist (vectorNextState f x u w w₀ i) (vectorNextState f x' u' w w₀ i) := by
    rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
    exact (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin N))).trans_eq rfl
  refine hle.trans ?_
  calc (N : ℝ)⁻¹ * ∑ i : Fin N,
          dist (vectorNextState f x u w w₀ i) (vectorNextState f x' u' w w₀ i)
      ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, Kf * (dist (x i) (x' i) + dist (u i) (u' i) +
          dist (empiricalMeasureToWassersteinSpace 1 x)
            (empiricalMeasureToWassersteinSpace 1 x')) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        simp only [vectorNextState_apply]
        exact hLip.f_lipschitz _ _ _ _ _ _ (w i) w₀
    _ = Kf * ((N : ℝ)⁻¹ * ∑ i : Fin N, dist (x i) (x' i) +
          (N : ℝ)⁻¹ * ∑ i : Fin N, dist (u i) (u' i) +
          dist (empiricalMeasureToWassersteinSpace 1 x)
            (empiricalMeasureToWassersteinSpace 1 x')) := by
        simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
          nsmul_eq_mul]
        have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
        field_simp [hN]

private lemma tendsto_empiricalMeasure_to_wasserstein {Y : Type*} [MetricSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : TauCeti.WassersteinSpace 1 Y} {ω : ℕ → Y}
    (hω : Tendsto (fun m ↦ TauCeti.wassersteinEDist 1
        (TauCeti.Probability.empiricalMeasure ω m : Measure Y)
        ((μ : ProbabilityMeasure Y) : Measure Y)) atTop (𝓝 0)) :
    Tendsto (fun m ↦ empiricalMeasureToWassersteinSpace 1 (fun i : Fin (m + 1) ↦ ω i.1))
      atTop (𝓝 μ) := by
  have : StandardBorelSpace Y := standardBorel_of_polish
  have hed : Tendsto (fun m ↦
      edist (empiricalMeasureToWassersteinSpace 1 (fun i : Fin (m + 1) ↦ ω i.1)) μ)
      atTop (𝓝 0) := by
    refine hω.congr fun m ↦ ?_
    rw [TauCeti.WassersteinSpace.edist_def, coe_empiricalMeasureToWassersteinSpace,
      empiricalMeasure_toMeasure_eq_ofFintype ω m]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hreal : Tendsto (fun m ↦
      dist (empiricalMeasureToWassersteinSpace 1 (fun i : Fin (m + 1) ↦ ω i.1)) μ)
      atTop (𝓝 0) := by
    have h0 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hed
    have heq : (fun m ↦
        dist (empiricalMeasureToWassersteinSpace 1 (fun i : Fin (m + 1) ↦ ω i.1)) μ) =
        ENNReal.toReal ∘ (fun m ↦
          edist (empiricalMeasureToWassersteinSpace 1 (fun i : Fin (m + 1) ↦ ω i.1)) μ) :=
      funext fun m ↦ dist_edist _ _
    rw [heq]
    simpa only [ENNReal.toReal_zero] using h0
  exact hreal.eventually (gt_mem_nhds hε)

end Helpers

/-! ### 1. Subsequence Empirical Lifting and Appendix B Lemma 1 -/

section KeyLemma

/-- Subsequence empirical coupling lift on compact spaces: given any index sequence
`r : ℕ → ℕ` tending to `∞`, empirical laws `μs n ∈ P_{r n + 1}(X)` converging in `W₁` to `μ`,
and `Θ ∈ P₁(U × X)` with second marginal `μ`, there exist `Θs n ∈ P_{r n + 1}(U × X)` converging
in `W₁` to `Θ` with `Θs n ∈ finiteAdmissibleActions (r n + 1) (μs n)`. -/
theorem exists_empiricalSimplex_prod_snd_tendsto_of_tendsto
    {U X : Type*} [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {μs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {Θ : TauCeti.WassersteinSpace 1 (U × X)} (hΘ : sndMarginal Θ = μ) :
    ∃ Θs : ∀ n : ℕ, ↥(empiricalSimplex (r n + 1) 1 (U × X)),
      (∀ n, Θs n ∈ finiteAdmissibleActions (r n + 1) (μs n)) ∧
      Tendsto (fun n ↦ (Θs n : TauCeti.WassersteinSpace 1 (U × X))) atTop (𝓝 Θ) := by
  have : PolishSpace U := inferInstance
  have : PolishSpace X := inferInstance
  have : StandardBorelSpace U := standardBorel_of_polish
  have : StandardBorelSpace X := standardBorel_of_polish
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  obtain ⟨Θhat, hΘhat⟩ := exists_tendsto_empiricalSimplex_one Θ
  have hΘhat_r : Tendsto (fun n ↦ (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)))
      atTop (𝓝 Θ) := hΘhat.comp hr
  choose x hx using fun n ↦ mem_empiricalSimplex_iff.1 (μs n).2
  choose z hz using fun n ↦ mem_empiricalSimplex_iff.1 (Θhat (r n)).2
  let uhat : ∀ n, Fin (r n + 1) → U := fun n i ↦ (z n i).1
  let xhat : ∀ n, Fin (r n + 1) → X := fun n i ↦ (z n i).2
  let σ : ∀ n, Equiv.Perm (Fin (r n + 1)) := fun n ↦ optimalW1EmpiricalPerm (x n) (xhat n)
  let Θs : ∀ n, ↥(empiricalSimplex (r n + 1) 1 (U × X)) := fun n ↦
    ⟨empiricalMeasureToWassersteinSpace 1 (fun i ↦ (uhat n (σ n i), x n i)),
      empiricalMeasureToWassersteinSpace_mem_empiricalSimplex 1 _⟩
  refine ⟨Θs, fun n ↦ ?_, ?_⟩
  · rw [mem_finiteAdmissibleActions_iff]
    dsimp only [Θs]
    rw [sndMarginal_empiricalMeasureToWassersteinSpace, hx n]
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hΘhat_r (ε / 3) (by positivity)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hμs (ε / 3) (by positivity)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hΘ_dist : dist (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) Θ < ε / 3 :=
      hN₁ n ((le_max_left _ _).trans hn)
    have hμ_dist : dist (μs n : TauCeti.WassersteinSpace 1 X) μ < ε / 3 :=
      hN₂ n ((le_max_right _ _).trans hn)
    have hxhat_eq : empiricalMeasureToWassersteinSpace 1 (xhat n) =
        sndMarginal (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) := by
      have : (fun i ↦ (uhat n i, xhat n i)) = z n := rfl
      rw [← sndMarginal_empiricalMeasureToWassersteinSpace (uhat n) (xhat n), this, hz n]
    have hmargin_dist : dist (empiricalMeasureToWassersteinSpace 1 (xhat n)) μ ≤
        dist (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) Θ := by
      rw [hxhat_eq, ← hΘ]
      exact dist_sndMarginal_le _ _
    have hxxhat : dist (empiricalMeasureToWassersteinSpace 1 (x n))
        (empiricalMeasureToWassersteinSpace 1 (xhat n)) < 2 * ε / 3 := by
      calc dist (empiricalMeasureToWassersteinSpace 1 (x n))
            (empiricalMeasureToWassersteinSpace 1 (xhat n))
          ≤ dist (empiricalMeasureToWassersteinSpace 1 (x n)) μ +
              dist μ (empiricalMeasureToWassersteinSpace 1 (xhat n)) := dist_triangle _ _ _
        _ = dist (μs n : TauCeti.WassersteinSpace 1 X) μ +
              dist (empiricalMeasureToWassersteinSpace 1 (xhat n)) μ := by
            rw [hx n, dist_comm μ _]
        _ < ε / 3 + ε / 3 := add_lt_add hμ_dist (hmargin_dist.trans_lt hΘ_dist)
        _ = 2 * ε / 3 := by ring
    have hσ_cost : ((r n + 1 : ℕ) : ℝ)⁻¹ *
        ∑ i : Fin (r n + 1), dist (x n i) (xhat n (σ n i)) < 2 * ε / 3 := by
      rw [optimalW1EmpiricalPerm_dist_eq]
      exact hxxhat
    have hΘhat_perm : (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) =
        empiricalMeasureToWassersteinSpace 1 (fun i ↦ (uhat n (σ n i), xhat n (σ n i))) := by
      apply TauCeti.WassersteinSpace.ext
      rw [← hz n, coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace]
      exact (TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv (σ n) (z n)).symm
    have h_perm_dist : dist (Θs n : TauCeti.WassersteinSpace 1 (U × X))
        (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) < 2 * ε / 3 := by
      dsimp only [Θs]
      rw [hΘhat_perm, dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
      refine ((ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin (r n + 1)))).trans_eq
        rfl).trans_lt ?_
      refine lt_of_le_of_lt ?_ hσ_cost
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      simp only [Equiv.Perm.one_apply, Prod.dist_eq, dist_self, max_eq_right dist_nonneg, le_rfl]
    calc dist (Θs n : TauCeti.WassersteinSpace 1 (U × X)) Θ
        ≤ dist (Θs n : TauCeti.WassersteinSpace 1 (U × X))
            (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) +
          dist (Θhat (r n) : TauCeti.WassersteinSpace 1 (U × X)) Θ := dist_triangle _ _ _
      _ < 2 * ε / 3 + ε / 3 := add_lt_add h_perm_dist hΘ_dist
      _ = ε := by ring

/-- **Appendix B Lemma 1 (subsequence form)**: if `gN` are uniformly
`K`-Lipschitz on empirical simplices `P_{r n + 1}(X)` (`r n → ∞`) and converge to `g` along all
$W_1$-convergent empirical sequences, then `∫ gN (r n) dη^{r n + 1}(· | μs n, Θs n) →
∫ g dη^∞(· | μ, Θ)` whenever `μs n → μ` and `Θs n → Θ` with `Θs n ∈ U_{r n + 1}(μs n)`. -/
theorem tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto
    {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
    [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    {K : ℝ} (hK : 0 ≤ K) (gN : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) → ℝ)
    (g : TauCeti.WassersteinSpace 1 X → ℝ)
    (hg_lip : ∀ n (ν₁ ν₂ : ↥(empiricalSimplex (n + 1) 1 X)),
      |gN n ν₁ - gN n ν₂| ≤ K * dist ν₁.1 ν₂.1)
    (hg_lim : ∀ (νs : ∀ n, ↥(empiricalSimplex (r n + 1) 1 X)) (ν : TauCeti.WassersteinSpace 1 X),
      Tendsto (fun n ↦ (νs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 ν) →
      Tendsto (fun n ↦ gN (r n) (νs n)) atTop (𝓝 (g ν)))
    {μs : ∀ n, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {Θs : ∀ n, ↥(empiricalSimplex (r n + 1) 1 (U × X))}
    {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hΘs_mem : ∀ n, Θs n ∈ finiteAdmissibleActions (r n + 1) (μs n))
    (hΘs : Tendsto (fun n ↦ (Θs n : TauCeti.WassersteinSpace 1 (U × X))) atTop (𝓝 Θ)) :
    Tendsto (fun n ↦ ∫ μ₁, gN (r n) μ₁ ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n))
      atTop (𝓝 (∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) := by
  have : PolishSpace X := inferInstance
  have : PolishSpace U := inferInstance
  have : StandardBorelSpace X := standardBorel_of_polish
  have : StandardBorelSpace U := standardBorel_of_polish
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : BorelSpace (TauCeti.WassersteinSpace 1 (U × X)) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : T2Space (TauCeti.WassersteinSpace 1 X) :=
    T2Space.of_injective_continuous TauCeti.WassersteinSpace.toProbabilityMeasure_injective
      TauCeti.WassersteinSpace.continuous_toProbabilityMeasure
  have hsndΘ : sndMarginal Θ = μ :=
    tendsto_nhds_unique ((continuous_sndMarginal (U := U) (X := X)).continuousAt.tendsto.comp hΘs)
      (hμs.congr fun n ↦ (mem_finiteAdmissibleActions_iff.1 (hΘs_mem n)).symm)
  -- Derive `K`-Lipschitz regularity of `g` and uniform boundedness of `gN (r n)` and `g`.
  have hg_klip : ∀ ν₁ ν₂ : TauCeti.WassersteinSpace 1 X, |g ν₁ - g ν₂| ≤ K * dist ν₁ ν₂ := by
    intro ν₁ ν₂
    obtain ⟨α₁, hα₁⟩ := exists_tendsto_empiricalSimplex_one ν₁
    obtain ⟨α₂, hα₂⟩ := exists_tendsto_empiricalSimplex_one ν₂
    have h₁ := hg_lim (fun n ↦ α₁ (r n)) ν₁ (hα₁.comp hr)
    have h₂ := hg_lim (fun n ↦ α₂ (r n)) ν₂ (hα₂.comp hr)
    have hdist : Tendsto (fun n ↦ K * dist (α₁ (r n) : TauCeti.WassersteinSpace 1 X)
        (α₂ (r n) : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 (K * dist ν₁ ν₂)) :=
      ((hα₁.comp hr).dist (hα₂.comp hr)).const_mul K
    exact le_of_tendsto_of_tendsto (h₁.sub h₂).abs hdist
      (Eventually.of_forall fun n ↦ hg_lip (r n) (α₁ (r n)) (α₂ (r n)))
  have hg_cont : Continuous g :=
    (LipschitzWith.of_dist_le_mul (K := (⟨K, hK⟩ : ℝ≥0)) fun ν₁ ν₂ ↦ by
      rw [Real.dist_eq]; exact hg_klip ν₁ ν₂).continuous
  have hgN_cont : ∀ n, Continuous (gN n) := fun n ↦
    (LipschitzWith.of_dist_le_mul (K := (⟨K, hK⟩ : ℝ≥0)) fun ν₁ ν₂ ↦ by
      rw [Real.dist_eq]; exact hg_lip n ν₁ ν₂).continuous
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let ν₀ : TauCeti.WassersteinSpace 1 X :=
    TauCeti.WassersteinSpace.mk ⟨Measure.dirac x₀, inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 1 x₀)
  let cν : ∀ n, ↥(empiricalSimplex (r n + 1) 1 X) :=
    fun n ↦ empSubtypeMap (r n + 1) (fun _ ↦ x₀)
  have hcν_tend : Tendsto (fun n ↦ (cν n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 ν₀) := by
    simpa only [cν, empSubtypeMap_const_val] using tendsto_const_nhds
  have hcν_lim : Tendsto (fun n ↦ gN (r n) (cν n)) atTop (𝓝 (g ν₀)) :=
    hg_lim cν ν₀ hcν_tend
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hcν_lim.abs.eventually (gt_mem_nhds (lt_add_one |g ν₀|)))
  let B₀ : ℝ := (|g ν₀| + 1) + ∑ k ∈ Finset.range N₀, |gN (r k) (cν k)|
  have hB₀ : ∀ n, |gN (r n) (cν n)| ≤ B₀ := fun n ↦ by
    have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N₀, |gN (r k) (cν k)| :=
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    by_cases hn : n < N₀
    · have hle : |gN (r n) (cν n)| ≤ ∑ k ∈ Finset.range N₀, |gN (r k) (cν k)| :=
        Finset.single_le_sum (f := fun k ↦ |gN (r k) (cν k)|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.2 hn)
      linarith [abs_nonneg (g ν₀)]
    · have hlt := hN₀ n (Nat.le_of_not_lt hn)
      linarith
  let D_X := Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 X))
  let B : ℝ := B₀ + K * D_X
  have hB_gN : ∀ n (ν : ↥(empiricalSimplex (r n + 1) 1 X)), |gN (r n) ν| ≤ B := fun n ν ↦ by
    have h1 := hg_lip (r n) ν (cν n)
    have h2 : |gN (r n) ν| ≤ |gN (r n) (cν n)| + |gN (r n) ν - gN (r n) (cν n)| := by
      have := abs_add_le (gN (r n) (cν n)) (gN (r n) ν - gN (r n) (cν n))
      simpa [add_comm] using this
    have hdiam : dist ν.1 (cν n).1 ≤ D_X :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    exact h2.trans (add_le_add (hB₀ n) (h1.trans (mul_le_mul_of_nonneg_left hdiam hK)))
  have hB_g : ∀ ν : TauCeti.WassersteinSpace 1 X, |g ν| ≤ B := fun ν ↦ by
    have h1 := hg_klip ν ν₀
    have h2 : |g ν| ≤ |g ν₀| + |g ν - g ν₀| := by
      have := abs_add_le (g ν₀) (g ν - g ν₀)
      simpa [add_comm] using this
    have hdiam : dist ν ν₀ ≤ D_X :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
    have hg0_le : |g ν₀| ≤ B₀ := by
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N₀, |gN (r k) (cν k)| :=
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
      dsimp only [B₀]; linarith
    exact h2.trans (add_le_add hg0_le (h1.trans (mul_le_mul_of_nonneg_left hdiam hK)))
  -- Express finite- and infinite-population kernel integrals via `P0`.
  choose z hz using fun n ↦ mem_empiricalSimplex_iff.1 (Θs n).2
  let uN : ∀ n, Fin (r n + 1) → U := fun n i ↦ (z n i).1
  let xN : ∀ n, Fin (r n + 1) → X := fun n i ↦ (z n i).2
  let F_fin : ∀ n, (Fin (r n + 1) → W) × W₀ → ℝ := fun n nw ↦
    gN (r n) (empSubtypeMap (r n + 1) (vectorNextState f (xN n) (uN n) nw.1 nw.2))
  have hF_meas : ∀ n, Measurable (F_fin n) := fun n ↦
    (hgN_cont (r n)).measurable.comp
      ((measurable_empSubtypeMap (r n + 1)).comp (measurable_vectorNextState_noise hf _ _))
  have hlhs_eq : ∀ n,
      (∫ μ₁, gN (r n) μ₁ ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n)) =
        ∫ w₀ : W₀, (∫ w : Fin (r n + 1) → W, F_fin n (w, w₀)
          ∂(Measure.pi fun _ ↦ Pw)) ∂P0 := fun n ↦ by
    rw [integral_finiteTransitionKernel_eq Pw P0 f hf (μs n) (Θs n) (hz n)
      (hgN_cont (r n)).measurable]
    have h_int : Integrable (F_fin n) ((Measure.pi fun _ : Fin (r n + 1) ↦ Pw).prod P0) :=
      Integrable.of_bound (hF_meas n).aestronglyMeasurable B
        (Eventually.of_forall fun nw ↦ by simpa [Real.norm_eq_abs] using hB_gN n _)
    exact integral_prod_symm (F_fin n) h_int
  have hrhs_eq :
      (∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)) =
        ∫ w₀ : W₀, g (infMeasureFlow Pw f hf μ Θ w₀) ∂P0 :=
    integral_infTransitionKernel_eq Pw P0 f hf μ Θ hg_cont.measurable
  simp_rw [hlhs_eq]
  rw [hrhs_eq]
  -- Dominated convergence over common noise `w₀ : W₀`.
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ B) (fun n ↦ ?_) (integrable_const B)
    (fun n ↦ Eventually.of_forall fun w₀ ↦ ?_) ?_
  · exact ((hF_meas n).stronglyMeasurable.integral_prod_left).aestronglyMeasurable
  · simpa [Real.norm_eq_abs] using
      abs_integral_le_of_bound (Measure.pi fun _ : Fin (r n + 1) ↦ Pw) fun w ↦ hB_gN n _
  -- Pointwise convergence for each fixed `w₀ : W₀`.
  refine Eventually.of_forall fun w₀ ↦ ?_
  let mΘ : Measure (U × X) := ((Θ : ProbabilityMeasure (U × X)) : Measure (U × X))
  have : IsProbabilityMeasure mΘ := inferInstance
  let Ω := ℕ → (U × X) × W
  let P : Measure Ω := Measure.infinitePi fun _ : ℕ ↦ mΘ.prod Pw
  have : IsProbabilityMeasure P := inferInstance
  let Z_hat : ℕ → Ω → U × X := fun i ω ↦ (ω i).1
  let u_hat : ℕ → Ω → U := fun i ω ↦ (ω i).1.1
  let x_hat : ℕ → Ω → X := fun i ω ↦ (ω i).1.2
  let w_hat : ℕ → Ω → W := fun i ω ↦ (ω i).2
  let Θ_hat : ℕ → Ω → TauCeti.WassersteinSpace 1 (U × X) := fun n ω ↦
    empiricalMeasureToWassersteinSpace 1 (fun i : Fin (r n + 1) ↦ Z_hat i.1 ω)
  let μ_hat : ℕ → Ω → TauCeti.WassersteinSpace 1 X := fun n ω ↦
    empiricalMeasureToWassersteinSpace 1 (fun i : Fin (r n + 1) ↦ x_hat i.1 ω)
  let ν_hat : ∀ n, Ω → ↥(empiricalSimplex (r n + 1) 1 X) := fun n ω ↦
    empSubtypeMap (r n + 1) (vectorNextState f (fun i ↦ x_hat i.1 ω)
      (fun i ↦ u_hat i.1 ω) (fun i ↦ w_hat i.1 ω) w₀)
  let F_ω : ∀ n, Ω → ℝ := fun n ω ↦ gN (r n) (ν_hat n ω)
  -- Measurability on `Ω`.
  have hν_hat_meas : ∀ n, Measurable (ν_hat n) := fun n ↦ by
    have hmap : Measurable (fun ω : Ω ↦
        ((fun i : Fin (r n + 1) ↦ x_hat i.1 ω, fun i : Fin (r n + 1) ↦ u_hat i.1 ω),
          (fun i : Fin (r n + 1) ↦ w_hat i.1 ω, w₀))) :=
      ((measurable_pi_iff.2 fun i ↦
          measurable_snd.comp (measurable_fst.comp (measurable_pi_apply i.1))).prodMk
        (measurable_pi_iff.2 fun i ↦
          measurable_fst.comp (measurable_fst.comp (measurable_pi_apply i.1)))).prodMk
        ((measurable_pi_iff.2 fun i ↦
          measurable_snd.comp (measurable_pi_apply i.1)).prodMk measurable_const)
    have hvec : Measurable (fun q : ((Fin (r n + 1) → X) × (Fin (r n + 1) → U)) ×
        ((Fin (r n + 1) → W) × W₀) ↦ vectorNextState f q.1.1 q.1.2 q.2.1 q.2.2) := by
      refine Measurable.of_eval fun i ↦ ?_
      simp only [vectorNextState_apply]
      have hμ : Measurable (fun q : ((Fin (r n + 1) → X) × (Fin (r n + 1) → U)) ×
          ((Fin (r n + 1) → W) × W₀) ↦ empiricalMeasureToWassersteinSpace 1 q.1.1) :=
        (measurable_empiricalMeasureToWassersteinSpace 1).comp measurable_fst.fst
      exact hf.comp
        ((((measurable_pi_apply i).comp measurable_fst.fst).prodMk
          (((measurable_pi_apply i).comp measurable_fst.snd).prodMk hμ)).prodMk
          (((measurable_pi_apply i).comp measurable_snd.fst).prodMk measurable_snd.snd))
    exact (measurable_empSubtypeMap (r n + 1)).comp (hvec.comp hmap)
  have hFω_meas : ∀ n, Measurable (F_ω n) := fun n ↦
    (hgN_cont (r n)).measurable.comp (hν_hat_meas n)
  have hΘ_hat_meas : ∀ n, Measurable (Θ_hat n) := fun n ↦
    (measurable_empiricalMeasureToWassersteinSpace 1).comp
      (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i.1))
  -- Step 1: Bound `|∫ F_fin n - ∫ F_ω n ∂P|` by `3 * K * Kf * ∫ dist (Θs n).1 (Θ_hat n ω) ∂P`.
  have h_coup_bound : ∀ n,
      |∫ w : Fin (r n + 1) → W, F_fin n (w, w₀) ∂(Measure.pi fun _ ↦ Pw) -
          ∫ ω : Ω, F_ω n ω ∂P| ≤
        ∫ ω : Ω, (3 * K * Kf) * dist (Θs n).1 (Θ_hat n ω) ∂P := fun n ↦ by
    let m := r n + 1
    let PmΘ : Measure (Fin m → U × X) := Measure.pi fun _ ↦ mΘ
    let PPw : Measure (Fin m → W) := Measure.pi fun _ ↦ Pw
    have : IsProbabilityMeasure PmΘ := inferInstance
    have : IsProbabilityMeasure PPw := inferInstance
    let I₁ : ℝ := ∫ w : Fin m → W, F_fin n (w, w₀) ∂PPw
    let F₂ : (Fin m → U × X) × (Fin m → W) → ℝ := fun aw ↦
      gN (r n) (empSubtypeMap m (vectorNextState f (fun i ↦ (aw.1 i).2) (fun i ↦ (aw.1 i).1)
        aw.2 w₀))
    have hF₂_meas : Measurable F₂ := by
      have hvec : Measurable (fun aw : (Fin m → U × X) × (Fin m → W) ↦
          vectorNextState f (fun i ↦ (aw.1 i).2) (fun i ↦ (aw.1 i).1) aw.2 w₀) := by
        refine Measurable.of_eval fun i ↦ ?_
        simp only [vectorNextState_apply]
        have hx_m : Measurable (fun aw : (Fin m → U × X) × (Fin m → W) ↦
            fun j : Fin m ↦ (aw.1 j).2) :=
          measurable_pi_iff.2 fun j ↦
            measurable_snd.comp ((measurable_pi_apply j).comp measurable_fst)
        exact hf.comp
          ((((measurable_snd.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
            ((measurable_fst.comp ((measurable_pi_apply i).comp measurable_fst)).prodMk
              ((measurable_empiricalMeasureToWassersteinSpace 1).comp hx_m)))).prodMk
            (((measurable_pi_apply i).comp measurable_snd).prodMk measurable_const))
      exact (hgN_cont (r n)).measurable.comp ((measurable_empSubtypeMap m).comp hvec)
    have hF₂_int : Integrable F₂ (PmΘ.prod PPw) :=
      Integrable.of_bound hF₂_meas.aestronglyMeasurable B
        (Eventually.of_forall fun aw ↦ by simpa [Real.norm_eq_abs] using hB_gN n _)
    let I₂ : (Fin m → U × X) → ℝ := fun a ↦ ∫ w : Fin m → W, F₂ (a, w) ∂PPw
    have hI₂_meas : Measurable I₂ := hF₂_meas.stronglyMeasurable.integral_prod_right.measurable
    have hI₂_bdd : ∀ a, |I₂ a| ≤ B := fun a ↦ abs_integral_le_of_bound PPw fun w ↦ hB_gN n _
    have hI₂_int : Integrable I₂ PmΘ :=
      Integrable.of_bound hI₂_meas.aestronglyMeasurable B
        (Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using hI₂_bdd a)
    have hFω_eq_I₂ : ∫ ω : Ω, F_ω n ω ∂P = ∫ a : Fin m → U × X, I₂ a ∂PmΘ := by
      let Ψ : Ω → (Fin m → U × X) × (Fin m → W) :=
        fun ω ↦ (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2)
      have hΨ_meas : Measurable Ψ :=
        (measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)).prodMk
          (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
      have hmap : P.map Ψ = PmΘ.prod PPw := infinitePi_map_fin_prod mΘ Pw m
      have h_eq : ∫ ω : Ω, F_ω n ω ∂P = ∫ aw, F₂ aw ∂(P.map Ψ) :=
        (integral_map hΨ_meas.aemeasurable
          (by rw [hmap]; exact hF₂_meas.aestronglyMeasurable)).symm
      rw [h_eq, hmap, integral_prod _ hF₂_int]
    have hdist_eq :
        ∫ ω : Ω, (3 * K * Kf) * dist (Θs n).1 (Θ_hat n ω) ∂P =
          ∫ a : Fin m → U × X, (3 * K * Kf) * dist (Θs n).1
            (empiricalMeasureToWassersteinSpace 1 a) ∂PmΘ := by
      let Ψ₁ : Ω → (Fin m → U × X) := fun ω i ↦ (ω i.1).1
      have hΨ₁_meas : Measurable Ψ₁ :=
        measurable_pi_iff.2 fun i ↦ measurable_fst.comp (measurable_pi_apply i.1)
      have hmap1 : P.map Ψ₁ = PmΘ := by
        let Ψ : Ω → (Fin m → U × X) × (Fin m → W) :=
          fun ω ↦ (fun i ↦ (ω i.1).1, fun i ↦ (ω i.1).2)
        have hΨ_meas : Measurable Ψ :=
          hΨ₁_meas.prodMk
            (measurable_pi_iff.2 fun i ↦ measurable_snd.comp (measurable_pi_apply i.1))
        change (P.map (Prod.fst ∘ Ψ)) = PmΘ
        rw [← Measure.map_map measurable_fst hΨ_meas, infinitePi_map_fin_prod mΘ Pw m]
        change (PmΘ.prod PPw).fst = PmΘ
        exact Measure.fst_prod
      have hm_emp : Measurable (fun a : Fin m → U × X ↦
          (3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a)) :=
        measurable_const.mul
          (measurable_const.dist (measurable_empiricalMeasureToWassersteinSpace 1))
      have h_eq : ∫ ω : Ω, (3 * K * Kf) * dist (Θs n).1 (Θ_hat n ω) ∂P =
          ∫ a : Fin m → U × X, (3 * K * Kf) * dist (Θs n).1
            (empiricalMeasureToWassersteinSpace 1 a) ∂(P.map Ψ₁) :=
        (integral_map hΨ₁_meas.aemeasurable
          (by rw [hmap1]; exact hm_emp.aestronglyMeasurable)).symm
      rw [h_eq, hmap1]
    have h_pt_bound : ∀ a : Fin m → U × X,
        |I₁ - I₂ a| ≤ (3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) :=
      fun a ↦ by
      let σ : Equiv.Perm (Fin m) := optimalW1EmpiricalPerm (z n) a
      let eσ : (Fin m → W) ≃ᵐ (Fin m → W) := MeasurableEquiv.piCongrLeft (fun _ ↦ W) σ.symm
      have hmp : MeasurePreserving eσ PPw PPw := measurePreserving_piCongrLeft (fun _ ↦ Pw) σ.symm
      have heσ_apply : ∀ (v : Fin m → W) (i : Fin m), eσ v i = v (σ i) := fun v i ↦ by
        simpa [eσ, MeasurableEquiv.coe_piCongrLeft] using
          Equiv.piCongrLeft_apply_apply (fun _ : Fin m ↦ W) σ.symm v (σ i)
      have hI₁_perm : I₁ = ∫ v : Fin m → W, F_fin n (fun i ↦ v (σ i), w₀) ∂PPw := by
        dsimp only [I₁]
        rw [← hmp.integral_comp' (fun w ↦ F_fin n (w, w₀))]
        refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
        dsimp only
        congr 2; funext i; exact heσ_apply v i
      have hF₂_perm : ∀ v : Fin m → W,
          F₂ (a, v) = gN (r n) (empSubtypeMap m (vectorNextState f (fun i ↦ (a (σ i)).2)
            (fun i ↦ (a (σ i)).1) (fun i ↦ v (σ i)) w₀)) := fun v ↦ by
        dsimp only [F₂]
        congr 1
        apply Subtype.ext
        apply TauCeti.WassersteinSpace.ext
        dsimp only [empSubtypeMap]
        rw [coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace,
          ← TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ]
        congr 1; funext i
        have hμa : empiricalMeasureToWassersteinSpace 1 (fun j ↦ (a (σ j)).2) =
            empiricalMeasureToWassersteinSpace 1 (fun j ↦ (a j).2) := by
          apply TauCeti.WassersteinSpace.ext
          rw [coe_empiricalMeasureToWassersteinSpace, coe_empiricalMeasureToWassersteinSpace]
          exact TauCeti.Probability.empiricalMeasureOfFintype_comp_equiv σ (fun j ↦ (a j).2)
        simp only [Function.comp_apply, vectorNextState_apply, hμa]
      have h_int_v1 : Integrable (fun v : Fin m → W ↦ F_fin n (fun i ↦ v (σ i), w₀)) PPw := by
        have hm1 : Measurable (fun v : Fin m → W ↦ F_fin n (fun i ↦ v (σ i), w₀)) :=
          (hF_meas n).comp ((measurable_pi_iff.2 fun i ↦ measurable_pi_apply (σ i)).prodMk
            measurable_const)
        exact Integrable.of_bound hm1.aestronglyMeasurable B
          (Eventually.of_forall fun v ↦ by simpa [Real.norm_eq_abs] using hB_gN n _)
      have h_int_v2 : Integrable (fun v : Fin m → W ↦ F₂ (a, v)) PPw :=
        Integrable.of_bound
          (hF₂_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
          (Eventually.of_forall fun v ↦ by simpa [Real.norm_eq_abs] using hB_gN n _)
      rw [hI₁_perm]
      dsimp only [I₂]
      rw [← integral_sub h_int_v1 h_int_v2]
      refine (abs_integral_le_integral_abs).trans ?_
      refine (integral_mono (h_int_v1.sub h_int_v2).abs
        (integrable_const ((3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a)))
        fun v ↦ ?_).trans_eq (by simp [integral_const, probReal_univ])
      dsimp only [Pi.sub_apply]
      rw [hF₂_perm v]
      refine (hg_lip (r n) _ _).trans ?_
      dsimp only [empSubtypeMap]
      have h_dist_v := dist_empirical_vectorNextState_le' hLip (xN n) (fun i ↦ (a (σ i)).2)
        (uN n) (fun i ↦ (a (σ i)).1) (fun i ↦ v (σ i)) w₀
      have hcost : ((m : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, dist (z n i) (a (σ i)) =
          dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) := by
        rw [← hz n]
        exact optimalW1EmpiricalPerm_dist_eq (z n) a
      have hdx : ((m : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, dist (xN n i) (a (σ i)).2 ≤
          dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) := by
        rw [← hcost]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_right _ _)
          (by positivity)
      have hdu : ((m : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, dist (uN n i) (a (σ i)).1 ≤
          dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) := by
        rw [← hcost]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ _)
          (by positivity)
      have hemp_x : dist (empiricalMeasureToWassersteinSpace 1 (xN n))
          (empiricalMeasureToWassersteinSpace 1 (fun i ↦ (a (σ i)).2)) ≤
          dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) := by
        rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
        exact (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin m))).trans hdx
      have h3 : Kf * (((m : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, dist (xN n i) (a (σ i)).2 +
          ((m : ℕ) : ℝ)⁻¹ * ∑ i : Fin m, dist (uN n i) (a (σ i)).1 +
          dist (empiricalMeasureToWassersteinSpace 1 (xN n))
            (empiricalMeasureToWassersteinSpace 1 (fun i ↦ (a (σ i)).2))) ≤
          3 * Kf * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) := by
        have := hLip.Kf_nonneg; nlinarith
      calc K * dist (empiricalMeasureToWassersteinSpace 1
            (vectorNextState f (xN n) (uN n) (fun i ↦ v (σ i)) w₀))
            (empiricalMeasureToWassersteinSpace 1 (vectorNextState f (fun i ↦ (a (σ i)).2)
              (fun i ↦ (a (σ i)).1) (fun i ↦ v (σ i)) w₀))
          ≤ K * (3 * Kf * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a)) :=
            mul_le_mul_of_nonneg_left (h_dist_v.trans h3) hK
        _ = (3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a) := by ring
    change |I₁ - ∫ ω : Ω, F_ω n ω ∂P| ≤ _
    rw [hFω_eq_I₂, hdist_eq]
    have hI₁_eq : I₁ = ∫ _ : Fin m → U × X, I₁ ∂PmΘ := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    conv_lhs => rw [hI₁_eq]
    rw [← integral_sub (integrable_const I₁) hI₂_int]
    refine (abs_integral_le_integral_abs).trans ?_
    have hm_bound : Measurable (fun a : Fin m → U × X ↦
        (3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a)) :=
      measurable_const.mul (measurable_const.dist (measurable_empiricalMeasureToWassersteinSpace 1))
    have h_diam : ∀ a : Fin m → U × X,
        |(3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a)| ≤
          (3 * K * Kf) *
            Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 (U × X))) := fun a ↦ by
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK) hLip.Kf_nonneg)
        dist_nonneg)]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
        (mul_nonneg (mul_nonneg (by norm_num) hK) hLip.Kf_nonneg)
    have h_int_bound : Integrable (fun a : Fin m → U × X ↦
        (3 * K * Kf) * dist (Θs n).1 (empiricalMeasureToWassersteinSpace 1 a)) PmΘ :=
      Integrable.of_bound hm_bound.aestronglyMeasurable _
        (Eventually.of_forall fun a ↦ by simpa [Real.norm_eq_abs] using h_diam a)
    exact integral_mono ((integrable_const I₁).sub hI₂_int).abs h_int_bound h_pt_bound
  -- Step 2: Show `Θ_hat n ω → Θ` and `μ_hat n ω → μ` `P`-a.e., hence coupling integral → 0.
  have hΘ_hat_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ Θ_hat n ω) atTop (𝓝 Θ) := by
    have hZ_indep : iIndepFun Z_hat P :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ mΘ.prod Pw)).comp
        (fun _ ↦ Prod.fst) (fun _ ↦ measurable_fst)
    have hZ_law : ∀ i : ℕ, HasLaw (Z_hat i) mΘ P := fun i ↦
      { aemeasurable := (measurable_fst.comp (measurable_pi_apply i)).aemeasurable
        map_eq := by
          have : Z_hat i = Prod.fst ∘ (fun ω : Ω ↦ ω i) := rfl
          rw [this, ← Measure.map_map measurable_fst (measurable_pi_apply i),
            Measure.infinitePi_map_eval]
          change (mΘ.prod Pw).fst = mΘ
          exact Measure.fst_prod }
    have h_ed := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae
      (μ := (Θ : ProbabilityMeasure (U × X))) (p := 1) one_ne_zero ENNReal.one_ne_top
      Θ.hasFiniteMoment hZ_indep hZ_law
    filter_upwards [h_ed] with ω hω
    exact (tendsto_empiricalMeasure_to_wasserstein hω).comp hr
  have hμ_hat_ae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ μ_hat n ω) atTop (𝓝 μ) := by
    filter_upwards [hΘ_hat_ae] with ω hω
    have h_snd_eq : ∀ n, μ_hat n ω = sndMarginal (Θ_hat n ω) := fun n ↦ by
      dsimp only [μ_hat, Θ_hat, Z_hat, x_hat]
      exact (sndMarginal_empiricalMeasureToWassersteinSpace _ _).symm
    simp_rw [h_snd_eq, ← hsndΘ]
    exact (continuous_sndMarginal (U := U) (X := X)).continuousAt.tendsto.comp hω
  have h_coup_tend :
      Tendsto (fun n ↦ ∫ ω : Ω, (3 * K * Kf) * dist (Θs n).1 (Θ_hat n ω) ∂P) atTop (𝓝 0) := by
    let D_UX := Metric.diam (Set.univ : Set (TauCeti.WassersteinSpace 1 (U × X)))
    have h0_int : ∫ _ : Ω, (0 : ℝ) ∂P = 0 := integral_zero _ _
    rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (3 * K * Kf) * D_UX)
      (fun n ↦ (measurable_const.mul (measurable_const.dist (hΘ_hat_meas n))).aestronglyMeasurable)
      (integrable_const _) (fun n ↦ Eventually.of_forall fun ω ↦ ?_) ?_
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK)
        hLip.Kf_nonneg) dist_nonneg)]
      exact mul_le_mul_of_nonneg_left
        (Metric.dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _))
        (mul_nonneg (mul_nonneg (by norm_num) hK) hLip.Kf_nonneg)
    · filter_upwards [hΘ_hat_ae] with ω hω
      simpa only [dist_self, mul_zero] using (hΘs.dist hω).const_mul (3 * K * Kf)
  -- Step 3: Show `F_ω n ω → g (infMeasureFlow Pw f hf μ Θ w₀)` `P`-a.e., hence `∫ F_ω n ∂P`
  -- converges to `g (infMeasureFlow Pw f hf μ Θ w₀)`.
  let Y_iid : ℕ → Ω → X := fun i ω ↦ f (x_hat i ω) (u_hat i ω) μ (w_hat i ω) w₀
  let μ_inf := infMeasureFlow Pw f hf μ Θ w₀
  have hG_meas : Measurable (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) :=
    hf.comp ((measurable_fst.snd.prodMk
      (measurable_fst.fst.prodMk (measurable_const (a := μ)))).prodMk
      (measurable_snd.prodMk (measurable_const (a := w₀))))
  have hY_indep : iIndepFun Y_iid P :=
    (TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℕ ↦ mΘ.prod Pw)).comp
      (fun _ q ↦ f q.1.2 q.1.1 μ q.2 w₀) (fun _ ↦ hG_meas)
  have hY_law : ∀ i : ℕ, HasLaw (Y_iid i) ((μ_inf : ProbabilityMeasure X) : Measure X) P := fun i ↦
    { aemeasurable := (hG_meas.comp (measurable_pi_apply i)).aemeasurable
      map_eq := by
        have : Y_iid i = (fun q : (U × X) × W ↦ f q.1.2 q.1.1 μ q.2 w₀) ∘
            (fun ω : Ω ↦ ω i) := rfl
        rw [this, ← Measure.map_map hG_meas (measurable_pi_apply i),
          Measure.infinitePi_map_eval, coe_infMeasureFlow] }
  have hν_iid_ae : ∀ᵐ ω ∂P,
      Tendsto (fun n ↦ empiricalMeasureToWassersteinSpace 1
        (fun i : Fin (r n + 1) ↦ Y_iid i.1 ω)) atTop (𝓝 μ_inf) := by
    have h_ed := TauCeti.tendsto_wassersteinEDist_empiricalMeasure_ae
      (μ := (μ_inf : ProbabilityMeasure X)) (p := 1) one_ne_zero ENNReal.one_ne_top
      μ_inf.hasFiniteMoment hY_indep hY_law
    filter_upwards [h_ed] with ω hω
    exact (tendsto_empiricalMeasure_to_wasserstein hω).comp hr
  have hFω_tend : Tendsto (fun n ↦ ∫ ω : Ω, F_ω n ω ∂P) atTop (𝓝 (g μ_inf)) := by
    have hlim_int : ∫ _ : Ω, g μ_inf ∂P = g μ_inf := by
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
    rw [← hlim_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ B)
      (fun n ↦ (hFω_meas n).aestronglyMeasurable) (integrable_const B)
      (fun n ↦ Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using hB_gN n (ν_hat n ω)) ?_
    filter_upwards [hμ_hat_ae, hν_iid_ae] with ω hμ_ω hν_ω
    have hν_hat_tend : Tendsto (fun n ↦ (ν_hat n ω : TauCeti.WassersteinSpace 1 X))
        atTop (𝓝 μ_inf) := by
      have hdist_le : ∀ n,
          dist (ν_hat n ω : TauCeti.WassersteinSpace 1 X)
            (empiricalMeasureToWassersteinSpace 1 (fun i : Fin (r n + 1) ↦ Y_iid i.1 ω)) ≤
          Kf * dist (μ_hat n ω) μ := fun n ↦ by
        dsimp only [ν_hat, empSubtypeMap]
        rw [dist_empiricalMeasureToWassersteinSpace_one_eq_iInf_perm]
        refine (ciInf_le (Finite.bddBelow_range _) (1 : Equiv.Perm (Fin (r n + 1)))).trans ?_
        calc (((r n + 1 : ℕ) : ℝ)⁻¹ * ∑ i : Fin (r n + 1),
              dist (vectorNextState f (fun j ↦ x_hat j.1 ω) (fun j ↦ u_hat j.1 ω)
                (fun j ↦ w_hat j.1 ω) w₀ i) (Y_iid i.1 ω))
            ≤ ((r n + 1 : ℕ) : ℝ)⁻¹ * ∑ _i : Fin (r n + 1), Kf * dist (μ_hat n ω) μ := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
              simp only [vectorNextState_apply, Y_iid]
              simpa [dist_self, zero_add] using hLip.f_lipschitz (x_hat i.1 ω) (x_hat i.1 ω)
                (u_hat i.1 ω) (u_hat i.1 ω) (μ_hat n ω) μ (w_hat i.1 ω) w₀
          _ = Kf * dist (μ_hat n ω) μ := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ (Nat.cast_ne_zero.2 (Nat.succ_ne_zero (r n))), one_mul]
      have hdist0 : Tendsto (fun n ↦ dist (ν_hat n ω : TauCeti.WassersteinSpace 1 X)
          (empiricalMeasureToWassersteinSpace 1 (fun i : Fin (r n + 1) ↦ Y_iid i.1 ω)))
          atTop (𝓝 0) := by
        refine squeeze_zero (fun _ ↦ dist_nonneg) hdist_le ?_
        simpa only [dist_self, mul_zero] using
          (hμ_ω.dist (tendsto_const_nhds (x := μ))).const_mul Kf
      exact tendsto_of_tendsto_of_dist hν_ω (by simpa only [dist_comm] using hdist0)
    exact hg_lim (fun n ↦ ν_hat n ω) μ_inf hν_hat_tend
  -- Combine Step 1 and Step 3.
  have hdiff0 : Tendsto (fun n ↦
      (∫ w : Fin (r n + 1) → W, F_fin n (w, w₀) ∂(Measure.pi fun _ ↦ Pw)) -
        ∫ ω : Ω, F_ω n ω ∂P) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n ↦ by simpa [Real.norm_eq_abs] using h_coup_bound n) h_coup_tend
  simpa only [sub_add_cancel, zero_add] using hdiff0.add hFω_tend

/-- **Appendix B Lemma 1**: full-sequence form `N = n + 1 → ∞`. -/
theorem tendsto_integral_finiteTransitionKernel_of_lipschitz
    {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
    [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {K : ℝ} (hK : 0 ≤ K)
    (gN : ∀ n : ℕ, ↥(empiricalSimplex (n + 1) 1 X) → ℝ)
    (g : TauCeti.WassersteinSpace 1 X → ℝ)
    (hg_lip : ∀ n (ν₁ ν₂ : ↥(empiricalSimplex (n + 1) 1 X)),
      |gN n ν₁ - gN n ν₂| ≤ K * dist ν₁.1 ν₂.1)
    (hg_lim : ∀ (νs : ∀ n, ↥(empiricalSimplex (n + 1) 1 X)) (ν : TauCeti.WassersteinSpace 1 X),
      Tendsto (fun n ↦ (νs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 ν) →
      Tendsto (fun n ↦ gN n (νs n)) atTop (𝓝 (g ν)))
    {μs : ∀ n, ↥(empiricalSimplex (n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {Θs : ∀ n, ↥(empiricalSimplex (n + 1) 1 (U × X))}
    {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hΘs_mem : ∀ n, Θs n ∈ finiteAdmissibleActions (n + 1) (μs n))
    (hΘs : Tendsto (fun n ↦ (Θs n : TauCeti.WassersteinSpace 1 (U × X))) atTop (𝓝 Θ)) :
    Tendsto (fun n ↦ ∫ μ₁, gN n μ₁ ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n))
      atTop (𝓝 (∫ μ₁, g μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) :=
  tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto Pw P0 f hf hLip
    tendsto_id hK gN g hg_lip hg_lim hμs hΘs_mem hΘs

/-- Bounded-continuous corollary of Appendix B Lemma 1 along an arbitrary subsequence `r n → ∞`. -/
theorem tendsto_integral_finiteTransitionKernel_of_continuous_of_tendsto
    {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
    [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) {r : ℕ → ℕ} (hr : Tendsto r atTop atTop)
    (φ : TauCeti.WassersteinSpace 1 X →ᵇ ℝ)
    {μs : ∀ n, ↥(empiricalSimplex (r n + 1) 1 X)} {μ : TauCeti.WassersteinSpace 1 X}
    (hμs : Tendsto (fun n ↦ (μs n : TauCeti.WassersteinSpace 1 X)) atTop (𝓝 μ))
    {Θs : ∀ n, ↥(empiricalSimplex (r n + 1) 1 (U × X))}
    {Θ : TauCeti.WassersteinSpace 1 (U × X)}
    (hΘs_mem : ∀ n, Θs n ∈ finiteAdmissibleActions (r n + 1) (μs n))
    (hΘs : Tendsto (fun n ↦ (Θs n : TauCeti.WassersteinSpace 1 (U × X))) atTop (𝓝 Θ)) :
    Tendsto (fun n ↦ ∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n))
      atTop (𝓝 (∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))) := by
  have : CompactSpace (TauCeti.WassersteinSpace 1 X) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : BorelSpace (TauCeti.WassersteinSpace 1 X) := borelSpace_wassersteinSpace_one
  have : PolishSpace (TauCeti.WassersteinSpace 1 X) := polishSpace_wassersteinSpace_one
  have : BorelSpace ↥(empiricalSimplex 1 1 X) := Subtype.borelSpace _
  have : Nonempty (TauCeti.WassersteinSpace 1 X) :=
    ⟨TauCeti.WassersteinSpace.mk ⟨Measure.dirac (Classical.arbitrary X), inferInstance⟩
      (TauCeti.hasFiniteMoment_dirac 1 _)⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L, ψ, hL, hψ_lip, hψ_approx⟩ := exists_lipschitz_approx_of_continuous φ (ε := ε / 3)
    (by positivity)
  have hψ_cont : Continuous ψ :=
    (LipschitzWith.of_dist_le_mul (K := (⟨L, hL⟩ : ℝ≥0)) fun ν₁ ν₂ ↦ by
      rw [Real.dist_eq]; exact hψ_lip ν₁ ν₂).continuous
  have hlim := tendsto_integral_finiteTransitionKernel_of_lipschitz_of_tendsto Pw P0 f hf hLip
    hr hL (fun _ ν ↦ ψ ν.1) ψ (fun _ ν₁ ν₂ ↦ hψ_lip ν₁.1 ν₂.1)
    (fun νs ν hνs ↦ (hψ_cont.continuousAt.tendsto.comp hνs)) hμs hΘs_mem hΘs
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hlim (ε / 3) (by positivity)
  refine ⟨N₀, fun n hn ↦ ?_⟩
  have h_fin_err :
      |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
          ∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n)| ≤ ε / 3 := by
    have : BorelSpace ↥(empiricalSimplex (r n + 1) 1 X) := Subtype.borelSpace _
    have h1 : Integrable (fun μ₁ : ↥(empiricalSimplex (r n + 1) 1 X) ↦ φ μ₁.1)
        (finiteTransitionKernel Pw P0 f hf (μs n, Θs n)) :=
      Integrable.of_bound (φ.continuous.comp continuous_subtype_val).measurable.aestronglyMeasurable
        ‖φ‖ (Eventually.of_forall fun μ₁ ↦ φ.norm_coe_le_norm μ₁.1)
    have h2 : Integrable (fun μ₁ : ↥(empiricalSimplex (r n + 1) 1 X) ↦ ψ μ₁.1)
        (finiteTransitionKernel Pw P0 f hf (μs n, Θs n)) :=
      Integrable.of_bound (hψ_cont.comp continuous_subtype_val).measurable.aestronglyMeasurable
        (‖φ‖ + ε / 3) (Eventually.of_forall fun μ₁ ↦ by
          have := abs_le.1 (hψ_approx μ₁.1)
          have := abs_le.1 (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm μ₁.1)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    rw [← integral_sub h1 h2]
    exact abs_integral_le_of_bound _ fun μ₁ ↦ hψ_approx μ₁.1
  have h_inf_err :
      |∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) -
          ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)| ≤ ε / 3 := by
    have h1 : Integrable (fun μ₁ ↦ ψ μ₁) (infTransitionKernel Pw P0 f hf (μ, Θ)) :=
      Integrable.of_bound hψ_cont.measurable.aestronglyMeasurable (‖φ‖ + ε / 3)
        (Eventually.of_forall fun μ₁ ↦ by
          have := abs_le.1 (hψ_approx μ₁)
          have := abs_le.1 (by simpa [Real.norm_eq_abs] using φ.norm_coe_le_norm μ₁)
          rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith)
    have h2 : Integrable (fun μ₁ ↦ φ μ₁) (infTransitionKernel Pw P0 f hf (μ, Θ)) :=
      Integrable.of_bound φ.continuous.measurable.aestronglyMeasurable ‖φ‖
        (Eventually.of_forall fun μ₁ ↦ φ.norm_coe_le_norm μ₁)
    rw [← integral_sub h1 h2]
    exact abs_integral_le_of_bound _ fun μ₁ ↦ by rw [abs_sub_comm]; exact hψ_approx μ₁
  have hmid := hN₀ n hn
  rw [Real.dist_eq] at hmid ⊢
  calc |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
          ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)|
      = |(∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
            ∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n)) +
          ((∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
            ∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)) +
          (∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) -
            ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)))| := by ring_nf
    _ ≤ |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
            ∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n)| +
          |(∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
            ∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)) +
          (∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) -
            ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ))| := abs_add_le _ _
    _ ≤ |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
            ∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n)| +
          (|∫ μ₁, ψ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs n, Θs n) -
            ∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)| +
          |∫ μ₁, ψ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ) -
            ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (μ, Θ)|) :=
          add_le_add le_rfl (abs_add_le _ _)
    _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
    _ = ε := by ring

/-- Second marginal of an `N`-point empirical joint measure lies in `empiricalSimplex N 1 X`. -/
theorem sndMarginal_mem_empiricalSimplex {N : ℕ} [NeZero N] {U X : Type*}
    [MetricSpace U] [MeasurableSpace U] [BorelSpace U]
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X]
    {Θ : TauCeti.WassersteinSpace 1 (U × X)} (hΘ : Θ ∈ empiricalSimplex N 1 (U × X)) :
    sndMarginal Θ ∈ empiricalSimplex N 1 X := by
  obtain ⟨z, hz⟩ := mem_empiricalSimplex_iff.1 hΘ
  refine mem_empiricalSimplex_iff.2 ⟨fun i ↦ (z i).2, ?_⟩
  rw [← hz]
  exact (sndMarginal_empiricalMeasureToWassersteinSpace (fun i ↦ (z i).1) (fun i ↦ (z i).2)).symm

/-- Uniform convergence over all empirical joint distributions `ΘN ∈ P_{n+1}(U × X)` of the
finite-population transition integral to the infinite-population transition integral for any
bounded continuous test function `φ : P₁(X) →ᵇ ℝ`. -/
theorem tendstoUniformly_integral_finiteTransitionKernel_of_continuous
    {X U W W₀ : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X]
    [BorelSpace X] [MetricSpace U] [CompactSpace U] [MeasurableSpace U]
    [BorelSpace U] [MeasurableSpace W] (Pw : Measure W) [IsProbabilityMeasure Pw]
    [MeasurableSpace W₀] (P0 : Measure W₀) [IsProbabilityMeasure P0]
    (f : X → U → TauCeti.WassersteinSpace 1 X → W → W₀ → X)
    (hf : Measurable (fun q : (X × U × TauCeti.WassersteinSpace 1 X) × (W × W₀) ↦
      f q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2))
    {c : X → U → TauCeti.WassersteinSpace 1 X → ℝ} {Kf Kc : ℝ}
    (hLip : LipschitzRegularity f c Kf Kc) (φ : TauCeti.WassersteinSpace 1 X →ᵇ ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, ∀ (ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X))),
      |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf
            (⟨sndMarginal ΘN.1, sndMarginal_mem_empiricalSimplex ΘN.2⟩, ΘN) -
          ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal ΘN.1, ΘN.1)| < ε := by
  have : PolishSpace X := inferInstance
  have : PolishSpace U := inferInstance
  have : StandardBorelSpace X := standardBorel_of_polish
  have : StandardBorelSpace U := standardBorel_of_polish
  have : BorelSpace (U × X) := inferInstance
  have : PolishSpace (U × X) := inferInstance
  have : StandardBorelSpace (U × X) := standardBorel_of_polish
  have : CompactSpace (TauCeti.WassersteinSpace 1 (U × X)) :=
    compactSpace_wassersteinSpace ENNReal.one_ne_top
  have : PolishSpace (TauCeti.WassersteinSpace 1 (U × X)) := polishSpace_wassersteinSpace_one
  by_contra hnot
  push Not at hnot
  have hbad : ∀ k : ℕ, ∃ (n : ℕ) (ΘN : ↥(empiricalSimplex (n + 1) 1 (U × X))),
      k ≤ n ∧ ε ≤ |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf
          (⟨sndMarginal ΘN.1, sndMarginal_mem_empiricalSimplex ΘN.2⟩, ΘN) -
        ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal ΘN.1, ΘN.1)| := fun k ↦ by
    obtain ⟨n, hn, ΘN, hΘN⟩ := hnot k
    exact ⟨n, ΘN, hn, hΘN⟩
  let step : ℕ → Σ n : ℕ, ↥(empiricalSimplex (n + 1) 1 (U × X)) :=
    Nat.rec ⟨(hbad 0).choose, (hbad 0).choose_spec.choose⟩ fun _ prev ↦
      ⟨(hbad (prev.1 + 1)).choose, (hbad (prev.1 + 1)).choose_spec.choose⟩
  let r : ℕ → ℕ := fun k ↦ (step k).1
  let Θs : ∀ k, ↥(empiricalSimplex (r k + 1) 1 (U × X)) := fun k ↦ (step k).2
  have hr_mono : StrictMono r := strictMono_nat_of_lt_succ fun k ↦ by
    change (step k).1 < (hbad ((step k).1 + 1)).choose
    exact (hbad ((step k).1 + 1)).choose_spec.choose_spec.1
  have h_eps : ∀ k, ε ≤ |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf
      (⟨sndMarginal (Θs k).1, sndMarginal_mem_empiricalSimplex (Θs k).2⟩, Θs k) -
      ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal (Θs k).1, (Θs k).1)| := fun k ↦ by
    cases k with
    | zero => exact (hbad 0).choose_spec.choose_spec.2
    | succ k => exact (hbad ((step k).1 + 1)).choose_spec.choose_spec.2
  obtain ⟨Θ, -, s, hs_mono, hΘ_lim⟩ :=
    isCompact_univ.isSeqCompact (fun k ↦ Set.mem_univ ((Θs k).1))
  let r' : ℕ → ℕ := r ∘ s
  have hr' : Tendsto r' atTop atTop := (hr_mono.comp hs_mono).tendsto_atTop
  let Θs' : ∀ m, ↥(empiricalSimplex (r' m + 1) 1 (U × X)) := fun m ↦ Θs (s m)
  let μs' : ∀ m, ↥(empiricalSimplex (r' m + 1) 1 X) := fun m ↦
    ⟨sndMarginal (Θs' m).1, sndMarginal_mem_empiricalSimplex (Θs' m).2⟩
  have hμs' : Tendsto (fun m ↦ (μs' m : TauCeti.WassersteinSpace 1 X)) atTop
      (𝓝 (sndMarginal Θ)) :=
    (continuous_sndMarginal (U := U) (X := X)).continuousAt.tendsto.comp hΘ_lim
  have hlim_fin := tendsto_integral_finiteTransitionKernel_of_continuous_of_tendsto Pw P0 f hf hLip
    hr' φ hμs' (fun m ↦ mem_finiteAdmissibleActions_iff.2 rfl) hΘ_lim
  have hcont_inf : Continuous (fun Θ' : TauCeti.WassersteinSpace 1 (U × X) ↦
      ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal Θ', Θ')) :=
    (continuous_integral_infTransitionKernel Pw P0 hf hLip φ.continuous).comp
      ((continuous_sndMarginal (U := U) (X := X)).prodMk continuous_id)
  have hlim_inf : Tendsto (fun m ↦ ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf
      (sndMarginal (Θs' m).1, (Θs' m).1)) atTop
      (𝓝 (∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal Θ, Θ))) :=
    hcont_inf.continuousAt.tendsto.comp hΘ_lim
  have hdiff : Tendsto (fun m ↦ |∫ μ₁, φ μ₁.1 ∂finiteTransitionKernel Pw P0 f hf (μs' m, Θs' m) -
      ∫ μ₁, φ μ₁ ∂infTransitionKernel Pw P0 f hf (sndMarginal (Θs' m).1, (Θs' m).1)|)
      atTop (𝓝 0) := by
    simpa only [sub_self, abs_zero] using (hlim_fin.sub hlim_inf).abs
  obtain ⟨m, hm⟩ := (hdiff.eventually (gt_mem_nhds hε)).exists
  exact (h_eps (s m)).not_gt hm

end KeyLemma

end Papers.arxiv_2309_11744
