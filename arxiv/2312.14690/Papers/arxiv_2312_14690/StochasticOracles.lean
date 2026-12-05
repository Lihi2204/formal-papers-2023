module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youcheng Niu, Jinming Xu, Ying Sun, Yan
   Huang, Li Chai, "Distributed Stochastic Bilevel Optimization: Improved Complexity and
   Heterogeneity Analysis", arXiv:2312.14690, https://arxiv.org/abs/2312.14690. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14690.Algorithm

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Conditional Expectation, Orthogonality, and `L^2` Regularity of LoPA Iterates

This module establishes the probabilistic foundations for Algorithm 1 (`lopaSeq`) under Assumption 5
(`AssStochastic`): independence of step-`k` oracle draws from the canonical filtration
`lopaFiltration`, unbiasedness and second-moment variance bounds for random-argument vector and
operator oracles, pairwise orthogonality of distinct slot/node noise terms, `L^2(μ)` square
integrability of all iterates and `L^1(μ)` integrability of the global objective, and exact first
and second moment bounds for `lopaDirD`, `lopaDirH`, and `lopaDirS`.
-/

@[expose] public section

open Filter InnerProductSpace Matrix MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal Gradient MeasureTheory NNReal ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2312_14690

universe u

section ConditionalExpectationHelpers

variable {m n p : ℕ}
  {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
  [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
  [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
  {Ω : Type*} {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit mℱ [IsProbabilityMeasure μ] in
private lemma indep_coord_lopaFiltration
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    (hind : iIndepFun sampleVar μ) (hmeas : ∀ idx, Measurable (sampleVar idx))
    (k : ℕ) (i : Fin m) (s : StochSlot) :
    Indep (MeasurableSpace.comap (sampleVar (k, i, s)) inferInstance)
      (lopaFiltration sampleVar k) μ := by
  have hdisj : Disjoint ({(k, i, s)} : Set (ℕ × Fin m × StochSlot)) { idx | idx.1 < k } := by
    rw [Set.disjoint_singleton_left]
    simp
  have hb := TauCeti.Probability.indep_blockSigma_of_disjoint hind hmeas hdisj
  rwa [TauCeti.Probability.blockSigma_def, iSup_singleton,
    ← lopaFiltration_eq_blockSigma hmeas k] at hb

omit mℱ [IsProbabilityMeasure μ] in
private lemma indep_sup_coord_lopaFiltration
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    (hind : iIndepFun sampleVar μ) (hmeas : ∀ idx, Measurable (sampleVar idx))
    (k : ℕ) {i₁ i₂ : Fin m} {s₁ s₂ : StochSlot} (hne : (i₁, s₁) ≠ (i₂, s₂)) :
    Indep (lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance)
      (MeasurableSpace.comap (sampleVar (k, i₂, s₂)) inferInstance) μ := by
  have hdisj : Disjoint (insert (k, i₁, s₁) { idx : ℕ × Fin m × StochSlot | idx.1 < k })
      {(k, i₂, s₂)} := by
    rw [Set.disjoint_singleton_right]
    rintro (heq | hlt)
    · exact hne (Prod.ext (congrArg (·.2.1) heq.symm) (congrArg (·.2.2) heq.symm))
    · exact absurd hlt (lt_irrefl k)
  have hb := TauCeti.Probability.indep_blockSigma_of_disjoint hind hmeas hdisj
  have hleft : TauCeti.Probability.blockSigma sampleVar
      (insert (k, i₁, s₁) { idx : ℕ × Fin m × StochSlot | idx.1 < k }) =
      lopaFiltration sampleVar k ⊔
        MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance := by
    rw [lopaFiltration_eq_blockSigma hmeas k, TauCeti.Probability.blockSigma_def,
      TauCeti.Probability.blockSigma_def, iSup_insert, sup_comm]
  have hright : TauCeti.Probability.blockSigma sampleVar {(k, i₂, s₂)} =
      MeasurableSpace.comap (sampleVar (k, i₂, s₂)) inferInstance := by
    rw [TauCeti.Probability.blockSigma_def, iSup_singleton]
  rwa [hleft, hright] at hb

omit mℱ [IsProbabilityMeasure μ] in
private lemma integral_map_oracle_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable Y)
    {φ : β → E} (hφ : StronglyMeasurable φ) :
    ∫ y, φ y ∂(μ.map Y) = ∫ ω, φ (Y ω) ∂μ :=
  integral_map hY.aemeasurable hφ.aestronglyMeasurable

omit mℱ [IsProbabilityMeasure μ] in
private lemma lintegral_map_enorm_sq_eq {E : Type*} [NormedAddCommGroup E]
    {β : Type*} [MeasurableSpace β] {Y : Ω → β} (hY : Measurable Y)
    {φ : β → E} (hφ : StronglyMeasurable φ) :
    ∫⁻ y, ‖φ y‖ₑ ^ 2 ∂(μ.map Y) = ∫⁻ ω, ‖φ (Y ω)‖ₑ ^ 2 ∂μ :=
  lintegral_map (hφ.eNorm.pow_const 2) hY

omit mℱ [IsProbabilityMeasure μ] in
private lemma lintegral_enorm_sq_eq_ofReal {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hf : MemLp f 2 μ) :
    ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ = ENNReal.ofReal (∫ ω, ‖f ω‖ ^ 2 ∂μ) := by
  have hint_sq : Integrable (fun ω ↦ ‖f ω‖ ^ 2) μ := hf.integrable_norm_pow (by norm_num)
  rw [ofReal_integral_eq_lintegral_ofReal hint_sq (ae_of_all _ fun ω ↦ sq_nonneg _)]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

omit mℱ [IsProbabilityMeasure μ] in
private lemma memLp_two_and_integral_sq_of_lintegral_le {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hsm : StronglyMeasurable f) {B : ℝ} (hB : 0 ≤ B)
    (hlint : ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal B) :
    MemLp f 2 μ ∧ ∫ ω, ‖f ω‖ ^ 2 ∂μ ≤ B := by
  have hmem : MemLp f 2 μ := by
    rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
      hsm.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat]
    exact lt_of_le_of_lt hlint ENNReal.ofReal_lt_top
  refine ⟨hmem, ?_⟩
  rw [← ENNReal.ofReal_le_ofReal_iff hB, ← lintegral_enorm_sq_eq_ofReal hmem]
  exact hlint

omit mℱ [IsProbabilityMeasure μ] in
private lemma lintegral_prod_mul_le_of_map_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    {Z : Ω → α} (hZ : Measurable Z) {Y : Ω → β} (hY : Measurable Y)
    [SFinite (μ.map Y)]
    (hprod : μ.map (fun ω ↦ (Z ω, Y ω)) = (μ.map Z).prod (μ.map Y))
    {f : α → β → ℝ≥0∞} (hf : Measurable (fun q : α × β ↦ f q.1 q.2))
    {g : α → ℝ≥0∞} (hg : Measurable g)
    {c d : ℝ≥0∞} (hc : ∀ a, ∫⁻ b, f a b ∂(μ.map Y) ≤ c) (hd : ∫⁻ a, g a ∂(μ.map Z) ≤ d) :
    ∫⁻ ω, f (Z ω) (Y ω) * g (Z ω) ∂μ ≤ c * d := by
  have hfg : Measurable (fun q : α × β ↦ f q.1 q.2 * g q.1) :=
    hf.mul (hg.comp measurable_fst)
  calc ∫⁻ ω, f (Z ω) (Y ω) * g (Z ω) ∂μ
      = ∫⁻ q, f q.1 q.2 * g q.1 ∂(μ.map (fun ω ↦ (Z ω, Y ω))) :=
          (lintegral_map hfg (hZ.prodMk hY)).symm
    _ = ∫⁻ q, f q.1 q.2 * g q.1 ∂((μ.map Z).prod (μ.map Y)) := by rw [hprod]
    _ = ∫⁻ a, ∫⁻ b, f a b * g a ∂(μ.map Y) ∂(μ.map Z) :=
          lintegral_prod _ hfg.aemeasurable
    _ = ∫⁻ a, (∫⁻ b, f a b ∂(μ.map Y)) * g a ∂(μ.map Z) :=
          lintegral_congr fun a ↦ lintegral_mul_const _
            (hf.comp ((measurable_const (a := a)).prodMk measurable_id))
    _ ≤ ∫⁻ a, c * g a ∂(μ.map Z) :=
          lintegral_mono fun a ↦ mul_le_mul_of_nonneg_right (hc a) (by positivity)
    _ = c * ∫⁻ a, g a ∂(μ.map Z) := lintegral_const_mul _ hg
    _ ≤ c * d := mul_le_mul_of_nonneg_left hd (by positivity)

omit mΩ [IsProbabilityMeasure μ] in
private lemma stronglyMeasurable_oracle_comp
    {E β : Type*} [NormedAddCommGroup E] [MeasurableSpace β]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : StronglyMeasurable[mℱ] X) (hΘ : StronglyMeasurable[mℱ] Θ)
    {Y : Ω → β} (hY : Measurable[mℱ] Y)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → E}
    (hφ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      φ q.1.1 q.1.2 q.2)) :
    StronglyMeasurable[mℱ] (fun ω ↦ φ (X ω) (Θ ω) (Y ω)) :=
  hφ.comp_measurable ((hX.measurable.prodMk hΘ.measurable).prodMk hY)

omit mΩ [IsProbabilityMeasure μ] in
private lemma stronglyMeasurable_clm_oracle_comp
    {E' E β : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace β]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)} {V : Ω → E'}
    (hX : StronglyMeasurable[mℱ] X) (hΘ : StronglyMeasurable[mℱ] Θ)
    (hV : StronglyMeasurable[mℱ] V) {Y : Ω → β} (hY : Measurable[mℱ] Y)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → (E' →L[ℝ] E)}
    (hφ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      φ q.1.1 q.1.2 q.2)) :
    StronglyMeasurable[mℱ] (fun ω ↦ φ (X ω) (Θ ω) (Y ω) (V ω)) := by
  have hclm : Continuous (fun q : (E' →L[ℝ] E) × E' ↦ q.1 q.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hclm.comp_stronglyMeasurable
    ((stronglyMeasurable_oracle_comp hX hΘ hY hφ).prodMk hV)

omit mℱ [IsProbabilityMeasure μ] in
private lemma stronglyMeasurable_clm_prod_apply {E' E β : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [MeasurableSpace E'] [BorelSpace E']
    [SecondCountableTopology E']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace β]
    {Δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → (E' →L[ℝ] E)}
    (hΔ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      Δ q.1.1 q.1.2 q.2)) :
    StronglyMeasurable
      (fun q : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × E') × β ↦
        Δ q.1.1.1 q.1.1.2 q.2 q.1.2) :=
  stronglyMeasurable_clm_oracle_comp
    (measurable_fst.comp (measurable_fst.comp measurable_fst)).stronglyMeasurable
    (measurable_snd.comp (measurable_fst.comp measurable_fst)).stronglyMeasurable
    (measurable_snd.comp measurable_fst).stronglyMeasurable
    measurable_snd hΔ

private lemma map_prodMk_eq_prod_of_indep {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (hmℱ : mℱ ≤ mΩ) {Z : Ω → α} (hZ : Measurable[mℱ] Z) {Y : Ω → β} (hY : Measurable Y)
    (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ) :
    μ.map (fun ω ↦ (Z ω, Y ω)) = (μ.map Z).prod (μ.map Y) := by
  have h := TauCeti.Probability.map_restrict_prodMk_eq_prod_of_indep
    hmℱ hZ hY hind MeasurableSet.univ
  simpa [Measure.restrict_univ] using h

/-- For any `mℱ`-measurable pair `(X, Θ)` and independent step-`k` coordinate `Y`, evaluating a
jointly strongly measurable centered oracle `(x, θ, y) ↦ Δ x θ y` with `L^2`-bounded variance
`≤ σ^2` yields an `L^2(μ)` random variable with `∫ ‖Δ (X ω) (Θ ω) (Y ω)‖^2 ∂μ ≤ σ^2` and
conditional expectation `0` given `mℱ`. -/
theorem centered_oracle_memLp_and_condExp {E β : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace β]
    (hmℱ : mℱ ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : StronglyMeasurable[mℱ] X) (hΘ : StronglyMeasurable[mℱ] Θ)
    {Y : Ω → β} (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ)
    {Δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → E}
    (hΔ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      Δ q.1.1 q.1.2 q.2))
    (hmean : ∀ x θ, ∫ ω, Δ x θ (Y ω) ∂μ = 0)
    {σ : ℝ}
    (hvar : ∀ x θ, MemLp (fun ω ↦ Δ x θ (Y ω)) 2 μ ∧
      ∫ ω, ‖Δ x θ (Y ω)‖ ^ 2 ∂μ ≤ σ ^ 2) :
    MemLp (fun ω ↦ Δ (X ω) (Θ ω) (Y ω)) 2 μ ∧
      ∫ ω, ‖Δ (X ω) (Θ ω) (Y ω)‖ ^ 2 ∂μ ≤ σ ^ 2 ∧
      μ[fun ω ↦ Δ (X ω) (Θ ω) (Y ω) | mℱ] =ᵐ[μ] 0 := by
  let Z : Ω → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) := fun ω ↦ (X ω, Θ ω)
  have hZ : Measurable[mℱ] Z := hX.measurable.prodMk hΘ.measurable
  have hZ_amb : Measurable Z := hZ.mono hmℱ le_rfl
  have hcomp_meas : StronglyMeasurable (fun ω ↦ Δ (X ω) (Θ ω) (Y ω)) :=
    hΔ.comp_measurable (hZ_amb.prodMk hY)
  have hprod : μ.map (fun ω ↦ (Z ω, Y ω)) = (μ.map Z).prod (μ.map Y) :=
    map_prodMk_eq_prod_of_indep hmℱ hZ hY hind
  have hinner_le : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p),
      ∫⁻ y, ‖Δ z.1 z.2 y‖ₑ ^ 2 ∂(μ.map Y) ≤ ENNReal.ofReal (σ ^ 2) := by
    intro z
    have hφ : StronglyMeasurable (fun y : β ↦ Δ z.1 z.2 y) :=
      hΔ.comp_measurable ((measurable_const (a := z)).prodMk measurable_id)
    rw [lintegral_map_enorm_sq_eq hY hφ, lintegral_enorm_sq_eq_ofReal (hvar z.1 z.2).1]
    exact ENNReal.ofReal_le_ofReal (hvar z.1 z.2).2
  have hunit : ∫⁻ _z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p),
      (1 : ℝ≥0∞) ∂(μ.map Z) ≤ 1 := by
    rw [lintegral_const, Measure.map_apply hZ_amb MeasurableSet.univ, Set.preimage_univ,
      measure_univ, mul_one]
  have hf_meas : Measurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      ‖Δ q.1.1 q.1.2 q.2‖ₑ ^ 2) :=
    hΔ.eNorm.pow_const 2
  have hlint_le : ∫⁻ ω, ‖Δ (X ω) (Θ ω) (Y ω)‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (σ ^ 2) := by
    have hpm := lintegral_prod_mul_le_of_map_eq hZ_amb hY hprod
      (f := fun (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) (y : β) ↦
        ‖Δ z.1 z.2 y‖ₑ ^ 2)
      hf_meas (g := fun _ ↦ 1) measurable_const hinner_le hunit
    simpa [mul_one] using hpm
  obtain ⟨hmem, hvar_out⟩ :=
    memLp_two_and_integral_sq_of_lintegral_le hcomp_meas (sq_nonneg σ) hlint_le
  have hint : Integrable (fun ω ↦ Δ (X ω) (Θ ω) (Y ω)) μ := hmem.integrable one_le_two
  have hcond : μ[fun ω ↦ Δ (X ω) (Θ ω) (Y ω) | mℱ] =ᵐ[μ] 0 := by
    have hc := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
      hmℱ hZ hY hind (f := fun q ↦ Δ q.1.1 q.1.2 q.2) hΔ hint
    refine hc.trans (ae_of_all _ fun ω ↦ ?_)
    dsimp only
    simp only [Pi.zero_apply]
    have hψ : StronglyMeasurable (fun y : β ↦ Δ (X ω) (Θ ω) y) :=
      hΔ.comp_measurable ((measurable_const (a := (X ω, Θ ω))).prodMk measurable_id)
    rw [integral_map_oracle_eq hY hψ, hmean (X ω) (Θ ω)]
  exact ⟨hmem, hvar_out, hcond⟩

private lemma memLp_two_and_integral_sq_of_norm_le_mul {α β E' E : Type*}
    [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E'] [MeasurableSpace E'] [BorelSpace E']
    [NormedAddCommGroup E]
    (hmℱ : mℱ ≤ mΩ)
    {U : Ω → α} {V : Ω → E'} {F : Ω → E}
    (hU : Measurable[mℱ] U) (hV : StronglyMeasurable[mℱ] V) (hV_L2 : MemLp V 2 μ)
    {Y : Ω → β} (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ)
    {r : α → β → ℝ} (hr : Measurable (fun q : α × β ↦ r q.1 q.2))
    (hF_meas : StronglyMeasurable F)
    (hF_le : ∀ ω, ‖F ω‖ ≤ r (U ω) (Y ω) * ‖V ω‖)
    {σ : ℝ}
    (hr_var : ∀ u, Integrable (fun ω ↦ (r u (Y ω)) ^ 2) μ ∧
      ∫ ω, (r u (Y ω)) ^ 2 ∂μ ≤ σ ^ 2) :
    MemLp F 2 μ ∧ ∫ ω, ‖F ω‖ ^ 2 ∂μ ≤ σ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ := by
  have hZ : Measurable[mℱ] (fun ω ↦ (U ω, V ω)) := hU.prodMk hV.measurable
  have hZ_amb : Measurable (fun ω ↦ (U ω, V ω)) := hZ.mono hmℱ le_rfl
  have hprod : μ.map (fun ω ↦ ((U ω, V ω), Y ω)) =
      (μ.map (fun ω ↦ (U ω, V ω))).prod (μ.map Y) :=
    map_prodMk_eq_prod_of_indep hmℱ hZ hY hind
  have hinner_le : ∀ z : α × E',
      ∫⁻ y, ENNReal.ofReal ((r z.1 y) ^ 2) ∂(μ.map Y) ≤ ENNReal.ofReal (σ ^ 2) := by
    intro z
    have hφ : Measurable (fun y : β ↦ r z.1 y) :=
      hr.comp ((measurable_const (a := z.1)).prodMk measurable_id)
    rw [lintegral_map ((hφ.pow_const 2).ennreal_ofReal) hY,
      ← ofReal_integral_eq_lintegral_ofReal (hr_var z.1).1 (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hr_var z.1).2
  have hV_lint_le : ∫⁻ z : α × E', ENNReal.ofReal (‖z.2‖ ^ 2) ∂(μ.map (fun ω ↦ (U ω, V ω))) ≤
      ENNReal.ofReal (∫ ω, ‖V ω‖ ^ 2 ∂μ) := by
    rw [lintegral_map ((measurable_snd.norm.pow_const 2).ennreal_ofReal) hZ_amb,
      ← ofReal_integral_eq_lintegral_ofReal (hV_L2.integrable_norm_pow two_ne_zero)
        (ae_of_all _ fun _ ↦ sq_nonneg _)]
  have hpt : ∀ ω, ‖F ω‖ₑ ^ 2 ≤
      ENNReal.ofReal ((r (U ω) (Y ω)) ^ 2) * ENNReal.ofReal (‖V ω‖ ^ 2) := fun ω ↦ by
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hF_le ω) 2)
  have hf_meas : Measurable (fun q : (α × E') × β ↦ ENNReal.ofReal ((r q.1.1 q.2) ^ 2)) :=
    ((hr.pow_const 2).ennreal_ofReal).comp
      ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hg_meas : Measurable (fun z : α × E' ↦ ENNReal.ofReal (‖z.2‖ ^ 2)) :=
    (measurable_snd.norm.pow_const 2).ennreal_ofReal
  have hlint_le : ∫⁻ ω, ‖F ω‖ₑ ^ 2 ∂μ ≤ ENNReal.ofReal (σ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ) := by
    have hpm := lintegral_prod_mul_le_of_map_eq hZ_amb hY hprod
      (f := fun (z : α × E') (y : β) ↦ ENNReal.ofReal ((r z.1 y) ^ 2))
      hf_meas hg_meas hinner_le hV_lint_le
    refine (lintegral_mono hpt).trans (hpm.trans_eq ?_)
    exact (ENNReal.ofReal_mul (sq_nonneg σ)).symm
  have hrhs_nn : 0 ≤ σ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ :=
    mul_nonneg (sq_nonneg σ) (integral_nonneg fun ω ↦ sq_nonneg _)
  exact memLp_two_and_integral_sq_of_lintegral_le hF_meas hrhs_nn hlint_le

private lemma centered_op_oracle_condExp {E' E β : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace β]
    (hmℱ : mℱ ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)} {V : Ω → E'}
    (hX : StronglyMeasurable[mℱ] X) (hΘ : StronglyMeasurable[mℱ] Θ)
    (hV : StronglyMeasurable[mℱ] V)
    {Y : Ω → β} (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ)
    {Δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → (E' →L[ℝ] E)}
    (hΔ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      Δ q.1.1 q.1.2 q.2))
    (hmean : ∀ x θ, ∫ ω, Δ x θ (Y ω) ∂μ = 0)
    (hint_op_all : ∀ x θ, Integrable (fun ω ↦ Δ x θ (Y ω)) μ)
    (hint : Integrable (fun ω ↦ Δ (X ω) (Θ ω) (Y ω) (V ω)) μ) :
    μ[fun ω ↦ Δ (X ω) (Θ ω) (Y ω) (V ω) | mℱ] =ᵐ[μ] 0 := by
  let Z : Ω → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × E' :=
    fun ω ↦ ((X ω, Θ ω), V ω)
  have hZ : Measurable[mℱ] Z := (hX.measurable.prodMk hΘ.measurable).prodMk hV.measurable
  have happ : StronglyMeasurable
      (fun q : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × E') × β ↦
        Δ q.1.1.1 q.1.1.2 q.2 q.1.2) :=
    stronglyMeasurable_clm_prod_apply hΔ
  have hc := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
    hmℱ hZ hY hind
    (f := fun q : ((EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × E') × β ↦
      Δ q.1.1.1 q.1.1.2 q.2 q.1.2) happ hint
  refine hc.trans (ae_of_all _ fun ω ↦ ?_)
  dsimp only [Z]
  simp only [Pi.zero_apply]
  have hψ : StronglyMeasurable (fun y : β ↦ Δ (X ω) (Θ ω) y (V ω)) :=
    (ContinuousLinearMap.apply ℝ E (V ω)).continuous.comp_stronglyMeasurable
      (hΔ.comp_measurable ((measurable_const (a := (X ω, Θ ω))).prodMk measurable_id))
  rw [integral_map_oracle_eq hY hψ,
    ← ContinuousLinearMap.integral_apply (hint_op_all (X ω) (Θ ω)) (V ω),
    hmean (X ω) (Θ ω), zero_apply]

/-- Operator-valued version of `centered_oracle_memLp_and_condExp`: if `(X, Θ, V)` is
`mℱ`-measurable with `V ∈ L^2(μ)` and `Δ : ℝ^n → ℝ^p → β → (E' →L[ℝ] E)` is a centered
`L^2`-bounded operator oracle, then `ω ↦ Δ (X ω) (Θ ω) (Y ω) (V ω)` lies in `L^2(μ)`, has `L^2`
norm squared `≤ σ^2 * ∫ ‖V ω‖^2 ∂μ`, and has conditional expectation `0` given `mℱ`. -/
theorem centered_op_oracle_memLp_and_condExp {E' E β : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace β]
    (hmℱ : mℱ ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)} {V : Ω → E'}
    (hX : StronglyMeasurable[mℱ] X) (hΘ : StronglyMeasurable[mℱ] Θ)
    (hV : StronglyMeasurable[mℱ] V) (hV_L2 : MemLp V 2 μ)
    {Y : Ω → β} (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ)
    {Δ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → (E' →L[ℝ] E)}
    (hΔ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      Δ q.1.1 q.1.2 q.2))
    (hmean : ∀ x θ, ∫ ω, Δ x θ (Y ω) ∂μ = 0)
    {σ : ℝ}
    (hvar : ∀ x θ, MemLp (fun ω ↦ Δ x θ (Y ω)) 2 μ ∧
      ∫ ω, ‖Δ x θ (Y ω)‖ ^ 2 ∂μ ≤ σ ^ 2) :
    MemLp (fun ω ↦ Δ (X ω) (Θ ω) (Y ω) (V ω)) 2 μ ∧
      ∫ ω, ‖Δ (X ω) (Θ ω) (Y ω) (V ω)‖ ^ 2 ∂μ ≤ σ ^ 2 * ∫ ω, ‖V ω‖ ^ 2 ∂μ ∧
      μ[fun ω ↦ Δ (X ω) (Θ ω) (Y ω) (V ω) | mℱ] =ᵐ[μ] 0 := by
  have hcomp_meas : StronglyMeasurable (fun ω ↦ Δ (X ω) (Θ ω) (Y ω) (V ω)) :=
    (stronglyMeasurable_clm_prod_apply hΔ).comp_measurable
      ((((hX.measurable.prodMk hΘ.measurable).prodMk hV.measurable).mono hmℱ le_rfl).prodMk hY)
  obtain ⟨hmem, hvar_out⟩ := memLp_two_and_integral_sq_of_norm_le_mul hmℱ
    (U := fun ω ↦ (X ω, Θ ω)) (r := fun u y ↦ ‖Δ u.1 u.2 y‖)
    (hX.measurable.prodMk hΘ.measurable) hV hV_L2 hY hind hΔ.norm.measurable hcomp_meas
    (fun ω ↦ ContinuousLinearMap.le_opNorm _ _)
    (fun u ↦ ⟨(hvar u.1 u.2).1.integrable_norm_pow two_ne_zero, (hvar u.1 u.2).2⟩)
  have hcond := centered_op_oracle_condExp hmℱ hX hΘ hV hY hind hΔ hmean
    (fun x θ ↦ (hvar x θ).1.integrable one_le_two) (hmem.integrable one_le_two)
  exact ⟨hmem, hvar_out, hcond⟩

omit mℱ [IsProbabilityMeasure μ] in
private lemma integrable_inner_of_memLp {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {U V : Ω → E} (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) :
    Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    continuous_inner.comp_aestronglyMeasurable
      (hU.aestronglyMeasurable.prodMk hV.aestronglyMeasurable)
  have hdom : Integrable (fun ω ↦ (1 / 2 : ℝ) * ‖U ω‖ ^ 2 + (1 / 2 : ℝ) * ‖V ω‖ ^ 2) μ :=
    ((hU.integrable_norm_pow (by norm_num)).const_mul (1 / 2)).add
      ((hV.integrable_norm_pow (by norm_num)).const_mul (1 / 2))
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  have h1 := real_inner_le_norm (U ω) (V ω)
  have h2 := real_inner_le_norm (-(U ω)) (V ω)
  rw [inner_neg_left, norm_neg] at h2
  have habs : |⟪U ω, V ω⟫_ℝ| ≤ ‖U ω‖ * ‖V ω‖ := abs_le.2 ⟨by linarith, h1⟩
  have hsq : ‖U ω‖ * ‖V ω‖ ≤ (1 / 2 : ℝ) * ‖U ω‖ ^ 2 + (1 / 2 : ℝ) * ‖V ω‖ ^ 2 := by
    nlinarith [sq_nonneg (‖U ω‖ - ‖V ω‖)]
  have hrhs : 0 ≤ (1 / 2 : ℝ) * ‖U ω‖ ^ 2 + (1 / 2 : ℝ) * ‖V ω‖ ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hrhs]
  linarith

omit mℱ in
/-- Orthogonality of two `L^2` random vectors measurable with respect to distinct step-`k` slots
when the second has zero conditional expectation given `ℱ^k`. -/
theorem integral_inner_eq_zero_of_disjoint_slot {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E]
    {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
    (hind : iIndepFun sampleVar μ) (hmeas : ∀ idx, Measurable (sampleVar idx))
    (k : ℕ) {i₁ i₂ : Fin m} {s₁ s₂ : StochSlot} (hne : (i₁, s₁) ≠ (i₂, s₂))
    {U V : Ω → E}
    (hU : StronglyMeasurable[lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance] U)
    (hV : StronglyMeasurable[lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₂, s₂)) inferInstance] V)
    (hU_L2 : MemLp U 2 μ) (hV_L2 : MemLp V 2 μ)
    (hV_zero : μ[V | lopaFiltration sampleVar k] =ᵐ[μ] 0) :
    ∫ ω, ⟪U ω, V ω⟫_ℝ ∂μ = 0 := by
  have hm₁ : lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance ≤ mΩ :=
    sup_le ((lopaFiltration sampleVar).le k) (hmeas (k, i₁, s₁)).comap_le
  have hm₂ : MeasurableSpace.comap (sampleVar (k, i₂, s₂)) inferInstance ≤ mΩ :=
    (hmeas (k, i₂, s₂)).comap_le
  have hinner_int : Integrable (fun ω ↦ ⟪U ω, V ω⟫_ℝ) μ :=
    integrable_inner_of_memLp hU_L2 hV_L2
  have hV_int : Integrable V μ := hV_L2.integrable one_le_two
  have hpull : μ[fun ω ↦ ⟪U ω, V ω⟫_ℝ | lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance] =ᵐ[μ]
      fun ω ↦ ⟪U ω, μ[V | lopaFiltration sampleVar k ⊔
        MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
      hU hinner_int hV_int
  have hind₁₂ := indep_sup_coord_lopaFiltration hind hmeas k hne
  have hdrop : μ[V | lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance] =ᵐ[μ]
      μ[V | lopaFiltration sampleVar k] :=
    hind₁₂.condExp_eq_of_le_of_stronglyMeasurable_sup le_sup_left hm₁ hm₂ hV hV_int
  have hcond_zero : μ[fun ω ↦ ⟪U ω, V ω⟫_ℝ | lopaFiltration sampleVar k ⊔
      MeasurableSpace.comap (sampleVar (k, i₁, s₁)) inferInstance] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hdrop, hV_zero] with ω hp hd hz
    simp only [Pi.zero_apply] at hz ⊢
    rw [hp, hd, hz, inner_zero_right]
  rw [← integral_condExp hm₁, integral_congr_ae hcond_zero]
  exact integral_zero (α := Ω) (G := ℝ) (μ := μ)

omit mℱ [IsProbabilityMeasure μ] in
/-- Pythagorean expectation identity for finite sums of pairwise orthogonal `L^2` random vectors. -/
theorem integral_norm_sum_sq_eq {ι E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (s : Finset ι) {X : ι → Ω → E} (hL2 : ∀ i ∈ s, MemLp (X i) 2 μ)
    (horth : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂μ = 0) :
    ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, ‖X i ω‖ ^ 2 ∂μ := by
  have hint_sq : ∀ i ∈ s, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) μ := fun i hi ↦
    (hL2 i hi).integrable_norm_pow (by norm_num)
  have hint_in : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ ⟪X i ω, X j ω⟫_ℝ) μ :=
    fun i hi j hj ↦ integrable_inner_of_memLp (hL2 i hi) (hL2 j hj)
  have hsum_in : ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ =
      ∑ i ∈ s, ∑ j ∈ s, ∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂μ := by
    calc ∫ ω, ‖∑ i ∈ s, X i ω‖ ^ 2 ∂μ
        = ∫ ω, ∑ i ∈ s, ∑ j ∈ s, ⟪X i ω, X j ω⟫_ℝ ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
            simp only [← real_inner_self_eq_norm_sq, sum_inner, inner_sum]
            exact Finset.sum_comm
      _ = ∑ i ∈ s, ∫ ω, ∑ j ∈ s, ⟪X i ω, X j ω⟫_ℝ ∂μ :=
            integral_finsetSum s fun i hi ↦
              integrable_finsetSum s fun j hj ↦ hint_in i hi j hj
      _ = ∑ i ∈ s, ∑ j ∈ s, ∫ ω, ⟪X i ω, X j ω⟫_ℝ ∂μ :=
            Finset.sum_congr rfl fun i hi ↦
              integral_finsetSum s fun j hj ↦ hint_in i hi j hj
  rw [hsum_in]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_eq_single i (fun j hj hne ↦ horth i hi j hj hne.symm) (fun hni ↦ (hni hi).elim)]
  simp only [real_inner_self_eq_norm_sq]

end ConditionalExpectationHelpers

section AdaptednessAndSquareIntegrability

variable {m n p : ℕ}
  {f g : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → ℝ}
  {W : Matrix (Fin m) (Fin m) ℝ}
  {Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ : Type u}
  [MeasurableSpace Ξ₁] [MeasurableSpace Ξ₂] [MeasurableSpace Ξ₃]
  [MeasurableSpace Sig₁] [MeasurableSpace Sig₂]
  {oracles : LoPAOracles m n p Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂}
  {Ω : Type*} {mℱ : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]
  {sampleVar : ∀ idx : ℕ × Fin m × StochSlot, Ω → SampleSpace Ξ₁ Ξ₂ Ξ₃ Sig₁ Sig₂ idx.2.2}
  {σgθ σgθθ σgxθ σfθ σfx : ℝ}

omit mℱ [IsProbabilityMeasure μ] in
/-- All five state components `(x^k, θ^k, v^k, z^k, y^k)` of `lopaSeq` are strongly measurable
with respect to `lopaFiltration sampleVar k` for every `k : ℕ`. -/
theorem lopaSeq_stronglyMeasurable
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    (∀ i, StronglyMeasurable[lopaFiltration sampleVar k]
      (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i)) ∧
    (∀ i, StronglyMeasurable[lopaFiltration sampleVar k]
      (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i)) ∧
    (∀ i, StronglyMeasurable[lopaFiltration sampleVar k]
      (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).v i)) ∧
    (∀ i, StronglyMeasurable[lopaFiltration sampleVar k]
      (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).z i)) ∧
    (∀ i, StronglyMeasurable[lopaFiltration sampleVar k]
      (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).y i)) := by
  rcases hStoch with ⟨_, _, hmeas, hgθm, hgθθm, hgxθm, hfθm, hfxm, _⟩
  let ℱ := lopaFiltration sampleVar
  induction k with
  | zero =>
    exact ⟨fun _ ↦ by simp only [lopaSeq_zero]; exact stronglyMeasurable_const,
      fun _ ↦ by simp only [lopaSeq_zero]; exact stronglyMeasurable_const,
      fun _ ↦ by simp only [lopaSeq_zero]; exact stronglyMeasurable_const,
      fun _ ↦ by simp only [lopaSeq_zero]; exact stronglyMeasurable_const,
      fun _ ↦ by simp only [lopaSeq_zero]; exact stronglyMeasurable_const⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihθ, ihv, ihz, ihy⟩
    have hle : ℱ k ≤ ℱ (k + 1) := ℱ.mono (Nat.le_succ k)
    have hx' : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i) :=
      fun i ↦ (ihx i).mono hle
    have hθ' : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i) :=
      fun i ↦ (ihθ i).mono hle
    have hv' : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).v i) :=
      fun i ↦ (ihv i).mono hle
    have hz' : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).z i) :=
      fun i ↦ (ihz i).mono hle
    have hy' : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).y i) :=
      fun i ↦ (ihy i).mono hle
    have hm_sv : ∀ i s, Measurable[ℱ (k + 1)] (sampleVar (k, i, s)) := fun i s ↦ by
      change Measurable[lopaFiltration sampleVar (k + 1)] (sampleVar (k, i, s))
      rw [lopaFiltration_eq_blockSigma hmeas (k + 1)]
      exact TauCeti.Probability.measurable_blockSigma_of_mem
        (Z := sampleVar) (S := { idx | idx.1 < k + 1 }) (i := (k, i, s)) (Nat.lt_succ_self k)
    have hd : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        lopaDirD oracles (fun idx ↦ sampleVar idx ω) k
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) := fun i ↦
      stronglyMeasurable_oracle_comp (hx' i) (hθ' i) (hm_sv i .gTheta) (hgθm i)
    have hh : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        lopaDirH oracles (fun idx ↦ sampleVar idx ω) k
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) := fun i ↦
      (stronglyMeasurable_clm_oracle_comp (hx' i) (hθ' i) (hv' i)
        (hm_sv i .gThetaTheta) (hgθθm i)).sub
        (stronglyMeasurable_oracle_comp (hx' i) (hθ' i) (hm_sv i .fTheta) (hfθm i))
    have hs : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        lopaDirS oracles (fun idx ↦ sampleVar idx ω) k
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) := fun i ↦
      (stronglyMeasurable_oracle_comp (hx' i) (hθ' i) (hm_sv i .fX) (hfxm i)).sub
        (stronglyMeasurable_clm_oracle_comp (hx' i) (hθ' i) (hv' i)
          (hm_sv i .gXTheta) (hgxθm i))
    have hwx : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        ∑ j : Fin m, W i j •
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x j) := fun i ↦ by
      convert Finset.stronglyMeasurable_sum Finset.univ
        fun j _ ↦ (hx' j).const_smul (W i j) using 1
      ext ω
      simp
    have hx_next : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1) ω).x i) := by
      intro i
      simp only [lopaSeq_succ, lopaStep_x, consensusMix_def]
      exact ((hx' i).const_smul (1 - τ)).add
        (((hwx i).sub ((hy' i).const_smul α)).const_smul τ)
    have hz_next : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1) ω).z i) := fun i ↦
      (hs i).add (((hz' i).sub (hs i)).const_smul (1 - γ))
    refine ⟨hx_next, fun i ↦ (hθ' i).sub ((hd i).const_smul β),
      fun i ↦ (hv' i).sub ((hh i).const_smul lam), hz_next, fun i ↦ ?_⟩
    cases useGT
    · exact hz_next i
    · have hwy : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦
          ∑ j : Fin m, W i j •
            (lopaSeq W oracles true α β lam γ τ sampleVar init k ω).y j) := by
        convert Finset.stronglyMeasurable_sum Finset.univ
          fun j _ ↦ (hy' j).const_smul (W i j) using 1
        ext ω
        simp
      simp only [lopaSeq_succ, lopaStep_y_true, consensusMix_def]
      exact (hwy.add (hz_next i)).sub (hz' i)

omit mℱ in
private lemma continuous_of_joint_lipschitz {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]
    {φ : E₁ → E₂ → E₃} {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖φ x θ - φ x' θ'‖ ≤ C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) :
    Continuous (fun q : E₁ × E₂ ↦ φ q.1 q.2) := by
  refine Metric.continuous_iff.2 fun q ε hε ↦ ?_
  refine ⟨ε / (2 * (C + 1)), by positivity, ?_⟩
  intro q' hq'
  have h1 : ‖q'.1 - q.1‖ ≤ dist q' q :=
    (norm_fst_le (q' - q)).trans_eq (dist_eq_norm q' q).symm
  have h2 : ‖q'.2 - q.2‖ ≤ dist q' q :=
    (norm_snd_le (q' - q)).trans_eq (dist_eq_norm q' q).symm
  have hd_nn : 0 ≤ dist q' q := dist_nonneg
  have hsq_add : ‖q'.1 - q.1‖ ^ 2 + ‖q'.2 - q.2‖ ^ 2 ≤ (2 * dist q' q) ^ 2 := by
    have hs1 : ‖q'.1 - q.1‖ ^ 2 ≤ (dist q' q) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hs2 : ‖q'.2 - q.2‖ ^ 2 ≤ (dist q' q) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h2 2
    nlinarith [sq_nonneg (dist q' q)]
  have hsqrt : Real.sqrt (‖q'.1 - q.1‖ ^ 2 + ‖q'.2 - q.2‖ ^ 2) ≤ 2 * dist q' q :=
    Real.sqrt_le_iff.2 ⟨by positivity, hsq_add⟩
  have hnorm : ‖φ q'.1 q'.2 - φ q.1 q.2‖ ≤ (C + 1) * (2 * dist q' q) := by
    have h0 := (hlip q'.1 q'.2 q.1 q.2).trans (mul_le_mul_of_nonneg_left hsqrt hC)
    have hle : C * (2 * dist q' q) ≤ (C + 1) * (2 * dist q' q) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    exact h0.trans hle
  have hlt : (C + 1) * (2 * dist q' q) < (C + 1) * (2 * (ε / (2 * (C + 1)))) :=
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left hq' (by norm_num)) (by positivity)
  have hC1 : (C + 1) * (2 * (ε / (2 * (C + 1)))) = ε := by
    field_simp [show C + 1 ≠ 0 by linarith]
  exact (dist_eq_norm _ _).trans_lt (hnorm.trans_lt (hlt.trans_eq hC1))

omit mℱ in
private lemma memLp_lipschitz_comp {E : Type*} [NormedAddCommGroup E]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : MemLp X 2 μ) (hΘ : MemLp Θ 2 μ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → E}
    {C : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖φ x θ - φ x' θ'‖ ≤ C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2)) :
    MemLp (fun ω ↦ φ (X ω) (Θ ω)) 2 μ := by
  have haesm : AEStronglyMeasurable (fun ω ↦ φ (X ω) (Θ ω)) μ :=
    (continuous_of_joint_lipschitz hC hlip).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.prodMk hΘ.aestronglyMeasurable)
  have hdom : MemLp (fun ω ↦ ‖φ 0 0‖ + C * (‖X ω‖ + ‖Θ ω‖)) 2 μ :=
    (memLp_const _).add ((hX.norm.add hΘ.norm).const_mul C)
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  have hsqrt : Real.sqrt (‖X ω - 0‖ ^ 2 + ‖Θ ω - 0‖ ^ 2) ≤ ‖X ω‖ + ‖Θ ω‖ := by
    rw [sub_zero, sub_zero]
    exact Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (X ω), norm_nonneg (Θ ω)]⟩
  have hsub := (hlip (X ω) (Θ ω) 0 0).trans (mul_le_mul_of_nonneg_left hsqrt hC)
  have htri : ‖φ (X ω) (Θ ω)‖ ≤ ‖φ 0 0‖ + ‖φ (X ω) (Θ ω) - φ 0 0‖ := by
    have := norm_add_le (φ 0 0) (φ (X ω) (Θ ω) - φ 0 0)
    simpa only [add_sub_cancel] using this
  have hrhs_nn : 0 ≤ ‖φ 0 0‖ + C * (‖X ω‖ + ‖Θ ω‖) := by positivity
  rw [Real.norm_of_nonneg hrhs_nn]
  linarith

omit mℱ in
private lemma integral_sub_const_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : Ω → E} {c : E} (hf : MemLp f 2 μ) (hmean : ∫ ω, f ω ∂μ = c) :
    ∫ ω, (f ω - c) ∂μ = 0 := by
  simp only [sub_eq_add_neg]
  rw [integral_add (hf.integrable one_le_two) (integrable_const (-c)),
    integral_const, probReal_univ, one_smul, hmean, add_neg_cancel]

private lemma memLp_vec_oracle_comp {E β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace β]
    (hmℱ : mℱ ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)}
    (hX_sm : StronglyMeasurable[mℱ] X) (hΘ_sm : StronglyMeasurable[mℱ] Θ)
    (hX_L2 : MemLp X 2 μ) (hΘ_L2 : MemLp Θ 2 μ)
    {Y : Ω → β} (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ)
    {oracle : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → E}
    {exact : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → E}
    (horacle : StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
        oracle q.1.1 q.1.2 q.2))
    {C σ : ℝ} (hC : 0 ≤ C)
    (hlip : ∀ x θ x' θ', ‖exact x θ - exact x' θ'‖ ≤
      C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2))
    (hmean : ∀ x θ, ∫ ω, oracle x θ (Y ω) ∂μ = exact x θ)
    (hvar : ∀ x θ, MemLp (fun ω ↦ oracle x θ (Y ω)) 2 μ ∧
      ∫ ω, ‖oracle x θ (Y ω) - exact x θ‖ ^ 2 ∂μ ≤ σ ^ 2) :
    MemLp (fun ω ↦ oracle (X ω) (Θ ω) (Y ω)) 2 μ := by
  have hexact : MemLp (fun ω ↦ exact (X ω) (Θ ω)) 2 μ :=
    memLp_lipschitz_comp hX_L2 hΘ_L2 hC hlip
  have hΔ : StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
        oracle q.1.1 q.1.2 q.2 - exact q.1.1 q.1.2) :=
    horacle.sub
      ((continuous_of_joint_lipschitz hC hlip).stronglyMeasurable.comp_measurable measurable_fst)
  have hnoise := (centered_oracle_memLp_and_condExp (mℱ := mℱ)
    (Δ := fun x θ y ↦ oracle x θ y - exact x θ) hmℱ hX_sm hΘ_sm hY hind hΔ
    (fun x θ ↦ integral_sub_const_eq_zero (hvar x θ).1 (hmean x θ))
    (fun x θ ↦ ⟨(hvar x θ).1.sub (memLp_const (exact x θ)), (hvar x θ).2⟩)).1
  have hadd : (fun ω ↦ (oracle (X ω) (Θ ω) (Y ω) - exact (X ω) (Θ ω)) + exact (X ω) (Θ ω)) =
      fun ω ↦ oracle (X ω) (Θ ω) (Y ω) := by
    ext ω; exact sub_add_cancel _ _
  exact hadd ▸ hnoise.add hexact

private lemma memLp_op_oracle_comp {E' E β : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] [SecondCountableTopology E']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace β]
    (hmℱ : mℱ ≤ mΩ)
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)} {V : Ω → E'}
    (hX_sm : StronglyMeasurable[mℱ] X) (hΘ_sm : StronglyMeasurable[mℱ] Θ)
    (hV_sm : StronglyMeasurable[mℱ] V) (hV_L2 : MemLp V 2 μ)
    {Y : Ω → β} (hY : Measurable Y) (hind : Indep (MeasurableSpace.comap Y inferInstance) mℱ μ)
    {oracle : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → (E' →L[ℝ] E)}
    {exact : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → (E' →L[ℝ] E)}
    (horacle : StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
        oracle q.1.1 q.1.2 q.2))
    {C σ B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hlip : ∀ x θ x' θ', ‖exact x θ - exact x' θ'‖ ≤
      C * Real.sqrt (‖x - x'‖ ^ 2 + ‖θ - θ'‖ ^ 2))
    (hbound : ∀ x θ v, ‖exact x θ v‖ ≤ B * ‖v‖)
    (hmean : ∀ x θ, ∫ ω, oracle x θ (Y ω) ∂μ = exact x θ)
    (hvar : ∀ x θ, MemLp (fun ω ↦ oracle x θ (Y ω)) 2 μ ∧
      ∫ ω, ‖oracle x θ (Y ω) - exact x θ‖ ^ 2 ∂μ ≤ σ ^ 2) :
    MemLp (fun ω ↦ oracle (X ω) (Θ ω) (Y ω) (V ω)) 2 μ := by
  have hΔ : StronglyMeasurable
      (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
        oracle q.1.1 q.1.2 q.2 - exact q.1.1 q.1.2) :=
    horacle.sub
      ((continuous_of_joint_lipschitz hC hlip).stronglyMeasurable.comp_measurable measurable_fst)
  have hop := (centered_op_oracle_memLp_and_condExp (mℱ := mℱ)
    (Δ := fun x θ y ↦ oracle x θ y - exact x θ) hmℱ hX_sm hΘ_sm hV_sm hV_L2 hY hind hΔ
    (fun x θ ↦ integral_sub_const_eq_zero (hvar x θ).1 (hmean x θ))
    (fun x θ ↦ ⟨(hvar x θ).1.sub (memLp_const (exact x θ)), (hvar x θ).2⟩)).1
  have hexact : MemLp (fun ω ↦ exact (X ω) (Θ ω) (V ω)) 2 μ := by
    have hclm : Continuous (fun q : (E' →L[ℝ] E) × E' ↦ q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have haesm : AEStronglyMeasurable (fun ω ↦ exact (X ω) (Θ ω) (V ω)) μ :=
      hclm.comp_aestronglyMeasurable
        (((continuous_of_joint_lipschitz hC hlip).comp_aestronglyMeasurable
          ((hX_sm.mono hmℱ).aestronglyMeasurable.prodMk
            (hΘ_sm.mono hmℱ).aestronglyMeasurable)).prodMk hV_L2.aestronglyMeasurable)
    refine (hV_L2.norm.const_mul B).mono haesm (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_of_nonneg (mul_nonneg hB (norm_nonneg _))] using
      hbound (X ω) (Θ ω) (V ω)
  have hadd : (fun ω ↦
      (oracle (X ω) (Θ ω) (Y ω) (V ω) - exact (X ω) (Θ ω) (V ω)) + exact (X ω) (Θ ω) (V ω)) =
      fun ω ↦ oracle (X ω) (Θ ω) (Y ω) (V ω) := by
    ext ω; exact sub_add_cancel _ _
  exact hadd ▸ hop.add hexact

omit mℱ in
/-- Every state component `(x^k, θ^k, v^k, z^k, y^k)` of `lopaSeq` belongs to `L^2(μ)` for every
iteration `k : ℕ`. -/
theorem lopaSeq_memLp {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    (∀ i, MemLp (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x i) 2 μ) ∧
    (∀ i, MemLp (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).θ i) 2 μ) ∧
    (∀ i, MemLp (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).v i) 2 μ) ∧
    (∀ i, MemLp (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).z i) 2 μ) ∧
    (∀ i, MemLp (fun ω ↦ (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).y i) 2 μ) := by
  have hadapt := lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init
  rcases hStoch with ⟨_, hind, hmeas,
    hgθm, hgθθm, hgxθm, hfθm, hfxm,
    hgθ_mean, hgθθ_mean, hgxθ_mean, hfθ_mean, hfx_mean,
    hgθ_var, hgθθ_var, hgxθ_var, hfθ_var, hfx_var⟩
  let ℱ := lopaFiltration sampleVar
  induction k with
  | zero => exact ⟨fun i ↦ memLp_const (init.x i), fun i ↦ memLp_const (init.θ i),
      fun i ↦ memLp_const (init.v i), fun i ↦ memLp_const (init.z i),
      fun i ↦ memLp_const (init.y i)⟩
  | succ k ih =>
    rcases ih with ⟨ihx, ihθ, ihv, ihz, ihy⟩
    rcases hadapt k with ⟨smx, smθ, smv, _, _⟩
    have hd : ∀ i, MemLp (fun ω ↦
        lopaDirD oracles (fun idx ↦ sampleVar idx ω) k
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) 2 μ := fun i ↦
      memLp_vec_oracle_comp (ℱ.le k) (smx i) (smθ i) (ihx i) (ihθ i)
        (hmeas (k, i, .gTheta)) (indep_coord_lopaFiltration hind hmeas k i .gTheta) (hgθm i)
        hIn.1.2.1.le (hIn.2.2.2.1 i) (hgθ_mean k i) (hgθ_var k i)
    have hh : ∀ i, MemLp (fun ω ↦
        lopaDirH oracles (fun idx ↦ sampleVar idx ω) k
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) 2 μ := fun i ↦
      (memLp_op_oracle_comp (ℱ.le k) (smx i) (smθ i) (smv i) (ihv i)
        (hmeas (k, i, .gThetaTheta)) (indep_coord_lopaFiltration hind hmeas k i .gThetaTheta)
        (hgθθm i) hIn.1.2.2.2.1.le hIn.1.2.1.le (hIn.2.2.2.2.2.1 i)
        (fun x θ v ↦ norm_innerHessThetaTheta_apply_le hIn i x θ v)
        (hgθθ_mean k i) (hgθθ_var k i)).sub
      (memLp_vec_oracle_comp (ℱ.le k) (smx i) (smθ i) (ihx i) (ihθ i)
        (hmeas (k, i, .fTheta)) (indep_coord_lopaFiltration hind hmeas k i .fTheta) (hfθm i)
        hOut.1.2.1.le (hOut.2.2.2.1 i) (hfθ_mean k i) (hfθ_var k i))
    have hs : ∀ i, MemLp (fun ω ↦
        lopaDirS oracles (fun idx ↦ sampleVar idx ω) k
          (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω) i) 2 μ := fun i ↦
      (memLp_vec_oracle_comp (ℱ.le k) (smx i) (smθ i) (ihx i) (ihθ i)
        (hmeas (k, i, .fX)) (indep_coord_lopaFiltration hind hmeas k i .fX) (hfxm i)
        hOut.1.1.le (hOut.2.2.1 i) (hfx_mean k i) (hfx_var k i)).sub
      (memLp_op_oracle_comp (ℱ.le k) (smx i) (smθ i) (smv i) (ihv i)
        (hmeas (k, i, .gXTheta)) (indep_coord_lopaFiltration hind hmeas k i .gXTheta)
        (hgxθm i) hIn.1.2.2.1.le hIn.1.2.2.2.2.le (hIn.2.2.2.2.1 i)
        (fun x θ v ↦ (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hIn.2.2.2.2.2.2 i x θ) (norm_nonneg v)))
        (hgxθ_mean k i) (hgxθ_var k i))
    have hx_next : ∀ i, MemLp (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1) ω).x i) 2 μ := by
      intro i
      simp only [lopaSeq_succ, lopaStep_x, consensusMix_def]
      exact ((ihx i).const_smul (1 - τ)).add
        (((memLp_finsetSum Finset.univ fun j _ ↦ (ihx j).const_smul (W i j)).sub
          ((ihy i).const_smul α)).const_smul τ)
    have hz_next : ∀ i, MemLp (fun ω ↦
        (lopaSeq W oracles useGT α β lam γ τ sampleVar init (k + 1) ω).z i) 2 μ := fun i ↦
      (hs i).add (((ihz i).sub (hs i)).const_smul (1 - γ))
    refine ⟨hx_next, fun i ↦ (ihθ i).sub ((hd i).const_smul β),
      fun i ↦ (ihv i).sub ((hh i).const_smul lam), hz_next, fun i ↦ ?_⟩
    cases useGT
    · exact hz_next i
    · simp only [lopaSeq_succ, lopaStep_y_true, consensusMix_def]
      exact ((memLp_finsetSum Finset.univ fun j _ ↦ (ihy j).const_smul (W i j)).add
        (hz_next i)).sub (ihz i)

omit mℱ in
/-- Node-averaged outer iterate `\bar x^k` belongs to `L^2(μ)` for every `k : ℕ`. -/
theorem nodeAvg_xSeq_memLp {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    MemLp (fun ω ↦ nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x) 2 μ := by
  have hx := (lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k).1
  simp only [nodeAvg_def]
  exact (memLp_finsetSum Finset.univ fun i _ ↦ hx i).const_smul (m : ℝ)⁻¹

omit mℱ in
/-- Global outer objective value `Φ(\bar x^k)` is `μ`-integrable for every `k : ℕ`. -/
theorem integrable_globalObjective_nodeAvg_xSeq (hm : 0 < m)
    {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    Integrable (fun ω ↦ globalObjective f g
      (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)) μ := by
  have hxbar := nodeAvg_xSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  have hsmooth := hasLipschitzGrad_globalObjective hm hOut hIn
  let LΦ := LPhi Lfx Lfθ Cfθ Lgxθ Lgθθ Cgxθ μg
  have hLΦ : 0 ≤ LΦ := hsmooth.nonneg
  have haesm : AEStronglyMeasurable (fun ω ↦
      globalObjective f g
        (nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x)) μ :=
    hsmooth.continuous.comp_aestronglyMeasurable hxbar.aestronglyMeasurable
  let c₀ := |globalObjective f g 0| + (1 / 2 : ℝ) * ‖globalHypergrad (f := f) hIn 0‖ ^ 2
  let c₂ := (1 / 2 : ℝ) + 3 * LΦ / 2
  have hint_sq : Integrable (fun ω ↦
      ‖nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x‖ ^ 2) μ :=
    hxbar.integrable_norm_pow (by norm_num)
  have hdom : Integrable (fun ω ↦
      c₀ + c₂ * ‖nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x‖ ^ 2) μ :=
    (integrable_const c₀).add (hint_sq.const_mul c₂)
  refine hdom.mono haesm (ae_of_all _ fun ω ↦ ?_)
  set z := nodeAvg (lopaSeq W oracles useGT α β lam γ τ sampleVar init k ω).x
  have hup := globalObjective_descent hm hOut hIn 0 z
  have hlow := globalObjective_descent hm hOut hIn z 0
  simp only [sub_zero, zero_sub] at hup hlow
  have hgrad : ‖globalHypergrad (f := f) hIn z - globalHypergrad (f := f) hIn 0‖ ≤
      LΦ * ‖z‖ := by
    simpa [sub_zero] using globalHypergrad_lipschitz hm hOut hIn z 0
  have hgrad_norm : ‖globalHypergrad (f := f) hIn z‖ ≤
      ‖globalHypergrad (f := f) hIn 0‖ + LΦ * ‖z‖ := by
    have h1 := norm_add_le (globalHypergrad (f := f) hIn 0)
      (globalHypergrad (f := f) hIn z - globalHypergrad (f := f) hIn 0)
    rw [add_sub_cancel] at h1
    linarith
  have hin1 : ⟪globalHypergrad (f := f) hIn 0, z⟫_ℝ ≤
      ‖globalHypergrad (f := f) hIn 0‖ * ‖z‖ := real_inner_le_norm _ _
  have hin2 : ⟪globalHypergrad (f := f) hIn z, -z⟫_ℝ ≤
      ‖globalHypergrad (f := f) hIn z‖ * ‖z‖ := by
    simpa [norm_neg] using real_inner_le_norm (globalHypergrad (f := f) hIn z) (-z)
  have hyoung : ‖globalHypergrad (f := f) hIn 0‖ * ‖z‖ ≤
      (1 / 2 : ℝ) * ‖globalHypergrad (f := f) hIn 0‖ ^ 2 + (1 / 2 : ℝ) * ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg (‖globalHypergrad (f := f) hIn 0‖ - ‖z‖)]
  have habs0 : -|globalObjective f g 0| ≤ globalObjective f g 0 ∧
      globalObjective f g 0 ≤ |globalObjective f g 0| :=
    ⟨neg_abs_le (globalObjective f g 0), le_abs_self (globalObjective f g 0)⟩
  have hnorm_neg : ‖-z‖ ^ 2 = ‖z‖ ^ 2 := by rw [norm_neg]
  rw [hnorm_neg] at hlow
  have hupper_z : globalObjective f g z ≤ c₀ + c₂ * ‖z‖ ^ 2 := by
    have hL0 : 0 ≤ LΦ * ‖z‖ ^ 2 := mul_nonneg hLΦ (sq_nonneg _)
    dsimp only [c₀, c₂]
    linarith
  have hlower_z : -(c₀ + c₂ * ‖z‖ ^ 2) ≤ globalObjective f g z := by
    have hmul : ‖globalHypergrad (f := f) hIn z‖ * ‖z‖ ≤
        (‖globalHypergrad (f := f) hIn 0‖ + LΦ * ‖z‖) * ‖z‖ :=
      mul_le_mul_of_nonneg_right hgrad_norm (norm_nonneg z)
    have hexp : (‖globalHypergrad (f := f) hIn 0‖ + LΦ * ‖z‖) * ‖z‖ =
        ‖globalHypergrad (f := f) hIn 0‖ * ‖z‖ + LΦ * ‖z‖ ^ 2 := by ring
    dsimp only [c₀, c₂]
    linarith
  have hbound_nn : 0 ≤ c₀ + c₂ * ‖z‖ ^ 2 := by positivity
  rw [Real.norm_of_nonneg hbound_nn]
  exact abs_le.2 ⟨hlower_z, hupper_z⟩

omit mΩ μ [IsProbabilityMeasure μ] in
private lemma stronglyMeasurable_sup_coord
    {E β : Type*} [NormedAddCommGroup E] [MeasurableSpace β]
    {X : Ω → EuclideanSpace ℝ (Fin n)} {Θ : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : StronglyMeasurable[mℱ] X) (hΘ : StronglyMeasurable[mℱ] Θ)
    (Y : Ω → β)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → β → E)
    (hφ : StronglyMeasurable (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × β ↦
      φ q.1.1 q.1.2 q.2)) :
    StronglyMeasurable[mℱ ⊔ MeasurableSpace.comap Y inferInstance]
      (fun ω ↦ φ (X ω) (Θ ω) (Y ω)) := by
  have hX' : Measurable[mℱ ⊔ MeasurableSpace.comap Y inferInstance] X :=
    hX.measurable.mono le_sup_left le_rfl
  have hΘ' : Measurable[mℱ ⊔ MeasurableSpace.comap Y inferInstance] Θ :=
    hΘ.measurable.mono le_sup_left le_rfl
  have hY' : Measurable[mℱ ⊔ MeasurableSpace.comap Y inferInstance] Y :=
    measurable_iff_comap_le.mpr le_sup_right
  exact hφ.comp_measurable ((hX'.prodMk hΘ').prodMk hY')

omit mℱ in
/-- Step-`k` inner-gradient estimator `d^k` has conditional expectation `∇_θ G(x^k, θ^k)` and
independent per-node conditional variance bounded by `σgθ^2`. -/
theorem lopaDirD_condExp_and_variance {μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    (∀ i, MemLp (fun ω ↦
      lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        innerGradTheta g i ((st ω).x i) ((st ω).θ i)) 2 μ) ∧
    (∀ i, μ[fun ω ↦
      lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        innerGradTheta g i ((st ω).x i) ((st ω).θ i) | lopaFiltration sampleVar k] =ᵐ[μ] 0) ∧
    (∀ i, ∫ ω, ‖lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
      innerGradTheta g i ((st ω).x i) ((st ω).θ i)‖ ^ 2 ∂μ ≤ σgθ ^ 2) ∧
    (∫ ω, ∑ i : Fin m, ‖lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
      innerGradTheta g i ((st ω).x i) ((st ω).θ i)‖ ^ 2 ∂μ ≤ (m : ℝ) * σgθ ^ 2) := by
  intro st
  have hadapt := lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k
  rcases hadapt with ⟨smx, smθ, _⟩
  rcases hStoch with ⟨_, hind, hmeas, hgθm, _, _, _, _,
    hgθ_mean, _, _, _, _, hgθ_var, _⟩
  let ℱ := lopaFiltration sampleVar
  have hnode : ∀ i, MemLp (fun ω ↦
      lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        innerGradTheta g i ((st ω).x i) ((st ω).θ i)) 2 μ ∧
      ∫ ω, ‖lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        innerGradTheta g i ((st ω).x i) ((st ω).θ i)‖ ^ 2 ∂μ ≤ σgθ ^ 2 ∧
      μ[fun ω ↦
        lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
          innerGradTheta g i ((st ω).x i) ((st ω).θ i) | ℱ k] =ᵐ[μ] 0 := by
    intro i
    have hΔ : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × Ξ₁ ↦
          oracles.gThetaHat i q.1.1 q.1.2 q.2 - innerGradTheta g i q.1.1 q.1.2) :=
      (hgθm i).sub ((continuous_of_joint_lipschitz hIn.1.2.1.le
        (hIn.2.2.2.1 i)).stronglyMeasurable.comp_measurable measurable_fst)
    exact centered_oracle_memLp_and_condExp (mℱ := ℱ k)
      (Δ := fun x θ y ↦ oracles.gThetaHat i x θ y - innerGradTheta g i x θ)
      (ℱ.le k) (smx i) (smθ i)
      (hmeas (k, i, .gTheta)) (indep_coord_lopaFiltration hind hmeas k i .gTheta) hΔ
      (fun x θ ↦ integral_sub_const_eq_zero (hgθ_var k i x θ).1 (hgθ_mean k i x θ))
      (fun x θ ↦ ⟨(hgθ_var k i x θ).1.sub (memLp_const (innerGradTheta g i x θ)),
        (hgθ_var k i x θ).2⟩)
  refine ⟨fun i ↦ (hnode i).1, fun i ↦ (hnode i).2.2, fun i ↦ (hnode i).2.1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hnode i).1.integrable_norm_pow (by norm_num)]
  calc ∑ i : Fin m, ∫ ω, ‖lopaDirD oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        innerGradTheta g i ((st ω).x i) ((st ω).θ i)‖ ^ 2 ∂μ
      ≤ ∑ _i : Fin m, σgθ ^ 2 := Finset.sum_le_sum fun i _ ↦ (hnode i).2.1
    _ = (m : ℝ) * σgθ ^ 2 := by simp

omit mℱ in
/-- Step-`k` Hv direction `h^k` has conditional expectation
`∇_{θθ}^2 G(x^k, θ^k) v^k - ∇_θ F(x^k, θ^k)` and second-moment noise bounded by
`m * σfθ^2 + σgθθ^2 * ∑ i, E[‖v_i^k‖^2]`. -/
theorem lopaDirH_condExp_and_variance {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    let hDet := fun (s : LoPAState m n p) i ↦
      innerHessThetaTheta g i (s.x i) (s.θ i) (s.v i) - outerGradTheta f i (s.x i) (s.θ i)
    (∀ i, MemLp (fun ω ↦
      lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i) 2 μ) ∧
    (∀ i, μ[fun ω ↦
      lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i |
        lopaFiltration sampleVar k] =ᵐ[μ] 0) ∧
    (∫ ω, ∑ i : Fin m, ‖lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        hDet (st ω) i‖ ^ 2 ∂μ ≤
      (m : ℝ) * σfθ ^ 2 + σgθθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) := by
  intro st hDet
  have hadapt := lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k
  have hmem := lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  rcases hadapt with ⟨smx, smθ, smv, _⟩
  rcases hmem with ⟨_, _, ihv, _⟩
  rcases hStoch with ⟨_, hind, hmeas, _, hgθθm, _, hfθm, _,
    _, hgθθ_mean, _, hfθ_mean, _, _, hgθθ_var, _, hfθ_var, _⟩
  let ℱ := lopaFiltration sampleVar
  have hnode : ∀ i,
      MemLp (fun ω ↦
        lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i) 2 μ ∧
      μ[fun ω ↦
        lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i | ℱ k] =ᵐ[μ] 0 ∧
      ∫ ω, ‖lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i‖ ^ 2 ∂μ ≤
        σfθ ^ 2 + σgθθ ^ 2 * ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
    intro i
    let A := fun ω ↦ (oracles.gThetaThetaHat i ((st ω).x i) ((st ω).θ i)
      (sampleVar (k, i, .gThetaTheta) ω) -
      innerHessThetaTheta g i ((st ω).x i) ((st ω).θ i)) ((st ω).v i)
    let B := fun ω ↦ -(oracles.fThetaHat i ((st ω).x i) ((st ω).θ i)
      (sampleVar (k, i, .fTheta) ω) - outerGradTheta f i ((st ω).x i) ((st ω).θ i))
    have hΔA : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × Ξ₂ ↦
          oracles.gThetaThetaHat i q.1.1 q.1.2 q.2 - innerHessThetaTheta g i q.1.1 q.1.2) :=
      (hgθθm i).sub ((continuous_of_joint_lipschitz hIn.1.2.2.2.1.le
        (hIn.2.2.2.2.2.1 i)).stronglyMeasurable.comp_measurable measurable_fst)
    have hΔB : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × Sig₁ ↦
          -(oracles.fThetaHat i q.1.1 q.1.2 q.2 - outerGradTheta f i q.1.1 q.1.2)) :=
      ((hfθm i).sub ((continuous_of_joint_lipschitz hOut.1.2.1.le
        (hOut.2.2.2.1 i)).stronglyMeasurable.comp_measurable measurable_fst)).neg
    have hA := centered_op_oracle_memLp_and_condExp (mℱ := ℱ k)
      (Δ := fun x θ y ↦ oracles.gThetaThetaHat i x θ y - innerHessThetaTheta g i x θ)
      (ℱ.le k) (smx i) (smθ i) (smv i) (ihv i)
      (hmeas (k, i, .gThetaTheta)) (indep_coord_lopaFiltration hind hmeas k i .gThetaTheta) hΔA
      (fun x θ ↦ integral_sub_const_eq_zero (hgθθ_var k i x θ).1 (hgθθ_mean k i x θ))
      (fun x θ ↦ ⟨(hgθθ_var k i x θ).1.sub (memLp_const (innerHessThetaTheta g i x θ)),
        (hgθθ_var k i x θ).2⟩)
    have hB := centered_oracle_memLp_and_condExp (mℱ := ℱ k)
      (Δ := fun x θ y ↦ -(oracles.fThetaHat i x θ y - outerGradTheta f i x θ))
      (ℱ.le k) (smx i) (smθ i)
      (hmeas (k, i, .fTheta)) (indep_coord_lopaFiltration hind hmeas k i .fTheta) hΔB
      (fun x θ ↦ by
        rw [integral_neg, integral_sub_const_eq_zero (hfθ_var k i x θ).1 (hfθ_mean k i x θ),
          neg_zero])
      (fun x θ ↦ ⟨((hfθ_var k i x θ).1.sub (memLp_const (outerGradTheta f i x θ))).neg, by
        simp_rw [norm_neg]; exact (hfθ_var k i x θ).2⟩)
    have heq : (fun ω ↦
        lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i) =
        fun ω ↦ A ω + B ω := by
      ext ω
      simp only [lopaDirH_def, hDet, A, B, sub_apply]
      abel_nf
    have hmemAB : MemLp (fun ω ↦ A ω + B ω) 2 μ := hA.1.add hB.1
    have hcondAB : μ[fun ω ↦ A ω + B ω | ℱ k] =ᵐ[μ] 0 := by
      have hca := condExp_add (hA.1.integrable one_le_two) (hB.1.integrable one_le_two) (ℱ k)
      filter_upwards [hca, hA.2.2, hB.2.2] with ω hadd ha hb
      change μ[A + B | ℱ k] ω = 0
      have h1 : (μ[A | ℱ k] + μ[B | ℱ k]) ω = μ[A | ℱ k] ω + μ[B | ℱ k] ω := rfl
      rw [hadd, h1, show μ[A | ℱ k] ω = 0 from ha, show μ[B | ℱ k] ω = 0 from hb, add_zero]
    have hclm : Continuous (fun q :
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) ×
          EuclideanSpace ℝ (Fin p) ↦ q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have hsmA : StronglyMeasurable[ℱ k ⊔
        MeasurableSpace.comap (sampleVar (k, i, .gThetaTheta)) inferInstance] A :=
      hclm.comp_stronglyMeasurable
        ((stronglyMeasurable_sup_coord (smx i) (smθ i) (sampleVar (k, i, .gThetaTheta))
          (fun x θ y ↦ oracles.gThetaThetaHat i x θ y - innerHessThetaTheta g i x θ)
          hΔA).prodMk ((smv i).mono le_sup_left))
    have hsmB : StronglyMeasurable[ℱ k ⊔
        MeasurableSpace.comap (sampleVar (k, i, .fTheta)) inferInstance] B :=
      stronglyMeasurable_sup_coord (smx i) (smθ i) (sampleVar (k, i, .fTheta))
        (fun x θ y ↦ -(oracles.fThetaHat i x θ y - outerGradTheta f i x θ)) hΔB
    have horth : ∫ ω, ⟪A ω, B ω⟫_ℝ ∂μ = 0 :=
      integral_inner_eq_zero_of_disjoint_slot hind hmeas k
        (fun h ↦ by cases congrArg Prod.snd h) hsmA hsmB hA.1 hB.1 hB.2.2
    have hsq_eq : ∫ ω, ‖A ω + B ω‖ ^ 2 ∂μ = ∫ ω, ‖A ω‖ ^ 2 ∂μ + ∫ ω, ‖B ω‖ ^ 2 ∂μ := by
      have h1 := integral_congr_ae (μ := μ) (ae_of_all _ fun ω ↦ norm_add_sq_real (A ω) (B ω))
      have hint1 : Integrable (fun ω ↦ ‖A ω‖ ^ 2) μ := hA.1.integrable_norm_pow (by norm_num)
      have hint2 : Integrable (fun ω ↦ 2 * ⟪A ω, B ω⟫_ℝ) μ :=
        (integrable_inner_of_memLp hA.1 hB.1).const_mul 2
      have hint12 : Integrable (fun ω ↦ ‖A ω‖ ^ 2 + 2 * ⟪A ω, B ω⟫_ℝ) μ := hint1.add hint2
      have hint3 : Integrable (fun ω ↦ ‖B ω‖ ^ 2) μ := hB.1.integrable_norm_pow (by norm_num)
      rw [h1, integral_add hint12 hint3, integral_add hint1 hint2,
        integral_const_mul, horth, mul_zero, add_zero]
    have heq_pt : ∀ ω, lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - hDet (st ω) i =
        A ω + B ω := congrFun heq
    rw [heq]
    refine ⟨hmemAB, hcondAB, ?_⟩
    simp_rw [heq_pt]
    rw [hsq_eq]
    have hB_le : ∫ ω, ‖B ω‖ ^ 2 ∂μ ≤ σfθ ^ 2 := by
      simpa [B, norm_neg] using hB.2.1
    linarith [hA.2.1]
  refine ⟨fun i ↦ (hnode i).1, fun i ↦ (hnode i).2.1, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hnode i).1.integrable_norm_pow (by norm_num)]
  calc ∑ i : Fin m, ∫ ω, ‖lopaDirH oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        hDet (st ω) i‖ ^ 2 ∂μ
      ≤ ∑ i : Fin m, (σfθ ^ 2 + σgθθ ^ 2 * ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) :=
          Finset.sum_le_sum fun i _ ↦ (hnode i).2.2
    _ = (m : ℝ) * σfθ ^ 2 + σgθθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum]

omit mℱ in
/-- Step-`k` hypergradient surrogate `s^k` has conditional expectation `lopaExpS f g st`, per-node
and sum-over-nodes variance `≤ m * σfx^2 + σgxθ^2 * ∑ i, E[‖v_i^k‖^2]`, and node-averaged
variance `≤ σfx^2 / m + (σgxθ^2 / m^2) * ∑ i, E[‖v_i^k‖^2]`. -/
theorem lopaDirS_condExp_and_variance {Lfx Lfθ Cfθ μg Lgθ Lgxθ Lgθθ Cgxθ : ℝ}
    (hOut : AssOutlevel f g Lfx Lfθ Cfθ) (hIn : AssInnerlevel g μg Lgθ Lgxθ Lgθθ Cgxθ)
    (hStoch : AssStochastic f g oracles μ sampleVar σgθ σgθθ σgxθ σfθ σfx)
    (useGT : Bool) (α β lam γ τ : ℝ) (init : LoPAState m n p) (k : ℕ) :
    let st := lopaSeq W oracles useGT α β lam γ τ sampleVar init k
    (∀ i, MemLp (fun ω ↦
      lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        lopaExpS f g (st ω) i) 2 μ) ∧
    (∀ i, μ[fun ω ↦
      lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        lopaExpS f g (st ω) i | lopaFiltration sampleVar k] =ᵐ[μ] 0) ∧
    (μ[fun ω ↦
      nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
        nodeAvg (lopaExpS f g (st ω)) | lopaFiltration sampleVar k] =ᵐ[μ] 0) ∧
    (∫ ω, ∑ i : Fin m, ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        lopaExpS f g (st ω) i‖ ^ 2 ∂μ ≤
      (m : ℝ) * σfx ^ 2 + σgxθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) ∧
    (∫ ω, ‖nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * σfx ^ 2 +
        ((m : ℝ) ^ 2)⁻¹ * σgxθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) := by
  intro st
  have hadapt := lopaSeq_stronglyMeasurable (W := W) hStoch useGT α β lam γ τ init k
  have hmem := lopaSeq_memLp (W := W) hOut hIn hStoch useGT α β lam γ τ init k
  rcases hadapt with ⟨smx, smθ, smv, _⟩
  rcases hmem with ⟨_, _, ihv, _⟩
  rcases hStoch with ⟨_, hind, hmeas, _, _, hgxθm, _, hfxm,
    _, _, hgxθ_mean, _, hfx_mean, _, _, hgxθ_var, _, hfx_var⟩
  let ℱ := lopaFiltration sampleVar
  let A : Fin m → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦
    oracles.fXHat i ((st ω).x i) ((st ω).θ i) (sampleVar (k, i, .fX) ω) -
      outerGradX f i ((st ω).x i) ((st ω).θ i)
  let B : Fin m → Ω → EuclideanSpace ℝ (Fin n) := fun i ω ↦
    -((oracles.gXThetaHat i ((st ω).x i) ((st ω).θ i) (sampleVar (k, i, .gXTheta) ω) -
      innerHessXTheta g i ((st ω).x i) ((st ω).θ i)) ((st ω).v i))
  have hA : ∀ i, MemLp (A i) 2 μ ∧ ∫ ω, ‖A i ω‖ ^ 2 ∂μ ≤ σfx ^ 2 ∧
      μ[A i | ℱ k] =ᵐ[μ] 0 ∧
      StronglyMeasurable[ℱ k ⊔
        MeasurableSpace.comap (sampleVar (k, i, .fX)) inferInstance] (A i) := by
    intro i
    have hΔA : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × Sig₂ ↦
          oracles.fXHat i q.1.1 q.1.2 q.2 - outerGradX f i q.1.1 q.1.2) :=
      (hfxm i).sub ((continuous_of_joint_lipschitz hOut.1.1.le
        (hOut.2.2.1 i)).stronglyMeasurable.comp_measurable measurable_fst)
    have hc := centered_oracle_memLp_and_condExp (mℱ := ℱ k)
      (Δ := fun x θ y ↦ oracles.fXHat i x θ y - outerGradX f i x θ)
      (ℱ.le k) (smx i) (smθ i)
      (hmeas (k, i, .fX)) (indep_coord_lopaFiltration hind hmeas k i .fX) hΔA
      (fun x θ ↦ integral_sub_const_eq_zero (hfx_var k i x θ).1 (hfx_mean k i x θ))
      (fun x θ ↦ ⟨(hfx_var k i x θ).1.sub (memLp_const (outerGradX f i x θ)),
        (hfx_var k i x θ).2⟩)
    exact ⟨hc.1, hc.2.1, hc.2.2,
      stronglyMeasurable_sup_coord (smx i) (smθ i) (sampleVar (k, i, .fX))
        (fun x θ y ↦ oracles.fXHat i x θ y - outerGradX f i x θ) hΔA⟩
  have hB : ∀ i, MemLp (B i) 2 μ ∧ ∫ ω, ‖B i ω‖ ^ 2 ∂μ ≤ σgxθ ^ 2 * ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ ∧
      μ[B i | ℱ k] =ᵐ[μ] 0 ∧
      StronglyMeasurable[ℱ k ⊔
        MeasurableSpace.comap (sampleVar (k, i, .gXTheta)) inferInstance] (B i) := by
    intro i
    have hΔB : StronglyMeasurable
        (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) × Ξ₃ ↦
          oracles.gXThetaHat i q.1.1 q.1.2 q.2 - innerHessXTheta g i q.1.1 q.1.2) :=
      (hgxθm i).sub ((continuous_of_joint_lipschitz hIn.1.2.2.1.le
        (hIn.2.2.2.2.1 i)).stronglyMeasurable.comp_measurable measurable_fst)
    have hc := centered_op_oracle_memLp_and_condExp (mℱ := ℱ k)
      (Δ := fun x θ y ↦ oracles.gXThetaHat i x θ y - innerHessXTheta g i x θ)
      (ℱ.le k) (smx i) (smθ i) (smv i) (ihv i)
      (hmeas (k, i, .gXTheta)) (indep_coord_lopaFiltration hind hmeas k i .gXTheta) hΔB
      (fun x θ ↦ integral_sub_const_eq_zero (hgxθ_var k i x θ).1 (hgxθ_mean k i x θ))
      (fun x θ ↦ ⟨(hgxθ_var k i x θ).1.sub (memLp_const (innerHessXTheta g i x θ)),
        (hgxθ_var k i x θ).2⟩)
    have hclm : Continuous (fun q :
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
          EuclideanSpace ℝ (Fin p) ↦ q.1 q.2) :=
      continuous_fst.clm_apply continuous_snd
    have hsm : StronglyMeasurable[ℱ k ⊔
        MeasurableSpace.comap (sampleVar (k, i, .gXTheta)) inferInstance] (B i) :=
      (hclm.comp_stronglyMeasurable
        ((stronglyMeasurable_sup_coord (smx i) (smθ i) (sampleVar (k, i, .gXTheta))
          (fun x θ y ↦ oracles.gXThetaHat i x θ y - innerHessXTheta g i x θ)
          hΔB).prodMk ((smv i).mono le_sup_left))).neg
    have hcond_neg : μ[B i | ℱ k] =ᵐ[μ] 0 := by
      have hneg := condExp_neg (μ := μ)
        (fun ω ↦ (oracles.gXThetaHat i ((st ω).x i) ((st ω).θ i)
          (sampleVar (k, i, .gXTheta) ω) -
          innerHessXTheta g i ((st ω).x i) ((st ω).θ i)) ((st ω).v i)) (ℱ k)
      filter_upwards [hneg, hc.2.2] with ω h1 h2
      change μ[-(fun ω ↦ (oracles.gXThetaHat i ((st ω).x i) ((st ω).θ i)
        (sampleVar (k, i, .gXTheta) ω) -
        innerHessXTheta g i ((st ω).x i) ((st ω).θ i)) ((st ω).v i)) | ℱ k] ω = 0
      dsimp only [st] at h1 ⊢
      rw [h1, Pi.neg_apply, h2, Pi.zero_apply, neg_zero]
    have hB_var : ∫ ω, ‖B i ω‖ ^ 2 ∂μ ≤ σgxθ ^ 2 * ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
      simpa only [B, norm_neg] using hc.2.1
    exact ⟨hc.1.neg, hB_var, hcond_neg, hsm⟩
  have heq : ∀ i ω,
      lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i =
        A i ω + B i ω := fun i ω ↦ by
    simp only [lopaDirS_def, lopaExpS_def, A, B, sub_apply]
    abel_nf
  have hmemS : ∀ i, MemLp (fun ω ↦
      lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i) 2 μ := by
    intro i
    have heq_fn : (fun ω ↦
        lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i) =
        A i + B i := funext (heq i)
    rw [heq_fn]
    exact (hA i).1.add (hB i).1
  have hcondS : ∀ i, μ[fun ω ↦
      lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i |
        ℱ k] =ᵐ[μ] 0 := by
    intro i
    simp only [heq i]
    have hca := condExp_add ((hA i).1.integrable one_le_two) ((hB i).1.integrable one_le_two) (ℱ k)
    filter_upwards [hca, (hA i).2.2.1, (hB i).2.2.1] with ω hadd ha hb
    change μ[A i + B i | ℱ k] ω = 0
    have h1 : (μ[A i | ℱ k] + μ[B i | ℱ k]) ω = μ[A i | ℱ k] ω + μ[B i | ℱ k] ω := rfl
    rw [hadd, h1, show μ[A i | ℱ k] ω = 0 from ha, show μ[B i | ℱ k] ω = 0 from hb, add_zero]
  have hcondAvg : μ[fun ω ↦
      nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
        nodeAvg (lopaExpS f g (st ω)) | ℱ k] =ᵐ[μ] 0 := by
    have havg_eq : (fun ω ↦
        nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
          nodeAvg (lopaExpS f g (st ω))) =
        (m : ℝ)⁻¹ • ∑ i : Fin m, (fun ω ↦
          lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i) := by
      ext ω
      simp [nodeAvg_def, Finset.sum_apply, mul_sub]
    rw [havg_eq]
    have hsum_ce := condExp_finsetSum (s := Finset.univ)
      (fun i _ ↦ (hmemS i).integrable one_le_two) (ℱ k)
    have hsmul_ce := condExp_smul (μ := μ) (m : ℝ)⁻¹ (∑ i : Fin m, fun ω ↦
      lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i) (ℱ k)
    filter_upwards [hsmul_ce, hsum_ce, Filter.eventually_all.mpr hcondS] with ω hsm hsum hall
    dsimp only [ℱ] at hsm hsum ⊢
    rw [hsm, Pi.smul_apply, hsum]
    simp only [Finset.sum_apply, Pi.zero_apply] at hall ⊢
    rw [Finset.sum_eq_zero fun i _ ↦ hall i, smul_zero]
  have hhorth_cross : ∀ i j : Fin m, ∫ ω, ⟪A i ω, B j ω⟫_ℝ ∂μ = 0 := fun i j ↦
    integral_inner_eq_zero_of_disjoint_slot hind hmeas k
      (fun h ↦ by cases congrArg Prod.snd h)
      (hA i).2.2.2 (hB j).2.2.2 (hA i).1 (hB j).1 (hB j).2.2.1
  have hnode_sq : ∀ i : Fin m,
      ∫ ω, ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        lopaExpS f g (st ω) i‖ ^ 2 ∂μ =
      ∫ ω, ‖A i ω‖ ^ 2 ∂μ + ∫ ω, ‖B i ω‖ ^ 2 ∂μ := by
    intro i
    simp only [heq i]
    have hint1 : Integrable (fun ω ↦ ‖A i ω‖ ^ 2) μ := (hA i).1.integrable_norm_pow (by norm_num)
    have hint2 : Integrable (fun ω ↦ 2 * ⟪A i ω, B i ω⟫_ℝ) μ :=
      (integrable_inner_of_memLp (hA i).1 (hB i).1).const_mul 2
    have hint12 : Integrable (fun ω ↦ ‖A i ω‖ ^ 2 + 2 * ⟪A i ω, B i ω⟫_ℝ) μ := hint1.add hint2
    have hint3 : Integrable (fun ω ↦ ‖B i ω‖ ^ 2) μ := (hB i).1.integrable_norm_pow (by norm_num)
    rw [integral_congr_ae (ae_of_all _ fun ω ↦ norm_add_sq_real (A i ω) (B i ω)),
      integral_add hint12 hint3, integral_add hint1 hint2,
      integral_const_mul, hhorth_cross i i, mul_zero, add_zero]
  have hsum_bound :
      ∫ ω, ∑ i : Fin m, ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
        lopaExpS f g (st ω) i‖ ^ 2 ∂μ ≤
      (m : ℝ) * σfx ^ 2 + σgxθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
    rw [integral_finsetSum Finset.univ fun i _ ↦ (hmemS i).integrable_norm_pow (by norm_num)]
    calc ∑ i : Fin m, ∫ ω, ‖lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
          lopaExpS f g (st ω) i‖ ^ 2 ∂μ
        = ∑ i : Fin m, (∫ ω, ‖A i ω‖ ^ 2 ∂μ + ∫ ω, ‖B i ω‖ ^ 2 ∂μ) :=
            Finset.sum_congr rfl fun i _ ↦ hnode_sq i
      _ ≤ ∑ i : Fin m, (σfx ^ 2 + σgxθ ^ 2 * ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add (hA i).2.1 (hB i).2.1
      _ = (m : ℝ) * σfx ^ 2 + σgxθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum]
  have horth_nodes : ∀ i ∈ (Finset.univ : Finset (Fin m)),
      ∀ j ∈ (Finset.univ : Finset (Fin m)), i ≠ j →
      ∫ ω, ⟪lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i - lopaExpS f g (st ω) i,
        lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) j - lopaExpS f g (st ω) j⟫_ℝ ∂μ =
        0 := by
    intro i _ j _ hij
    simp only [heq]
    have hAA : ∫ ω, ⟪A i ω, A j ω⟫_ℝ ∂μ = 0 :=
      integral_inner_eq_zero_of_disjoint_slot hind hmeas k
        (fun h ↦ hij (congrArg Prod.fst h))
        (hA i).2.2.2 (hA j).2.2.2 (hA i).1 (hA j).1 (hA j).2.2.1
    have hBA : ∫ ω, ⟪B i ω, A j ω⟫_ℝ ∂μ = 0 :=
      integral_inner_eq_zero_of_disjoint_slot hind hmeas k
        (fun h ↦ hij (congrArg Prod.fst h))
        (hB i).2.2.2 (hA j).2.2.2 (hB i).1 (hA j).1 (hA j).2.2.1
    have hBB : ∫ ω, ⟪B i ω, B j ω⟫_ℝ ∂μ = 0 :=
      integral_inner_eq_zero_of_disjoint_slot hind hmeas k
        (fun h ↦ hij (congrArg Prod.fst h))
        (hB i).2.2.2 (hB j).2.2.2 (hB i).1 (hB j).1 (hB j).2.2.1
    have hiAA := integrable_inner_of_memLp (hA i).1 (hA j).1
    have hiAB := integrable_inner_of_memLp (hA i).1 (hB j).1
    have hiBA := integrable_inner_of_memLp (hB i).1 (hA j).1
    have hiBB := integrable_inner_of_memLp (hB i).1 (hB j).1
    have hiAAAB : Integrable (fun ω ↦ ⟪A i ω, A j ω⟫_ℝ + ⟪A i ω, B j ω⟫_ℝ) μ := hiAA.add hiAB
    have hiBABB : Integrable (fun ω ↦ ⟪B i ω, A j ω⟫_ℝ + ⟪B i ω, B j ω⟫_ℝ) μ := hiBA.add hiBB
    calc ∫ ω, ⟪A i ω + B i ω, A j ω + B j ω⟫_ℝ ∂μ
        = ∫ ω, ((⟪A i ω, A j ω⟫_ℝ + ⟪A i ω, B j ω⟫_ℝ) +
            (⟪B i ω, A j ω⟫_ℝ + ⟪B i ω, B j ω⟫_ℝ)) ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
              simp only [inner_add_left, inner_add_right]
              ring
      _ = (∫ ω, ⟪A i ω, A j ω⟫_ℝ ∂μ + ∫ ω, ⟪A i ω, B j ω⟫_ℝ ∂μ) +
            (∫ ω, ⟪B i ω, A j ω⟫_ℝ ∂μ + ∫ ω, ⟪B i ω, B j ω⟫_ℝ ∂μ) := by
              rw [integral_add hiAAAB hiBABB,
                integral_add hiAA hiAB, integral_add hiBA hiBB]
      _ = 0 := by rw [hAA, hhorth_cross i j, hBA, hBB]; norm_num
  have havg_bound :
      ∫ ω, ‖nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
        nodeAvg (lopaExpS f g (st ω))‖ ^ 2 ∂μ ≤
      (m : ℝ)⁻¹ * σfx ^ 2 +
        ((m : ℝ) ^ 2)⁻¹ * σgxθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [nodeAvg_def]
    · have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      have hpt : (fun ω ↦ ‖nodeAvg (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω)) -
          nodeAvg (lopaExpS f g (st ω))‖ ^ 2) =
          fun ω ↦ ((m : ℝ) ^ 2)⁻¹ * ‖∑ i : Fin m,
            (lopaDirS oracles (fun idx ↦ sampleVar idx ω) k (st ω) i -
              lopaExpS f g (st ω) i)‖ ^ 2 := by
        ext ω
        rw [← nodeAvg_sub, nodeAvg_def, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg m)), mul_pow, inv_pow]
      rw [hpt, integral_const_mul,
        integral_norm_sum_sq_eq Finset.univ (fun i _ ↦ hmemS i) horth_nodes,
        ← integral_finsetSum Finset.univ fun i _ ↦ (hmemS i).integrable_norm_pow (by norm_num)]
      have hmul := mul_le_mul_of_nonneg_left hsum_bound (by positivity : 0 ≤ ((m : ℝ) ^ 2)⁻¹)
      have hid : ((m : ℝ) ^ 2)⁻¹ *
          ((m : ℝ) * σfx ^ 2 + σgxθ ^ 2 * ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ) =
          (m : ℝ)⁻¹ * σfx ^ 2 + ((m : ℝ) ^ 2)⁻¹ * σgxθ ^ 2 *
            ∑ i : Fin m, ∫ ω, ‖(st ω).v i‖ ^ 2 ∂μ := by
        field_simp [hm0]
      exact hmul.trans_eq hid
  exact ⟨hmemS, hcondS, hcondAvg, hsum_bound, havg_bound⟩

end AdaptednessAndSquareIntegrability

/-- Orthogonal Pythagorean identity `E[‖X + Y‖^2] = E[‖X‖^2] + E[‖Y‖^2]` for an `ℱ k`-measurable
`L^2` vector `X` and an `L^2` noise vector `Y` with `E[Y | ℱ k] = 0`. -/
theorem integral_norm_add_sq_of_condExp_zero {Ω E : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ℱ : Filtration ℕ mΩ} {k : ℕ} {X Y : Ω → E}
    (hX_meas : StronglyMeasurable[ℱ k] X) (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hY_zero : μ[Y | ℱ k] =ᵐ[μ] 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ = ∫ ω, ‖X ω‖ ^ 2 ∂μ + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have hce := ProbabilityTheory.condExp_norm_add_sq_ae_eq_of_condExp_zero
    (ℱ := ℱ) (μ := μ) hX_meas hX_L2 hY_L2 hY_zero (Z := X + Y) Filter.EventuallyEq.rfl
  have hintX : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hX_L2.integrable_norm_pow (by norm_num)
  have h1 := integral_congr_ae hce
  rw [integral_condExp (ℱ.le k)] at h1
  simp only [Pi.add_apply] at h1
  rw [integral_add hintX integrable_condExp, integral_condExp (ℱ.le k)] at h1
  exact h1

end Papers.arxiv_2312_14690
