module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristo Sariev, Mladen Savov,
   "Characterization of exchangeable measure-valued Pólya urn sequences", arXiv:2305.10083v4,
   https://arxiv.org/abs/2305.10083, DOI: https://doi.org/10.1214/24-EJP1132. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Exchangeability.ProductKernel
public import Papers.arxiv_2305_10083.PolyaStickBreaking

import Mathlib.Analysis.Normed.Group.Tannery
import Papers.arxiv_2305_10083.KDS
import TauCeti.MeasureTheory.Measure.Measurability
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Exchangeability.ConditionallyIID.Construct
import TauCeti.Probability.Exchangeability.ConditionallyIID.Moments
import TauCeti.Probability.Exchangeability.ConditionallyIID.PathDisintegration
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Proper-RCD Stick-Breaking Directing Law and Total-Variation Predictive Limits

This module completes the Pólya sequence characterization (`R = Kernel.id`) and proves the general
proper regular conditional distribution stick-breaking law and almost-sure total-variation
predictive convergence in Sariev and Savov (`arXiv:2305.10083v4`) for measure-valued Pólya urn
sequences, building on `PolyaStickBreaking`.

## Main declarations

- `Papers.arxiv_2305_10083.IsMVPS.exchangeable_polya`,
  `Papers.arxiv_2305_10083.IsMVPS.isDirichletProcess_directing_polya`,
  `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_sethuramanMeasure_polya`,
  `Papers.arxiv_2305_10083.IsMVPS.identDistrib_directing_sethuramanMeasure_polya`,
  `Papers.arxiv_2305_10083.IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel_polya`:
  Blackwell–MacQueen Pólya sequence exchangeability, Dirichlet-process and Sethuraman directing
  laws, and almost-sure total-variation predictive convergence.
- `Papers.arxiv_2305_10083.IsMVPS.hasLaw_directing_kernelStickBreakingMeasure`,
  `Papers.arxiv_2305_10083.IsMVPS.identDistrib_directing_kernelStickBreakingMeasure`,
  `Papers.arxiv_2305_10083.IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel`:
  kernel stick-breaking directing-measure law and almost-sure total-variation predictive
  convergence for balanced MVPSs driven by an almost-everywhere proper regular conditional
  distribution.

## Source correspondence

- Section 2.2, Example 2.2 (lines 178–193) and Section 3.1, Theorem 3.9 (lines 249–255) in
  `manuscript_submit_arxiv.tex` (`arXiv:2305.10083v4`).

## Formalization Notes

None.
-/

public section

noncomputable section

open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2305_10083

/-! ### 1. Pólya Sequence Exchangeability (`R = Kernel.id`) -/

section PolyaSequence

variable {Ω 𝕏 : Type*} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

/-- The identity replacement kernel $R_x = \delta_x$ (`Kernel.id`) is a regular conditional
distribution of any probability measure $\nu$ given the full $\sigma$-algebra $\mathcal{X}$. -/
theorem isRegularCondDist_id (ν : Measure 𝕏) [IsProbabilityMeasure ν] :
    ProbabilityTheory.IsRegularCondDist m𝕏 id Kernel.id ν := by
  rw [ProbabilityTheory.isRegularCondDist_iff]
  refine ⟨inferInstance, fun B hB ↦ ?_⟩
  change (fun ω ↦ (Kernel.id ω).real B) =ᵐ[ν] ν[B.indicator (fun _ ↦ (1 : ℝ)) | m𝕏]
  rw [condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_const.indicator hB)
    ((integrable_const (1 : ℝ)).indicator hB)]
  refine Eventually.of_forall fun x ↦ ?_
  dsimp only; rw [Kernel.id_apply, measureReal_def, Measure.dirac_apply' _ hB]
  by_cases hx : x ∈ B <;> simp [hx]

/-- **Blackwell–MacQueen Pólya sequence exchangeability**: every
$\mathrm{MVPS}(\theta, \nu, \mathrm{Kernel.id})$ on a standard Borel space is exchangeable. -/
theorem IsMVPS.exchangeable_polya [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} (h : IsMVPS P X θ ν Kernel.id) :
    TauCeti.Probability.Exchangeable P X := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have : SigmaFinite (ν.trim (le_rfl : m𝕏 ≤ m𝕏)) := by rw [trim_eq_self]; infer_instance
  exact h.exchangeable_of_isBalanced_of_isRegularCondDist
    (isBalancedKernel_iff.mpr ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp [Kernel.id_apply]⟩)
    le_rfl (isRegularCondDist_id ν)
    (Eventually.of_forall fun _ ↦ by rw [normalizeKernel_eq_self])

end PolyaSequence

/-! ### 2. General Proper Regular Conditional Distribution Stick-Breaking & TV Limit -/

section GeneralStickBreakingLimit

variable {Ω 𝕏 : Type*} {𝒢 : MeasurableSpace 𝕏} [MeasurableSpace Ω] [m𝕏 : MeasurableSpace 𝕏]

private lemma ae_kernel_eq_of_proper [StandardBorelSpace 𝕏] (h𝒢 : 𝒢 ≤ m𝕏) {ν : Measure 𝕏}
    {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏} [IsMarkovKernel κ]
    (hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = Measure.dirac x A) :
    ∀ᵐ x ∂ν, ∀ᵐ y ∂(κ x), κ y = κ x := by
  let 𝒜 := generateSetAlgebra (countableGeneratingSet 𝕏)
  have : Countable 𝒜 :=
    (countable_generateSetAlgebra countable_countableGeneratingSet).to_subtype
  have hpi : IsPiSystem 𝒜 := fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2
  have h𝒜_meas (A : 𝒜) : MeasurableSet A.1 := by
    rw [← generateFrom_countableGeneratingSet (α := 𝕏), ← generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  filter_upwards [hprop] with x hx
  have hrat (A : 𝒜) (q : ℚ) :
      ∀ᵐ y ∂(κ x), ((κ y).real A.1 < (q : ℝ) ↔ (κ x).real A.1 < (q : ℝ)) := by
    let E : Set 𝕏 := {y | (κ y).real A.1 < (q : ℝ)}
    have hE : MeasurableSet[𝒢] E := (ENNReal.measurable_toReal.comp
      (@Kernel.measurable_coe 𝕏 𝕏 𝒢 m𝕏 κ A.1 (h𝒜_meas A))) measurableSet_Iio
    by_cases hxE : x ∈ E
    · have h0 : κ x Eᶜ = 0 := by
        rw [hx Eᶜ hE.compl, Measure.dirac_apply' x (h𝒢 _ hE.compl)]; simp [hxE]
      exact (ae_iff.mpr (show κ x {y | ¬ y ∈ E} = 0 from h0)).mono fun _ hy ↦
        ⟨fun _ ↦ hxE, fun _ ↦ hy⟩
    · have h0 : κ x E = 0 := by
        rw [hx E hE, Measure.dirac_apply' x (h𝒢 _ hE)]; simp [hxE]
      exact (ae_iff.mpr (show κ x {y | ¬ y ∉ E} = 0 by simpa [compl_compl] using h0)).mono
        fun _ (hy : _ ∉ E) ↦ ⟨fun h ↦ (hy h).elim, fun h ↦ (hxE h).elim⟩
  filter_upwards [ae_all_iff.mpr fun A : 𝒜 ↦ ae_all_iff.mpr fun q : ℚ ↦ hrat A q] with y hy
  have : IsProbabilityMeasure (κ x) := @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ ‹_› x
  have : IsProbabilityMeasure (κ y) := @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ ‹_› y
  have hgen : m𝕏 = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  refine ext_of_generate_finite 𝒜 hgen hpi (fun B hB ↦ ?_) (by simp)
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
    ← measureReal_def, ← measureReal_def]
  exact le_antisymm
    (le_of_not_gt fun hlt ↦ let ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      lt_irrefl (q : ℝ) (h2.trans ((hy ⟨B, hB⟩ q).mpr h1)))
    (le_of_not_gt fun hlt ↦ let ⟨q, h1, h2⟩ := exists_rat_btwn hlt
      lt_irrefl (q : ℝ) (h2.trans ((hy ⟨B, hB⟩ q).mp h1)))

private lemma integral_prod_real_eq_of_fiber_eq
    {T : Type*} [MeasurableSpace T] {π : Measure T} [IsProbabilityMeasure π]
    {Q₁ Q₀ : T → ProbabilityMeasure 𝕏} (hQ₁m : Measurable Q₁) (hQ₀m : Measurable Q₀)
    {m : ℕ} {f₁ f₀ : Fin m → 𝕏 → ℝ≥0∞}
    (hf₁m : ∀ r, Measurable (f₁ r)) (hf₀m : ∀ r, Measurable (f₀ r))
    (hf₁_lt : ∀ r y, f₁ r y < ∞) (hf₀_lt : ∀ r z, f₀ r z < ∞)
    (hfib : ∀ᵐ p ∂π, ∀ r, ∫⁻ y, f₁ r y ∂(Q₁ p : Measure 𝕏) =
      ∫⁻ z, f₀ r z ∂(Q₀ p : Measure 𝕏)) :
    ∫ ω₁, (∏ r : Fin m, (f₁ r (ω₁.2 r.1)).toReal) ∂(TauCeti.Probability.iidMixtureLaw π Q₁) =
      ∫ ω₀, (∏ r : Fin m, (f₀ r (ω₀.2 r.1)).toReal) ∂(TauCeti.Probability.iidMixtureLaw π Q₀) := by
  let P₁ := TauCeti.Probability.iidMixtureLaw π Q₁
  let P₀ := TauCeti.Probability.iidMixtureLaw π Q₀
  have : IsProbabilityMeasure P₁ := TauCeti.Probability.isProbabilityMeasure_iidMixtureLaw hQ₁m
  have : IsProbabilityMeasure P₀ := TauCeti.Probability.isProbabilityMeasure_iidMixtureLaw hQ₀m
  have hto {Q : T → ProbabilityMeasure 𝕏} (hQm : Measurable Q) {f : Fin m → 𝕏 → ℝ≥0∞}
      (hfm : ∀ r, Measurable (f r)) (hflt : ∀ r y, f r y < ∞) :
      (∫⁻ ω, (∏ r : Fin m, f r (ω.2 r.1)) ∂(TauCeti.Probability.iidMixtureLaw π Q)).toReal =
        ∫ ω, (∏ r : Fin m, (f r (ω.2 r.1)).toReal) ∂(TauCeti.Probability.iidMixtureLaw π Q) := by
    have hm : Measurable fun ω : T × (ℕ → 𝕏) ↦ ∏ r : Fin m, f r (ω.2 r.1) :=
      Finset.measurable_prod Finset.univ fun r _ ↦
        (hfm r).comp ((measurable_pi_apply r.1).comp measurable_snd)
    rw [← integral_toReal hm.aemeasurable
      (Eventually.of_forall fun _ ↦ ENNReal.prod_lt_top fun r _ ↦ hflt r _)]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by dsimp only; rw [ENNReal.toReal_prod])
  have hm1 : Measurable fun p : T ↦ ∏ r : Fin m, ∫⁻ y, f₁ r y ∂(Q₁ p : Measure 𝕏) :=
    Finset.measurable_prod Finset.univ fun r _ ↦ (hf₁m r).lintegral_kernel
      (κ := ⟨fun p ↦ (Q₁ p : Measure 𝕏), measurable_subtype_coe.comp hQ₁m⟩)
  have hm0 : Measurable fun p : T ↦ ∏ r : Fin m, ∫⁻ z, f₀ r z ∂(Q₀ p : Measure 𝕏) :=
    Finset.measurable_prod Finset.univ fun r _ ↦ (hf₀m r).lintegral_kernel
      (κ := ⟨fun p ↦ (Q₀ p : Measure 𝕏), measurable_subtype_coe.comp hQ₀m⟩)
  rw [← hto hQ₁m hf₁m hf₁_lt, ← hto hQ₀m hf₀m hf₀_lt]; congr 1
  rw [lintegral_prod_of_conditionallyIIDWith
      (TauCeti.Probability.conditionallyIIDWith_iidMixtureLaw (π := π) hQ₁m) hf₁m,
    lintegral_prod_of_conditionallyIIDWith
      (TauCeti.Probability.conditionallyIIDWith_iidMixtureLaw (π := π) hQ₀m) hf₀m,
    ← lintegral_map hm1 measurable_fst, TauCeti.Probability.iidMixtureLaw_map_fst hQ₁m,
    ← lintegral_map hm0 measurable_fst, TauCeti.Probability.iidMixtureLaw_map_fst hQ₀m]
  exact lintegral_congr_ae (hfib.mono fun _ hp ↦ Finset.prod_congr rfl fun r _ ↦ hp r)

private lemma polya_predictive_prod_identity [StandardBorelSpace 𝕏] {Ω₀ : Type*}
    [MeasurableSpace Ω₀] {P₀ : Measure Ω₀} {X₀ : ℕ → Ω₀ → 𝕏} {α : ℝ} {ν : Measure 𝕏}
    (hMVPS₀ : IsMVPS P₀ X₀ α ν Kernel.id) {n : ℕ} (hn : 1 ≤ n)
    {gA : Fin n → 𝕏 → ℝ} (hgA_m : ∀ r, Measurable (gA r))
    (hgA_01 : ∀ r z, 0 ≤ gA r z ∧ gA r z ≤ 1)
    {hB_fn : 𝕏 → ℝ} (hhB_m : Measurable hB_fn) (hhB_01 : ∀ z, 0 ≤ hB_fn z ∧ hB_fn z ≤ 1) :
    ∫ ω₀, (∏ r : Fin n, gA r (X₀ r.1 ω₀)) * hB_fn (X₀ n ω₀) ∂P₀ =
      (α * (∫ z, hB_fn z ∂ν) * (∫ ω₀, (∏ r : Fin n, gA r (X₀ r.1 ω₀)) ∂P₀) +
        ∑ r : Fin n, ∫ ω₀, (∏ r' : Fin n, gA r' (X₀ r'.1 ω₀)) * hB_fn (X₀ r.1 ω₀) ∂P₀) /
          (α + n) := by
  have _ := hn
  have : IsProbabilityMeasure P₀ := hMVPS₀.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := hMVPS₀.isProbabilityMeasure_base
  have hα : 0 < α := hMVPS₀.theta_pos
  have : IsMarkovKernel (mvpsPredictiveKernel α ν Kernel.id n) :=
    (isReplacementKernel_of_isMarkovKernel Kernel.id).isMarkovKernel_mvpsPredictiveKernel hα ν n
  have hp_01 (xs : Fin n → 𝕏) : 0 ≤ ∏ r : Fin n, gA r (xs r) ∧ ∏ r : Fin n, gA r (xs r) ≤ 1 :=
    ⟨Finset.prod_nonneg fun r _ ↦ (hgA_01 r _).1,
      Finset.prod_le_one₀ (fun r _ ↦ (hgA_01 r _).1) fun r _ ↦ (hgA_01 r _).2⟩
  let Φ : (Fin n → 𝕏) × 𝕏 → ℝ := fun q ↦ (∏ r : Fin n, gA r (q.1 r)) * hB_fn q.2
  have hΦ_m : Measurable Φ :=
    ((Finset.measurable_prod Finset.univ fun r _ ↦
      (hgA_m r).comp (measurable_pi_apply r)).comp measurable_fst).mul (hhB_m.comp measurable_snd)
  have hΦ_int : Integrable Φ (P₀.map (prefixTuple X₀ n) ⊗ₘ
      mvpsPredictiveKernel α ν Kernel.id n) :=
    Integrable.of_mem_Icc 0 1 hΦ_m.aemeasurable (Eventually.of_forall fun ⟨xs, y⟩ ↦
      ⟨mul_nonneg (hp_01 xs).1 (hhB_01 y).1,
        (mul_le_of_le_one_right (hp_01 xs).1 (hhB_01 y).2).trans (hp_01 xs).2⟩)
  have hcomp := (integral_map
    ((hMVPS₀.measurable_prefixTuple n).prodMk (hMVPS₀.measurable_coord n)).aemeasurable
    (by rw [(hMVPS₀.hasCondDistrib n).map_eq]; exact hΦ_int.aestronglyMeasurable)).symm
  rw [(hMVPS₀.hasCondDistrib n).map_eq, Measure.integral_compProd hΦ_int] at hcomp
  have hinner (xs : Fin n → 𝕏) : ∫ y, Φ (xs, y) ∂(mvpsPredictiveKernel α ν Kernel.id n xs) =
      (∏ r : Fin n, gA r (xs r)) *
        ((α * (∫ z, hB_fn z ∂ν) + ∑ r : Fin n, hB_fn (xs r)) / (α + n)) := by
    dsimp only [Φ]; rw [integral_const_mul]; congr 1
    have hμ_eq : mvpsPredictiveKernel α ν Kernel.id n xs = ENNReal.ofReal ((α + n)⁻¹) •
        (ENNReal.ofReal α • ν + ∑ r : Fin n, Measure.dirac (xs r)) := by
      ext D _; rw [mvpsPredictiveKernel_apply_measure,
        show mvpsUrnMeasure α ν Kernel.id xs Set.univ = ENNReal.ofReal (α + n) by
          simp [mvpsUrnMeasure_apply, Kernel.id_apply,
            ENNReal.ofReal_add hα.le (Nat.cast_nonneg n)],
        ENNReal.ofReal_inv_of_pos (by positivity)]
      simp [mvpsUrnMeasure_apply, Kernel.id_apply, mul_add]
    have hh_int (μ : Measure 𝕏) [IsProbabilityMeasure μ] : Integrable hB_fn μ :=
      Integrable.of_mem_Icc 0 1 hhB_m.aemeasurable (Eventually.of_forall hhB_01)
    rw [hμ_eq, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr (by positivity)),
      smul_eq_mul, integral_add_measure ((hh_int ν).smul_measure ENNReal.ofReal_lt_top.ne)
        (integrable_finsetSum_measure.mpr fun _ _ ↦ hh_int _),
      integral_smul_measure, ENNReal.toReal_ofReal hα.le, smul_eq_mul,
      integral_finsetSum_measure fun _ _ ↦ hh_int _,
      Finset.sum_congr rfl fun r _ ↦ integral_dirac _ (xs r), div_eq_inv_mul]
  simp_rw [hinner] at hcomp
  let ψ (a : Fin n → 𝕏) : ℝ :=
    (∏ r : Fin n, gA r (a r)) * ((α * (∫ z, hB_fn z ∂ν) + ∑ r : Fin n, hB_fn (a r)) / (α + n))
  have hψ_m : Measurable ψ :=
    (Finset.measurable_prod Finset.univ fun r _ ↦ (hgA_m r).comp (measurable_pi_apply r)).fun_mul
      ((measurable_const.add (Finset.measurable_sum Finset.univ fun r _ ↦
        hhB_m.comp (measurable_pi_apply r))).div_const _)
  have hΦ_eq : ∫ ω₀, (∏ r : Fin n, gA r (X₀ r.1 ω₀)) * hB_fn (X₀ n ω₀) ∂P₀ =
      ∫ ω₀, Φ (prefixTuple X₀ n ω₀, X₀ n ω₀) ∂P₀ :=
    integral_congr_ae (Eventually.of_forall fun ω₀ ↦ by simp [Φ, prefixTuple_apply])
  rw [hΦ_eq, hcomp, integral_map (μ := P₀) (hMVPS₀.measurable_prefixTuple n).aemeasurable
    (f := ψ) hψ_m.aestronglyMeasurable]
  dsimp only [ψ]; simp_rw [prefixTuple_apply, mul_div_assoc', mul_add, Finset.mul_sum]
  have hint_gA : Integrable (fun ω₀ ↦ ∏ r : Fin n, gA r (X₀ r.1 ω₀)) P₀ :=
    Integrable.of_mem_Icc 0 1 (Finset.measurable_prod Finset.univ fun r _ ↦
      (hgA_m r).comp (hMVPS₀.measurable_coord r.1)).aemeasurable
      (Eventually.of_forall fun ω₀ ↦ hp_01 (fun r ↦ X₀ r.1 ω₀))
  have hint_gAh (r : Fin n) :
      Integrable (fun ω₀ ↦ (∏ r' : Fin n, gA r' (X₀ r'.1 ω₀)) * hB_fn (X₀ r.1 ω₀)) P₀ :=
    Integrable.of_mem_Icc 0 1 ((Finset.measurable_prod Finset.univ fun r' _ ↦
      (hgA_m r').comp (hMVPS₀.measurable_coord r'.1)).fun_mul
      (hhB_m.comp (hMVPS₀.measurable_coord r.1))).aemeasurable (Eventually.of_forall fun ω₀ ↦
      ⟨mul_nonneg (hp_01 (fun r ↦ X₀ r.1 ω₀)).1 (hhB_01 _).1,
        (mul_le_of_le_one_right (hp_01 (fun r ↦ X₀ r.1 ω₀)).1 (hhB_01 _).2).trans
          (hp_01 (fun r ↦ X₀ r.1 ω₀)).2⟩)
  rw [MeasureTheory.integral_div,
    integral_add (hint_gA.mul_const _) (integrable_finsetSum _ fun r _ ↦ hint_gAh r),
    integral_mul_const, mul_comm _ (α * ∫ z, hB_fn z ∂ν),
    integral_finsetSum _ fun r _ ↦ hint_gAh r]

private lemma tendsto_tsum_abs_sub_zero {w : ℕ → ℕ → ℝ} {v : ℕ → ℝ}
    (hw_nn : ∀ n j, 0 ≤ w n j) (hv_nn : ∀ j, 0 ≤ v j)
    (hw_sum : ∀ n, Summable (w n)) (hv_sum : HasSum v 1)
    (htend_sum : Tendsto (fun n ↦ ∑' j, w n j) atTop (nhds 1))
    (htend_pt : ∀ j, Tendsto (fun n ↦ w n j) atTop (nhds (v j))) :
    Tendsto (fun n ↦ ∑' j, |w n j - v j|) atTop (nhds 0) := by
  have hpos_tend : Tendsto (fun n ↦ ∑' j, max (v j - w n j) 0) atTop (nhds (∑' _ : ℕ, (0 : ℝ))) :=
    tendsto_tsum_of_dominated_convergence hv_sum.summable
      (fun j ↦ by
        simpa using ((tendsto_const_nhds (x := v j)).sub (htend_pt j)).max
          (tendsto_const_nhds (x := (0 : ℝ))))
      (Eventually.of_forall fun n j ↦ by
        rw [Real.norm_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hw_nn n j)) (hv_nn j))
  simp only [tsum_zero] at hpos_tend
  have hid (n : ℕ) : (∑' j, |w n j - v j|) =
      ((∑' j, w n j) - 1) + 2 * ∑' j, max (v j - w n j) 0 := by
    have hmax_sum : Summable (fun j ↦ max (v j - w n j) 0) :=
      hv_sum.summable.of_nonneg_of_le (fun _ ↦ le_max_right _ _)
        fun j ↦ max_le (sub_le_self _ (hw_nn n j)) (hv_nn j)
    rw [show (fun j ↦ |w n j - v j|) = fun j ↦ (w n j - v j) + 2 * max (v j - w n j) 0 by
        ext j; rcases le_total (w n j) (v j) with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), max_eq_left (sub_nonneg.mpr hle)]; ring
        · rw [abs_of_nonneg (sub_nonneg.mpr hle), max_eq_right (sub_nonpos.mpr hle)]; ring,
      ((hw_sum n).sub hv_sum.summable).tsum_add (hmax_sum.mul_left 2),
      (hw_sum n).tsum_sub hv_sum.summable, hv_sum.tsum_eq, tsum_mul_left]
  simp_rw [hid]
  simpa using (htend_sum.sub (tendsto_const_nhds (x := (1 : ℝ)))).add (hpos_tend.const_mul 2)

private lemma ae_infinitePi_tendsto_tvSupDist_of_stickBreaking [StandardBorelSpace 𝕏]
    {θ m : ℝ} (hθ : 0 < θ) (hm_pos : 0 < m) {ν : Measure 𝕏} [IsProbabilityMeasure ν]
    {R K : Kernel 𝕏 𝕏} (hR : IsReplacementKernel R) [IsMarkovKernel K]
    {G₁ : Set 𝕏} (hG₁m : MeasurableSet G₁)
    (hG₁ : ∀ x ∈ G₁, normalizeKernel R x = K x ∧ (R x).real Set.univ = m)
    {v : ℕ → ℝ} (hv : ∀ j, v j ∈ Icc (0 : ℝ) 1)
    (hsum : HasSum (ProbabilityTheory.sethuramanWeight v) 1) {z : ℕ → 𝕏}
    (hz_G₁ : ∀ j, K (z j) G₁ᶜ = 0) (hz_eq : ∀ j, ∀ᵐ y ∂(K (z j)), K y = K (z j)) :
    ∀ᵐ xs ∂(Measure.infinitePi fun _ : ℕ ↦ kernelStickBreakingMeasure K v z),
      Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (fun i : Fin n ↦ xs i.1))
        (kernelStickBreakingMeasure K v z)) atTop (nhds 0) := by
  classical
  let Q := kernelStickBreakingMeasure K v z
  have : IsProbabilityMeasure Q := isProbabilityMeasure_kernelStickBreakingMeasure K hv hsum z
  let 𝒜 := generateSetAlgebra (countableGeneratingSet 𝕏)
  have : Countable 𝒜 :=
    (countable_generateSetAlgebra countable_countableGeneratingSet).to_subtype
  have hpi : IsPiSystem 𝒜 := fun _ h1 _ h2 _ ↦ isSetAlgebra_generateSetAlgebra.inter_mem h1 h2
  have h𝒜_meas (A : 𝒜) : MeasurableSet A.1 := by
    rw [← generateFrom_countableGeneratingSet (α := 𝕏), ← generateFrom_generateSetAlgebra_eq]
    exact MeasurableSpace.measurableSet_generateFrom A.2
  have hgen : m𝕏 = MeasurableSpace.generateFrom 𝒜 := by
    rw [generateFrom_generateSetAlgebra_eq, generateFrom_countableGeneratingSet]
  have hmeas_eq (μ : Measure 𝕏) [IsProbabilityMeasure μ] : MeasurableSet {y : 𝕏 | K y = μ} := by
    rw [show {y : 𝕏 | K y = μ} = ⋂ A : 𝒜, {y : 𝕏 | K y A.1 = μ A.1} by
      ext y; simp only [mem_ofPred_eq, mem_iInter]
      refine ⟨fun hy A ↦ hy ▸ rfl, fun hA ↦ ?_⟩
      have : IsProbabilityMeasure (K y) := IsMarkovKernel.isProbabilityMeasure y
      exact ext_of_generate_finite 𝒜 hgen hpi (fun B hB ↦ hA ⟨B, hB⟩) (by simp)]
    exact MeasurableSet.iInter fun A ↦ measurableSet_eq_fun (K.measurable_coe (h𝒜_meas A))
      measurable_const
  let isRep (j : ℕ) : Prop := ∀ i < j, K (z i) ≠ K (z j)
  let S (j : ℕ) : Set 𝕏 := if isRep j then {y : 𝕏 | K y = K (z j)} else ∅
  have hSm (j : ℕ) : MeasurableSet (S j) := by
    dsimp only [S]; split_ifs
    · have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z j); exact hmeas_eq (K (z j))
    · exact MeasurableSet.empty
  have hS_disj : Pairwise (Disjoint on S) := fun j₁ j₂ hj ↦ by
    change Disjoint (S j₁) (S j₂); rw [Set.disjoint_left]; intro y hy1 hy2
    dsimp only [S] at hy1 hy2; split_ifs at hy1 with h1
    · split_ifs at hy2 with h2
      · rcases lt_or_gt_of_ne hj with hlt | hgt
        · exact h2 j₁ hlt (hy1.symm.trans hy2)
        · exact h1 j₂ hgt (hy2.symm.trans hy1)
      · cases hy2
    · cases hy1
  let U : Set 𝕏 := ⋃ j, S j
  have hUm : MeasurableSet U := MeasurableSet.iUnion hSm
  have hmem_U (y : 𝕏) : y ∈ U ↔ ∃ l : ℕ, K y = K (z l) := by
    simp only [U, mem_iUnion]; refine ⟨fun ⟨j, hj⟩ ↦ ?_, fun hex ↦ ?_⟩
    · dsimp only [S] at hj; split_ifs at hj; · exact ⟨j, hj⟩
      · cases hj
    · let j := Nat.find hex
      have hj_eq : K y = K (z j) := Nat.find_spec hex
      have hj_rep : isRep j := fun i hi heq ↦ Nat.find_min hex hi (hj_eq.trans heq.symm)
      exact ⟨j, by simp [S, hj_rep, hj_eq]⟩
  have hQ_U_compl : Q Uᶜ = 0 := by
    rw [kernelStickBreakingMeasure_apply K v z hUm.compl, tsum_eq_zero_iff]; intro l
    have hsub : Uᶜ ⊆ {y : 𝕏 | K y ≠ K (z l)} := fun y hy hEq ↦ hy ((hmem_U y).mpr ⟨l, hEq⟩)
    rw [measure_mono_null hsub (ae_iff.mp (hz_eq l)), mul_zero]
  have hQ_G₁_compl : Q G₁ᶜ = 0 := by
    rw [kernelStickBreakingMeasure_apply K v z hG₁m.compl, tsum_eq_zero_iff]; intro l
    rw [hz_G₁ l, mul_zero]
  let W' (j : ℕ) : ℝ := Q.real (S j)
  have hW'_nn (j : ℕ) : 0 ≤ W' j := measureReal_nonneg
  have hW'_sum : HasSum W' 1 := by
    have htsum_ne : (∑' j, Q (S j)) ≠ ∞ := by
      rw [← measure_iUnion hS_disj hSm]; exact measure_ne_top Q U
    rw [show (1 : ℝ) = Q.real U by
        rw [measureReal_def, (prob_compl_eq_zero_iff hUm).mp hQ_U_compl, ENNReal.toReal_one],
      measureReal_def, measure_iUnion hS_disj hSm,
      ENNReal.tsum_toReal_eq fun j ↦ measure_ne_top Q (S j)]
    exact (ENNReal.summable_toReal htsum_ne).hasSum
  have hQ_real_W' (B : Set 𝕏) (hB : MeasurableSet B) :
      Q.real B = ∑' j, W' j * (K (z j)).real B := by
    have h1 : ∫⁻ y, K y B ∂Q = Q B := by
      simp only [Q, kernelStickBreakingMeasure_def, lintegral_sum_measure, lintegral_smul_measure,
        smul_eq_mul, Measure.sum_apply _ hB, smul_apply]
      refine tsum_congr fun l ↦ congrArg _ ?_
      have hae_B : (fun y ↦ K y B) =ᵐ[K (z l)] fun _ ↦ K (z l) B :=
        (hz_eq l).mono fun _ hy ↦ by dsimp only; rw [hy]
      have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z l)
      rw [lintegral_congr_ae hae_B, lintegral_const, measure_univ, mul_one]
    have h2 : ∫⁻ y, K y B ∂Q = ∑' j, Q (S j) * K (z j) B := by
      conv_lhs => rw [← Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hQ_U_compl),
        show U = ⋃ j, S j from rfl, lintegral_iUnion hSm hS_disj]
      refine tsum_congr fun j ↦ ?_
      have hSj : ∀ y ∈ S j, K y B = K (z j) B := fun y hy ↦ by
        dsimp only [S] at hy; split_ifs at hy; · exact congrArg (· B) hy
        · cases hy
      rw [setLIntegral_congr_fun (hSm j) hSj, setLIntegral_const, mul_comm]
    rw [measureReal_def, ← h1, h2, ENNReal.tsum_toReal_eq fun j ↦
      ENNReal.mul_ne_top (measure_ne_top Q _) (by
        have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z j); exact measure_ne_top _ _)]
    exact tsum_congr fun _ ↦ by rw [ENNReal.toReal_mul]; rfl
  let Piid := Measure.infinitePi fun _ : ℕ ↦ Q
  have hae_mem : ∀ᵐ xs ∂Piid, ∀ k : ℕ, xs k ∈ G₁ ∧ xs k ∈ U := ae_all_iff.mpr fun k ↦ by
    have hmp := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ Q) k
    have hnull : Q (G₁ ∩ U)ᶜ = 0 := Set.compl_inter G₁ U ▸ measure_union_null hQ_G₁_compl hQ_U_compl
    exact ae_of_ae_map hmp.measurable.aemeasurable (by rw [hmp.map_eq]; exact ae_iff.mpr hnull)
  have hae_slln : ∀ᵐ xs ∂Piid, ∀ j : ℕ,
      Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        (S j).indicator (fun _ ↦ (1 : ℝ)) (xs i)) atTop (nhds (W' j)) :=
    ae_all_iff.mpr fun j ↦ (TauCeti.Probability.strong_law_ae_infinitePi Q
      ((integrable_const (1 : ℝ)).indicator (hSm j))).mono fun _ hxs ↦ by
        simpa [W', integral_indicator (hSm j), smul_eq_mul] using hxs
  let α := θ / m
  have hα : 0 < α := div_pos hθ hm_pos
  have htend_α_div : Tendsto (fun n : ℕ ↦ α / (α + n)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_left atTop α tendsto_natCast_atTop_atTop)
  have htend_ratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / (α + n)) atTop (nhds 1) := by
    rw [show (fun n : ℕ ↦ (n : ℝ) / (α + n)) = fun n : ℕ ↦ 1 - α / (α + n) by
      ext n; have hpos : 0 < α + n := by positivity
      field_simp [hpos.ne']; ring]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub htend_α_div
  filter_upwards [hae_mem, hae_slln] with xs hxs hslln
  let w (n j : ℕ) : ℝ :=
    (∑ i ∈ Finset.range n, (S j).indicator (fun _ ↦ (1 : ℝ)) (xs i)) / (α + n)
  have hw_nn (n j : ℕ) : 0 ≤ w n j :=
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      (by positivity)
  choose idx hidx using fun k ↦ mem_iUnion.mp (hxs k).2
  have hind_idx (k j : ℕ) :
      (S j).indicator (fun _ : 𝕏 ↦ (1 : ℝ)) (xs k) = if j = idx k then 1 else 0 := by
    by_cases hj : j = idx k <;> [subst hj; skip]
    · simp [hidx k]
    · simp [hj, show xs k ∉ S j from fun hm ↦ Set.disjoint_left.mp (hS_disj hj) hm (hidx k)]
  have hw_supp (n : ℕ) : ∀ j ∉ (Finset.range n).image idx, w n j = 0 := fun j hj ↦ by
    dsimp only [w]; rw [Finset.sum_eq_zero fun i hi ↦ ?_, zero_div]
    rw [hind_idx, ite_eq_right (fun hEq ↦ hj (Finset.mem_image.mpr ⟨i, hi, hEq.symm⟩))]
  have hw_sum (n : ℕ) : Summable (w n) := summable_of_ne_finset_zero (hw_supp n)
  have hw_tsum (n : ℕ) : (∑' j, w n j) = (n : ℝ) / (α + n) := by
    rw [tsum_eq_sum (hw_supp n)]; dsimp only [w]; rw [← Finset.sum_div, Finset.sum_comm]
    rw [Finset.sum_congr rfl fun i hi ↦ by
      simp_rw [hind_idx i]
      rw [Finset.sum_ite_eq' ((Finset.range n).image idx) (idx i) (fun _ ↦ (1 : ℝ)),
        ite_eq_left (Finset.mem_image_of_mem idx hi)],
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hw_pt (j : ℕ) : Tendsto (fun n ↦ w n j) atTop (nhds (W' j)) := by
    have hprod := htend_ratio.mul (hslln j); rw [one_mul] at hprod
    refine hprod.congr' (eventually_ge_atTop 1 |>.mono fun n hn ↦ ?_)
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hn)
    dsimp only [w]; field_simp [hn0]
  have hscheffe := tendsto_tsum_abs_sub_zero hw_nn hW'_nn hw_sum hW'_sum
    (by simp_rw [hw_tsum]; exact htend_ratio) hw_pt
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ tvSupDist_nonneg _ _)
    (eventually_ge_atTop 1 |>.mono fun n _ ↦ ?_) (by simpa using htend_α_div.add hscheffe)
  have : IsFiniteMeasure (mvpsPredictiveKernel θ ν R n (fun i : Fin n ↦ xs i.1)) := by
    have := hR.isMarkovKernel_mvpsPredictiveKernel hθ ν n; infer_instance
  rw [tvSupDist_le_iff (add_nonneg (by positivity) (tsum_nonneg fun _ ↦ abs_nonneg _))]
  intro B hB
  have hpred_eq : (mvpsPredictiveKernel θ ν R n (fun i : Fin n ↦ xs i.1)).real B =
      (α / (α + n)) * ν.real B + ∑' j, w n j * (K (z j)).real B := by
    rw [mvpsPredictiveKernel_real_apply hθ ν hR.isFiniteMeasure n _ B]
    have hden : (∑ i : Fin n, (R (xs i.1)).real Set.univ) = (n : ℝ) * m := by
      rw [Finset.sum_congr rfl fun i _ ↦ (hG₁ (xs i.1) (hxs i.1).1).2]; simp
    have hnum : (∑ i : Fin n, (R (xs i.1)).real B) =
        m * ∑ i ∈ Finset.range n, (K (xs i)).real B := by
      rw [← Fin.sum_univ_eq_sum_range (fun i ↦ (K (xs i)).real B), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hnorm := congrArg (fun μ : Measure 𝕏 ↦ μ.real B) (hG₁ (xs i.1) (hxs i.1).1).1
      rw [normalizeKernel_real_apply, (hG₁ (xs i.1) (hxs i.1).1).2, div_eq_iff hm_pos.ne'] at hnorm
      linarith
    have hsum_w : (∑' j, w n j * (K (z j)).real B) =
        (∑ i ∈ Finset.range n, (K (xs i)).real B) / (α + n) := by
      rw [tsum_eq_sum fun j hj ↦ by rw [hw_supp n j hj, zero_mul]]
      simp_rw [w, div_mul_eq_mul_div, ← Finset.sum_div]; congr 1
      simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      simp_rw [hind_idx i, ite_mul, one_mul, zero_mul]
      rw [Finset.sum_ite_eq' ((Finset.range n).image idx) (idx i) (fun j ↦ (K (z j)).real B),
        ite_eq_left (Finset.mem_image_of_mem idx hi)]
      have hmem_S := hidx i; dsimp only [S] at hmem_S
      split_ifs at hmem_S; · exact congrArg (fun μ ↦ μ.real B) hmem_S.symm
      · cases hmem_S
    rw [hden, hnum, hsum_w]
    have hpos1 : 0 < α + n := by positivity
    have hpos2 : 0 < θ + (n : ℝ) * m := by positivity
    dsimp only [α]; field_simp [hm_pos.ne', hpos1.ne', hpos2.ne']
  rw [hpred_eq, hQ_real_W' B hB]
  have habs_sum : Summable fun j ↦ |w n j - W' j| :=
    ((hw_sum n).add hW'_sum.summable).of_nonneg_of_le (fun _ ↦ abs_nonneg _) fun j ↦
      (abs_sub _ _).trans (by rw [abs_of_nonneg (hw_nn n j), abs_of_nonneg (hW'_nn j)])
  have hdiff_sum : Summable fun j ↦ (w n j - W' j) * (K (z j)).real B :=
    habs_sum.of_norm_bounded fun j ↦ by
      have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z j)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
      exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one
  have hwK_sum : Summable fun j ↦ w n j * (K (z j)).real B :=
    summable_of_ne_finset_zero (s := (Finset.range n).image idx) fun j hj ↦ by
      rw [hw_supp n j hj, zero_mul]
  have hW'K_sum : Summable fun j ↦ W' j * (K (z j)).real B :=
    hW'_sum.summable.of_nonneg_of_le (fun j ↦ mul_nonneg (hW'_nn j) measureReal_nonneg) fun j ↦ by
      have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z j)
      exact mul_le_of_le_one_right (hW'_nn j) measureReal_le_one
  rw [add_sub_assoc, ← hwK_sum.tsum_sub hW'K_sum,
    show (∑' j, (w n j * (K (z j)).real B - W' j * (K (z j)).real B)) =
      ∑' j, (w n j - W' j) * (K (z j)).real B from tsum_congr fun _ ↦ by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    exact mul_le_of_le_one_right (by positivity) measureReal_le_one
  · rw [← Real.norm_eq_abs]
    refine (norm_tsum_le_tsum_norm hdiff_sum.norm).trans
      (Summable.tsum_le_tsum (fun j ↦ ?_) hdiff_sum.norm habs_sum)
    have := IsMarkovKernel.isProbabilityMeasure (κ := K) (z j)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]
    exact mul_le_of_le_one_right (abs_nonneg _) measureReal_le_one

private lemma ae_tendsto_tvSupDist_of_jointPathLaw_eq [CountablyGenerated 𝕏]
    {T : Type*} [MeasurableSpace T] {π : Measure T}
    {Q₁ : T → ProbabilityMeasure 𝕏} (hQ₁m : Measurable Q₁)
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde)
    (hjoint : TauCeti.Probability.jointPathLaw P X P_tilde =
      TauCeti.Probability.jointPathLaw (TauCeti.Probability.iidMixtureLaw π Q₁)
        (fun n ω₁ ↦ ω₁.2 n) (fun ω₁ ↦ Q₁ ω₁.1))
    (hfib_ae : ∀ᵐ p ∂π, ∀ᵐ xs ∂(Measure.infinitePi fun _ : ℕ ↦ (Q₁ p : Measure 𝕏)),
      Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (fun i : Fin n ↦ xs i.1))
        (Q₁ p : Measure 𝕏)) atTop (nhds 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
      (P_tilde ω : Measure 𝕏)) atTop (nhds 0) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  let f_tv (n : ℕ) (z : ProbabilityMeasure 𝕏 × (ℕ → 𝕏)) : ℝ :=
    tvSupDist (mvpsPredictiveKernel θ ν R n (fun i : Fin n ↦ z.2 i.1)) (z.1 : Measure 𝕏)
  have hf_tv_m (n : ℕ) : Measurable (f_tv n) := by
    have : IsMarkovKernel (mvpsPredictiveKernel θ ν R n) :=
      h.isReplacementKernel.isMarkovKernel_mvpsPredictiveKernel h.theta_pos ν n
    exact measurable_tvSupDist_of_measurable
      ((mvpsPredictiveKernel θ ν R n).measurable.comp
        (Measurable.of_eval fun i : Fin n ↦ (measurable_pi_apply i.1).comp measurable_snd))
      (measurable_subtype_coe.comp measurable_fst)
      (fun z ↦ by
        have := IsMarkovKernel.isProbabilityMeasure (κ := mvpsPredictiveKernel θ ν R n)
          (fun i : Fin n ↦ z.2 i.1)
        infer_instance)
      (fun _ ↦ inferInstance)
  let Conv : Set (ProbabilityMeasure 𝕏 × (ℕ → 𝕏)) :=
    {z | Tendsto (fun n ↦ f_tv n z) atTop (nhds 0)}
  have hConv_m : MeasurableSet Conv := measurableSet_tendsto (nhds 0) hf_tv_m
  let J₁ (ω₁ : T × (ℕ → 𝕏)) : ProbabilityMeasure 𝕏 × (ℕ → 𝕏) := (Q₁ ω₁.1, fun k ↦ ω₁.2 k)
  have hJ₁_m : Measurable J₁ := (hQ₁m.comp measurable_fst).prodMk measurable_snd
  have hP₁_null : (TauCeti.Probability.iidMixtureLaw π Q₁) (J₁ ⁻¹' Convᶜ) = 0 := by
    rw [TauCeti.Probability.iidMixtureLaw_def,
      Measure.bind_apply (hJ₁_m hConv_m.compl)
        (TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const Q₁ hQ₁m).aemeasurable]
    refine (lintegral_eq_zero_iff ((Measure.measurable_coe (hJ₁_m hConv_m.compl)).comp
      (TauCeti.MeasureTheory.measurable_dirac_prod_infinitePi_const Q₁ hQ₁m))).mpr
      (hfib_ae.mono fun p hp ↦ ?_)
    dsimp only [Pi.zero_apply, Function.comp_apply]
    rw [Measure.dirac_prod, Measure.map_apply measurable_prodMk_left (hJ₁_m hConv_m.compl)]
    rw [ae_iff] at hp; convert hp using 2; ext; simp [J₁, Conv, f_tv]
  have hae : ∀ᵐ ω ∂P, Tendsto (fun n ↦ f_tv n (P_tilde ω, fun k ↦ X k ω)) atTop (nhds 0) :=
    (ae_map_iff (hdir.measurable_directing.prodMk
      (Measurable.of_eval h.measurable_coord)).aemeasurable hConv_m).mp (mem_ae_iff.mpr <| by
        rw [← TauCeti.Probability.jointPathLaw_def, hjoint, TauCeti.Probability.jointPathLaw_def,
          Measure.map_apply hJ₁_m hConv_m.compl]; exact hP₁_null)
  filter_upwards [hae] with ω hω
  simpa only [f_tv, prefixTuple_def] using hω

private lemma coupled_kds_stickBreaking_and_tv [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν)
    (hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = Measure.dirac x A)
    (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
        (fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2)) P ∧
    (∀ᵐ ω ∂P, Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
        (P_tilde ω : Measure 𝕏)) atTop (nhds 0)) := by
  classical
  have : IsProbabilityMeasure P := h.isProbabilityMeasure_P
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hθ : 0 < θ := h.theta_pos
  have : Nonempty 𝕏 := h.nonempty_state
  have : IsMarkovKernel κ := hκ.1
  let κ' : Kernel 𝕏 𝕏 := ⟨κ, κ.measurable.mono h𝒢 le_rfl⟩
  have : IsMarkovKernel κ' := ⟨fun x ↦ @IsMarkovKernel.isProbabilityMeasure 𝕏 𝕏 𝒢 m𝕏 κ hκ.1 x⟩
  let x₀ : 𝕏 := Classical.arbitrary 𝕏
  let α : ℝ := θ / m
  have hα : 0 < α := div_pos hθ hm_pos
  let α_meas : Measure 𝕏 := ENNReal.ofReal α • ν
  have hα0 : α_meas Set.univ ≠ 0 := by simp [α_meas, (ENNReal.ofReal_pos.mpr hα).ne']
  have hαfin : α_meas Set.univ < ∞ := by simp [α_meas, ENNReal.ofReal_lt_top]
  let S₁ : Set 𝕏 := {x | normalizeKernel R x = κ' x ∧ (R x).real Set.univ = m ∧
    ∀ᵐ y ∂(κ' x), κ' y = κ' x}
  let G₁ : Set 𝕏 := (toMeasurable ν S₁ᶜ)ᶜ
  have hG₁m : MeasurableSet G₁ := (measurableSet_toMeasurable ν S₁ᶜ).compl
  have hν_G₁ : ν G₁ᶜ = 0 := by
    rw [compl_compl, measure_toMeasurable]
    exact ae_iff.mp <| by
      filter_upwards [hRκ, hm, ae_kernel_eq_of_proper h𝒢 hprop] with _ h1 h2 h3; exact ⟨h1, h2, h3⟩
  have hG₁_sub : G₁ ⊆ S₁ := compl_subset_comm.mp (subset_toMeasurable ν S₁ᶜ)
  have hrcd_int (D : Set 𝕏) (hD : MeasurableSet D) : ∫ x, (κ' x).real D ∂ν = ν.real D := by
    have hint := integral_congr_ae (hκ.2 D hD); rw [integral_condExp h𝒢] at hint
    change ∫ x, (κ x).real D ∂ν = ∫ x, D.indicator (fun _ ↦ (1 : ℝ)) x ∂ν at hint
    rw [integral_indicator hD, setIntegral_const, smul_eq_mul, mul_one] at hint; exact hint
  have hae_κG₁ : ∀ᵐ x ∂ν, κ' x G₁ᶜ = 0 := by
    have hint0 : ∫ x, (κ' x).real G₁ᶜ ∂ν = 0 := by
      rw [hrcd_int G₁ᶜ hG₁m.compl, measureReal_def, hν_G₁, ENNReal.toReal_zero]
    have h_int : Integrable (fun x ↦ (κ' x).real G₁ᶜ) ν :=
      Integrable.of_mem_Icc 0 1
        (ENNReal.measurable_toReal.comp (κ'.measurable_coe hG₁m.compl)).aemeasurable
        (Eventually.of_forall fun x ↦ by
          have := IsMarkovKernel.isProbabilityMeasure (κ := κ') x
          exact ⟨measureReal_nonneg, measureReal_le_one⟩)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) h_int).mp hint0] with x hx
    have := IsMarkovKernel.isProbabilityMeasure (κ := κ') x
    exact (ENNReal.toReal_eq_zero_iff _).mp hx |>.resolve_right (measure_ne_top _ _)
  let G : Set 𝕏 := G₁ ∩ {x | κ' x G₁ᶜ = 0}
  have hν_G : ν Gᶜ = 0 := Set.compl_inter G₁ _ ▸ measure_union_null hν_G₁ (ae_iff.mp hae_κG₁)
  let π₀ := ProbabilityTheory.sethuramanSampleLaw α_meas
  have : IsProbabilityMeasure π₀ :=
    ProbabilityTheory.isProbabilityMeasure_sethuramanSampleLaw hα0 hαfin
  have hDP₀ := ProbabilityTheory.isDirichletProcess_canonical_sethuramanMeasure hα0 hαfin
  have hae_p : ∀ᵐ p ∂π₀, (∀ j, p.1 j ∈ Icc (0 : ℝ) 1) ∧
      HasSum (ProbabilityTheory.sethuramanWeight p.1) 1 ∧ ∀ j, p.2 j ∈ G := by
    have _ : IsProbabilityMeasure (betaMeasure 1 α) := isProbabilityMeasureBeta one_pos hα
    have hπ_eq : π₀ = (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α).prod
        (Measure.infinitePi fun _ : ℕ ↦ ν) := by
      dsimp only [π₀]; rw [ProbabilityTheory.sethuramanSampleLaw_def,
        show α_meas.real Set.univ = α by
          simp [α_meas, measureReal_def, ENNReal.toReal_ofReal hα.le],
        show (α_meas Set.univ)⁻¹ • α_meas = ν by
          ext; simp [α_meas, smul_apply, smul_eq_mul,
            ENNReal.inv_mul_cancel_left (ENNReal.ofReal_pos.mpr hα).ne' ENNReal.ofReal_ne_top]]
    have hfst : MeasurePreserving Prod.fst π₀ (Measure.infinitePi fun _ : ℕ ↦ betaMeasure 1 α) :=
      ⟨measurable_fst, by rw [hπ_eq, Measure.map_fst_prod, measure_univ, one_smul]⟩
    have hsnd : MeasurePreserving Prod.snd π₀ (Measure.infinitePi fun _ : ℕ ↦ ν) :=
      ⟨measurable_snd, by rw [hπ_eq, Measure.map_snd_prod, measure_univ, one_smul]⟩
    have hVl (j : ℕ) : HasLaw (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ p.1 j) (betaMeasure 1 α) π₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ betaMeasure 1 α) j).comp_hasLaw hfst.hasLaw
    have hVi : iIndepFun (fun j (p : (ℕ → ℝ) × (ℕ → 𝕏)) ↦ p.1 j) π₀ :=
      (ProbabilityTheory.iIndepFun_iff_hasLaw_Pi_infinitePi hVl measurable_fst.aemeasurable).mpr
        hfst.hasLaw
    have hZl (j : ℕ) : HasLaw (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ p.2 j) ν π₀ :=
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) j).comp_hasLaw hsnd.hasLaw
    filter_upwards [ae_all_iff.mpr fun j ↦ (ae_map_iff (hVl j).aemeasurable measurableSet_Ioo).mp
        ((hVl j).map_eq ▸ TauCeti.Probability.ae_mem_Ioo_betaMeasure 1 α),
      ProbabilityTheory.ae_hasSum_sethuramanWeight_eq_one hα hVi hVl,
      ae_all_iff.mpr fun j ↦ ae_of_ae_map (hZl j).aemeasurable
        (by rw [(hZl j).map_eq]; exact ae_iff.mpr hν_G)] with _ h01 hsum hz
    exact ⟨fun j ↦ ⟨(h01 j).1.le, (h01 j).2.le⟩, hsum, hz⟩
  let toProb (K : Kernel 𝕏 𝕏) (p : (ℕ → ℝ) × (ℕ → 𝕏)) : ProbabilityMeasure 𝕏 :=
    ⟨if IsProbabilityMeasure (kernelStickBreakingMeasure K p.1 p.2) then
      kernelStickBreakingMeasure K p.1 p.2 else Measure.dirac x₀, by
      split_ifs with hp; exacts [hp, inferInstance]⟩
  have htoProb_m (K : Kernel 𝕏 𝕏) : Measurable (toProb K) :=
    (Measurable.ite ((measurable_kernelStickBreakingMeasure K)
      ProbabilityTheory.measurableSet_isProbabilityMeasure)
      (measurable_kernelStickBreakingMeasure K) measurable_const).subtype_mk
  let Q₀ := toProb Kernel.id
  let Q₁ := toProb κ'
  have hQ₀_ae : (fun p ↦ (Q₀ p : Measure 𝕏)) =ᵐ[π₀]
      fun p ↦ ProbabilityTheory.sethuramanMeasure p.1 p.2 :=
    hDP₀.ae_isProbabilityMeasure.mono fun p hp ↦ by
      change (if IsProbabilityMeasure (kernelStickBreakingMeasure Kernel.id p.1 p.2)
        then _ else _) = _
      simp only [kernelStickBreakingMeasure_id_eq_sethuramanMeasure]; exact ite_eq_left hp
  have hQ₁_ae : (fun p ↦ (Q₁ p : Measure 𝕏)) =ᵐ[π₀]
      fun p ↦ kernelStickBreakingMeasure κ' p.1 p.2 :=
    hae_p.mono fun p ⟨hv, hsum, _⟩ ↦
      ite_eq_left (isProbabilityMeasure_kernelStickBreakingMeasure κ' hv hsum p.2)
  have hQ₁_norm_ae : (fun p ↦ (Q₁ p : Measure 𝕏)) =ᵐ[π₀]
      fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2 := by
    filter_upwards [hQ₁_ae, hae_p] with p hp ⟨_, _, hz⟩
    rw [hp]; ext B hB
    rw [kernelStickBreakingMeasure_apply _ _ _ hB, kernelStickBreakingMeasure_apply _ _ _ hB]
    exact tsum_congr fun j ↦ by rw [(hG₁_sub (hz j).1).1]
  let P₀ := TauCeti.Probability.iidMixtureLaw π₀ Q₀
  let P₁ := TauCeti.Probability.iidMixtureLaw π₀ Q₁
  have : IsProbabilityMeasure P₀ :=
    TauCeti.Probability.isProbabilityMeasure_iidMixtureLaw (htoProb_m _)
  have : IsProbabilityMeasure P₁ :=
    TauCeti.Probability.isProbabilityMeasure_iidMixtureLaw (htoProb_m _)
  let X₀ (n : ℕ) (ω₀ : ((ℕ → ℝ) × (ℕ → 𝕏)) × (ℕ → 𝕏)) : 𝕏 := ω₀.2 n
  let X₁ (n : ℕ) (ω₁ : ((ℕ → ℝ) × (ℕ → 𝕏)) × (ℕ → 𝕏)) : 𝕏 := ω₁.2 n
  have hX₁_meas (n : ℕ) : Measurable (X₁ n) := (measurable_pi_apply n).comp measurable_snd
  have hdir₀ : TauCeti.Probability.ConditionallyIIDWith P₀ X₀ (fun ω₀ ↦ Q₀ ω₀.1) :=
    TauCeti.Probability.conditionallyIIDWith_iidMixtureLaw (π := π₀) (htoProb_m Kernel.id)
  have hdir₁ : TauCeti.Probability.ConditionallyIIDWith P₁ X₁ (fun ω₁ ↦ Q₁ ω₁.1) :=
    TauCeti.Probability.conditionallyIIDWith_iidMixtureLaw (π := π₀) (htoProb_m κ')
  have hMVPS₀ : IsMVPS P₀ X₀ α ν Kernel.id := by
    have hmap_Q₀ : P₀.map (fun ω₀ ↦ (Q₀ ω₀.1 : Measure 𝕏)) =
        π₀.map (fun p ↦ ProbabilityTheory.sethuramanMeasure p.1 p.2) := by
      calc P₀.map (fun ω₀ ↦ (Q₀ ω₀.1 : Measure 𝕏))
          = (P₀.map (fun ω₀ ↦ Q₀ ω₀.1)).map Subtype.val :=
            (Measure.map_map measurable_subtype_coe ((htoProb_m _).comp measurable_fst)).symm
        _ = (π₀.map Q₀).map Subtype.val := by
            rw [TauCeti.Probability.iidMixtureLaw_map_directing (htoProb_m _)]
        _ = π₀.map (fun p ↦ (Q₀ p : Measure 𝕏)) :=
            Measure.map_map measurable_subtype_coe (htoProb_m _)
        _ = π₀.map (fun p ↦ ProbabilityTheory.sethuramanMeasure p.1 p.2) := Measure.map_congr hQ₀_ae
    exact isMVPS_polya_of_isDirichletProcess_of_conditionallyIIDWith hα
      (hDP₀.of_identDistrib (measurable_subtype_coe.comp ((htoProb_m _).comp measurable_fst))
        ⟨ProbabilityTheory.measurable_sethuramanMeasure.aemeasurable,
          (measurable_subtype_coe.comp ((htoProb_m _).comp measurable_fst)).aemeasurable,
          hmap_Q₀.symm⟩) hdir₀ (fun n ↦ (measurable_pi_apply n).comp measurable_snd)
  have hae_X₁_G₁ : ∀ᵐ ω₁ ∂P₁, ∀ k : ℕ, X₁ k ω₁ ∈ G₁ := ae_all_iff.mpr fun k ↦ by
    rw [ae_iff]
    have h1 := hdir₁.lintegral_mul_indicator_single (g := fun _ ↦ 1) k measurable_const hG₁m.compl
    simp only [one_mul, lintegral_indicator_one ((hX₁_meas k) hG₁m.compl)] at h1
    have hm_eval : Measurable fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦ (Q₁ p : Measure 𝕏) G₁ᶜ :=
      ((Measure.measurable_coe hG₁m.compl).comp measurable_subtype_coe).comp (htoProb_m _)
    rw [show {a | ¬ X₁ k a ∈ G₁} = X₁ k ⁻¹' G₁ᶜ from rfl, h1,
      show (∫⁻ ω₁, (Q₁ ω₁.1 : Measure 𝕏) G₁ᶜ ∂P₁) = ∫⁻ p, (Q₁ p : Measure 𝕏) G₁ᶜ ∂π₀ from
        (lintegral_map hm_eval measurable_fst).symm.trans
          (by rw [TauCeti.Probability.iidMixtureLaw_map_fst (htoProb_m _)])]
    refine (lintegral_eq_zero_iff hm_eval).mpr (hae_p.mono fun p ⟨hv, hsum, hz⟩ ↦ ?_)
    dsimp only [Pi.zero_apply]
    rw [show (Q₁ p : Measure 𝕏) = kernelStickBreakingMeasure κ' p.1 p.2 from
      ite_eq_left (isProbabilityMeasure_kernelStickBreakingMeasure κ' hv hsum p.2),
      kernelStickBreakingMeasure_apply _ _ _ hG₁m.compl, tsum_eq_zero_iff]
    intro j; rw [(hz j).2, mul_zero]
  have hmatch_gen {m : ℕ} (D C : Fin m → Set 𝕏) (hDm : ∀ r, MeasurableSet (D r))
      (hCm : ∀ r, MeasurableSet (C r)) :
      ∫ ω₁ in ⋂ r : Fin m, X₁ r.1 ⁻¹' D r, (∏ r : Fin m, (κ' (X₁ r.1 ω₁)).real (C r)) ∂P₁ =
        ∫ ω₀, ∏ r : Fin m, (κ' (X₀ r.1 ω₀)).real (D r) * (κ' (X₀ r.1 ω₀)).real (C r) ∂P₀ := by
    let f₁ (r : Fin m) (y : 𝕏) : ℝ≥0∞ := (D r).indicator (fun y ↦ κ' y (C r)) y
    let f₀ (r : Fin m) (z : 𝕏) : ℝ≥0∞ := κ' z (D r) * κ' z (C r)
    have hf := integral_prod_real_eq_of_fiber_eq (htoProb_m κ') (htoProb_m Kernel.id)
      (m := m) (f₁ := f₁) (f₀ := f₀)
      (fun r ↦ (κ'.measurable_coe (hCm r)).indicator (hDm r))
      (fun r ↦ (κ'.measurable_coe (hDm r)).fun_mul (κ'.measurable_coe (hCm r)))
      (fun r y ↦ by
        dsimp only [f₁]; have := IsMarkovKernel.isProbabilityMeasure (κ := κ') y
        by_cases hy : y ∈ D r <;> simp [hy, measure_lt_top])
      (fun _ z ↦ by
        have := IsMarkovKernel.isProbabilityMeasure (κ := κ') z
        exact ENNReal.mul_lt_top (measure_lt_top _ _) (measure_lt_top _ _))
      (by
        filter_upwards [hQ₁_ae, hQ₀_ae, hae_p] with p hp1 hp0 ⟨_, _, hz⟩ r
        dsimp only [f₁, f₀]; rw [hp1, hp0]
        simp only [kernelStickBreakingMeasure_def, lintegral_sum_measure, lintegral_smul_measure,
          smul_eq_mul, ProbabilityTheory.lintegral_sethuramanMeasure _ _
            ((κ'.measurable_coe (hDm r)).fun_mul (κ'.measurable_coe (hCm r)))]
        refine tsum_congr fun j ↦ congrArg _ ?_
        rw [lintegral_indicator (hDm r)]
        have hae_j : ∀ᵐ y ∂(κ' (p.2 j)).restrict (D r), κ' y (C r) = κ' (p.2 j) (C r) :=
          ae_restrict_of_ae ((hG₁_sub (hz j).1).2.2.mono fun _ hy ↦ by rw [hy])
        rw [lintegral_congr_ae hae_j, setLIntegral_const, mul_comm])
    rw [← integral_indicator (MeasurableSet.iInter fun r ↦ (hX₁_meas r.1) (hDm r))]
    refine (integral_congr_ae (Eventually.of_forall fun ω₁ ↦ ?_)).trans
      (hf.trans (integral_congr_ae (Eventually.of_forall fun _ ↦
        Finset.prod_congr rfl fun _ _ ↦ ENNReal.toReal_mul)))
    dsimp only [f₁, X₁]
    by_cases hω : ω₁ ∈ ⋂ r : Fin m, X₁ r.1 ⁻¹' D r
    · rw [indicator_of_mem hω]; exact Finset.prod_congr rfl fun r _ ↦ by
        simp [show ω₁.2 r.1 ∈ D r from mem_iInter.mp hω r, measureReal_def]
    · obtain ⟨r₀, hr₀⟩ := not_forall.mp (mt mem_iInter.mpr hω)
      rw [indicator_of_notMem hω, Finset.prod_eq_zero (Finset.mem_univ r₀)]
      simp [show ω₁.2 r₀.1 ∉ D r₀ from hr₀]
  have hprob_univ (z : 𝕏) : (κ' z).real Set.univ = 1 := by
    have := IsMarkovKernel.isProbabilityMeasure (κ := κ') z; exact probReal_univ
  have hMVPS₁ : IsMVPS P₁ X₁ θ ν R := by
    have h0 : HasLaw (X₁ 0) ν P₁ := by
      refine ⟨(hX₁_meas 0).aemeasurable, Measure.ext fun B hB ↦ ?_⟩
      rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _),
        Measure.map_apply (hX₁_meas 0) hB, ← measureReal_def, ← measureReal_def]
      have h1 := hmatch_gen (m := 1) (fun _ ↦ B) (fun _ ↦ Set.univ)
        (fun _ ↦ hB) (fun _ ↦ MeasurableSet.univ)
      rw [show (⋂ r : Fin 1, X₁ r.1 ⁻¹' B) = X₁ 0 ⁻¹' B by ext; simp] at h1
      simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.val_zero, Finset.prod_singleton,
        hprob_univ, mul_one, MeasureTheory.setIntegral_const, smul_eq_mul] at h1
      have hmap0 := integral_map (μ := P₀) (hMVPS₀.measurable_coord 0).aemeasurable
        (f := fun z ↦ (κ' z).real B)
        (ENNReal.measurable_toReal.comp (κ'.measurable_coe hB)).aestronglyMeasurable
      rw [hMVPS₀.hasLaw_zero.map_eq, hrcd_int B hB] at hmap0
      exact h1.trans hmap0.symm
    rw [isMVPS_iff]
    refine ⟨‹_›, hθ, ‹_›, h.isReplacementKernel, hX₁_meas, h0, fun n hn B hB ↦ ?_⟩
    let g_pred (xs : Fin n → 𝕏) : ℝ :=
      (α * ν.real B + ∑ r : Fin n, (κ' (xs r)).real B) / (α + n)
    have hg_meas : Measurable g_pred :=
      (measurable_const.add (Finset.measurable_sum Finset.univ fun r _ ↦
        (ENNReal.measurable_toReal.comp (κ'.measurable_coe hB)).comp
          (measurable_pi_apply r))).div_const _
    have hg_01 (xs : Fin n → 𝕏) : 0 ≤ g_pred xs ∧ g_pred xs ≤ 1 := by
      dsimp only [g_pred]; have hpos : 0 < α + n := by positivity
      have hsum_le : ∑ r : Fin n, (κ' (xs r)).real B ≤ n :=
        (Finset.sum_le_sum fun r _ ↦ by
          have := IsMarkovKernel.isProbabilityMeasure (κ := κ') (xs r); exact measureReal_le_one
        ).trans (by simp)
      exact ⟨div_nonneg (add_nonneg (mul_nonneg hα.le measureReal_nonneg)
          (Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg)) hpos.le,
        (div_le_one hpos).mpr (by nlinarith [measureReal_le_one (μ := ν) (s := B)])⟩
    have hae_pred : (fun ω₁ ↦ g_pred (prefixTuple X₁ n ω₁)) =ᵐ[P₁]
        fun ω₁ ↦ (mvpsPredictiveKernel θ ν R n (prefixTuple X₁ n ω₁)).real B := by
      filter_upwards [hae_X₁_G₁] with ω₁ hω₁
      dsimp only [g_pred, prefixTuple_apply]
      rw [mvpsPredictiveKernel_real_apply hθ ν h.isReplacementKernel.isFiniteMeasure n _ B]
      have hden : (∑ i : Fin n, (R (X₁ i.1 ω₁)).real Set.univ) = (n : ℝ) * m := by
        rw [Finset.sum_congr rfl fun i _ ↦ (hG₁_sub (hω₁ i.1)).2.1]; simp
      have hnum : (∑ i : Fin n, (R (X₁ i.1 ω₁)).real B) =
          m * ∑ i : Fin n, (κ' (X₁ i.1 ω₁)).real B := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hnorm := congrArg (fun μ : Measure 𝕏 ↦ μ.real B) (hG₁_sub (hω₁ i.1)).1
        rw [normalizeKernel_real_apply, (hG₁_sub (hω₁ i.1)).2.1, div_eq_iff hm_pos.ne'] at hnorm
        linarith
      simp only [prefixTuple_apply] at hden hnum ⊢; rw [hden, hnum]
      have hp1 : 0 < α + n := by positivity
      have hp2 : 0 < θ + (n : ℝ) * m := by positivity
      dsimp only [α]; field_simp [hm_pos.ne', hp1.ne', hp2.ne']
    refine (condExp_prefixSigma_ae_eq_of_rectangles hX₁_meas hB hg_meas hg_01 fun A hA ↦ ?_).trans
      hae_pred
    let E₁ : Set (((ℕ → ℝ) × (ℕ → 𝕏)) × (ℕ → 𝕏)) := ⋂ r : Fin n, X₁ r.1 ⁻¹' A r
    have hlhs_exp : ∫ ω₁ in E₁, g_pred (prefixTuple X₁ n ω₁) ∂P₁ =
        (α * ν.real B * P₁.real E₁ +
          ∑ r : Fin n, ∫ ω₁ in E₁, (κ' (X₁ r.1 ω₁)).real B ∂P₁) / (α + n) := by
      dsimp only [g_pred]; simp_rw [prefixTuple_apply]
      have hind (r : Fin n) : IntegrableOn (fun ω₁ ↦ (κ' (X₁ r.1 ω₁)).real B) E₁ P₁ :=
        (Integrable.of_mem_Icc 0 1
          ((ENNReal.measurable_toReal.comp (κ'.measurable_coe hB)).comp (hX₁_meas r.1)).aemeasurable
          (Eventually.of_forall fun ω₁ ↦ by
            have := IsMarkovKernel.isProbabilityMeasure (κ := κ') (X₁ r.1 ω₁)
            exact ⟨measureReal_nonneg, measureReal_le_one⟩)).integrableOn
      rw [MeasureTheory.integral_div,
        integral_add (integrableOn_const (by simp)) (integrable_finsetSum _ fun r _ ↦ hind r),
        MeasureTheory.setIntegral_const, smul_eq_mul, mul_comm (P₁.real E₁),
        integral_finsetSum _ fun r _ ↦ hind r]
    let gA (r : Fin n) (z : 𝕏) : ℝ := (κ' z).real (A r)
    let hB_fn (z : 𝕏) : ℝ := (κ' z).real B
    have hmatch_E₁ : P₁.real E₁ = ∫ ω₀, (∏ r : Fin n, gA r (X₀ r.1 ω₀)) ∂P₀ := by
      simpa [E₁, gA, hprob_univ, smul_eq_mul] using
        hmatch_gen A (fun _ ↦ Set.univ) hA (fun _ ↦ MeasurableSet.univ)
    have hmatch_EB : P₁.real (E₁ ∩ (X₁ n ⁻¹' B)) =
        ∫ ω₀, (∏ r : Fin n, gA r (X₀ r.1 ω₀)) * hB_fn (X₀ n ω₀) ∂P₀ := by
      let Dsnoc : Fin (n + 1) → Set 𝕏 := Fin.snoc A B
      have h1 := hmatch_gen Dsnoc (fun _ ↦ Set.univ)
        (Fin.lastCases (by simpa [Dsnoc] using hB) fun i ↦ by simpa [Dsnoc] using hA i)
        (fun _ ↦ MeasurableSet.univ)
      rw [show (⋂ r : Fin (n + 1), X₁ r.1 ⁻¹' Dsnoc r) = E₁ ∩ (X₁ n ⁻¹' B) by
        ext; simp [Dsnoc, E₁, Fin.forall_fin_succ']] at h1
      simpa [Dsnoc, gA, hB_fn, hprob_univ, smul_eq_mul, Fin.prod_univ_castSucc, Fin.val_castSucc]
        using h1
    have hmatch_Er (r : Fin n) : ∫ ω₁ in E₁, (κ' (X₁ r.1 ω₁)).real B ∂P₁ =
        ∫ ω₀, (∏ r' : Fin n, gA r' (X₀ r'.1 ω₀)) * hB_fn (X₀ r.1 ω₀) ∂P₀ := by
      have h1 := hmatch_gen A (fun r' ↦ if r' = r then B else Set.univ) hA fun r' ↦ by
        split_ifs <;> simp [hB]
      have hprod_C (y : Fin n → 𝕏) :
          (∏ r' : Fin n, (κ' (y r')).real (if r' = r then B else Set.univ)) =
            (κ' (y r)).real B := by
        rw [Finset.prod_eq_single r (fun r' _ hr' ↦ by simp [hr', hprob_univ])
          (fun hr ↦ (hr (Finset.mem_univ r)).elim), ite_eq_left rfl]
      simp_rw [Finset.prod_mul_distrib, hprod_C] at h1; exact h1
    rw [hlhs_exp, hmatch_E₁, hmatch_EB, Finset.sum_congr rfl fun r _ ↦ hmatch_Er r,
      polya_predictive_prod_identity (gA := gA) (hB_fn := hB_fn) hMVPS₀ hn
        (fun r ↦ ENNReal.measurable_toReal.comp (κ'.measurable_coe (hA r)))
        (fun _ z ↦ by
          have := IsMarkovKernel.isProbabilityMeasure (κ := κ') z
          exact ⟨measureReal_nonneg, measureReal_le_one⟩)
        (ENNReal.measurable_toReal.comp (κ'.measurable_coe hB))
        (fun z ↦ by
          have := IsMarkovKernel.isProbabilityMeasure (κ := κ') z
          exact ⟨measureReal_nonneg, measureReal_le_one⟩), hrcd_int B hB]
  have hjoint := TauCeti.Probability.ConditionallyIIDWith.jointPathLaw_eq_of_pathLaw_eq
    hdir hdir₁ (h.pathLaw_eq_of_isMVPS hMVPS₁)
  refine ⟨?_, ?_⟩
  · have hfst := congrArg (Measure.map Prod.fst) hjoint
    rw [TauCeti.Probability.map_fst_jointPathLaw hdir.measurable_directing.aemeasurable
        hdir.aemeasurable,
      TauCeti.Probability.map_fst_jointPathLaw hdir₁.measurable_directing.aemeasurable
        hdir₁.aemeasurable] at hfst
    refine ⟨(measurable_subtype_coe.comp hdir.measurable_directing).aemeasurable, ?_⟩
    calc P.map (fun ω ↦ (P_tilde ω : Measure 𝕏))
        = (P.map P_tilde).map Subtype.val :=
          (Measure.map_map measurable_subtype_coe hdir.measurable_directing).symm
      _ = (P₁.map (fun ω₁ ↦ Q₁ ω₁.1)).map Subtype.val := by rw [hfst]
      _ = (π₀.map Q₁).map Subtype.val := by
          rw [TauCeti.Probability.iidMixtureLaw_map_directing (htoProb_m κ')]
      _ = π₀.map (fun p ↦ (Q₁ p : Measure 𝕏)) :=
          Measure.map_map measurable_subtype_coe (htoProb_m κ')
      _ = π₀.map (fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2) :=
          Measure.map_congr hQ₁_norm_ae
  · refine ae_tendsto_tvSupDist_of_jointPathLaw_eq (htoProb_m κ') h hdir hjoint ?_
    filter_upwards [hae_p] with p ⟨hv, hsum, hz⟩
    rw [show (Q₁ p : Measure 𝕏) = kernelStickBreakingMeasure κ' p.1 p.2 from
      ite_eq_left (isProbabilityMeasure_kernelStickBreakingMeasure κ' hv hsum p.2)]
    exact ae_infinitePi_tendsto_tvSupDist_of_stickBreaking hθ hm_pos h.isReplacementKernel hG₁m
      (fun _ hx ↦ ⟨(hG₁_sub hx).1, (hG₁_sub hx).2.1⟩) hv hsum
      (fun j ↦ (hz j).2) (fun j ↦ (hG₁_sub (hz j).1).2.2)

/-- **Kernel stick-breaking law for the directing random measure of an MVPS**:
if `X` is an $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space with $\nu$-a.e. total
replacement mass $m > 0$ and `normalizeKernel R` agreeing $\nu$-a.e. with a $\nu$-a.e. proper
regular conditional distribution $\kappa$ of $\nu$ given $\mathcal{G} \le \mathcal{X}$, then any
directing random measure $\tilde{P}$ has the law of
`kernelStickBreakingMeasure (normalizeKernel R)` under `sethuramanSampleLaw ((θ / m) • ν)`. -/
theorem IsMVPS.hasLaw_directing_kernelStickBreakingMeasure [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν)
    (hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = Measure.dirac x A)
    (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)).map
        (fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2)) P :=
  (coupled_kds_stickBreaking_and_tv h hm_pos hm h𝒢 hκ hprop hRκ hdir).1

/-- `IdentDistrib` companion to `IsMVPS.hasLaw_directing_kernelStickBreakingMeasure`. -/
theorem IsMVPS.identDistrib_directing_kernelStickBreakingMeasure [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ m : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hm_pos : 0 < m) (hm : ∀ᵐ x ∂ν, (R x).real Set.univ = m)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν)
    (hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = Measure.dirac x A)
    (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    IdentDistrib (fun ω ↦ (P_tilde ω : Measure 𝕏))
      (fun p ↦ kernelStickBreakingMeasure (normalizeKernel R) p.1 p.2) P
      (ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal (θ / m) • ν)) :=
  ⟨(measurable_subtype_coe.comp hdir.measurable_directing).aemeasurable,
    (measurable_kernelStickBreakingMeasure (normalizeKernel R)).aemeasurable,
    (h.hasLaw_directing_kernelStickBreakingMeasure hm_pos hm h𝒢 hκ hprop hRκ hdir).map_eq⟩

/-- **Almost-sure total-variation predictive convergence for proper-RCD MVPSs**:
for any balanced $\mathrm{MVPS}(\theta, \nu, R)$ on a standard Borel space whose normalized
replacement kernel agrees $\nu$-a.e. with a $\nu$-a.e. proper regular conditional distribution
$\kappa$ of $\nu$ given $\mathcal{G} \le \mathcal{X}$, the predictive kernels converge almost
surely in `tvSupDist` to any directing random probability measure $\tilde{P}$. -/
theorem IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏} {R : Kernel 𝕏 𝕏}
    (h : IsMVPS P X θ ν R) (hbal : IsBalancedKernel ν R)
    (h𝒢 : 𝒢 ≤ m𝕏) {κ : Kernel[𝒢, m𝕏] 𝕏 𝕏}
    (hκ : ProbabilityTheory.IsRegularCondDist 𝒢 id κ ν)
    (hprop : ∀ᵐ x ∂ν, ∀ A : Set 𝕏, MeasurableSet[𝒢] A → κ x A = Measure.dirac x A)
    (hRκ : ∀ᵐ x ∂ν, normalizeKernel R x = κ x)
    {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν R n (prefixTuple X n ω))
      (P_tilde ω : Measure 𝕏)) atTop (nhds 0) := by
  rcases isBalancedKernel_iff.mp hbal with ⟨m, hm_pos, hm⟩
  exact (coupled_kds_stickBreaking_and_tv h hm_pos hm h𝒢 hκ hprop hRκ hdir).2

/-- **Sethuraman stick-breaking law for a Pólya sequence**: for any
$\mathrm{MVPS}(\theta, \nu, \mathrm{Kernel.id})$ on a standard Borel space, any directing random
measure $\tilde{P}$ has the law of `sethuramanMeasure` under `sethuramanSampleLaw (θ • ν)`. -/
theorem IsMVPS.hasLaw_directing_sethuramanMeasure_polya [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    (h : IsMVPS P X θ ν Kernel.id) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    HasLaw (fun ω ↦ (P_tilde ω : Measure 𝕏))
      ((ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal θ • ν)).map
        (fun p ↦ ProbabilityTheory.sethuramanMeasure p.1 p.2)) P := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hlaw := h.hasLaw_directing_kernelStickBreakingMeasure one_pos
    (Eventually.of_forall fun _ ↦ by simp [Kernel.id_apply]) le_rfl (isRegularCondDist_id ν)
    (Eventually.of_forall fun _ _ _ ↦ by rw [Kernel.id_apply])
    (Eventually.of_forall fun _ ↦ by rw [normalizeKernel_eq_self]) hdir
  have hfn : (fun p : (ℕ → ℝ) × (ℕ → 𝕏) ↦
      kernelStickBreakingMeasure (normalizeKernel (Kernel.id : Kernel 𝕏 𝕏)) p.1 p.2) =
      fun p ↦ ProbabilityTheory.sethuramanMeasure p.1 p.2 := by
    ext p B hB
    rw [show normalizeKernel (Kernel.id : Kernel 𝕏 𝕏) = Kernel.id by
      ext; rw [normalizeKernel_eq_self], kernelStickBreakingMeasure_id_eq_sethuramanMeasure]
  simpa only [div_one, hfn] using hlaw

/-- `IdentDistrib` companion to `IsMVPS.hasLaw_directing_sethuramanMeasure_polya`. -/
theorem IsMVPS.identDistrib_directing_sethuramanMeasure_polya [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    (h : IsMVPS P X θ ν Kernel.id) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    IdentDistrib (fun ω ↦ (P_tilde ω : Measure 𝕏))
      (fun p ↦ ProbabilityTheory.sethuramanMeasure p.1 p.2) P
      (ProbabilityTheory.sethuramanSampleLaw (ENNReal.ofReal θ • ν)) :=
  ⟨(measurable_subtype_coe.comp hdir.measurable_directing).aemeasurable,
    ProbabilityTheory.measurable_sethuramanMeasure.aemeasurable,
    (h.hasLaw_directing_sethuramanMeasure_polya hdir).map_eq⟩

/-- **Blackwell–MacQueen Dirichlet-process theorem**: for any
$\mathrm{MVPS}(\theta, \nu, \mathrm{Kernel.id})$ on a standard Borel space, any directing random
measure $\tilde{P}$ is a Dirichlet process with base measure $\theta \nu$. -/
theorem IsMVPS.isDirichletProcess_directing_polya [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    (h : IsMVPS P X θ ν Kernel.id) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ProbabilityTheory.IsDirichletProcess P (fun ω ↦ (P_tilde ω : Measure 𝕏))
      (ENNReal.ofReal θ • ν) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  have hα0 : (ENNReal.ofReal θ • ν) Set.univ ≠ 0 := by
    simp [(ENNReal.ofReal_pos.mpr h.theta_pos).ne']
  exact (ProbabilityTheory.isDirichletProcess_canonical_sethuramanMeasure hα0
    (by simp [ENNReal.ofReal_lt_top])).of_identDistrib
    (measurable_subtype_coe.comp hdir.measurable_directing)
    (h.identDistrib_directing_sethuramanMeasure_polya hdir).symm

/-- **Almost-sure total-variation predictive convergence for a Pólya sequence**. -/
theorem IsMVPS.ae_tendsto_tvSupDist_mvpsPredictiveKernel_polya [StandardBorelSpace 𝕏]
    {P : Measure Ω} {X : ℕ → Ω → 𝕏} {θ : ℝ} {ν : Measure 𝕏}
    (h : IsMVPS P X θ ν Kernel.id) {P_tilde : Ω → ProbabilityMeasure 𝕏}
    (hdir : TauCeti.Probability.ConditionallyIIDWith P X P_tilde) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ tvSupDist (mvpsPredictiveKernel θ ν Kernel.id n (prefixTuple X n ω))
      (P_tilde ω : Measure 𝕏)) atTop (nhds 0) := by
  have : IsProbabilityMeasure ν := h.isProbabilityMeasure_base
  exact h.ae_tendsto_tvSupDist_mvpsPredictiveKernel
    (isBalancedKernel_iff.mpr ⟨1, one_pos, Eventually.of_forall fun _ ↦ by simp [Kernel.id_apply]⟩)
    le_rfl (isRegularCondDist_id ν) (Eventually.of_forall fun _ _ _ ↦ by rw [Kernel.id_apply])
    (Eventually.of_forall fun _ ↦ by rw [normalizeKernel_eq_self]) hdir

end GeneralStickBreakingLimit

end Papers.arxiv_2305_10083
