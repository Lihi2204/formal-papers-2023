module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sophie Grivaux, Étienne Matheron, Quentin Menet,
"Orthogonality of invariant measures for weighted shifts", arXiv:2312.13920 (v1),
https://arxiv.org/abs/2312.13920. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2312_13920.Defs

import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import TauCeti.Probability.Ergodic.BernoulliShift
import TauCeti.Probability.Independence.InfinitePi

/-!
# Invariant Product Measures for Weighted Shifts

Shift-invariant product probability measures on $\mathbb{K}^{\mathbb{N}}$ and on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$, $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$)
for Section 5.1 of Grivaux, Matheron, and Menet (*arXiv:2312.13920v1*) under standard Lean axioms.

## Main declarations

- `measurePreserving_subtype_iff`, `isInvariantProbMeasure_subtype_iff`,
  `measurePreserving_weightedShiftSeq_iff_weightedShiftCLM`,
  `measurePreserving_weightedShiftCLM_iff_of_comap`: invariance equivalence between a Borel map
  and its restriction to an invariant full-measure Borel subset, specialized to $\ell_p$.
- `shiftInvariantFactor`, `shiftInvariantProduct`,
  `measurePreserving_weightedShiftSeq_shiftInvariantProduct`,
  `measurePreserving_weightedShiftSeq_infinitePi_iff`,
  `measurePreserving_weightedShiftSeq_infinitePi_iff_apply`,
  `IsWeightSeq.measurePreserving_weightedShiftSeq_infinitePi_iff`: canonical shift-invariant
  product family and marginal characterization.
- `shiftInvariantFactor_withDensity`, `shiftInvariantFactor_withDensity_real`,
  `shiftInvariantFactor_withDensity_complex`,
  `measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff`,
  `IsWeightSeq.measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff`: Lebesgue density
  formula on `RCLike` scalar fields.
- `infinitePi_lpSet_eq_one_of_lintegral_lt_top`, `infinitePi_lpSet_eq_one_of_integrable`,
  `IsWeightSeq.infinitePi_lpSet_eq_one`, `shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top`,
  `shiftInvariantProduct_lpSet_eq_one_of_integrable`: $p$-th moment and weight-product summability
  criteria for charging $\ell_p$.
- `isOpenPosMeasure_comap_lpCoe_infinitePi`, `ergodic_weightedShiftSeq_shiftInvariantProduct`,
  `isOpenPosMeasure_and_ergodic_weightedShiftCLM_of_infinitePi`,
  `isOpenPosMeasure_and_ergodic_of_isProductMeasureOnLp`: full support and ergodicity on $\ell_p$.

## Source correspondence

Corresponds to `Orthogonal-Shifts-Grivaux-Matheron-Menet.tex`
(`arXiv:2312.13920v1`), Section 5.1 (lines 667–737):

- Section 5.1 restriction-invariance fact (lines 678–684): `measurePreserving_subtype_iff`,
  `measurePreserving_weightedShiftSeq_iff_weightedShiftCLM`.
- Section 5.1, `\label{invar}` (lines 688–712): `shiftInvariantFactor`, `shiftInvariantProduct`,
  `measurePreserving_weightedShiftSeq_infinitePi_iff`,
  `measurePreserving_weightedShiftSeq_infinitePi_iff_apply`.
- Section 5.1 Lebesgue density corollary (lines 714–718): `shiftInvariantFactor_withDensity`,
  `measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff`.
- Section 5.1, `\label{charge}` (lines 720–730): `infinitePi_lpSet_eq_one_of_lintegral_lt_top`,
  `infinitePi_lpSet_eq_one_of_integrable`.
- Section 5.1, `\label{ergprod}` (lines 733–737):
  `isOpenPosMeasure_and_ergodic_weightedShiftCLM_of_infinitePi`,
  `isOpenPosMeasure_and_ergodic_of_isProductMeasureOnLp`.

## Formalization notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2312_13920

/-! ### 1. Restriction-Invariance on Full-Measure Subsets and $\ell_p$ -/

section SubtypeAndLpRestriction

private lemma map_comap_eq_self_of_compl_range_null {Y Ω : Type*} [MeasurableSpace Y]
    [MeasurableSpace Ω] {i : Y → Ω} (hi : MeasurableEmbedding i) {μ : Measure Ω}
    (hμ : μ (range i)ᶜ = 0) : (μ.comap i).map i = μ := by
  rw [hi.map_comap]
  exact Measure.restrict_eq_self_of_ae_mem hμ

private lemma measurePreserving_iff_comap_of_measurableEmbedding {Y Ω : Type*} [MeasurableSpace Y]
    [MeasurableSpace Ω] {i : Y → Ω} (hi : MeasurableEmbedding i) {μ : Measure Ω}
    (hμ : μ (range i)ᶜ = 0) {f : Y → Y} {T : Ω → Ω} (hT : Measurable T)
    (hcomm : ∀ y, i (f y) = T (i y)) :
    MeasurePreserving T μ μ ↔ MeasurePreserving f (μ.comap i) (μ.comap i) := by
  have hcomp_eq : i ∘ f = T ∘ i := funext hcomm
  have hf : Measurable f := hi.measurable_comp_iff.mp (hcomp_eq ▸ hT.comp hi.measurable)
  have hmap : (μ.comap i).map i = μ := map_comap_eq_self_of_compl_range_null hi hμ
  refine ⟨fun hmp ↦ ⟨hf, ?_⟩, fun hmp ↦ ⟨hT, ?_⟩⟩
  · rw [← hi.comap_map ((μ.comap i).map f), Measure.map_map hi.measurable hf, hcomp_eq,
      ← Measure.map_map hT hi.measurable, hmap, hmp.map_eq]
  · rw [← hmap, Measure.map_map hT hi.measurable, ← hcomp_eq,
      ← Measure.map_map hi.measurable hf, hmp.map_eq]

private lemma ergodic_iff_comap_of_measurableEmbedding {Y Ω : Type*} [MeasurableSpace Y]
    [MeasurableSpace Ω] {i : Y → Ω} (hi : MeasurableEmbedding i) {μ : Measure Ω}
    (hμ : μ (range i)ᶜ = 0) {f : Y → Y} {T : Ω → Ω} (hT : Measurable T)
    (hcomm : ∀ y, i (f y) = T (i y)) :
    Ergodic T μ ↔ Ergodic f (μ.comap i) := by
  have hmp_i : MeasurePreserving i (μ.comap i) μ :=
    ⟨hi.measurable, map_comap_eq_self_of_compl_range_null hi hμ⟩
  refine ⟨fun hT_erg ↦ ?_, fun hf_erg ↦ hmp_i.ergodic_of_ergodic_semiconj hf_erg hT hcomm⟩
  have hmp_f : MeasurePreserving f (μ.comap i) (μ.comap i) :=
    (measurePreserving_iff_comap_of_measurableEmbedding hi hμ hT hcomm).mp
      hT_erg.toMeasurePreserving
  refine Ergodic.of_preimage_eq hmp_f fun s hs hfs ↦ ?_
  let t : Set Ω := i '' s
  have ht : MeasurableSet t := hi.measurableSet_image.mpr hs
  have hy_iff : ∀ y, f y ∈ s ↔ y ∈ s := fun y ↦ by
    simpa only [mem_preimage] using Set.ext_iff.mp hfs y
  have hpre1 : i ⁻¹' (T ⁻¹' t \ t) = ∅ := by
    ext y
    simp only [t, mem_preimage, Set.mem_sdiff, hi.injective.mem_set_image, ← hcomm y, hy_iff y,
      and_not_self_iff, mem_empty_iff_false]
  have hpre2 : i ⁻¹' (t \ T ⁻¹' t) = ∅ := by
    ext y
    simp only [t, mem_preimage, Set.mem_sdiff, hi.injective.mem_set_image, ← hcomm y, hy_iff y,
      and_not_self_iff, mem_empty_iff_false]
  have hae : T ⁻¹' t =ᵐ[μ] t := by
    rw [ae_eq_set, ← hmp_i.map_eq, Measure.map_apply hi.measurable ((ht.preimage hT).diff ht),
      Measure.map_apply hi.measurable (ht.diff (ht.preimage hT)), hpre1, hpre2, measure_empty]
    exact ⟨rfl, rfl⟩
  have hconst := hT_erg.aeconst_set ht.nullMeasurableSet hae
  rwa [← hmp_i.aeconst_preimage ht.nullMeasurableSet, hi.injective.preimage_image] at hconst

/-- If $\mu$ is a probability measure on $\Omega$ giving mass $1$ to a measurable subset $X$ and
$T : \Omega \to \Omega$ is measurable with $T(X) \subseteq X$, then $T$ preserves $\mu$ if and only
if $T|_X$ preserves $\mu.\mathrm{comap}(\mathrm{val})$. -/
theorem measurePreserving_subtype_iff {Ω : Type*} [MeasurableSpace Ω] {X : Set Ω}
    (hX : MeasurableSet X) {μ : Measure Ω} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {T : Ω → Ω} (hT : Measurable T) (hMaps : MapsTo T X X) :
    MeasurePreserving T μ μ ↔
      MeasurePreserving (hMaps.restrict T X X) (μ.comap Subtype.val) (μ.comap Subtype.val) := by
  have hcompl : μ (range (Subtype.val : X → Ω))ᶜ = 0 := by
    rw [Subtype.range_coe, measure_compl hX (measure_ne_top μ _), measure_univ, hμX, tsub_self]
  exact measurePreserving_iff_comap_of_measurableEmbedding
    (MeasurableEmbedding.subtype_coe hX) hcompl hT fun _ ↦ rfl

/-- `IsInvariantProbMeasure` equivalence between $T : \Omega \to \Omega$ and $T|_X$ on a
$T$-invariant measurable subset $X$ with $\mu(X) = 1$. -/
theorem isInvariantProbMeasure_subtype_iff {Ω : Type*} [MeasurableSpace Ω] {X : Set Ω}
    (hX : MeasurableSet X) {μ : Measure Ω} [IsProbabilityMeasure μ] (hμX : μ X = 1)
    {T : Ω → Ω} (hT : Measurable T) (hMaps : MapsTo T X X) :
    IsInvariantProbMeasure T μ ↔
      IsInvariantProbMeasure (hMaps.restrict T X X) (μ.comap Subtype.val) := by
  have hprob : IsProbabilityMeasure (μ.comap (Subtype.val : X → Ω)) :=
    ⟨by rw [(MeasurableEmbedding.subtype_coe hX).comap_apply, image_univ, Subtype.range_coe, hμX]⟩
  simp only [isInvariantProbMeasure_iff, measurePreserving_subtype_iff hX hμX hT hMaps]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hprob, h⟩, fun ⟨_, h⟩ ↦ ⟨inferInstance, h⟩⟩

/-- For $1 \le p < \infty$ and a probability measure $\mu$ on $\mathbb{K}^{\mathbb{N}}$ with
$\mu(\ell_p) = 1$, invariance of $\mu$ under `weightedShiftSeq w` is equivalent to invariance of
its pullback to $\ell_p$ under `weightedShiftCLM w hw`. -/
theorem measurePreserving_weightedShiftSeq_iff_weightedShiftCLM {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {μ : Measure (ℕ → 𝕜)} [IsProbabilityMeasure μ] (hμ : μ (lpSet 𝕜 p) = 1) :
    MeasurePreserving (weightedShiftSeq w) μ μ ↔
      MeasurePreserving (weightedShiftCLM (p := p) w hw)
        (μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))
        (μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) := by
  have hcompl : μ (range (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))ᶜ = 0 := by
    rw [range_lpCoe, measure_compl (measurableSet_lpSet hp_top) (measure_ne_top μ _),
      measure_univ, hμ, tsub_self]
  exact measurePreserving_iff_comap_of_measurableEmbedding (measurableEmbedding_lpCoe hp_top)
    hcompl (measurable_weightedShiftSeq w) (coe_weightedShiftCLM w hw)

/-- Pullback form of `measurePreserving_weightedShiftSeq_iff_weightedShiftCLM` for an explicit
measure $m = \mu.\mathrm{comap}(\mathrm{coe})$ on $\ell_p$. -/
theorem measurePreserving_weightedShiftCLM_iff_of_comap {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {μ : Measure (ℕ → 𝕜)} [IsProbabilityMeasure μ] (hμ : μ (lpSet 𝕜 p) = 1)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : m = μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) :
    MeasurePreserving (weightedShiftCLM (p := p) w hw) m m ↔
      MeasurePreserving (weightedShiftSeq w) μ μ := by
  subst hm
  exact (measurePreserving_weightedShiftSeq_iff_weightedShiftCLM hp_top hw hμ).symm

/-- `IsInvariantProbMeasure` equivalence between `weightedShiftCLM w hw` on $\ell_p$ and
`weightedShiftSeq w` on $\mathbb{K}^{\mathbb{N}}$ when $m = \mu.\mathrm{comap}(\mathrm{coe})$. -/
theorem isInvariantProbMeasure_weightedShiftCLM_iff_of_comap {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {μ : Measure (ℕ → 𝕜)} [IsProbabilityMeasure μ] (hμ : μ (lpSet 𝕜 p) = 1)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : m = μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) :
    IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m ↔
      IsInvariantProbMeasure (weightedShiftSeq w) μ := by
  subst hm
  have hprob : IsProbabilityMeasure (μ.comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))) :=
    ⟨by rw [(measurableEmbedding_lpCoe hp_top).comap_apply, image_univ, range_lpCoe, hμ]⟩
  simp only [isInvariantProbMeasure_iff,
    measurePreserving_weightedShiftSeq_iff_weightedShiftCLM hp_top hw hμ]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨inferInstance, h⟩, fun ⟨_, h⟩ ↦ ⟨hprob, h⟩⟩

end SubtypeAndLpRestriction

/-! ### 2. Canonical Shift-Invariant Product Family and Characterization -/

section ShiftInvariantProduct

/-- The $n$-th rescaled marginal $\mu_n = \mu_0.\mathrm{map}(t \mapsto (w_0 \cdots w_{n-1})^{-1} t)$
associated with a scalar sequence $w$ and an initial measure $\mu_0$ on $\mathbb{K}$. -/
def shiftInvariantFactor {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    (w : ℕ → 𝕜) (μ₀ : Measure 𝕜) (n : ℕ) : Measure 𝕜 :=
  μ₀.map (fun t ↦ (weightProd w n)⁻¹ * t)

lemma shiftInvariantFactor_def {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    (w : ℕ → 𝕜) (μ₀ : Measure 𝕜) (n : ℕ) :
    shiftInvariantFactor w μ₀ n = μ₀.map (fun t ↦ (weightProd w n)⁻¹ * t) := rfl

@[simp, grind =] theorem shiftInvariantFactor_zero {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    (w : ℕ → 𝕜) (μ₀ : Measure 𝕜) : shiftInvariantFactor w μ₀ 0 = μ₀ := by
  have hid : (fun t : 𝕜 ↦ (weightProd w 0)⁻¹ * t) = id := funext fun t ↦ by simp
  rw [shiftInvariantFactor_def, hid, Measure.map_id]

/-- Infinite product measure $\bigotimes_{n \ge 0} \mu_n$ on $\mathbb{K}^{\mathbb{N}}$ with factors
`shiftInvariantFactor w μ₀ n`. -/
def shiftInvariantProduct {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    (w : ℕ → 𝕜) (μ₀ : Measure 𝕜) : Measure (ℕ → 𝕜) :=
  Measure.infinitePi (shiftInvariantFactor w μ₀)

lemma shiftInvariantProduct_def {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜]
    (w : ℕ → 𝕜) (μ₀ : Measure 𝕜) :
    shiftInvariantProduct w μ₀ = Measure.infinitePi (shiftInvariantFactor w μ₀) := rfl

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

private lemma measurable_const_mul_field (c : 𝕜) : Measurable (fun t : 𝕜 ↦ c * t) :=
  (continuous_const.mul continuous_id).measurable

/-- Each factor `shiftInvariantFactor w μ₀ n` of a probability measure $\mu_0$ is a probability
measure. -/
instance instIsProbabilityMeasureShiftInvariantFactor (w : ℕ → 𝕜) (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] (n : ℕ) : IsProbabilityMeasure (shiftInvariantFactor w μ₀ n) :=
  ⟨by rw [shiftInvariantFactor_def, Measure.map_apply (measurable_const_mul_field _) .univ,
    preimage_univ, measure_univ]⟩

/-- `shiftInvariantProduct w μ₀` is a probability measure whenever $\mu_0$ is a probability
measure. -/
instance instIsProbabilityMeasureShiftInvariantProduct (w : ℕ → 𝕜) (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] : IsProbabilityMeasure (shiftInvariantProduct w μ₀) := by
  rw [shiftInvariantProduct_def]
  infer_instance

theorem shiftInvariantFactor_apply_preimage (w : ℕ → 𝕜) (μ₀ : Measure 𝕜) (n : ℕ) {A : Set 𝕜}
    (hA : MeasurableSet A) :
    shiftInvariantFactor w μ₀ n A = μ₀ ((fun t ↦ (weightProd w n)⁻¹ * t) ⁻¹' A) :=
  Measure.map_apply (measurable_const_mul_field _) hA

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private lemma inv_mul_preimage_eq_mul_image {c : 𝕜} (hc : c ≠ 0) (A : Set 𝕜) :
    (fun t : 𝕜 ↦ c⁻¹ * t) ⁻¹' A = (fun t : 𝕜 ↦ c * t) '' A := by
  ext t
  simp only [mem_preimage, mem_image]
  exact ⟨fun ht ↦ ⟨c⁻¹ * t, ht, mul_inv_cancel_left₀ hc t⟩,
    fun ⟨s, hs, hts⟩ ↦ hts ▸ (inv_mul_cancel_left₀ hc s).symm ▸ hs⟩

/-- For nonzero scalars $w_k \ne 0$, `shiftInvariantFactor w μ₀ n A` equals
$\mu_0(w_0 \cdots w_{n-1} A)$ on every Borel set $A \subseteq \mathbb{K}$. -/
theorem shiftInvariantFactor_apply {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) (μ₀ : Measure 𝕜) (n : ℕ)
    {A : Set 𝕜} (hA : MeasurableSet A) :
    shiftInvariantFactor w μ₀ n A = μ₀ ((fun t ↦ weightProd w n * t) '' A) := by
  rw [shiftInvariantFactor_apply_preimage w μ₀ n hA,
    inv_mul_preimage_eq_mul_image (weightProd_ne_zero fun k _ ↦ hw k) A]

private def scaleSeqMeasurableEquiv (w : ℕ → 𝕜) (hw : ∀ n, w n ≠ 0) : (ℕ → 𝕜) ≃ᵐ (ℕ → 𝕜) where
  toFun ξ n := (weightProd w n)⁻¹ * ξ n
  invFun x n := weightProd w n * x n
  left_inv ξ := by
    ext n; exact mul_inv_cancel_left₀ (weightProd_ne_zero fun k _ ↦ hw k) (ξ n)
  right_inv x := by
    ext n; exact inv_mul_cancel_left₀ (weightProd_ne_zero fun k _ ↦ hw k) (x n)
  measurable_toFun := measurable_pi_iff.mpr fun n ↦
    (measurable_const_mul_field _).comp (measurable_pi_apply n)
  measurable_invFun := measurable_pi_iff.mpr fun n ↦
    (measurable_const_mul_field _).comp (measurable_pi_apply n)

private lemma measurePreserving_scaleSeqMeasurableEquiv {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] :
    MeasurePreserving (scaleSeqMeasurableEquiv w hw)
      (Measure.infinitePi fun _ : ℕ ↦ μ₀) (shiftInvariantProduct w μ₀) := by
  refine ⟨(scaleSeqMeasurableEquiv w hw).measurable, ?_⟩
  change (Measure.infinitePi fun _ : ℕ ↦ μ₀).map (fun ξ n ↦ (weightProd w n)⁻¹ * ξ n) =
    Measure.infinitePi (shiftInvariantFactor w μ₀)
  exact Measure.infinitePi_map_pi (μ := fun _ : ℕ ↦ μ₀) fun _ ↦ measurable_const_mul_field _

private lemma semiconj_scaleSeqMeasurableEquiv {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) :
    Function.Semiconj (scaleSeqMeasurableEquiv w hw)
      (TauCeti.Probability.shift 𝕜) (weightedShiftSeq w) := by
  intro ξ
  ext k
  have hwk : w k ≠ 0 := hw k
  have hpk : weightProd w k ≠ 0 := weightProd_ne_zero fun j _ ↦ hw j
  change (weightProd w k)⁻¹ * TauCeti.Probability.shift 𝕜 ξ k =
    w k * ((weightProd w (k + 1))⁻¹ * ξ (k + 1))
  rw [TauCeti.Probability.shift_apply, weightProd_succ]
  field_simp

/-- For any sequence of nonzero scalars $w$ and probability measure $\mu_0$ on $\mathbb{K}$,
`shiftInvariantProduct w μ₀` is invariant under `weightedShiftSeq w`. -/
theorem measurePreserving_weightedShiftSeq_shiftInvariantProduct {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] :
    MeasurePreserving (weightedShiftSeq w) (shiftInvariantProduct w μ₀)
      (shiftInvariantProduct w μ₀) := by
  have hshift_eq : TauCeti.Probability.shift 𝕜 = fun (x : ℕ → 𝕜) (n : ℕ) ↦ x (n + 1) :=
    funext fun x ↦ funext fun n ↦ TauCeti.Probability.shift_apply x n
  have hmp_shift : MeasurePreserving (TauCeti.Probability.shift 𝕜)
      (Measure.infinitePi fun _ : ℕ ↦ μ₀) (Measure.infinitePi fun _ : ℕ ↦ μ₀) :=
    ⟨TauCeti.Probability.measurable_shift, hshift_eq ▸
      Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ₀) (add_left_injective 1)⟩
  exact (measurePreserving_scaleSeqMeasurableEquiv hw μ₀).of_semiconj hmp_shift
    (semiconj_scaleSeqMeasurableEquiv hw) (measurable_weightedShiftSeq w)

/-- `shiftInvariantProduct w μ₀` is a `weightedShiftSeq w`-invariant probability measure whenever
all $w_n$ are nonzero and $\mu_0$ is a probability measure. -/
theorem isInvariantProbMeasure_weightedShiftSeq_shiftInvariantProduct {w : ℕ → 𝕜}
    (hw : ∀ n, w n ≠ 0) (μ₀ : Measure 𝕜) [IsProbabilityMeasure μ₀] :
    IsInvariantProbMeasure (weightedShiftSeq w) (shiftInvariantProduct w μ₀) :=
  ⟨inferInstance, measurePreserving_weightedShiftSeq_shiftInvariantProduct hw μ₀⟩

/-- Characterization of shift-invariant infinite product probability measures on
$\mathbb{K}^{\mathbb{N}}$: for any sequence of nonzero scalars $w$, $\bigotimes_{n \ge 0} \mu_n$ is
`weightedShiftSeq w`-invariant if and only if each marginal $\mu_n$ is the pushforward of $\mu_0$
under $t \mapsto (w_0 \cdots w_{n-1})^{-1} t$. -/
theorem measurePreserving_weightedShiftSeq_infinitePi_iff {μ : ℕ → Measure 𝕜}
    [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) :
    MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ) ↔
      ∀ n : ℕ, μ n = (μ 0).map (fun t ↦ (weightProd w n)⁻¹ * t) := by
  constructor
  · intro hmp
    have hstep : ∀ k : ℕ, μ (k + 1) = (μ k).map (fun t ↦ (w k)⁻¹ * t) := fun k ↦ by
      have heval : ((Measure.infinitePi μ).map (weightedShiftSeq w)).map (fun x ↦ x k) =
          (Measure.infinitePi μ).map (fun x ↦ x k) := by rw [hmp.map_eq]
      rw [Measure.infinitePi_map_eval, Measure.map_map (measurable_pi_apply k) hmp.measurable]
        at heval
      have hcomp : (fun x : ℕ → 𝕜 ↦ x k) ∘ weightedShiftSeq w =
          (fun t : 𝕜 ↦ w k * t) ∘ (fun x : ℕ → 𝕜 ↦ x (k + 1)) := rfl
      rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
        Measure.infinitePi_map_eval] at heval
      have hinv := congrArg (fun ν : Measure 𝕜 ↦ ν.map (fun t ↦ (w k)⁻¹ * t)) heval
      rw [Measure.map_map (measurable_const_mul_field _) (measurable_const_mul_field _)] at hinv
      have hid : (fun t : 𝕜 ↦ (w k)⁻¹ * t) ∘ (fun t : 𝕜 ↦ w k * t) = id :=
        funext fun t ↦ inv_mul_cancel_left₀ (hw k) t
      rwa [hid, Measure.map_id] at hinv
    intro n
    induction n with
    | zero => exact (shiftInvariantFactor_zero w (μ 0)).symm
    | succ n ih =>
      rw [hstep n, ih,
        Measure.map_map (measurable_const_mul_field _) (measurable_const_mul_field _)]
      congr 1; ext t
      rw [Function.comp_apply, ← mul_assoc, weightProd_succ, mul_inv, mul_comm (w n)⁻¹]
  · intro hfactors
    have heq : Measure.infinitePi μ = shiftInvariantProduct w (μ 0) := by
      rw [shiftInvariantProduct_def]; congr 1; exact funext hfactors
    rw [heq]
    exact measurePreserving_weightedShiftSeq_shiftInvariantProduct hw (μ 0)

/-- Equivalent equality-of-measures form: $\bigotimes_{n \ge 0} \mu_n$ is `weightedShiftSeq w`
invariant if and only if $\bigotimes_{n \ge 0} \mu_n = \mathrm{shiftInvariantProduct}\ w\ (\mu_0)$.
-/
theorem measurePreserving_weightedShiftSeq_infinitePi_iff_eq_shiftInvariantProduct
    {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) :
    MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ) ↔
      Measure.infinitePi μ = shiftInvariantProduct w (μ 0) := by
  rw [measurePreserving_weightedShiftSeq_infinitePi_iff hw]
  refine ⟨fun h ↦ ?_, fun h n ↦ ?_⟩
  · rw [shiftInvariantProduct_def]; congr 1; exact funext h
  · have heval := congrArg (fun ν : Measure (ℕ → 𝕜) ↦ ν.map (fun x ↦ x n)) h
    simpa only [shiftInvariantProduct_def, Measure.infinitePi_map_eval, shiftInvariantFactor_def]
      using heval

/-- Borel-set evaluation form: $\bigotimes_{n \ge 0} \mu_n$ is `weightedShiftSeq w`-invariant if
and only if $\mu_n(A) = \mu_0(w_0 \cdots w_{n-1} A)$ for every $n \in \mathbb{N}$ and Borel set
$A \subseteq \mathbb{K}$. -/
theorem measurePreserving_weightedShiftSeq_infinitePi_iff_apply {μ : ℕ → Measure 𝕜}
    [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) :
    MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ) ↔
      ∀ n : ℕ, ∀ A : Set 𝕜, MeasurableSet A → μ n A = μ 0 ((fun t ↦ weightProd w n * t) '' A) := by
  rw [measurePreserving_weightedShiftSeq_infinitePi_iff hw]
  refine ⟨fun h n A hA ↦ ?_, fun h n ↦ Measure.ext fun A hA ↦ ?_⟩
  · rw [h n, ← shiftInvariantFactor_def, shiftInvariantFactor_apply hw (μ 0) n hA]
  · rw [h n A hA, ← shiftInvariantFactor_apply hw (μ 0) n hA, shiftInvariantFactor_def]

/-- Specialization of `measurePreserving_weightedShiftSeq_infinitePi_iff` to `IsWeightSeq w`. -/
theorem IsWeightSeq.measurePreserving_weightedShiftSeq_infinitePi_iff {μ : ℕ → Measure 𝕜}
    [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : IsWeightSeq w) :
    MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ) ↔
      ∀ n : ℕ, μ n = (μ 0).map (fun t ↦ (weightProd w n)⁻¹ * t) :=
  Papers.arxiv_2312_13920.measurePreserving_weightedShiftSeq_infinitePi_iff hw.ne_zero

end ShiftInvariantProduct

/-! ### 3. Lebesgue Density Formula on `RCLike` Scalar Fields -/

section LebesgueDensity

/-- If $\mu_0 = \mathrm{volume}.\mathrm{withDensity}(p_0)$ on an `RCLike` scalar field $\mathbb{K}$
($\dim_{\mathbb{R}} \mathbb{R} = 1$, $\dim_{\mathbb{R}} \mathbb{C} = 2$) and all $w_n$ are nonzero,
`shiftInvariantFactor w μ₀ n` has Lebesgue density
$t \mapsto \|w_0 \cdots w_{n-1}\|^{\dim_{\mathbb{R}} \mathbb{K}} p_0(w_0 \cdots w_{n-1} t)$. -/
theorem shiftInvariantFactor_withDensity {𝕜 : Type*} [RCLike 𝕜] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    {p₀ : 𝕜 → ℝ≥0∞} (hp₀ : Measurable p₀) (n : ℕ) :
    shiftInvariantFactor w ((volume : Measure 𝕜).withDensity p₀) n =
      (volume : Measure 𝕜).withDensity (fun t ↦
        ENNReal.ofReal (‖weightProd w n‖ ^ Module.finrank ℝ 𝕜) * p₀ (weightProd w n * t)) := by
  have hwp : weightProd w n ≠ 0 := weightProd_ne_zero fun k _ ↦ hw k
  let c : 𝕜 := (weightProd w n)⁻¹
  have hc : c ≠ 0 := inv_ne_zero hwp
  let f : 𝕜 ≃ᵐ 𝕜 := (Homeomorph.mulLeft₀ c hc).toMeasurableEquiv
  have hf_coe : (⇑f : 𝕜 → 𝕜) = (c • ·) := rfl
  rw [shiftInvariantFactor_def]
  change ((volume : Measure 𝕜).withDensity p₀).map f = _
  ext s hs
  rw [Measure.map_apply f.measurable hs, withDensity_apply _ (hs.preimage f.measurable),
    withDensity_apply _ hs]
  let g : 𝕜 → ℝ≥0∞ := fun y ↦ p₀ (f.symm y)
  have hg_meas : Measurable g := hp₀.comp f.symm.measurable
  have hjac : (‖c‖ ^ Module.finrank ℝ 𝕜)⁻¹ = ‖weightProd w n‖ ^ Module.finrank ℝ 𝕜 := by
    simp only [c, norm_inv, inv_pow, inv_inv]
  calc ∫⁻ t in f ⁻¹' s, p₀ t ∂volume
      = ∫⁻ t, s.indicator g (f t) ∂volume := by
        rw [← lintegral_indicator (hs.preimage f.measurable)]
        refine lintegral_congr fun t ↦ ?_
        by_cases hts : f t ∈ s
        · have ht_pre : t ∈ f ⁻¹' s := hts
          rw [indicator_of_mem ht_pre, indicator_of_mem hts]
          dsimp only [g]; rw [MeasurableEquiv.symm_apply_apply]
        · have ht_pre : t ∉ f ⁻¹' s := hts
          rw [indicator_of_notMem ht_pre, indicator_of_notMem hts]
    _ = ∫⁻ y, s.indicator g y ∂((volume : Measure 𝕜).map f) :=
        (lintegral_map (hg_meas.indicator hs) f.measurable).symm
    _ = ENNReal.ofReal (‖weightProd w n‖ ^ Module.finrank ℝ 𝕜) * ∫⁻ y in s, g y ∂volume := by
        rw [hf_coe, map_smul_volume_rclike hc, hjac, lintegral_smul_measure, smul_eq_mul,
          lintegral_indicator hs]
    _ = ∫⁻ y in s,
          ENNReal.ofReal (‖weightProd w n‖ ^ Module.finrank ℝ 𝕜) * p₀ (weightProd w n * y)
          ∂volume := by
        rw [← lintegral_const_mul _ hg_meas]
        refine setLIntegral_congr_fun hs fun y _ ↦ ?_
        dsimp only [g]
        have hsymm : f.symm y = weightProd w n * y := by
          change c⁻¹ * y = weightProd w n * y; rw [inv_inv]
        rw [hsymm]

/-- Real specialization ($\dim_{\mathbb{R}} \mathbb{R} = 1$) of
`shiftInvariantFactor_withDensity`. -/
theorem shiftInvariantFactor_withDensity_real {w : ℕ → ℝ} (hw : ∀ n, w n ≠ 0)
    {p₀ : ℝ → ℝ≥0∞} (hp₀ : Measurable p₀) (n : ℕ) :
    shiftInvariantFactor w ((volume : Measure ℝ).withDensity p₀) n =
      (volume : Measure ℝ).withDensity (fun t ↦
        ENNReal.ofReal ‖weightProd w n‖ * p₀ (weightProd w n * t)) := by
  simpa only [Module.finrank_self, pow_one] using shiftInvariantFactor_withDensity hw hp₀ n

/-- Complex specialization ($\dim_{\mathbb{R}} \mathbb{C} = 2$) of
`shiftInvariantFactor_withDensity`. -/
theorem shiftInvariantFactor_withDensity_complex {w : ℕ → ℂ} (hw : ∀ n, w n ≠ 0)
    {p₀ : ℂ → ℝ≥0∞} (hp₀ : Measurable p₀) (n : ℕ) :
    shiftInvariantFactor w ((volume : Measure ℂ).withDensity p₀) n =
      (volume : Measure ℂ).withDensity (fun t ↦
        ENNReal.ofReal (‖weightProd w n‖ ^ 2) * p₀ (weightProd w n * t)) := by
  simpa only [Complex.finrank_real_complex] using shiftInvariantFactor_withDensity hw hp₀ n

/-- Lebesgue density characterization of `weightedShiftSeq w`-invariant product probability
measures on $\mathbb{K}^{\mathbb{N}}$ when $\mu_0$ has density $p_0$ with respect to Lebesgue
measure on $\mathbb{K}$ ($\dim_{\mathbb{R}} \mathbb{R} = 1$, $\dim_{\mathbb{R}} \mathbb{C} = 2$).
-/
theorem measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff {𝕜 : Type*} [RCLike 𝕜]
    {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    {p₀ : 𝕜 → ℝ≥0∞} (hp₀ : Measurable p₀) (hμ₀ : μ 0 = (volume : Measure 𝕜).withDensity p₀) :
    MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ) ↔
      ∀ n : ℕ, μ n = (volume : Measure 𝕜).withDensity (fun t ↦
        ENNReal.ofReal (‖weightProd w n‖ ^ Module.finrank ℝ 𝕜) * p₀ (weightProd w n * t)) := by
  rw [measurePreserving_weightedShiftSeq_infinitePi_iff hw]
  refine forall_congr' fun n ↦ ?_
  rw [hμ₀, ← shiftInvariantFactor_def, shiftInvariantFactor_withDensity hw hp₀ n]

/-- Specialization of `measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff` to
`IsWeightSeq w`. -/
theorem IsWeightSeq.measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff
    {𝕜 : Type*} [RCLike 𝕜] {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)]
    {w : ℕ → 𝕜} (hw : IsWeightSeq w) {p₀ : 𝕜 → ℝ≥0∞} (hp₀ : Measurable p₀)
    (hμ₀ : μ 0 = (volume : Measure 𝕜).withDensity p₀) :
    MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ) ↔
      ∀ n : ℕ, μ n = (volume : Measure 𝕜).withDensity (fun t ↦
        ENNReal.ofReal (‖weightProd w n‖ ^ Module.finrank ℝ 𝕜) * p₀ (weightProd w n * t)) :=
  Papers.arxiv_2312_13920.measurePreserving_weightedShiftSeq_infinitePi_withDensity_iff
    hw.ne_zero hp₀ hμ₀

end LebesgueDensity

/-! ### 4. Moment-Summability Criterion for Charging $\ell_p$ -/

section ChargingLp

variable {𝕜 : Type*} [NormedField 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private lemma ofReal_norm_rpow_eq_enorm_rpow (t : 𝕜) {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal (‖t‖ ^ r) = ‖t‖ₑ ^ r := by
  rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg t) hr, ofReal_norm]

omit [MeasurableSpace 𝕜] [BorelSpace 𝕜] in
private lemma memℓp_of_tsum_enorm_rpow_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {x : ℕ → 𝕜} (hx : ∑' n : ℕ, ‖x n‖ₑ ^ p.toReal < ∞) : Memℓp x p := by
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  refine memℓp_gen <| summable_of_sum_le (fun _ ↦ by positivity)
    (c := (∑' n : ℕ, ‖x n‖ₑ ^ p.toReal).toReal) fun s ↦ ?_
  have hle : ENNReal.ofReal (∑ n ∈ s, ‖x n‖ ^ p.toReal) ≤ ∑' n : ℕ, ‖x n‖ₑ ^ p.toReal := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp_rw [ofReal_norm_rpow_eq_enorm_rpow _ hp.le]
    exact sum_le_tsum s
  have htr := ENNReal.toReal_mono hx.ne hle
  rwa [ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ ↦ by positivity)] at htr

/-- If $\mu = \bigotimes_{n \ge 0} \mu_n$ is a `weightedShiftSeq w`-invariant product probability
measure with nonzero $w_n$, $\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$, and
$\int \|t\|_{\mathrm{e}}^p \, d\mu_0(t) < \infty$ ($1 \le p < \infty$), then $\mu(\ell_p) = 1$. -/
theorem infinitePi_lpSet_eq_one_of_lintegral_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    (hmp : MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ))
    (hmom : ∫⁻ t : 𝕜, ‖t‖ₑ ^ p.toReal ∂(μ 0) < ∞) :
    Measure.infinitePi μ (lpSet 𝕜 p) = 1 := by
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hfactors := (measurePreserving_weightedShiftSeq_infinitePi_iff hw).mp hmp
  have hmeas_term : ∀ n : ℕ, Measurable (fun x : ℕ → 𝕜 ↦ ‖x n‖ₑ ^ p.toReal) := fun n ↦
    (measurable_pi_apply n).eNorm.pow_const p.toReal
  have hmeas_fn : Measurable (fun t : 𝕜 ↦ ‖t‖ₑ ^ p.toReal) :=
    measurable_id.eNorm.pow_const p.toReal
  have hcoord : ∀ n : ℕ, ∫⁻ x : ℕ → 𝕜, ‖x n‖ₑ ^ p.toReal ∂(Measure.infinitePi μ) =
      ENNReal.ofReal (1 / ‖weightProd w n‖ ^ p.toReal) * ∫⁻ s : 𝕜, ‖s‖ₑ ^ p.toReal ∂(μ 0) := by
    intro n
    have hwp_pos : 0 < ‖weightProd w n‖ := norm_pos_iff.mpr (weightProd_ne_zero fun k _ ↦ hw k)
    calc ∫⁻ x : ℕ → 𝕜, ‖x n‖ₑ ^ p.toReal ∂(Measure.infinitePi μ)
        = ∫⁻ t : 𝕜, ‖t‖ₑ ^ p.toReal ∂((Measure.infinitePi μ).map (fun x ↦ x n)) :=
          (lintegral_map hmeas_fn (measurable_pi_apply n)).symm
      _ = ∫⁻ s : 𝕜, ‖(weightProd w n)⁻¹ * s‖ₑ ^ p.toReal ∂(μ 0) := by
          rw [Measure.infinitePi_map_eval, hfactors n,
            lintegral_map hmeas_fn (measurable_const_mul_field _)]
      _ = ∫⁻ s : 𝕜, ENNReal.ofReal (1 / ‖weightProd w n‖ ^ p.toReal) * (‖s‖ₑ ^ p.toReal)
            ∂(μ 0) := by
          refine lintegral_congr fun s ↦ ?_
          rw [eNorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hp.le,
            ← ofReal_norm_rpow_eq_enorm_rpow _ hp.le, norm_inv, Real.inv_rpow hwp_pos.le, one_div]
      _ = ENNReal.ofReal (1 / ‖weightProd w n‖ ^ p.toReal) * ∫⁻ s : 𝕜, ‖s‖ₑ ^ p.toReal ∂(μ 0) :=
          lintegral_const_mul _ hmeas_fn
  have hlt_top : ∫⁻ x : ℕ → 𝕜, (∑' n : ℕ, ‖x n‖ₑ ^ p.toReal) ∂(Measure.infinitePi μ) < ∞ := by
    rw [lintegral_tsum fun n ↦ (hmeas_term n).aemeasurable]
    simp_rw [hcoord]
    rw [ENNReal.tsum_mul_right, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmom
  have hae : ∀ᵐ x ∂(Measure.infinitePi μ), x ∈ lpSet 𝕜 p :=
    (ae_lt_top (Measurable.tsum hmeas_term) hlt_top.ne).mono fun _ hx ↦
      memℓp_of_tsum_enorm_rpow_lt_top hp_top hx
  exact (prob_compl_eq_zero_iff (measurableSet_lpSet hp_top)).mp hae

/-- `Integrable` form of `infinitePi_lpSet_eq_one_of_lintegral_lt_top`. -/
theorem infinitePi_lpSet_eq_one_of_integrable {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    (hmp : MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ))
    (hmom : Integrable (fun t : 𝕜 ↦ ‖t‖ ^ p.toReal) (μ 0)) :
    Measure.infinitePi μ (lpSet 𝕜 p) = 1 := by
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  refine infinitePi_lpSet_eq_one_of_lintegral_lt_top hp_top hw hsum hmp ?_
  have hfin := hmom.hasFiniteIntegral
  unfold HasFiniteIntegral at hfin
  refine (lintegral_congr fun t ↦ ?_).trans_lt hfin
  dsimp only
  rw [← ofReal_norm (‖t‖ ^ p.toReal), Real.norm_of_nonneg (by positivity),
    ofReal_norm_rpow_eq_enorm_rpow t hp.le]

/-- Specialization of `infinitePi_lpSet_eq_one_of_integrable` to `IsWeightSeq w`. -/
theorem IsWeightSeq.infinitePi_lpSet_eq_one {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞)
    {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)] {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    (hmp : MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ) (Measure.infinitePi μ))
    (hmom : Integrable (fun t : 𝕜 ↦ ‖t‖ ^ p.toReal) (μ 0)) :
    Measure.infinitePi μ (lpSet 𝕜 p) = 1 :=
  infinitePi_lpSet_eq_one_of_integrable hp_top hw.ne_zero hsum hmp hmom

/-- For $1 \le p < \infty$, nonzero scalars $w_n \ne 0$, finite $p$-th `lintegral` moment of
$\mu_0$, and $\sum_{n=0}^\infty \|w_0 \cdots w_{n-1}\|^{-p} < \infty$,
`shiftInvariantProduct w μ₀` assigns mass $1$ to $\ell_p$. -/
theorem shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    (hmom : ∫⁻ t : 𝕜, ‖t‖ₑ ^ p.toReal ∂μ₀ < ∞) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 p) = 1 :=
  infinitePi_lpSet_eq_one_of_lintegral_lt_top hp_top hw hsum
    (measurePreserving_weightedShiftSeq_shiftInvariantProduct hw μ₀)
    (by simpa only [shiftInvariantFactor_zero] using hmom)

/-- `Integrable` form of `shiftInvariantProduct_lpSet_eq_one_of_lintegral_lt_top`. -/
theorem shiftInvariantProduct_lpSet_eq_one_of_integrable {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) {μ₀ : Measure 𝕜} [IsProbabilityMeasure μ₀] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0)
    (hsum : Summable (fun n : ℕ ↦ 1 / ‖weightProd w n‖ ^ p.toReal))
    (hmom : Integrable (fun t : 𝕜 ↦ ‖t‖ ^ p.toReal) μ₀) :
    shiftInvariantProduct w μ₀ (lpSet 𝕜 p) = 1 :=
  infinitePi_lpSet_eq_one_of_integrable hp_top hw hsum
    (measurePreserving_weightedShiftSeq_shiftInvariantProduct hw μ₀)
    (by simpa only [shiftInvariantFactor_zero] using hmom)

end ChargingLp

/-! ### 5. Full Topological Support and Ergodicity on $\ell_p$ -/

section ErgodicAndFullSupport

/-- For any probability measure $\mu_0$ on $\mathbb{K}$ and sequence of nonzero scalars $w$,
`weightedShiftSeq w` is ergodic with respect to `shiftInvariantProduct w μ₀`. -/
theorem ergodic_weightedShiftSeq_shiftInvariantProduct {𝕜 : Type*} [NormedField 𝕜]
    [MeasurableSpace 𝕜] [BorelSpace 𝕜] {w : ℕ → 𝕜} (hw : ∀ n, w n ≠ 0) (μ₀ : Measure 𝕜)
    [IsProbabilityMeasure μ₀] :
    Ergodic (weightedShiftSeq w) (shiftInvariantProduct w μ₀) :=
  (measurePreserving_scaleSeqMeasurableEquiv hw μ₀).ergodic_of_ergodic_semiconj
    (Measure.ergodic_shift_infinitePi_const μ₀) (measurable_weightedShiftSeq w)
    (semiconj_scaleSeqMeasurableEquiv hw)

private lemma tendsto_tsum_nat_add_eq_zero {f : ℕ → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑' k : ℕ, f (k + N)) atTop (𝓝 0) := by
  have hsplit : ∀ N : ℕ, ∑' k : ℕ, f (k + N) = ∑' n : ℕ, f n - ∑ n ∈ Finset.range N, f n := by
    intro N; linarith [hf.sum_add_tsum_nat_add N]
  simp_rw [hsplit]
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' n : ℕ, f n)).sub hf.hasSum.tendsto_sum_nat

private lemma memℓp_headSeq {𝕜 : Type*} [NormedAddCommGroup 𝕜] {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp_top : p ≠ ∞) (N : ℕ) (y : ℕ → 𝕜) : Memℓp (fun n ↦ if n < N then y n else 0) p := by
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  refine memℓp_gen <| summable_of_ne_finset_zero (s := Finset.range N) fun n hn ↦ ?_
  have hn' : ¬ n < N := Finset.mem_range.not.mp hn
  simp [hn', Real.zero_rpow hp.ne']

/-- If $\mu = \bigotimes_{n \ge 0} \mu_n$ is a product probability measure on
$\mathbb{K}^{\mathbb{N}}$ charging $\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) with mass
$1$ and every marginal $\mu_n$ has `IsOpenPosMeasure`, then the induced measure on $\ell_p$ has
`IsOpenPosMeasure`. -/
theorem isOpenPosMeasure_comap_lpCoe_infinitePi {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {μ : ℕ → Measure 𝕜}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, (μ n).IsOpenPosMeasure]
    (hlp : Measure.infinitePi μ (lpSet 𝕜 p) = 1) :
    ((Measure.infinitePi μ).comap
      (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜))).IsOpenPosMeasure := by
  have hp : 0 < p.toReal :=
    ENNReal.toReal_pos (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp_top
  have hemb := measurableEmbedding_lpCoe (𝕜 := 𝕜) hp_top
  let P : Measure (ℕ → 𝕜) := Measure.infinitePi μ
  refine ⟨fun U hU ⟨x, hxU⟩ ↦ ?_⟩
  obtain ⟨r, hr_pos, hball_sub⟩ := Metric.isOpen_iff.mp hU x hxU
  suffices hpos :
      0 < (P.comap (fun z : lp (fun _ : ℕ ↦ 𝕜) p ↦ (z : ℕ → 𝕜))) (Metric.ball x r) from
    (hpos.trans_le (measure_mono hball_sub)).ne'
  rw [hemb.comap_apply]
  have hr4_pos : 0 < (r / 4) ^ p.toReal := by positivity
  have hx_sum : Summable (fun n : ℕ ↦ ‖x n‖ ^ p.toReal) := (memℓp_gen_iff hp).mp x.2
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <|
    (tendsto_tsum_nat_add_eq_zero hx_sum).eventually (gt_mem_nhds hr4_pos)
  let N₀ : ℕ := max N₁ 1
  let B : Set (ℕ → 𝕜) :=
    {z : ℕ → 𝕜 | ∑' k : ℕ, ‖z k‖ₑ ^ p.toReal < ENNReal.ofReal ((r / 4) ^ p.toReal)}
  have hmeas_tail : MeasurableSet B := measurableSet_lt
    (Measurable.tsum fun k ↦ (measurable_pi_apply k).eNorm.pow_const p.toReal) measurable_const
  have hcover : lpSet 𝕜 p ⊆ ⋃ M : ℕ,
      {y : ℕ → 𝕜 | ∑' k : ℕ, ‖y (k + (N₀ + M))‖ₑ ^ p.toReal <
        ENNReal.ofReal ((r / 4) ^ p.toReal)} := by
    intro y hy
    have hy_sum : Summable (fun n : ℕ ↦ ‖y n‖ ^ p.toReal) := (memℓp_gen_iff hp).mp hy
    obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp <|
      (tendsto_tsum_nat_add_eq_zero hy_sum).eventually (gt_mem_nhds hr4_pos)
    refine mem_iUnion.mpr ⟨M₁, ?_⟩
    change ∑' k : ℕ, ‖y (k + (N₀ + M₁))‖ₑ ^ p.toReal < ENNReal.ofReal ((r / 4) ^ p.toReal)
    simp_rw [← ofReal_norm_rpow_eq_enorm_rpow _ hp.le]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      ((summable_nat_add_iff (N₀ + M₁)).mpr hy_sum)]
    exact (ENNReal.ofReal_lt_ofReal_iff hr4_pos).mpr (hM₁ (N₀ + M₁) (Nat.le_add_left M₁ N₀))
  have hnot_all_zero : ¬ ∀ M : ℕ, P {y : ℕ → 𝕜 | ∑' k : ℕ, ‖y (k + (N₀ + M))‖ₑ ^ p.toReal <
      ENNReal.ofReal ((r / 4) ^ p.toReal)} = 0 := by
    intro hall
    exact one_ne_zero (hlp.symm.trans (measure_mono_null hcover (measure_iUnion_null hall)))
  push Not at hnot_all_zero
  obtain ⟨M, hM_pos⟩ := hnot_all_zero
  let N : ℕ := N₀ + M
  have hN_pos : 0 < N := lt_of_lt_of_le zero_lt_one
    ((le_max_right N₁ 1).trans (Nat.le_add_right N₀ M))
  have hx_tail_lt : ∑' k : ℕ, ‖x (k + N)‖ ^ p.toReal < (r / 4) ^ p.toReal :=
    hN₁ N ((le_max_left N₁ 1).trans (Nat.le_add_right N₀ M))
  let δ : ℝ := (r / 4) / (N : ℝ) ^ (1 / p.toReal)
  have hN_real_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hδ_pos : 0 < δ := by positivity
  let A : Set (Fin N → 𝕜) := univ.pi fun i : Fin N ↦ Metric.ball (x i) δ
  have hA_meas : MeasurableSet A := MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet
  have hdisj : Disjoint (range (Fin.val : Fin N → ℕ)) (range (fun k : ℕ ↦ k + N)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨k, hk⟩
    exact (Nat.not_le_of_gt i.isLt) (hk ▸ Nat.le_add_left N k)
  let pairMap : (ℕ → 𝕜) → (Fin N → 𝕜) × (ℕ → 𝕜) :=
    fun y ↦ (fun i : Fin N ↦ y i, fun k : ℕ ↦ y (k + N))
  have hmeas_pair : Measurable pairMap :=
    (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val).prodMk
      (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + N))
  have hprod_law := TauCeti.Probability.infinitePi_map_pair_comp μ (add_left_injective N) hdisj
  have hAB_pos : 0 < P (pairMap ⁻¹' (A ×ˢ B)) := by
    rw [← Measure.map_apply hmeas_pair (hA_meas.prod hmeas_tail)]
    change 0 < (P.map (fun y ↦ (fun i : Fin N ↦ y i, fun k : ℕ ↦ y (k + N)))) (A ×ˢ B)
    rw [hprod_law, Measure.prod_prod]
    have hhead_pos : 0 < (P.map (fun y (i : Fin N) ↦ y i)) A := by
      rw [Measure.map_apply (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply i.val) hA_meas]
      have hpre : (fun y : ℕ → 𝕜 ↦ fun i : Fin N ↦ y i) ⁻¹' A =
          Set.pi (Finset.range N) (fun n ↦ Metric.ball (x n) δ) := by
        ext y
        simp only [A, mem_preimage, mem_univ_pi]
        exact ⟨fun h n hn ↦ h ⟨n, Finset.mem_range.mp hn⟩,
          fun h i ↦ h i.val (Finset.mem_range.mpr i.isLt)⟩
      rw [hpre, Measure.infinitePi_pi _ fun _ _ ↦ Metric.isOpen_ball.measurableSet]
      exact pos_iff_ne_zero.mpr <| Finset.prod_ne_zero_iff.mpr fun n _ ↦
        (Metric.measure_ball_pos (μ n) (x n) hδ_pos).ne'
    have htail_pos : 0 < (Measure.infinitePi fun k : ℕ ↦ μ (k + N)) B := by
      rw [← Measure.map_infinitePi_infinitePi_of_inj (P := μ) (add_left_injective N),
        Measure.map_apply (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply (k + N)) hmeas_tail]
      exact pos_iff_ne_zero.mpr hM_pos
    exact ENNReal.mul_pos hhead_pos.ne' htail_pos.ne'
  refine hAB_pos.trans_le (measure_mono ?_)
  rintro y ⟨hyA, hyB⟩
  have hy_tail_sum : Summable (fun k : ℕ ↦ ‖y (k + N)‖ ^ p.toReal) :=
    (memℓp_gen_iff hp).mp
      (memℓp_of_tsum_enorm_rpow_lt_top hp_top (hyB.trans ENNReal.ofReal_lt_top))
  have hy_mem : Memℓp y p := (memℓp_gen_iff hp).mpr ((summable_nat_add_iff N).mp hy_tail_sum)
  let ylp : lp (fun _ : ℕ ↦ 𝕜) p := ⟨y, hy_mem⟩
  refine ⟨ylp, ?_, rfl⟩
  rw [Metric.mem_ball, dist_eq_norm]
  let xh : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun n ↦ if n < N then x n else 0, memℓp_headSeq hp_top N x⟩
  let yh : lp (fun _ : ℕ ↦ 𝕜) p := ⟨fun n ↦ if n < N then y n else 0, memℓp_headSeq hp_top N y⟩
  let xt : lp (fun _ : ℕ ↦ 𝕜) p := x - xh
  let yt : lp (fun _ : ℕ ↦ 𝕜) p := ylp - yh
  have hnorm_head : ‖yh - xh‖ ≤ r / 4 := by
    refine lp.norm_le_of_forall_sum_le hp (by positivity) fun s ↦ ?_
    calc ∑ n ∈ s, ‖(yh - xh) n‖ ^ p.toReal
        ≤ ∑ _n ∈ s.filter (· < N), δ ^ p.toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_le_sum fun n _ ↦ ?_
          by_cases hn : n < N
          · have hdist : ‖y n - x n‖ < δ := by
              simpa only [Metric.mem_ball, dist_eq_norm] using hyA ⟨n, hn⟩ trivial
            simp only [yh, xh, lp.coeFn_sub, Pi.sub_apply, hn, ↓reduceIte]
            exact Real.rpow_le_rpow (norm_nonneg _) hdist.le hp.le
          · simp only [yh, xh, lp.coeFn_sub, Pi.sub_apply, hn, ↓reduceIte, sub_self, norm_zero]
            rw [Real.zero_rpow hp.ne']
      _ ≤ ∑ _n ∈ Finset.range N, δ ^ p.toReal :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (fun n hn ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hn).2) fun _ _ _ ↦ by positivity
      _ = (r / 4) ^ p.toReal := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          dsimp only [δ]
          rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_real_pos.le,
            one_div_mul_cancel hp.ne', Real.rpow_one, mul_div_cancel₀ _ hN_real_pos.ne']
  have htail_bound : ∀ (z : ℕ → 𝕜) (zt : lp (fun _ : ℕ ↦ 𝕜) p),
      (∀ n, zt n = if n < N then 0 else z n) →
      Summable (fun k : ℕ ↦ ‖z (k + N)‖ ^ p.toReal) →
      ∑' k : ℕ, ‖z (k + N)‖ ^ p.toReal ≤ (r / 4) ^ p.toReal → ‖zt‖ ≤ r / 4 := by
    intro z zt hzt hsum_z hle_z
    refine lp.norm_le_of_forall_sum_le hp (by positivity) fun s ↦ ?_
    calc ∑ n ∈ s, ‖zt n‖ ^ p.toReal
        = ∑ n ∈ s.filter (N ≤ ·), ‖z n‖ ^ p.toReal := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [hzt n]
          by_cases hn : N ≤ n
          · have hnot : ¬ n < N := not_lt.mpr hn
            simp [hn, hnot]
          · have hlt : n < N := not_le.mp hn
            simp [hn, hlt, Real.zero_rpow hp.ne']
      _ = ∑ k ∈ (s.filter (N ≤ ·)).image (· - N), ‖z (k + N)‖ ^ p.toReal := by
          rw [Finset.sum_image fun a ha b hb hab ↦ by
            have ha' := (Finset.mem_filter.mp ha).2
            have hb' := (Finset.mem_filter.mp hb).2
            omega]
          refine Finset.sum_congr rfl fun n hn ↦ ?_
          rw [Nat.sub_add_cancel (Finset.mem_filter.mp hn).2]
      _ ≤ ∑' k : ℕ, ‖z (k + N)‖ ^ p.toReal := hsum_z.sum_le_tsum _ fun _ _ ↦ by positivity
      _ ≤ (r / 4) ^ p.toReal := hle_z
  have hy_tail_le : ∑' k : ℕ, ‖y (k + N)‖ ^ p.toReal ≤ (r / 4) ^ p.toReal := by
    have h1 : ENNReal.ofReal (∑' k : ℕ, ‖y (k + N)‖ ^ p.toReal) ≤
        ENNReal.ofReal ((r / 4) ^ p.toReal) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hy_tail_sum]
      simp_rw [ofReal_norm_rpow_eq_enorm_rpow _ hp.le]
      exact hyB.le
    exact (ENNReal.ofReal_le_ofReal_iff hr4_pos.le).mp h1
  have hnorm_yt : ‖yt‖ ≤ r / 4 := htail_bound y yt
    (fun n ↦ by
      simp only [yt, yh, ylp, lp.coeFn_sub, Pi.sub_apply]
      split_ifs <;> simp) hy_tail_sum hy_tail_le
  have hnorm_xt : ‖xt‖ ≤ r / 4 := htail_bound x xt
    (fun n ↦ by
      simp only [xt, xh, lp.coeFn_sub, Pi.sub_apply]
      split_ifs <;> simp) ((summable_nat_add_iff N).mpr hx_sum) hx_tail_lt.le
  have hdecomp : ylp - x = (yh - xh) + yt - xt := by simp only [xt, yt]; abel
  calc ‖ylp - x‖
      = ‖(yh - xh) + yt - xt‖ := by rw [hdecomp]
    _ ≤ ‖(yh - xh) + yt‖ + ‖xt‖ := norm_sub_le _ _
    _ ≤ ‖yh - xh‖ + ‖yt‖ + ‖xt‖ := by linarith [norm_add_le (yh - xh) yt]
    _ ≤ r / 4 + r / 4 + r / 4 := by linarith
    _ < r := by linarith

/-- If $m = \bigotimes_{n \ge 0} \mu_n$ is a `weightedShiftCLM w hw`-invariant product measure on
$\ell_p(\mathbb{N}, \mathbb{K})$ ($1 \le p < \infty$) and $\mu_0$ has full support
(`IsOpenPosMeasure`), then $m$ has full support (`IsOpenPosMeasure`) and `weightedShiftCLM w hw` is
ergodic with respect to $m$. -/
theorem isOpenPosMeasure_and_ergodic_weightedShiftCLM_of_infinitePi {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {μ : ℕ → Measure 𝕜} [∀ n, IsProbabilityMeasure (μ n)] [(μ 0).IsOpenPosMeasure]
    (hlp : Measure.infinitePi μ (lpSet 𝕜 p) = 1) {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)}
    (hm : m = (Measure.infinitePi μ).comap (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))
    (hinv : IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m) :
    m.IsOpenPosMeasure ∧ Ergodic (weightedShiftCLM (p := p) w hw) m := by
  subst hm
  have hmp_seq : MeasurePreserving (weightedShiftSeq w) (Measure.infinitePi μ)
      (Measure.infinitePi μ) :=
    (measurePreserving_weightedShiftSeq_iff_weightedShiftCLM hp_top hw hlp).mpr
      hinv.measurePreserving
  have hfactors := (hw.measurePreserving_weightedShiftSeq_infinitePi_iff).mp hmp_seq
  have hopen_factors : ∀ n, (μ n).IsOpenPosMeasure := fun n ↦ by
    rw [hfactors n]
    have hc : (weightProd w n)⁻¹ ≠ 0 := inv_ne_zero (hw.weightProd_ne_zero n)
    exact (continuous_const.mul continuous_id).isOpenPosMeasure_map
      (Homeomorph.mulLeft₀ (weightProd w n)⁻¹ hc).surjective
  have hcompl : Measure.infinitePi μ
      (range (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)))ᶜ = 0 := by
    rw [range_lpCoe, measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _),
      measure_univ, hlp, tsub_self]
  have heq_prod : Measure.infinitePi μ = shiftInvariantProduct w (μ 0) :=
    (measurePreserving_weightedShiftSeq_infinitePi_iff_eq_shiftInvariantProduct hw.ne_zero).mp
      hmp_seq
  have herg_seq : Ergodic (weightedShiftSeq w) (Measure.infinitePi μ) := by
    rw [heq_prod]
    exact ergodic_weightedShiftSeq_shiftInvariantProduct hw.ne_zero (μ 0)
  exact ⟨isOpenPosMeasure_comap_lpCoe_infinitePi hp_top hlp,
    (ergodic_iff_comap_of_measurableEmbedding (measurableEmbedding_lpCoe hp_top) hcompl
      (measurable_weightedShiftSeq w) (coe_weightedShiftCLM w hw)).mp herg_seq⟩

/-- Formulation of full support and ergodicity directly on a `weightedShiftCLM w hw`-invariant
measure satisfying `IsProductMeasureOnLp m` whose zeroth coordinate marginal has full support. -/
theorem isOpenPosMeasure_and_ergodic_of_isProductMeasureOnLp {𝕜 : Type*} [RCLike 𝕜]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp_top : p ≠ ∞) {w : ℕ → 𝕜} (hw : IsWeightSeq w)
    {m : Measure (lp (fun _ : ℕ ↦ 𝕜) p)} (hm_prod : IsProductMeasureOnLp m)
    (hinv : IsInvariantProbMeasure (weightedShiftCLM (p := p) w hw) m)
    [hopen0 : (m.map (coordCLM 0)).IsOpenPosMeasure] :
    m.IsOpenPosMeasure ∧ Ergodic (weightedShiftCLM (p := p) w hw) m := by
  obtain ⟨μ, hprob, hlp, hm_eq⟩ := hm_prod
  have hmap_coe : m.map (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) = Measure.infinitePi μ := by
    rw [hm_eq, (measurableEmbedding_lpCoe hp_top).map_comap, range_lpCoe]
    have hcompl : Measure.infinitePi μ (lpSet 𝕜 p)ᶜ = 0 := by
      rw [measure_compl (measurableSet_lpSet hp_top) (measure_ne_top _ _), measure_univ, hlp,
        tsub_self]
    exact Measure.restrict_eq_self_of_ae_mem hcompl
  have hm0_eq : m.map (coordCLM 0) = μ 0 := by
    have hcomp : (coordCLM 0 : lp (fun _ : ℕ ↦ 𝕜) p → 𝕜) =
        (fun y : ℕ → 𝕜 ↦ y 0) ∘ (fun x : lp (fun _ : ℕ ↦ 𝕜) p ↦ (x : ℕ → 𝕜)) := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply 0)
      (measurableEmbedding_lpCoe hp_top).measurable, hmap_coe, Measure.infinitePi_map_eval]
  have hμ0_open : (μ 0).IsOpenPosMeasure := hm0_eq ▸ hopen0
  exact isOpenPosMeasure_and_ergodic_weightedShiftCLM_of_infinitePi hp_top hw hlp hm_eq hinv

end ErgodicAndFullSupport

end Papers.arxiv_2312_13920
