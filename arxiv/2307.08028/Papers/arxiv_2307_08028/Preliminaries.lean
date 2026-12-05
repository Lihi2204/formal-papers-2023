module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domingos Djinja, Sergei Silvestrov, Alex
   Behakanira Tumwesigye, "Differential and linear integral operators representing polynomial
   covariance commutation relations in $C^\infty$", arXiv:2307.08028,
   https://arxiv.org/abs/2307.08028. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Module.Basic

import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-!
# Preliminary Functional-Analytic and Measure-Theoretic Lemmas

This module formalizes the preliminary functional-analytic, support-measure, and calculus of
variations results on compact intervals $[\alpha, \beta]$ used in the analysis of integral and
differential operators on $C^\infty[\alpha, \beta]$, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_08028.continuousLinearMap_eq_zero_of_dense_span`,
  `Papers.arxiv_2307_08028.lemma_clf_vanish_of_dense_span_field`, and
  `Papers.arxiv_2307_08028.lemma_clf_vanish_of_dense_span`: a continuous linear operator or
  functional vanishing on a subset whose linear span is dense vanishes identically.
* `Papers.arxiv_2307_08028.exists_Ioo_subset_of_isOpen_Icc`,
  `Papers.arxiv_2307_08028.volume_pos_of_isOpen_Icc_nonempty`,
  `Papers.arxiv_2307_08028.eq_empty_of_isOpen_Icc_of_volume_eq_zero`, and
  `Papers.arxiv_2307_08028.eq_empty_of_isOpen_Icc_of_countable`: every nonempty relatively open
  subset of $[\alpha, \beta]$ ($\alpha < \beta$) contains a nonempty open interval, has strictly
  positive Lebesgue measure, and cannot be countable.
* `Papers.arxiv_2307_08028.icc_inter_support_eq_empty_of_volume_eq_zero`,
  `Papers.arxiv_2307_08028.support_inter_eq_empty_of_volume_eq_zero`, and
  `Papers.arxiv_2307_08028.eqOn_zero_of_isOpen_of_countable_diff`: vanishing-support criteria for
  continuous functions on $[\alpha, \beta]$ when supports have Lebesgue measure zero or coincide up
  to countably many points.
* `Papers.arxiv_2307_08028.eqOn_zero_Icc_of_forall_integral_mul_eq_zero`,
  `Papers.arxiv_2307_08028.eqOn_zero_Icc_of_forall_zeroBoundary_integral_mul_eq_zero`, and
  `Papers.arxiv_2307_08028.eqOn_Icc_of_forall_zeroBoundary_integral_mul_eq`: versions of the
  fundamental lemma of the calculus of variations on $[\alpha, \beta]$ for test functions in
  $C_c^\infty(\alpha, \beta)$, zero-boundary smooth functions $D_{[\alpha,\beta]}$, and
  $C^\infty[\alpha, \beta]$.

## Source correspondence

* `lemma_clf_vanish_of_dense_span` formalizes `\label{LemmaCLFVanishCompleteSetVanishUniverse}`
  (`main.tex` lines 203--221) of `arXiv:2307.08028v1`.
* `support_inter_eq_empty_of_volume_eq_zero` and `icc_inter_support_eq_empty_of_volume_eq_zero`
  formalize `\label{LemmaContinuousFunctionsSupportMeasureZeroIntOpDiffOP}` (`main.tex` lines
  303--320) of `arXiv:2307.08028v1`.
* `eqOn_zero_Icc_of_forall_integral_mul_eq_zero` and
  `eqOn_zero_Icc_of_forall_zeroBoundary_integral_mul_eq_zero` establish the fundamental lemma of the
  calculus of variations on $[\alpha, \beta]$ invoked in `\label{thmIntDiffOp}` and
  `\label{ThmRepDiffIntOp}` of `arXiv:2307.08028v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_08028

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### Continuous linear functionals vanishing on a dense span -/

/-- A continuous linear map whose values vanish on a set `M` whose linear span is dense in `E`
is the zero map. -/
theorem continuousLinearMap_eq_zero_of_dense_span {𝕜 E F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : E →L[𝕜] F} {M : Set E} (hM : (Submodule.span 𝕜 M).topologicalClosure = ⊤)
    (hH : ∀ x ∈ M, H x = 0) : H = 0 := by
  have hDense : Dense (Submodule.span 𝕜 M : Set E) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr hM
  exact ContinuousLinearMap.ext_on hDense fun x hx => by
    simpa only [zero_apply] using hH x hx

/-- A continuous linear map vanishing on a set `M` whose linear span is dense vanishes at every
point of `E`. -/
theorem lemma_clf_vanish_of_dense_span_field {𝕜 E F : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : E →L[𝕜] F} {M : Set E} (hM : (Submodule.span 𝕜 M).topologicalClosure = ⊤)
    (hH : ∀ x ∈ M, H x = 0) : ∀ x : E, H x = 0 := by
  have hzero : H = 0 := continuousLinearMap_eq_zero_of_dense_span hM hH
  intro x
  simp [hzero]

/-- A continuous linear functional on a real normed vector space that vanishes on a subset whose
linear span is dense vanishes everywhere. -/
theorem lemma_clf_vanish_of_dense_span {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E →L[ℝ] ℝ} {M : Set E} (hM : (Submodule.span ℝ M).topologicalClosure = ⊤)
    (hH : ∀ x ∈ M, H x = 0) : ∀ x : E, H x = 0 :=
  lemma_clf_vanish_of_dense_span_field hM hH

/-- A continuous linear functional on a real normed vector space that vanishes on a subset whose
linear span is dense equals `0`. -/
theorem lemma_clf_vanish_of_dense_span_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : E →L[ℝ] ℝ} {M : Set E}
    (hM : (Submodule.span ℝ M).topologicalClosure = ⊤) (hH : ∀ x ∈ M, H x = 0) : H = 0 :=
  continuousLinearMap_eq_zero_of_dense_span hM hH

/-! ### Relatively open sets and supports of continuous functions on `[α, β]` -/

/-- If `α < β`, `x ∈ [α, β]`, and `δ > 0`, then `[α, β] ∩ ball x δ` contains a nonempty open
interval `(u, v) ⊆ [α, β]`. -/
theorem exists_Ioo_subset_of_ball_subset_Icc {α β x δ : ℝ} (hab : α < β) (hx : x ∈ Set.Icc α β)
    (hδ : 0 < δ) {Ω : Set ℝ} (hsub : Set.Icc α β ∩ Metric.ball x δ ⊆ Ω) :
    ∃ u v : ℝ, α ≤ u ∧ u < v ∧ v ≤ β ∧ Set.Ioo u v ⊆ Ω := by
  refine ⟨max α (x - δ), min β (x + δ), le_max_left _ _, ?_, min_le_left _ _, ?_⟩
  · exact max_lt_iff.mpr ⟨lt_min hab (by linarith [hx.1]),
      lt_min (by linarith [hx.2]) (by linarith)⟩
  · intro t ht
    refine hsub ⟨⟨(le_max_left α (x - δ)).trans ht.1.le,
      ht.2.le.trans (min_le_left β (x + δ))⟩, ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    constructor
    · exact sub_lt_iff_lt_add'.mpr (ht.2.trans_le (min_le_right β (x + δ)))
    · have hxt : x - δ < t := (le_max_right α (x - δ)).trans_lt ht.1
      linarith

/-- Every nonempty relatively open subset of `[α, β]` (with `α < β`) contains a nonempty open
interval `(u, v) ⊆ [α, β]`. -/
theorem exists_Ioo_subset_of_isOpen_Icc {α β : ℝ} (hab : α < β) {Ω : Set ℝ}
    (hΩ_sub : Ω ⊆ Set.Icc α β) (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω))
    (hne : Ω.Nonempty) : ∃ u v : ℝ, α ≤ u ∧ u < v ∧ v ≤ β ∧ Set.Ioo u v ⊆ Ω := by
  rcases hne with ⟨x, hx⟩
  have hxIcc : x ∈ Set.Icc α β := hΩ_sub hx
  rw [isOpen_induced_iff] at hΩ_open
  rcases hΩ_open with ⟨U, hU, hUeq⟩
  have hxU : x ∈ U := by
    have : (⟨x, hxIcc⟩ : Set.Icc α β) ∈ (Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω := hx
    rwa [← hUeq] at this
  rcases Metric.isOpen_iff.mp hU x hxU with ⟨δ, hδ, hball⟩
  refine exists_Ioo_subset_of_ball_subset_Icc hab hxIcc hδ fun y hy => ?_
  have hyU : (⟨y, hy.1⟩ : Set.Icc α β) ∈ (Subtype.val : Set.Icc α β → ℝ) ⁻¹' U := hball hy.2
  rwa [hUeq] at hyU

/-- Every nonempty relatively open subset of `[α, β]` (with `α < β`) has strictly positive
Lebesgue measure. -/
theorem volume_pos_of_isOpen_Icc_nonempty {α β : ℝ} (hab : α < β) {Ω : Set ℝ}
    (hΩ_sub : Ω ⊆ Set.Icc α β) (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω))
    (hne : Ω.Nonempty) : 0 < MeasureTheory.volume Ω := by
  rcases exists_Ioo_subset_of_isOpen_Icc hab hΩ_sub hΩ_open hne with ⟨u, v, _, huv, _, hsub⟩
  have hIoo_pos : 0 < MeasureTheory.volume (Set.Ioo u v) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr huv)
  exact hIoo_pos.trans_le (MeasureTheory.measure_mono hsub)

/-- A relatively open subset of `[α, β]` (with `α < β`) that has Lebesgue measure zero is
empty. -/
theorem eq_empty_of_isOpen_Icc_of_volume_eq_zero {α β : ℝ} (hab : α < β) {Ω : Set ℝ}
    (hΩ_sub : Ω ⊆ Set.Icc α β) (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω))
    (hvol : MeasureTheory.volume Ω = 0) : Ω = ∅ := by
  by_contra hne
  have hpos := volume_pos_of_isOpen_Icc_nonempty hab hΩ_sub hΩ_open
    (Set.nonempty_iff_ne_empty.mpr hne)
  exact hpos.ne' hvol

/-- A countable relatively open subset of `[α, β]` (with `α < β`) is empty. -/
theorem eq_empty_of_isOpen_Icc_of_countable {α β : ℝ} (hab : α < β) {Ω : Set ℝ}
    (hΩ_sub : Ω ⊆ Set.Icc α β) (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω))
    (hcount : Ω.Countable) : Ω = ∅ :=
  eq_empty_of_isOpen_Icc_of_volume_eq_zero hab hΩ_sub hΩ_open (hcount.measure_zero _)

/-- If `Ω₁ ⊆ [α, β]` is nonempty and relatively open in `[α, β]` (with `α < β`) and `Ω₁ \ Ω₂`
is countable, then `Ω₁ ∩ Ω₂` is nonempty. -/
theorem nonempty_inter_of_isOpen_Icc_of_countable_sdiff {α β : ℝ} (hab : α < β) {Ω₁ Ω₂ : Set ℝ}
    (hΩ₁_sub : Ω₁ ⊆ Set.Icc α β) (hΩ₁_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω₁))
    (hne : Ω₁.Nonempty) (hdiff : (Ω₁ \ Ω₂).Countable) : (Ω₁ ∩ Ω₂).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  have hsub : Ω₁ ⊆ Ω₁ \ Ω₂ := fun x hx => ⟨hx, fun hx2 => by
    have hmem : x ∈ Ω₁ ∩ Ω₂ := ⟨hx, hx2⟩
    rw [hempty] at hmem
    exact hmem⟩
  have hcount : Ω₁.Countable := hdiff.mono hsub
  have hzero := eq_empty_of_isOpen_Icc_of_countable hab hΩ₁_sub hΩ₁_open hcount
  rw [hzero] at hne
  exact Set.not_nonempty_empty hne

/-- If `U` is open in `ℝ`, `α < β`, and `[α, β] ∩ U` has Lebesgue measure zero, then
`[α, β] ∩ U = ∅`. -/
theorem icc_inter_eq_empty_of_isOpen_of_volume_eq_zero {α β : ℝ} (hab : α < β) {U : Set ℝ}
    (hU : IsOpen U) (hvol : MeasureTheory.volume (Set.Icc α β ∩ U) = 0) :
    Set.Icc α β ∩ U = ∅ := by
  refine eq_empty_of_isOpen_Icc_of_volume_eq_zero hab Set.inter_subset_left ?_ hvol
  have heq : (Subtype.val : Set.Icc α β → ℝ) ⁻¹' (Set.Icc α β ∩ U) =
      (Subtype.val : Set.Icc α β → ℝ) ⁻¹' U := by
    ext x
    exact ⟨fun hx => hx.2, fun hx => ⟨x.2, hx⟩⟩
  rw [heq]
  exact hU.preimage continuous_subtype_val

/-- If `U` is open in `ℝ`, `α < β`, and `[α, β] ∩ U` is countable, then `[α, β] ∩ U = ∅`. -/
theorem icc_inter_eq_empty_of_isOpen_of_countable {α β : ℝ} (hab : α < β) {U : Set ℝ}
    (hU : IsOpen U) (hcount : (Set.Icc α β ∩ U).Countable) : Set.Icc α β ∩ U = ∅ :=
  icc_inter_eq_empty_of_isOpen_of_volume_eq_zero hab hU (hcount.measure_zero _)

/-- For `a` continuous on `[α, β]`, the subset `[α, β] ∩ support a` is relatively open in
`[α, β]`. -/
theorem isOpen_subtype_Icc_inter_support {α β : ℝ} {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β)) :
    IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' (Set.Icc α β ∩ Function.support a)) := by
  have heq : (Subtype.val : Set.Icc α β → ℝ) ⁻¹' (Set.Icc α β ∩ Function.support a) =
      (fun x : Set.Icc α β => a x) ⁻¹' ({(0 : ℝ)}ᶜ) := by
    ext x
    simp [Function.mem_support]
  rw [heq]
  exact isClosed_singleton.isOpen_compl.preimage ha.domRestrict

/-- If `α < β`, `a` is continuous on `[α, β]`, and `[α, β] ∩ support a` has Lebesgue measure zero,
then `[α, β] ∩ support a = ∅`. -/
theorem icc_inter_support_eq_empty_of_volume_eq_zero {α β : ℝ} (hab : α < β) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β))
    (hvol : MeasureTheory.volume (Set.Icc α β ∩ Function.support a) = 0) :
    Set.Icc α β ∩ Function.support a = ∅ :=
  eq_empty_of_isOpen_Icc_of_volume_eq_zero hab Set.inter_subset_left
    (isOpen_subtype_Icc_inter_support ha) hvol

/-- If `α < β`, `a` is continuous on `[α, β]`, and `[α, β] ∩ support a` is countable, then
`[α, β] ∩ support a = ∅`. -/
theorem icc_inter_support_eq_empty_of_countable {α β : ℝ} (hab : α < β) {a : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β))
    (hcount : (Set.Icc α β ∩ Function.support a).Countable) :
    Set.Icc α β ∩ Function.support a = ∅ :=
  icc_inter_support_eq_empty_of_volume_eq_zero hab ha (hcount.measure_zero _)

/-- If `α < β`, `a` and `b` are continuous on `[α, β]`, and `[α, β] ∩ support a ∩ support b` has
Lebesgue measure zero, then `[α, β] ∩ support a ∩ support b = ∅`. -/
theorem support_inter_eq_empty_of_volume_eq_zero {α β : ℝ} (hab : α < β) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β)) (hb : ContinuousOn b (Set.Icc α β))
    (hvol : MeasureTheory.volume (Set.Icc α β ∩ Function.support a ∩ Function.support b) = 0) :
    Set.Icc α β ∩ Function.support a ∩ Function.support b = ∅ := by
  have hsupp : Function.support (fun t => a t * b t) =
      Function.support a ∩ Function.support b := Function.support_mul' a b
  rw [Set.inter_assoc, ← hsupp] at hvol ⊢
  exact icc_inter_support_eq_empty_of_volume_eq_zero hab (ha.mul hb) hvol

/-- If `α < β`, `a` and `b` are continuous on `[α, β]`, and `[α, β] ∩ support a ∩ support b` is
countable, then `[α, β] ∩ support a ∩ support b = ∅`. -/
theorem support_inter_eq_empty_of_countable {α β : ℝ} (hab : α < β) {a b : ℝ → ℝ}
    (ha : ContinuousOn a (Set.Icc α β)) (hb : ContinuousOn b (Set.Icc α β))
    (hcount : (Set.Icc α β ∩ Function.support a ∩ Function.support b).Countable) :
    Set.Icc α β ∩ Function.support a ∩ Function.support b = ∅ :=
  support_inter_eq_empty_of_volume_eq_zero hab ha hb (hcount.measure_zero _)

/-- If `f` is continuous on `[α, β]` (with `α < β`), `Ω ⊆ [α, β]` is relatively open in
`[α, β]`, `Ω \ S` is countable, and `f` vanishes on `Ω ∩ S`, then `f` vanishes on all of `Ω`. -/
theorem eqOn_zero_of_isOpen_of_countable_diff {α β : ℝ} (hab : α < β) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) {Ω S : Set ℝ} (hΩ_sub : Ω ⊆ Set.Icc α β)
    (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω)) (hdiff : (Ω \ S).Countable)
    (hfS : ∀ x ∈ Ω ∩ S, f x = 0) : ∀ x ∈ Ω, f x = 0 := by
  let T : Set ℝ := Ω ∩ Function.support f
  have hT_sub : T ⊆ Set.Icc α β := Set.inter_subset_left.trans hΩ_sub
  have hT_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' T) := by
    have heq : (Subtype.val : Set.Icc α β → ℝ) ⁻¹' T =
        ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω) ∩
          ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' (Set.Icc α β ∩ Function.support f)) := by
      ext x
      exact ⟨fun hx => ⟨hx.1, ⟨x.2, hx.2⟩⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩
    rw [heq]
    exact hΩ_open.inter (isOpen_subtype_Icc_inter_support hf)
  have hT_sub_diff : T ⊆ Ω \ S := fun x hx => ⟨hx.1, fun hxS => hx.2 (hfS x ⟨hx.1, hxS⟩)⟩
  have hT_empty : T = ∅ := eq_empty_of_isOpen_Icc_of_countable hab hT_sub hT_open
    (hdiff.mono hT_sub_diff)
  intro x hx
  by_contra hfx
  have hmem : x ∈ T := ⟨hx, hfx⟩
  rw [hT_empty] at hmem
  exact hmem

/-- If `f` is continuous on `[α, β]` (with `α < β`), `Ω ⊆ [α, β]` is relatively open in
`[α, β]`, the symmetric difference `symmDiff Ω S` is countable, and `f` vanishes on `Ω ∩ S`,
then `f` vanishes on all of `Ω`. -/
theorem eqOn_zero_of_isOpen_of_symmDiff_countable {α β : ℝ} (hab : α < β) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) {Ω S : Set ℝ} (hΩ_sub : Ω ⊆ Set.Icc α β)
    (hΩ_open : IsOpen ((Subtype.val : Set.Icc α β → ℝ) ⁻¹' Ω))
    (hsymm : (symmDiff Ω S).Countable) (hfS : ∀ x ∈ Ω ∩ S, f x = 0) : ∀ x ∈ Ω, f x = 0 :=
  eqOn_zero_of_isOpen_of_countable_diff hab hf hΩ_sub hΩ_open
    (hsymm.mono Set.subset_union_left) hfS

/-- If `f` is continuous on `[α, β]` (with `α < β`) and vanishes outside a countable subset of
`[α, β]`, then `f` vanishes on all of `[α, β]`. -/
theorem eqOn_zero_Icc_of_countable_diff {α β : ℝ} (hab : α < β) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) {S : Set ℝ} (hdiff : (Set.Icc α β \ S).Countable)
    (hfS : ∀ x ∈ Set.Icc α β ∩ S, f x = 0) : ∀ x ∈ Set.Icc α β, f x = 0 := by
  refine eqOn_zero_of_isOpen_of_countable_diff hab hf Subset.rfl ?_ hdiff hfS
  have heq : (Subtype.val : Set.Icc α β → ℝ) ⁻¹' Set.Icc α β = Set.univ := by
    ext x
    simp
  rw [heq]
  exact isOpen_univ

/-- If `f` and `g` are continuous on `[α, β]` (with `α < β`) and agree outside a countable subset
of `[α, β]`, then `f` and `g` agree on all of `[α, β]`. -/
theorem eqOn_Icc_of_countable_diff {α β : ℝ} (hab : α < β) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc α β)) (hg : ContinuousOn g (Set.Icc α β))
    (hdiff : {x ∈ Set.Icc α β | f x ≠ g x}.Countable) :
    ∀ x ∈ Set.Icc α β, f x = g x := by
  have hsub : ContinuousOn (fun x => f x - g x) (Set.Icc α β) := hf.sub hg
  have hdiff' : (Set.Icc α β \ {x | f x = g x}).Countable := by
    change {x ∈ Set.Icc α β | f x ≠ g x}.Countable
    exact hdiff
  intro x hx
  have h0 := eqOn_zero_Icc_of_countable_diff hab hsub hdiff'
    (fun y hy => sub_eq_zero.mpr hy.2) x hx
  exact sub_eq_zero.mp h0

/-- On any set `S : Set ℝ`, `support a ∩ support b ∩ S = ∅` if and only if `a t * b t = 0` for
all `t ∈ S`. -/
theorem support_inter_inter_eq_empty_iff_mul_eq_zero {a b : ℝ → ℝ} {S : Set ℝ} :
    Function.support a ∩ Function.support b ∩ S = ∅ ↔ ∀ t ∈ S, a t * b t = 0 := by
  rw [Set.eq_empty_iff_forall_notMem]
  constructor
  · intro h t ht
    by_contra hmul
    rcases mul_ne_zero_iff.mp hmul with ⟨ha, hb⟩
    exact h t ⟨⟨ha, hb⟩, ht⟩
  · intro h t ht
    exact mul_ne_zero ht.1.1 ht.1.2 (h t ht.2)

/-- On `[α, β]`, `[α, β] ∩ support a ∩ support b = ∅` if and only if `a t * b t = 0` for all
`t ∈ [α, β]`. -/
theorem icc_inter_support_inter_eq_empty_iff_mul_eq_zero {α β : ℝ} {a b : ℝ → ℝ} :
    Set.Icc α β ∩ Function.support a ∩ Function.support b = ∅ ↔
      ∀ t ∈ Set.Icc α β, a t * b t = 0 := by
  have heq : Set.Icc α β ∩ Function.support a ∩ Function.support b =
      Function.support a ∩ Function.support b ∩ Set.Icc α β := by
    ext t
    simp only [Set.mem_inter_iff]
    tauto
  rw [heq]
  exact support_inter_inter_eq_empty_iff_mul_eq_zero

/-! ### Fundamental lemma of the calculus of variations on `[α, β]` -/

/-- Fundamental lemma of the calculus of variations on `[α, β]` for smooth test functions
compactly supported in `(α, β)`: if `α < β`, `φ` is continuous on `[α, β]`, and
`∫ s in α..β, φ s * x s = 0` for every `x ∈ C^∞(ℝ)` with `tsupport x ⊆ (α, β)`, then `φ` vanishes
everywhere on `[α, β]`. -/
theorem eqOn_zero_Icc_of_forall_integral_mul_eq_zero {α β : ℝ} (hab : α < β) {φ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc α β))
    (h : ∀ x : ℝ → ℝ, ContDiff ℝ ∞ x → tsupport x ⊆ Set.Ioo α β →
      ∫ s in α..β, φ s * x s = 0) :
    ∀ s ∈ Set.Icc α β, φ s = 0 := by
  have hφ_Ioo : ContinuousOn φ (Set.Ioo α β) := hφ.mono Set.Ioo_subset_Icc_self
  have hloc : LocallyIntegrableOn φ (Set.Ioo α β) MeasureTheory.volume :=
    hφ_Ioo.locallyIntegrableOn measurableSet_Ioo
  have hae : ∀ᵐ s ∂MeasureTheory.volume, s ∈ Set.Ioo α β → φ s = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg _hg_supp hgs => ?_
    have hint_eq : ∫ s, g s • φ s = ∫ s in α..β, φ s * g s := by
      rw [intervalIntegral.integral_of_le hab.le]
      have hcompl : ∀ s ∉ Set.Ioc α β, φ s * g s = 0 := fun s hs => by
        have hs' : s ∉ Set.Ioo α β := fun hmem => hs ⟨hmem.1, hmem.2.le⟩
        have hg0 : g s = 0 := image_eq_zero_of_notMem_tsupport fun hts => hs' (hgs hts)
        simp [hg0]
      rw [MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hcompl]
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
      dsimp only
      rw [smul_eq_mul, mul_comm]
    rw [hint_eq]
    exact h g hg hgs
  have hae_res : φ =ᵐ[MeasureTheory.volume.restrict (Set.Ioo α β)] (0 : ℝ → ℝ) :=
    (MeasureTheory.ae_restrict_iff' measurableSet_Ioo).mpr hae
  have hEq_Ioo : Set.EqOn φ (0 : ℝ → ℝ) (Set.Ioo α β) :=
    MeasureTheory.Measure.eqOn_open_of_ae_eq hae_res isOpen_Ioo hφ_Ioo continuousOn_const
  have hEq_Icc : Set.EqOn φ (0 : ℝ → ℝ) (Set.Icc α β) := by
    refine hEq_Ioo.of_subset_closure hφ continuousOn_const Set.Ioo_subset_Icc_self ?_
    rw [closure_Ioo hab.ne]
  exact fun s hs => hEq_Icc hs

/-- Fundamental lemma of the calculus of variations on `[α, β]` for smooth functions vanishing at
the endpoints `α` and `β`. -/
theorem eqOn_zero_Icc_of_forall_zeroBoundary_integral_mul_eq_zero {α β : ℝ} (hab : α < β)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc α β))
    (h : ∀ x : ℝ → ℝ, ContDiffOn ℝ ∞ x (Set.Icc α β) → x α = 0 → x β = 0 →
      ∫ s in α..β, φ s * x s = 0) :
    ∀ s ∈ Set.Icc α β, φ s = 0 := by
  refine eqOn_zero_Icc_of_forall_integral_mul_eq_zero hab hφ fun x hx hxs => ?_
  have hxα : x α = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
    Set.left_notMem_Ioo (hxs hmem)
  have hxβ : x β = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
    Set.right_notMem_Ioo (hxs hmem)
  exact h x hx.contDiffOn hxα hxβ

/-- Fundamental lemma of the calculus of variations on `[α, β]` for functions smooth on
`[α, β]`. -/
theorem eqOn_zero_Icc_of_forall_contDiffOn_integral_mul_eq_zero {α β : ℝ} (hab : α < β)
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Set.Icc α β))
    (h : ∀ x : ℝ → ℝ, ContDiffOn ℝ ∞ x (Set.Icc α β) → ∫ s in α..β, φ s * x s = 0) :
    ∀ s ∈ Set.Icc α β, φ s = 0 :=
  eqOn_zero_Icc_of_forall_zeroBoundary_integral_mul_eq_zero hab hφ fun x hx _ _ => h x hx

/-- Difference form of the fundamental lemma of the calculus of variations on `[α, β]` for smooth
test functions compactly supported in `(α, β)`. -/
theorem eqOn_Icc_of_forall_integral_mul_eq {α β : ℝ} (hab : α < β) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc α β)) (hψ : ContinuousOn ψ (Set.Icc α β))
    (h : ∀ x : ℝ → ℝ, ContDiff ℝ ∞ x → tsupport x ⊆ Set.Ioo α β →
      ∫ s in α..β, φ s * x s = ∫ s in α..β, ψ s * x s) :
    ∀ s ∈ Set.Icc α β, φ s = ψ s := by
  have hsub : ContinuousOn (fun s => φ s - ψ s) (Set.Icc α β) := hφ.sub hψ
  have hzero : ∀ s ∈ Set.Icc α β, φ s - ψ s = 0 := by
    refine eqOn_zero_Icc_of_forall_integral_mul_eq_zero hab hsub fun x hx hxs => ?_
    have hx_cont : ContinuousOn x (Set.Icc α β) := hx.contDiffOn.continuousOn
    have hφx : IntervalIntegrable (fun s => φ s * x s) MeasureTheory.volume α β :=
      (hφ.mul hx_cont).intervalIntegrable_of_Icc hab.le
    have hψx : IntervalIntegrable (fun s => ψ s * x s) MeasureTheory.volume α β :=
      (hψ.mul hx_cont).intervalIntegrable_of_Icc hab.le
    have hcongr : (∫ s in α..β, (φ s - ψ s) * x s) =
        ∫ s in α..β, (φ s * x s - ψ s * x s) :=
      intervalIntegral.integral_congr fun s _ => sub_mul (φ s) (ψ s) (x s)
    rw [hcongr, intervalIntegral.integral_sub hφx hψx, h x hx hxs, sub_self]
  exact fun s hs => sub_eq_zero.mp (hzero s hs)

/-- Difference form of the fundamental lemma of the calculus of variations on `[α, β]` for smooth
functions vanishing at the endpoints `α` and `β`. -/
theorem eqOn_Icc_of_forall_zeroBoundary_integral_mul_eq {α β : ℝ} (hab : α < β) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc α β)) (hψ : ContinuousOn ψ (Set.Icc α β))
    (h : ∀ x : ℝ → ℝ, ContDiffOn ℝ ∞ x (Set.Icc α β) → x α = 0 → x β = 0 →
      ∫ s in α..β, φ s * x s = ∫ s in α..β, ψ s * x s) :
    ∀ s ∈ Set.Icc α β, φ s = ψ s := by
  refine eqOn_Icc_of_forall_integral_mul_eq hab hφ hψ fun x hx hxs => ?_
  have hxα : x α = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
    Set.left_notMem_Ioo (hxs hmem)
  have hxβ : x β = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
    Set.right_notMem_Ioo (hxs hmem)
  exact h x hx.contDiffOn hxα hxβ

/-- Difference form of the fundamental lemma of the calculus of variations on `[α, β]` for
functions smooth on `[α, β]`. -/
theorem eqOn_Icc_of_forall_contDiffOn_integral_mul_eq {α β : ℝ} (hab : α < β) {φ ψ : ℝ → ℝ}
    (hφ : ContinuousOn φ (Set.Icc α β)) (hψ : ContinuousOn ψ (Set.Icc α β))
    (h : ∀ x : ℝ → ℝ, ContDiffOn ℝ ∞ x (Set.Icc α β) →
      ∫ s in α..β, φ s * x s = ∫ s in α..β, ψ s * x s) :
    ∀ s ∈ Set.Icc α β, φ s = ψ s :=
  eqOn_Icc_of_forall_zeroBoundary_integral_mul_eq hab hφ hψ fun x hx _ _ => h x hx

end Papers.arxiv_2307_08028
