module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Stettner, "Long run stochastic
   control problems with general discounting", arXiv:2306.14224,
   https://arxiv.org/abs/2306.14224. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14224.Defs
public import PaperLib.MeasureTheory.Constructions.MeasurableSelection

import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
import Mathlib.Topology.Compactness.Compact

/-!
# Span Seminorm, Quotient Banach Spaces, and Measurable Selectors

Span-norm calculus, Dobrushin–Hahn expectation oscillation bounds, quotient Banach spaces
`TimeSpanBCF` ($C_{sp}$) and `TimeSpanBM` ($B_{sp}$), Berge maximum continuity on compact
action spaces, and Kuratowski–Ryll–Nardzewski measurable selectors for Łukasz Stettner,
*Long run stochastic control problems with general discounting* (`arXiv:2306.14224`, Sections 2–3).

## Main declarations

- `Papers.«arxiv-2306.14224».BoundedMeasurable`: bounded Borel measurable functions $B(E)$ on a
  measurable space $E$.
- `Papers.«arxiv-2306.14224».integral_sub_integral_le_dobrushin_mul_rawSpan`: Dobrushin–Hahn
  expectation oscillation bound $\int h\,d\mu_1 - \int h\,d\mu_2 \le \Delta\,\|h\|_{sp}$.
- `Papers.«arxiv-2306.14224».TimeSpanBCF`: quotient Banach space $C_{sp}$ modulo time-slice
  additive constants under the span norm.
- `Papers.«arxiv-2306.14224».continuous_iSup_compact`,
  `Papers.«arxiv-2306.14224».continuous_iInf_compact`,
  `Papers.«arxiv-2306.14224».exists_measurable_argmax_compact`,
  `Papers.«arxiv-2306.14224».exists_measurable_argmin_compact`: parametric extrema continuity
  and Borel measurable selectors.

## Source correspondence

Corresponds to `Ge.tex` (`arXiv:2306.14224`, Section 2 lines
124–161 and 257–278, and Section 3 lines 393–407).

## Formalization notes

None in this module.
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter Finset Function MeasurableSpace MeasureTheory
  ProbabilityTheory Set
open scoped BoundedContinuousFunction ENNReal Topology

namespace Papers.arxiv_2306_14224

/-! ### 1. Span Seminorm Properties and Bounded Measurable Functions -/

section SpanCalculus

lemma rawSpan_nonneg {α : Type*} [Nonempty α] {f : α → ℝ}
    (hf : BddAbove (Set.range f)) (hf' : BddBelow (Set.range f)) :
    0 ≤ rawSpan f := by
  inhabit α
  rw [rawSpan_def]
  linarith [le_ciSup hf default, ciInf_le hf' default]

lemma sub_le_rawSpan {α : Type*} {f : α → ℝ}
    (hf : BddAbove (Set.range f)) (hf' : BddBelow (Set.range f))
    (x y : α) : f x - f y ≤ rawSpan f := by
  rw [rawSpan_def]
  linarith [le_ciSup hf x, ciInf_le hf' y]

lemma abs_sub_le_rawSpan {α : Type*} {f : α → ℝ}
    (hf : BddAbove (Set.range f)) (hf' : BddBelow (Set.range f))
    (x y : α) : |f x - f y| ≤ rawSpan f := by
  rw [abs_le]
  exact ⟨by linarith [sub_le_rawSpan hf hf' y x], sub_le_rawSpan hf hf' x y⟩

lemma rawSpan_le_of_forall_sub_le {α : Type*} [Nonempty α] {f : α → ℝ} {C : ℝ}
    (h : ∀ x y : α, f x - f y ≤ C) : rawSpan f ≤ C := by
  inhabit α
  rw [rawSpan_def]
  have hbddA : BddAbove (Set.range f) := ⟨f default + C, by
    rintro _ ⟨x, rfl⟩; linarith [h x default]⟩
  have hbddB : BddBelow (Set.range f) := ⟨f default - C, by
    rintro _ ⟨y, rfl⟩; linarith [h default y]⟩
  have h1 : ⨆ x, f x ≤ (⨅ y, f y) + C := by
    refine ciSup_le fun x ↦ ?_
    have h2 : f x - C ≤ ⨅ y, f y := le_ciInf fun y ↦ by linarith [h x y]
    linarith
  linarith

lemma rawSpan_le_two_mul_of_abs_le {α : Type*} [Nonempty α] {f : α → ℝ} {C : ℝ}
    (h : ∀ x, |f x| ≤ C) : rawSpan f ≤ 2 * C := by
  refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
  linarith [(abs_le.mp (h x)).2, (abs_le.mp (h y)).1]

lemma rawSpan_add_le {α : Type*} [Nonempty α] {f g : α → ℝ}
    (hfA : BddAbove (Set.range f)) (hfB : BddBelow (Set.range f))
    (hgA : BddAbove (Set.range g)) (hgB : BddBelow (Set.range g)) :
    rawSpan (f + g) ≤ rawSpan f + rawSpan g := by
  refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
  simp only [Pi.add_apply]
  linarith [sub_le_rawSpan hfA hfB x y, sub_le_rawSpan hgA hgB x y]

lemma rawSpan_neg {α : Type*} [Nonempty α] {f : α → ℝ}
    (hfA : BddAbove (Set.range f)) (hfB : BddBelow (Set.range f)) :
    rawSpan (-f) = rawSpan f := by
  have hfA' : BddAbove (Set.range (-f)) := by
    obtain ⟨m, hm⟩ := hfB
    exact ⟨-m, by rintro _ ⟨x, rfl⟩; simp only [Pi.neg_apply]; linarith [hm ⟨x, rfl⟩]⟩
  have hfB' : BddBelow (Set.range (-f)) := by
    obtain ⟨M, hM⟩ := hfA
    exact ⟨-M, by rintro _ ⟨x, rfl⟩; simp only [Pi.neg_apply]; linarith [hM ⟨x, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
    simp only [Pi.neg_apply]
    linarith [sub_le_rawSpan hfA hfB y x]
  · refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
    have hsub := sub_le_rawSpan hfA' hfB' y x
    simp only [Pi.neg_apply] at hsub
    linarith

lemma rawSpan_smul_nonneg {α : Type*} {c : ℝ} (hc : 0 ≤ c) (f : α → ℝ) :
    rawSpan (c • f) = c * rawSpan f := by
  rw [rawSpan_def, rawSpan_def]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← Real.mul_iSup_of_nonneg hc, ← Real.mul_iInf_of_nonneg hc]
  ring

lemma rawSpan_smul {α : Type*} [Nonempty α] (c : ℝ) {f : α → ℝ}
    (hfA : BddAbove (Set.range f)) (hfB : BddBelow (Set.range f)) :
    rawSpan (c • f) = |c| * rawSpan f := by
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, rawSpan_smul_nonneg hc]
  · rw [abs_of_nonpos hc]
    have hsm : c • f = (-c) • (-f) := by ext x; simp
    rw [hsm, rawSpan_smul_nonneg (neg_nonneg.mpr hc), rawSpan_neg hfA hfB]

lemma rawSpan_sub_const_right {α : Type*} [Nonempty α] {f : α → ℝ}
    (hfA : BddAbove (Set.range f)) (hfB : BddBelow (Set.range f)) (c : ℝ) :
    rawSpan (fun x ↦ f x - c) = rawSpan f := by
  have hA' : BddAbove (Set.range fun z ↦ f z - c) := by
    obtain ⟨M, hM⟩ := hfA
    exact ⟨M - c, by rintro _ ⟨z, rfl⟩; linarith [hM ⟨z, rfl⟩]⟩
  have hB' : BddBelow (Set.range fun z ↦ f z - c) := by
    obtain ⟨m, hm⟩ := hfB
    exact ⟨m - c, by rintro _ ⟨z, rfl⟩; linarith [hm ⟨z, rfl⟩]⟩
  refine le_antisymm ?_ ?_
  · exact rawSpan_le_of_forall_sub_le fun x y ↦ by linarith [sub_le_rawSpan hfA hfB x y]
  · exact rawSpan_le_of_forall_sub_le fun x y ↦ by
      have hsub : (f x - c) - (f y - c) ≤ rawSpan (fun z ↦ f z - c) := sub_le_rawSpan hA' hB' x y
      linarith

end SpanCalculus

/-- Bounded Borel measurable functions $B(E)$ on a measurable space $E$, equipped with the
uniform supremum norm. -/
structure BoundedMeasurable (E : Type*) [MeasurableSpace E] where
  /-- Underlying real-valued function on `E`. -/
  toFun : E → ℝ
  measurable_toFun : Measurable toFun
  bdd_range : ∃ C : ℝ, ∀ x, |toFun x| ≤ C

namespace BoundedMeasurable

/-- Constant bounded measurable function on `E`. -/
def const (E : Type*) [MeasurableSpace E] (c : ℝ) : BoundedMeasurable E where
  toFun _ := c
  measurable_toFun := measurable_const
  bdd_range := ⟨|c|, fun _ ↦ le_rfl⟩

variable {E : Type*} [MeasurableSpace E]

instance : CoeFun (BoundedMeasurable E) (fun _ ↦ E → ℝ) where
  coe := BoundedMeasurable.toFun

@[ext]
lemma ext {f g : BoundedMeasurable E} (h : ∀ x, f x = g x) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

lemma exists_nonneg_bound (f : BoundedMeasurable E) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := f.bdd_range
  exact ⟨max 0 C, le_max_left _ _, fun x ↦ (hC x).trans (le_max_right _ _)⟩

lemma bddAbove_range (f : BoundedMeasurable E) : BddAbove (Set.range f) := by
  obtain ⟨C, hC⟩ := f.bdd_range
  exact ⟨C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hC x)).2⟩

lemma bddBelow_range (f : BoundedMeasurable E) : BddBelow (Set.range f) := by
  obtain ⟨C, hC⟩ := f.bdd_range
  exact ⟨-C, by rintro _ ⟨x, rfl⟩; exact (abs_le.mp (hC x)).1⟩

/-- Embed a bounded continuous function into `BoundedMeasurable E`. -/
def ofBCF [TopologicalSpace E] [OpensMeasurableSpace E] (f : E →ᵇ ℝ) : BoundedMeasurable E where
  toFun := f
  measurable_toFun := f.continuous.measurable
  bdd_range := ⟨‖f‖, fun x ↦ f.norm_coe_le_norm x⟩

/-- Uniform supremum norm $\|f\|_\infty = \sup_{x \in E} |f(x)|$. -/
def supNorm (f : BoundedMeasurable E) : ℝ := ⨆ x : E, |f x|

lemma supNorm_nonneg (f : BoundedMeasurable E) : 0 ≤ f.supNorm := by
  rcases isEmpty_or_nonempty E with _ | ⟨⟨x₀⟩⟩
  · simp [supNorm]
  · obtain ⟨C, hC⟩ := f.bdd_range
    exact (abs_nonneg (f x₀)).trans (le_ciSup ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩ x₀)

lemma abs_coe_le_supNorm (f : BoundedMeasurable E) (x : E) : |f x| ≤ f.supNorm := by
  obtain ⟨C, hC⟩ := f.bdd_range
  exact le_ciSup ⟨C, by rintro _ ⟨y, rfl⟩; exact hC y⟩ x

lemma supNorm_le_of_abs_le (f : BoundedMeasurable E) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x, |f x| ≤ C) : f.supNorm ≤ C := by
  rcases isEmpty_or_nonempty E with _ | _
  · simp [supNorm, hC]
  · exact ciSup_le h

instance : Zero (BoundedMeasurable E) where zero := const E 0

instance : Add (BoundedMeasurable E) where
  add f g := {
    toFun := fun x ↦ f x + g x
    measurable_toFun := f.measurable_toFun.add g.measurable_toFun
    bdd_range := by
      obtain ⟨Cf, hCf⟩ := f.bdd_range
      obtain ⟨Cg, hCg⟩ := g.bdd_range
      exact ⟨Cf + Cg, fun x ↦ (abs_add_le _ _).trans (add_le_add (hCf x) (hCg x))⟩ }

instance : Neg (BoundedMeasurable E) where
  neg f := {
    toFun := fun x ↦ -f x
    measurable_toFun := f.measurable_toFun.neg
    bdd_range := by
      obtain ⟨Cf, hCf⟩ := f.bdd_range
      exact ⟨Cf, fun x ↦ by simpa using hCf x⟩ }

instance : SMul ℝ (BoundedMeasurable E) where
  smul c f := {
    toFun := fun x ↦ c * f x
    measurable_toFun := f.measurable_toFun.const_mul c
    bdd_range := by
      obtain ⟨Cf, hCf⟩ := f.bdd_range
      exact ⟨|c| * Cf, fun x ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hCf x) (abs_nonneg c)⟩ }

instance : AddCommGroup (BoundedMeasurable E) where
  add_assoc a b c := by ext x; exact add_assoc _ _ _
  zero_add a := by ext x; exact zero_add _
  add_zero a := by ext x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; exact neg_add_cancel _
  add_comm a b := by ext x; exact add_comm _ _

instance : Module ℝ (BoundedMeasurable E) where
  one_smul a := by ext x; exact one_mul _
  mul_smul c d a := by ext x; exact mul_assoc _ _ _
  smul_zero c := by ext x; exact mul_zero _
  smul_add c a b := by ext x; exact mul_add _ _ _
  add_smul c d a := by ext x; exact add_mul _ _ _
  zero_smul a := by ext x; exact zero_mul _

lemma integrable (f : BoundedMeasurable E) (μ : Measure E) [IsFiniteMeasure μ] :
    Integrable f μ := by
  obtain ⟨C, hC⟩ := f.bdd_range
  exact Integrable.of_bound f.measurable_toFun.aestronglyMeasurable C (ae_of_all _ hC)

end BoundedMeasurable

/-! ### 2. Dobrushin–Hahn Expectation Oscillation Bound -/

section DobrushinHahn

variable {E : Type*} [MeasurableSpace E] [Nonempty E]

/-- **Dobrushin–Hahn expectation oscillation bound** (cf. `\eqref{r3}`): for two probability
measures $\mu_1, \mu_2$ satisfying $\mu_1(B) - \mu_2(B) \le \Delta$ for all measurable $B$
and any bounded measurable function $h : E \to \mathbb{R}$,
$\int h\,d\mu_1 - \int h\,d\mu_2 \le \Delta\,\|h\|_{sp}$. -/
theorem integral_sub_integral_le_dobrushin_mul_rawSpan
    {μ₁ μ₂ : Measure E} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {Δ : ℝ}
    (hΔ : ∀ {B : Set E}, MeasurableSet B → (μ₁ B).toReal - (μ₂ B).toReal ≤ Δ)
    {h : E → ℝ} (hm : Measurable h)
    (hA : BddAbove (Set.range h)) (hB : BddBelow (Set.range h)) :
    (∫ y, h y ∂μ₁) - (∫ y, h y ∂μ₂) ≤ Δ * rawSpan h := by
  obtain ⟨H, hH⟩ := exists_isHahnDecomposition μ₂ μ₁
  set m : ℝ := ⨅ y, h y
  set M : ℝ := ⨆ y, h y
  have hm_le : ∀ y, m ≤ h y := fun y ↦ ciInf_le hB y
  have hle_M : ∀ y, h y ≤ M := fun y ↦ le_ciSup hA y
  have hbdd_h : ∀ y, |h y| ≤ max |m| |M| := fun y ↦ by
    rw [abs_le]
    exact ⟨by linarith [neg_abs_le m, hm_le y, le_max_left |m| |M|],
      by linarith [le_abs_self M, hle_M y, le_max_right |m| |M|]⟩
  have hint1 : Integrable h μ₁ :=
    Integrable.of_bound hm.aestronglyMeasurable (max |m| |M|) (ae_of_all _ hbdd_h)
  have hint2 : Integrable h μ₂ :=
    Integrable.of_bound hm.aestronglyMeasurable (max |m| |M|) (ae_of_all _ hbdd_h)
  have hpos : ∫ y in H, h y ∂μ₁ - ∫ y in H, h y ∂μ₂ ≤
      M * ((μ₁ H).toReal - (μ₂ H).toReal) := by
    have hmono := integral_mono_measure hH.le_on
      (ae_of_all _ fun y ↦ sub_nonneg.mpr (hle_M y))
      ((integrable_const M).sub hint1.integrableOn)
    rw [integral_sub (integrable_const M) hint2.integrableOn,
      integral_sub (integrable_const M) hint1.integrableOn,
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hmono
    simp only [Measure.real] at hmono
    linarith
  have hneg : ∫ y in Hᶜ, h y ∂μ₁ - ∫ y in Hᶜ, h y ∂μ₂ ≤
      (-m) * ((μ₁ H).toReal - (μ₂ H).toReal) := by
    have hmono := integral_mono_measure hH.ge_on_compl
      (ae_of_all _ fun y ↦ sub_nonneg.mpr (hm_le y))
      (hint2.integrableOn.sub (integrable_const m))
    rw [integral_sub hint1.integrableOn (integrable_const m),
      integral_sub hint2.integrableOn (integrable_const m),
      setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul] at hmono
    have hc1 : (μ₁ Hᶜ).toReal = 1 - (μ₁ H).toReal := by
      have hsum := measure_add_measure_compl (μ := μ₁) hH.measurableSet
      rw [measure_univ] at hsum
      have htr := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top μ₁ H) (measure_ne_top μ₁ Hᶜ),
        ENNReal.toReal_one] at htr
      linarith
    have hc2 : (μ₂ Hᶜ).toReal = 1 - (μ₂ H).toReal := by
      have hsum := measure_add_measure_compl (μ := μ₂) hH.measurableSet
      rw [measure_univ] at hsum
      have htr := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top μ₂ H) (measure_ne_top μ₂ Hᶜ),
        ENNReal.toReal_one] at htr
      linarith
    simp only [Measure.real, hc1, hc2] at hmono
    nlinarith
  have hsplit1 := integral_add_compl hH.measurableSet hint1
  have hsplit2 := integral_add_compl hH.measurableSet hint2
  have hdiff_le : (μ₁ H).toReal - (μ₂ H).toReal ≤ Δ := hΔ hH.measurableSet
  have hspan_nn : 0 ≤ rawSpan h := rawSpan_nonneg hA hB
  have hspan_eq : M - m = rawSpan h := rfl
  calc
    (∫ y, h y ∂μ₁) - (∫ y, h y ∂μ₂)
      = (∫ y in H, h y ∂μ₁ - ∫ y in H, h y ∂μ₂) +
          (∫ y in Hᶜ, h y ∂μ₁ - ∫ y in Hᶜ, h y ∂μ₂) := by linarith
    _ ≤ M * ((μ₁ H).toReal - (μ₂ H).toReal) + (-m) * ((μ₁ H).toReal - (μ₂ H).toReal) :=
      add_le_add hpos hneg
    _ = rawSpan h * ((μ₁ H).toReal - (μ₂ H).toReal) := by rw [← hspan_eq]; ring
    _ ≤ rawSpan h * Δ := mul_le_mul_of_nonneg_left hdiff_le hspan_nn
    _ = Δ * rawSpan h := mul_comm _ _

end DobrushinHahn

/-! ### 3. Quotient Banach Space `TimeSpanBCF` ($C_{sp}$) -/

/-- Quotient Banach space $C_{sp} = C_b(\mathbb{N} \times E) / {\sim}$ modulo time-slice
additive constants, realized canonically via representatives vanishing at `Classical.arbitrary E`
and normed by $\||w\|| = \sup_{i \in \mathbb{N}} \|w(i, \cdot)\|_{sp}$. -/
structure TimeSpanBCF (E : Type*) [TopologicalSpace E] [Nonempty E] where
  /-- Canonical sequence of time-slice representatives vanishing at `Classical.arbitrary E`. -/
  toSeq : ℕ → (E →ᵇ ℝ)
  zero_at_base : ∀ i, toSeq i (Classical.arbitrary E) = 0
  bdd_span : BddAbove (Set.range fun i ↦ rawSpan (toSeq i))

section QuotientBanachBCF

variable {E : Type*} [TopologicalSpace E] [Nonempty E]

namespace TimeSpanBCF

@[ext]
lemma ext {w₁ w₂ : TimeSpanBCF E} (h : ∀ i, w₁.toSeq i = w₂.toSeq i) : w₁ = w₂ := by
  cases w₁; cases w₂; simp only [mk.injEq]; exact funext h

/-- Project any bounded-span sequence $(f_i)_{i \in \mathbb{N}} \subset C_b(E)$ onto its
canonical `TimeSpanBCF` representative. -/
def ofSeq (f : ℕ → (E →ᵇ ℝ)) (hf : BddAbove (Set.range fun i ↦ rawSpan (f i))) :
    TimeSpanBCF E where
  toSeq i := f i - BoundedContinuousFunction.const E (f i (Classical.arbitrary E))
  zero_at_base i := by simp
  bdd_span := by
    obtain ⟨M, hM⟩ := hf
    refine ⟨M, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hsp := rawSpan_sub_const_right (f i).isBounded_range.bddAbove
      (f i).isBounded_range.bddBelow (f i (Classical.arbitrary E))
    change rawSpan (fun x ↦ f i x - f i (Classical.arbitrary E)) ≤ M
    rw [hsp]
    exact hM ⟨i, rfl⟩

@[simp]
lemma ofSeq_toSeq (f : ℕ → (E →ᵇ ℝ)) (hf : BddAbove (Set.range fun i ↦ rawSpan (f i))) (i : ℕ) :
    (ofSeq f hf).toSeq i = f i - BoundedContinuousFunction.const E (f i (Classical.arbitrary E)) :=
  rfl

/-- Span supremum norm $\||w\|| = \sup_{i \in \mathbb{N}} \|w(i, \cdot)\|_{sp}$. -/
def spanSupNorm (w : TimeSpanBCF E) : ℝ := ⨆ i : ℕ, rawSpan (w.toSeq i)

lemma spanSupNorm_nonneg (w : TimeSpanBCF E) : 0 ≤ w.spanSupNorm :=
  (rawSpan_nonneg (w.toSeq 0).isBounded_range.bddAbove
    (w.toSeq 0).isBounded_range.bddBelow).trans (le_ciSup w.bdd_span 0)

lemma rawSpan_le_spanSupNorm (w : TimeSpanBCF E) (i : ℕ) :
    rawSpan (w.toSeq i) ≤ w.spanSupNorm :=
  le_ciSup w.bdd_span i

lemma norm_toSeq_le_spanSupNorm (w : TimeSpanBCF E) (i : ℕ) :
    ‖w.toSeq i‖ ≤ w.spanSupNorm := by
  refine (BoundedContinuousFunction.norm_le (w.spanSupNorm_nonneg)).2 fun x ↦ ?_
  have h1 := abs_sub_le_rawSpan (w.toSeq i).isBounded_range.bddAbove
    (w.toSeq i).isBounded_range.bddBelow x (Classical.arbitrary E)
  rw [w.zero_at_base i, sub_zero] at h1
  exact h1.trans (w.rawSpan_le_spanSupNorm i)

lemma spanSupNorm_le_of_forall_rawSpan_le (w : TimeSpanBCF E) {C : ℝ}
    (h : ∀ i, rawSpan (w.toSeq i) ≤ C) : w.spanSupNorm ≤ C :=
  ciSup_le h

instance : Zero (TimeSpanBCF E) where
  zero := {
    toSeq := fun _ ↦ 0
    zero_at_base := fun _ ↦ rfl
    bdd_span := ⟨0, by rintro _ ⟨i, rfl⟩; simp [rawSpan_def]⟩ }

instance : Add (TimeSpanBCF E) where
  add w₁ w₂ := {
    toSeq := fun i ↦ w₁.toSeq i + w₂.toSeq i
    zero_at_base := fun i ↦ by simp [w₁.zero_at_base i, w₂.zero_at_base i]
    bdd_span := ⟨w₁.spanSupNorm + w₂.spanSupNorm, by
      rintro _ ⟨i, rfl⟩
      exact (rawSpan_add_le (w₁.toSeq i).isBounded_range.bddAbove
        (w₁.toSeq i).isBounded_range.bddBelow (w₂.toSeq i).isBounded_range.bddAbove
        (w₂.toSeq i).isBounded_range.bddBelow).trans
        (add_le_add (w₁.rawSpan_le_spanSupNorm i) (w₂.rawSpan_le_spanSupNorm i))⟩ }

instance : Neg (TimeSpanBCF E) where
  neg w := {
    toSeq := fun i ↦ -w.toSeq i
    zero_at_base := fun i ↦ by simp [w.zero_at_base i]
    bdd_span := ⟨w.spanSupNorm, by
      rintro _ ⟨i, rfl⟩
      change rawSpan (- (w.toSeq i : E → ℝ)) ≤ w.spanSupNorm
      rw [rawSpan_neg (w.toSeq i).isBounded_range.bddAbove (w.toSeq i).isBounded_range.bddBelow]
      exact w.rawSpan_le_spanSupNorm i⟩ }

instance : SMul ℝ (TimeSpanBCF E) where
  smul c w := {
    toSeq := fun i ↦ c • w.toSeq i
    zero_at_base := fun i ↦ by simp [w.zero_at_base i]
    bdd_span := ⟨|c| * w.spanSupNorm, by
      rintro _ ⟨i, rfl⟩
      change rawSpan (c • (w.toSeq i : E → ℝ)) ≤ |c| * w.spanSupNorm
      rw [rawSpan_smul c (w.toSeq i).isBounded_range.bddAbove (w.toSeq i).isBounded_range.bddBelow]
      exact mul_le_mul_of_nonneg_left (w.rawSpan_le_spanSupNorm i) (abs_nonneg c)⟩ }

instance : Sub (TimeSpanBCF E) where
  sub w₁ w₂ := w₁ + (-w₂)

instance : Norm (TimeSpanBCF E) where norm := spanSupNorm

lemma norm_def (w : TimeSpanBCF E) : ‖w‖ = w.spanSupNorm := rfl

instance : NormedAddCommGroup (TimeSpanBCF E) where
  add_assoc a b c := by ext i x; exact add_assoc _ _ _
  zero_add a := by ext i x; exact zero_add _
  add_zero a := by ext i x; exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext i x; exact neg_add_cancel _
  add_comm a b := by ext i x; exact add_comm _ _
  sub_eq_add_neg _ _ := rfl
  dist w₁ w₂ := (w₁ - w₂).spanSupNorm
  dist_eq w₁ w₂ := by
    have hneg : -w₁ + w₂ = -(w₁ - w₂) := by
      ext i x
      change -((w₁.toSeq i) x) + (w₂.toSeq i) x = -((w₁.toSeq i) x - (w₂.toSeq i) x)
      ring
    change (w₁ - w₂).spanSupNorm = (-w₁ + w₂).spanSupNorm
    rw [hneg]
    simp only [spanSupNorm]; congr 1; ext i
    exact (rawSpan_neg ((w₁ - w₂).toSeq i).isBounded_range.bddAbove
      ((w₁ - w₂).toSeq i).isBounded_range.bddBelow).symm
  dist_self w := by
    have hsub : w - w = 0 := by ext i x; exact sub_self _
    rw [hsub]
    exact le_antisymm (spanSupNorm_le_of_forall_rawSpan_le 0 fun _ ↦ by
        change rawSpan (0 : E → ℝ) ≤ 0
        simp [rawSpan_def])
      (spanSupNorm_nonneg 0)
  dist_comm w₁ w₂ := by
    have hneg : w₁ - w₂ = -(w₂ - w₁) := by
      refine TimeSpanBCF.ext fun i ↦ BoundedContinuousFunction.ext fun x ↦ ?_
      change (w₁.toSeq i) x - (w₂.toSeq i) x = -((w₂.toSeq i) x - (w₁.toSeq i) x)
      ring
    rw [hneg]
    simp only [spanSupNorm]; congr 1; ext i
    exact rawSpan_neg ((w₂ - w₁).toSeq i).isBounded_range.bddAbove
      ((w₂ - w₁).toSeq i).isBounded_range.bddBelow
  dist_triangle w₁ w₂ w₃ := by
    have hsplit : w₁ - w₃ = (w₁ - w₂) + (w₂ - w₃) := by
      refine TimeSpanBCF.ext fun i ↦ BoundedContinuousFunction.ext fun x ↦ ?_
      change (w₁.toSeq i) x - (w₃.toSeq i) x =
        ((w₁.toSeq i) x - (w₂.toSeq i) x) + ((w₂.toSeq i) x - (w₃.toSeq i) x)
      ring
    rw [hsplit]
    exact spanSupNorm_le_of_forall_rawSpan_le _ fun i ↦
      (rawSpan_add_le ((w₁ - w₂).toSeq i).isBounded_range.bddAbove
        ((w₁ - w₂).toSeq i).isBounded_range.bddBelow ((w₂ - w₃).toSeq i).isBounded_range.bddAbove
        ((w₂ - w₃).toSeq i).isBounded_range.bddBelow).trans
        (add_le_add ((w₁ - w₂).rawSpan_le_spanSupNorm i) ((w₂ - w₃).rawSpan_le_spanSupNorm i))
  edist_dist w₁ w₂ := (ENNReal.ofReal_eq_coe_nnreal (w₁ - w₂).spanSupNorm_nonneg).symm
  eq_of_dist_eq_zero {w₁ w₂} h0 := by
    have hsp : (w₁ - w₂).spanSupNorm = 0 := h0
    ext i x
    have hi := (w₁ - w₂).norm_toSeq_le_spanSupNorm i
    rw [hsp, norm_le_zero_iff] at hi
    exact sub_eq_zero.mp (congrArg (fun f ↦ f x) hi)

instance : NormedSpace ℝ (TimeSpanBCF E) where
  one_smul a := by ext i x; exact one_mul _
  mul_smul c d a := by ext i x; exact mul_assoc _ _ _
  smul_zero c := by ext i x; exact mul_zero _
  smul_add c a b := by ext i x; exact mul_add _ _ _
  add_smul c d a := by ext i x; exact add_mul _ _ _
  zero_smul a := by ext i x; exact zero_mul _
  norm_smul_le c w := by
    refine spanSupNorm_le_of_forall_rawSpan_le (c • w) fun i ↦ ?_
    change rawSpan (c • (w.toSeq i : E → ℝ)) ≤ ‖c‖ * w.spanSupNorm
    rw [rawSpan_smul c (w.toSeq i).isBounded_range.bddAbove (w.toSeq i).isBounded_range.bddBelow,
      Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (w.rawSpan_le_spanSupNorm i) (abs_nonneg c)

instance : CompleteSpace (TimeSpanBCF E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  rw [Metric.cauchySeq_iff] at hu
  have hu_i : ∀ i : ℕ, CauchySeq (fun n ↦ (u n).toSeq i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hd : (u m - u n).spanSupNorm < ε := hN m hm n hn
    rw [dist_eq_norm]
    exact ((u m - u n).norm_toSeq_le_spanSupNorm i).trans_lt hd
  have hex_i : ∀ i : ℕ, ∃ f : E →ᵇ ℝ, Tendsto (fun n ↦ (u n).toSeq i) atTop (𝓝 f) := fun i ↦
    cauchySeq_tendsto_of_complete (hu_i i)
  let lim_i : ℕ → (E →ᵇ ℝ) := fun i ↦ (hex_i i).choose
  have hlim_i : ∀ i : ℕ, Tendsto (fun n ↦ (u n).toSeq i) atTop (𝓝 (lim_i i)) := fun i ↦
    (hex_i i).choose_spec
  have hlim_pt : ∀ (i : ℕ) (x : E),
      Tendsto (fun n ↦ (u n).toSeq i x) atTop (𝓝 (lim_i i x)) := by
    intro i x
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp (hlim_i i)) ε hε] with n hn
    rw [Real.dist_eq]
    exact ((u n).toSeq i - lim_i i).norm_coe_le_norm x |>.trans_lt
      (by simpa [dist_eq_norm] using hn)
  have hbase : ∀ i : ℕ, lim_i i (Classical.arbitrary E) = 0 := by
    intro i
    have heval := hlim_pt i (Classical.arbitrary E)
    simp only [(u _).zero_at_base i] at heval
    exact tendsto_nhds_unique heval tendsto_const_nhds
  obtain ⟨N₀, hN₀⟩ := hu 1 zero_lt_one
  have hbdd_lim : BddAbove (Set.range fun i ↦ rawSpan (lim_i i)) := by
    refine ⟨(u N₀).spanSupNorm + 1, ?_⟩
    rintro _ ⟨i, rfl⟩
    refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
    refine le_of_tendsto_of_tendsto'
      (((hlim_pt i x).sub (hlim_pt i y)).comp (tendsto_add_atTop_nat N₀))
      tendsto_const_nhds fun m ↦ ?_
    dsimp only [Function.comp_def]
    have hd : (u (m + N₀) - u N₀).spanSupNorm ≤ 1 :=
      (hN₀ (m + N₀) (Nat.le_add_left N₀ m) N₀ le_rfl).le
    have hsub1 := sub_le_rawSpan ((u (m + N₀) - u N₀).toSeq i).isBounded_range.bddAbove
      ((u (m + N₀) - u N₀).toSeq i).isBounded_range.bddBelow x y
    have hsub2 := sub_le_rawSpan ((u N₀).toSeq i).isBounded_range.bddAbove
      ((u N₀).toSeq i).isBounded_range.bddBelow x y
    have hsp1 := ((u (m + N₀) - u N₀).rawSpan_le_spanSupNorm i).trans hd
    have hsp2 := (u N₀).rawSpan_le_spanSupNorm i
    change (u (m + N₀)).toSeq i x - (u N₀).toSeq i x -
      ((u (m + N₀)).toSeq i y - (u N₀).toSeq i y) ≤ _ at hsub1
    linarith
  let w : TimeSpanBCF E := ⟨lim_i, hbase, hbdd_lim⟩
  refine ⟨w, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  change (u n - w).spanSupNorm < ε
  refine (spanSupNorm_le_of_forall_rawSpan_le (u n - w) fun i ↦ ?_).trans_lt (half_lt_self hε)
  refine rawSpan_le_of_forall_sub_le fun x y ↦ ?_
  have hpt : Tendsto (fun m ↦ ((u n).toSeq i x - (u m).toSeq i x) -
      ((u n).toSeq i y - (u m).toSeq i y)) atTop
      (𝓝 (((u n).toSeq i x - lim_i i x) - ((u n).toSeq i y - lim_i i y))) :=
    (tendsto_const_nhds.sub (hlim_pt i x)).sub (tendsto_const_nhds.sub (hlim_pt i y))
  refine le_of_tendsto_of_tendsto' (hpt.comp (tendsto_add_atTop_nat N))
    tendsto_const_nhds fun m ↦ ?_
  dsimp only [Function.comp_def]
  have hd : (u n - u (m + N)).spanSupNorm ≤ ε / 2 :=
    (hN n hn (m + N) (Nat.le_add_left N m)).le
  have hsub := sub_le_rawSpan ((u n - u (m + N)).toSeq i).isBounded_range.bddAbove
    ((u n - u (m + N)).toSeq i).isBounded_range.bddBelow x y
  exact hsub.trans (((u n - u (m + N)).rawSpan_le_spanSupNorm i).trans hd)

end TimeSpanBCF

end QuotientBanachBCF

/-! ### 4. Berge Maximum Continuity and Borel Measurable Selectors -/

section BergeContinuity

variable {E U : Type*} [TopologicalSpace E] [TopologicalSpace U] [CompactSpace U] [Nonempty U]

/-- **Berge maximum continuity**: if $U$ is compact and nonempty and $H : E \times U \to \mathbb{R}$
is jointly continuous, then $x \mapsto \sup_{a \in U} H(x, a)$ is continuous on $E$. -/
theorem continuous_iSup_compact {H : E × U → ℝ} (hH : Continuous H) :
    Continuous (fun x : E ↦ ⨆ a : U, H (x, a)) := by
  let S : E → ℝ := fun x ↦ ⨆ a : U, H (x, a)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_x₀ : Continuous (fun a : U ↦ H (x₀, a)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_x₀.continuousOn
  have hbdd_x₀ : BddAbove (Set.range fun a : U ↦ H (x₀, a)) := by
    simpa using isCompact_univ.bddAbove_image hcont_x₀.continuousOn
  have hS_x₀ : S x₀ = H (x₀, a₀) :=
    le_antisymm (ciSup_le fun a ↦ ha₀ (mem_univ a)) (le_ciSup hbdd_x₀ a₀)
  have hlow : ∀ᶠ x in 𝓝 x₀, S x₀ - ε < S x := by
    have hcont_a₀ : Continuous (fun x : E ↦ H (x, a₀)) :=
      hH.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(Metric.tendsto_nhds.mp (hcont_a₀.tendsto x₀)) ε hε] with x hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hx
    have hbdd_x : BddAbove (Set.range fun a : U ↦ H (x, a)) := by
      simpa using isCompact_univ.bddAbove_image
        (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hle : H (x, a₀) ≤ S x := le_ciSup hbdd_x a₀
    linarith
  have hhigh : ∀ᶠ x in 𝓝 x₀, S x < S x₀ + ε := by
    have hopen : IsOpen {p : E × U | H p < S x₀ + ε / 2} := isOpen_lt hH continuous_const
    have hsub : ({x₀} : Set E) ×ˢ (Set.univ : Set U) ⊆ {p : E × U | H p < S x₀ + ε / 2} := by
      rintro ⟨x', a⟩ ⟨hx', _⟩
      have hx'eq : x' = x₀ := hx'
      subst hx'eq
      simp only [mem_ofPred_eq]
      have hle : H (x', a) ≤ S x' := (ha₀ (mem_univ a)).trans_eq hS_x₀.symm
      linarith [half_pos hε]
    obtain ⟨W, V, hW, _, hx₀W, hunivV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
    filter_upwards [hW.mem_nhds (hx₀W (mem_singleton x₀))] with x hxW
    have hbd : S x ≤ S x₀ + ε / 2 := by
      refine ciSup_le fun a ↦ ?_
      have hp : (x, a) ∈ {p : E × U | H p < S x₀ + ε / 2} :=
        hWV (mk_mem_prod hxW (hunivV (mem_univ a)))
      exact hp.le
    linarith [half_pos hε]
  filter_upwards [hlow, hhigh] with x h1 h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

/-- **Berge minimum continuity**: if $U$ is compact and nonempty and $H : E \times U \to \mathbb{R}$
is jointly continuous, then $x \mapsto \inf_{a \in U} H(x, a)$ is continuous on $E$. -/
theorem continuous_iInf_compact {H : E × U → ℝ} (hH : Continuous H) :
    Continuous (fun x : E ↦ ⨅ a : U, H (x, a)) := by
  let S : E → ℝ := fun x ↦ ⨅ a : U, H (x, a)
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hcont_x₀ : Continuous (fun a : U ↦ H (x₀, a)) :=
    hH.comp (continuous_const.prodMk continuous_id)
  obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hcont_x₀.continuousOn
  have hbdd_x₀ : BddBelow (Set.range fun a : U ↦ H (x₀, a)) := by
    simpa using isCompact_univ.bddBelow_image hcont_x₀.continuousOn
  have hS_x₀ : S x₀ = H (x₀, a₀) :=
    le_antisymm (ciInf_le hbdd_x₀ a₀) (le_ciInf fun a ↦ ha₀ (mem_univ a))
  have hhigh : ∀ᶠ x in 𝓝 x₀, S x < S x₀ + ε := by
    have hcont_a₀ : Continuous (fun x : E ↦ H (x, a₀)) :=
      hH.comp (continuous_id.prodMk continuous_const)
    filter_upwards [(Metric.tendsto_nhds.mp (hcont_a₀.tendsto x₀)) ε hε] with x hx
    rw [Real.dist_eq, abs_sub_lt_iff] at hx
    have hbdd_x : BddBelow (Set.range fun a : U ↦ H (x, a)) := by
      simpa using isCompact_univ.bddBelow_image
        (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
    have hle : S x ≤ H (x, a₀) := ciInf_le hbdd_x a₀
    linarith
  have hlow : ∀ᶠ x in 𝓝 x₀, S x₀ - ε < S x := by
    have hopen : IsOpen {p : E × U | S x₀ - ε / 2 < H p} := isOpen_lt continuous_const hH
    have hsub : ({x₀} : Set E) ×ˢ (Set.univ : Set U) ⊆ {p : E × U | S x₀ - ε / 2 < H p} := by
      rintro ⟨x', a⟩ ⟨hx', _⟩
      have hx'eq : x' = x₀ := hx'
      subst hx'eq
      simp only [mem_ofPred_eq]
      have hle : S x' ≤ H (x', a) := hS_x₀.trans_le (ha₀ (mem_univ a))
      linarith [half_pos hε]
    obtain ⟨W, V, hW, _, hx₀W, hunivV, hWV⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hopen hsub
    filter_upwards [hW.mem_nhds (hx₀W (mem_singleton x₀))] with x hxW
    have hbd : S x₀ - ε / 2 ≤ S x := by
      refine le_ciInf fun a ↦ ?_
      have hp : (x, a) ∈ {p : E × U | S x₀ - ε / 2 < H p} :=
        hWV (mk_mem_prod hxW (hunivV (mem_univ a)))
      exact hp.le
    linarith [half_pos hε]
  filter_upwards [hlow, hhigh] with x h1 h2
  rw [Real.dist_eq, abs_sub_lt_iff]
  exact ⟨by linarith, by linarith⟩

end BergeContinuity

section MeasurableSelectors

variable {E U : Type*} [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  [MetricSpace U] [CompactSpace U] [Nonempty U] [MeasurableSpace U] [BorelSpace U]

/-- **Borel measurable argmax selector**: when $U$ is a nonempty compact metric space and
$H : E \times U \to \mathbb{R}$ is jointly continuous on a Borel topological space $E$,
there exists a measurable selector $u : E \to U$ attaining $\sup_{a \in U} H(x, a)$ everywhere. -/
theorem exists_measurable_argmax_compact {H : E × U → ℝ} (hH : Continuous H) :
    ∃ u : E → U, Measurable u ∧ ∀ x : E, H (x, u x) = ⨆ a : U, H (x, a) := by
  have : CompleteSpace U := completeSpace_iff_isComplete_univ.mpr isCompact_univ.isComplete
  let S : E → ℝ := fun x ↦ ⨆ a : U, H (x, a)
  have hS_cont : Continuous S := continuous_iSup_compact hH
  let Φ : E → Set U := fun x ↦ {a : U | H (x, a) = S x}
  have h_ne : ∀ x : E, (Φ x).Nonempty := by
    intro x
    have hcont_x : Continuous (fun a : U ↦ H (x, a)) :=
      hH.comp (continuous_const.prodMk continuous_id)
    obtain ⟨a₀, _, ha₀⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hcont_x.continuousOn
    have hbdd_x : BddAbove (Set.range fun a : U ↦ H (x, a)) := by
      simpa using isCompact_univ.bddAbove_image hcont_x.continuousOn
    exact ⟨a₀, le_antisymm (le_ciSup hbdd_x a₀) (ciSup_le fun a ↦ ha₀ (mem_univ a))⟩
  have h_closed : ∀ x : E, IsClosed (Φ x) := fun x ↦
    isClosed_eq (hH.comp (continuous_const.prodMk continuous_id)) continuous_const
  have h_effros : IsEffrosMeasurable Φ := by
    intro V hV
    obtain ⟨y, hy⟩ := TopologicalSpace.exists_dense_seq U
    let idx := {p : ℕ × ℕ // Metric.closedBall (y p.1) ((1 / 2 : ℝ) ^ p.2) ⊆ V}
    have hV_union : V = ⋃ q : idx, Metric.closedBall (y q.1.1) ((1 / 2 : ℝ) ^ q.1.2) := by
      refine Subset.antisymm (fun a haV ↦ ?_) (iUnion_subset fun q ↦ q.2)
      obtain ⟨r, hr0, hrV⟩ := Metric.isOpen_iff.mp hV a haV
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (half_pos hr0) one_half_lt_one
      have hm_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ m := by positivity
      obtain ⟨k, hk⟩ := Metric.mem_closure_range_iff.mp (hy a) ((1 / 2 : ℝ) ^ m) hm_pos
      have hsub : Metric.closedBall (y k) ((1 / 2 : ℝ) ^ m) ⊆ V := by
        refine Subset.trans (fun z hz ↦ ?_) hrV
        rw [Metric.mem_ball]
        rw [Metric.mem_closedBall] at hz
        have htri : dist z a ≤ dist z (y k) + dist (y k) a := dist_triangle _ _ _
        have hya : dist (y k) a < (1 / 2 : ℝ) ^ m := by simpa [dist_comm] using hk
        linarith
      exact mem_iUnion.mpr ⟨⟨(k, m), hsub⟩, Metric.mem_closedBall.mpr hk.le⟩
    rw [hV_union, SetValuedMap.preimage_iUnion]
    refine MeasurableSet.iUnion fun q ↦ ?_
    let K : Set U := Metric.closedBall (y q.1.1) ((1 / 2 : ℝ) ^ q.1.2)
    have hK_comp : IsCompact K := Metric.isClosed_closedBall.isCompact
    have hK_ne : K.Nonempty := ⟨y q.1.1, Metric.mem_closedBall_self (by positivity)⟩
    let SK : E → ℝ := fun x ↦ sSup ((fun a : U ↦ H (x, a)) '' K)
    have hSK_cont : Continuous SK := by
      have : CompactSpace K := isCompact_iff_compactSpace.mp hK_comp
      have : Nonempty K := hK_ne.to_subtype
      have heq : SK = fun x : E ↦ ⨆ b : K, H (x, b.1) := by
        ext x; simp only [SK, sSup_image']
      rw [heq]
      exact continuous_iSup_compact
        (hH.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
    have hset_eq : SetValuedMap.preimage Φ K = {x : E | SK x = S x} := by
      ext x
      simp only [SetValuedMap.mem_preimage_iff, mem_ofPred_eq, Φ]
      have hcont_x : Continuous (fun a : U ↦ H (x, a)) :=
        hH.comp (continuous_const.prodMk continuous_id)
      have hbdd_x : BddAbove (Set.range fun a : U ↦ H (x, a)) := by
        simpa using isCompact_univ.bddAbove_image hcont_x.continuousOn
      refine ⟨?_, ?_⟩
      · rintro ⟨a, haΦ, haK⟩
        refine le_antisymm ?_ ?_
        · refine csSup_le (hK_ne.image _) ?_
          rintro _ ⟨b, _, rfl⟩
          exact le_ciSup hbdd_x b
        · rw [← haΦ]
          exact le_csSup (hK_comp.bddAbove_image hcont_x.continuousOn) ⟨a, haK, rfl⟩
      · intro heq
        obtain ⟨a, haK, ha_max⟩ := hK_comp.exists_isMaxOn hK_ne hcont_x.continuousOn
        have hSK_eq : SK x = H (x, a) :=
          le_antisymm (csSup_le (hK_ne.image _) (by rintro _ ⟨b, hbK, rfl⟩; exact ha_max hbK))
            (le_csSup (hK_comp.bddAbove_image hcont_x.continuousOn) ⟨a, haK, rfl⟩)
        exact ⟨a, hSK_eq.symm.trans heq, haK⟩
    rw [hset_eq]
    exact (isClosed_eq hSK_cont hS_cont).measurableSet
  exact ⟨measurableSelection h_ne h_closed h_effros,
    measurable_measurableSelection h_ne h_closed h_effros,
    fun x ↦ measurableSelection_mem h_ne h_closed h_effros x⟩

/-- **Borel measurable argmin selector**: when $U$ is a nonempty compact metric space and
$H : E \times U \to \mathbb{R}$ is jointly continuous on a Borel topological space $E$,
there exists a measurable selector $u : E \to U$ attaining $\inf_{a \in U} H(x, a)$ everywhere. -/
theorem exists_measurable_argmin_compact {H : E × U → ℝ} (hH : Continuous H) :
    ∃ u : E → U, Measurable u ∧ ∀ x : E, H (x, u x) = ⨅ a : U, H (x, a) := by
  obtain ⟨u, hum, hu_max⟩ := exists_measurable_argmax_compact hH.neg
  refine ⟨u, hum, fun x ↦ ?_⟩
  have hbd_above : BddAbove (Set.range fun b : U ↦ -H (x, b)) := by
    simpa using isCompact_univ.bddAbove_image
      (hH.neg.comp (continuous_const.prodMk continuous_id)).continuousOn
  have hbd_below : BddBelow (Set.range fun b : U ↦ H (x, b)) := by
    simpa using isCompact_univ.bddBelow_image
      (hH.comp (continuous_const.prodMk continuous_id)).continuousOn
  refine le_antisymm (le_ciInf fun b ↦ ?_) (ciInf_le hbd_below (u x))
  have hle : (-H) (x, b) ≤ (-H) (x, u x) := (hu_max x) ▸ le_ciSup hbd_above b
  simp only [Pi.neg_apply] at hle
  linarith

end MeasurableSelectors

end Papers.arxiv_2306_14224
