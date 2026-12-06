module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Keyi Chen, Francesco Orabona,
"Generalized Implicit Follow-The-Regularized-Leader", arXiv:2306.00201 (v1),
https://arxiv.org/abs/2306.00201. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.Convex.NormedConvexDuality
public import PaperLib.Optimization.MonotoneOperator.Yosida

import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Extended-Real Convex Analysis and Fenchel Conjugate Properties

Foundational extended-real convex analysis definitions, indicator functions, subgradient strong
convexity, the Fenchel–Young inequality, and subdifferential/conjugate reciprocity on real
inner product and Hilbert spaces (`def.tex`, `arXiv:2306.00201v1`).

## Main declarations

* Properness, closedness, convexity (`def.tex:3-4`): `IsProperEReal` (`TauCeti.IsProper`),
  `IsClosedEReal`, `isClosedEReal_iff_lowerSemicontinuous`, `IsConvexEReal`,
  `isConvexEReal_coe_iff`.
* Indicator function (`def.tex:7-8`): `indicatorEReal` (`MonotoneOperator.indicatorEReal`),
  `indicatorEReal_of_mem`, `indicatorEReal_of_notMem`, `isProperEReal_indicatorEReal_iff`,
  `isClosedEReal_indicatorEReal_iff`, `isConvexEReal_indicatorEReal_iff`,
  `mem_subdifferential_indicatorEReal_iff`, `mem_subdifferential_coe_add_indicatorEReal_iff`.
* Subgradient strong convexity (`def.tex:10`): `IsSubgradStronglyConvexOn`,
  `isSubgradStronglyConvexOn_coe_of_isStronglyConvexWrt`,
  `isStronglyConvexWrt_of_isSubgradStronglyConvexOn_coe`,
  `inner_sub_subgrad_ge_of_isSubgradStronglyConvexOn`, and minimizer uniqueness lemmas.
* Fenchel–Young and conjugate reciprocity (`def.tex:12-36`, Theorem 2.1):
  `fenchel_young_ereal`, `fenchel_young_real`, `mem_subdifferential_iff_isMaxOn_inner_sub`,
  `mem_subdifferential_iff_isMax_inner_sub`, `props_fenchel_proper_tfae`,
  `mem_subdifferential_iff_add_fenchelConjugate_eq_inner`,
  `mem_subdifferential_coe_iff_fenchelConjugate_eq`, `props_fenchel_closed_convex_tfae`,
  `mem_subdifferential_iff_mem_subdifferential_fenchelConjugate_of_closed_convex`,
  `mem_subdifferential_iff_gradient_fenchelConjugate_eq`.

## Source correspondence notes

In `def.tex` (`arXiv:2306.00201v1`), line 11 writes `M` in the
quadratic coefficient of `L`-smoothness, and line 10 states strong convexity for `V ⊆ int dom f`
whereas later sections apply duality to `ψ_t + i_V` where `V` need not have nonempty interior;
`IsSubgradStronglyConvexOn` therefore requires convexity of `V` without `V ⊆ int dom f`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped BigOperators InnerProductSpace Gradient

namespace Papers.arxiv_2306_00201

/-! ### Extended-real properness, closedness, and convexity -/

section ProperClosedConvex
variable {E : Type*}

/-- An extended-real function `f : E → EReal` is *proper* if it never takes the value `⊥` and is
not identically `⊤` (`∃ x, f x ≠ ⊤`), aliasing `TauCeti.IsProper`. -/
@[nolint defsWithUnderscore]
abbrev IsProperEReal (f : E → EReal) : Prop := TauCeti.IsProper f

/-- Defining formula of `Papers.«arxiv-2306.00201».IsProperEReal`. -/
theorem isProperEReal_def (f : E → EReal) :
    IsProperEReal f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ := TauCeti.isProper_iff

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».IsProperEReal`. -/
@[grind =]
theorem isProperEReal_iff {f : E → EReal} :
    IsProperEReal f ↔ (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤ := TauCeti.isProper_iff

/-- A proper extended-real function never assumes `⊥`. -/
theorem IsProperEReal.ne_bot {f : E → EReal} (hf : IsProperEReal f) (x : E) : f x ≠ ⊥ :=
  TauCeti.IsProper.ne_bot hf x

/-- A proper extended-real function is finite at some point. -/
theorem IsProperEReal.exists_finite {f : E → EReal} (hf : IsProperEReal f) :
    ∃ x, f x ≠ ⊥ ∧ f x ≠ ⊤ :=
  let ⟨x, hx⟩ := TauCeti.IsProper.exists_ne_top hf; ⟨x, TauCeti.IsProper.ne_bot hf x, hx⟩

/-- A proper extended-real function takes a finite value (not `⊤`) at some point. -/
theorem IsProperEReal.exists_ne_top {f : E → EReal} (hf : IsProperEReal f) : ∃ x, f x ≠ ⊤ :=
  TauCeti.IsProper.exists_ne_top hf

/-- Every real-valued function on a nonempty type, coerced into `EReal`, is proper. -/
theorem isProperEReal_coe [Nonempty E] (g : E → ℝ) : IsProperEReal (fun x ↦ (g x : EReal)) :=
  TauCeti.isProper_coe g

end ProperClosedConvex

section ClosedEReal
variable {E : Type*} [TopologicalSpace E]

/-- An extended-real function `f : E → EReal` is *closed* if every sublevel set `{x | f x ≤ α}`
for `α : ℝ` is closed. -/
@[expose, nolint defsWithUnderscore]
def IsClosedEReal (f : E → EReal) : Prop :=
  ∀ α : ℝ, IsClosed {x : E | f x ≤ (α : EReal)}

/-- Defining formula of `Papers.«arxiv-2306.00201».IsClosedEReal`. -/
theorem isClosedEReal_def (f : E → EReal) :
    IsClosedEReal f ↔ ∀ α : ℝ, IsClosed {x : E | f x ≤ (α : EReal)} := Iff.rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».IsClosedEReal`. -/
@[simp, grind =]
theorem isClosedEReal_iff {f : E → EReal} :
    IsClosedEReal f ↔ ∀ α : ℝ, IsClosed {x : E | f x ≤ (α : EReal)} := Iff.rfl

/-- Closedness of all real sublevel sets `{x | f x ≤ (α : EReal)}` is equivalent to lower
semicontinuity of `f : E → EReal`. -/
theorem isClosedEReal_iff_lowerSemicontinuous {f : E → EReal} :
    IsClosedEReal f ↔ LowerSemicontinuous f := by
  rw [isClosedEReal_iff, lowerSemicontinuous_iff_isClosed_preimage]
  refine ⟨fun h y ↦ ?_, fun h α ↦ h (α : EReal)⟩
  induction y with
  | bot =>
    rw [show f ⁻¹' Iic (⊥ : EReal) = ⋂ α : ℝ, {x : E | f x ≤ (α : EReal)} from by
      ext x; simp only [mem_preimage, mem_Iic, le_bot_iff, mem_iInter, mem_ofPred_eq]
      refine ⟨fun hx α ↦ hx ▸ bot_le, fun hx ↦ ?_⟩
      induction hfx : f x with
      | bot => rfl
      | coe r => linarith [EReal.coe_le_coe_iff.1 (hfx ▸ hx (r - 1))]
      | top => exact absurd (hfx ▸ hx 0) (not_le.2 (EReal.coe_lt_top 0))]
    exact isClosed_iInter h
  | coe α => exact h α
  | top =>
    rw [show f ⁻¹' Iic (⊤ : EReal) = Set.univ from by ext x; simp]; exact isClosed_univ

/-- Coercing a real-valued function `g : E → ℝ` into `EReal` is closed if and only if `g` is
lower semicontinuous. -/
theorem isClosedEReal_coe_iff {g : E → ℝ} :
    IsClosedEReal (fun x ↦ (g x : EReal)) ↔ LowerSemicontinuous g := by
  rw [isClosedEReal_iff, lowerSemicontinuous_iff_isClosed_preimage]
  exact forall_congr' fun α ↦ by
    rw [show {x : E | (g x : EReal) ≤ (α : EReal)} = g ⁻¹' Iic α from by
      ext x; simp [EReal.coe_le_coe_iff]]

end ClosedEReal

section ConvexEReal
variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- An extended-real function `f : E → EReal` is *convex* if its real epigraph
`{(x, r) : E × ℝ | f x ≤ (r : EReal)}` is a convex subset of `E × ℝ`. -/
@[expose, nolint defsWithUnderscore]
def IsConvexEReal (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}

/-- Defining formula of `Papers.«arxiv-2306.00201».IsConvexEReal`. -/
theorem isConvexEReal_def (f : E → EReal) :
    IsConvexEReal f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := Iff.rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».IsConvexEReal`. -/
@[simp, grind =]
theorem isConvexEReal_iff {f : E → EReal} :
    IsConvexEReal f ↔ Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := Iff.rfl

/-- Coercing a real-valued function `g : E → ℝ` into `EReal` is epigraph-convex if and only if
`g` is convex on `Set.univ`. -/
theorem isConvexEReal_coe_iff {g : E → ℝ} :
    IsConvexEReal (fun x ↦ (g x : EReal)) ↔ ConvexOn ℝ Set.univ g := by
  rw [isConvexEReal_iff, convexOn_iff_convex_epigraph]
  simp only [mem_univ, true_and, EReal.coe_le_coe_iff]

end ConvexEReal

section ConjugateClosedConvex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Fenchel conjugate of any function `f : E → EReal` is closed (`LowerSemicontinuous`). -/
theorem isClosedEReal_fenchelConjugate (f : E → EReal) :
    IsClosedEReal (TauCeti.fenchelConjugate (innerₗ E) f) :=
  isClosedEReal_iff_lowerSemicontinuous.2 (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ f)

/-- The Fenchel conjugate of any function `f : E → EReal` has convex real epigraph. -/
theorem isConvexEReal_fenchelConjugate (f : E → EReal) :
    IsConvexEReal (TauCeti.fenchelConjugate (innerₗ E) f) :=
  TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) f

end ConjugateClosedConvex

/-! ### Extended-real indicator function -/

section IndicatorBasic
variable {E : Type*}

/-- Extended-real *indicator function* `i_V : E → EReal`, equal to `0` on `V` and `⊤` off `V`,
aliasing `MonotoneOperator.indicatorEReal`. -/
@[nolint defsWithUnderscore]
abbrev indicatorEReal (V : Set E) (x : E) : EReal := MonotoneOperator.indicatorEReal V x

/-- Defining `ite` formula of `Papers.«arxiv-2306.00201».indicatorEReal`. -/
theorem indicatorEReal_def (V : Set E) (x : E) :
    indicatorEReal V x = @ite EReal (x ∈ V) (Classical.propDecidable _) 0 ⊤ :=
  MonotoneOperator.indicatorEReal_def V x

/-- On `V`, `indicatorEReal V` evaluates to `0`. -/
@[grind =]
theorem indicatorEReal_of_mem {V : Set E} {x : E} (hx : x ∈ V) : indicatorEReal V x = 0 :=
  MonotoneOperator.indicatorEReal_of_mem hx

/-- Outside `V`, `indicatorEReal V` evaluates to `⊤`. -/
@[grind =]
theorem indicatorEReal_of_notMem {V : Set E} {x : E} (hx : x ∉ V) : indicatorEReal V x = ⊤ :=
  MonotoneOperator.indicatorEReal_of_notMem hx

/-- `indicatorEReal V` never assumes the value `⊥`. -/
@[simp]
theorem indicatorEReal_ne_bot (V : Set E) (x : E) : indicatorEReal V x ≠ ⊥ := by
  by_cases hx : x ∈ V <;> simp [hx]

/-- `indicatorEReal V` is everywhere nonnegative. -/
theorem indicatorEReal_nonneg (V : Set E) (x : E) : 0 ≤ indicatorEReal V x := by
  by_cases hx : x ∈ V <;> simp [hx]

/-- `indicatorEReal V x = 0` holds if and only if `x ∈ V`. -/
@[simp, grind =]
theorem indicatorEReal_eq_zero_iff {V : Set E} {x : E} : indicatorEReal V x = 0 ↔ x ∈ V := by
  by_cases hx : x ∈ V <;> simp [hx]

/-- `indicatorEReal V x = ⊤` holds if and only if `x ∉ V`. -/
@[simp, grind =]
theorem indicatorEReal_eq_top_iff {V : Set E} {x : E} : indicatorEReal V x = ⊤ ↔ x ∉ V := by
  by_cases hx : x ∈ V <;> simp [hx]

/-- `indicatorEReal V` is proper if and only if `V` is nonempty. -/
theorem isProperEReal_indicatorEReal_iff {V : Set E} :
    IsProperEReal (indicatorEReal V) ↔ V.Nonempty := by rw [isProperEReal_iff]; simp [Set.Nonempty]

/-- Restricting a real function `f` to `V` via `(f x : EReal) + indicatorEReal V x` is proper if
and only if `V` is nonempty. -/
theorem isProperEReal_coe_add_indicatorEReal_iff {V : Set E} {f : E → ℝ} :
    IsProperEReal (fun x ↦ (f x : EReal) + indicatorEReal V x) ↔ V.Nonempty := by
  rw [isProperEReal_iff]
  exact ⟨fun ⟨_, x₀, hx₀⟩ ↦ ⟨x₀, by by_contra h; exact hx₀ (by simp [h])⟩,
    fun ⟨x₀, hx₀⟩ ↦ ⟨fun x ↦ by by_cases hx : x ∈ V <;> simp [hx], x₀, by simp [hx₀]⟩⟩

end IndicatorBasic

section IndicatorClosed
variable {E : Type*} [TopologicalSpace E]

/-- `indicatorEReal V` is closed (`LowerSemicontinuous`) if and only if `V` is closed. -/
theorem isClosedEReal_indicatorEReal_iff {V : Set E} :
    IsClosedEReal (indicatorEReal V) ↔ IsClosed V := by
  rw [isClosedEReal_iff]
  refine ⟨fun h ↦ ?_, fun hV α ↦ ?_⟩
  · simpa only [show {x : E | indicatorEReal V x ≤ (0 : EReal)} = V from by
      ext x; by_cases hx : x ∈ V <;> simp [hx], EReal.coe_zero] using h 0
  · by_cases hα : 0 ≤ α
    · simpa only [show {x : E | indicatorEReal V x ≤ (α : EReal)} = V from by
        ext x; by_cases hx : x ∈ V <;> simp [hx, hα]] using hV
    · rw [show {x : E | indicatorEReal V x ≤ (α : EReal)} = ∅ from by
        ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hle ↦ hα (EReal.coe_nonneg.1 ((indicatorEReal_nonneg V x).trans hle))]
      exact isClosed_empty

/-- Restricting a lower semicontinuous real function `f` to a closed set `V` via
`(f x : EReal) + indicatorEReal V x` produces a closed extended-real function. -/
theorem isClosedEReal_coe_add_indicatorEReal {V : Set E} (hV : IsClosed V) {f : E → ℝ}
    (hf : LowerSemicontinuous f) :
    IsClosedEReal (fun x ↦ (f x : EReal) + indicatorEReal V x) := by
  rw [isClosedEReal_iff]
  intro α
  rw [show {x : E | (f x : EReal) + indicatorEReal V x ≤ (α : EReal)} =
      V ∩ {x : E | f x ≤ α} from by
    ext x; by_cases hx : x ∈ V <;> simp [hx, EReal.coe_le_coe_iff]]
  exact hV.inter ((lowerSemicontinuous_iff_isClosed_preimage.1 hf) α)

end IndicatorClosed

section IndicatorConvex
variable {E : Type*} [AddCommMonoid E] [SMul ℝ E]

/-- `indicatorEReal V` has convex real epigraph if and only if `V` is convex. -/
theorem isConvexEReal_indicatorEReal_iff {V : Set E} :
    IsConvexEReal (indicatorEReal V) ↔ Convex ℝ V := by
  have hepi : {p : E × ℝ | indicatorEReal V p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | p.1 ∈ V ∧ 0 ≤ p.2} := by
    ext p; by_cases hp : p.1 ∈ V <;> simp [hp]
  rw [isConvexEReal_iff, hepi]
  exact ⟨fun h x hx y hy a b ha hb hab ↦
    (h (x := (x, (0 : ℝ))) (y := (y, (0 : ℝ))) ⟨hx, le_rfl⟩ ⟨hy, le_rfl⟩ ha hb hab).1,
    fun hV p₁ hp₁ p₂ hp₂ a b ha hb hab ↦
      ⟨hV hp₁.1 hp₂.1 ha hb hab, add_nonneg (mul_nonneg ha hp₁.2) (mul_nonneg hb hp₂.2)⟩⟩

/-- Restricting a real function `f` to `V` via `(f x : EReal) + indicatorEReal V x` is convex if
and only if `f` is convex on `V`. -/
theorem isConvexEReal_coe_add_indicatorEReal_iff {V : Set E} {f : E → ℝ} :
    IsConvexEReal (fun x ↦ (f x : EReal) + indicatorEReal V x) ↔ ConvexOn ℝ V f := by
  classical
  have hfun : ∀ x, (f x : EReal) + indicatorEReal V x =
      if x ∈ V then (f x : EReal) else ⊤ := fun x ↦ by by_cases hx : x ∈ V <;> simp [hx]
  rw [isConvexEReal_iff]
  simp_rw [hfun]
  rw [← TauCeti.convexOn_iff_convex_epigraph_ite]

end IndicatorConvex

section IndicatorSubdiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Normal-cone characterization of the subdifferential of `indicatorEReal V`:
`g ∈ ∂i_V(x)` if and only if `x ∈ V` and `⟪g, y - x⟫_ℝ ≤ 0` for all `y ∈ V`. -/
theorem mem_subdifferential_indicatorEReal_iff {V : Set E} {x g : E} :
    g ∈ TauCeti.subdifferential (innerₗ E) (indicatorEReal V) x ↔
      x ∈ V ∧ ∀ y ∈ V, ⟪g, y - x⟫_ℝ ≤ 0 := by
  rw [TauCeti.mem_subdifferential_iff]
  constructor
  · rintro ⟨-, hx_top, hle⟩
    have hxV : x ∈ V := by by_contra h; exact hx_top (indicatorEReal_of_notMem h)
    refine ⟨hxV, fun y hy ↦ ?_⟩
    have hy0 := hle y
    rwa [indicatorEReal_of_mem hxV, indicatorEReal_of_mem hy, zero_add,
      innerₗ_apply_apply, real_inner_comm, ← EReal.coe_zero, EReal.coe_le_coe_iff] at hy0
  · rintro ⟨hxV, hle⟩
    refine ⟨indicatorEReal_ne_bot V x, by simp [hxV], fun y ↦ ?_⟩
    by_cases hy : y ∈ V
    · rw [indicatorEReal_of_mem hxV, indicatorEReal_of_mem hy, zero_add,
        innerₗ_apply_apply, real_inner_comm, ← EReal.coe_zero, EReal.coe_le_coe_iff]
      exact hle y hy
    · rw [indicatorEReal_of_notMem hy]; exact le_top

/-- Subdifferential of a real function restricted to `V` via `indicatorEReal V`:
`g ∈ ∂(f + i_V)(x)` if and only if `x ∈ V` and `f x + ⟪g, y - x⟫_ℝ ≤ f y` for all `y ∈ V`. -/
theorem mem_subdifferential_coe_add_indicatorEReal_iff {V : Set E} {f : E → ℝ} {x g : E} :
    g ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (f z : EReal) + indicatorEReal V z) x ↔
      x ∈ V ∧ ∀ y ∈ V, f x + ⟪g, y - x⟫_ℝ ≤ f y := by
  classical
  have hfun : (fun z ↦ (f z : EReal) + indicatorEReal V z) =
      fun z ↦ if z ∈ V then (f z : EReal) else ⊤ := by
    ext z; by_cases hz : z ∈ V <;> simp [hz]
  rw [hfun]
  by_cases hx : x ∈ V
  · simpa only [hx, true_and, innerₗ_apply_apply, real_inner_comm] using
      TauCeti.mem_subdifferential_ite_iff (innerₗ E) hx (u := f) (y := g)
  · simp [hx, TauCeti.subdifferential_eq_empty_of_eq_top]

/-- Subdifferential characterization of constrained tilted minimization:
`θ ∈ ∂(f + i_V)(x)` if and only if `x ∈ V` and `x` minimizes `z ↦ f z - ⟪θ, z⟫_ℝ` on `V`. -/
theorem mem_subdifferential_coe_add_indicatorEReal_iff_isMinOn {V : Set E} {f : E → ℝ} {x θ : E} :
    θ ∈ TauCeti.subdifferential (innerₗ E)
        (fun z ↦ (f z : EReal) + indicatorEReal V z) x ↔
      x ∈ V ∧ IsMinOn (fun z ↦ f z - ⟪θ, z⟫_ℝ) V x := by
  rw [mem_subdifferential_coe_add_indicatorEReal_iff, isMinOn_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  rw [inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Subgradient sum inclusion for `f + i_V`: if `g₁ ∈ ∂f(x)` and `g₂ ∈ ∂i_V(x)`, then
`g₁ + g₂ ∈ ∂(f + i_V)(x)`. -/
theorem add_mem_subdifferential_coe_add_indicatorEReal {V : Set E} {f : E → ℝ} {x g₁ g₂ : E}
    (hg₁ : g₁ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x)
    (hg₂ : g₂ ∈ TauCeti.subdifferential (innerₗ E) (indicatorEReal V) x) :
    g₁ + g₂ ∈ TauCeti.subdifferential (innerₗ E)
      (fun z ↦ (f z : EReal) + indicatorEReal V z) x := by
  rw [mem_subdifferential_indicatorEReal_iff] at hg₂
  rw [mem_subdifferential_coe_add_indicatorEReal_iff]
  refine ⟨hg₂.1, fun y hy ↦ ?_⟩
  have h1 := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg₁ y
  rw [innerₗ_apply_apply, real_inner_comm] at h1
  have h2 := hg₂.2 y hy
  rw [inner_add_left]
  linarith

end IndicatorSubdiff

/-! ### Subgradient strong convexity -/

section SubgradStronglyConvex
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extended-real *`μ`-strong convexity* of `f : E → EReal` over a convex set `V` with respect to
`p : E → ℝ`: for all `x, y ∈ V` and every subgradient `g ∈ ∂f(x)`,
`f x + ⟪g, y - x⟫_ℝ + μ / 2 * (p (x - y)) ^ 2 ≤ f y`. -/
@[expose, nolint defsWithUnderscore]
def IsSubgradStronglyConvexOn (V : Set E) (p : E → ℝ) (μ : ℝ) (f : E → EReal) : Prop :=
  Convex ℝ V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → ∀ ⦃g⦄,
    g ∈ TauCeti.subdifferential (innerₗ E) f x →
    f x + (⟪g, y - x⟫_ℝ : EReal) + ((μ / 2 * (p (x - y)) ^ 2 : ℝ) : EReal) ≤ f y

/-- Defining formula of `Papers.«arxiv-2306.00201».IsSubgradStronglyConvexOn`. -/
theorem isSubgradStronglyConvexOn_def (V : Set E) (p : E → ℝ) (μ : ℝ) (f : E → EReal) :
    IsSubgradStronglyConvexOn V p μ f ↔
      Convex ℝ V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → ∀ ⦃g⦄,
        g ∈ TauCeti.subdifferential (innerₗ E) f x →
        f x + (⟪g, y - x⟫_ℝ : EReal) + ((μ / 2 * (p (x - y)) ^ 2 : ℝ) : EReal) ≤ f y :=
  Iff.rfl

/-- `simp`-normal unfolding of `Papers.«arxiv-2306.00201».IsSubgradStronglyConvexOn`. -/
@[simp, grind =]
theorem isSubgradStronglyConvexOn_iff {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → EReal} :
    IsSubgradStronglyConvexOn V p μ f ↔
      Convex ℝ V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → ∀ ⦃g⦄,
        g ∈ TauCeti.subdifferential (innerₗ E) f x →
        f x + (⟪g, y - x⟫_ℝ : EReal) + ((μ / 2 * (p (x - y)) ^ 2 : ℝ) : EReal) ≤ f y :=
  Iff.rfl

/-- The domain `V` of a subgradient-strongly-convex function is convex. -/
theorem IsSubgradStronglyConvexOn.convex {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → EReal}
    (hf : IsSubgradStronglyConvexOn V p μ f) : Convex ℝ V :=
  hf.1

/-- Real-valued specialization of `Papers.«arxiv-2306.00201».IsSubgradStronglyConvexOn`. -/
theorem isSubgradStronglyConvexOn_coe_iff {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → ℝ} :
    IsSubgradStronglyConvexOn V p μ (fun x ↦ (f x : EReal)) ↔
      Convex ℝ V ∧ ∀ ⦃x⦄, x ∈ V → ∀ ⦃y⦄, y ∈ V → ∀ ⦃g⦄,
        g ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x →
        f x + ⟪g, y - x⟫_ℝ + μ / 2 * (p (x - y)) ^ 2 ≤ f y := by
  simp only [isSubgradStronglyConvexOn_iff, ← EReal.coe_add, EReal.coe_le_coe_iff]

private lemma stronglyConvexWrt_tangent_le_of_forall_mem {V : Set E} {p : E → ℝ} {μ : ℝ}
    {f : E → ℝ} (hf : TauCeti.IsStronglyConvexWrt V p μ f) {x y g : E} (hx : x ∈ V) (hy : y ∈ V)
    (hlin : ∀ z ∈ V, f x + ⟪g, z - x⟫_ℝ ≤ f z) :
    f x + ⟪g, y - x⟫_ℝ + μ / 2 * (p (x - y)) ^ 2 ≤ f y := by
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1,
      ⟪g, y - x⟫_ℝ + (1 - t) * (μ / 2 * (p (x - y)) ^ 2) ≤ f y - f x := fun t ht ↦ by
    have hsub := hlin _ (hf.1 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t))
    have hconv : f ((1 - t) • x + t • y) ≤
        (1 - t) * f x + t * f y - (1 - t) * t * (μ / 2 * (p (x - y)) ^ 2) :=
      hf.2 hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
    rw [show (1 - t) • x + t • y - x = t • (y - x) by module, real_inner_smul_right] at hsub
    exact le_of_mul_le_mul_left (by nlinarith) ht.1
  have hlim : Tendsto (fun t : ℝ ↦ ⟪g, y - x⟫_ℝ + (1 - t) * (μ / 2 * (p (x - y)) ^ 2))
      (𝓝[>] 0) (𝓝 (⟪g, y - x⟫_ℝ + (1 - 0) * (μ / 2 * (p (x - y)) ^ 2))) :=
    (by fun_prop : Continuous _).continuousWithinAt
  linarith [le_of_tendsto hlim (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) hbound)]

/-- A function satisfying `TauCeti.IsStronglyConvexWrt V p μ f` satisfies
`IsSubgradStronglyConvexOn V p μ` on the coerced real function. -/
theorem isSubgradStronglyConvexOn_coe_of_isStronglyConvexWrt
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → ℝ}
    (hf : TauCeti.IsStronglyConvexWrt V p μ f) :
    IsSubgradStronglyConvexOn V p μ (fun x ↦ (f x : EReal)) := by
  rw [isSubgradStronglyConvexOn_coe_iff]
  refine ⟨hf.1, fun x hx y hy g hg ↦ ?_⟩
  have hsub := (TauCeti.mem_subdifferential_coe_iff (innerₗ E) f).1 hg
  exact stronglyConvexWrt_tangent_le_of_forall_mem hf hx hy fun z _ ↦ by
    have hz := hsub z; rwa [innerₗ_apply_apply, real_inner_comm] at hz

/-- Adding `indicatorEReal V` to a `TauCeti.IsStronglyConvexWrt V p μ` function yields a globally
subgradient-strongly-convex extended-real function on `Set.univ`. -/
theorem isSubgradStronglyConvexOn_add_indicatorEReal_of_isStronglyConvexWrt
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → ℝ}
    (hf : TauCeti.IsStronglyConvexWrt V p μ f) :
    IsSubgradStronglyConvexOn Set.univ p μ (fun z ↦ (f z : EReal) + indicatorEReal V z) := by
  refine ⟨convex_univ, fun x _ y _ g hg ↦ ?_⟩
  rw [mem_subdifferential_coe_add_indicatorEReal_iff] at hg
  rcases hg with ⟨hxV, hlin⟩
  by_cases hyV : y ∈ V
  · simp only [hxV, hyV, indicatorEReal_of_mem, add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff]
    exact stronglyConvexWrt_tangent_le_of_forall_mem hf hxV hyV hlin
  · simp [hyV]

/-- If `f : E → EReal` is `μ`-subgradient-strongly-convex on `V` and subdifferentiable at every
point of `V`, then its real representative `x ↦ (f x).toReal` satisfies
`TauCeti.IsStronglyConvexWrt V p μ`. -/
theorem isStronglyConvexWrt_toReal_of_isSubgradStronglyConvexOn
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → EReal}
    (hf : IsSubgradStronglyConvexOn V p μ f) (hp : ∀ (c : ℝ) (v : E), p (c • v) = |c| * p v)
    (hsub : ∀ x ∈ V, (TauCeti.subdifferential (innerₗ E) f x).Nonempty) :
    TauCeti.IsStronglyConvexWrt V p μ (fun x ↦ (f x).toReal) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  obtain ⟨g, hg⟩ := hsub z (hf.1 hx hy ha hb hab)
  obtain ⟨gx, hgx⟩ := hsub x hx
  obtain ⟨gy, hgy⟩ := hsub y hy
  have hcoe : ∀ {u gu : E}, gu ∈ TauCeti.subdifferential (innerₗ E) f u →
      f u = ((f u).toReal : EReal) := fun hgu ↦
    (EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hgu)
      (TauCeti.ne_bot_of_mem_subdifferential _ hgu)).symm
  have h1 := hf.2 (hf.1 hx hy ha hb hab) hx hg
  have h2 := hf.2 (hf.1 hx hy ha hb hab) hy hg
  rw [hcoe hg, hcoe hgx, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1
  rw [hcoe hg, hcoe hgy, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h2
  have hxz : x - z = b • (x - y) := by
    simpa only [hab, one_smul] using (by module : (a + b) • x - (a • x + b • y) = b • (x - y))
  have hzy : z - y = a • (x - y) := by
    simpa only [hab, one_smul] using (by module : (a • x + b • y) - (a + b) • y = a • (x - y))
  rw [hxz, ← neg_sub x z, hxz, ← neg_smul, hp (-b) (x - y), abs_neg, abs_of_nonneg hb,
    real_inner_smul_right] at h1
  rw [← neg_sub z y, hzy, hp a (x - y), abs_of_nonneg ha, inner_neg_right,
    real_inner_smul_right] at h2
  have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
  have halg : a * ((f z).toReal + b * ⟪g, x - y⟫_ℝ + μ / 2 * (b * p (x - y)) ^ 2) +
      b * ((f z).toReal + -(a * ⟪g, x - y⟫_ℝ) + μ / 2 * (a * p (x - y)) ^ 2) =
      (a + b) * (f z).toReal + a * b * (a + b) * (μ / 2 * (p (x - y)) ^ 2) := by ring
  rw [halg, hab, one_mul, mul_one] at hcomb
  simpa only [smul_eq_mul] using (by linarith :
    (f z).toReal ≤ a * (f x).toReal + b * (f y).toReal - a * b * (μ / 2 * (p (x - y)) ^ 2))

/-- Converse bridge to `TauCeti.IsStronglyConvexWrt`: a real function `f : E → ℝ` that is
`μ`-subgradient-strongly-convex and subdifferentiable on `V` is `TauCeti.IsStronglyConvexWrt V p μ`
provided `p` is absolutely homogeneous. -/
theorem isStronglyConvexWrt_of_isSubgradStronglyConvexOn_coe
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → ℝ}
    (hf : IsSubgradStronglyConvexOn V p μ (fun x ↦ (f x : EReal)))
    (hp : ∀ (c : ℝ) (v : E), p (c • v) = |c| * p v)
    (hsub : ∀ x ∈ V, (TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x).Nonempty) :
    TauCeti.IsStronglyConvexWrt V p μ f := by
  simpa only [EReal.toReal_coe] using
    isStronglyConvexWrt_toReal_of_isSubgradStronglyConvexOn hf hp hsub

/-- **Strong monotonicity of subgradients** for `IsSubgradStronglyConvexOn`: if `gx ∈ ∂f(x)` and
`gy ∈ ∂f(y)` at `x, y ∈ V`, and `p (-v) = p v`, then `μ * (p (x - y)) ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ`. -/
theorem inner_sub_subgrad_ge_of_isSubgradStronglyConvexOn
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → EReal}
    (hf : IsSubgradStronglyConvexOn V p μ f) (hp_neg : ∀ v, p (-v) = p v)
    {x y gx gy : E} (hx : x ∈ V) (hy : y ∈ V)
    (hgx : gx ∈ TauCeti.subdifferential (innerₗ E) f x)
    (hgy : gy ∈ TauCeti.subdifferential (innerₗ E) f y) :
    μ * (p (x - y)) ^ 2 ≤ ⟪gx - gy, x - y⟫_ℝ := by
  have h1 := hf.2 hx hy hgx
  have h2 := hf.2 hy hx hgy
  rw [← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hgx)
    (TauCeti.ne_bot_of_mem_subdifferential _ hgx),
    ← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential _ hgy)
    (TauCeti.ne_bot_of_mem_subdifferential _ hgy),
    ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [← neg_sub x y, hp_neg] at h2
  have hin : ⟪gx, y - x⟫_ℝ + ⟪gy, x - y⟫_ℝ = -⟪gx - gy, x - y⟫_ℝ := by
    rw [inner_sub_left, show y - x = -(x - y) by abel, inner_neg_right]; ring
  linarith

/-- If `(p, q)` is a dual-norm pair, then `p v = 0` forces `v = 0`. -/
theorem eq_zero_of_isDualNormPair_left_eq_zero {p q : E → ℝ}
    (hd : TauCeti.IsDualNormPair p q) {v : E} (hv : p v = 0) : v = 0 := by
  have hle := hd.inner_le v v
  rw [hv, zero_mul, real_inner_self_eq_norm_sq] at hle
  exact norm_eq_zero.1 (le_antisymm (by nlinarith [norm_nonneg v]) (norm_nonneg v))

/-- Uniqueness of minimizers via first-order subdifferential optimality `0 ∈ ∂f(x₁)` for
`IsSubgradStronglyConvexOn` with `0 < μ` and definite `p`. -/
theorem eq_of_zero_mem_subdifferential_of_isSubgradStronglyConvexOn
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → EReal}
    (hf : IsSubgradStronglyConvexOn V p μ f) (hμ : 0 < μ) (hp_def : ∀ v, p v = 0 → v = 0)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ V) (hx₂ : x₂ ∈ V)
    (hmin₁ : (0 : E) ∈ TauCeti.subdifferential (innerₗ E) f x₁) (hle : f x₂ ≤ f x₁) :
    x₁ = x₂ := by
  have hsc := (hf.2 hx₁ hx₂ hmin₁).trans hle
  rw [inner_zero_left, EReal.coe_zero, add_zero,
    ← EReal.coe_toReal (TauCeti.ne_top_of_mem_subdifferential (innerₗ E) hmin₁)
      (TauCeti.ne_bot_of_mem_subdifferential (innerₗ E) hmin₁),
    ← EReal.coe_add, EReal.coe_le_coe_iff] at hsc
  exact sub_eq_zero.1 (hp_def _ (sq_eq_zero_iff.1
    (le_antisymm (by nlinarith : (p (x₁ - x₂)) ^ 2 ≤ 0) (sq_nonneg _))))

/-- Uniqueness of global minimizers of a proper globally `μ`-subgradient-strongly-convex function
with `0 < μ` and definite `p`. -/
theorem eq_of_isMinOn_of_isSubgradStronglyConvexOn
    {p : E → ℝ} {μ : ℝ} {f : E → EReal}
    (hprop : IsProperEReal f) (hf : IsSubgradStronglyConvexOn Set.univ p μ f) (hμ : 0 < μ)
    (hp_def : ∀ v, p v = 0 → v = 0) {x₁ x₂ : E}
    (hmin₁ : IsMinOn f Set.univ x₁) (hmin₂ : IsMinOn f Set.univ x₂) : x₁ = x₂ := by
  have h0_mem : (0 : E) ∈ TauCeti.subdifferential (innerₗ E) f x₁ := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨hprop.ne_bot x₁, ?_, fun y ↦ by simpa using hmin₁ (mem_univ y)⟩
    obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top
    exact ne_top_of_le_ne_top hx₀ (hmin₁ (mem_univ x₀))
  exact eq_of_zero_mem_subdifferential_of_isSubgradStronglyConvexOn hf hμ hp_def
    (mem_univ x₁) (mem_univ x₂) h0_mem (hmin₂ (mem_univ x₁))

/-- Uniqueness of constrained minimizers of a function satisfying `TauCeti.IsStronglyConvexWrt`
with `0 < μ` and definite `p`. -/
theorem eq_of_isMinOn_of_isStronglyConvexWrt
    {V : Set E} {p : E → ℝ} {μ : ℝ} {f : E → ℝ}
    (hf : TauCeti.IsStronglyConvexWrt V p μ f) (hμ : 0 < μ) (hp_def : ∀ v, p v = 0 → v = 0)
    {x₁ x₂ : E} (hx₁ : x₁ ∈ V) (hx₂ : x₂ ∈ V)
    (hmin₁ : IsMinOn f V x₁) (hmin₂ : IsMinOn f V x₂) : x₁ = x₂ := by
  have h0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have h1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have hm := hf.1 hx₁ hx₂ h0 h0 h1
  have hconv := hf.2 hx₁ hx₂ h0 h0 h1
  have h1' : f x₁ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₁ hm
  have h2' : f x₂ ≤ f ((1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂) := hmin₂ hm
  exact sub_eq_zero.1 (hp_def _ (sq_eq_zero_iff.1
    (le_antisymm (by nlinarith : (p (x₁ - x₂)) ^ 2 ≤ 0) (sq_nonneg _))))

end SubgradStronglyConvex

/-! ### Fenchel–Young inequality -/

section FenchelYoung
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Fenchel–Young inequality** (extended-real form):
`⟪θ, x⟫_ℝ ≤ f x + f⋆ θ` whenever neither summand is `⊥`. -/
theorem fenchel_young_ereal {f : E → EReal} {x θ : E}
    (hx : f x ≠ ⊥) (hθ : TauCeti.fenchelConjugate (innerₗ E) f θ ≠ ⊥) :
    (⟪θ, x⟫_ℝ : EReal) ≤ f x + TauCeti.fenchelConjugate (innerₗ E) f θ := by
  simpa only [innerₗ_apply_apply, real_inner_comm x θ] using
    TauCeti.le_add_fenchelConjugate (innerₗ E) hx hθ

/-- **Fenchel–Young inequality** (real-valued form): when `f x = fx` and `f⋆ θ = fstar` are real,
`⟪θ, x⟫_ℝ ≤ fx + fstar`. -/
theorem fenchel_young_real {f : E → EReal} {x θ : E} {fx fstar : ℝ}
    (hx : f x = (fx : EReal))
    (hθ : TauCeti.fenchelConjugate (innerₗ E) f θ = (fstar : EReal)) :
    ⟪θ, x⟫_ℝ ≤ fx + fstar := by
  have h := fenchel_young_ereal (hx ▸ EReal.coe_ne_bot fx) (hθ ▸ EReal.coe_ne_bot fstar)
  rwa [hx, hθ, ← EReal.coe_add, EReal.coe_le_coe_iff] at h

end FenchelYoung

/-! ### Fenchel conjugate properties and reciprocity -/

section PropsFenchel
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equivalence between subgradient membership `θ ∈ ∂f(x)` and finite attainment of the supremum
of `y ↦ ⟪θ, y⟫_ℝ - f y` at `y = x` when `f x ≠ ⊥`. -/
theorem mem_subdifferential_iff_isMax_inner_sub {f : E → EReal} {x θ : E}
    (hx_bot : f x ≠ ⊥) :
    θ ∈ TauCeti.subdifferential (innerₗ E) f x ↔
      f x ≠ ⊤ ∧ ∀ y : E, (⟪θ, y⟫_ℝ : EReal) - f y ≤ (⟪θ, x⟫_ℝ : EReal) - f x := by
  constructor
  · intro h
    have hx_top := TauCeti.ne_top_of_mem_subdifferential (innerₗ E) h
    have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    refine ⟨hx_top, fun y ↦ ?_⟩
    simpa only [innerₗ_apply_apply, real_inner_comm _ θ, EReal.coe_sub, ← hr] using
      (TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ E) hr).1 h y
  · rintro ⟨hx_top, hmax⟩
    have hr : f x = ((f x).toReal : EReal) := (EReal.coe_toReal hx_top hx_bot).symm
    refine (TauCeti.mem_subdifferential_iff_forall_sub_le (innerₗ E) hr).2 fun y ↦ ?_
    simpa only [innerₗ_apply_apply, real_inner_comm _ θ, EReal.coe_sub, ← hr] using hmax y

/-- Equivalence between subgradient membership `θ ∈ ∂f(x)` and global maximality of
`y ↦ ⟪θ, y⟫_ℝ - f y` at `y = x` for any proper function `f : E → EReal`
(Theorem 2.1 (a) ↔ (b)). -/
theorem mem_subdifferential_iff_isMaxOn_inner_sub {f : E → EReal} (hf : IsProperEReal f)
    {x θ : E} :
    θ ∈ TauCeti.subdifferential (innerₗ E) f x ↔
      IsMaxOn (fun y : E ↦ (⟪θ, y⟫_ℝ : EReal) - f y) Set.univ x := by
  rw [mem_subdifferential_iff_isMax_inner_sub (hf.ne_bot x), isMaxOn_univ_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun hx_top ↦ ?_, h⟩⟩
  obtain ⟨y₀, hy₀⟩ := hf.exists_ne_top
  have hle := h y₀
  rw [hx_top, EReal.sub_top, le_bot_iff] at hle
  induction hy₀_val : f y₀ with
  | bot => exact absurd hy₀_val (hf.ne_bot y₀)
  | top => exact absurd hy₀_val hy₀
  | coe r =>
    rw [hy₀_val, ← EReal.coe_sub] at hle
    exact EReal.coe_ne_bot _ hle

/-- **Fenchel–Young equality characterization of subgradients**:
`θ ∈ ∂f(x)` if and only if `f x + f⋆ θ = ⟪θ, x⟫_ℝ`. -/
theorem mem_subdifferential_iff_add_fenchelConjugate_eq_inner {f : E → EReal} {x θ : E} :
    θ ∈ TauCeti.subdifferential (innerₗ E) f x ↔
      f x + TauCeti.fenchelConjugate (innerₗ E) f θ = (⟪θ, x⟫_ℝ : EReal) := by
  simpa only [innerₗ_apply_apply, real_inner_comm x θ] using
    TauCeti.mem_subdifferential_iff_add_fenchelConjugate_eq (innerₗ E) (f := f) (x := x) (y := θ)

/-- Real-valued Fenchel–Young equality characterization of subgradients:
`θ ∈ ∂f(x)` if and only if `f⋆ θ = ⟪θ, x⟫_ℝ - f x`. -/
theorem mem_subdifferential_coe_iff_fenchelConjugate_eq {f : E → ℝ} {x θ : E} :
    θ ∈ TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x ↔
      TauCeti.fenchelConjugate (innerₗ E) (fun z ↦ (f z : EReal)) θ =
        ((⟪θ, x⟫_ℝ - f x : ℝ) : EReal) := by
  rw [mem_subdifferential_iff_add_fenchelConjugate_eq_inner, add_comm, eq_comm,
    ← EReal.sub_coe_eq_iff_eq_add_coe, ← EReal.coe_sub, eq_comm]

/-- Equivalence of subgradient membership, supremum attainment, and Fenchel–Young equality for any
proper extended-real function `f : E → EReal` (Theorem 2.1, first part). -/
theorem props_fenchel_proper_tfae {f : E → EReal} (hf : IsProperEReal f) (x θ : E) :
    List.TFAE [
      θ ∈ TauCeti.subdifferential (innerₗ E) f x,
      IsMaxOn (fun y : E ↦ (⟪θ, y⟫_ℝ : EReal) - f y) Set.univ x,
      f x + TauCeti.fenchelConjugate (innerₗ E) f θ = (⟪θ, x⟫_ℝ : EReal)] := by
  tfae_have 1 ↔ 2 := mem_subdifferential_iff_isMaxOn_inner_sub hf
  tfae_have 1 ↔ 3 := mem_subdifferential_iff_add_fenchelConjugate_eq_inner
  tfae_finish

end PropsFenchel

section PropsFenchelComplete
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- **Conjugate-subgradient reciprocity** for proper, closed, convex functions on a Hilbert space:
`θ ∈ ∂f(x)` if and only if `x ∈ ∂f⋆(θ)`. -/
theorem mem_subdifferential_iff_mem_subdifferential_fenchelConjugate_of_closed_convex
    {f : E → EReal} (hf_prop : IsProperEReal f) (hf_cl : IsClosedEReal f)
    (hf_conv : IsConvexEReal f) {x θ : E} :
    θ ∈ TauCeti.subdifferential (innerₗ E) f x ↔
      x ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) f) θ := by
  have hbiconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ (G := E)
    (isConvexEReal_iff.1 hf_conv) (isClosedEReal_iff_lowerSemicontinuous.1 hf_cl) hf_prop.ne_bot
  simpa only [flip_innerₗ] using
    (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ E) (y := θ)
      (by simpa only [flip_innerₗ] using congrFun hbiconj x)).symm

/-- Four-way equivalence for proper, closed, convex functions on a Hilbert space
(Theorem 2.1): subgradient membership `θ ∈ ∂f(x)`, supremum attainment of
`y ↦ ⟪θ, y⟫_ℝ - f y`, Fenchel–Young equality, and conjugate subgradient membership
`x ∈ ∂f⋆(θ)`. -/
theorem props_fenchel_closed_convex_tfae {f : E → EReal} (hf_prop : IsProperEReal f)
    (hf_cl : IsClosedEReal f) (hf_conv : IsConvexEReal f) (x θ : E) :
    List.TFAE [
      θ ∈ TauCeti.subdifferential (innerₗ E) f x,
      IsMaxOn (fun y : E ↦ (⟪θ, y⟫_ℝ : EReal) - f y) Set.univ x,
      f x + TauCeti.fenchelConjugate (innerₗ E) f θ = (⟪θ, x⟫_ℝ : EReal),
      x ∈ TauCeti.subdifferential (innerₗ E) (TauCeti.fenchelConjugate (innerₗ E) f) θ] := by
  tfae_have 1 ↔ 2 := mem_subdifferential_iff_isMaxOn_inner_sub hf_prop
  tfae_have 1 ↔ 3 := mem_subdifferential_iff_add_fenchelConjugate_eq_inner
  tfae_have 1 ↔ 4 :=
    mem_subdifferential_iff_mem_subdifferential_fenchelConjugate_of_closed_convex
      hf_prop hf_cl hf_conv
  tfae_finish

/-- When `f` is proper, closed, and convex on a Hilbert space and `g : E → ℝ` represents `f⋆`
everywhere and is differentiable at `θ`, `θ ∈ ∂f(x)` if and only if `∇ g θ = x`. -/
theorem mem_subdifferential_iff_gradient_fenchelConjugate_eq {f : E → EReal}
    (hf_prop : IsProperEReal f) (hf_cl : IsClosedEReal f) (hf_conv : IsConvexEReal f)
    {g : E → ℝ} (hg : ∀ φ, (g φ : EReal) = TauCeti.fenchelConjugate (innerₗ E) f φ)
    {x θ : E} (hg_diff : DifferentiableAt ℝ g θ) :
    θ ∈ TauCeti.subdifferential (innerₗ E) f x ↔ ∇ g θ = x := by
  have hrec := mem_subdifferential_iff_mem_subdifferential_fenchelConjugate_of_closed_convex
    hf_prop hf_cl hf_conv (x := x) (θ := θ)
  have hg_toReal : (fun φ ↦ (TauCeti.fenchelConjugate (innerₗ E) f φ).toReal) = g :=
    funext fun φ ↦ by rw [← hg φ, EReal.toReal_coe]
  rw [hrec]
  constructor
  · intro hx
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hx
      (Eventually.of_forall fun φ ↦ by rw [← hg φ]; exact EReal.coe_ne_top _)
      (by rwa [hg_toReal])
    rwa [hg_toReal] at hgrad
  · intro hgrad
    have hmem := TauCeti.gradient_toReal_mem_subdifferential
      (TauCeti.convex_epigraph_fenchelConjugate (innerₗ E) f)
      (fun φ ↦ by rw [← hg φ]; exact EReal.coe_ne_bot _)
      (by rw [← hg θ]; exact EReal.coe_ne_top _)
      (by rwa [hg_toReal])
    rwa [hg_toReal, hgrad] at hmem

end PropsFenchelComplete

end Papers.arxiv_2306_00201
end
end
