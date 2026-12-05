module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Detelina Kamburova, Rumen Marinov, Nadia
   Zlateva, "Saddle points in completely regular topological spaces", arXiv:2306.14001,
   https://arxiv.org/abs/2306.14001, DOI: https://doi.org/10.1007/s10013-024-00689-9. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalStability.TychonoffWellPosedness

/-!
# Characterization of Completely Regular Topological Spaces

Formalization under standard Lean axioms of Section 2 ("Characterization of completely regular
topological spaces") of Detelina Kamburova, Rumen Marinov, and Nadia Zlateva, *Saddle points in
completely regular topological spaces* (`arXiv:2306.14001v1`).

In the terminology of the paper, a topological space $X$ is called completely regular when it is
both Hausdorff ($T_2$) and satisfies continuous separation of points from closures of subsets (or
equivalently $[0, 1]$-valued continuous separation of points from closed subsets), corresponding to
Mathlib's Tychonoff typeclass `T35Space X`.

This module establishes:
- Equivalence of the Hausdorff closure-separation definition and the Hausdorff $[0, 1]$ closed-set
  separation definition of `T35Space X`.
- The Kenderov–Revalski topological variational principle on $T_{3\frac{1}{2}}$ spaces (both with
  suboptimality tolerance $\varepsilon > 0$ and in exact-norm form
  $\|h\|_\infty = f(x_0) - \inf_X f$) and its converse characterization of Hausdorff completely
  regular spaces, together with the sufficiency of $\{0, 1\}$ characteristic functions of closed
  subsets.
- The Kenderov–Revalski strong topological variational principle at points with a countable local
  base on $T_{3\frac{1}{2}}$ spaces and its converse characterization of first-countable Hausdorff
  completely regular spaces.
- Concrete non-vacuous instantiations of both variational principles on $\mathbb{R}$ for the
  closed-set indicator of $[1, +\infty)$ at $x_0 = 0$.

## Main declarations

- `Papers.arxiv_2306_14001.t35Space_iff_t2Space_and_closure_separation`,
  `Papers.arxiv_2306_14001.t35Space_iff_t2Space_and_closed_unitInterval_separation`,
  `Papers.arxiv_2306_14001.closure_separation_iff_closed_unitInterval_separation`,
  `Papers.arxiv_2306_14001.t35Space_iff_closure_separation`,
  `Papers.arxiv_2306_14001.t35Space_iff_closed_unitInterval_separation`.
- `Papers.arxiv_2306_14001.kenderov_revalski_variational_principle`,
  `Papers.arxiv_2306_14001.kenderov_revalski_variational_principle_norm_eq`.
- `Papers.arxiv_2306_14001.t35Space_of_exact_norm_variational_principle`,
  `Papers.arxiv_2306_14001.t35Space_iff_exact_norm_variational_principle`,
  `Papers.arxiv_2306_14001.t35Space_of_closedIndicator_exact_norm_variational`,
  `Papers.arxiv_2306_14001.t35Space_of_closedIndicator_min_variational`.
- `Papers.arxiv_2306_14001.kenderov_revalski_strong_variational_principle`,
  `Papers.arxiv_2306_14001.t35Space_and_firstCountable_of_strong_variational_principle`,
  `Papers.arxiv_2306_14001.t35Space_and_firstCountable_iff_strong_variational_principle`.
- `Papers.arxiv_2306_14001.closedIndicator_Ici_one_variational_at_zero`,
  `Papers.arxiv_2306_14001.closedIndicator_Ici_one_strong_variational_at_zero`,
  `Papers.arxiv_2306_14001.real_exact_norm_variational_principle`,
  `Papers.arxiv_2306_14001.real_strong_variational_principle`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.14001v1`, Section 2, lines 136–195):

- Line 137 (closure-separation and $[0, 1]$ closed-set separation definitions of completely regular
  Hausdorff spaces): `Papers.arxiv_2306_14001.t35Space_iff_t2Space_and_closure_separation`,
  `Papers.arxiv_2306_14001.t35Space_iff_t2Space_and_closed_unitInterval_separation`,
  `Papers.arxiv_2306_14001.closure_separation_iff_closed_unitInterval_separation`,
  `Papers.arxiv_2306_14001.t35Space_iff_closure_separation`,
  `Papers.arxiv_2306_14001.t35Space_iff_closed_unitInterval_separation`.
- Theorem 2.1 (line 141, Kenderov–Revalski 2010 variational principle):
  `Papers.arxiv_2306_14001.kenderov_revalski_variational_principle`,
  `Papers.arxiv_2306_14001.kenderov_revalski_variational_principle_norm_eq`.
- Theorem 2.2 (line 146, exact-norm variational characterization of completely regular Hausdorff
  spaces):
  `Papers.arxiv_2306_14001.t35Space_of_exact_norm_variational_principle`,
  `Papers.arxiv_2306_14001.t35Space_iff_exact_norm_variational_principle`.
- Remark 2.3 (line 160, sufficiency of characteristic functions of closed sets):
  `Papers.arxiv_2306_14001.t35Space_of_closedIndicator_exact_norm_variational`,
  `Papers.arxiv_2306_14001.t35Space_of_closedIndicator_min_variational`.
- Theorem 2.4 (line 165, Kenderov–Revalski 2017 strong variational principle):
  `Papers.arxiv_2306_14001.kenderov_revalski_strong_variational_principle`.
- Theorem 2.5 (line 173, strong variational characterization of first-countable completely regular
  Hausdorff spaces):
  `Papers.arxiv_2306_14001.t35Space_and_firstCountable_of_strong_variational_principle`,
  `Papers.arxiv_2306_14001.t35Space_and_firstCountable_iff_strong_variational_principle`.
- Concrete non-vacuity benchmarks on $\mathbb{R}$:
  `Papers.arxiv_2306_14001.closedIndicator_Ici_one_variational_at_zero`,
  `Papers.arxiv_2306_14001.closedIndicator_Ici_one_strong_variational_at_zero`,
  `Papers.arxiv_2306_14001.real_exact_norm_variational_principle`,
  `Papers.arxiv_2306_14001.real_strong_variational_principle`.
-/

public section

namespace Papers.arxiv_2306_14001

open Filter Set Topology TopologicalSpace VariationalAnalysis
open scoped BoundedContinuousFunction

/-! ### Equivalent definitions of completely regular Hausdorff spaces -/

/-- A topological space `X` is Hausdorff and completely regular (`T35Space X`) if and only if `X`
is Hausdorff and for every subset `A ⊆ X` and every point `x ∉ closure A`, there exists a
continuous real-valued function `f : X → ℝ` such that `f x ∉ closure (f '' A)`. -/
theorem t35Space_iff_t2Space_and_closure_separation {X : Type*} [TopologicalSpace X] :
    T35Space X ↔
      T2Space X ∧
        ∀ (A : Set X) (x : X), x ∉ closure A →
          ∃ f : X → ℝ, Continuous f ∧ f x ∉ closure (f '' A) :=
  t35Space_iff_t2Space_and_not_mem_closure_image

/-- A topological space `X` is Hausdorff and completely regular (`T35Space X`) if and only if `X`
is Hausdorff and for every point `x : X` and every closed set `A ⊆ X` with `x ∉ A`, there exists a
continuous function `f : X → unitInterval` such that `(f x : ℝ) = 0` and `(f a : ℝ) = 1` for all
`a ∈ A`. -/
theorem t35Space_iff_t2Space_and_closed_unitInterval_separation {X : Type*} [TopologicalSpace X] :
    T35Space X ↔
      T2Space X ∧
        ∀ (x : X) (A : Set X), IsClosed A → x ∉ A →
          ∃ f : X → unitInterval, Continuous f ∧ (f x : ℝ) = 0 ∧ ∀ a ∈ A, (f a : ℝ) = 1 := by
  rw [t35Space_iff_t2Space_and_completelyRegularSpace, completelyRegularSpace_iff]
  refine and_congr_right' ⟨fun h x A hA hx ↦ ?_, fun h x A hA hx ↦ ?_⟩
  · obtain ⟨f, hf_cont, hfx, hfA⟩ := h x A hA hx
    exact ⟨f, hf_cont, congrArg Subtype.val hfx, fun a ha ↦ congrArg Subtype.val (hfA ha)⟩
  · obtain ⟨f, hf_cont, hfx, hfA⟩ := h x A hA hx
    exact ⟨f, hf_cont, Subtype.ext hfx, fun a ha ↦ Subtype.ext (hfA a ha)⟩

/-- Cullen's continuous real closure-separation property is equivalent on any topological space to
continuous `unitInterval`-separation of points from closed subsets. -/
theorem closure_separation_iff_closed_unitInterval_separation {X : Type*} [TopologicalSpace X] :
    (∀ (A : Set X) (x : X), x ∉ closure A →
      ∃ f : X → ℝ, Continuous f ∧ f x ∉ closure (f '' A)) ↔
      ∀ (x : X) (A : Set X), IsClosed A → x ∉ A →
        ∃ f : X → unitInterval, Continuous f ∧ (f x : ℝ) = 0 ∧ ∀ a ∈ A, (f a : ℝ) = 1 := by
  rw [← completelyRegularSpace_iff_not_mem_closure_image, completelyRegularSpace_iff]
  refine ⟨fun h x A hA hx ↦ ?_, fun h x A hA hx ↦ ?_⟩
  · obtain ⟨f, hf_cont, hfx, hfA⟩ := h x A hA hx
    exact ⟨f, hf_cont, congrArg Subtype.val hfx, fun a ha ↦ congrArg Subtype.val (hfA ha)⟩
  · obtain ⟨f, hf_cont, hfx, hfA⟩ := h x A hA hx
    exact ⟨f, hf_cont, Subtype.ext hfx, fun a ha ↦ Subtype.ext (hfA a ha)⟩

/-- On a Hausdorff space `X`, `T35Space X` holds if and only if every point outside the closure of
a subset can be separated from the image closure by a continuous real-valued function. -/
theorem t35Space_iff_closure_separation {X : Type*} [TopologicalSpace X] [T2Space X] :
    T35Space X ↔
      ∀ (A : Set X) (x : X), x ∉ closure A →
        ∃ f : X → ℝ, Continuous f ∧ f x ∉ closure (f '' A) := by
  rw [t35Space_iff_t2Space_and_closure_separation]
  exact ⟨And.right, fun h ↦ ⟨inferInstance, h⟩⟩

/-- On a Hausdorff space `X`, `T35Space X` holds if and only if every point outside a closed subset
`A` admits a continuous `unitInterval`-valued function vanishing at the point and equal to `1` on
`A`. -/
theorem t35Space_iff_closed_unitInterval_separation {X : Type*} [TopologicalSpace X] [T2Space X] :
    T35Space X ↔
      ∀ (x : X) (A : Set X), IsClosed A → x ∉ A →
        ∃ f : X → unitInterval, Continuous f ∧ (f x : ℝ) = 0 ∧ ∀ a ∈ A, (f a : ℝ) = 1 := by
  rw [t35Space_iff_closure_separation, closure_separation_iff_closed_unitInterval_separation]

/-! ### Kenderov–Revalski variational principle and characterization of complete regularity -/

/-- Kenderov–Revalski variational principle on a Hausdorff completely regular space `X`: for any
lower semicontinuous real-bounded-below functional `f : X → EReal`, any `x₀ ∈ finiteDom f`, and any
`ε > 0` with `f x₀ < (⨅ x, f x) + ε`, there exists a nonnegative bounded continuous function
`h : X →ᵇ ℝ` with `h x₀ = 0`, `‖h‖ < ε`, `‖h‖ = (f x₀ - ⨅ x, f x).toReal`, and a global minimum of
`f + h` on `X` at `x₀`. -/
theorem kenderov_revalski_variational_principle
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) {ε : ℝ} (hε : 0 < ε)
    (hfε : f x₀ < (⨅ x, f x) + (ε : EReal)) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧ ‖h‖ < ε ∧
      ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
      IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ :=
  exists_boundedContinuous_isMinOn_norm_lt_and_eq hf_lsc hf_bdd hx₀ hε hfε

/-- Exact-norm consequence of the Kenderov–Revalski variational principle on a Hausdorff completely
regular space `X`: for any lower semicontinuous real-bounded-below functional `f : X → EReal` and
any `x₀ ∈ finiteDom f`, there exists a nonnegative bounded continuous function `h : X →ᵇ ℝ` with
`h x₀ = 0`, `‖h‖ = (f x₀ - ⨅ x, f x).toReal`, and a global minimum of `f + h` on `X` at `x₀`. -/
theorem kenderov_revalski_variational_principle_norm_eq
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
      ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
      IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ :=
  exists_boundedContinuous_isMinOn_norm_eq hf_lsc hf_bdd hx₀

/-- On a Hausdorff space `X`, if every closed set `A ⊆ X` and every `x₀ ∉ A` admit a nonnegative
bounded continuous perturbation `h : X →ᵇ ℝ` of `closedZeroOneIndicator A` with `h x₀ = 0`,
`‖h‖ = (closedZeroOneIndicator A x₀ - ⨅ x, closedZeroOneIndicator A x).toReal`, and a global
minimum of `closedZeroOneIndicator A + h` at `x₀`, then `X` is a `T35Space`. -/
theorem t35Space_of_closedIndicator_exact_norm_variational
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (hvp : ∀ (A : Set X) (x₀ : X), IsClosed A → x₀ ∉ A →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
        ‖h‖ = (closedZeroOneIndicator A x₀ - ⨅ x, closedZeroOneIndicator A x).toReal ∧
        IsMinOn (fun x ↦ closedZeroOneIndicator A x + (h x : EReal)) univ x₀) :
    T35Space X := by
  rw [t35Space_iff_closed_unitInterval_separation]
  intro x₀ A hA hx₀
  rcases A.eq_empty_or_nonempty with rfl | hAne
  · exact ⟨fun _ ↦ 0, continuous_const, rfl, fun _ ha ↦ False.elim ha⟩
  · obtain ⟨h, hh_nonneg, hh_x₀, hh_norm, hh_min⟩ := hvp A x₀ hA hx₀
    have hnorm_one : ‖h‖ = 1 := by
      rw [hh_norm, closedZeroOneIndicator_of_notMem hx₀,
        iInf_closedZeroOneIndicator_of_nonempty hAne, sub_zero, EReal.toReal_one]
    have hh_mem : ∀ x : X, h x ∈ unitInterval := fun x ↦
      ⟨hh_nonneg x, (BoundedContinuousFunction.apply_le_norm h x).trans_eq hnorm_one⟩
    refine ⟨fun x ↦ ⟨h x, hh_mem x⟩, h.continuous.subtype_mk hh_mem, hh_x₀, fun a ha ↦ ?_⟩
    have hmin_a : closedZeroOneIndicator A x₀ + (h x₀ : EReal) ≤
        closedZeroOneIndicator A a + (h a : EReal) := hh_min (mem_univ a)
    rw [closedZeroOneIndicator_of_notMem hx₀, closedZeroOneIndicator_of_mem ha, hh_x₀,
      EReal.coe_zero, add_zero, zero_add, ← EReal.coe_one, EReal.coe_le_coe_iff] at hmin_a
    exact le_antisymm (hh_mem a).2 hmin_a

/-- On a Hausdorff space `X`, if every closed set `A ⊆ X` and every `x₀ ∉ A` admit a nonnegative
bounded continuous perturbation `h : X →ᵇ ℝ` vanishing at `x₀` such that
`closedZeroOneIndicator A + h` attains its global minimum at `x₀`, then `X` is a `T35Space`. -/
theorem t35Space_of_closedIndicator_min_variational
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (hvp : ∀ (A : Set X) (x₀ : X), IsClosed A → x₀ ∉ A →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
        IsMinOn (fun x ↦ closedZeroOneIndicator A x + (h x : EReal)) univ x₀) :
    T35Space X :=
  t35Space_of_closedIndicator_variational fun A x₀ hA _ hx₀ ↦ hvp A x₀ hA hx₀

/-- Converse of the exact-norm Kenderov–Revalski variational principle: if a Hausdorff topological
space `X` satisfies the exact-norm variational principle for every finitely proper lower
semicontinuous real-bounded-below functional `f : X → EReal` taking values in `ℝ ∪ {+∞}` and every
`x₀ ∈ finiteDom f`, then `X` is completely regular (`T35Space X`). -/
theorem t35Space_of_exact_norm_variational_principle {X : Type*} [TopologicalSpace X]
    [T2Space X]
    (hvp : ∀ (f : X → EReal) (x₀ : X),
      (∀ x : X, f x ≠ ⊥) → IsFiniteProper f → LowerSemicontinuous f →
      IsRealBoundedBelow f → x₀ ∈ finiteDom f →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
        ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
        IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀) :
    T35Space X := by
  refine t35Space_of_closedIndicator_exact_norm_variational fun A x₀ hA _ ↦ ?_
  have hdom : x₀ ∈ finiteDom (closedZeroOneIndicator A) :=
    mem_finiteDom_closedZeroOneIndicator A x₀
  exact hvp (closedZeroOneIndicator A) x₀
    (isRealBoundedBelow_closedZeroOneIndicator A).ne_bot
    (isFiniteProper_iff.mpr ⟨x₀, hdom⟩)
    (lowerSemicontinuous_closedZeroOneIndicator hA)
    (isRealBoundedBelow_closedZeroOneIndicator A)
    hdom

/-- Two-way characterization of Hausdorff completely regular spaces (`T35Space X`) via the
exact-norm Kenderov–Revalski variational principle for proper lower semicontinuous bounded-below
extended-real functionals. -/
theorem t35Space_iff_exact_norm_variational_principle {X : Type*} [TopologicalSpace X]
    [T2Space X] :
    T35Space X ↔
      ∀ (f : X → EReal) (x₀ : X),
        (∀ x : X, f x ≠ ⊥) → IsFiniteProper f → LowerSemicontinuous f →
        IsRealBoundedBelow f → x₀ ∈ finiteDom f →
        ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
          ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
          IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ := by
  refine ⟨fun ht35 ↦ ?_, t35Space_of_exact_norm_variational_principle⟩
  have : T35Space X := ht35
  intro f x₀ _ _ hf_lsc hf_bdd hx₀
  exact kenderov_revalski_variational_principle_norm_eq hf_lsc hf_bdd hx₀

/-! ### Strong variational principle and first-countable complete regularity -/

/-- Kenderov–Revalski strong variational principle on a Hausdorff completely regular space `X`: for
any lower semicontinuous real-bounded-below functional `f : X → EReal`, any `x₀ ∈ finiteDom f` with
countably generated neighborhood filter `𝓝 x₀`, and any `ε > 0`, there exists a nonnegative bounded
continuous function `h : X →ᵇ ℝ` with `h x₀ = 0`, `‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε`, and a
strong minimum of `f + h` on `X` at `x₀`. -/
theorem kenderov_revalski_strong_variational_principle
    {X : Type*} [TopologicalSpace X] [T35Space X]
    {f : X → EReal} (hf_lsc : LowerSemicontinuous f) (hf_bdd : IsRealBoundedBelow f)
    {x₀ : X} (hx₀ : x₀ ∈ finiteDom f) [(𝓝 x₀).IsCountablyGenerated]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
      ‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε ∧
      IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀ :=
  exists_boundedContinuous_isStrongMinAt hf_lsc hf_bdd hx₀ hε

/-- Converse of the Kenderov–Revalski strong variational principle: if a Hausdorff topological
space `X` admits for every finitely proper lower semicontinuous real-bounded-below functional
`f : X → EReal` taking values in `ℝ ∪ {+∞}`, every `x₀ ∈ finiteDom f`, and every `ε > 0` a
nonnegative bounded continuous perturbation `h : X →ᵇ ℝ` with `h x₀ = 0`,
`‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε`, and a strong minimum of `f + h` at `x₀`, then `X` is both
completely regular (`T35Space X`) and first-countable (`FirstCountableTopology X`). -/
theorem t35Space_and_firstCountable_of_strong_variational_principle
    {X : Type*} [TopologicalSpace X] [T2Space X]
    (hvp : ∀ (f : X → EReal) (x₀ : X) (ε : ℝ),
      (∀ x : X, f x ≠ ⊥) → IsFiniteProper f → LowerSemicontinuous f →
      IsRealBoundedBelow f → x₀ ∈ finiteDom f → 0 < ε →
      ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
        ‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε ∧
        IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀) :
    T35Space X ∧ FirstCountableTopology X := by
  have ht35 : T35Space X := by
    rw [t35Space_iff_closure_separation]
    intro A x₀ hx₀
    have hdom : x₀ ∈ finiteDom (closedZeroOneIndicator (closure A)) :=
      mem_finiteDom_closedZeroOneIndicator (closure A) x₀
    obtain ⟨h, _, hh_x₀, _, hh_str⟩ :=
      hvp (closedZeroOneIndicator (closure A)) x₀ 1
        (isRealBoundedBelow_closedZeroOneIndicator (closure A)).ne_bot
        (isFiniteProper_iff.mpr ⟨x₀, hdom⟩)
        (lowerSemicontinuous_closedZeroOneIndicator isClosed_closure)
        (isRealBoundedBelow_closedZeroOneIndicator (closure A))
        hdom zero_lt_one
    refine ⟨h, h.continuous, ?_⟩
    have himg : (h : X → ℝ) '' A ⊆ Ici (1 : ℝ) := by
      rintro _ ⟨a, ha, rfl⟩
      have ha_cl : a ∈ closure A := subset_closure ha
      have hne : a ≠ x₀ := fun heq ↦ hx₀ (heq ▸ ha_cl)
      have hlt : closedZeroOneIndicator (closure A) x₀ + (h x₀ : EReal) <
          closedZeroOneIndicator (closure A) a + (h a : EReal) := hh_str.lt_of_ne hne
      rw [closedZeroOneIndicator_of_notMem hx₀, closedZeroOneIndicator_of_mem ha_cl, hh_x₀,
        EReal.coe_zero, add_zero, zero_add, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hlt
      exact hlt.le
    have hcl : closure ((h : X → ℝ) '' A) ⊆ Ici (1 : ℝ) := closure_minimal himg isClosed_Ici
    intro hmem
    have h1 : (1 : ℝ) ≤ h x₀ := hcl hmem
    linarith
  refine ⟨ht35, ⟨fun x₀ ↦ ?_⟩⟩
  have hdom₀ : x₀ ∈ finiteDom (fun _ : X ↦ (0 : EReal)) :=
    mem_finiteDom.mpr ⟨EReal.zero_ne_bot, EReal.zero_ne_top⟩
  obtain ⟨h, hh_nonneg, hh_x₀, _, hh_str⟩ :=
    hvp (fun _ ↦ 0) x₀ 1
      (fun _ ↦ EReal.zero_ne_bot)
      (isFiniteProper_iff.mpr ⟨x₀, hdom₀⟩)
      lowerSemicontinuous_const
      (isRealBoundedBelow_iff.mpr ⟨0, fun _ ↦ le_rfl⟩)
      hdom₀ zero_lt_one
  have hh_str' : IsStrongMinAt (fun x ↦ (h x : EReal)) x₀ := by
    simpa only [zero_add] using hh_str
  exact nhds_isCountablyGenerated_of_exists_isStrongMinAt hh_nonneg hh_x₀ hh_str'

/-- Two-way characterization of first-countable Hausdorff completely regular spaces
(`T35Space X ∧ FirstCountableTopology X`) via the Kenderov–Revalski strong variational principle for
proper lower semicontinuous bounded-below extended-real functionals. -/
theorem t35Space_and_firstCountable_iff_strong_variational_principle
    {X : Type*} [TopologicalSpace X] [T2Space X] :
    (T35Space X ∧ FirstCountableTopology X) ↔
      ∀ (f : X → EReal) (x₀ : X) (ε : ℝ),
        (∀ x : X, f x ≠ ⊥) → IsFiniteProper f → LowerSemicontinuous f →
        IsRealBoundedBelow f → x₀ ∈ finiteDom f → 0 < ε →
        ∃ h : X →ᵇ ℝ, (∀ x : X, 0 ≤ h x) ∧ h x₀ = 0 ∧
          ‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε ∧
          IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀ := by
  refine ⟨fun ⟨ht35, hfc⟩ ↦ ?_, t35Space_and_firstCountable_of_strong_variational_principle⟩
  have : T35Space X := ht35
  have : FirstCountableTopology X := hfc
  intro f x₀ ε _ _ hf_lsc hf_bdd hx₀ hε
  exact kenderov_revalski_strong_variational_principle hf_lsc hf_bdd hx₀ hε

/-! ### Concrete non-vacuity benchmarks on `ℝ` -/

/-- Concrete instantiation of `kenderov_revalski_variational_principle` on `ℝ` for the `{0, 1}`
indicator of `[1, +∞)` at `x₀ = 0`: there exists a nonnegative bounded continuous perturbation
`h : ℝ →ᵇ ℝ` with `h 0 = 0`, `‖h‖ = 1`, `h x = 1` for every `x ≥ 1`, and a global minimum of
`closedZeroOneIndicator (Set.Ici 1) + h` at `0`. -/
theorem closedIndicator_Ici_one_variational_at_zero :
    ∃ h : ℝ →ᵇ ℝ, (∀ x : ℝ, 0 ≤ h x) ∧ h 0 = 0 ∧ ‖h‖ = 1 ∧
      (∀ x : ℝ, 1 ≤ x → h x = 1) ∧
      IsMinOn (fun x : ℝ ↦ closedZeroOneIndicator (Ici (1 : ℝ)) x + (h x : EReal)) univ 0 := by
  have hx₀ : (0 : ℝ) ∉ Ici (1 : ℝ) := by simp
  have hiInf : (⨅ x : ℝ, closedZeroOneIndicator (Ici (1 : ℝ)) x) = 0 :=
    iInf_closedZeroOneIndicator_of_nonempty ⟨1, mem_Ici.mpr le_rfl⟩
  have hfε : closedZeroOneIndicator (Ici (1 : ℝ)) 0 <
      (⨅ x : ℝ, closedZeroOneIndicator (Ici (1 : ℝ)) x) + ((2 : ℝ) : EReal) := by
    rw [closedZeroOneIndicator_of_notMem hx₀, hiInf, zero_add, ← EReal.coe_one,
      EReal.coe_lt_coe_iff]
    norm_num
  obtain ⟨h, hh_nonneg, hh_zero, _, hh_norm, hh_min⟩ :=
    kenderov_revalski_variational_principle
      (lowerSemicontinuous_closedZeroOneIndicator isClosed_Ici)
      (isRealBoundedBelow_closedZeroOneIndicator (Ici (1 : ℝ)))
      (mem_finiteDom_closedZeroOneIndicator (Ici (1 : ℝ)) 0)
      zero_lt_two hfε
  have hnorm_one : ‖h‖ = 1 := by
    rw [hh_norm, closedZeroOneIndicator_of_notMem hx₀, hiInf, sub_zero, EReal.toReal_one]
  refine ⟨h, hh_nonneg, hh_zero, hnorm_one, fun x hx ↦ ?_, hh_min⟩
  have hle_one : h x ≤ 1 := (BoundedContinuousFunction.apply_le_norm h x).trans_eq hnorm_one
  have hmin_x : closedZeroOneIndicator (Ici (1 : ℝ)) 0 + (h 0 : EReal) ≤
      closedZeroOneIndicator (Ici (1 : ℝ)) x + (h x : EReal) := hh_min (mem_univ x)
  rw [closedZeroOneIndicator_of_notMem hx₀, closedZeroOneIndicator_of_mem hx, hh_zero,
    EReal.coe_zero, add_zero, zero_add, ← EReal.coe_one, EReal.coe_le_coe_iff] at hmin_x
  exact le_antisymm hle_one hmin_x

/-- Concrete instantiation of `kenderov_revalski_strong_variational_principle` on `ℝ` for the
`{0, 1}` indicator of `[1, +∞)` at `x₀ = 0`: for every `ε > 0`, there exists a nonnegative bounded
continuous perturbation `h : ℝ →ᵇ ℝ` with `h 0 = 0`, `‖h‖ < 1 + ε`, `1 < h x` for every `x ≥ 1`,
and a strong minimum (hence Tychonoff well-posed minimization) of
`closedZeroOneIndicator (Set.Ici 1) + h` at `0`. -/
theorem closedIndicator_Ici_one_strong_variational_at_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ →ᵇ ℝ, (∀ x : ℝ, 0 ≤ h x) ∧ h 0 = 0 ∧ ‖h‖ < 1 + ε ∧
      (∀ x : ℝ, 1 ≤ x → 1 < h x) ∧
      IsStrongMinAt
        (fun x : ℝ ↦ closedZeroOneIndicator (Ici (1 : ℝ)) x + (h x : EReal)) 0 ∧
      IsTychonoffWellPosedMin
        (fun x : ℝ ↦ closedZeroOneIndicator (Ici (1 : ℝ)) x + (h x : EReal)) := by
  have hx₀ : (0 : ℝ) ∉ Ici (1 : ℝ) := by simp
  have hiInf : (⨅ x : ℝ, closedZeroOneIndicator (Ici (1 : ℝ)) x) = 0 :=
    iInf_closedZeroOneIndicator_of_nonempty ⟨1, mem_Ici.mpr le_rfl⟩
  obtain ⟨h, hh_nonneg, hh_zero, hh_norm, hh_str⟩ :=
    kenderov_revalski_strong_variational_principle
      (lowerSemicontinuous_closedZeroOneIndicator isClosed_Ici)
      (isRealBoundedBelow_closedZeroOneIndicator (Ici (1 : ℝ)))
      (mem_finiteDom_closedZeroOneIndicator (Ici (1 : ℝ)) 0)
      hε
  rw [closedZeroOneIndicator_of_notMem hx₀, hiInf, sub_zero, EReal.toReal_one] at hh_norm
  refine ⟨h, hh_nonneg, hh_zero, hh_norm, fun x hx ↦ ?_, hh_str,
    isTychonoffWellPosedMin_iff.mpr ⟨0, hh_str⟩⟩
  have hne : x ≠ 0 := by linarith
  have hlt : closedZeroOneIndicator (Ici (1 : ℝ)) 0 + (h 0 : EReal) <
      closedZeroOneIndicator (Ici (1 : ℝ)) x + (h x : EReal) := hh_str.lt_of_ne hne
  rw [closedZeroOneIndicator_of_notMem hx₀, closedZeroOneIndicator_of_mem hx, hh_zero,
    EReal.coe_zero, add_zero, zero_add, ← EReal.coe_one, EReal.coe_lt_coe_iff] at hlt
  exact hlt

/-- Concrete non-vacuity witness showing that `ℝ` (via `T35Space ℝ`) satisfies the exact-norm
variational principle hypothesis of `t35Space_of_exact_norm_variational_principle`. -/
theorem real_exact_norm_variational_principle :
    ∀ (f : ℝ → EReal) (x₀ : ℝ),
      (∀ x : ℝ, f x ≠ ⊥) → IsFiniteProper f → LowerSemicontinuous f →
      IsRealBoundedBelow f → x₀ ∈ finiteDom f →
      ∃ h : ℝ →ᵇ ℝ, (∀ x : ℝ, 0 ≤ h x) ∧ h x₀ = 0 ∧
        ‖h‖ = (f x₀ - ⨅ x, f x).toReal ∧
        IsMinOn (fun x ↦ f x + (h x : EReal)) univ x₀ :=
  t35Space_iff_exact_norm_variational_principle.mp (inferInstance : T35Space ℝ)

/-- Concrete non-vacuity witness showing that `ℝ` (via `T35Space ℝ` and
`FirstCountableTopology ℝ`) satisfies the strong variational principle hypothesis of
`t35Space_and_firstCountable_of_strong_variational_principle`. -/
theorem real_strong_variational_principle :
    ∀ (f : ℝ → EReal) (x₀ : ℝ) (ε : ℝ),
      (∀ x : ℝ, f x ≠ ⊥) → IsFiniteProper f → LowerSemicontinuous f →
      IsRealBoundedBelow f → x₀ ∈ finiteDom f → 0 < ε →
      ∃ h : ℝ →ᵇ ℝ, (∀ x : ℝ, 0 ≤ h x) ∧ h x₀ = 0 ∧
        ‖h‖ < (f x₀ - ⨅ x, f x).toReal + ε ∧
        IsStrongMinAt (fun x ↦ f x + (h x : EReal)) x₀ :=
  t35Space_and_firstCountable_iff_strong_variational_principle.mp
    ⟨(inferInstance : T35Space ℝ), (inferInstance : FirstCountableTopology ℝ)⟩

end Papers.arxiv_2306_14001
