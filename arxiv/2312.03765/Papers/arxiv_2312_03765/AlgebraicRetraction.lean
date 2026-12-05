module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Waldemar Sieg, "Linear extensions of
   Baire-one and Borel functions", arXiv:2312.03765, https://arxiv.org/abs/2312.03765. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Papers.arxiv_2312_03765.FunctionClasses

/-!
# Algebraic Retractions and Linear Extensions of First-Borel-Class and Baire-One Functions

This module formalizes the piecewise-defined algebraic retraction $\varphi \colon X \to A \subseteq
X$, its descriptive and piecewise-continuous regularity properties, and the resulting positive,
unity-preserving, and isometric linear extension operators for first-Borel-class and Baire-one
functions from Sections 2 and 3 of Waldemar Sieg, "Linear extensions of Baire-one and Borel
functions" (`arXiv:2312.03765`), under standard Lean axioms:

1. **Piecewise-defined algebraic retraction**: given $A \subseteq X$ and $g \colon X \setminus A \to
   A$, the subtype-valued retraction `retractionToSubtype A g : X → A` and ambient self-map
   `algebraicRetraction A g : X → X` fix $A$ pointwise and map $X \setminus A$ via $g$. When $A$ is
   both $F_\sigma$ (`Descriptive.IsBoldfaceSigma0 2 A`) and $G_\delta$ (`IsGδ A`) and $g$ is
   continuous, `algebraicRetraction A g` belongs to $\mathscr{P}(X, X) \cap \mathfrak{flB}(X, X)$,
   to $\mathfrak{fcBor}(X, X)$ (`Descriptive.IsBaireOne`) when `[PerfectlyNormalSpace X]`, and to
   $\mathscr{B}_1(\mathbb{R}, \mathbb{R})$ (`IsBaireClassOne`) when $X = \mathbb{R}$.
2. **Pullback and positive isometric linear extension for $\mathfrak{fcBor}$**: precomposition with
   `retractionToSubtype A g` pulls back `Descriptive.IsBaireOne` maps $A \to Y$ to
   `Descriptive.IsBaireOne` maps $X \to Y$ on arbitrary topological spaces $X, Y$, inducing a
   positive, monotone, lattice-homomorphic, unity-preserving linear extension operator
   `phiStarFirstBorel : firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X` whose restriction
   `phiStarBoundedFirstBorel` to `boundedFirstBorelSubmodule A` is a linear isometry.
3. **Positive isometric linear extension for $\mathscr{B}_1(A, \mathbb{R})$**: for any nonempty
   $F_\sigma \cap G_\delta$ subset $A \subseteq \mathbb{R}$, choosing a constant continuous map
   `constRetractionMap hA : (Aᶜ : Set ℝ) → A` yields a positive, unity-preserving linear extension
   operator `phiStarBaireClassOne : baireClassOneSubmodule A →ₗ[ℝ] baireClassOneSubmodule ℝ` whose
   bounded restriction `phiStarBoundedBaireClassOne` is a linear isometry, together with sharpness
   of `A.Nonempty` for unity preservation (`not_exists_unity_preserving_linear_map_empty_real`).
4. **Unconditional linear isometric extension for $\mathfrak{fcBor}$**: on any topological space $X$
   and any $F_\sigma \cap G_\delta$ subset $A \subseteq X$ (without requiring a continuous
   retraction on $A^c$ or nonemptiness of $A$), `pointFirstBorelExtension` and
   `pointBoundedFirstBorelExtension` give a linear extension operator restricting to a linear
   isometry on bounded functions.
5. **Joint intended-domain non-vacuity**: concrete verification on the half-open interval
   `Set.Ioc (0 : ℝ) 1` (nonempty, neither open nor closed, simultaneously $F_\sigma$ and $G_\delta$)
   equipped with a non-constant continuous map `iocComplementRetractionMap` on `(Set.Ioc 0 1)ᶜ` and
   a discontinuous bounded Baire-one function `iocPointIndicator` of supremum norm `1`.

## Main declarations

- `Papers.arxiv_2312_03765.retractionToSubtype`,
  `Papers.arxiv_2312_03765.algebraicRetraction`.
- `Papers.arxiv_2312_03765.isPiecewiseContinuous_algebraicRetraction`,
  `Papers.arxiv_2312_03765.isFirstLevelBorel_algebraicRetraction`,
  `Papers.arxiv_2312_03765.isPiecewiseContinuous_and_isFirstLevelBorel_algebraicRetraction`,
  `Papers.arxiv_2312_03765.isBaireOne_algebraicRetraction`,
  `Papers.arxiv_2312_03765.isBaireClassOne_algebraicRetraction_real`.
- `Papers.arxiv_2312_03765.isBaireOne_comp_retractionToSubtype`,
  `Papers.arxiv_2312_03765.phiStarFirstBorel`,
  `Papers.arxiv_2312_03765.phiStarBoundedFirstBorel`,
  `Papers.arxiv_2312_03765.exists_firstBorel_linear_extension_of_retraction`.
- `Papers.arxiv_2312_03765.constRetractionMap`,
  `Papers.arxiv_2312_03765.isBaireClassOne_comp_retractionToSubtype_real`,
  `Papers.arxiv_2312_03765.phiStarBaireClassOne`,
  `Papers.arxiv_2312_03765.phiStarBoundedBaireClassOne`,
  `Papers.arxiv_2312_03765.exists_baireClassOne_linear_extension_real`,
  `Papers.arxiv_2312_03765.not_exists_unity_preserving_linear_map_empty_real`.
- `Papers.arxiv_2312_03765.pointFirstBorelExtension`,
  `Papers.arxiv_2312_03765.pointBoundedFirstBorelExtension`,
  `Papers.arxiv_2312_03765.exists_firstBorel_linear_extension`.
- `Papers.arxiv_2312_03765.iocComplementRetractionMap`,
  `Papers.arxiv_2312_03765.iocPointIndicator`,
  `Papers.arxiv_2312_03765.intended_domain_nonvacuity_iocUnitInterval`.

## Source correspondence

- `main.tex`, Section 2 (lines 183–213):
  - Eq. (1) (lines 186–191): `retractionToSubtype`, `algebraicRetraction`.
  - Lemma 3 (lines 183–213): `isPiecewiseContinuous_algebraicRetraction`,
    `isFirstLevelBorel_algebraicRetraction`,
    `isPiecewiseContinuous_and_isFirstLevelBorel_algebraicRetraction`,
    `isBaireOne_algebraicRetraction`, `isBaireClassOne_algebraicRetraction_real`.
- `main.tex`, Section 3 (lines 218–253 & 272–322):
  - Theorem 2 (lines 218–253): `isBaireOne_comp_retractionToSubtype`,
    `phiStarFirstBorel`, `phiStarBoundedFirstBorel`,
    `exists_firstBorel_linear_extension_of_retraction`.
  - Theorem 3 (lines 272–295): `constRetractionMap`,
    `isBaireClassOne_comp_retractionToSubtype_real`, `phiStarBaireClassOne`,
    `phiStarBoundedBaireClassOne`, `exists_baireClassOne_linear_extension_real`,
    `not_exists_unity_preserving_linear_map_empty_real`.
  - Theorem 4 (lines 299–322): `pointFirstBorelExtension`,
    `pointBoundedFirstBorelExtension`, `exists_firstBorel_linear_extension`.
-/

@[expose] public section

open Filter Function Metric PaperLib Set TopologicalSpace Topology
open scoped ENNReal

namespace Papers.arxiv_2312_03765

/-! ### Piecewise-defined algebraic retraction and descriptive regularity -/

section AlgebraicRetractionConstruction

/-- The subtype-valued algebraic retraction onto `A : Set X` extending the identity on `A` by a
given map `g : (Aᶜ : Set X) → A` on the complement `Aᶜ`. -/
noncomputable def retractionToSubtype {X : Type*} (A : Set X) (g : (Aᶜ : Set X) → A)
    (x : X) : A := by
  classical
  exact if hx : x ∈ A then ⟨x, hx⟩ else g ⟨x, hx⟩

/-- Definitional unfolding of `retractionToSubtype`. -/
theorem retractionToSubtype_def {X : Type*} (A : Set X) (g : (Aᶜ : Set X) → A) (x : X) :
    retractionToSubtype A g x =
      by classical exact if hx : x ∈ A then ⟨x, hx⟩ else g ⟨x, hx⟩ :=
  rfl

/-- The ambient algebraic retraction `φ : X → X` onto `A : Set X` sending `x ∈ A` to `x` and
`x ∈ Aᶜ` to `(g ⟨x, hx⟩ : X)`. -/
noncomputable def algebraicRetraction {X : Type*} (A : Set X) (g : (Aᶜ : Set X) → A)
    (x : X) : X :=
  (retractionToSubtype A g x : X)

/-- Definitional unfolding of `algebraicRetraction`. -/
theorem algebraicRetraction_def {X : Type*} (A : Set X) (g : (Aᶜ : Set X) → A) (x : X) :
    algebraicRetraction A g x = (retractionToSubtype A g x : X) :=
  rfl

/-- On an element `x ∈ A`, `retractionToSubtype A g x` evaluates to `⟨x, hx⟩`. -/
@[simp, grind =]
theorem retractionToSubtype_of_mem {X : Type*} {A : Set X} (g : (Aᶜ : Set X) → A)
    {x : X} (hx : x ∈ A) : retractionToSubtype A g x = ⟨x, hx⟩ := by
  classical
  rw [retractionToSubtype_def, dite_eq_left hx]

/-- On an element `x ∉ A`, `retractionToSubtype A g x` evaluates to `g ⟨x, hx⟩`. -/
@[simp, grind =]
theorem retractionToSubtype_of_notMem {X : Type*} {A : Set X} (g : (Aᶜ : Set X) → A)
    {x : X} (hx : x ∉ A) : retractionToSubtype A g x = g ⟨x, hx⟩ := by
  classical
  rw [retractionToSubtype_def, dite_eq_right hx]

/-- Evaluating `retractionToSubtype A g` at `(a : X)` for `a : A` recovers `a`. -/
theorem retractionToSubtype_coe {X : Type*} {A : Set X} (g : (Aᶜ : Set X) → A) (a : A) :
    retractionToSubtype A g a.1 = a :=
  retractionToSubtype_of_mem g a.2

/-- On an element `x ∈ A`, `algebraicRetraction A g x` fixes `x`. -/
@[simp, grind =]
theorem algebraicRetraction_of_mem {X : Type*} {A : Set X} (g : (Aᶜ : Set X) → A)
    {x : X} (hx : x ∈ A) : algebraicRetraction A g x = x :=
  congrArg Subtype.val (retractionToSubtype_of_mem g hx)

/-- On an element `x ∉ A`, `algebraicRetraction A g x` evaluates to `(g ⟨x, hx⟩ : X)`. -/
@[simp, grind =]
theorem algebraicRetraction_of_notMem {X : Type*} {A : Set X} (g : (Aᶜ : Set X) → A)
    {x : X} (hx : x ∉ A) : algebraicRetraction A g x = (g ⟨x, hx⟩ : X) :=
  congrArg Subtype.val (retractionToSubtype_of_notMem g hx)

/-- Every value of `algebraicRetraction A g` belongs to `A`. -/
theorem algebraicRetraction_mem {X : Type*} (A : Set X) (g : (Aᶜ : Set X) → A) (x : X) :
    algebraicRetraction A g x ∈ A :=
  (retractionToSubtype A g x).2

/-- `retractionToSubtype A g` is an algebraic retraction onto `A`. -/
theorem isAlgebraicRetraction_retractionToSubtype {X : Type*} (A : Set X)
    (g : (Aᶜ : Set X) → A) : IsAlgebraicRetraction (retractionToSubtype A g) :=
  fun _ hx ↦ algebraicRetraction_of_mem g hx

/-- `algebraicRetraction A g` is an ambient algebraic retraction onto `A`. -/
theorem isAmbientAlgebraicRetraction_algebraicRetraction {X : Type*} (A : Set X)
    (g : (Aᶜ : Set X) → A) : IsAmbientAlgebraicRetraction A (algebraicRetraction A g) :=
  (isAlgebraicRetraction_retractionToSubtype A g).isAmbientAlgebraicRetraction

/-- `retractionToSubtype A g` is surjective onto `A`. -/
theorem surjective_retractionToSubtype {X : Type*} (A : Set X) (g : (Aᶜ : Set X) → A) :
    Surjective (retractionToSubtype A g) :=
  (isAlgebraicRetraction_retractionToSubtype A g).surjective

/-- If `X` is a nonempty topological space, `A ⊆ X` is both $F_\sigma$ and $G_\delta$, and
`g : (Aᶜ : Set X) → A` is continuous, then `algebraicRetraction A g` is piecewise continuous on
`X`. -/
theorem isPiecewiseContinuous_algebraicRetraction {X : Type*} [TopologicalSpace X] [Nonempty X]
    {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    IsPiecewiseContinuous (algebraicRetraction A g) := by
  obtain ⟨F₀, hF₀c, hF₀eq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hAFσ
  have hAcompl : Descriptive.IsBoldfaceSigma0 2 Aᶜ :=
    (Descriptive.isBoldfacePi0_two_iff_isGδ.mpr hAGδ).isBoldfaceSigma0_compl
  obtain ⟨G₀, hG₀c, hG₀eq⟩ := Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed.mp hAcompl
  let F : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range (n + 1), F₀ k
  let G : ℕ → Set X := fun n ↦ ⋃ k ∈ Finset.range (n + 1), G₀ k
  let H : ℕ → Set X := fun n ↦ F n ∪ G n
  have hFc (n : ℕ) : IsClosed (F n) := isClosed_biUnion_finset fun k _ ↦ hF₀c k
  have hGc (n : ℕ) : IsClosed (G n) := isClosed_biUnion_finset fun k _ ↦ hG₀c k
  have hHc (n : ℕ) : IsClosed (H n) := (hFc n).union (hGc n)
  have hHm : Monotone H := fun m n hmn ↦
    union_subset_union
      (biUnion_subset_biUnion_left fun k hk ↦
        Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hmn 1)))
      (biUnion_subset_biUnion_left fun k hk ↦
        Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans_le (Nat.add_le_add_right hmn 1)))
  have hFA (n : ℕ) : F n ⊆ A := hF₀eq ▸ iUnion₂_subset fun k _ ↦ subset_iUnion F₀ k
  have hGAc (n : ℕ) : G n ⊆ Aᶜ := hG₀eq ▸ iUnion₂_subset fun k _ ↦ subset_iUnion G₀ k
  have hHcov : (⋃ n, H n) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ A
    · obtain ⟨k, hxk⟩ := mem_iUnion.mp (hF₀eq ▸ hx)
      exact mem_iUnion.mpr ⟨k, Or.inl (mem_iUnion₂.mpr ⟨k, Finset.self_mem_range_succ k, hxk⟩)⟩
    · have hxAc : x ∈ Aᶜ := hx
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hG₀eq ▸ hxAc)
      exact mem_iUnion.mpr ⟨k, Or.inr (mem_iUnion₂.mpr ⟨k, Finset.self_mem_range_succ k, hxk⟩)⟩
  refine isPiecewiseContinuous_iff_exists_monotone_isClosed.mpr ⟨H, hHm, hHc, hHcov, fun n ↦ ?_⟩
  rw [← continuousOn_iff_continuous_domRestrict]
  have hcontF : ContinuousOn (algebraicRetraction A g) (F n) :=
    continuousOn_id.congr fun x hx ↦ algebraicRetraction_of_mem g (hFA n hx)
  have hcontG : ContinuousOn (algebraicRetraction A g) (G n) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let incl : G n → (Aᶜ : Set X) := fun z ↦ ⟨z.1, hGAc n z.2⟩
    have hincl : Continuous incl := Continuous.subtype_mk continuous_subtype_val _
    have heq : (G n).domRestrict (algebraicRetraction A g) =
        (fun a : A ↦ (a : X)) ∘ g ∘ incl := by
      ext z
      exact algebraicRetraction_of_notMem g (hGAc n z.2)
    rw [heq]
    exact continuous_subtype_val.comp (hg.comp hincl)
  exact hcontF.union_of_isClosed hcontG (hFc n) (hGc n)

/-- If `A ⊆ X` is both $F_\sigma$ and $G_\delta$ in a topological space `X` and
`g : (Aᶜ : Set X) → A` is continuous, then `algebraicRetraction A g` belongs to the first level
Borel class on `X`. -/
theorem isFirstLevelBorel_algebraicRetraction {X : Type*} [TopologicalSpace X]
    {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    IsFirstLevelBorel (algebraicRetraction A g) := by
  rw [isFirstLevelBorel_iff_forall_isClosed]
  intro F hF
  have hSc : IsClosed (g ⁻¹' (((↑) : A → X) ⁻¹' F)) :=
    (hF.preimage continuous_subtype_val).preimage hg
  obtain ⟨C, hCc, hCS⟩ := isClosed_induced_iff.mp hSc
  have hpre : algebraicRetraction A g ⁻¹' F = (A ∩ F) ∪ (Aᶜ ∩ C) := by
    ext x
    by_cases hx : x ∈ A
    · have hnotAc : x ∉ Aᶜ := fun h ↦ h hx
      simp [hx, hnotAc]
    · have hxAc : x ∈ Aᶜ := hx
      have hmemC : (⟨x, hxAc⟩ : (Aᶜ : Set X)) ∈ ((↑) : (Aᶜ : Set X) → X) ⁻¹' C ↔ x ∈ C := Iff.rfl
      rw [hCS] at hmemC
      simp only [mem_preimage, algebraicRetraction_of_notMem g hx, mem_union, mem_inter_iff, hx,
        false_and, hxAc, true_and, false_or]
      exact hmemC
  rw [hpre]
  have hAF : Descriptive.IsBoldfaceSigma0 2 (A ∩ F) :=
    hAFσ.inter ((Descriptive.isBoldfacePi0_one_iff.mpr hF).isBoldfaceSigma0_succ)
  have hAcompl : Descriptive.IsBoldfaceSigma0 2 Aᶜ :=
    (Descriptive.isBoldfacePi0_two_iff_isGδ.mpr hAGδ).isBoldfaceSigma0_compl
  have hAcC : Descriptive.IsBoldfaceSigma0 2 (Aᶜ ∩ C) :=
    hAcompl.inter ((Descriptive.isBoldfacePi0_one_iff.mpr hCc).isBoldfaceSigma0_succ)
  exact hAF.union hAcC

/-- On a nonempty topological space `X`, if `A ⊆ X` is both $F_\sigma$ and $G_\delta$ and
`g : (Aᶜ : Set X) → A` is continuous, then `algebraicRetraction A g` belongs simultaneously to the
piecewise continuous class and the first level Borel class. -/
theorem isPiecewiseContinuous_and_isFirstLevelBorel_algebraicRetraction {X : Type*}
    [TopologicalSpace X] [Nonempty X] {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A)
    (hAGδ : IsGδ A) {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    IsPiecewiseContinuous (algebraicRetraction A g) ∧
      IsFirstLevelBorel (algebraicRetraction A g) :=
  ⟨isPiecewiseContinuous_algebraicRetraction hAFσ hAGδ hg,
    isFirstLevelBorel_algebraicRetraction hAFσ hAGδ hg⟩

/-- On a perfectly normal topological space `X`, if `A ⊆ X` is both $F_\sigma$ and $G_\delta$ and
`g : (Aᶜ : Set X) → A` is continuous, then `algebraicRetraction A g` belongs to the first Borel
class (`Descriptive.IsBaireOne`). -/
theorem isBaireOne_algebraicRetraction {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    Descriptive.IsBaireOne (algebraicRetraction A g) :=
  (isFirstLevelBorel_algebraicRetraction hAFσ hAGδ hg).isBaireOne

/-- On `ℝ`, if `A ⊆ ℝ` is both $F_\sigma$ and $G_\delta$ and `g : (Aᶜ : Set ℝ) → A` is continuous,
then `algebraicRetraction A g` is a Baire-one function (`IsBaireClassOne`). -/
theorem isBaireClassOne_algebraicRetraction_real {A : Set ℝ}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set ℝ) → A} (hg : Continuous g) :
    IsBaireClassOne (algebraicRetraction A g) :=
  Descriptive.isBaireOne_iff_isBaireClassOne_real.mp (isBaireOne_algebraicRetraction hAFσ hAGδ hg)

end AlgebraicRetractionConstruction

/-! ### Positive isometric linear extension operator for the first Borel class -/

section FirstBorelExtensionViaRetraction

private lemma memℓp_infty_comp {α β : Type*} {f : α → ℝ} (hf : Memℓp f ∞) (r : β → α) :
    Memℓp (f ∘ r) ∞ := by
  obtain ⟨C, hC⟩ := hf.bddAbove
  exact memℓp_infty ⟨C, by rintro _ ⟨x, rfl⟩; exact hC ⟨r x, rfl⟩⟩

private lemma norm_lp_infty_comp_of_surjective {α β : Type*} {r : β → α} (hr : Surjective r)
    (f : lp (fun _ : α ↦ ℝ) ∞) :
    ‖(⟨(f : α → ℝ) ∘ r, memℓp_infty_comp (lp.memℓp f) r⟩ : lp (fun _ : β ↦ ℝ) ∞)‖ = ‖f‖ := by
  let fComp : lp (fun _ : β ↦ ℝ) ∞ := ⟨(f : α → ℝ) ∘ r, memℓp_infty_comp (lp.memℓp f) r⟩
  change ‖fComp‖ = ‖f‖
  refine le_antisymm
    (lp.norm_le_of_forall_le (norm_nonneg f) fun x ↦
      lp.norm_apply_le_norm ENNReal.top_ne_zero f (r x))
    (lp.norm_le_of_forall_le (norm_nonneg fComp) fun a ↦ ?_)
  obtain ⟨x, rfl⟩ := hr a
  exact lp.norm_apply_le_norm ENNReal.top_ne_zero fComp x

/-- Precomposing any first-Borel-class map `f : A → Y` into a topological space `Y` with
`retractionToSubtype A g` yields a first-Borel-class map `X → Y` whenever `A ⊆ X` is both
$F_\sigma$ and $G_\delta$ and `g : (Aᶜ : Set X) → A` is continuous. -/
theorem isBaireOne_comp_retractionToSubtype {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) {f : A → Y} (hf : Descriptive.IsBaireOne f) :
    Descriptive.IsBaireOne (f ∘ retractionToSubtype A g) := by
  intro U hU
  obtain ⟨K, hKc, hKeq⟩ := Descriptive.isBaireOne_iff_exists_isClosed_iUnion.mp hf U hU
  choose G hGc hGK using fun n ↦ isClosed_induced_iff.mp (hKc n)
  have hpre : (f ∘ retractionToSubtype A g) ⁻¹' U =
      ⋃ n, algebraicRetraction A g ⁻¹' G n := by
    ext x
    simp only [Function.comp_apply, mem_preimage, mem_iUnion]
    change retractionToSubtype A g x ∈ f ⁻¹' U ↔ _
    rw [hKeq, mem_iUnion]
    refine exists_congr fun n ↦ ?_
    rw [← hGK n]
    rfl
  rw [hpre]
  have hflb := isFirstLevelBorel_iff_forall_isClosed.mp
    (isFirstLevelBorel_algebraicRetraction hAFσ hAGδ hg)
  exact PaperLib.Descriptive.IsBoldfaceSigma0.iUnion_nat fun n ↦ hflb (G n) (hGc n)

/-- The linear extension operator $\varphi^\star \colon \mathfrak{fcBor}(A, \mathbb{R}) \to
\mathfrak{fcBor}(X, \mathbb{R})$ induced by precomposition with `retractionToSubtype A g`. -/
noncomputable def phiStarFirstBorel {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X where
  toFun f := ⟨(f : A → ℝ) ∘ retractionToSubtype A g,
    by exact isBaireOne_comp_retractionToSubtype hAFσ hAGδ hg f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercing `phiStarFirstBorel hAFσ hAGδ hg f` to `X → ℝ` gives
`(f : A → ℝ) ∘ retractionToSubtype A g`. -/
@[simp]
theorem coe_phiStarFirstBorel_apply {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) (f : firstBorelSubmodule A) :
    ((phiStarFirstBorel hAFσ hAGδ hg f : firstBorelSubmodule X) : X → ℝ) =
      (f : A → ℝ) ∘ retractionToSubtype A g :=
  rfl

/-- `phiStarFirstBorel` extends every `f ∈ firstBorelSubmodule A` from `A` to `X`. -/
theorem phiStarFirstBorel_extends {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) (f : firstBorelSubmodule A) (a : A) :
    (phiStarFirstBorel hAFσ hAGδ hg f : X → ℝ) a.1 = (f : A → ℝ) a := by
  simp

/-- `phiStarFirstBorel` is monotone with respect to the pointwise partial order. -/
theorem phiStarFirstBorel_monotone {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    Monotone (phiStarFirstBorel hAFσ hAGδ hg) :=
  fun _ _ h x ↦ h (retractionToSubtype A g x)

/-- `phiStarFirstBorel` is a positive (non-negative) linear operator. -/
theorem phiStarFirstBorel_nonneg {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) {f : firstBorelSubmodule A} (hf : 0 ≤ f) :
    0 ≤ phiStarFirstBorel hAFσ hAGδ hg f :=
  fun x ↦ hf (retractionToSubtype A g x)

/-- `phiStarFirstBorel` preserves the constant unit function `1`. -/
@[simp]
theorem phiStarFirstBorel_one {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    phiStarFirstBorel hAFσ hAGδ hg 1 = 1 :=
  rfl

/-- `phiStarFirstBorel` preserves pointwise binary suprema. -/
theorem phiStarFirstBorel_map_sup {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) (f₁ f₂ : firstBorelSubmodule A) :
    phiStarFirstBorel hAFσ hAGδ hg (f₁ ⊔ f₂) =
      phiStarFirstBorel hAFσ hAGδ hg f₁ ⊔ phiStarFirstBorel hAFσ hAGδ hg f₂ :=
  rfl

/-- `phiStarFirstBorel` preserves pointwise binary infima. -/
theorem phiStarFirstBorel_map_inf {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) (f₁ f₂ : firstBorelSubmodule A) :
    phiStarFirstBorel hAFσ hAGδ hg (f₁ ⊓ f₂) =
      phiStarFirstBorel hAFσ hAGδ hg f₁ ⊓ phiStarFirstBorel hAFσ hAGδ hg f₂ :=
  rfl

/-- The linear isometric restriction $\varphi^\star \colon \mathfrak{fcBor}^b(A, \mathbb{R}) \to
\mathfrak{fcBor}^b(X, \mathbb{R})$ on bounded functions of the first Borel class equipped with the
supremum norm. -/
noncomputable def phiStarBoundedFirstBorel {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    boundedFirstBorelSubmodule A →ₗᵢ[ℝ] boundedFirstBorelSubmodule X where
  toLinearMap :=
    { toFun f :=
        ⟨⟨(f.1 : A → ℝ) ∘ retractionToSubtype A g,
            by exact memℓp_infty_comp (lp.memℓp f.1) (retractionToSubtype A g)⟩,
          by exact isBaireOne_comp_retractionToSubtype hAFσ hAGδ hg f.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  norm_map' f := by
    exact norm_lp_infty_comp_of_surjective (surjective_retractionToSubtype A g) f.1

/-- Coercing `phiStarBoundedFirstBorel hAFσ hAGδ hg f` to `X → ℝ` gives
`(f.1 : A → ℝ) ∘ retractionToSubtype A g`. -/
@[simp]
theorem coe_phiStarBoundedFirstBorel_apply {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) (f : boundedFirstBorelSubmodule A) :
    (((phiStarBoundedFirstBorel hAFσ hAGδ hg f).1 : lp (fun _ : X ↦ ℝ) ∞) : X → ℝ) =
      (f.1 : A → ℝ) ∘ retractionToSubtype A g :=
  rfl

/-- `phiStarBoundedFirstBorel` intertwines `boundedFirstBorelInclusion` with `phiStarFirstBorel`. -/
theorem phiStarFirstBorel_comp_inclusion {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) (f : boundedFirstBorelSubmodule A) :
    phiStarFirstBorel hAFσ hAGδ hg (boundedFirstBorelInclusion A f) =
      boundedFirstBorelInclusion X (phiStarBoundedFirstBorel hAFσ hAGδ hg f) :=
  rfl

/-- If `A ⊆ X` is both $F_\sigma$ and $G_\delta$ in a topological space `X` and
`g : (Aᶜ : Set X) → A` is continuous, then there exists a positive, monotone, unity-preserving
`ℝ`-linear extension operator `T : firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X` whose
restriction `Tb` to `boundedFirstBorelSubmodule A` is a linear isometry. -/
theorem exists_firstBorel_linear_extension_of_retraction {X : Type*} [TopologicalSpace X]
    {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set X) → A} (hg : Continuous g) :
    ∃ (T : firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X)
      (Tb : boundedFirstBorelSubmodule A →ₗᵢ[ℝ] boundedFirstBorelSubmodule X),
      (∀ (f : firstBorelSubmodule A) (a : A), (T f : X → ℝ) a.1 = (f : A → ℝ) a) ∧
      Monotone T ∧
      (∀ f : firstBorelSubmodule A, 0 ≤ f → 0 ≤ T f) ∧
      T 1 = 1 ∧
      ∀ f : boundedFirstBorelSubmodule A,
        T (boundedFirstBorelInclusion A f) = boundedFirstBorelInclusion X (Tb f) :=
  ⟨phiStarFirstBorel hAFσ hAGδ hg, phiStarBoundedFirstBorel hAFσ hAGδ hg,
    phiStarFirstBorel_extends hAFσ hAGδ hg, phiStarFirstBorel_monotone hAFσ hAGδ hg,
    fun _ hf ↦ phiStarFirstBorel_nonneg hAFσ hAGδ hg hf, phiStarFirstBorel_one hAFσ hAGδ hg,
    phiStarFirstBorel_comp_inclusion hAFσ hAGδ hg⟩

end FirstBorelExtensionViaRetraction

/-! ### Positive isometric linear extension operator for Baire-one functions on `ℝ` -/

section BaireClassOneExtensionReal

/-- The constant map `(Aᶜ : Set X) → A` sending every point of `Aᶜ` to the distinguished element
`⟨hA.some, hA.some_mem⟩` of a nonempty subset `A ⊆ X`. -/
noncomputable def constRetractionMap {X : Type*} {A : Set X} (hA : A.Nonempty) :
    (Aᶜ : Set X) → A :=
  fun _ ↦ ⟨hA.some, hA.some_mem⟩

/-- Definitional unfolding of `constRetractionMap`. -/
theorem constRetractionMap_def {X : Type*} {A : Set X} (hA : A.Nonempty) (x : (Aᶜ : Set X)) :
    constRetractionMap hA x = ⟨hA.some, hA.some_mem⟩ :=
  rfl

/-- Applying `constRetractionMap hA` yields `⟨hA.some, hA.some_mem⟩`. -/
@[simp, grind =]
theorem constRetractionMap_apply {X : Type*} {A : Set X} (hA : A.Nonempty) (x : (Aᶜ : Set X)) :
    constRetractionMap hA x = ⟨hA.some, hA.some_mem⟩ :=
  rfl

/-- `constRetractionMap hA` is continuous on `Aᶜ`. -/
theorem continuous_constRetractionMap {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : A.Nonempty) : Continuous (constRetractionMap hA) :=
  continuous_const

/-- If `A ⊆ ℝ` is both $F_\sigma$ and $G_\delta$, `g : (Aᶜ : Set ℝ) → A` is continuous, and
`f : A → ℝ` is a Baire-one function (`IsBaireClassOne`), then `f ∘ retractionToSubtype A g` is a
Baire-one function on `ℝ`. -/
theorem isBaireClassOne_comp_retractionToSubtype_real {A : Set ℝ}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {g : (Aᶜ : Set ℝ) → A} (hg : Continuous g) {f : A → ℝ} (hf : IsBaireClassOne f) :
    IsBaireClassOne (f ∘ retractionToSubtype A g) :=
  Descriptive.isBaireOne_iff_isBaireClassOne_real.mp
    (isBaireOne_comp_retractionToSubtype hAFσ hAGδ hg
      (Descriptive.isBaireOne_of_isBaireClassOne hf))

/-- The positive, unity-preserving `ℝ`-linear extension operator
$\varphi^\star \colon \mathscr{B}_1(A, \mathbb{R}) \to \mathscr{B}_1(\mathbb{R}, \mathbb{R})$ for
a nonempty $F_\sigma \cap G_\delta$ subset `A ⊆ ℝ`. -/
noncomputable def phiStarBaireClassOne {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    baireClassOneSubmodule A →ₗ[ℝ] baireClassOneSubmodule ℝ where
  toFun f := ⟨(f : A → ℝ) ∘ retractionToSubtype A (constRetractionMap hA), by
    exact isBaireClassOne_comp_retractionToSubtype_real hAFσ hAGδ
      (continuous_constRetractionMap hA) f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Coercing `phiStarBaireClassOne hA hAFσ hAGδ f` to `ℝ → ℝ` gives precomposition with
`retractionToSubtype A (constRetractionMap hA)`. -/
@[simp]
theorem coe_phiStarBaireClassOne_apply {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : baireClassOneSubmodule A) :
    ((phiStarBaireClassOne hA hAFσ hAGδ f : baireClassOneSubmodule ℝ) : ℝ → ℝ) =
      (f : A → ℝ) ∘ retractionToSubtype A (constRetractionMap hA) :=
  rfl

/-- `phiStarBaireClassOne` extends every `f ∈ baireClassOneSubmodule A` from `A` to `ℝ`. -/
theorem phiStarBaireClassOne_extends {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : baireClassOneSubmodule A) (a : A) :
    (phiStarBaireClassOne hA hAFσ hAGδ f : ℝ → ℝ) a.1 = (f : A → ℝ) a := by
  simp

/-- `phiStarBaireClassOne` is monotone with respect to the pointwise partial order. -/
theorem phiStarBaireClassOne_monotone {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    Monotone (phiStarBaireClassOne hA hAFσ hAGδ) :=
  fun _ _ h x ↦ h (retractionToSubtype A (constRetractionMap hA) x)

/-- `phiStarBaireClassOne` preserves non-negative functions. -/
theorem phiStarBaireClassOne_nonneg {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    {f : baireClassOneSubmodule A} (hf : 0 ≤ f) :
    0 ≤ phiStarBaireClassOne hA hAFσ hAGδ f :=
  fun x ↦ hf (retractionToSubtype A (constRetractionMap hA) x)

/-- `phiStarBaireClassOne` preserves the constant unit function `1`. -/
@[simp]
theorem phiStarBaireClassOne_one {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    phiStarBaireClassOne hA hAFσ hAGδ 1 = 1 :=
  rfl

/-- `phiStarBaireClassOne` preserves pointwise binary suprema. -/
theorem phiStarBaireClassOne_map_sup {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f₁ f₂ : baireClassOneSubmodule A) :
    phiStarBaireClassOne hA hAFσ hAGδ (f₁ ⊔ f₂) =
      phiStarBaireClassOne hA hAFσ hAGδ f₁ ⊔ phiStarBaireClassOne hA hAFσ hAGδ f₂ :=
  rfl

/-- `phiStarBaireClassOne` preserves pointwise binary infima. -/
theorem phiStarBaireClassOne_map_inf {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f₁ f₂ : baireClassOneSubmodule A) :
    phiStarBaireClassOne hA hAFσ hAGδ (f₁ ⊓ f₂) =
      phiStarBaireClassOne hA hAFσ hAGδ f₁ ⊓ phiStarBaireClassOne hA hAFσ hAGδ f₂ :=
  rfl

/-- The linear isometric restriction $\varphi^\star \colon \mathscr{B}_1^b(A, \mathbb{R}) \to
\mathscr{B}_1^b(\mathbb{R}, \mathbb{R})$ on bounded Baire-one functions equipped with the supremum
norm. -/
noncomputable def phiStarBoundedBaireClassOne {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    boundedBaireOneSubmodule A →ₗᵢ[ℝ] boundedBaireOneSubmodule ℝ where
  toLinearMap :=
    { toFun f :=
        ⟨⟨(f.1 : A → ℝ) ∘ retractionToSubtype A (constRetractionMap hA), by
            exact memℓp_infty_comp (lp.memℓp f.1)
              (retractionToSubtype A (constRetractionMap hA))⟩, by
          exact isBaireClassOne_comp_retractionToSubtype_real hAFσ hAGδ
            (continuous_constRetractionMap hA) f.2⟩
      map_add' _ _ := rfl
      map_smul' _ _ := rfl }
  norm_map' f := by
    exact norm_lp_infty_comp_of_surjective
      (surjective_retractionToSubtype A (constRetractionMap hA)) f.1

/-- Coercing `phiStarBoundedBaireClassOne hA hAFσ hAGδ f` to `ℝ → ℝ` gives precomposition with
`retractionToSubtype A (constRetractionMap hA)`. -/
@[simp]
theorem coe_phiStarBoundedBaireClassOne_apply {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : boundedBaireOneSubmodule A) :
    (((phiStarBoundedBaireClassOne hA hAFσ hAGδ f).1 : lp (fun _ : ℝ ↦ ℝ) ∞) : ℝ → ℝ) =
      (f.1 : A → ℝ) ∘ retractionToSubtype A (constRetractionMap hA) :=
  rfl

/-- `phiStarBoundedBaireClassOne` intertwines `boundedBaireOneInclusion` with
`phiStarBaireClassOne`. -/
theorem phiStarBaireClassOne_comp_inclusion {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : boundedBaireOneSubmodule A) :
    phiStarBaireClassOne hA hAFσ hAGδ (boundedBaireOneInclusion A f) =
      boundedBaireOneInclusion ℝ (phiStarBoundedBaireClassOne hA hAFσ hAGδ f) :=
  rfl

/-- For every nonempty subset `A ⊆ ℝ` that is simultaneously $F_\sigma$ and $G_\delta$, there
exists a positive, monotone, unity-preserving `ℝ`-linear extension operator
`T : baireClassOneSubmodule A →ₗ[ℝ] baireClassOneSubmodule ℝ` whose restriction `Tb` to
`boundedBaireOneSubmodule A` is a linear isometry. -/
theorem exists_baireClassOne_linear_extension_real {A : Set ℝ} (hA : A.Nonempty)
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    ∃ (T : baireClassOneSubmodule A →ₗ[ℝ] baireClassOneSubmodule ℝ)
      (Tb : boundedBaireOneSubmodule A →ₗᵢ[ℝ] boundedBaireOneSubmodule ℝ),
      (∀ (f : baireClassOneSubmodule A) (a : A), (T f : ℝ → ℝ) a.1 = (f : A → ℝ) a) ∧
      Monotone T ∧
      (∀ f : baireClassOneSubmodule A, 0 ≤ f → 0 ≤ T f) ∧
      T 1 = 1 ∧
      ∀ f : boundedBaireOneSubmodule A,
        T (boundedBaireOneInclusion A f) = boundedBaireOneInclusion ℝ (Tb f) :=
  ⟨phiStarBaireClassOne hA hAFσ hAGδ, phiStarBoundedBaireClassOne hA hAFσ hAGδ,
    phiStarBaireClassOne_extends hA hAFσ hAGδ, phiStarBaireClassOne_monotone hA hAFσ hAGδ,
    fun _ hf ↦ phiStarBaireClassOne_nonneg hA hAFσ hAGδ hf,
    phiStarBaireClassOne_one hA hAFσ hAGδ, phiStarBaireClassOne_comp_inclusion hA hAFσ hAGδ⟩

/-- Sharpness of `A.Nonempty` for unity preservation: when `A = ∅`, no `ℝ`-linear map
`baireClassOneSubmodule (∅ : Set ℝ) →ₗ[ℝ] baireClassOneSubmodule ℝ` can map `1` to `1`. -/
theorem not_exists_unity_preserving_linear_map_empty_real :
    ¬ ∃ T : baireClassOneSubmodule (∅ : Set ℝ) →ₗ[ℝ] baireClassOneSubmodule ℝ, T 1 = 1 := by
  rintro ⟨T, hT⟩
  have h10 : (1 : baireClassOneSubmodule (∅ : Set ℝ)) = 0 :=
    Subtype.ext (funext fun x ↦ False.elim x.2)
  rw [h10, map_zero] at hT
  have heval := congrFun (congrArg ((↑) : baireClassOneSubmodule ℝ → ℝ → ℝ) hT) 0
  norm_num at heval

end BaireClassOneExtensionReal

/-! ### Unconditional linear isometric extension for the first Borel class -/

section UnconditionalFirstBorelExtension

/-- The unconditional `ℝ`-linear extension operator $T \colon \mathfrak{fcBor}(A, \mathbb{R}) \to
\mathfrak{fcBor}(X, \mathbb{R})$ on any topological space `X` for an $F_\sigma \cap G_\delta$
subset `A ⊆ X`, extending `f` by `f ⟨hA.some, hA.some_mem⟩` outside `A` when `A.Nonempty` and by
`0` when `A = ∅`. -/
noncomputable def pointFirstBorelExtension {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X := by
  classical
  exact if hA : A.Nonempty then
    phiStarFirstBorel hAFσ hAGδ (continuous_constRetractionMap hA)
  else
    0

/-- Definitional unfolding of `pointFirstBorelExtension`. -/
theorem pointFirstBorelExtension_def {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    pointFirstBorelExtension hAFσ hAGδ =
      by classical exact if hA : A.Nonempty then
        phiStarFirstBorel hAFσ hAGδ (continuous_constRetractionMap hA)
      else 0 :=
  rfl

/-- When `A` is nonempty, `pointFirstBorelExtension` agrees with `phiStarFirstBorel` along
`constRetractionMap hA`. -/
theorem pointFirstBorelExtension_of_nonempty {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) (hA : A.Nonempty) :
    pointFirstBorelExtension hAFσ hAGδ =
      phiStarFirstBorel hAFσ hAGδ (continuous_constRetractionMap hA) := by
  classical
  rw [pointFirstBorelExtension_def, dite_eq_left hA]

/-- On `x ∈ A`, `pointFirstBorelExtension hAFσ hAGδ f` evaluates to `f ⟨x, hx⟩`. -/
@[simp]
theorem pointFirstBorelExtension_apply_of_mem {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : firstBorelSubmodule A) {x : X} (hx : x ∈ A) :
    (pointFirstBorelExtension hAFσ hAGδ f : X → ℝ) x = (f : A → ℝ) ⟨x, hx⟩ := by
  rw [pointFirstBorelExtension_of_nonempty hAFσ hAGδ ⟨x, hx⟩]
  simp [hx]

/-- On `x ∉ A` when `hA : A.Nonempty`, `pointFirstBorelExtension hAFσ hAGδ f` evaluates to
`f ⟨hA.some, hA.some_mem⟩`. -/
theorem pointFirstBorelExtension_apply_of_notMem {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) (hA : A.Nonempty)
    (f : firstBorelSubmodule A) {x : X} (hx : x ∉ A) :
    (pointFirstBorelExtension hAFσ hAGδ f : X → ℝ) x = (f : A → ℝ) ⟨hA.some, hA.some_mem⟩ := by
  rw [pointFirstBorelExtension_of_nonempty hAFσ hAGδ hA]
  simp [hx]

/-- `pointFirstBorelExtension` extends every `f ∈ firstBorelSubmodule A` from `A` to `X`. -/
theorem pointFirstBorelExtension_extends {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : firstBorelSubmodule A) (a : A) :
    (pointFirstBorelExtension hAFσ hAGδ f : X → ℝ) a.1 = (f : A → ℝ) a :=
  pointFirstBorelExtension_apply_of_mem hAFσ hAGδ f a.2

/-- The linear isometric restriction $T \colon \mathfrak{fcBor}^b(A, \mathbb{R}) \to
\mathfrak{fcBor}^b(X, \mathbb{R})$ of `pointFirstBorelExtension` on bounded functions of the first
Borel class. -/
noncomputable def pointBoundedFirstBorelExtension {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    boundedFirstBorelSubmodule A →ₗᵢ[ℝ] boundedFirstBorelSubmodule X := by
  classical
  exact if hA : A.Nonempty then
    phiStarBoundedFirstBorel hAFσ hAGδ (continuous_constRetractionMap hA)
  else
    { toLinearMap := 0
      norm_map' := fun f ↦ by
        have _ : IsEmpty A := ⟨fun a ↦ hA ⟨a.1, a.2⟩⟩
        have hf0 : f = 0 := Subtype.ext (lp.eq_zero' f.1)
        simp [hf0] }

/-- Definitional unfolding of `pointBoundedFirstBorelExtension`. -/
theorem pointBoundedFirstBorelExtension_def {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    pointBoundedFirstBorelExtension hAFσ hAGδ =
      by classical exact if hA : A.Nonempty then
        phiStarBoundedFirstBorel hAFσ hAGδ (continuous_constRetractionMap hA)
      else
        { toLinearMap := 0
          norm_map' := fun f ↦ by
            have _ : IsEmpty A := ⟨fun a ↦ hA ⟨a.1, a.2⟩⟩
            have hf0 : f = 0 := Subtype.ext (lp.eq_zero' f.1)
            simp [hf0] } :=
  rfl

/-- When `A` is nonempty, `pointBoundedFirstBorelExtension` agrees with `phiStarBoundedFirstBorel`
along `constRetractionMap hA`. -/
theorem pointBoundedFirstBorelExtension_of_nonempty {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) (hA : A.Nonempty) :
    pointBoundedFirstBorelExtension hAFσ hAGδ =
      phiStarBoundedFirstBorel hAFσ hAGδ (continuous_constRetractionMap hA) := by
  classical
  rw [pointBoundedFirstBorelExtension_def, dite_eq_left hA]

/-- `pointBoundedFirstBorelExtension` intertwines `boundedFirstBorelInclusion` with
`pointFirstBorelExtension`. -/
theorem pointFirstBorelExtension_comp_inclusion {X : Type*} [TopologicalSpace X] {A : Set X}
    (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A)
    (f : boundedFirstBorelSubmodule A) :
    pointFirstBorelExtension hAFσ hAGδ (boundedFirstBorelInclusion A f) =
      boundedFirstBorelInclusion X (pointBoundedFirstBorelExtension hAFσ hAGδ f) := by
  classical
  by_cases hA : A.Nonempty
  · rw [pointFirstBorelExtension_def, pointBoundedFirstBorelExtension_def,
      dite_eq_left hA, dite_eq_left hA]
    rfl
  · rw [pointFirstBorelExtension_def, pointBoundedFirstBorelExtension_def,
      dite_eq_right hA, dite_eq_right hA]
    rfl

/-- On any topological space `X`, for every subset `A ⊆ X` that is simultaneously $F_\sigma$ and
$G_\delta$, there exists an `ℝ`-linear extension operator
`T : firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X` whose restriction `Tb` to
`boundedFirstBorelSubmodule A` is a linear isometry. -/
theorem exists_firstBorel_linear_extension {X : Type*} [TopologicalSpace X]
    {A : Set X} (hAFσ : Descriptive.IsBoldfaceSigma0 2 A) (hAGδ : IsGδ A) :
    ∃ (T : firstBorelSubmodule A →ₗ[ℝ] firstBorelSubmodule X)
      (Tb : boundedFirstBorelSubmodule A →ₗᵢ[ℝ] boundedFirstBorelSubmodule X),
      (∀ (f : firstBorelSubmodule A) (a : A), (T f : X → ℝ) a.1 = (f : A → ℝ) a) ∧
      ∀ f : boundedFirstBorelSubmodule A,
        T (boundedFirstBorelInclusion A f) = boundedFirstBorelInclusion X (Tb f) :=
  ⟨pointFirstBorelExtension hAFσ hAGδ, pointBoundedFirstBorelExtension hAFσ hAGδ,
    pointFirstBorelExtension_extends hAFσ hAGδ,
    pointFirstBorelExtension_comp_inclusion hAFσ hAGδ⟩

end UnconditionalFirstBorelExtension

/-! ### Joint intended-domain non-vacuity on `(0, 1]` -/

section IntendedDomainNonVacuity

/-- The half-open unit interval `Set.Ioc (0 : ℝ) 1` is nonempty. -/
theorem iocUnitInterval_nonempty : (Set.Ioc (0 : ℝ) 1).Nonempty :=
  ⟨1, by norm_num⟩

/-- The half-open unit interval `Set.Ioc (0 : ℝ) 1` is not open in `ℝ`. -/
theorem not_isOpen_iocUnitInterval : ¬ IsOpen (Set.Ioc (0 : ℝ) 1) := by
  intro ho
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ho 1 (by norm_num)
  have hmem : 1 + ε / 2 ∈ ball (1 : ℝ) ε := by
    rw [mem_ball, Real.dist_eq]
    have hsub : 1 + ε / 2 - 1 = ε / 2 := by ring
    rw [hsub, abs_of_pos (half_pos hε)]
    linarith
  have hle : 1 + ε / 2 ≤ 1 := (hball hmem).2
  linarith

/-- The half-open unit interval `Set.Ioc (0 : ℝ) 1` is not closed in `ℝ`. -/
theorem not_isClosed_iocUnitInterval : ¬ IsClosed (Set.Ioc (0 : ℝ) 1) := by
  intro hc
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hmem : ∀ᶠ n : ℕ in atTop, ((n : ℝ) + 1)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 :=
    Eventually.of_forall fun n ↦ ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have h0 : (0 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := hc.mem_of_tendsto htend hmem
  exact lt_irrefl 0 h0.1

/-- The half-open unit interval `Set.Ioc (0 : ℝ) 1` is an $F_\sigma$ subset of `ℝ`. -/
theorem isBoldfaceSigma0_two_iocUnitInterval :
    Descriptive.IsBoldfaceSigma0 2 (Set.Ioc (0 : ℝ) 1) := by
  have heq : Set.Ioc (0 : ℝ) 1 = Set.Ioi 0 ∩ Set.Iic 1 := by
    ext x
    simp [Set.mem_Ioc]
  rw [heq]
  exact isOpen_Ioi.isBoldfaceSigma0_two.inter
    ((Descriptive.isBoldfacePi0_one_iff.mpr isClosed_Iic).isBoldfaceSigma0_succ)

/-- The half-open unit interval `Set.Ioc (0 : ℝ) 1` is a $G_\delta$ subset of `ℝ`. -/
theorem isGδ_iocUnitInterval : IsGδ (Set.Ioc (0 : ℝ) 1) := by
  have heq : Set.Ioc (0 : ℝ) 1 = Set.Ioi 0 ∩ Set.Iic 1 := by
    ext x
    simp [Set.mem_Ioc]
  rw [heq]
  exact isOpen_Ioi.isGδ.inter isClosed_Iic.isGδ

/-- A non-constant continuous map `((Set.Ioc (0 : ℝ) 1)ᶜ : Set ℝ) → Set.Ioc (0 : ℝ) 1` clamping
`z - 1` into `[1 / 4, 3 / 4] ⊆ (0, 1]`. -/
noncomputable def iocComplementRetractionMap
    (z : ((Set.Ioc (0 : ℝ) 1)ᶜ : Set ℝ)) : Set.Ioc (0 : ℝ) 1 :=
  ⟨max (1 / 4) (min (3 / 4) (z.1 - 1)), by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _),
      max_le (by norm_num) ((min_le_left _ _).trans (by norm_num))⟩⟩

/-- Coercing `iocComplementRetractionMap z` to `ℝ` gives `max (1 / 4) (min (3 / 4) (z.1 - 1))`. -/
@[simp, grind =]
theorem coe_iocComplementRetractionMap (z : ((Set.Ioc (0 : ℝ) 1)ᶜ : Set ℝ)) :
    (iocComplementRetractionMap z : ℝ) = max (1 / 4) (min (3 / 4) (z.1 - 1)) :=
  rfl

/-- `iocComplementRetractionMap` is continuous on `(Set.Ioc (0 : ℝ) 1)ᶜ`. -/
theorem continuous_iocComplementRetractionMap : Continuous iocComplementRetractionMap :=
  Continuous.subtype_mk
    (continuous_const.max (continuous_const.min (continuous_subtype_val.sub continuous_const))) _

/-- `iocComplementRetractionMap` is genuinely non-constant. -/
theorem exists_ne_iocComplementRetractionMap :
    ∃ x y : ((Set.Ioc (0 : ℝ) 1)ᶜ : Set ℝ),
      iocComplementRetractionMap x ≠ iocComplementRetractionMap y := by
  refine ⟨⟨0, by norm_num⟩, ⟨2, by norm_num⟩, ?_⟩
  intro heq
  have hval := congrArg Subtype.val heq
  norm_num [coe_iocComplementRetractionMap] at hval

/-- The point-indicator function on `Set.Ioc (0 : ℝ) 1` taking value `1` at `1 / 2` and `0`
elsewhere. -/
noncomputable def iocPointIndicator (a : Set.Ioc (0 : ℝ) 1) : ℝ :=
  Set.indicator {(1 / 2 : ℝ)} 1 a.1

/-- Definitional unfolding of `iocPointIndicator`. -/
theorem iocPointIndicator_def (a : Set.Ioc (0 : ℝ) 1) :
    iocPointIndicator a = Set.indicator {(1 / 2 : ℝ)} 1 a.1 :=
  rfl

/-- `iocPointIndicator` is a Baire-one function on `Set.Ioc (0 : ℝ) 1`. -/
theorem isBaireClassOne_iocPointIndicator : IsBaireClassOne iocPointIndicator := by
  have heq : iocPointIndicator =
      (Set.indicator {(0 : ℝ)} (1 : ℝ → ℝ)) ∘ (fun a : Set.Ioc (0 : ℝ) 1 ↦ a.1 - 1 / 2) := by
    ext a
    by_cases ha : a.1 = 1 / 2
    · have h0 : a.1 - 1 / 2 = 0 := by linarith
      simp only [iocPointIndicator, Function.comp_apply,
        indicator_of_mem (mem_singleton_iff.mpr ha),
        indicator_of_mem (mem_singleton_iff.mpr h0), Pi.one_apply]
    · have h0 : a.1 - 1 / 2 ≠ 0 := sub_ne_zero.mpr ha
      simp only [iocPointIndicator, Function.comp_apply,
        indicator_of_notMem (mem_singleton_iff.not.mpr ha),
        indicator_of_notMem (mem_singleton_iff.not.mpr h0)]
  rw [heq]
  exact isBaireClassOne_indicator_singleton_zero.comp_continuous
    (continuous_subtype_val.sub continuous_const)

/-- `iocPointIndicator` belongs to the first Borel class on `Set.Ioc (0 : ℝ) 1`. -/
theorem isBaireOne_iocPointIndicator : Descriptive.IsBaireOne iocPointIndicator :=
  Descriptive.isBaireOne_of_isBaireClassOne isBaireClassOne_iocPointIndicator

/-- `iocPointIndicator` is discontinuous on `Set.Ioc (0 : ℝ) 1`. -/
theorem not_continuous_iocPointIndicator : ¬ Continuous iocPointIndicator := by
  intro hc
  have hmem (n : ℕ) : 1 / 2 + ((n : ℝ) + 2)⁻¹ ∈ Set.Ioc (0 : ℝ) 1 := by
    refine ⟨by positivity, ?_⟩
    have hle : ((n : ℝ) + 2)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  let seq : ℕ → Set.Ioc (0 : ℝ) 1 := fun n ↦ ⟨1 / 2 + ((n : ℝ) + 2)⁻¹, hmem n⟩
  have htend_val : Tendsto (fun n : ℕ ↦ (seq n : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 2)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv
  have htend : Tendsto seq atTop (𝓝 ⟨1 / 2, by norm_num⟩) :=
    IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr htend_val
  have hlim : Tendsto (iocPointIndicator ∘ seq) atTop
      (𝓝 (iocPointIndicator ⟨1 / 2, by norm_num⟩)) :=
    hc.continuousAt.tendsto.comp htend
  have hzero_fn : iocPointIndicator ∘ seq = fun _ : ℕ ↦ (0 : ℝ) := by
    ext n
    simp only [Function.comp_apply, iocPointIndicator]
    refine indicator_of_notMem (mem_singleton_iff.not.mpr ?_) _
    dsimp only [seq]
    have hpos : (0 : ℝ) < ((n : ℝ) + 2)⁻¹ := by positivity
    linarith
  have hone : iocPointIndicator ⟨1 / 2, by norm_num⟩ = 1 :=
    indicator_of_mem (mem_singleton_iff.mpr rfl) _
  rw [hzero_fn, hone] at hlim
  exact zero_ne_one (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Any ambient function `F : ℝ → ℝ` extending `iocPointIndicator` from `Set.Ioc (0 : ℝ) 1` is
discontinuous. -/
theorem not_continuous_of_extends_iocPointIndicator {F : ℝ → ℝ}
    (hF : ∀ a : Set.Ioc (0 : ℝ) 1, F a.1 = iocPointIndicator a) : ¬ Continuous F := by
  intro hc
  apply not_continuous_iocPointIndicator
  have heq : iocPointIndicator = F ∘ ((↑) : Set.Ioc (0 : ℝ) 1 → ℝ) :=
    funext fun a ↦ (hF a).symm
  rw [heq]
  exact hc.comp continuous_subtype_val

private lemma norm_iocPointIndicator_le_one (a : Set.Ioc (0 : ℝ) 1) :
    ‖iocPointIndicator a‖ ≤ 1 := by
  dsimp only [iocPointIndicator]
  by_cases ha : a.1 = 1 / 2
  · rw [indicator_of_mem (mem_singleton_iff.mpr ha), Pi.one_apply, norm_one]
  · rw [indicator_of_notMem (mem_singleton_iff.not.mpr ha), norm_zero]
    exact zero_le_one

/-- `iocPointIndicator` belongs to `ℓ^∞` on `Set.Ioc (0 : ℝ) 1`. -/
theorem memℓp_infty_iocPointIndicator : Memℓp iocPointIndicator ∞ :=
  memℓp_infty ⟨1, by rintro _ ⟨a, rfl⟩; exact norm_iocPointIndicator_le_one a⟩

/-- Bundled bounded first-Borel-class element on `Set.Ioc (0 : ℝ) 1` corresponding to
`iocPointIndicator`. -/
noncomputable def iocBoundedFirstBorelWitness :
    boundedFirstBorelSubmodule (Set.Ioc (0 : ℝ) 1) :=
  ⟨⟨iocPointIndicator, memℓp_infty_iocPointIndicator⟩, isBaireOne_iocPointIndicator⟩

/-- Bundled bounded Baire-one element on `Set.Ioc (0 : ℝ) 1` corresponding to
`iocPointIndicator`. -/
noncomputable def iocBoundedBaireOneWitness :
    boundedBaireOneSubmodule (Set.Ioc (0 : ℝ) 1) :=
  ⟨⟨iocPointIndicator, memℓp_infty_iocPointIndicator⟩, isBaireClassOne_iocPointIndicator⟩

/-- The supremum norm of `iocBoundedFirstBorelWitness` on `Set.Ioc (0 : ℝ) 1` equals `1`. -/
theorem norm_iocBoundedFirstBorelWitness : ‖iocBoundedFirstBorelWitness‖ = 1 := by
  change ‖(⟨iocPointIndicator, memℓp_infty_iocPointIndicator⟩ :
      lp (fun _ : Set.Ioc (0 : ℝ) 1 ↦ ℝ) ∞)‖ = 1
  refine le_antisymm (lp.norm_le_of_forall_le zero_le_one norm_iocPointIndicator_le_one) ?_
  have hle := lp.norm_apply_le_norm ENNReal.top_ne_zero
    (⟨iocPointIndicator, memℓp_infty_iocPointIndicator⟩ :
      lp (fun _ : Set.Ioc (0 : ℝ) 1 ↦ ℝ) ∞) ⟨1 / 2, by norm_num⟩
  have hone : ‖iocPointIndicator ⟨1 / 2, by norm_num⟩‖ = 1 := by
    change ‖Set.indicator {(1 / 2 : ℝ)} (1 : ℝ → ℝ) (1 / 2)‖ = 1
    rw [indicator_of_mem (mem_singleton_iff.mpr rfl), Pi.one_apply, norm_one]
  exact hone.symm.trans_le hle

/-- The supremum norm of `iocBoundedBaireOneWitness` on `Set.Ioc (0 : ℝ) 1` equals `1`. -/
theorem norm_iocBoundedBaireOneWitness : ‖iocBoundedBaireOneWitness‖ = 1 :=
  norm_iocBoundedFirstBorelWitness

/-- Joint intended-domain non-vacuity witness on `A = Set.Ioc (0 : ℝ) 1`: simultaneously verifies
all domain hypotheses (`Nonempty`, `¬ IsOpen`, `¬ IsClosed`, $F_\sigma$, $G_\delta$), non-constant
continuous complement map `iocComplementRetractionMap`, piecewise-continuous / first-level-Borel /
first-Borel / Baire-one regularity of `algebraicRetraction`, and norm-`1` discontinuous extensions
across all three linear extension operators. -/
theorem intended_domain_nonvacuity_iocUnitInterval :
    (Set.Ioc (0 : ℝ) 1).Nonempty ∧
    ¬ IsOpen (Set.Ioc (0 : ℝ) 1) ∧
    ¬ IsClosed (Set.Ioc (0 : ℝ) 1) ∧
    Descriptive.IsBoldfaceSigma0 2 (Set.Ioc (0 : ℝ) 1) ∧
    IsGδ (Set.Ioc (0 : ℝ) 1) ∧
    Continuous iocComplementRetractionMap ∧
    (∃ x y, iocComplementRetractionMap x ≠ iocComplementRetractionMap y) ∧
    IsPiecewiseContinuous
      (algebraicRetraction (Set.Ioc (0 : ℝ) 1) iocComplementRetractionMap) ∧
    IsFirstLevelBorel
      (algebraicRetraction (Set.Ioc (0 : ℝ) 1) iocComplementRetractionMap) ∧
    Descriptive.IsBaireOne
      (algebraicRetraction (Set.Ioc (0 : ℝ) 1) iocComplementRetractionMap) ∧
    IsBaireClassOne
      (algebraicRetraction (Set.Ioc (0 : ℝ) 1) iocComplementRetractionMap) ∧
    ‖phiStarBoundedFirstBorel isBoldfaceSigma0_two_iocUnitInterval isGδ_iocUnitInterval
      continuous_iocComplementRetractionMap iocBoundedFirstBorelWitness‖ = 1 ∧
    ¬ Continuous ((phiStarFirstBorel isBoldfaceSigma0_two_iocUnitInterval isGδ_iocUnitInterval
      continuous_iocComplementRetractionMap
        (boundedFirstBorelInclusion _ iocBoundedFirstBorelWitness) :
          firstBorelSubmodule ℝ) : ℝ → ℝ) ∧
    ‖phiStarBoundedBaireClassOne iocUnitInterval_nonempty isBoldfaceSigma0_two_iocUnitInterval
      isGδ_iocUnitInterval iocBoundedBaireOneWitness‖ = 1 ∧
    ¬ Continuous ((phiStarBaireClassOne iocUnitInterval_nonempty
      isBoldfaceSigma0_two_iocUnitInterval isGδ_iocUnitInterval
        (boundedBaireOneInclusion _ iocBoundedBaireOneWitness) :
          baireClassOneSubmodule ℝ) : ℝ → ℝ) ∧
    ‖pointBoundedFirstBorelExtension isBoldfaceSigma0_two_iocUnitInterval isGδ_iocUnitInterval
      iocBoundedFirstBorelWitness‖ = 1 ∧
    ¬ Continuous ((pointFirstBorelExtension isBoldfaceSigma0_two_iocUnitInterval
      isGδ_iocUnitInterval (boundedFirstBorelInclusion _ iocBoundedFirstBorelWitness) :
        firstBorelSubmodule ℝ) : ℝ → ℝ) := by
  refine ⟨iocUnitInterval_nonempty, not_isOpen_iocUnitInterval, not_isClosed_iocUnitInterval,
    isBoldfaceSigma0_two_iocUnitInterval, isGδ_iocUnitInterval,
    continuous_iocComplementRetractionMap, exists_ne_iocComplementRetractionMap,
    isPiecewiseContinuous_algebraicRetraction isBoldfaceSigma0_two_iocUnitInterval
      isGδ_iocUnitInterval continuous_iocComplementRetractionMap,
    isFirstLevelBorel_algebraicRetraction isBoldfaceSigma0_two_iocUnitInterval
      isGδ_iocUnitInterval continuous_iocComplementRetractionMap,
    isBaireOne_algebraicRetraction isBoldfaceSigma0_two_iocUnitInterval
      isGδ_iocUnitInterval continuous_iocComplementRetractionMap,
    isBaireClassOne_algebraicRetraction_real isBoldfaceSigma0_two_iocUnitInterval
      isGδ_iocUnitInterval continuous_iocComplementRetractionMap, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [LinearIsometry.norm_map, norm_iocBoundedFirstBorelWitness]
  · exact not_continuous_of_extends_iocPointIndicator
      (phiStarFirstBorel_extends isBoldfaceSigma0_two_iocUnitInterval isGδ_iocUnitInterval
        continuous_iocComplementRetractionMap _)
  · rw [LinearIsometry.norm_map, norm_iocBoundedBaireOneWitness]
  · exact not_continuous_of_extends_iocPointIndicator
      (phiStarBaireClassOne_extends iocUnitInterval_nonempty isBoldfaceSigma0_two_iocUnitInterval
        isGδ_iocUnitInterval _)
  · rw [LinearIsometry.norm_map, norm_iocBoundedFirstBorelWitness]
  · exact not_continuous_of_extends_iocPointIndicator
      (pointFirstBorelExtension_extends isBoldfaceSigma0_two_iocUnitInterval isGδ_iocUnitInterval _)

end IntendedDomainNonVacuity

end Papers.arxiv_2312_03765
