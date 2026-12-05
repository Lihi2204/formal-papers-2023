module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasiliki Bitsouni, Nikolaos Gialelis,
   Vasilis Tsilidis, "A novel comparison framework for epidemiological strategies applied to
   age-based restrictions versus horizontal lockdowns", arXiv:2312.01517,
   https://arxiv.org/abs/2312.01517. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2312_01517.Strategy

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# Comparison of Epidemiological Strategies, Gradations, and Coverage

Formalization of the strategy comparison framework (Section 2.2) of Bitsouni, Gialelis, and
Tsilidis, *A novel comparison framework for epidemiological strategies applied to age-based
restrictions versus horizontal lockdowns* (`arXiv:2312.01517`), proved under standard Lean axioms.

## Main declarations

- Section 2.2.1 (`\label{r0coin}`, lines 474–493): `OtherParamMap`, `ReproductionMeasure`,
  `IsPosReproductionMeasure`, `isPosReproductionMeasure_iff`,
  `IsPosReproductionMeasure.pos_of_isStrategy`.
- Section 2.2.2 (`\label{grgrstr}`, lines 495–523): `\label{grdef1}` (`IsGradable`,
  `isGradable_iff`, `isGradable_subset`, `isGradable_empty`, `isGradable_singleton`,
  `existsUnique_perm_strictMono_of_isGradable`), `\label{grdef2}` (`IsGradation`,
  `isGradation_iff`, `isGradation_of_strictMono_mem`, `exists_gradation_of_finset`,
  `IsGradedStrategy`, `isGradedStrategy_iff`, `IsGradedStrategy.existsUnique_grade_witness`).
- Section 2.2.3 (`\label{epcov}`, lines 525–689): `AchievesGrade`, `MatchesGrade`, `ExceedsGrade`,
  `rowPassCount`, `colPassCount`, `totalPassCount`, `epidemiologicalCoverage`, `socialCoverage`,
  `totalCoverage`, `comparisonTable`, `exactComparisonTable`, `literalComparisonTable`,
  double-counting identities, coverage bounds, extremal characterizations, monotonicity theorems,
  and preconnected-image equivalence (`achievesGrade_iff_matchesGrade_of_isPreconnected`,
  `comparisonTable_eq_exactComparisonTable`).

## Formalization Notes

- In Section 2.2.3 Step 3 (`IDM_BGT_Age_based_restrictions.tex`, line 563), the cell rule writes
  "greater than or equal to `G_j`" (`ExceedsGrade` / `literalComparisonTable`). Since smaller `R₀`
  represents stronger epidemic control, the literal `≥` rule reverses grade monotonicity
  (`literalComparisonTable_antitone_grade`, `socialCoverage_literalComparisonTable_antitone`) and
  awards total coverage `1` whenever every substrategy contains a baseline exceeding the grades
  (`literalComparisonTable_all_true_of_ge`,
  `exists_gradedStrategy_literalCoverage_one_achievesCoverage_zero`). The repaired criterion is
  `AchievesGrade` (`R₀ y δ ≤ G j`), which coincides with `MatchesGrade` (`R₀ y δ = G j`) on
  preconnected `R₀`-images attaining values at least `G j`.
-/

public section

noncomputable section

open Set
open scoped BigOperators

namespace Papers.arxiv_2312_01517

/-! ### 1. Basic Reproductive Number Functional -/

/-- Space `F(X; ℝ^{n₃})` of auxiliary epidemiological parameter maps `δ` on `X ⊆ ℝ^m`. -/
abbrev OtherParamMap {m : ℕ} (X : Set (Fin m → ℝ)) (n₃ : ℕ) :=
  ↥X → Fin n₃ → ℝ

/-- Functional assigning a real-valued basic reproductive number `R₀ y δ`. -/
abbrev ReproductionMeasure {m : ℕ} (X : Set (Fin m → ℝ)) (n₁ n₂ n₃ : ℕ) :=
  RateMap X n₁ n₂ → OtherParamMap X n₃ → ℝ

section ReproductionMeasure

variable {m n₁ n₂ n₃ k : ℕ} {X : Set (Fin m → ℝ)}

/-- `R₀` is positive on parameter ranges `P` and `P_other` if `0 < R₀ y δ` on `P × P_other`. -/
def IsPosReproductionMeasure (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)))
    (P_other : Set (Fin n₃ → ℝ)) (R₀ : ReproductionMeasure X n₁ n₂ n₃) : Prop :=
  ∀ y δ, (∀ x, y x ∈ P) → (∀ x, δ x ∈ P_other) → 0 < R₀ y δ

/-- Characterization of `IsPosReproductionMeasure`. -/
theorem isPosReproductionMeasure_iff (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ)))
    (P_other : Set (Fin n₃ → ℝ)) (R₀ : ReproductionMeasure X n₁ n₂ n₃) :
    IsPosReproductionMeasure P P_other R₀ ↔
      ∀ y δ, (∀ x, y x ∈ P) → (∀ x, δ x ∈ P_other) → 0 < R₀ y δ :=
  Iff.rfl

/-- A positive reproduction measure is strictly positive on members of a strategy in `P`. -/
theorem IsPosReproductionMeasure.pos_of_isStrategy {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))}
    {P_other : Set (Fin n₃ → ℝ)} {R₀ : ReproductionMeasure X n₁ n₂ n₃} {z₀ y : RateMap X n₁ n₂}
    {S : Set (RateMap X n₁ n₂)} {δ : OtherParamMap X n₃}
    (hpos : IsPosReproductionMeasure P P_other R₀) (hS : IsStrategy P z₀ S)
    (hy : y ∈ S) (hδ : ∀ x, δ x ∈ P_other) : 0 < R₀ y δ :=
  hpos y δ (((isStrategy_iff P z₀ S).mp hS).1 y hy) hδ

/-! ### 2. Gradable and Graded Strategies -/

/-- A strategy `S` is gradable iff `y ↦ R₀ y δ` is injective on `S` for every `δ` in `P_other`. -/
def IsGradable (R₀ : ReproductionMeasure X n₁ n₂ n₃) (P_other : Set (Fin n₃ → ℝ))
    (S : Set (RateMap X n₁ n₂)) : Prop :=
  ∀ δ, (∀ x, δ x ∈ P_other) → Set.InjOn (fun y ↦ R₀ y δ) S

/-- Characterization of `IsGradable`. -/
theorem isGradable_iff (R₀ : ReproductionMeasure X n₁ n₂ n₃) (P_other : Set (Fin n₃ → ℝ))
    (S : Set (RateMap X n₁ n₂)) :
    IsGradable R₀ P_other S ↔ ∀ δ, (∀ x, δ x ∈ P_other) → Set.InjOn (fun y ↦ R₀ y δ) S :=
  Iff.rfl

/-- Every substrategy of a gradable strategy is gradable. -/
theorem isGradable_subset {R₀ : ReproductionMeasure X n₁ n₂ n₃} {P_other : Set (Fin n₃ → ℝ)}
    {S₀ S : Set (RateMap X n₁ n₂)} (hS : IsGradable R₀ P_other S) (hsub : S₀ ⊆ S) :
    IsGradable R₀ P_other S₀ :=
  fun δ hδ ↦ (hS δ hδ).mono hsub

/-- The empty strategy is vacuously gradable. -/
theorem isGradable_empty (R₀ : ReproductionMeasure X n₁ n₂ n₃) (P_other : Set (Fin n₃ → ℝ)) :
    IsGradable R₀ P_other ∅ :=
  fun _ _ ↦ Set.injOn_empty _

/-- Every singleton strategy is gradable. -/
theorem isGradable_singleton (R₀ : ReproductionMeasure X n₁ n₂ n₃) (P_other : Set (Fin n₃ → ℝ))
    (y : RateMap X n₁ n₂) : IsGradable R₀ P_other {y} :=
  fun _ _ ↦ Set.injOn_singleton _ _

/-- Any finite pairwise-distinct family in a gradable strategy admits a unique permutation
ordering `i ↦ R₀ (y (σ i)) δ` strictly increasingly. -/
theorem existsUnique_perm_strictMono_of_isGradable {R₀ : ReproductionMeasure X n₁ n₂ n₃}
    {P_other : Set (Fin n₃ → ℝ)} {S : Set (RateMap X n₁ n₂)} {δ : OtherParamMap X n₃}
    (hgrad : IsGradable R₀ P_other S) (hδ : ∀ x, δ x ∈ P_other)
    (y : Fin k → RateMap X n₁ n₂) (hy_inj : Function.Injective y) (hy_mem : ∀ i, y i ∈ S) :
    ∃! σ : Equiv.Perm (Fin k), StrictMono (fun i ↦ R₀ (y (σ i)) δ) := by
  let f : Fin k → ℝ := fun i ↦ R₀ (y i) δ
  have hf_inj : Function.Injective f := fun i j hij ↦
    hy_inj (hgrad δ hδ (hy_mem i) (hy_mem j) hij)
  refine ⟨Tuple.sort f, ?_, fun τ hτ ↦ ?_⟩
  · exact (Tuple.monotone_sort f).strictMono_of_injective (hf_inj.comp (Tuple.sort f).injective)
  · exact Equiv.ext fun i ↦
      hf_inj (congrFun (Tuple.unique_monotone hτ.monotone (Tuple.monotone_sort f)) i)

/-- A finite tuple `G : Fin k → ℝ` is a gradation of `S` at `(R₀, δ)` iff `G` is strictly
increasing and equals `i ↦ R₀ (y i) δ` for a pairwise-distinct family `y` in `S`. -/
def IsGradation (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S : Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) : Prop :=
  StrictMono G ∧
    ∃ y : Fin k → RateMap X n₁ n₂,
      Function.Injective y ∧ (∀ i, y i ∈ S) ∧ ∀ i, G i = R₀ (y i) δ

/-- Characterization of `IsGradation`. -/
theorem isGradation_iff (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S : Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) :
    IsGradation R₀ δ S G ↔
      StrictMono G ∧
        ∃ y : Fin k → RateMap X n₁ n₂,
          Function.Injective y ∧ (∀ i, y i ∈ S) ∧ ∀ i, G i = R₀ (y i) δ :=
  Iff.rfl

section GradationProps

variable {R₀ : ReproductionMeasure X n₁ n₂ n₃} {δ : OtherParamMap X n₃}
  {S : Set (RateMap X n₁ n₂)} {G : Fin k → ℝ}

/-- Every gradation is strictly increasing. -/
theorem IsGradation.strictMono (hG : IsGradation R₀ δ S G) : StrictMono G := hG.1

/-- Every gradation is injective. -/
theorem IsGradation.injective (hG : IsGradation R₀ δ S G) : Function.Injective G :=
  hG.strictMono.injective

/-- Every grade of a gradation belongs to the `R₀`-image of `S`. -/
theorem IsGradation.mem_image (hG : IsGradation R₀ δ S G) (i : Fin k) :
    G i ∈ (fun y ↦ R₀ y δ) '' S :=
  let ⟨y, _, hy_mem, hy_eq⟩ := hG.2
  ⟨y i, hy_mem i, (hy_eq i).symm⟩

/-- Every grade of a gradation of a strategy in `P` is positive under a positive `R₀`. -/
theorem IsGradation.pos {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))} {P_other : Set (Fin n₃ → ℝ)}
    {z₀ : RateMap X n₁ n₂} (hpos : IsPosReproductionMeasure P P_other R₀)
    (hS : IsStrategy P z₀ S) (hδ : ∀ x, δ x ∈ P_other) (hG : IsGradation R₀ δ S G) (i : Fin k) :
    0 < G i := by
  rcases hG.mem_image i with ⟨y, hyS, hy_eq⟩
  rw [← hy_eq]
  exact hpos.pos_of_isStrategy hS hyS hδ

end GradationProps

/-- If `i ↦ R₀ (y i) δ` is strictly increasing for `y` in `S`, then `y` is automatically injective
and `fun i ↦ R₀ (y i) δ` is a gradation of `S`. -/
theorem isGradation_of_strictMono_mem {R₀ : ReproductionMeasure X n₁ n₂ n₃}
    {δ : OtherParamMap X n₃} {S : Set (RateMap X n₁ n₂)} {y : Fin k → RateMap X n₁ n₂}
    (hmono : StrictMono (fun i ↦ R₀ (y i) δ)) (hy_mem : ∀ i, y i ∈ S) :
    IsGradation R₀ δ S (fun i ↦ R₀ (y i) δ) :=
  ⟨hmono, y, fun _ _ hij ↦ hmono.injective (congrArg (fun z ↦ R₀ z δ) hij), hy_mem, fun _ ↦ rfl⟩

/-- Any finite subset `F` of a gradable strategy `S` admits a gradation `G : Fin F.card → ℝ` whose
range equals `(fun y ↦ R₀ y δ) '' F`. -/
theorem exists_gradation_of_finset {R₀ : ReproductionMeasure X n₁ n₂ n₃}
    {P_other : Set (Fin n₃ → ℝ)} {S : Set (RateMap X n₁ n₂)} {δ : OtherParamMap X n₃}
    (hgrad : IsGradable R₀ P_other S) (hδ : ∀ x, δ x ∈ P_other)
    (F : Finset (RateMap X n₁ n₂)) (hF : (F : Set (RateMap X n₁ n₂)) ⊆ S) :
    ∃ G : Fin F.card → ℝ,
      IsGradation R₀ δ S G ∧ Set.range G = (fun y ↦ R₀ y δ) '' (F : Set (RateMap X n₁ n₂)) := by
  let e : Fin F.card ≃ F := F.equivFin.symm
  let y : Fin F.card → RateMap X n₁ n₂ := fun i ↦ (e i).1
  have hy_inj : Function.Injective y := Subtype.val_injective.comp e.injective
  have hy_mem : ∀ i, y i ∈ S := fun i ↦ hF (e i).2
  rcases existsUnique_perm_strictMono_of_isGradable hgrad hδ y hy_inj hy_mem with ⟨σ, hσ, _⟩
  refine ⟨fun i ↦ R₀ (y (σ i)) δ, isGradation_of_strictMono_mem hσ fun i ↦ hy_mem (σ i), ?_⟩
  ext r
  simp only [Set.mem_range, Set.mem_image, Finset.mem_coe]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨y (σ i), (e (σ i)).2, hi⟩, fun ⟨z, hzF, hz⟩ ↦ ?_⟩
  exact ⟨σ.symm (e.symm ⟨z, hzF⟩), by simpa [y] using hz⟩

/-- A graded strategy bundles a componentwise nonzero reference `z₀`, a gradable strategy `S` in
`P`, an admissible auxiliary map `δ`, and a gradation `G` of `S`. -/
def IsGradedStrategy (R₀ : ReproductionMeasure X n₁ n₂ n₃)
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (P_other : Set (Fin n₃ → ℝ))
    (z₀ : RateMap X n₁ n₂) (S : Set (RateMap X n₁ n₂)) (δ : OtherParamMap X n₃)
    (G : Fin k → ℝ) : Prop :=
  ComponentwiseNonzero z₀ ∧ IsStrategy P z₀ S ∧ IsGradable R₀ P_other S ∧
    (∀ x, δ x ∈ P_other) ∧ IsGradation R₀ δ S G

/-- Characterization of `IsGradedStrategy`. -/
theorem isGradedStrategy_iff (R₀ : ReproductionMeasure X n₁ n₂ n₃)
    (P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))) (P_other : Set (Fin n₃ → ℝ))
    (z₀ : RateMap X n₁ n₂) (S : Set (RateMap X n₁ n₂)) (δ : OtherParamMap X n₃)
    (G : Fin k → ℝ) :
    IsGradedStrategy R₀ P P_other z₀ S δ G ↔
      ComponentwiseNonzero z₀ ∧ IsStrategy P z₀ S ∧ IsGradable R₀ P_other S ∧
        (∀ x, δ x ∈ P_other) ∧ IsGradation R₀ δ S G :=
  Iff.rfl

section GradedStrategyProps

variable {R₀ : ReproductionMeasure X n₁ n₂ n₃} {P : Set ((Fin n₁ → ℝ) × (Fin n₂ → ℝ))}
  {P_other : Set (Fin n₃ → ℝ)} {z₀ : RateMap X n₁ n₂} {S : Set (RateMap X n₁ n₂)}
  {δ : OtherParamMap X n₃} {G : Fin k → ℝ}

/-- The gradation of a graded strategy is strictly increasing. -/
theorem IsGradedStrategy.strictMono (h : IsGradedStrategy R₀ P P_other z₀ S δ G) : StrictMono G :=
  h.2.2.2.2.strictMono

/-- Each grade `G i` of a graded strategy comes from a unique parameter map `y ∈ S`. -/
theorem IsGradedStrategy.existsUnique_grade_witness (h : IsGradedStrategy R₀ P P_other z₀ S δ G)
    (i : Fin k) : ∃! y, y ∈ S ∧ R₀ y δ = G i := by
  rcases h.2.2.2.2.mem_image i with ⟨y, hyS, hy_eq⟩
  exact ⟨y, ⟨hyS, hy_eq⟩, fun y' ⟨hy'S, hy'_eq⟩ ↦
    h.2.2.1 δ h.2.2.2.1 hy'S hyS (hy'_eq.trans hy_eq.symm)⟩

/-- Every grade of a graded strategy is strictly positive under a positive `R₀`. -/
theorem IsGradedStrategy.pos_grade (hpos : IsPosReproductionMeasure P P_other R₀)
    (h : IsGradedStrategy R₀ P P_other z₀ S δ G) (i : Fin k) : 0 < G i :=
  h.2.2.2.2.pos hpos h.2.1 h.2.2.2.1 i

end GradedStrategyProps

/-! ### 3. Cell Predicates -/

/-- Repaired epidemiological achievability: `S_sub` achieves `g` when `∃ y ∈ S_sub, R₀ y δ ≤ g`. -/
def AchievesGrade (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S_sub : Set (RateMap X n₁ n₂)) (g : ℝ) : Prop :=
  ∃ y ∈ S_sub, R₀ y δ ≤ g

/-- Characterization of `AchievesGrade`. -/
theorem achievesGrade_iff (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S_sub : Set (RateMap X n₁ n₂)) (g : ℝ) :
    AchievesGrade R₀ δ S_sub g ↔ ∃ y ∈ S_sub, R₀ y δ ≤ g := Iff.rfl

/-- Exact grade matching: `S_sub` matches grade `g` when `∃ y ∈ S_sub, R₀ y δ = g`. -/
def MatchesGrade (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S_sub : Set (RateMap X n₁ n₂)) (g : ℝ) : Prop :=
  ∃ y ∈ S_sub, R₀ y δ = g

/-- Characterization of `MatchesGrade`. -/
theorem matchesGrade_iff (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S_sub : Set (RateMap X n₁ n₂)) (g : ℝ) :
    MatchesGrade R₀ δ S_sub g ↔ ∃ y ∈ S_sub, R₀ y δ = g := Iff.rfl

/-- Literal greater-than-or-equal predicate: `∃ y ∈ S_sub, g ≤ R₀ y δ`. -/
def ExceedsGrade (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S_sub : Set (RateMap X n₁ n₂)) (g : ℝ) : Prop :=
  ∃ y ∈ S_sub, g ≤ R₀ y δ

/-- Characterization of `ExceedsGrade`. -/
theorem exceedsGrade_iff (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S_sub : Set (RateMap X n₁ n₂)) (g : ℝ) :
    ExceedsGrade R₀ δ S_sub g ↔ ∃ y ∈ S_sub, g ≤ R₀ y δ := Iff.rfl

section CellPredicateProps

variable {R₀ : ReproductionMeasure X n₁ n₂ n₃} {δ : OtherParamMap X n₃}
  {S_sub S_sub' : Set (RateMap X n₁ n₂)} {g g₁ g₂ : ℝ}

/-- Exact matching implies achievability. -/
theorem MatchesGrade.achievesGrade (h : MatchesGrade R₀ δ S_sub g) : AchievesGrade R₀ δ S_sub g :=
  let ⟨y, hy, heq⟩ := h; ⟨y, hy, le_of_eq heq⟩

/-- `AchievesGrade` is monotone in the grade threshold. -/
theorem AchievesGrade.mono_grade (h : AchievesGrade R₀ δ S_sub g₁) (hle : g₁ ≤ g₂) :
    AchievesGrade R₀ δ S_sub g₂ :=
  let ⟨y, hy, hle'⟩ := h; ⟨y, hy, hle'.trans hle⟩

/-- `AchievesGrade` is monotone under enlargement of the substrategy. -/
theorem AchievesGrade.mono_subset (h : AchievesGrade R₀ δ S_sub g) (hsub : S_sub ⊆ S_sub') :
    AchievesGrade R₀ δ S_sub' g :=
  let ⟨y, hy, hle⟩ := h; ⟨y, hsub hy, hle⟩

/-- `AchievesGrade` is monotone under pointwise domination of `R₀`-values. -/
theorem achievesGrade_mono_pointwise (hdom : ∀ y ∈ S_sub, ∃ y' ∈ S_sub', R₀ y' δ ≤ R₀ y δ)
    (h : AchievesGrade R₀ δ S_sub g) : AchievesGrade R₀ δ S_sub' g := by
  rcases h with ⟨y, hy, hle⟩
  rcases hdom y hy with ⟨y', hy', hle'⟩
  exact ⟨y', hy', hle'.trans hle⟩

/-- `ExceedsGrade` is antitone in the grade threshold. -/
theorem ExceedsGrade.anti_grade (h : ExceedsGrade R₀ δ S_sub g₂) (hle : g₁ ≤ g₂) :
    ExceedsGrade R₀ δ S_sub g₁ :=
  let ⟨y, hy, hle'⟩ := h; ⟨y, hy, hle.trans hle'⟩

end CellPredicateProps

end ReproductionMeasure

/-! ### 4. Abstract Coverage Tables, Double-Counting Identities, and Bounds -/

section AbstractTable

variable {ℓ k : ℕ}

/-- Number of passing cells in row `i` of an `ℓ × k` comparison table `T`. -/
def rowPassCount (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) : ℕ :=
  let _ := Classical.decPred (fun j ↦ T i j)
  (Finset.univ.filter (fun j ↦ T i j)).card

/-- Characterization of `rowPassCount` for any `DecidablePred` instance on row `i`. -/
theorem rowPassCount_def (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) [DecidablePred (T i)] :
    rowPassCount T i = (Finset.univ.filter (fun j ↦ T i j)).card := by
  change (@Finset.filter _ (fun j ↦ T i j) (Classical.decPred _) Finset.univ).card = _
  congr 1; ext j; simp

/-- Each row pass count is at most `k`. -/
theorem rowPassCount_le (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) : rowPassCount T i ≤ k := by
  classical
  simpa [rowPassCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin k)) (fun j ↦ T i j)

/-- Monotonicity of `rowPassCount` under row-wise implication. -/
theorem rowPassCount_mono {T₁ T₂ : Fin ℓ → Fin k → Prop} {i : Fin ℓ} (h : ∀ j, T₁ i j → T₂ i j) :
    rowPassCount T₁ i ≤ rowPassCount T₂ i := by
  classical
  rw [rowPassCount_def, rowPassCount_def]
  exact Finset.card_le_card fun j hj ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h j (Finset.mem_filter.mp hj).2⟩

/-- Congruence of `rowPassCount` under row-wise logical equivalence. -/
theorem rowPassCount_congr {T₁ T₂ : Fin ℓ → Fin k → Prop} {i : Fin ℓ} (h : ∀ j, T₁ i j ↔ T₂ i j) :
    rowPassCount T₁ i = rowPassCount T₂ i :=
  le_antisymm (rowPassCount_mono fun j ↦ (h j).mp) (rowPassCount_mono fun j ↦ (h j).mpr)

/-- Number of passing cells in column `j` of an `ℓ × k` comparison table `T`. -/
def colPassCount (T : Fin ℓ → Fin k → Prop) (j : Fin k) : ℕ :=
  let _ := Classical.decPred (fun i ↦ T i j)
  (Finset.univ.filter (fun i ↦ T i j)).card

/-- Characterization of `colPassCount` for any `DecidablePred` instance on column `j`. -/
theorem colPassCount_def (T : Fin ℓ → Fin k → Prop) (j : Fin k) [DecidablePred (fun i ↦ T i j)] :
    colPassCount T j = (Finset.univ.filter (fun i ↦ T i j)).card := by
  change (@Finset.filter _ (fun i ↦ T i j) (Classical.decPred _) Finset.univ).card = _
  congr 1; ext i; simp

/-- Each column pass count is at most `ℓ`. -/
theorem colPassCount_le (T : Fin ℓ → Fin k → Prop) (j : Fin k) : colPassCount T j ≤ ℓ := by
  classical
  simpa [colPassCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin ℓ)) (fun i ↦ T i j)

/-- Monotonicity of `colPassCount` under column-wise implication. -/
theorem colPassCount_mono {T₁ T₂ : Fin ℓ → Fin k → Prop} {j : Fin k} (h : ∀ i, T₁ i j → T₂ i j) :
    colPassCount T₁ j ≤ colPassCount T₂ j := by
  classical
  rw [colPassCount_def, colPassCount_def]
  exact Finset.card_le_card fun i hi ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h i (Finset.mem_filter.mp hi).2⟩

/-- Congruence of `colPassCount` under column-wise logical equivalence. -/
theorem colPassCount_congr {T₁ T₂ : Fin ℓ → Fin k → Prop} {j : Fin k} (h : ∀ i, T₁ i j ↔ T₂ i j) :
    colPassCount T₁ j = colPassCount T₂ j :=
  le_antisymm (colPassCount_mono fun i ↦ (h i).mp) (colPassCount_mono fun i ↦ (h i).mpr)

/-- Total number of passing cells in an `ℓ × k` comparison table `T`. -/
def totalPassCount (T : Fin ℓ → Fin k → Prop) : ℕ :=
  let _ := Classical.decPred (fun p : Fin ℓ × Fin k ↦ T p.1 p.2)
  (Finset.univ.filter (fun p : Fin ℓ × Fin k ↦ T p.1 p.2)).card

/-- Characterization of `totalPassCount` for any `DecidablePred` instance on `Fin ℓ × Fin k`. -/
theorem totalPassCount_def (T : Fin ℓ → Fin k → Prop)
    [DecidablePred (fun p : Fin ℓ × Fin k ↦ T p.1 p.2)] :
    totalPassCount T = (Finset.univ.filter (fun p : Fin ℓ × Fin k ↦ T p.1 p.2)).card := by
  change (@Finset.filter _ (fun p : Fin ℓ × Fin k ↦ T p.1 p.2) (Classical.decPred _)
    Finset.univ).card = _
  congr 1; ext p; simp

/-- Total pass count is at most `ℓ * k`. -/
theorem totalPassCount_le (T : Fin ℓ → Fin k → Prop) : totalPassCount T ≤ ℓ * k := by
  classical
  simpa [totalPassCount_def] using
    Finset.card_filter_le (Finset.univ : Finset (Fin ℓ × Fin k)) (fun p ↦ T p.1 p.2)

/-- Monotonicity of `totalPassCount` under cell-wise implication. -/
theorem totalPassCount_mono {T₁ T₂ : Fin ℓ → Fin k → Prop} (h : ∀ i j, T₁ i j → T₂ i j) :
    totalPassCount T₁ ≤ totalPassCount T₂ := by
  classical
  rw [totalPassCount_def, totalPassCount_def]
  exact Finset.card_le_card fun p hp ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, h p.1 p.2 (Finset.mem_filter.mp hp).2⟩

/-- Congruence of `totalPassCount` under cell-wise logical equivalence. -/
theorem totalPassCount_congr {T₁ T₂ : Fin ℓ → Fin k → Prop} (h : ∀ i j, T₁ i j ↔ T₂ i j) :
    totalPassCount T₁ = totalPassCount T₂ :=
  le_antisymm (totalPassCount_mono fun i j ↦ (h i j).mp) (totalPassCount_mono fun i j ↦ (h i j).mpr)

/-- Epidemiological coverage of row `i`: fraction of passing cells in row `i`. -/
def epidemiologicalCoverage (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) : ℝ :=
  (rowPassCount T i : ℝ) / k

/-- Explicit formula for `epidemiologicalCoverage`. -/
theorem epidemiologicalCoverage_def (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) :
    epidemiologicalCoverage T i = (rowPassCount T i : ℝ) / k := by rfl

/-- Congruence of `epidemiologicalCoverage` under row-wise logical equivalence. -/
theorem epidemiologicalCoverage_congr {T₁ T₂ : Fin ℓ → Fin k → Prop} {i : Fin ℓ}
    (h : ∀ j, T₁ i j ↔ T₂ i j) : epidemiologicalCoverage T₁ i = epidemiologicalCoverage T₂ i := by
  rw [epidemiologicalCoverage_def, epidemiologicalCoverage_def, rowPassCount_congr h]

/-- Social coverage of column `j`: fraction of passing cells in column `j`. -/
def socialCoverage (T : Fin ℓ → Fin k → Prop) (j : Fin k) : ℝ :=
  (colPassCount T j : ℝ) / ℓ

/-- Explicit formula for `socialCoverage`. -/
theorem socialCoverage_def (T : Fin ℓ → Fin k → Prop) (j : Fin k) :
    socialCoverage T j = (colPassCount T j : ℝ) / ℓ := by rfl

/-- Congruence of `socialCoverage` under column-wise logical equivalence. -/
theorem socialCoverage_congr {T₁ T₂ : Fin ℓ → Fin k → Prop} {j : Fin k}
    (h : ∀ i, T₁ i j ↔ T₂ i j) : socialCoverage T₁ j = socialCoverage T₂ j := by
  rw [socialCoverage_def, socialCoverage_def, colPassCount_congr h]

/-- Total coverage of an `ℓ × k` comparison table `T`: fraction of passing cells overall. -/
def totalCoverage (T : Fin ℓ → Fin k → Prop) : ℝ :=
  (totalPassCount T : ℝ) / ((ℓ : ℝ) * k)

/-- Explicit formula for `totalCoverage`. -/
theorem totalCoverage_def (T : Fin ℓ → Fin k → Prop) :
    totalCoverage T = (totalPassCount T : ℝ) / ((ℓ : ℝ) * k) := by rfl

/-- Congruence of `totalCoverage` under cell-wise logical equivalence. -/
theorem totalCoverage_congr {T₁ T₂ : Fin ℓ → Fin k → Prop} (h : ∀ i j, T₁ i j ↔ T₂ i j) :
    totalCoverage T₁ = totalCoverage T₂ := by
  rw [totalCoverage_def, totalCoverage_def, totalPassCount_congr h]

/-- Double counting by rows: total pass count equals the sum of row pass counts. -/
theorem totalPassCount_eq_sum_rowPassCount (T : Fin ℓ → Fin k → Prop) :
    totalPassCount T = ∑ i : Fin ℓ, rowPassCount T i := by
  classical
  rw [totalPassCount_def, Finset.card_filter, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [rowPassCount_def, Finset.card_filter]

/-- Double counting by columns: total pass count equals the sum of column pass counts. -/
theorem totalPassCount_eq_sum_colPassCount (T : Fin ℓ → Fin k → Prop) :
    totalPassCount T = ∑ j : Fin k, colPassCount T j := by
  classical
  rw [totalPassCount_def, Finset.card_filter, Fintype.sum_prod_type_right]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [colPassCount_def, Finset.card_filter]

/-- The average of row epidemiological coverages equals the total coverage. -/
theorem totalCoverage_eq_avg_epidemiologicalCoverage (T : Fin ℓ → Fin k → Prop) :
    (∑ i : Fin ℓ, epidemiologicalCoverage T i) / ℓ = totalCoverage T := by
  simp only [epidemiologicalCoverage_def, totalCoverage_def]
  rw [← Finset.sum_div, div_div, mul_comm (k : ℝ) (ℓ : ℝ),
    totalPassCount_eq_sum_rowPassCount, Nat.cast_sum]

/-- The average of column social coverages equals the total coverage. -/
theorem totalCoverage_eq_avg_socialCoverage (T : Fin ℓ → Fin k → Prop) :
    (∑ j : Fin k, socialCoverage T j) / k = totalCoverage T := by
  simp only [socialCoverage_def, totalCoverage_def]
  rw [← Finset.sum_div, div_div, totalPassCount_eq_sum_colPassCount, Nat.cast_sum]

/-- Merging social and epidemiological overviews: mean epidemiological coverage equals mean social
coverage. -/
theorem avg_epidemiologicalCoverage_eq_avg_socialCoverage (T : Fin ℓ → Fin k → Prop) :
    (∑ i : Fin ℓ, epidemiologicalCoverage T i) / ℓ = (∑ j : Fin k, socialCoverage T j) / k :=
  (totalCoverage_eq_avg_epidemiologicalCoverage T).trans
    (totalCoverage_eq_avg_socialCoverage T).symm

/-- Epidemiological coverage is nonnegative. -/
theorem epidemiologicalCoverage_nonneg (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) :
    0 ≤ epidemiologicalCoverage T i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Epidemiological coverage is at most `1`. -/
theorem epidemiologicalCoverage_le_one (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) :
    epidemiologicalCoverage T i ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (rowPassCount_le T i)) (Nat.cast_nonneg _)

/-- Social coverage is nonnegative. -/
theorem socialCoverage_nonneg (T : Fin ℓ → Fin k → Prop) (j : Fin k) :
    0 ≤ socialCoverage T j :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Social coverage is at most `1`. -/
theorem socialCoverage_le_one (T : Fin ℓ → Fin k → Prop) (j : Fin k) :
    socialCoverage T j ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (colPassCount_le T j)) (Nat.cast_nonneg _)

/-- Total coverage is nonnegative. -/
theorem totalCoverage_nonneg (T : Fin ℓ → Fin k → Prop) : 0 ≤ totalCoverage T :=
  div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Total coverage is at most `1`. -/
theorem totalCoverage_le_one (T : Fin ℓ → Fin k → Prop) : totalCoverage T ≤ 1 :=
  div_le_one_of_le₀ (by exact_mod_cast totalPassCount_le T)
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- For `0 < k`, epidemiological coverage of row `i` equals `1` iff every cell in row `i` passes. -/
theorem epidemiologicalCoverage_eq_one_iff (hk : 0 < k) (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) :
    epidemiologicalCoverage T i = 1 ↔ ∀ j : Fin k, T i j := by
  classical
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [epidemiologicalCoverage_def, div_eq_one_iff_eq hk', Nat.cast_inj, rowPassCount_def]
  simpa using (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin k))) (p := fun j ↦ T i j))

/-- For `0 < ℓ`, social coverage of column `j` equals `1` iff every cell in column `j` passes. -/
theorem socialCoverage_eq_one_iff (hℓ : 0 < ℓ) (T : Fin ℓ → Fin k → Prop) (j : Fin k) :
    socialCoverage T j = 1 ↔ ∀ i : Fin ℓ, T i j := by
  classical
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  rw [socialCoverage_def, div_eq_one_iff_eq hℓ', Nat.cast_inj, colPassCount_def]
  simpa using (Finset.card_filter_eq_iff (s := (Finset.univ : Finset (Fin ℓ))) (p := fun i ↦ T i j))

/-- For `0 < ℓ` and `0 < k`, total coverage equals `1` iff every cell in the table passes. -/
theorem totalCoverage_eq_one_iff (hℓ : 0 < ℓ) (hk : 0 < k) (T : Fin ℓ → Fin k → Prop) :
    totalCoverage T = 1 ↔ ∀ i j, T i j := by
  classical
  have hmul : (ℓ : ℝ) * k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne') (Nat.cast_ne_zero.mpr hk.ne')
  rw [totalCoverage_def, div_eq_one_iff_eq hmul, ← Nat.cast_mul, Nat.cast_inj, totalPassCount_def]
  simpa [Prod.forall] using Finset.card_filter_eq_iff
    (s := (Finset.univ : Finset (Fin ℓ × Fin k))) (p := fun p ↦ T p.1 p.2)

/-- For `0 < k`, epidemiological coverage of row `i` equals `0` iff no cell in row `i` passes. -/
theorem epidemiologicalCoverage_eq_zero_iff (hk : 0 < k) (T : Fin ℓ → Fin k → Prop) (i : Fin ℓ) :
    epidemiologicalCoverage T i = 0 ↔ ∀ j : Fin k, ¬ T i j := by
  classical
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [epidemiologicalCoverage_def, div_eq_zero_iff, or_iff_left hk', Nat.cast_eq_zero,
    rowPassCount_def]
  simp

/-- For `0 < ℓ`, social coverage of column `j` equals `0` iff no cell in column `j` passes. -/
theorem socialCoverage_eq_zero_iff (hℓ : 0 < ℓ) (T : Fin ℓ → Fin k → Prop) (j : Fin k) :
    socialCoverage T j = 0 ↔ ∀ i : Fin ℓ, ¬ T i j := by
  classical
  have hℓ' : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne'
  rw [socialCoverage_def, div_eq_zero_iff, or_iff_left hℓ', Nat.cast_eq_zero, colPassCount_def]
  simp

/-- For `0 < ℓ` and `0 < k`, total coverage equals `0` iff no cell in the table passes. -/
theorem totalCoverage_eq_zero_iff (hℓ : 0 < ℓ) (hk : 0 < k) (T : Fin ℓ → Fin k → Prop) :
    totalCoverage T = 0 ↔ ∀ i j, ¬ T i j := by
  classical
  have hmul : (ℓ : ℝ) * k ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr hℓ.ne') (Nat.cast_ne_zero.mpr hk.ne')
  rw [totalCoverage_def, div_eq_zero_iff, or_iff_left hmul, Nat.cast_eq_zero, totalPassCount_def]
  simp [Prod.forall]

/-- Monotonicity of `epidemiologicalCoverage` under row-wise implication. -/
theorem epidemiologicalCoverage_mono_table {T₁ T₂ : Fin ℓ → Fin k → Prop} {i : Fin ℓ}
    (h : ∀ j, T₁ i j → T₂ i j) : epidemiologicalCoverage T₁ i ≤ epidemiologicalCoverage T₂ i :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (rowPassCount_mono h)) (Nat.cast_nonneg _)

/-- Monotonicity of `socialCoverage` under column-wise implication. -/
theorem socialCoverage_mono_table {T₁ T₂ : Fin ℓ → Fin k → Prop} {j : Fin k}
    (h : ∀ i, T₁ i j → T₂ i j) : socialCoverage T₁ j ≤ socialCoverage T₂ j :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (colPassCount_mono h)) (Nat.cast_nonneg _)

/-- Monotonicity of `totalCoverage` under cell-wise implication. -/
theorem totalCoverage_mono_table {T₁ T₂ : Fin ℓ → Fin k → Prop} (h : ∀ i j, T₁ i j → T₂ i j) :
    totalCoverage T₁ ≤ totalCoverage T₂ :=
  div_le_div_of_nonneg_right (Nat.cast_le.mpr (totalPassCount_mono h))
    (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end AbstractTable

/-! ### 5. Strategy Comparison Tables, Monotonicity, and Connected-Image Equivalence -/

section ComparisonTables

variable {m n₁ n₂ n₃ ℓ k : ℕ} {X : Set (Fin m → ℝ)}

/-- Repaired epidemiological comparison table populated by `AchievesGrade` (`R₀ y δ ≤ G j`). -/
def comparisonTable (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) : Fin ℓ → Fin k → Prop :=
  fun i j ↦ AchievesGrade R₀ δ (S₂ i) (G j)

/-- Explicit formula for `comparisonTable`. -/
theorem comparisonTable_def (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) :
    comparisonTable R₀ δ S₂ G = fun i j ↦ AchievesGrade R₀ δ (S₂ i) (G j) := by rfl

/-- Cell-level characterization of `comparisonTable`. -/
@[simp, grind =]
theorem comparisonTable_apply (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) (i : Fin ℓ) (j : Fin k) :
    comparisonTable R₀ δ S₂ G i j ↔ AchievesGrade R₀ δ (S₂ i) (G j) := Iff.rfl

/-- Exact-matching comparison table populated by `MatchesGrade` (`R₀ y δ = G j`). -/
def exactComparisonTable (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) : Fin ℓ → Fin k → Prop :=
  fun i j ↦ MatchesGrade R₀ δ (S₂ i) (G j)

/-- Explicit formula for `exactComparisonTable`. -/
theorem exactComparisonTable_def (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) :
    exactComparisonTable R₀ δ S₂ G = fun i j ↦ MatchesGrade R₀ δ (S₂ i) (G j) := by rfl

/-- Cell-level characterization of `exactComparisonTable`. -/
@[simp, grind =]
theorem exactComparisonTable_apply (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) (i : Fin ℓ) (j : Fin k) :
    exactComparisonTable R₀ δ S₂ G i j ↔ MatchesGrade R₀ δ (S₂ i) (G j) := Iff.rfl

/-- Literal `≥` comparison table populated by `ExceedsGrade` (`G j ≤ R₀ y δ`). -/
def literalComparisonTable (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) : Fin ℓ → Fin k → Prop :=
  fun i j ↦ ExceedsGrade R₀ δ (S₂ i) (G j)

/-- Explicit formula for `literalComparisonTable`. -/
theorem literalComparisonTable_def (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) :
    literalComparisonTable R₀ δ S₂ G = fun i j ↦ ExceedsGrade R₀ δ (S₂ i) (G j) := by rfl

/-- Cell-level characterization of `literalComparisonTable`. -/
@[simp, grind =]
theorem literalComparisonTable_apply (R₀ : ReproductionMeasure X n₁ n₂ n₃) (δ : OtherParamMap X n₃)
    (S₂ : Fin ℓ → Set (RateMap X n₁ n₂)) (G : Fin k → ℝ) (i : Fin ℓ) (j : Fin k) :
    literalComparisonTable R₀ δ S₂ G i j ↔ ExceedsGrade R₀ δ (S₂ i) (G j) := Iff.rfl

section ComparisonProps

variable {R₀ : ReproductionMeasure X n₁ n₂ n₃} {δ : OtherParamMap X n₃}
  {S₂ S₂' : Fin ℓ → Set (RateMap X n₁ n₂)} {G : Fin k → ℝ}

/-- Along a monotone gradation `G`, passing an earlier grade implies passing any later grade. -/
theorem comparisonTable_mono_grade (hG : Monotone G) {i : Fin ℓ} {j₁ j₂ : Fin k} (hle : j₁ ≤ j₂)
    (h : comparisonTable R₀ δ S₂ G i j₁) : comparisonTable R₀ δ S₂ G i j₂ :=
  h.mono_grade (hG hle)

/-- Along a monotone gradation `G`, social coverage of `comparisonTable` is monotone. -/
theorem socialCoverage_comparisonTable_mono (hG : Monotone G) :
    Monotone (socialCoverage (comparisonTable R₀ δ S₂ G)) := fun j₁ j₂ hle ↦
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| by
      classical
      rw [colPassCount_def, colPassCount_def]
      exact Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, comparisonTable_mono_grade hG hle (Finset.mem_filter.mp hi).2⟩)
    (Nat.cast_nonneg _)

/-- Enlarging substrategy `S₂ i` cannot decrease its epidemiological coverage. -/
theorem epidemiologicalCoverage_comparisonTable_mono_subset {i : Fin ℓ} (hsub : S₂ i ⊆ S₂' i) :
    epidemiologicalCoverage (comparisonTable R₀ δ S₂ G) i ≤
      epidemiologicalCoverage (comparisonTable R₀ δ S₂' G) i :=
  epidemiologicalCoverage_mono_table fun _ h ↦ h.mono_subset hsub

/-- Pointwise `R₀`-domination implies cell-wise domination in `comparisonTable`. -/
theorem comparisonTable_mono_pointwise {i : Fin ℓ} {j : Fin k}
    (hdom : ∀ y ∈ S₂ i, ∃ y' ∈ S₂' i, R₀ y' δ ≤ R₀ y δ) (h : comparisonTable R₀ δ S₂ G i j) :
    comparisonTable R₀ δ S₂' G i j :=
  achievesGrade_mono_pointwise hdom h

/-- Pointwise `R₀`-domination implies higher or equal epidemiological coverage. -/
theorem epidemiologicalCoverage_comparisonTable_mono_pointwise {i : Fin ℓ}
    (hdom : ∀ y ∈ S₂ i, ∃ y' ∈ S₂' i, R₀ y' δ ≤ R₀ y δ) :
    epidemiologicalCoverage (comparisonTable R₀ δ S₂ G) i ≤
      epidemiologicalCoverage (comparisonTable R₀ δ S₂' G) i :=
  epidemiologicalCoverage_mono_table fun _ h ↦ comparisonTable_mono_pointwise hdom h

/-- Connected-image equivalence: if `(fun y ↦ R₀ y δ) '' S_sub` is preconnected and contains a
value at least `g`, then `AchievesGrade` (`≤ g`) is equivalent to `MatchesGrade` (`= g`). -/
theorem achievesGrade_iff_matchesGrade_of_isPreconnected {S_sub : Set (RateMap X n₁ n₂)} {g : ℝ}
    (hconn : IsPreconnected ((fun y ↦ R₀ y δ) '' S_sub))
    (hhi : ∃ y_hi ∈ S_sub, g ≤ R₀ y_hi δ) :
    AchievesGrade R₀ δ S_sub g ↔ MatchesGrade R₀ δ S_sub g := by
  refine ⟨fun ⟨y_lo, hy_lo, hlo⟩ ↦ ?_, MatchesGrade.achievesGrade⟩
  rcases hhi with ⟨y_hi, hy_hi, hhi'⟩
  exact hconn.Icc_subset ⟨y_lo, hy_lo, rfl⟩ ⟨y_hi, hy_hi, rfl⟩ ⟨hlo, hhi'⟩

/-- Under preconnected `R₀`-images with upper witnesses at every cell, `comparisonTable` and
`exactComparisonTable` coincide identically. -/
theorem comparisonTable_eq_exactComparisonTable
    (hconn : ∀ i, IsPreconnected ((fun y ↦ R₀ y δ) '' S₂ i))
    (hhi : ∀ i j, ∃ y_hi ∈ S₂ i, G j ≤ R₀ y_hi δ) :
    comparisonTable R₀ δ S₂ G = exactComparisonTable R₀ δ S₂ G := by
  funext i j
  exact propext (achievesGrade_iff_matchesGrade_of_isPreconnected (hconn i) (hhi i j))

/-- Under preconnected `R₀`-image with upper witnesses in row `i`, epidemiological coverage agrees
for `comparisonTable` and `exactComparisonTable`. -/
theorem epidemiologicalCoverage_comparisonTable_eq_exact {i : Fin ℓ}
    (hconn : IsPreconnected ((fun y ↦ R₀ y δ) '' S₂ i))
    (hhi : ∀ j, ∃ y_hi ∈ S₂ i, G j ≤ R₀ y_hi δ) :
    epidemiologicalCoverage (comparisonTable R₀ δ S₂ G) i =
      epidemiologicalCoverage (exactComparisonTable R₀ δ S₂ G) i :=
  epidemiologicalCoverage_congr fun j ↦
    achievesGrade_iff_matchesGrade_of_isPreconnected hconn (hhi j)

/-- Under preconnected `R₀`-images with upper witnesses in column `j`, social coverage agrees for
`comparisonTable` and `exactComparisonTable`. -/
theorem socialCoverage_comparisonTable_eq_exact {j : Fin k}
    (hconn : ∀ i, IsPreconnected ((fun y ↦ R₀ y δ) '' S₂ i))
    (hhi : ∀ i, ∃ y_hi ∈ S₂ i, G j ≤ R₀ y_hi δ) :
    socialCoverage (comparisonTable R₀ δ S₂ G) j =
      socialCoverage (exactComparisonTable R₀ δ S₂ G) j :=
  socialCoverage_congr fun i ↦
    achievesGrade_iff_matchesGrade_of_isPreconnected (hconn i) (hhi i)

/-- Under preconnected `R₀`-images with upper witnesses at every cell, total coverage agrees for
`comparisonTable` and `exactComparisonTable`. -/
theorem totalCoverage_comparisonTable_eq_exact
    (hconn : ∀ i, IsPreconnected ((fun y ↦ R₀ y δ) '' S₂ i))
    (hhi : ∀ i j, ∃ y_hi ∈ S₂ i, G j ≤ R₀ y_hi δ) :
    totalCoverage (comparisonTable R₀ δ S₂ G) = totalCoverage (exactComparisonTable R₀ δ S₂ G) := by
  rw [comparisonTable_eq_exactComparisonTable hconn hhi]

/-! ### 6. Reversal and Degeneracy under the Literal `≥` Criterion -/

/-- Under the literal `≥` criterion, passing a higher grade implies passing every lower grade. -/
theorem literalComparisonTable_antitone_grade (hG : Monotone G) {i : Fin ℓ} {j₁ j₂ : Fin k}
    (hle : j₁ ≤ j₂) (h : literalComparisonTable R₀ δ S₂ G i j₂) :
    literalComparisonTable R₀ δ S₂ G i j₁ :=
  h.anti_grade (hG hle)

/-- Under the literal `≥` criterion, social coverage is antitone for any monotone gradation `G`. -/
theorem socialCoverage_literalComparisonTable_antitone (hG : Monotone G) :
    Antitone (socialCoverage (literalComparisonTable R₀ δ S₂ G)) := fun _ _ hle ↦
  div_le_div_of_nonneg_right
    (Nat.cast_le.mpr <| by
      classical
      rw [colPassCount_def, colPassCount_def]
      refine Finset.card_le_card fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      exact literalComparisonTable_antitone_grade hG hle (Finset.mem_filter.mp hi).2)
    (Nat.cast_nonneg _)

/-- Degeneracy of the literal `≥` criterion: if every cell `(i, j)` has a witness in `S₂ i` with
`G j ≤ R₀ y δ`, then for `0 < ℓ` and `0 < k` all coverages equal `1`. -/
theorem literalComparisonTable_all_true_of_ge (hℓ : 0 < ℓ) (hk : 0 < k)
    (hge : ∀ i j, ∃ y ∈ S₂ i, G j ≤ R₀ y δ) :
    (∀ i, epidemiologicalCoverage (literalComparisonTable R₀ δ S₂ G) i = 1) ∧
      (∀ j, socialCoverage (literalComparisonTable R₀ δ S₂ G) j = 1) ∧
      totalCoverage (literalComparisonTable R₀ δ S₂ G) = 1 :=
  ⟨fun i ↦ (epidemiologicalCoverage_eq_one_iff hk _ i).mpr fun j ↦ hge i j,
   fun j ↦ (socialCoverage_eq_one_iff hℓ _ j).mpr fun i ↦ hge i j,
   (totalCoverage_eq_one_iff hℓ hk _).mpr hge⟩

/-- If every substrategy `S₂ i` contains an unmitigated baseline `z₀` with `G j ≤ R₀ z₀ δ` for all
`j`, the literal `≥` criterion assigns coverage `1` to every row, column, and the whole table. -/
theorem literalComparisonTable_all_true_of_baseline {z₀ : RateMap X n₁ n₂} (hℓ : 0 < ℓ) (hk : 0 < k)
    (hbase : ∀ i, z₀ ∈ S₂ i) (hge : ∀ j, G j ≤ R₀ z₀ δ) :
    (∀ i, epidemiologicalCoverage (literalComparisonTable R₀ δ S₂ G) i = 1) ∧
      (∀ j, socialCoverage (literalComparisonTable R₀ δ S₂ G) j = 1) ∧
      totalCoverage (literalComparisonTable R₀ δ S₂ G) = 1 :=
  literalComparisonTable_all_true_of_ge hℓ hk fun i j ↦ ⟨z₀, hbase i, hge j⟩

end ComparisonProps

end ComparisonTables

/-- Concrete separation between the literal `≥` criterion and the epidemiological `≤` criterion on
positive parameter maps: for the SIR ratio `R₀ = β / γ`, a graded strategy `(S₁, G)` against an
unmitigated baseline `S₂ = fun _ ↦ {z₀}` yields literal coverage `1` and repaired coverage `0`. -/
theorem exists_gradedStrategy_literalCoverage_one_achievesCoverage_zero :
    ∃ (P : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ))) (P_other : Set (Fin 1 → ℝ))
      (R₀ : ReproductionMeasure (Set.univ : Set (Fin 1 → ℝ)) 1 1 1)
      (z₀ : RateMap (Set.univ : Set (Fin 1 → ℝ)) 1 1)
      (S₁ : Set (RateMap (Set.univ : Set (Fin 1 → ℝ)) 1 1))
      (δ : OtherParamMap (Set.univ : Set (Fin 1 → ℝ)) 1)
      (G : Fin 2 → ℝ) (S₂ : Fin 1 → Set (RateMap (Set.univ : Set (Fin 1 → ℝ)) 1 1)),
      IsPosReproductionMeasure P P_other R₀ ∧
        IsGradedStrategy R₀ P P_other z₀ S₁ δ G ∧
        IsStrategy P z₀ (S₂ 0) ∧
        totalCoverage (literalComparisonTable R₀ δ S₂ G) = 1 ∧
        totalCoverage (comparisonTable R₀ δ S₂ G) = 0 := by
  let X : Set (Fin 1 → ℝ) := Set.univ
  let P : Set ((Fin 1 → ℝ) × (Fin 1 → ℝ)) := { p | 0 < p.1 0 ∧ 0 < p.2 0 }
  let P_other : Set (Fin 1 → ℝ) := { d | 0 < d 0 }
  let x₀ : ↥X := ⟨fun _ ↦ 0, Set.mem_univ _⟩
  let R₀ : ReproductionMeasure X 1 1 1 := fun y _ ↦ (y x₀).1 0 / (y x₀).2 0
  let z₀ : RateMap X 1 1 := fun _ ↦ (fun _ ↦ 2, fun _ ↦ 1)
  let y₁ : RateMap X 1 1 := fun _ ↦ (fun _ ↦ 1 / 2, fun _ ↦ 1)
  let y₂ : RateMap X 1 1 := fun _ ↦ (fun _ ↦ 1, fun _ ↦ 1)
  let S₁ : Set (RateMap X 1 1) := {y₁, y₂}
  let δ : OtherParamMap X 1 := fun _ _ ↦ 1
  let G : Fin 2 → ℝ := fun j ↦ if j.1 = 0 then 1 / 2 else 1
  let S₂ : Fin 1 → Set (RateMap X 1 1) := fun _ ↦ {z₀}
  have hcnz : ComponentwiseNonzero z₀ :=
    (componentwiseNonzero_iff z₀).mpr ⟨fun _ _ ↦ by norm_num [z₀], fun _ _ ↦ by norm_num [z₀]⟩
  have hS₁ : IsStrategy P z₀ S₁ := (isStrategy_iff P z₀ S₁).mpr
    ⟨fun y hy _ ↦ by
      rcases hy with rfl | rfl <;> exact ⟨by norm_num [y₁, y₂], by norm_num [y₁, y₂]⟩,
     fun y _ ↦ ⟨strategicScale z₀ y, isStrategicScale_strategicScale hcnz⟩⟩
  have hgrad : IsGradable R₀ P_other S₁ := fun _ _ a ha b hb hab ↦ by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | rfl | norm_num [R₀, y₁, y₂] at hab
  have hG : IsGradation R₀ δ S₁ G := by
    let ys : Fin 2 → RateMap X 1 1 := fun j ↦ if j.1 = 0 then y₁ else y₂
    have hEq : (fun j ↦ R₀ (ys j) δ) = G := by ext j; fin_cases j <;> norm_num [R₀, ys, y₁, y₂, G]
    have hmono : StrictMono (fun j ↦ R₀ (ys j) δ) := fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · exact absurd hab (by decide)
      · norm_num [R₀, ys, y₁, y₂]
      · exact absurd hab (by decide)
      · exact absurd hab (by decide)
    rw [← hEq]
    exact isGradation_of_strictMono_mem hmono fun j ↦ by fin_cases j <;> simp [S₁, ys]
  have hS₂ : IsStrategy P z₀ (S₂ 0) := (isStrategy_iff P z₀ (S₂ 0)).mpr
    ⟨fun y hy _ ↦ by rw [Set.mem_singleton_iff.mp hy]; exact ⟨by norm_num [z₀], by norm_num [z₀]⟩,
     fun y _ ↦ ⟨strategicScale z₀ y, isStrategicScale_strategicScale hcnz⟩⟩
  refine ⟨P, P_other, R₀, z₀, S₁, δ, G, S₂, fun y _ hy _ ↦ div_pos (hy x₀).1 (hy x₀).2,
    ⟨hcnz, hS₁, hgrad, fun _ ↦ by norm_num [P_other, δ], hG⟩, hS₂, ?_, ?_⟩
  · exact (literalComparisonTable_all_true_of_baseline (by decide) (by decide)
      (fun _ ↦ Set.mem_singleton z₀) fun j ↦ by fin_cases j <;> norm_num [R₀, z₀, G]).2.2
  · refine (totalCoverage_eq_zero_iff (by decide) (by decide) _).mpr fun _ j ⟨y, hy, hle⟩ ↦ ?_
    rw [Set.mem_singleton_iff.mp hy] at hle
    fin_cases j <;> norm_num [R₀, z₀, G] at hle

end Papers.arxiv_2312_01517
