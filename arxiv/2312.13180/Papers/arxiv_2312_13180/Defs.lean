module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Roland, Alexandre Forel, Thibaut
   Vidal, "Adaptive Partitioning for Chance-Constrained Problems with Finite Support",
   arXiv:2312.13180, https://arxiv.org/abs/2312.13180. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.ChanceConstrained.Partition

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Adaptive Scenario-Partitioned Chance-Constrained Programming: Models, Bounds, and Termination

Foundational definitions, Big-$M$ mixed-integer reformulations, optimality and uniqueness
predicates, Adaptive Partitioning Method (APM) bounding and gap certificates, finite-termination
guarantees, and shared refinement/merger operators for finite-support chance-constrained stochastic
programs (CCSPs) over `Finpartition (Finset.univ : Finset S)`.

## Main declarations

In namespace `Papers.arxiv_2312_13180.ChanceConstrained`:
- **Big-$M$ models**: `ineqScenarioSet`, `SatisfiesScenarioBigM`, `IsScenarioBigMFeasible`,
  `scenarioBigMVal`, `IsJCCBigMBound`, `isScenarioBigMFeasible_iff_isWeightedJCCFeasible`,
  `scenarioBigMVal_eq_weightedJCCVal`, `SatisfiesPartitionBigM`, `IsPartitionBigMFeasible`,
  `partitionBigMModelVal`, `IsPartitionBigMBound`,
  `isPartitionBigMFeasible_iff_isLowerPartitionFeasible`,
  `partitionBigMModelVal_eq_lowerPartitionVal`.
- **Optimality & uniqueness**: `IsWeightedJCCOptimal`, `IsLowerPartitionOptimal`,
  `IsUniqueLowerPartitionOptimal`, `IsUpperPartitionOptimal`.
- **APM bounds & finite termination**: `IsLowerPartitionOptimal.le_of_isWeightedJCCFeasible`,
  `IsLowerPartitionOptimal.le_of_isUpperPartitionFeasible`,
  `lowerPartitionVal_le_upperPartitionVal`, `isWeightedJCCOptimal_of_le_lowerPartitionOptimal`,
  `le_of_sub_le_mul_abs_of_isLowerPartitionOptimal`, `le_of_div_abs_le_of_isLowerPartitionOptimal`,
  `card_parts_le_card_univ`, `eq_bot_of_card_parts_eq_card`,
  `isLowerPartitionOptimal_iff_isWeightedJCCOptimal_of_card_parts_eq`,
  `lowerPartitionVal_eq_weightedJCCVal_of_card_parts_eq`,
  `upperPartitionVal_eq_weightedJCCVal_of_card_parts_eq`, `card_parts_add_le_of_strict_step`,
  `iteration_le_card_sub_card_parts`, `eq_bot_at_max_iterations`,
  `lowerPartitionVal_at_max_iterations`, `upperPartitionVal_at_max_iterations`.
- **Refinements, mergers, & witnesses**: `refinementExtraSize`, `newParts`, `objSublevelRegion`,
  `deltaFeasibleRegion`, `paperLiteralDeltaFeasibleRegion`, and `Fin 3` / `Fin 2 → ℝ` witnesses.

## Source correspondence

- `chapters/1-introduction.tex`: `\label{eq:cclp-generic}`,
  `\label{eq:cclp-reform}`, `\label{eq:cclp-reform-bigm}`.
- `chapters/2-adaptive-ideas.tex` and
  `algorithms/adaptive_partitioning.tex`: `\label{sec:adaptive}`,
  `\label{eq:cclp-part}`, `\label{prop:lb-partition}`, `\label{eq:cclp-part2}`,
  `\label{prop:ub-partition}`, `\label{alg:adaptive-partitioning}`, and Subsection 2.3.
- `chapters/3-splits.tex`: `\label{sec:refinement}`,
  `\label{remark:chance-cons-equi}`, `\label{eq:extrasize-bound}`.
- `chapters/4-merging.tex`: `\label{sec:merge}`,
  `\label{sec:suff-part-thro}`.
- `chapters/5-strong-part.tex`: `\label{sec:big-m-ideas}`,
  `\label{eq:exact-bigm}`, `\label{eq:bigm-part}`.

-/

@[expose] public section

open scoped Finset
open ChanceConstrained

namespace Papers.arxiv_2312_13180

namespace ChanceConstrained

section WithTopHelpers
variable {X : Type*} {T : Set X} {f : X → ℝ}

private lemma bddBelow_coe_image (hbdd : BddBelow (f '' T)) :
    BddBelow ((fun x ↦ (f x : WithTop ℝ)) '' T) :=
  let ⟨c, hc⟩ := hbdd
  ⟨(c : WithTop ℝ), by rintro _ ⟨x, hx, rfl⟩; exact WithTop.coe_le_coe.mpr (hc ⟨x, hx, rfl⟩)⟩

private lemma sInf_coe_image_le (hbdd : BddBelow (f '' T)) {x : X} (hx : x ∈ T) :
    sInf ((fun y ↦ (f y : WithTop ℝ)) '' T) ≤ (f x : WithTop ℝ) :=
  (WithTop.isGLB_sInf' (bddBelow_coe_image hbdd)).1 ⟨x, hx, rfl⟩

private lemma le_sInf_coe_image_of_forall {v : WithTop ℝ} (h : ∀ x ∈ T, v ≤ (f x : WithTop ℝ)) :
    v ≤ sInf ((fun x ↦ (f x : WithTop ℝ)) '' T) := by
  cases v with
  | top =>
    have hempty : ((fun x ↦ (f x : WithTop ℝ)) '' T) = ∅ := by
      ext y; simp only [Set.mem_image, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨x, hx, _⟩ ↦ WithTop.coe_ne_top (WithTop.top_le_iff.mp (h x hx))
    rw [hempty, WithTop.sInf_empty]
  | coe c =>
    have hlow : (c : WithTop ℝ) ∈ lowerBounds ((fun x ↦ (f x : WithTop ℝ)) '' T) := by
      rintro _ ⟨x, hx, rfl⟩; exact h x hx
    exact (WithTop.isGLB_sInf' ⟨(c : WithTop ℝ), hlow⟩).2 hlow

private lemma sInf_coe_image_eq_coe {x : X} (hx : x ∈ T) (hmin : ∀ y ∈ T, f x ≤ f y) :
    sInf ((fun y ↦ (f y : WithTop ℝ)) '' T) = (f x : WithTop ℝ) :=
  have hbdd : BddBelow (f '' T) := ⟨f x, by rintro _ ⟨y, hy, rfl⟩; exact hmin y hy⟩
  le_antisymm (sInf_coe_image_le hbdd hx)
    (le_sInf_coe_image_of_forall fun y hy ↦ WithTop.coe_le_coe.mpr (hmin y hy))
end WithTopHelpers

/-! ### 1. Inequality-system scenario sets and Big-$M$ formulations -/

section IneqScenarioSet
variable {S X : Type*} {κ : S → Type*}

/-- Scenario feasible set `{x : X | ∀ i, G s x i ≤ 0}` cut out by `G s : X → κ s → ℝ`. -/
def ineqScenarioSet (G : ∀ s : S, X → κ s → ℝ) (s : S) : Set X := {x | ∀ i, G s x i ≤ 0}

theorem ineqScenarioSet_def (G : ∀ s : S, X → κ s → ℝ) (s : S) :
    ineqScenarioSet G s = {x | ∀ i, G s x i ≤ 0} := rfl
@[simp, grind =]
theorem mem_ineqScenarioSet_iff {G : ∀ s : S, X → κ s → ℝ} {s : S} {x : X} :
    x ∈ ineqScenarioSet G s ↔ ∀ i, G s x i ≤ 0 := Iff.rfl

/-- `x ∈ partFeasibleSet (ineqScenarioSet G) B` holds iff `G s x i ≤ 0` for all `s ∈ B`, `i`. -/
theorem mem_partFeasibleSet_ineqScenarioSet_iff {G : ∀ s : S, X → κ s → ℝ} {B : Finset S}
    {x : X} : x ∈ partFeasibleSet (ineqScenarioSet G) B ↔ ∀ s ∈ B, ∀ i, G s x i ≤ 0 := by
  simp only [mem_partFeasibleSet_iff, mem_ineqScenarioSet_iff]
end IneqScenarioSet

section ScenarioBigM
variable {S X : Type*} {κ : S → Type*} [Fintype S]

/-- Joint feasibility of `(x, z)` for the scenario Big-$M$ chance-constrained system. -/
def SatisfiesScenarioBigM (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (M : ∀ s : S, κ s → ℝ) (x : X) (z : S → ℝ) : Prop :=
  x ∈ Xset ∧ (∀ s, Optimization.IsBinary (z s)) ∧
    (∀ s i, G s x i ≤ M s i * (1 - z s)) ∧ 1 - τ ≤ ∑ s, p s * z s

/-- Primal feasibility of `x : X` for the scenario Big-$M$ chance-constrained formulation. -/
def IsScenarioBigMFeasible (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (M : ∀ s : S, κ s → ℝ) (x : X) : Prop := ∃ z : S → ℝ, SatisfiesScenarioBigM Xset G p τ M x z

/-- Infimal optimal value in `WithTop ℝ` of the scenario Big-$M$ chance-constrained model. -/
noncomputable def scenarioBigMVal (Xset : Set X) (f : X → ℝ) (G : ∀ s : S, X → κ s → ℝ)
    (p : S → ℝ) (τ : ℝ) (M : ∀ s : S, κ s → ℝ) : WithTop ℝ :=
  sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsScenarioBigMFeasible Xset G p τ M x})

/-- Validity of scenario Big-$M$ bounds `M` over the weighted JCC feasible set. -/
def IsJCCBigMBound (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (M : ∀ s : S, κ s → ℝ) : Prop :=
  ∀ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x → ∀ s i, G s x i ≤ M s i

section ScenarioBigMTheory
variable {Xset : Set X} {f : X → ℝ} {G : ∀ s : S, X → κ s → ℝ} {p : S → ℝ} {τ : ℝ}
  {M M₁ M₂ : ∀ s : S, κ s → ℝ}

theorem satisfiesScenarioBigM_def {x : X} {z : S → ℝ} :
    SatisfiesScenarioBigM Xset G p τ M x z ↔ x ∈ Xset ∧ (∀ s, Optimization.IsBinary (z s)) ∧
      (∀ s i, G s x i ≤ M s i * (1 - z s)) ∧ 1 - τ ≤ ∑ s, p s * z s := Iff.rfl
@[simp, grind =]
theorem satisfiesScenarioBigM_iff {x : X} {z : S → ℝ} :
    SatisfiesScenarioBigM Xset G p τ M x z ↔ x ∈ Xset ∧ (∀ s, Optimization.IsBinary (z s)) ∧
      (∀ s i, G s x i ≤ M s i * (1 - z s)) ∧ 1 - τ ≤ ∑ s, p s * z s := Iff.rfl

theorem isScenarioBigMFeasible_def {x : X} :
    IsScenarioBigMFeasible Xset G p τ M x ↔ ∃ z, SatisfiesScenarioBigM Xset G p τ M x z := Iff.rfl
@[simp, grind =]
theorem isScenarioBigMFeasible_iff {x : X} :
    IsScenarioBigMFeasible Xset G p τ M x ↔ ∃ z, SatisfiesScenarioBigM Xset G p τ M x z := Iff.rfl

/-- Increasing scenario Big-$M$ coefficients pointwise enlarges `IsScenarioBigMFeasible`. -/
theorem IsScenarioBigMFeasible.mono_bigM {x : X}
    (h : IsScenarioBigMFeasible Xset G p τ M₁ x) (hM : ∀ s i, M₁ s i ≤ M₂ s i) :
    IsScenarioBigMFeasible Xset G p τ M₂ x :=
  let ⟨z, hxX, hbin, hle, hsum⟩ := h
  ⟨z, hxX, hbin, fun s i ↦ (hle s i).trans
    (mul_le_mul_of_nonneg_right (hM s i) (sub_nonneg.mpr (hbin s).le_one)), hsum⟩

theorem scenarioBigMVal_def : scenarioBigMVal Xset f G p τ M =
    sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsScenarioBigMFeasible Xset G p τ M x}) := rfl

/-- Every scenario Big-$M$ feasible decision bounds `scenarioBigMVal` above under `BddBelow`. -/
theorem scenarioBigMVal_le_of_feasible
    (hbdd : BddBelow (f '' {x | IsScenarioBigMFeasible Xset G p τ M x})) {x : X}
    (hx : IsScenarioBigMFeasible Xset G p τ M x) :
    scenarioBigMVal Xset f G p τ M ≤ (f x : WithTop ℝ) := sInf_coe_image_le hbdd hx

/-- Unconditional greatest-lower-bound introduction rule for `scenarioBigMVal`. -/
theorem le_scenarioBigMVal {v : WithTop ℝ}
    (h : ∀ x, IsScenarioBigMFeasible Xset G p τ M x → v ≤ (f x : WithTop ℝ)) :
    v ≤ scenarioBigMVal Xset f G p τ M :=
  le_sInf_coe_image_of_forall (T := {x | IsScenarioBigMFeasible Xset G p τ M x}) h

/-- Attained-minimizer evaluation of `scenarioBigMVal`. -/
theorem scenarioBigMVal_eq_coe_of_isMin {x : X} (hx : IsScenarioBigMFeasible Xset G p τ M x)
    (hmin : ∀ y, IsScenarioBigMFeasible Xset G p τ M y → f x ≤ f y) :
    scenarioBigMVal Xset f G p τ M = (f x : WithTop ℝ) :=
  sInf_coe_image_eq_coe (T := {y | IsScenarioBigMFeasible Xset G p τ M y}) hx hmin

theorem isJCCBigMBound_def : IsJCCBigMBound Xset G p τ M ↔
    ∀ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x → ∀ s i, G s x i ≤ M s i := Iff.rfl
@[simp, grind =]
theorem isJCCBigMBound_iff : IsJCCBigMBound Xset G p τ M ↔
    ∀ x, IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x → ∀ s i, G s x i ≤ M s i := Iff.rfl

/-- **Unconditional soundness of scenario Big-$M$**: for `p ≥ 0`, every scenario Big-$M$ feasible
decision is weighted-JCC feasible for `ineqScenarioSet G`, regardless of `M`. -/
theorem isWeightedJCCFeasible_of_isScenarioBigMFeasible (hp : ∀ s, 0 ≤ p s) {x : X}
    (hx : IsScenarioBigMFeasible Xset G p τ M x) :
    IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x := by
  rcases hx with ⟨z, hxX, hz_bin, hz_le, hsum⟩
  refine (isWeightedJCCFeasible_iff_exists_binary_relaxed hp).mpr
    ⟨hxX, z, hz_bin, fun s hz1 ↦ mem_ineqScenarioSet_iff.mpr fun i ↦ ?_, hsum⟩
  simpa only [hz1, sub_self, mul_zero] using hz_le s i

/-- **Completeness of scenario Big-$M$ under `IsJCCBigMBound`**: every weighted-JCC feasible
decision is scenario Big-$M$ feasible when `IsJCCBigMBound Xset G p τ M` holds. -/
theorem isScenarioBigMFeasible_of_isWeightedJCCFeasible (hM : IsJCCBigMBound Xset G p τ M) {x : X}
    (hx : IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x) :
    IsScenarioBigMFeasible Xset G p τ M x := by
  obtain ⟨hxX, z, hz_bin, hz_iff, hsum⟩ := isWeightedJCCFeasible_iff_exists_binary.mp hx
  refine ⟨z, hxX, hz_bin, fun s i ↦ ?_, hsum⟩
  rcases (Optimization.isBinary_iff _).mp (hz_bin s) with hz0 | hz1
  · simpa only [hz0, sub_zero, mul_one] using hM x hx s i
  · simpa only [hz1, sub_self, mul_zero] using mem_ineqScenarioSet_iff.mp ((hz_iff s).mp hz1) i

/-- **Exactness of scenario Big-$M$**: under `∀ s, 0 ≤ p s` and `IsJCCBigMBound`,
`IsScenarioBigMFeasible` coincides with `IsWeightedJCCFeasible` for `ineqScenarioSet G`. -/
theorem isScenarioBigMFeasible_iff_isWeightedJCCFeasible (hp : ∀ s, 0 ≤ p s)
    (hM : IsJCCBigMBound Xset G p τ M) {x : X} :
    IsScenarioBigMFeasible Xset G p τ M x ↔ IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x :=
  ⟨isWeightedJCCFeasible_of_isScenarioBigMFeasible hp,
    isScenarioBigMFeasible_of_isWeightedJCCFeasible hM⟩

/-- **Optimal-value exactness of scenario Big-$M$**: under `∀ s, 0 ≤ p s` and `IsJCCBigMBound`,
`scenarioBigMVal` equals `weightedJCCVal` for `ineqScenarioSet G`. -/
theorem scenarioBigMVal_eq_weightedJCCVal (f : X → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hM : IsJCCBigMBound Xset G p τ M) :
    scenarioBigMVal Xset f G p τ M = weightedJCCVal Xset f (ineqScenarioSet G) p τ := by
  have heq : {x | IsScenarioBigMFeasible Xset G p τ M x} =
      {x | IsWeightedJCCFeasible Xset (ineqScenarioSet G) p τ x} :=
    Set.ext fun _ ↦ isScenarioBigMFeasible_iff_isWeightedJCCFeasible hp hM
  rw [scenarioBigMVal_def, weightedJCCVal_def, heq]
end ScenarioBigMTheory

section PartitionBigM
variable [DecidableEq S]

/-- Joint feasibility of `(x, z)` for the scenario-partitioned Big-$M$ lower-bound system on `P`. -/
def SatisfiesPartitionBigM (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (M : ∀ s : S, κ s → ℝ)
    (x : X) (z : Finset S → ℝ) : Prop :=
  x ∈ Xset ∧ (∀ B ∈ P.parts, Optimization.IsBinary (z B)) ∧
    (∀ B ∈ P.parts, ∀ s ∈ B, ∀ i, G s x i ≤ M s i * (1 - z B)) ∧
    ∑ B ∈ P.parts, partMinWeight p B - τ ≤ ∑ B ∈ P.parts, partMinWeight p B * z B

/-- Primal feasibility of `x : X` for the scenario-partitioned Big-$M$ lower-bound model on `P`. -/
def IsPartitionBigMFeasible (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (M : ∀ s : S, κ s → ℝ) (x : X) : Prop :=
  ∃ z : Finset S → ℝ, SatisfiesPartitionBigM Xset G p τ P M x z

/-- Infimal optimal value in `WithTop ℝ` of the scenario-partitioned Big-$M$ model on `P`. -/
noncomputable def partitionBigMModelVal (Xset : Set X) (f : X → ℝ) (G : ∀ s : S, X → κ s → ℝ)
    (p : S → ℝ) (τ : ℝ) (P : Finpartition (Finset.univ : Finset S))
    (M : ∀ s : S, κ s → ℝ) : WithTop ℝ :=
  sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsPartitionBigMFeasible Xset G p τ P M x})

/-- Validity of Big-$M$ bounds `M` over the lower-partition feasible set on `P`. -/
def IsPartitionBigMBound (Xset : Set X) (G : ∀ s : S, X → κ s → ℝ) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (M : ∀ s : S, κ s → ℝ) : Prop :=
  ∀ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x → ∀ s i, G s x i ≤ M s i

section PartitionBigMTheory
variable {Xset : Set X} {f : X → ℝ} {G : ∀ s : S, X → κ s → ℝ} {p : S → ℝ} {τ : ℝ}
  {P : Finpartition (Finset.univ : Finset S)} {M M₁ M₂ : ∀ s : S, κ s → ℝ}

theorem satisfiesPartitionBigM_def {x : X} {z : Finset S → ℝ} :
    SatisfiesPartitionBigM Xset G p τ P M x z ↔
      x ∈ Xset ∧ (∀ B ∈ P.parts, Optimization.IsBinary (z B)) ∧
        (∀ B ∈ P.parts, ∀ s ∈ B, ∀ i, G s x i ≤ M s i * (1 - z B)) ∧
        ∑ B ∈ P.parts, partMinWeight p B - τ ≤ ∑ B ∈ P.parts, partMinWeight p B * z B := Iff.rfl
@[simp, grind =]
theorem satisfiesPartitionBigM_iff {x : X} {z : Finset S → ℝ} :
    SatisfiesPartitionBigM Xset G p τ P M x z ↔
      x ∈ Xset ∧ (∀ B ∈ P.parts, Optimization.IsBinary (z B)) ∧
        (∀ B ∈ P.parts, ∀ s ∈ B, ∀ i, G s x i ≤ M s i * (1 - z B)) ∧
        ∑ B ∈ P.parts, partMinWeight p B - τ ≤ ∑ B ∈ P.parts, partMinWeight p B * z B := Iff.rfl

theorem isPartitionBigMFeasible_def {x : X} :
    IsPartitionBigMFeasible Xset G p τ P M x ↔ ∃ z, SatisfiesPartitionBigM Xset G p τ P M x z :=
  Iff.rfl
@[simp, grind =]
theorem isPartitionBigMFeasible_iff {x : X} :
    IsPartitionBigMFeasible Xset G p τ P M x ↔ ∃ z, SatisfiesPartitionBigM Xset G p τ P M x z :=
  Iff.rfl

/-- Increasing Big-$M$ coefficients pointwise enlarges `IsPartitionBigMFeasible`. -/
theorem IsPartitionBigMFeasible.mono_bigM {x : X}
    (h : IsPartitionBigMFeasible Xset G p τ P M₁ x) (hM : ∀ s i, M₁ s i ≤ M₂ s i) :
    IsPartitionBigMFeasible Xset G p τ P M₂ x :=
  let ⟨z, hxX, hbin, hle, hsum⟩ := h
  ⟨z, hxX, hbin, fun B hB s hs i ↦ (hle B hB s hs i).trans
    (mul_le_mul_of_nonneg_right (hM s i) (sub_nonneg.mpr (hbin B hB).le_one)), hsum⟩

theorem partitionBigMModelVal_def : partitionBigMModelVal Xset f G p τ P M =
    sInf ((fun x ↦ (f x : WithTop ℝ)) '' {x | IsPartitionBigMFeasible Xset G p τ P M x}) := rfl

/-- Every partitioned Big-$M$ feasible decision bounds `partitionBigMModelVal` above under
`BddBelow`. -/
theorem partitionBigMModelVal_le_of_feasible
    (hbdd : BddBelow (f '' {x | IsPartitionBigMFeasible Xset G p τ P M x})) {x : X}
    (hx : IsPartitionBigMFeasible Xset G p τ P M x) :
    partitionBigMModelVal Xset f G p τ P M ≤ (f x : WithTop ℝ) := sInf_coe_image_le hbdd hx

/-- Unconditional greatest-lower-bound introduction rule for `partitionBigMModelVal`. -/
theorem le_partitionBigMModelVal {v : WithTop ℝ}
    (h : ∀ x, IsPartitionBigMFeasible Xset G p τ P M x → v ≤ (f x : WithTop ℝ)) :
    v ≤ partitionBigMModelVal Xset f G p τ P M :=
  le_sInf_coe_image_of_forall (T := {x | IsPartitionBigMFeasible Xset G p τ P M x}) h

/-- Attained-minimizer evaluation of `partitionBigMModelVal`. -/
theorem partitionBigMModelVal_eq_coe_of_isMin {x : X}
    (hx : IsPartitionBigMFeasible Xset G p τ P M x)
    (hmin : ∀ y, IsPartitionBigMFeasible Xset G p τ P M y → f x ≤ f y) :
    partitionBigMModelVal Xset f G p τ P M = (f x : WithTop ℝ) :=
  sInf_coe_image_eq_coe (T := {y | IsPartitionBigMFeasible Xset G p τ P M y}) hx hmin

theorem isPartitionBigMBound_def : IsPartitionBigMBound Xset G p τ P M ↔
    ∀ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x → ∀ s i, G s x i ≤ M s i :=
  Iff.rfl
@[simp, grind =]
theorem isPartitionBigMBound_iff : IsPartitionBigMBound Xset G p τ P M ↔
    ∀ x, IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x → ∀ s i, G s x i ≤ M s i :=
  Iff.rfl

/-- **Unconditional soundness of partitioned Big-$M$**: for `p ≥ 0`, every partitioned Big-$M$
feasible decision on `P` is lower-partition feasible for `ineqScenarioSet G` on `P`. -/
theorem isLowerPartitionFeasible_of_isPartitionBigMFeasible (hp : ∀ s, 0 ≤ p s) {x : X}
    (hx : IsPartitionBigMFeasible Xset G p τ P M x) :
    IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x := by
  rcases hx with ⟨z, hxX, hz_bin, hz_le, hsum⟩
  refine (isLowerPartitionFeasible_iff_exists_binary_relaxed hp).mpr
    ⟨hxX, z, hz_bin, fun B hB hz1 ↦ mem_partFeasibleSet_ineqScenarioSet_iff.mpr
      fun s hsB i ↦ ?_, hsum⟩
  simpa only [hz1, sub_self, mul_zero] using hz_le B hB s hsB i

/-- **Completeness of partitioned Big-$M$ under `IsPartitionBigMBound`**: every lower-partition
feasible decision on `P` is partitioned Big-$M$ feasible when `IsPartitionBigMBound` holds. -/
theorem isPartitionBigMFeasible_of_isLowerPartitionFeasible
    (hM : IsPartitionBigMBound Xset G p τ P M) {x : X}
    (hx : IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x) :
    IsPartitionBigMFeasible Xset G p τ P M x := by
  obtain ⟨hxX, z, hz_bin, hz_iff, hsum⟩ := isLowerPartitionFeasible_iff_exists_binary.mp hx
  refine ⟨z, hxX, hz_bin, fun B hB s hsB i ↦ ?_, hsum⟩
  rcases (Optimization.isBinary_iff _).mp (hz_bin B hB) with hz0 | hz1
  · simpa only [hz0, sub_zero, mul_one] using hM x hx s i
  · have hmem := mem_partFeasibleSet_ineqScenarioSet_iff.mp ((hz_iff B hB).mp hz1) s hsB i
    simpa only [hz1, sub_self, mul_zero] using hmem

/-- **Exactness of partitioned Big-$M$**: under `∀ s, 0 ≤ p s` and `IsPartitionBigMBound`,
`IsPartitionBigMFeasible` coincides with `IsLowerPartitionFeasible` for `ineqScenarioSet G`. -/
theorem isPartitionBigMFeasible_iff_isLowerPartitionFeasible (hp : ∀ s, 0 ≤ p s)
    (hM : IsPartitionBigMBound Xset G p τ P M) {x : X} :
    IsPartitionBigMFeasible Xset G p τ P M x ↔
      IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x :=
  ⟨isLowerPartitionFeasible_of_isPartitionBigMFeasible hp,
    isPartitionBigMFeasible_of_isLowerPartitionFeasible hM⟩

/-- **Optimal-value exactness of partitioned Big-$M$**: under `∀ s, 0 ≤ p s` and
`IsPartitionBigMBound`, `partitionBigMModelVal` equals `lowerPartitionVal` on `P`. -/
theorem partitionBigMModelVal_eq_lowerPartitionVal (f : X → ℝ) (hp : ∀ s, 0 ≤ p s)
    (hM : IsPartitionBigMBound Xset G p τ P M) :
    partitionBigMModelVal Xset f G p τ P M =
      lowerPartitionVal Xset f (ineqScenarioSet G) p τ P := by
  have heq : {x | IsPartitionBigMFeasible Xset G p τ P M x} =
      {x | IsLowerPartitionFeasible Xset (ineqScenarioSet G) p τ P x} :=
    Set.ext fun _ ↦ isPartitionBigMFeasible_iff_isLowerPartitionFeasible hp hM
  rw [partitionBigMModelVal_def, lowerPartitionVal_def, heq]
end PartitionBigMTheory
end PartitionBigM
end ScenarioBigM

/-! ### 2. Optimality and uniqueness predicates for JCC and partitioned models -/

section OptimalityPredicates
variable {S X : Type*} [Fintype S]

/-- Global optimality of `x : X` for the finite-support weighted JCC problem. -/
def IsWeightedJCCOptimal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (x : X) : Prop :=
  IsWeightedJCCFeasible Xset Xs p τ x ∧ ∀ y, IsWeightedJCCFeasible Xset Xs p τ y → f x ≤ f y

theorem isWeightedJCCOptimal_def {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
    {x : X} : IsWeightedJCCOptimal Xset f Xs p τ x ↔
      IsWeightedJCCFeasible Xset Xs p τ x ∧ ∀ y, IsWeightedJCCFeasible Xset Xs p τ y → f x ≤ f y :=
  Iff.rfl
@[simp, grind =]
theorem isWeightedJCCOptimal_iff {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ}
    {τ : ℝ} {x : X} : IsWeightedJCCOptimal Xset f Xs p τ x ↔
      IsWeightedJCCFeasible Xset Xs p τ x ∧ ∀ y, IsWeightedJCCFeasible Xset Xs p τ y → f x ≤ f y :=
  Iff.rfl

/-- An optimal weighted-JCC solution attains `weightedJCCVal`. -/
theorem IsWeightedJCCOptimal.weightedJCCVal_eq_coe {Xset : Set X} {f : X → ℝ} {Xs : S → Set X}
    {p : S → ℝ} {τ : ℝ} {x : X} (h : IsWeightedJCCOptimal Xset f Xs p τ x) :
    weightedJCCVal Xset f Xs p τ = (f x : WithTop ℝ) := weightedJCCVal_eq_coe_of_isMin h.1 h.2

section PartitionOptimality
variable [DecidableEq S]

/-- Global optimality of `x : X` for the lower-bound scenario-partitioned model on `P`. -/
def IsLowerPartitionOptimal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) : Prop :=
  IsLowerPartitionFeasible Xset Xs p τ P x ∧
    ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f x ≤ f y

/-- Unique global optimality of `x : X` for the lower-bound scenario-partitioned model on `P`. -/
def IsUniqueLowerPartitionOptimal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ)
    (τ : ℝ) (P : Finpartition (Finset.univ : Finset S)) (x : X) : Prop :=
  IsLowerPartitionOptimal Xset f Xs p τ P x ∧
    ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f y ≤ f x → y = x

/-- Global optimality of `x : X` for the upper-bound scenario-partitioned model on `P`. -/
def IsUpperPartitionOptimal (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) : Prop :=
  IsUpperPartitionFeasible Xset Xs p τ P x ∧
    ∀ y, IsUpperPartitionFeasible Xset Xs p τ P y → f x ≤ f y

section PartitionOptimalityTheory
variable {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
  {P : Finpartition (Finset.univ : Finset S)}

theorem isLowerPartitionOptimal_def {x : X} :
    IsLowerPartitionOptimal Xset f Xs p τ P x ↔ IsLowerPartitionFeasible Xset Xs p τ P x ∧
      ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f x ≤ f y := Iff.rfl
@[simp, grind =]
theorem isLowerPartitionOptimal_iff {x : X} :
    IsLowerPartitionOptimal Xset f Xs p τ P x ↔ IsLowerPartitionFeasible Xset Xs p τ P x ∧
      ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f x ≤ f y := Iff.rfl

/-- An optimal lower-partition solution on `P` attains `lowerPartitionVal`. -/
theorem IsLowerPartitionOptimal.lowerPartitionVal_eq_coe {x : X}
    (h : IsLowerPartitionOptimal Xset f Xs p τ P x) :
    lowerPartitionVal Xset f Xs p τ P = (f x : WithTop ℝ) :=
  lowerPartitionVal_eq_coe_of_isMin h.1 h.2

theorem isUniqueLowerPartitionOptimal_def {x : X} :
    IsUniqueLowerPartitionOptimal Xset f Xs p τ P x ↔ IsLowerPartitionOptimal Xset f Xs p τ P x ∧
      ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f y ≤ f x → y = x := Iff.rfl
@[simp, grind =]
theorem isUniqueLowerPartitionOptimal_iff {x : X} :
    IsUniqueLowerPartitionOptimal Xset f Xs p τ P x ↔ IsLowerPartitionOptimal Xset f Xs p τ P x ∧
      ∀ y, IsLowerPartitionFeasible Xset Xs p τ P y → f y ≤ f x → y = x := Iff.rfl

/-- Under `IsUniqueLowerPartitionOptimal`, every distinct feasible `y ≠ x` satisfies `f x < f y`. -/
theorem IsUniqueLowerPartitionOptimal.lt_of_isLowerPartitionFeasible_of_ne {x y : X}
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs p τ P x)
    (hy : IsLowerPartitionFeasible Xset Xs p τ P y) (hne : y ≠ x) : f x < f y :=
  lt_of_le_of_ne (hx.1.2 y hy) fun heq ↦ hne (hx.2 y hy heq.symm.le)

/-- Any optimal lower-partition solution `y` on `P` coincides with a unique optimal solution `x`. -/
theorem IsUniqueLowerPartitionOptimal.eq_of_isLowerPartitionOptimal {x y : X}
    (hx : IsUniqueLowerPartitionOptimal Xset f Xs p τ P x)
    (hy : IsLowerPartitionOptimal Xset f Xs p τ P y) : y = x :=
  hx.2 y hy.1 (hy.2 x hx.1.1)

theorem isUpperPartitionOptimal_def {x : X} :
    IsUpperPartitionOptimal Xset f Xs p τ P x ↔ IsUpperPartitionFeasible Xset Xs p τ P x ∧
      ∀ y, IsUpperPartitionFeasible Xset Xs p τ P y → f x ≤ f y := Iff.rfl
@[simp, grind =]
theorem isUpperPartitionOptimal_iff {x : X} :
    IsUpperPartitionOptimal Xset f Xs p τ P x ↔ IsUpperPartitionFeasible Xset Xs p τ P x ∧
      ∀ y, IsUpperPartitionFeasible Xset Xs p τ P y → f x ≤ f y := Iff.rfl

/-- An optimal upper-partition solution on `P` attains `upperPartitionVal`. -/
theorem IsUpperPartitionOptimal.upperPartitionVal_eq_coe {x : X}
    (h : IsUpperPartitionOptimal Xset f Xs p τ P x) :
    upperPartitionVal Xset f Xs p τ P = (f x : WithTop ℝ) :=
  upperPartitionVal_eq_coe_of_isMin h.1 h.2
end PartitionOptimalityTheory
end PartitionOptimality
end OptimalityPredicates

/-! ### 3. Adaptive Partitioning Method (APM) bounds, optimality gap, and finite termination -/

section AdaptivePartitioningMethod
variable {S X : Type*} [Fintype S] [DecidableEq S]

section APMBoundsAndCertificates
variable {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ ε : ℝ}
  {P PL PU : Finpartition (Finset.univ : Finset S)}

/-- **Pointwise lower-to-JCC sandwich**: for `p ≥ 0` summing to `1`, any lower-partition optimal
`xL` on `P` bounds below the objective of every JCC-feasible `xU`. -/
theorem IsLowerPartitionOptimal.le_of_isWeightedJCCFeasible (hp : ∀ s, 0 ≤ p s)
    (hsum : ∑ s, p s = 1) {xL xU : X} (hxL : IsLowerPartitionOptimal Xset f Xs p τ P xL)
    (hxU : IsWeightedJCCFeasible Xset Xs p τ xU) : f xL ≤ f xU :=
  hxL.2 xU (isLowerPartitionFeasible_of_isWeightedJCCFeasible hp hsum P hxU)

/-- **Pointwise two-sided partition sandwich**: for `p ≥ 0` summing to `1`, any lower-partition
optimal `xL` on `PL` bounds below every upper-partition feasible `xU` on `PU`. -/
theorem IsLowerPartitionOptimal.le_of_isUpperPartitionFeasible (hp : ∀ s, 0 ≤ p s)
    (hsum : ∑ s, p s = 1) {xL xU : X} (hxL : IsLowerPartitionOptimal Xset f Xs p τ PL xL)
    (hxU : IsUpperPartitionFeasible Xset Xs p τ PU xU) : f xL ≤ f xU :=
  hxL.le_of_isWeightedJCCFeasible hp hsum (isWeightedJCCFeasible_of_isUpperPartitionFeasible hp hxU)

/-- **Extended-real two-sided partition sandwich**: for `p ≥ 0` summing to `1` and boundedness
below on the lower-partition feasible set of `P`,
`lowerPartitionVal ≤ weightedJCCVal ≤ upperPartitionVal`. -/
theorem lowerPartitionVal_le_upperPartitionVal (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    (P : Finpartition (Finset.univ : Finset S))
    (hbdd : BddBelow (f '' {x | IsLowerPartitionFeasible Xset Xs p τ P x})) :
    lowerPartitionVal Xset f Xs p τ P ≤ weightedJCCVal Xset f Xs p τ ∧
      weightedJCCVal Xset f Xs p τ ≤ upperPartitionVal Xset f Xs p τ P :=
  ⟨lowerPartitionVal_le_weightedJCCVal hp hsum P hbdd,
    weightedJCCVal_le_upperPartitionVal hp P (hbdd.mono (Set.image_mono fun _ hx ↦
      isLowerPartitionFeasible_of_isWeightedJCCFeasible hp hsum P hx))⟩

/-- **Zero-gap optimality certificate**: for `p ≥ 0` summing to `1`, if `xL` is lower-partition
optimal on `P`, `xU` is JCC-feasible, and `f xU ≤ f xL`, then `xU` is JCC-optimal. -/
theorem isWeightedJCCOptimal_of_le_lowerPartitionOptimal (hp : ∀ s, 0 ≤ p s)
    (hsum : ∑ s, p s = 1) {xL xU : X} (hxL : IsLowerPartitionOptimal Xset f Xs p τ P xL)
    (hxU : IsWeightedJCCFeasible Xset Xs p τ xU) (hgap : f xU ≤ f xL) :
    IsWeightedJCCOptimal Xset f Xs p τ xU :=
  ⟨hxU, fun _ hy ↦ hgap.trans (hxL.le_of_isWeightedJCCFeasible hp hsum hy)⟩

/-- A lower-partition optimal solution `x` on `P` that is JCC-feasible (for `p ≥ 0` summing to
`1`) is globally JCC-optimal. -/
theorem IsLowerPartitionOptimal.isWeightedJCCOptimal (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    {x : X} (hxL : IsLowerPartitionOptimal Xset f Xs p τ P x)
    (hxJCC : IsWeightedJCCFeasible Xset Xs p τ x) : IsWeightedJCCOptimal Xset f Xs p τ x :=
  isWeightedJCCOptimal_of_le_lowerPartitionOptimal hp hsum hxL hxJCC le_rfl

/-- **APM relative optimality-gap certificate (product form)**: for `p ≥ 0` summing to `1`, if
`xL` is lower-partition optimal on `P` and `f xU - f xL ≤ ε * |f xU|`, then
`f xU - ε * |f xU| ≤ f y` for every JCC-feasible `y`. -/
theorem le_of_sub_le_mul_abs_of_isLowerPartitionOptimal (hp : ∀ s, 0 ≤ p s)
    (hsum : ∑ s, p s = 1) {xL xU y : X} (hxL : IsLowerPartitionOptimal Xset f Xs p τ P xL)
    (hgap : f xU - f xL ≤ ε * |f xU|) (hy : IsWeightedJCCFeasible Xset Xs p τ y) :
    f xU - ε * |f xU| ≤ f y := by linarith [hxL.le_of_isWeightedJCCFeasible hp hsum hy]

/-- **APM relative optimality-gap certificate (quotient form)**: when `f xU ≠ 0` and
`(f xU - f xL) / |f xU| ≤ ε`, every JCC-feasible `y` satisfies `f xU - ε * |f xU| ≤ f y`. -/
theorem le_of_div_abs_le_of_isLowerPartitionOptimal (hp : ∀ s, 0 ≤ p s) (hsum : ∑ s, p s = 1)
    {xL xU y : X} (hxL : IsLowerPartitionOptimal Xset f Xs p τ P xL) (hne : f xU ≠ 0)
    (hgap : (f xU - f xL) / |f xU| ≤ ε) (hy : IsWeightedJCCFeasible Xset Xs p τ y) :
    f xU - ε * |f xU| ≤ f y :=
  le_of_sub_le_mul_abs_of_isLowerPartitionOptimal hp hsum hxL
    ((div_le_iff₀ (abs_pos.mpr hne)).mp hgap) hy
end APMBoundsAndCertificates

/-- Every finite partition `Q` of `Finset.univ : Finset S` has at most `Fintype.card S` parts. -/
theorem card_parts_le_card_univ (Q : Finpartition (Finset.univ : Finset S)) :
    #Q.parts ≤ Fintype.card S :=
  (Finpartition.card_mono bot_le).trans_eq ((Finpartition.card_bot _).trans Finset.card_univ)

/-- A finite partition `P` of `Finset.univ : Finset S` with `Fintype.card S` parts equals `⊥`. -/
theorem eq_bot_of_card_parts_eq_card {P : Finpartition (Finset.univ : Finset S)}
    (hcard : #P.parts = Fintype.card S) : P = ⊥ := by
  by_contra hne
  have hlt := Finpartition.bot_lt_iff_card_parts_lt.mp (lt_of_le_of_ne bot_le (Ne.symm hne))
  rw [Finset.card_univ] at hlt; omega

/-- When `∑ s, p s = 1` and `#P.parts = Fintype.card S`, `IsLowerPartitionOptimal` on `P`
coincides with `IsWeightedJCCOptimal`. -/
theorem isLowerPartitionOptimal_iff_isWeightedJCCOptimal_of_card_parts_eq {Xset : Set X}
    {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} (hsum : ∑ s, p s = 1) {τ : ℝ}
    {P : Finpartition (Finset.univ : Finset S)} (hcard : #P.parts = Fintype.card S) {x : X} :
    IsLowerPartitionOptimal Xset f Xs p τ P x ↔ IsWeightedJCCOptimal Xset f Xs p τ x := by
  obtain rfl := eq_bot_of_card_parts_eq_card hcard
  simp only [isLowerPartitionOptimal_iff, isWeightedJCCOptimal_iff,
    isLowerPartitionFeasible_bot_iff hsum]

/-- When `∑ s, p s = 1` and `#P.parts = Fintype.card S`, `lowerPartitionVal` equals
`weightedJCCVal`. -/
theorem lowerPartitionVal_eq_weightedJCCVal_of_card_parts_eq (Xset : Set X) (f : X → ℝ)
    (Xs : S → Set X) {p : S → ℝ} (hsum : ∑ s, p s = 1) (τ : ℝ)
    {P : Finpartition (Finset.univ : Finset S)} (hcard : #P.parts = Fintype.card S) :
    lowerPartitionVal Xset f Xs p τ P = weightedJCCVal Xset f Xs p τ := by
  rw [eq_bot_of_card_parts_eq_card hcard, lowerPartitionVal_bot Xset f Xs hsum τ]

/-- When `#P.parts = Fintype.card S`, `upperPartitionVal` equals `weightedJCCVal`. -/
theorem upperPartitionVal_eq_weightedJCCVal_of_card_parts_eq (Xset : Set X) (f : X → ℝ)
    (Xs : S → Set X) (p : S → ℝ) (τ : ℝ) {P : Finpartition (Finset.univ : Finset S)}
    (hcard : #P.parts = Fintype.card S) :
    upperPartitionVal Xset f Xs p τ P = weightedJCCVal Xset f Xs p τ := by
  rw [eq_bot_of_card_parts_eq_card hcard, upperPartitionVal_bot]

/-- Under strict part-count growth `#(P j).parts < #(P (j + 1)).parts` for `j < k`,
`#(P 0).parts + k ≤ #(P k).parts`. -/
theorem card_parts_add_le_of_strict_step {P : ℕ → Finpartition (Finset.univ : Finset S)} {k : ℕ}
    (hstep : ∀ j < k, #(P j).parts < #(P (j + 1)).parts) : #(P 0).parts + k ≤ #(P k).parts := by
  induction k with
  | zero => simp
  | succ n ih =>
    have hprev := ih fun j hj ↦ hstep j (Nat.lt_succ_of_lt hj)
    have hlast := hstep n (Nat.lt_succ_self n); omega

/-- **Worst-case APM iteration bound**: any strictly growing partition sequence on `S` performs at
most `Fintype.card S - #(P 0).parts` iterations. -/
theorem iteration_le_card_sub_card_parts {P : ℕ → Finpartition (Finset.univ : Finset S)} {k : ℕ}
    (hstep : ∀ j < k, #(P j).parts < #(P (j + 1)).parts) : k ≤ Fintype.card S - #(P 0).parts := by
  have hgrow := card_parts_add_le_of_strict_step hstep
  have hcap := card_parts_le_card_univ (P k); omega

/-- At `k = Fintype.card S - #(P 0).parts` along a strictly growing partition sequence,
`P k = ⊥`. -/
theorem eq_bot_at_max_iterations {P : ℕ → Finpartition (Finset.univ : Finset S)} {k : ℕ}
    (hstep : ∀ j < k, #(P j).parts < #(P (j + 1)).parts)
    (hk : k = Fintype.card S - #(P 0).parts) : P k = ⊥ := by
  have h0 := card_parts_le_card_univ (P 0)
  have hgrow := card_parts_add_le_of_strict_step hstep
  have hcap := card_parts_le_card_univ (P k)
  exact eq_bot_of_card_parts_eq_card (by omega)

/-- At `k = Fintype.card S - #(P 0).parts` along a strictly growing partition sequence,
`lowerPartitionVal` recovers `weightedJCCVal` whenever `∑ s, p s = 1`. -/
theorem lowerPartitionVal_at_max_iterations (Xset : Set X) (f : X → ℝ) (Xs : S → Set X)
    {p : S → ℝ} (hsum : ∑ s, p s = 1) (τ : ℝ)
    {P : ℕ → Finpartition (Finset.univ : Finset S)} {k : ℕ}
    (hstep : ∀ j < k, #(P j).parts < #(P (j + 1)).parts)
    (hk : k = Fintype.card S - #(P 0).parts) :
    lowerPartitionVal Xset f Xs p τ (P k) = weightedJCCVal Xset f Xs p τ := by
  rw [eq_bot_at_max_iterations hstep hk, lowerPartitionVal_bot Xset f Xs hsum τ]

/-- At `k = Fintype.card S - #(P 0).parts` along a strictly growing partition sequence,
`upperPartitionVal` recovers `weightedJCCVal`. -/
theorem upperPartitionVal_at_max_iterations (Xset : Set X) (f : X → ℝ) (Xs : S → Set X)
    (p : S → ℝ) (τ : ℝ) {P : ℕ → Finpartition (Finset.univ : Finset S)} {k : ℕ}
    (hstep : ∀ j < k, #(P j).parts < #(P (j + 1)).parts)
    (hk : k = Fintype.card S - #(P 0).parts) :
    upperPartitionVal Xset f Xs p τ (P k) = weightedJCCVal Xset f Xs p τ := by
  rw [eq_bot_at_max_iterations hstep hk, upperPartitionVal_bot]
end AdaptivePartitioningMethod

/-! ### 4. Shared definitions for refinements and mergers -/

section RefinementsAndMergers

section NewParts
variable {S : Type*} [DecidableEq S] {A : Finset S}

/-- The finset `Q.parts \ P.parts` of blocks belonging to `Q` that do not belong to `P`. -/
def newParts (P Q : Finpartition A) : Finset (Finset S) := Q.parts \ P.parts

theorem newParts_def (P Q : Finpartition A) : newParts P Q = Q.parts \ P.parts := rfl
@[simp, grind =]
theorem mem_newParts_iff {P Q : Finpartition A} {B : Finset S} :
    B ∈ newParts P Q ↔ B ∈ Q.parts ∧ B ∉ P.parts := Finset.mem_sdiff
@[simp]
theorem newParts_self (P : Finpartition A) : newParts P P = ∅ := Finset.sdiff_self _

/-- Every block in `newParts P Q` is a part of `Q`. -/
theorem newParts_subset_parts (P Q : Finpartition A) : newParts P Q ⊆ Q.parts :=
  Finset.sdiff_subset
end NewParts

section RefinementExtraSizeAndDeltaRegion
variable {S X : Type*} [Fintype S] [DecidableEq S]

/-- Minimal part-count increment `μ = ⌊τ * Fintype.card S⌋₊ + 1 - #(infeasibleParts Xs P x)`
required for a refinement of `P` to exclude `x` under equiprobable scenario weights. -/
noncomputable def refinementExtraSize (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) : ℕ :=
  ⌊τ * Fintype.card S⌋₊ + 1 - #(infeasibleParts Xs P x)

/-- Sublevel region `{x ∈ Xset | (f x : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs p τ P}`. -/
def objSublevelRegion (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (p : S → ℝ) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) : Set X :=
  {x ∈ Xset | (f x : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs p τ P}

/-- Repaired `δ`-feasible region of `objSublevelRegion` under equiprobable scenario weights,
requiring at least `#P.parts - ⌊τ * Fintype.card S⌋ - δ` satisfied blocks of `P`. -/
def deltaFeasibleRegion (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (δ : ℕ) : Set X :=
  {x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight S) τ P |
    (#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ - (δ : ℤ) ≤ (#(feasibleParts Xs P x) : ℤ)}

/-- Literal `δ`-feasible region formula using `⌊τ * #P.parts⌋` instead of `⌊τ * Fintype.card S⌋`. -/
def paperLiteralDeltaFeasibleRegion (Xset : Set X) (f : X → ℝ) (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (δ : ℕ) : Set X :=
  {x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight S) τ P |
    (#P.parts : ℤ) - ⌊τ * (#P.parts : ℝ)⌋ - (δ : ℤ) ≤ (#(feasibleParts Xs P x) : ℤ)}

section ExtraSizeAndDeltaTheory
variable {Xset : Set X} {f : X → ℝ} {Xs : S → Set X} {p : S → ℝ} {τ : ℝ}
  {P : Finpartition (Finset.univ : Finset S)}

theorem refinementExtraSize_def {x : X} :
    refinementExtraSize Xs τ P x = ⌊τ * Fintype.card S⌋₊ + 1 - #(infeasibleParts Xs P x) := rfl
@[simp, grind =]
theorem refinementExtraSize_apply (Xs : S → Set X) (τ : ℝ)
    (P : Finpartition (Finset.univ : Finset S)) (x : X) :
    refinementExtraSize Xs τ P x = ⌊τ * Fintype.card S⌋₊ + 1 - #(infeasibleParts Xs P x) := rfl

private lemma card_infeasibleParts_le_floor_of_uniform {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hτ : 0 ≤ τ) :
    #(infeasibleParts Xs P x) ≤ ⌊τ * Fintype.card S⌋₊ := by
  by_cases hS : Nonempty S
  · exact ((isLowerPartitionFeasible_uniform_iff hτ).mp hx).2
  · have hparts : P.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr
      (Finset.univ_eq_empty_iff.mpr (not_nonempty_iff.mp hS))
    have hempty : infeasibleParts Xs P x = ∅ := by ext B; simp [hparts]
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Under equiprobable lower-partition feasibility on `P` and `0 ≤ τ`,
`0 < refinementExtraSize Xs τ P x`. -/
theorem refinementExtraSize_pos {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hτ : 0 ≤ τ) :
    0 < refinementExtraSize Xs τ P x := by
  have hle := card_infeasibleParts_le_floor_of_uniform hx hτ
  rw [refinementExtraSize_apply]; omega

/-- Under equiprobable lower-partition feasibility on `P` and `0 ≤ τ`,
`#(infeasibleParts Xs P x) + refinementExtraSize Xs τ P x = ⌊τ * Fintype.card S⌋₊ + 1`. -/
theorem card_infeasibleParts_add_refinementExtraSize {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hτ : 0 ≤ τ) :
    #(infeasibleParts Xs P x) + refinementExtraSize Xs τ P x = ⌊τ * Fintype.card S⌋₊ + 1 := by
  have hle := card_infeasibleParts_le_floor_of_uniform hx hτ
  rw [refinementExtraSize_apply]; omega

/-- Under equiprobable lower-partition feasibility on `P` and `0 ≤ τ`,
`#P.parts + refinementExtraSize Xs τ P x = #(feasibleParts Xs P x) + ⌊τ * Fintype.card S⌋₊ + 1`. -/
theorem card_parts_add_refinementExtraSize {x : X}
    (hx : IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x) (hτ : 0 ≤ τ) :
    #P.parts + refinementExtraSize Xs τ P x =
      #(feasibleParts Xs P x) + ⌊τ * Fintype.card S⌋₊ + 1 := by
  have htot := card_feasibleParts_add_card_infeasibleParts Xs P x
  have hinf := card_infeasibleParts_add_refinementExtraSize hx hτ; omega

theorem objSublevelRegion_def : objSublevelRegion Xset f Xs p τ P =
    {x ∈ Xset | (f x : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs p τ P} := rfl
@[simp, grind =]
theorem mem_objSublevelRegion_iff {x : X} : x ∈ objSublevelRegion Xset f Xs p τ P ↔
    x ∈ Xset ∧ (f x : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs p τ P := Iff.rfl

theorem deltaFeasibleRegion_def {δ : ℕ} : deltaFeasibleRegion Xset f Xs τ P δ =
    {x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight S) τ P |
      (#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ - (δ : ℤ) ≤ (#(feasibleParts Xs P x) : ℤ)} := rfl
@[simp, grind =]
theorem mem_deltaFeasibleRegion_iff {δ : ℕ} {x : X} :
    x ∈ deltaFeasibleRegion Xset f Xs τ P δ ↔
      x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight S) τ P ∧
        (#P.parts : ℤ) - ⌊τ * Fintype.card S⌋ - (δ : ℤ) ≤ (#(feasibleParts Xs P x) : ℤ) := Iff.rfl

/-- Increasing the relaxation slack `δ₁ ≤ δ₂` enlarges `deltaFeasibleRegion`. -/
theorem deltaFeasibleRegion_mono {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂) :
    deltaFeasibleRegion Xset f Xs τ P δ₁ ⊆ deltaFeasibleRegion Xset f Xs τ P δ₂ := by
  intro x hx; rw [mem_deltaFeasibleRegion_iff] at hx ⊢; exact ⟨hx.1, by omega⟩

/-- At `δ = 0`, `deltaFeasibleRegion` on nonempty `S` with `0 ≤ τ` consists precisely of
equiprobable lower-partition feasible decisions in `objSublevelRegion`. -/
theorem mem_deltaFeasibleRegion_zero_iff [Nonempty S] (hτ : 0 ≤ τ) {x : X} :
    x ∈ deltaFeasibleRegion Xset f Xs τ P 0 ↔
      IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight S) τ P x ∧
        (f x : WithTop ℝ) ≤ lowerPartitionVal Xset f Xs (uniformScenarioWeight S) τ P := by
  rw [mem_deltaFeasibleRegion_iff, mem_objSublevelRegion_iff,
    isLowerPartitionFeasible_uniform_iff_card_feasibleParts hτ, Nat.cast_zero, sub_zero]; tauto

theorem paperLiteralDeltaFeasibleRegion_def {δ : ℕ} :
    paperLiteralDeltaFeasibleRegion Xset f Xs τ P δ =
      {x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight S) τ P |
        (#P.parts : ℤ) - ⌊τ * (#P.parts : ℝ)⌋ - (δ : ℤ) ≤ (#(feasibleParts Xs P x) : ℤ)} := rfl
@[simp, grind =]
theorem mem_paperLiteralDeltaFeasibleRegion_iff {δ : ℕ} {x : X} :
    x ∈ paperLiteralDeltaFeasibleRegion Xset f Xs τ P δ ↔
      x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight S) τ P ∧
        (#P.parts : ℤ) - ⌊τ * (#P.parts : ℝ)⌋ - (δ : ℤ) ≤ (#(feasibleParts Xs P x) : ℤ) := Iff.rfl

/-- Increasing `δ₁ ≤ δ₂` enlarges `paperLiteralDeltaFeasibleRegion`. -/
theorem paperLiteralDeltaFeasibleRegion_mono {δ₁ δ₂ : ℕ} (hδ : δ₁ ≤ δ₂) :
    paperLiteralDeltaFeasibleRegion Xset f Xs τ P δ₁ ⊆
      paperLiteralDeltaFeasibleRegion Xset f Xs τ P δ₂ := by
  intro x hx; rw [mem_paperLiteralDeltaFeasibleRegion_iff] at hx ⊢; exact ⟨hx.1, by omega⟩

/-- On the singleton partition `⊥`, `paperLiteralDeltaFeasibleRegion` equals
`deltaFeasibleRegion`. -/
theorem paperLiteralDeltaFeasibleRegion_bot_eq_deltaFeasibleRegion (Xset : Set X) (f : X → ℝ)
    (Xs : S → Set X) (τ : ℝ) (δ : ℕ) :
    paperLiteralDeltaFeasibleRegion Xset f Xs τ ⊥ δ = deltaFeasibleRegion Xset f Xs τ ⊥ δ := by
  have hcard : #(⊥ : Finpartition (Finset.univ : Finset S)).parts = Fintype.card S :=
    (Finpartition.card_bot _).trans Finset.card_univ
  ext x; simp only [mem_paperLiteralDeltaFeasibleRegion_iff, mem_deltaFeasibleRegion_iff, hcard]
end ExtraSizeAndDeltaTheory
end RefinementExtraSizeAndDeltaRegion
end RefinementsAndMergers

/-! ### 5. Non-vacuity and non-tautology witnesses on `Fin 3` and `Fin 2 → ℝ` -/

section Witnesses

private def witnessCone : Set (Fin 2 → ℝ) := {x | 0 ≤ x 0 ∧ 0 ≤ x 1}
private def witnessObj (x : Fin 2 → ℝ) : ℝ := x 0 + x 1
private def witnessThresh : Fin 3 → ℝ | 0 => 1 | 1 => 2 | 2 => 3
private def witnessRes (s : Fin 3) (x : Fin 2 → ℝ) (i : Fin 2) : ℝ := witnessThresh s - x i
private def witnessPart : Finpartition (Finset.univ : Finset (Fin 3)) :=
  Finpartition.ker fun s : Fin 3 ↦ decide (s = 0)

private lemma parts_witnessPart : witnessPart.parts = {{0}, {1, 2}} := by
  ext B; rw [witnessPart, Finpartition.mem_parts_ker_iff]; decide +revert
private lemma card_parts_witnessPart : #witnessPart.parts = 2 := by rw [parts_witnessPart]; decide

private lemma mem_ineqScenarioSet_witnessRes_iff {s : Fin 3} {x : Fin 2 → ℝ} :
    x ∈ ineqScenarioSet witnessRes s ↔ witnessThresh s ≤ x 0 ∧ witnessThresh s ≤ x 1 := by
  rw [mem_ineqScenarioSet_iff]
  refine ⟨fun h ↦ ⟨by have h0 := h 0; dsimp [witnessRes] at h0; linarith,
    by have h1 := h 1; dsimp [witnessRes] at h1; linarith⟩, fun ⟨h0, h1⟩ i ↦ ?_⟩
  fin_cases i <;> dsimp [witnessRes] <;> linarith

private lemma floor_nat_one_third_three : ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋₊ = 1 := by
  have h : (1 / 3 : ℝ) * Fintype.card (Fin 3) = 1 := by norm_num [Fintype.card_fin]
  rw [h, Nat.floor_one]
private lemma floor_int_one_third_three : ⌊(1 / 3 : ℝ) * Fintype.card (Fin 3)⌋ = 1 := by
  have h : (1 / 3 : ℝ) * Fintype.card (Fin 3) = 1 := by norm_num [Fintype.card_fin]
  rw [h, Int.floor_one]

private lemma le_of_isWeightedJCCFeasible_witness {x : Fin 2 → ℝ}
    (hx : IsWeightedJCCFeasible witnessCone (ineqScenarioSet witnessRes)
      (uniformScenarioWeight (Fin 3)) (1 / 3) x) : 2 ≤ x 0 ∧ 2 ≤ x 1 := by
  obtain ⟨_, hcard⟩ := (isWeightedJCCFeasible_uniform_iff (by norm_num)).mp hx
  rw [floor_nat_one_third_three] at hcard; by_contra hnot
  have h1 : (1 : Fin 3) ∈ infeasibleScenarios (ineqScenarioSet witnessRes) x := by
    rw [mem_infeasibleScenarios_iff, mem_ineqScenarioSet_witnessRes_iff]; exact hnot
  have h2 : (2 : Fin 3) ∈ infeasibleScenarios (ineqScenarioSet witnessRes) x := by
    rw [mem_infeasibleScenarios_iff, mem_ineqScenarioSet_witnessRes_iff]
    dsimp [witnessThresh]; exact fun ⟨a, b⟩ ↦ hnot ⟨by linarith, by linarith⟩
  exact absurd (Finset.one_lt_card.mpr ⟨1, h1, 2, h2, by decide⟩) (by omega)

private lemma isWeightedJCCFeasible_witness_of_le {x : Fin 2 → ℝ} (hx0 : 2 ≤ x 0)
    (hx1 : 2 ≤ x 1) : IsWeightedJCCFeasible witnessCone (ineqScenarioSet witnessRes)
      (uniformScenarioWeight (Fin 3)) (1 / 3) x := by
  rw [isWeightedJCCFeasible_uniform_iff (by norm_num), floor_nat_one_third_three]
  refine ⟨⟨by linarith, by linarith⟩, Finset.card_le_one.mpr fun s hs t ht ↦ ?_⟩
  have h2 : ∀ u ∈ infeasibleScenarios (ineqScenarioSet witnessRes) x, u = 2 := fun u hu ↦ by
    have hnu := mem_ineqScenarioSet_witnessRes_iff.not.mp (mem_infeasibleScenarios_iff.mp hu)
    fin_cases u <;> dsimp [witnessThresh] at hnu
    · exact (hnu ⟨by linarith, by linarith⟩).elim
    · exact (hnu ⟨hx0, hx1⟩).elim
    · rfl
  exact (h2 s hs).trans (h2 t ht).symm

private lemma le_of_isLowerPartitionFeasible_witness {x : Fin 2 → ℝ}
    (hx : IsLowerPartitionFeasible witnessCone (ineqScenarioSet witnessRes)
      (uniformScenarioWeight (Fin 3)) (1 / 3) witnessPart x) : 1 ≤ x 0 ∧ 1 ≤ x 1 := by
  obtain ⟨_, hcard⟩ := (isLowerPartitionFeasible_uniform_iff (by norm_num)).mp hx
  rw [floor_nat_one_third_three] at hcard; by_contra hnot
  have h0 : ({0} : Finset (Fin 3)) ∈
      infeasibleParts (ineqScenarioSet witnessRes) witnessPart x := by
    rw [mem_infeasibleParts_iff, parts_witnessPart]
    exact ⟨by decide, fun hxP ↦ hnot (by simpa only [witnessThresh] using
      mem_ineqScenarioSet_witnessRes_iff.mp (mem_partFeasibleSet_iff.mp hxP 0 (by decide)))⟩
  have h12 : ({1, 2} : Finset (Fin 3)) ∈
      infeasibleParts (ineqScenarioSet witnessRes) witnessPart x := by
    rw [mem_infeasibleParts_iff, parts_witnessPart]
    refine ⟨by decide, fun hxP ↦ hnot ?_⟩
    obtain ⟨a, b⟩ := mem_ineqScenarioSet_witnessRes_iff.mp
      (mem_partFeasibleSet_iff.mp hxP 1 (by decide))
    dsimp [witnessThresh] at a b; exact ⟨by linarith, by linarith⟩
  exact absurd (Finset.one_lt_card.mpr ⟨{0}, h0, {1, 2}, h12, by decide⟩) (by omega)

private lemma isLowerPartitionFeasible_witness_of_le {x : Fin 2 → ℝ} (hx0 : 1 ≤ x 0)
    (hx1 : 1 ≤ x 1) : IsLowerPartitionFeasible witnessCone (ineqScenarioSet witnessRes)
      (uniformScenarioWeight (Fin 3)) (1 / 3) witnessPart x := by
  rw [isLowerPartitionFeasible_uniform_iff (by norm_num), floor_nat_one_third_three]
  have hnot0 : ({0} : Finset (Fin 3)) ∉
      infeasibleParts (ineqScenarioSet witnessRes) witnessPart x := by
    rw [mem_infeasibleParts_iff]; rintro ⟨_, hnot⟩
    refine hnot (mem_partFeasibleSet_iff.mpr fun s hs ↦ ?_)
    obtain rfl : s = 0 := Finset.mem_singleton.mp hs
    exact mem_ineqScenarioSet_witnessRes_iff.mpr ⟨hx0, hx1⟩
  refine ⟨⟨by linarith, by linarith⟩, Finset.card_le_one.mpr fun B₁ h₁ B₂ h₂ ↦ ?_⟩
  have h12 : ∀ B ∈ infeasibleParts (ineqScenarioSet witnessRes) witnessPart x, B = {1, 2} :=
    fun B hB ↦ by
      rcases Finset.mem_insert.mp (parts_witnessPart ▸ (mem_infeasibleParts_iff.mp hB).1) with
        rfl | hB'
      · exact (hnot0 hB).elim
      · exact Finset.mem_singleton.mp hB'
  exact (h12 B₁ h₁).trans (h12 B₂ h₂).symm

private lemma isJCCBigMBound_one : IsJCCBigMBound witnessCone witnessRes
    (uniformScenarioWeight (Fin 3)) (1 / 3) (fun _ _ ↦ (1 : ℝ)) := by
  rw [isJCCBigMBound_iff]; intro x hx s i
  obtain ⟨hx0, hx1⟩ := le_of_isWeightedJCCFeasible_witness hx
  have hs3 : witnessThresh s ≤ 3 := by fin_cases s <;> norm_num [witnessThresh]
  fin_cases i <;> dsimp [witnessRes] <;> linarith

private lemma isPartitionBigMBound_two : IsPartitionBigMBound witnessCone witnessRes
    (uniformScenarioWeight (Fin 3)) (1 / 3) witnessPart (fun _ _ ↦ (2 : ℝ)) := by
  rw [isPartitionBigMBound_iff]; intro x hx s i
  obtain ⟨hx0, hx1⟩ := le_of_isLowerPartitionFeasible_witness hx
  have hs3 : witnessThresh s ≤ 3 := by fin_cases s <;> norm_num [witnessThresh]
  fin_cases i <;> dsimp [witnessRes] <;> linarith

private lemma isUniqueLowerPartitionOptimal_ones : IsUniqueLowerPartitionOptimal witnessCone
    witnessObj (ineqScenarioSet witnessRes) (uniformScenarioWeight (Fin 3)) (1 / 3) witnessPart
    (fun _ ↦ 1) := by
  refine ⟨⟨isLowerPartitionFeasible_witness_of_le le_rfl le_rfl, fun y hy ↦ ?_⟩, fun y hy hfy ↦ ?_⟩
  · obtain ⟨hy0, hy1⟩ := le_of_isLowerPartitionFeasible_witness hy; dsimp [witnessObj]; linarith
  · obtain ⟨hy0, hy1⟩ := le_of_isLowerPartitionFeasible_witness hy
    dsimp [witnessObj] at hfy; funext i; fin_cases i <;> dsimp <;> linarith

/-- Positive witness for `IsJCCBigMBound` on `Fin 3` scenarios and `Fin 2 → ℝ` decisions. -/
theorem exists_isJCCBigMBound_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (M : Fin 3 → Fin 2 → ℝ), IsJCCBigMBound Xset G p τ M :=
  ⟨witnessCone, witnessRes, uniformScenarioWeight (Fin 3), 1 / 3, fun _ _ ↦ 1, isJCCBigMBound_one⟩

/-- Negative witness for `IsJCCBigMBound` on `Fin 3` scenarios and `Fin 2 → ℝ` decisions. -/
theorem exists_not_isJCCBigMBound_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (M : Fin 3 → Fin 2 → ℝ), ¬ IsJCCBigMBound Xset G p τ M := by
  refine ⟨witnessCone, witnessRes, uniformScenarioWeight (Fin 3), 1 / 3, fun _ _ ↦ 0, fun h ↦ ?_⟩
  have hle := h (fun _ ↦ 2) (isWeightedJCCFeasible_witness_of_le le_rfl le_rfl) 2 0
  dsimp [witnessRes, witnessThresh] at hle; linarith

/-- Positive witness for `IsScenarioBigMFeasible` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_isScenarioBigMFeasible_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (M : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ), IsScenarioBigMFeasible Xset G p τ M x :=
  ⟨witnessCone, witnessRes, uniformScenarioWeight (Fin 3), 1 / 3, fun _ _ ↦ 1, fun _ ↦ 2,
    isScenarioBigMFeasible_of_isWeightedJCCFeasible isJCCBigMBound_one
      (isWeightedJCCFeasible_witness_of_le le_rfl le_rfl)⟩

/-- Negative witness for `IsScenarioBigMFeasible` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_not_isScenarioBigMFeasible_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (M : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ), x ∈ Xset ∧ ¬ IsScenarioBigMFeasible Xset G p τ M x :=
  ⟨witnessCone, witnessRes, uniformScenarioWeight (Fin 3), 1 / 3, fun _ _ ↦ 1, fun _ ↦ 1,
    ⟨zero_le_one, zero_le_one⟩, fun h ↦ by linarith [(le_of_isWeightedJCCFeasible_witness
      (isWeightedJCCFeasible_of_isScenarioBigMFeasible uniformScenarioWeight_nonneg h)).1]⟩

/-- Positive witness for `IsPartitionBigMFeasible` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_isPartitionBigMFeasible_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (M : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ),
      IsPartitionBigMFeasible Xset G p τ P M x :=
  ⟨witnessCone, witnessRes, uniformScenarioWeight (Fin 3), 1 / 3, witnessPart, fun _ _ ↦ 2,
    fun _ ↦ 1, isPartitionBigMFeasible_of_isLowerPartitionFeasible isPartitionBigMBound_two
      (isLowerPartitionFeasible_witness_of_le le_rfl le_rfl)⟩

/-- Negative witness for `IsPartitionBigMFeasible` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_not_isPartitionBigMFeasible_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (G : Fin 3 → (Fin 2 → ℝ) → Fin 2 → ℝ) (p : Fin 3 → ℝ) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (M : Fin 3 → Fin 2 → ℝ) (x : Fin 2 → ℝ),
      x ∈ Xset ∧ ¬ IsPartitionBigMFeasible Xset G p τ P M x :=
  ⟨witnessCone, witnessRes, uniformScenarioWeight (Fin 3), 1 / 3, witnessPart, fun _ _ ↦ 2,
    fun _ ↦ 0, ⟨le_rfl, le_rfl⟩, fun h ↦ by linarith [(le_of_isLowerPartitionFeasible_witness
      (isLowerPartitionFeasible_of_isPartitionBigMFeasible uniformScenarioWeight_nonneg h)).1]⟩

/-- Positive witness for `IsUniqueLowerPartitionOptimal` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_isUniqueLowerPartitionOptimal_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 3 → Set (Fin 2 → ℝ))
      (p : Fin 3 → ℝ) (τ : ℝ) (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : Fin 2 → ℝ),
      IsUniqueLowerPartitionOptimal Xset f Xs p τ P x :=
  ⟨witnessCone, witnessObj, ineqScenarioSet witnessRes, uniformScenarioWeight (Fin 3), 1 / 3,
    witnessPart, fun _ ↦ 1, isUniqueLowerPartitionOptimal_ones⟩

/-- Negative witness for `IsUniqueLowerPartitionOptimal` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_not_isUniqueLowerPartitionOptimal_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 3 → Set (Fin 2 → ℝ))
      (p : Fin 3 → ℝ) (τ : ℝ) (P : Finpartition (Finset.univ : Finset (Fin 3))) (x : Fin 2 → ℝ),
      IsLowerPartitionOptimal Xset f Xs p τ P x ∧
        ¬ IsUniqueLowerPartitionOptimal Xset f Xs p τ P x := by
  let y : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
  have hy_feas := isLowerPartitionFeasible_witness_of_le (x := y) le_rfl (by dsimp [y]; norm_num)
  refine ⟨witnessCone, fun x ↦ x 0, ineqScenarioSet witnessRes, uniformScenarioWeight (Fin 3),
    1 / 3, witnessPart, fun _ ↦ 1, ⟨isUniqueLowerPartitionOptimal_ones.1.1,
      fun _ hz ↦ (le_of_isLowerPartitionFeasible_witness hz).1⟩, fun huniq ↦ ?_⟩
  have h21 : y 1 = 1 := congrFun (huniq.2 y hy_feas le_rfl) 1; dsimp [y] at h21; norm_num at h21

/-- Positive witness for `deltaFeasibleRegion` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_mem_deltaFeasibleRegion_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 3 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (δ : ℕ) (x : Fin 2 → ℝ),
      x ∈ deltaFeasibleRegion Xset f Xs τ P δ ∧
        ¬ IsLowerPartitionFeasible Xset Xs (uniformScenarioWeight (Fin 3)) τ P x := by
  refine ⟨witnessCone, witnessObj, ineqScenarioSet witnessRes, 1 / 3, witnessPart, 1, fun _ ↦ 0,
    ?_, fun hlb ↦ by linarith [(le_of_isLowerPartitionFeasible_witness hlb).1]⟩
  rw [mem_deltaFeasibleRegion_iff, mem_objSublevelRegion_iff,
    isUniqueLowerPartitionOptimal_ones.1.lowerPartitionVal_eq_coe,
    card_parts_witnessPart, floor_int_one_third_three]
  exact ⟨⟨⟨le_rfl, le_rfl⟩, WithTop.coe_le_coe.mpr (by dsimp [witnessObj]; norm_num)⟩, by omega⟩

/-- Negative witness for `deltaFeasibleRegion` on `Fin 3` scenarios and `Fin 2 → ℝ`. -/
theorem exists_not_mem_deltaFeasibleRegion_fin_three :
    ∃ (Xset : Set (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) (Xs : Fin 3 → Set (Fin 2 → ℝ)) (τ : ℝ)
      (P : Finpartition (Finset.univ : Finset (Fin 3))) (δ : ℕ) (x : Fin 2 → ℝ),
      x ∈ objSublevelRegion Xset f Xs (uniformScenarioWeight (Fin 3)) τ P ∧
        x ∉ deltaFeasibleRegion Xset f Xs τ P δ := by
  refine ⟨witnessCone, witnessObj, ineqScenarioSet witnessRes, 1 / 3, witnessPart, 0, fun _ ↦ 0,
    ?_, fun hmem ↦ by linarith [(le_of_isLowerPartitionFeasible_witness
      ((mem_deltaFeasibleRegion_zero_iff (by norm_num)).mp hmem).1).1]⟩
  rw [mem_objSublevelRegion_iff, isUniqueLowerPartitionOptimal_ones.1.lowerPartitionVal_eq_coe]
  exact ⟨⟨le_rfl, le_rfl⟩, WithTop.coe_le_coe.mpr (by dsimp [witnessObj]; norm_num)⟩
end Witnesses

end ChanceConstrained

end Papers.arxiv_2312_13180
