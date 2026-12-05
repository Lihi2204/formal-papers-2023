module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Łukasz Mazurkiewicz and
   Szymon Żeberski, "Sequences with increasing subsequence", arXiv:2305.11333
   (v1), https://arxiv.org/abs/2305.11333v1. Original paper copyright (c) 2023
   Łukasz Mazurkiewicz and Szymon Żeberski, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   Papers/arxiv_2305_11333/README.md. -/

public import PaperLib.SetTheory.Descriptive.Pi03Completeness
public import PaperLib.SetTheory.Descriptive.AnalyticComplete

import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Sequences with Increasing Subsequence: Foundations, Basic Complexity, and Reductions

This module formalizes Section 1 (foundational descriptive set theory conventions, Definitions 1–3,
and Fact 1.1), all of Section 2 (`basics.tex`: Facts 2.1–2.5, Question 1 resolution, poset
decomposition, and Corollary 2.6), and the general Borel-reduction transfer principles opening
Section 3 (`hard.tex`: Theorem 3.1 and Corollaries 3.2–3.3) of Łukasz Mazurkiewicz and Szymon
Żeberski, *Sequences with increasing subsequence* (`arXiv:2305.11333v1`).

## Main declarations

- `Papers.arxiv_2305_11333.incSubseqSet`, `Papers.arxiv_2305_11333.incSubseqWitnessSet`:
  the sequence set $L_{(X, R)} \subseteq X^\omega$ of sequences admitting an $R$-increasing
  subsequence and its Borel witness relation $B_{(X, R)} \subseteq \omega^\omega \times X^\omega$.
- `Papers.arxiv_2305_11333.isAnalyticComplete_iff_forall_polish_borel_preimage`,
  `Papers.arxiv_2305_11333.isAnalyticHard_of_borelReducible`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_of_borelReducible`,
  `Papers.arxiv_2305_11333.not_borel_of_isAnalyticComplete`,
  `Papers.arxiv_2305_11333.mem_illFoundedSet_iff_body_nonempty`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_illFoundedTrees`: Section 1 definitions, Fact 1.1,
  non-Borelness of $\boldsymbol{\Sigma}^1_1$-complete
  sets, and $\boldsymbol{\Sigma}^1_1$-completeness of $\mathrm{IF}_\omega$.
- `Papers.arxiv_2305_11333.measurableSet_borel_incSubseqWitnessSet`,
  `Papers.arxiv_2305_11333.analyticSet_incSubseqSet_of_polishSpace`,
  `Papers.arxiv_2305_11333.analyticSet_incSubseqSet_of_countable`: Fact 2.1 analyticity of
  $L_{(X, R)}$ when $\lvert R \rvert \le \aleph_0$ (and unconditionally for countable $X$).
- `Papers.arxiv_2305_11333.incSubseqSet_eq_univ_of_finite_of_refl`: Fact 2.2 ($L_{(X, R)} =
  X^\omega$ for finite $X$ and reflexive $R$).
- `Papers.arxiv_2305_11333.mem_incSubseqSet_eq_iff_frequently`,
  `Papers.arxiv_2305_11333.isBoldfaceSigma0_three_incSubseqSet_eq`,
  `Papers.arxiv_2305_11333.measurableSet_borel_incSubseqSet_eq`,
  `Papers.arxiv_2305_11333.not_isBoldfacePi0_three_incSubseqSet_eq_nat`,
  `Papers.arxiv_2305_11333.isBoldfaceSigma0Complete_three_incSubseqSet_eq_nat`: Fact 2.3
  $G_{\delta\sigma}$ and Borel complexity of $L_{(X, \Delta_X)}$, plus
  the exact answer to Question 1 showing $L_{(\omega, \Delta_\omega)}$ is not $F_{\sigma\delta}$
  ($\boldsymbol{\Sigma}^0_3$-complete).
- `Papers.arxiv_2305_11333.incSubseqSet_le_eq_union`,
  `Papers.arxiv_2305_11333.incSubseqSet_le_eq_univ_of_wellFoundedLT`: poset decomposition into
  constant and strictly increasing subsequences, and Fact 2.4 ($L_{(X, \le_X)} = X^\omega$ for
  well-orderings).
- `Papers.arxiv_2305_11333.incSubseqSet_int_lt_eq`,
  `Papers.arxiv_2305_11333.isGδ_incSubseqSet_int_lt`,
  `Papers.arxiv_2305_11333.not_isBoldfaceSigma0_two_incSubseqSet_int_lt`,
  `Papers.arxiv_2305_11333.not_exists_isClosed_iUnion_incSubseqSet_int_lt`,
  `Papers.arxiv_2305_11333.measurableSet_borel_incSubseqSet_int_le`: Fact 2.5 ($L_{(\mathbb{Z},
  <)}$ is $G_\delta$ and not $F_\sigma$) and Corollary 2.6 ($L_{(\mathbb{Z}, \le)}$ is Borel).
- `Papers.arxiv_2305_11333.borelReducible_incSubseqSet_of_map`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_of_map`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_le_of_map`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_of_subset`,
  `Papers.arxiv_2305_11333.isAnalyticComplete_incSubseqSet_of_orderIso`: Theorem 3.1,
  Corollary 3.2, and Corollary 3.3.

## Source correspondence

- `introduction.tex` (`arXiv:2305.11333v1`):
  Definitions 1–3, Fact 1.1, and $L_{(X, R)}$.
- `basics.tex` (`arXiv:2305.11333v1`):
  Section 2, Facts 2.1–2.5, Question 1, and Corollary
  2.6.
- `hard.tex` (`arXiv:2305.11333v1`):
  Theorem 3.1, Corollary 3.2, and
  Corollary 3.3.

## Formalization Notes

None in Section 2 or Section 3 statements. In Section 1 Fact 1.1, the source text attaches
"analytic set" to $B$ (redundant
with "$B$ is $\boldsymbol{\Sigma}^1_1$-complete") rather than the target set $A$; both the
unconditional $\boldsymbol{\Sigma}^1_1$-hardness transfer (`isAnalyticHard_of_borelReducible`) and
the analytic-target completeness transfer (`isAnalyticComplete_of_borelReducible`) are formalized.
See `Papers/arxiv_2305_11333/README.md` (`## Formalization Notes`).
-/

@[expose] public section

namespace Papers.arxiv_2305_11333

open PaperLib Descriptive Filter Function MeasureTheory Set TopologicalSpace Topology
open scoped Descriptive.Tree

/-! ### 1. Core Carrier $L_{(X, R)}$ and Section 1 Descriptive Set Theory Preliminaries -/

section CoreCarrier

variable {X Y : Type*}

/-- For a type `X` and a binary relation `R : X → X → Prop`, `incSubseqSet R` ($L_{(X, R)}$ in
`introduction.tex:L53`) is the set of sequences `y : ℕ → X` admitting a strictly index-increasing
subsequence `k : ℕ → ℕ` such that `R (y (k i)) (y (k (i + 1)))` holds for every `i : ℕ`. -/
def incSubseqSet (R : X → X → Prop) : Set (ℕ → X) :=
  {y : ℕ → X | ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i : ℕ, R (y (k i)) (y (k (i + 1)))}

lemma incSubseqSet_def (R : X → X → Prop) :
    incSubseqSet R =
      {y : ℕ → X | ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i : ℕ, R (y (k i)) (y (k (i + 1)))} :=
  rfl

@[simp, grind =]
lemma mem_incSubseqSet_iff {R : X → X → Prop} {y : ℕ → X} :
    y ∈ incSubseqSet R ↔ ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ i : ℕ, R (y (k i)) (y (k (i + 1))) :=
  Iff.rfl

/-- Equivalent step-by-step index formulation $k_0 < k_1 < \dots$ matching `introduction.tex:L53`
verbatim. -/
lemma mem_incSubseqSet_iff_lt_succ {R : X → X → Prop} {y : ℕ → X} :
    y ∈ incSubseqSet R ↔
      ∃ k : ℕ → ℕ, (∀ i : ℕ, k i < k (i + 1)) ∧ ∀ i : ℕ, R (y (k i)) (y (k (i + 1))) := by
  refine ⟨fun ⟨k, hk, hR⟩ ↦ ⟨k, fun i ↦ hk (Nat.lt_succ_self i), hR⟩,
    fun ⟨k, hk, hR⟩ ↦ ⟨k, strictMono_nat_of_lt_succ hk, hR⟩⟩

/-- Monotonicity of `incSubseqSet R` in the relation `R`. -/
lemma incSubseqSet_mono {R₁ R₂ : X → X → Prop} (h : ∀ ⦃a b : X⦄, R₁ a b → R₂ a b) :
    incSubseqSet R₁ ⊆ incSubseqSet R₂ :=
  fun _ ⟨k, hk, hR⟩ ↦ ⟨k, hk, fun i ↦ h (hR i)⟩

/-- On a preorder `(X, ≤)`, membership in `incSubseqSet (· ≤ ·)` is equivalent to existence of a
monotone subsequence `Monotone (y ∘ k)`. -/
lemma mem_incSubseqSet_le_iff_exists_monotone [Preorder X] {y : ℕ → X} :
    y ∈ incSubseqSet (· ≤ · : X → X → Prop) ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧ Monotone (y ∘ k) := by
  refine ⟨fun ⟨k, hk, hle⟩ ↦ ⟨k, hk, monotone_nat_of_le_succ hle⟩,
    fun ⟨k, hk, hmono⟩ ↦ ⟨k, hk, fun i ↦ hmono (Nat.le_succ i)⟩⟩

/-- On a preorder `(X, ≤)`, membership in `incSubseqSet (· < ·)` is equivalent to existence of a
strictly monotone subsequence `StrictMono (y ∘ k)`. -/
lemma mem_incSubseqSet_lt_iff_exists_strictMono [Preorder X] {y : ℕ → X} :
    y ∈ incSubseqSet (· < · : X → X → Prop) ↔
      ∃ k : ℕ → ℕ, StrictMono k ∧ StrictMono (y ∘ k) := by
  refine ⟨fun ⟨k, hk, hlt⟩ ↦ ⟨k, hk, strictMono_nat_of_lt_succ hlt⟩,
    fun ⟨k, hk, hsm⟩ ↦ ⟨k, hk, fun i ↦ hsm (Nat.lt_succ_self i)⟩⟩

/-- The Borel witness set $B_{(X, R)} \subseteq \omega^\omega \times X^\omega$ (`basics.tex:L9`)
whose projection onto $X^\omega$ equals $L_{(X, R)}$. -/
def incSubseqWitnessSet (R : X → X → Prop) : Set ((ℕ → ℕ) × (ℕ → X)) :=
  {p : (ℕ → ℕ) × (ℕ → X) | ∀ i : ℕ, p.1 i < p.1 (i + 1) ∧ R (p.2 (p.1 i)) (p.2 (p.1 (i + 1)))}

lemma incSubseqWitnessSet_def (R : X → X → Prop) :
    incSubseqWitnessSet R =
      {p : (ℕ → ℕ) × (ℕ → X) |
        ∀ i : ℕ, p.1 i < p.1 (i + 1) ∧ R (p.2 (p.1 i)) (p.2 (p.1 (i + 1)))} :=
  rfl

@[simp, grind =]
lemma mem_incSubseqWitnessSet_iff {R : X → X → Prop} {p : (ℕ → ℕ) × (ℕ → X)} :
    p ∈ incSubseqWitnessSet R ↔
      ∀ i : ℕ, p.1 i < p.1 (i + 1) ∧ R (p.2 (p.1 i)) (p.2 (p.1 (i + 1))) :=
  Iff.rfl

/-- Exact projection identity $L_{(X, R)} = \pi_{X^\omega}[B_{(X, R)}]$ (`basics.tex:L17`). -/
theorem image_snd_incSubseqWitnessSet_eq (R : X → X → Prop) :
    Prod.snd '' incSubseqWitnessSet R = incSubseqSet R := by
  ext y
  rw [mem_image, mem_incSubseqSet_iff_lt_succ]
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨k, y'⟩, hp, rfl⟩
    exact ⟨k, fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩
  · rintro ⟨k, hk, hR⟩
    exact ⟨(k, y), fun i ↦ ⟨hk i, hR i⟩, rfl⟩

end CoreCarrier

section IntroPreliminaries

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Definitions 1 & 2 (`introduction.tex:L14-19`): `Descriptive.IsAnalyticComplete A` unfolds
verbatim to analyticity of `A` together with Borel preimage reducibility (`Set.BorelReducible B A`)
of every analytic subset `B` of every Polish space `Z`. -/
theorem isAnalyticComplete_iff_forall_polish_borel_preimage {A : Set X} :
    IsAnalyticComplete A ↔
      AnalyticSet A ∧
        ∀ (Z : Type) [TopologicalSpace Z] [PolishSpace Z] (B : Set Z),
          AnalyticSet B → ∃ f : Z → X, @Measurable Z X (borel Z) (borel X) f ∧ f ⁻¹' A = B :=
  Iff.rfl

/-- Fact 1.1 (`\label{analityczny_z_analitycznego}`, `introduction.tex:L20-23`, hardness half):
if `B` is $\boldsymbol{\Sigma}^1_1$-complete and Borel reducible to `A`, then `A` is
$\boldsymbol{\Sigma}^1_1$-hard (`IsAnalyticHard A`) without any analyticity assumption on `A`. -/
theorem isAnalyticHard_of_borelReducible {B : Set Y} {A : Set X}
    (hred : Set.BorelReducible B A) (hB : IsAnalyticComplete B) :
    IsAnalyticHard A :=
  hB.isAnalyticHard.of_borelReducible hred

/-- Fact 1.1 (`\label{analityczny_z_analitycznego}`, `introduction.tex:L20-23`, full completeness
transfer): if `A` is analytic, `B` is Borel reducible to `A`, and `B` is
$\boldsymbol{\Sigma}^1_1$-complete, then `A` is $\boldsymbol{\Sigma}^1_1$-complete. -/
theorem isAnalyticComplete_of_borelReducible {B : Set Y} {A : Set X}
    (hA : AnalyticSet A) (hred : Set.BorelReducible B A) (hB : IsAnalyticComplete B) :
    IsAnalyticComplete A :=
  IsAnalyticComplete.of_borelReducible hA hred hB.isAnalyticHard

/-- Non-Borelness of $\boldsymbol{\Sigma}^1_1$-complete sets (`introduction.tex:L25`): no
$\boldsymbol{\Sigma}^1_1$-complete subset of `X` is Borel measurable. -/
theorem not_borel_of_isAnalyticComplete {A : Set X} (hA : IsAnalyticComplete A) :
    ¬ @MeasurableSet X (borel X) A :=
  hA.isAnalyticHard.not_borel

/-- Definition 3 & ill-foundedness (`introduction.tex:L26-34`): a tree `T : Descriptive.tree ℕ`
($\mathrm{Tr}_\omega$) belongs to `Descriptive.Tree.illFoundedSet ℕ` ($\mathrm{IF}_\omega$) if and
only if its body $[T]$ (`Descriptive.Tree.body T`) is nonempty. -/
theorem mem_illFoundedSet_iff_body_nonempty {T : Descriptive.tree ℕ} :
    T ∈ Descriptive.Tree.illFoundedSet ℕ ↔ (Descriptive.Tree.body T).Nonempty :=
  Descriptive.Tree.mem_illFoundedSet_iff_nonempty_body

/-- Fundamental $\boldsymbol{\Sigma}^1_1$-complete benchmark (`introduction.tex:L34`, Srivastava
Example 4.2.1): the set $\mathrm{IF}_\omega$ (`Descriptive.Tree.illFoundedSet ℕ`) of ill-founded
trees in the Polish space $\mathrm{Tr}_\omega$ (`Descriptive.tree ℕ`) is
$\boldsymbol{\Sigma}^1_1$-complete. -/
theorem isAnalyticComplete_illFoundedTrees :
    IsAnalyticComplete (Descriptive.Tree.illFoundedSet ℕ) :=
  Descriptive.Tree.isAnalyticComplete_illFoundedSet_nat

end IntroPreliminaries

/-! ### 2. Section 2 (`basics.tex`): Analyticity, Finite/Equality/Well-Order Cases, and $\mathbb{Z}$
-/

section Fact21Analytic

/-- Decomposition of $B_{(X, R)}$ as a countable intersection of countable unions of coordinate
rectangles (`basics.tex:L11-15`). -/
theorem incSubseqWitnessSet_eq_iInter {X : Type*} (R : X → X → Prop) :
    incSubseqWitnessSet R =
      ⋂ i : ℕ, ⋃ a : ℕ, ⋃ b : {b : ℕ // a < b},
        ({k : ℕ → ℕ | k i = a ∧ k (i + 1) = b.1} ×ˢ
          ⋃ p : {q : X × X // R q.1 q.2}, {y : ℕ → X | y a = p.1.1 ∧ y b.1 = p.1.2}) := by
  ext ⟨k, y⟩
  simp only [mem_incSubseqWitnessSet_iff, mem_iInter, mem_iUnion, mem_prod, mem_ofPred_eq,
    Subtype.exists]
  refine forall_congr' fun i ↦ ⟨fun ⟨hlt, hR⟩ ↦ ?_,
    fun ⟨a, b, hlt, ⟨hka, hkb⟩, ⟨y₁, y₂⟩, hR, hya, hyb⟩ ↦ ?_⟩
  · exact ⟨k i, k (i + 1), hlt, ⟨rfl, rfl⟩, (y (k i), y (k (i + 1))), hR, rfl, rfl⟩
  · subst hka; subst hkb; subst hya; subst hyb
    exact ⟨hlt, hR⟩

/-- In any $T_1$ second-countable space `X`, if `R` has countable graph (`|R| ≤ ℵ₀`), then
$B_{(X, R)}$ is Borel measurable in `(ℕ → ℕ) × (ℕ → X)` (`basics.tex:L10-16`). -/
theorem measurableSet_borel_incSubseqWitnessSet {X : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] {R : X → X → Prop}
    (hR : {q : X × X | R q.1 q.2}.Countable) :
    @MeasurableSet ((ℕ → ℕ) × (ℕ → X)) (borel ((ℕ → ℕ) × (ℕ → X))) (incSubseqWitnessSet R) := by
  borelize X
  rw [← BorelSpace.measurable_eq]
  rw [incSubseqWitnessSet_eq_iInter]
  let _ : Countable {q : X × X // R q.1 q.2} := hR.to_subtype
  refine MeasurableSet.iInter fun i ↦ MeasurableSet.iUnion fun a ↦ MeasurableSet.iUnion fun b ↦ ?_
  refine MeasurableSet.prod ?_ ?_
  · have hclosed : IsClosed {k : ℕ → ℕ | k i = a ∧ k (i + 1) = b.1} := by
      change IsClosed (((fun k : ℕ → ℕ ↦ k i) ⁻¹' {a}) ∩ ((fun k : ℕ → ℕ ↦ k (i + 1)) ⁻¹' {b.1}))
      exact ((isClosed_singleton (x := a)).preimage (continuous_apply i)).inter
        ((isClosed_singleton (x := b.1)).preimage (continuous_apply (i + 1)))
    exact hclosed.measurableSet
  · refine MeasurableSet.iUnion fun p ↦ ?_
    have hclosed : IsClosed {y : ℕ → X | y a = p.1.1 ∧ y b.1 = p.1.2} := by
      change IsClosed
        (((fun y : ℕ → X ↦ y a) ⁻¹' {p.1.1}) ∩ ((fun y : ℕ → X ↦ y b.1) ⁻¹' {p.1.2}))
      exact ((isClosed_singleton (x := p.1.1)).preimage (continuous_apply a)).inter
        ((isClosed_singleton (x := p.1.2)).preimage (continuous_apply b.1))
    exact hclosed.measurableSet

/-- Fact 2.1 (`basics.tex:L4-18`): on any Polish space `X`, if $R \subseteq X \times X$ satisfies
$|R| \le \aleph_0$, then $L_{(X, R)}$ is analytic (`MeasureTheory.AnalyticSet`). -/
theorem analyticSet_incSubseqSet_of_polishSpace {X : Type*} [TopologicalSpace X] [PolishSpace X]
    {R : X → X → Prop} (hR : {q : X × X | R q.1 q.2}.Countable) :
    AnalyticSet (incSubseqSet R) := by
  borelize ((ℕ → ℕ) × (ℕ → X))
  have hB : MeasurableSet (incSubseqWitnessSet R) :=
    measurableSet_borel_incSubseqWitnessSet hR
  rw [← image_snd_incSubseqWitnessSet_eq R]
  exact hB.analyticSet.image_of_continuous continuous_snd

private def DiscreteCopy (α : Type*) : Type _ := α

private local instance instTopSpaceDiscreteCopy (α : Type*) :
    TopologicalSpace (DiscreteCopy α) := ⊥

private local instance instDiscreteTopDiscreteCopy (α : Type*) :
    DiscreteTopology (DiscreteCopy α) := ⟨rfl⟩

private lemma countable_discreteCopy {α : Type*} [Countable α] : Countable (DiscreteCopy α) :=
  ‹Countable α›

/-- Fact 2.1 specialized to standing countable carriers (`introduction.tex:L52`, `basics.tex:L4-6`):
for every countable topological space `X` (whether discrete or carrying an ambient subspace/order
topology such as `ℚ` or a subset of `ℝ`) and every relation `R` on `X`, $L_{(X, R)}$ is analytic. -/
theorem analyticSet_incSubseqSet_of_countable {X : Type*} [TopologicalSpace X] [Countable X]
    (R : X → X → Prop) : AnalyticSet (incSubseqSet R) := by
  let _ : Countable (DiscreteCopy X) := countable_discreteCopy
  let _ : PolishSpace (ℕ → DiscreteCopy X) := TauCeti.polishSpace_pi_of_discreteTopology
  let toOrig : DiscreteCopy X → X := fun x ↦ x
  let R' : DiscreteCopy X → DiscreteCopy X → Prop := fun a b ↦ R (toOrig a) (toOrig b)
  have hR' : {q : DiscreteCopy X × DiscreteCopy X | R' q.1 q.2}.Countable := Set.to_countable _
  have hB : @MeasurableSet ((ℕ → ℕ) × (ℕ → DiscreteCopy X))
      (borel ((ℕ → ℕ) × (ℕ → DiscreteCopy X))) (incSubseqWitnessSet R') :=
    measurableSet_borel_incSubseqWitnessSet hR'
  have hanB : AnalyticSet (incSubseqWitnessSet R') := by
    borelize ((ℕ → ℕ) × (ℕ → DiscreteCopy X))
    exact hB.analyticSet
  let π : (ℕ → ℕ) × (ℕ → DiscreteCopy X) → (ℕ → X) := fun p n ↦ toOrig (p.2 n)
  have hto : @Continuous (DiscreteCopy X) X ⊥ ‹TopologicalSpace X› toOrig :=
    continuous_id_of_le bot_le
  have hπ_cont : Continuous π :=
    continuous_pi fun n ↦ hto.comp ((continuous_apply n).comp continuous_snd)
  have himg : π '' incSubseqWitnessSet R' = incSubseqSet R := by
    ext y
    rw [mem_image, mem_incSubseqSet_iff_lt_succ]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨k, z⟩, hz, rfl⟩
      exact ⟨k, fun i ↦ (hz i).1, fun i ↦ (hz i).2⟩
    · rintro ⟨k, hk, hR⟩
      exact ⟨(k, y), fun i ↦ ⟨hk i, hR i⟩, rfl⟩
  rw [← himg]
  exact hanB.image_of_continuous hπ_cont

end Fact21Analytic

section BasicExamples

/-- Characterization of $L_{(X, \Delta_X)}$ (`basics.tex:L29-31`): a sequence `y : ℕ → X` admits a
constant subsequence iff some element `x : X` occurs at arbitrarily large indices. -/
theorem mem_incSubseqSet_eq_iff_frequently {X : Type*} {y : ℕ → X} :
    y ∈ incSubseqSet (Eq : X → X → Prop) ↔ ∃ x : X, ∀ n : ℕ, ∃ k > n, y k = x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, heq⟩
    have hconst : ∀ i : ℕ, y (k i) = y (k 0) := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => exact (heq i).symm.trans ih
    refine ⟨y (k 0), fun n ↦ ⟨k (n + 1), ?_, hconst (n + 1)⟩⟩
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self n) (hk.id_le (n + 1))
  · rintro ⟨x, hx⟩
    let step : {m : ℕ // y m = x} → {m : ℕ // y m = x} := fun m ↦
      ⟨Classical.choose (hx m.1), (Classical.choose_spec (hx m.1)).2⟩
    have hstep_lt : ∀ m : {m : ℕ // y m = x}, m.1 < (step m).1 :=
      fun m ↦ (Classical.choose_spec (hx m.1)).1
    let k0 : {m : ℕ // y m = x} := ⟨Classical.choose (hx 0), (Classical.choose_spec (hx 0)).2⟩
    let seq : ℕ → {m : ℕ // y m = x} := fun i ↦ step^[i] k0
    refine ⟨fun i ↦ (seq i).1, strictMono_nat_of_lt_succ fun i ↦ ?_, fun i ↦ ?_⟩
    · simpa [seq, Function.iterate_succ_apply'] using hstep_lt (seq i)
    · exact (seq i).2.trans (seq (i + 1)).2.symm

/-- Fact 2.2 (`basics.tex:L20-22`): if `X` is finite and `R` is a reflexive relation on `X`, then
$L_{(X, R)} = X^\omega$. -/
theorem incSubseqSet_eq_univ_of_finite_of_refl {X : Type*} [Finite X] {R : X → X → Prop}
    [Std.Refl R] : incSubseqSet R = Set.univ := by
  ext y
  simp only [mem_univ, iff_true]
  obtain ⟨x, hx_inf⟩ := Finite.exists_infinite_fiber y
  have hset_inf : {n : ℕ | y n = x}.Infinite := by
    rw [← Set.infinite_coe_iff]
    exact hx_inf
  have hy_eq : y ∈ incSubseqSet (Eq : X → X → Prop) := by
    rw [mem_incSubseqSet_eq_iff_frequently]
    refine ⟨x, fun n ↦ ?_⟩
    obtain ⟨k, hk_mem, hk_gt⟩ := hset_inf.exists_gt n
    exact ⟨k, hk_gt, hk_mem⟩
  exact incSubseqSet_mono (fun a b hab ↦ hab ▸ refl_of R a) hy_eq

/-- Fact 2.3 (`\label{lusin_rownosc}`, `basics.tex:L24-34`, $G_{\delta\sigma}$ form): for any
countable discrete space `X`, $L_{(X, \Delta_X)}$ belongs to $\boldsymbol{\Sigma}^0_3$
($G_{\delta\sigma}$). -/
theorem isBoldfaceSigma0_three_incSubseqSet_eq {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] [Countable X] :
    Descriptive.IsBoldfaceSigma0 3 (incSubseqSet (Eq : X → X → Prop)) := by
  have heq : incSubseqSet (Eq : X → X → Prop) =
      ⋃ x : X, ⋂ n : ℕ, ⋃ k : {k : ℕ // n < k}, {y : ℕ → X | y k.1 = x} := by
    ext y
    rw [mem_incSubseqSet_eq_iff_frequently]
    simp [Subtype.exists]
  rw [heq]
  refine Descriptive.IsBoldfaceSigma0.iUnion fun x ↦ ?_
  refine Descriptive.IsBoldfacePi0.isBoldfaceSigma0_succ ?_
  rw [Descriptive.isBoldfacePi0_two_iff_isGδ]
  refine IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun k ↦ ?_
  change IsOpen ((fun y : ℕ → X ↦ y k.1) ⁻¹' {x})
  exact (isOpen_discrete ({x} : Set X)).preimage (continuous_apply k.1)

/-- Fact 2.3 (`\label{lusin_rownosc}`, `basics.tex:L24-34`, Borel form): for every countable $T_1$
space `X` (discrete or subspace-topologized), $L_{(X, \Delta_X)}$ is Borel measurable in
`ℕ → X`. -/
theorem measurableSet_borel_incSubseqSet_eq {X : Type*} [TopologicalSpace X] [T1Space X]
    [Countable X] :
    @MeasurableSet (ℕ → X) (borel (ℕ → X)) (incSubseqSet (Eq : X → X → Prop)) := by
  borelize (ℕ → X)
  have heq : incSubseqSet (Eq : X → X → Prop) =
      ⋃ x : X, ⋂ n : ℕ, ⋃ k : {k : ℕ // n < k}, {y : ℕ → X | y k.1 = x} := by
    ext y
    rw [mem_incSubseqSet_eq_iff_frequently]
    simp [Subtype.exists]
  rw [heq]
  refine MeasurableSet.iUnion fun x ↦ MeasurableSet.iInter fun n ↦
    MeasurableSet.iUnion fun k ↦ ?_
  have hclosed : IsClosed {y : ℕ → X | y k.1 = x} := by
    change IsClosed ((fun y : ℕ → X ↦ y k.1) ⁻¹' {x})
    exact (isClosed_singleton (x := x)).preimage (continuous_apply k.1)
  exact hclosed.measurableSet

private lemma wadgeReducible_eventuallyFalseMatrix_compl_incSubseqSet_eq_nat :
    PaperLib.TopologicalSpace.WadgeReducible
      Descriptive.eventuallyFalseMatrix (incSubseqSet (Eq : ℕ → ℕ → Prop))ᶜ := by
  let e : ℕ ≃ ℕ × ℕ := Nat.pairEquiv.symm
  let g : (ℕ → ℕ → Bool) → (ℕ → ℕ) := fun x k ↦
    if x (e k).1 (e k).2 = true then 2 * (e k).1 else 2 * k + 1
  have hg_cont : Continuous g := by
    refine continuous_pi fun k ↦ ?_
    have hcoord : Continuous (fun x : ℕ → ℕ → Bool ↦ x (e k).1 (e k).2) :=
      (continuous_apply (e k).2).comp (continuous_apply (e k).1)
    let stepFn : Bool → ℕ := fun b ↦ if b = true then 2 * (e k).1 else 2 * k + 1
    change Continuous (stepFn ∘ fun x : ℕ → ℕ → Bool ↦ x (e k).1 (e k).2)
    exact continuous_of_discreteTopology.comp hcoord
  have hpre : g ⁻¹' (incSubseqSet (Eq : ℕ → ℕ → Prop))ᶜ = Descriptive.eventuallyFalseMatrix := by
    ext x
    simp only [mem_preimage, mem_compl_iff, mem_incSubseqSet_eq_iff_frequently,
      Descriptive.mem_eventuallyFalseMatrix_iff]
    push Not
    refine ⟨fun h m ↦ ?_, fun h a ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h (2 * m)
      let S : Finset ℕ := (Finset.range (N + 1)).image (fun k ↦ (e k).2)
      refine ⟨S.sup id + 1, fun n hn ↦ ?_⟩
      by_contra htrue
      have hx_true : x m n = true := by
        cases hval : x m n
        · exact absurd hval htrue
        · rfl
      let k := e.symm (m, n)
      have hek : e k = (m, n) := e.apply_symm_apply (m, n)
      have hgk : g x k = 2 * m := by simp [g, hek, hx_true]
      have hk_le : k ≤ N := by
        by_contra hk_gt
        exact hN k (Nat.lt_of_not_ge hk_gt) hgk
      have hn_mem : n ∈ S :=
        Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le), by simp [hek]⟩
      have hn_le : n ≤ S.sup id := Finset.le_sup (f := id) hn_mem
      omega
    · rcases Nat.even_or_odd' a with ⟨m, rfl | rfl⟩
      · obtain ⟨M, hM⟩ := h m
        let T : Finset ℕ := (Finset.range M).image (fun n ↦ e.symm (m, n))
        refine ⟨T.sup id, fun k hk hgk ↦ ?_⟩
        cases hx_k : x (e k).1 (e k).2
        · have hgk' : 2 * k + 1 = 2 * m := by simpa [g, hx_k] using hgk
          omega
        · have hgk' : 2 * (e k).1 = 2 * m := by simpa [g, hx_k] using hgk
          have hm_eq : (e k).1 = m := by omega
          have hn_lt : (e k).2 < M := by
            by_contra hn_ge
            have hfalse := hM (e k).2 (Nat.le_of_not_lt hn_ge)
            rw [hm_eq] at hx_k
            simp [hx_k] at hfalse
          have hk_eq : k = e.symm (m, (e k).2) := by
            apply e.injective
            rw [e.apply_symm_apply]
            exact Prod.ext hm_eq rfl
          have hk_mem : k ∈ T :=
            Finset.mem_image.mpr ⟨(e k).2, Finset.mem_range.mpr hn_lt, hk_eq.symm⟩
          have hk_le : k ≤ T.sup id := Finset.le_sup (f := id) hk_mem
          omega
      · refine ⟨m, fun k hk hgk ↦ ?_⟩
        cases hx_k : x (e k).1 (e k).2
        · have hgk' : 2 * k + 1 = 2 * m + 1 := by simpa [g, hx_k] using hgk
          omega
        · have hgk' : 2 * (e k).1 = 2 * m + 1 := by simpa [g, hx_k] using hgk
          omega
  exact ⟨g, hg_cont, hpre⟩

/-- Answer to Question 1 (`basics.tex:L36-38`): on $\omega^\omega$ (`ℕ → ℕ`), $L_{(\omega,
\Delta_\omega)}$ is **not** $F_{\sigma\delta}$ ($\neg \boldsymbol{\Pi}^0_3$), proved by a
continuous Wadge reduction from the $\boldsymbol{\Pi}^0_3$-complete set
`Descriptive.eventuallyFalseMatrix` to $L_{(\omega, \Delta_\omega)}^c$. -/
theorem not_isBoldfacePi0_three_incSubseqSet_eq_nat :
    ¬ Descriptive.IsBoldfacePi0 3 (incSubseqSet (Eq : ℕ → ℕ → Prop)) := by
  have hhard : Descriptive.IsBoldfaceSigma0Hard 3 (incSubseqSet (Eq : ℕ → ℕ → Prop)) :=
    Descriptive.isBoldfacePi0Hard_compl_iff.mp
      (Descriptive.IsBoldfacePi0Hard.of_wadgeReducible
        wadgeReducible_eventuallyFalseMatrix_compl_incSubseqSet_eq_nat
        Descriptive.isBoldfacePi0Hard_three_eventuallyFalseMatrix)
  exact hhard.not_isBoldfacePi0 (by omega)

/-- Sharp Borel complexity of $L_{(\omega, \Delta_\omega)}$ (`basics.tex:L36-38`, Question 1):
$L_{(\omega, \Delta_\omega)}$ is boldface $\boldsymbol{\Sigma}^0_3$-complete ($G_{\delta\sigma}$
and not $F_{\sigma\delta}$). -/
theorem isBoldfaceSigma0Complete_three_incSubseqSet_eq_nat :
    Descriptive.IsBoldfaceSigma0Complete 3 (incSubseqSet (Eq : ℕ → ℕ → Prop)) :=
  ⟨isBoldfaceSigma0_three_incSubseqSet_eq,
    Descriptive.isBoldfacePi0Hard_compl_iff.mp
      (Descriptive.IsBoldfacePi0Hard.of_wadgeReducible
        wadgeReducible_eventuallyFalseMatrix_compl_incSubseqSet_eq_nat
        Descriptive.isBoldfacePi0Hard_three_eventuallyFalseMatrix)⟩

/-- Poset decomposition (`basics.tex:L40-42`): for every partial order `(X, ≤)`, a sequence has a
non-decreasing subsequence iff it has a constant subsequence or a strictly increasing
subsequence. -/
theorem incSubseqSet_le_eq_union {X : Type*} [PartialOrder X] :
    incSubseqSet (· ≤ · : X → X → Prop) =
      incSubseqSet (Eq : X → X → Prop) ∪ incSubseqSet (· < · : X → X → Prop) := by
  ext y
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, hle⟩
    have hmono : Monotone (y ∘ k) := monotone_nat_of_le_succ hle
    by_cases hev : ∃ i₀ : ℕ, ∀ j ≥ i₀, y (k j) = y (k i₀)
    · rcases hev with ⟨i₀, hi₀⟩
      refine Or.inl ⟨fun m ↦ k (i₀ + m), fun a b hab ↦ hk (by omega), fun m ↦ ?_⟩
      have h1 := hi₀ (i₀ + m) (by omega)
      have h2 := hi₀ (i₀ + (m + 1)) (by omega)
      exact h1.trans h2.symm
    · push Not at hev
      have hnext : ∀ i : ℕ, ∃ j > i, y (k i) < y (k j) := by
        intro i
        obtain ⟨j, hij, hne⟩ := hev i
        exact ⟨j, lt_of_le_of_ne hij fun heq ↦ hne (heq ▸ rfl),
          lt_of_le_of_ne (hmono hij) (Ne.symm hne)⟩
      let m : ℕ → ℕ := fun n ↦ (fun i ↦ Classical.choose (hnext i))^[n] 0
      have hm_lt : ∀ n : ℕ, m n < m (n + 1) := fun n ↦ by
        simpa [m, Function.iterate_succ_apply'] using (Classical.choose_spec (hnext (m n))).1
      have hm_strict : StrictMono m := strictMono_nat_of_lt_succ hm_lt
      refine Or.inr ⟨k ∘ m, hk.comp hm_strict, fun n ↦ ?_⟩
      simpa [m, Function.iterate_succ_apply'] using (Classical.choose_spec (hnext (m n))).2
  · rintro (hEq | hLt)
    · exact incSubseqSet_mono (fun _ _ h ↦ le_of_eq h) hEq
    · exact incSubseqSet_mono (fun _ _ h ↦ le_of_lt h) hLt

/-- Fact 2.4 (`basics.tex:L45-47`): if `≤` is a well-ordering on `X` (`[LinearOrder X]
[WellFoundedLT X]`), then $L_{(X, \le)} = X^\omega$. -/
theorem incSubseqSet_le_eq_univ_of_wellFoundedLT {X : Type*} [LinearOrder X] [WellFoundedLT X] :
    incSubseqSet (· ≤ · : X → X → Prop) = Set.univ := by
  ext y
  simp only [mem_incSubseqSet_iff, mem_univ, iff_true]
  let M : Set ℕ := {n : ℕ | ∀ m ≥ n, y n ≤ y m}
  have hnext : ∀ N : ℕ, ∃ n₀ > N, n₀ ∈ M := by
    intro N
    let S : Set X := {x : X | ∃ m > N, y m = x}
    have hSne : S.Nonempty := ⟨y (N + 1), N + 1, Nat.lt_succ_self N, rfl⟩
    let wfX : WellFounded ((· < ·) : X → X → Prop) := wellFounded_lt
    let x₀ : X := wfX.min S hSne
    have hx₀_mem : x₀ ∈ S := wfX.min_mem S hSne
    rcases hx₀_mem with ⟨n₀, hn₀_gt, hy_n₀⟩
    refine ⟨n₀, hn₀_gt, fun m hm ↦ ?_⟩
    have hm_S : y m ∈ S := ⟨m, lt_of_lt_of_le hn₀_gt hm, rfl⟩
    have hnot_lt : ¬ y m < x₀ := wfX.not_lt_min S hm_S
    rw [hy_n₀]
    exact le_of_not_gt hnot_lt
  let step : {n : ℕ // n ∈ M} → {n : ℕ // n ∈ M} := fun p ↦
    ⟨Classical.choose (hnext p.1), (Classical.choose_spec (hnext p.1)).2⟩
  let p₀ : {n : ℕ // n ∈ M} := ⟨Classical.choose (hnext 0), (Classical.choose_spec (hnext 0)).2⟩
  let seq : ℕ → {n : ℕ // n ∈ M} := fun i ↦ step^[i] p₀
  have hlt : ∀ i : ℕ, (seq i).1 < (seq (i + 1)).1 := fun i ↦ by
    simpa [seq, step, Function.iterate_succ_apply'] using
      (Classical.choose_spec (hnext (seq i).1)).1
  refine ⟨fun i ↦ (seq i).1, strictMono_nat_of_lt_succ hlt, fun i ↦ ?_⟩
  exact (seq i).2 (seq (i + 1)).1 (le_of_lt (hlt i))

/-- Unboundedness characterization of $L_{(\mathbb{Z}, <)}$ (`basics.tex:L54-60`): a sequence of
integers contains a strictly increasing subsequence iff it is unbounded above. -/
theorem incSubseqSet_int_lt_eq :
    incSubseqSet ((· < ·) : ℤ → ℤ → Prop) = {y : ℕ → ℤ | ∀ n : ℤ, ∃ k : ℕ, n < y k} := by
  ext y
  simp only [mem_incSubseqSet_iff, mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, _, hlt⟩ n
    have hgrow : ∀ i : ℕ, y (k 0) + i ≤ y (k i) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        have hstep := hlt i
        push_cast
        omega
    obtain ⟨m, hm⟩ : ∃ m : ℕ, n < y (k 0) + m := ⟨(max 0 (n - y (k 0) + 1)).natAbs, by omega⟩
    exact ⟨k m, lt_of_lt_of_le hm (hgrow m)⟩
  · intro hunb
    have hnext : ∀ i : ℕ, ∃ k > i, y i < y k := by
      intro i
      let B : ℤ := (Finset.range (i + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ i)⟩ y
      obtain ⟨k, hk⟩ := hunb B
      have hi_le : y i ≤ B :=
        Finset.le_sup' y (Finset.mem_range.mpr (Nat.lt_succ_self i))
      have hk_gt : i < k := by
        by_contra hle
        have hk_le : y k ≤ B :=
          Finset.le_sup' y (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_gt hle)))
        omega
      exact ⟨k, hk_gt, lt_of_le_of_lt hi_le hk⟩
    let seq : ℕ → ℕ := fun m ↦ (fun i ↦ Classical.choose (hnext i))^[m] 0
    refine ⟨seq, strictMono_nat_of_lt_succ fun m ↦ ?_, fun m ↦ ?_⟩
    · simpa [seq, Function.iterate_succ_apply'] using (Classical.choose_spec (hnext (seq m))).1
    · simpa [seq, Function.iterate_succ_apply'] using (Classical.choose_spec (hnext (seq m))).2

/-- Fact 2.5 (`basics.tex:L50-61`, $G_\delta$ half): $L_{(\mathbb{Z}, <)}$ is a $G_\delta$ set in
$\mathbb{Z}^\omega$. -/
theorem isGδ_incSubseqSet_int_lt : IsGδ (incSubseqSet ((· < ·) : ℤ → ℤ → Prop)) := by
  have heq : incSubseqSet ((· < ·) : ℤ → ℤ → Prop) =
      ⋂ n : ℤ, ⋃ k : ℕ, {y : ℕ → ℤ | n < y k} := by
    rw [incSubseqSet_int_lt_eq]
    ext y
    simp
  rw [heq]
  refine IsGδ.iInter_of_isOpen fun n ↦ isOpen_iUnion fun k ↦ ?_
  change IsOpen ((fun y : ℕ → ℤ ↦ y k) ⁻¹' {z : ℤ | n < z})
  exact (isOpen_discrete {z : ℤ | n < z}).preimage (continuous_apply k)

private lemma dense_incSubseqSet_int_lt :
    Dense (incSubseqSet ((· < ·) : ℤ → ℤ → Prop)) := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, V, hV, hsub⟩ := hU x hxU
  let y : ℕ → ℤ := fun j ↦ if j ∈ I then x j else (j : ℤ)
  have hyU : y ∈ U := hsub fun j hj ↦ by
    have hjI : j ∈ I := Finset.mem_coe.mp hj
    simpa [y, hjI] using (hV j hjI).2
  refine ⟨y, hyU, ?_⟩
  rw [incSubseqSet_int_lt_eq]
  intro n
  let N : ℕ := max (I.sup id + 1) ((max 0 (n + 1)).natAbs)
  refine ⟨N, ?_⟩
  have hnot_mem : N ∉ I := by
    intro hmem
    have hle : N ≤ I.sup id := Finset.le_sup (f := id) hmem
    omega
  simp only [y, hnot_mem, ↓reduceIte]
  omega

private lemma dense_compl_incSubseqSet_int_lt :
    Dense (incSubseqSet ((· < ·) : ℤ → ℤ → Prop))ᶜ := by
  rw [dense_iff_inter_open]
  intro U hU ⟨x, hxU⟩
  rw [isOpen_pi_iff] at hU
  obtain ⟨I, V, hV, hsub⟩ := hU x hxU
  let y : ℕ → ℤ := fun j ↦ if j ∈ I then x j else 0
  have hyU : y ∈ U := hsub fun j hj ↦ by
    have hjI : j ∈ I := Finset.mem_coe.mp hj
    simpa [y, hjI] using (hV j hjI).2
  refine ⟨y, hyU, ?_⟩
  rw [mem_compl_iff, incSubseqSet_int_lt_eq, mem_ofPred_eq]
  push Not
  let M : ℕ := I.sup (fun i ↦ (max 0 (x i)).natAbs)
  refine ⟨(M : ℤ), fun k ↦ ?_⟩
  by_cases hk : k ∈ I
  · simp only [y, hk, ↓reduceIte]
    have hle : (max 0 (x k)).natAbs ≤ M :=
      Finset.le_sup (f := fun i ↦ (max 0 (x i)).natAbs) hk
    omega
  · simp only [y, hk, ↓reduceIte]
    omega

/-- Fact 2.5 (`basics.tex:L50-64`, non-$F_\sigma$ half in countable-closed-union form):
$L_{(\mathbb{Z}, <)}$ cannot be written as a countable union of closed subsets of
$\mathbb{Z}^\omega$, proved via the Baire Category Theorem. -/
theorem not_exists_isClosed_iUnion_incSubseqSet_int_lt :
    ¬ ∃ F : ℕ → Set (ℕ → ℤ),
        (∀ m : ℕ, IsClosed (F m)) ∧ incSubseqSet ((· < ·) : ℤ → ℤ → Prop) = ⋃ m : ℕ, F m := by
  rintro ⟨F, hF_closed, hF_eq⟩
  let L := incSubseqSet ((· < ·) : ℤ → ℤ → Prop)
  let _ : PolishSpace (ℕ → ℤ) := TauCeti.polishSpace_pi_of_discreteTopology
  have hint_empty : interior L = ∅ :=
    interior_eq_empty_iff_dense_compl.mpr dense_compl_incSubseqSet_int_lt
  have hF_nd : ∀ m : ℕ, IsNowhereDense (F m) := fun m ↦ by
    rw [IsNowhereDense, (hF_closed m).closure_eq]
    have hFm_sub : F m ⊆ L := by
      change F m ⊆ incSubseqSet ((· < ·) : ℤ → ℤ → Prop)
      rw [hF_eq]
      exact subset_iUnion F m
    exact eq_empty_of_subset (interior_mono hFm_sub) hint_empty
  obtain ⟨U, hU_open, hL_eq⟩ := isGδ_iff_eq_iInter_nat.mp isGδ_incSubseqSet_int_lt
  have hU_dense : ∀ n : ℕ, Dense (U n) := fun n ↦
    dense_incSubseqSet_int_lt.mono (by rw [hL_eq]; exact iInter_subset U n)
  have hFc_dense : ∀ n : ℕ, Dense (F n)ᶜ := fun n ↦
    (isClosed_isNowhereDense_iff_compl.mp ⟨hF_closed n, hF_nd n⟩).2
  have hboth_dense : Dense (⋂ n : ℕ, U n ∩ (F n)ᶜ) :=
    dense_iInter_of_isOpen_nat
      (fun n ↦ (hU_open n).inter (hF_closed n).isOpen_compl)
      (fun n ↦ (hU_dense n).inter_of_isOpen_left (hFc_dense n) (hU_open n))
  have hempty : (⋂ n : ℕ, U n ∩ (F n)ᶜ) = ∅ := by
    ext y
    simp only [mem_iInter, mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]
    rintro hy
    have hyL : y ∈ incSubseqSet ((· < ·) : ℤ → ℤ → Prop) := by
      rw [hL_eq]
      exact mem_iInter.mpr fun n ↦ (hy n).1
    rw [hF_eq, mem_iUnion] at hyL
    rcases hyL with ⟨m, hym⟩
    exact (hy m).2 hym
  rw [hempty] at hboth_dense
  exact not_nonempty_empty hboth_dense.nonempty

/-- Fact 2.5 (`basics.tex:L50-64`, boldface $\boldsymbol{\Sigma}^0_2$ form): $L_{(\mathbb{Z}, <)}$
is $G_\delta$ and not $\boldsymbol{\Sigma}^0_2$ ($F_\sigma$). -/
theorem not_isBoldfaceSigma0_two_incSubseqSet_int_lt :
    ¬ Descriptive.IsBoldfaceSigma0 2 (incSubseqSet ((· < ·) : ℤ → ℤ → Prop)) := by
  rw [Descriptive.isBoldfaceSigma0_two_iff_exists_isClosed]
  exact not_exists_isClosed_iUnion_incSubseqSet_int_lt

/-- Corollary 2.6 (`basics.tex:L66-68`): the set $L_{(\mathbb{Z}, \le)}$ is Borel measurable in
$\mathbb{Z}^\omega$. -/
theorem measurableSet_borel_incSubseqSet_int_le :
    @MeasurableSet (ℕ → ℤ) (borel (ℕ → ℤ)) (incSubseqSet ((· ≤ ·) : ℤ → ℤ → Prop)) := by
  rw [incSubseqSet_le_eq_union]
  refine (measurableSet_borel_incSubseqSet_eq (X := ℤ)).union ?_
  rw [← BorelSpace.measurable_eq (α := ℕ → ℤ)]
  exact isGδ_incSubseqSet_int_lt.measurableSet

end BasicExamples

/-! ### 3. Section 3 Transfer Principles (`hard.tex`: Theorem 3.1 and Corollaries 3.2–3.3) -/

section ReductionTools

/-- Every map out of a countable $T_1$ space is Borel measurable (`borel X = ⊤`). -/
lemma measurable_borel_of_countable_t1 {X Z : Type*} [TopologicalSpace X] [T1Space X]
    [Countable X] [TopologicalSpace Z] (φ : X → Z) :
    @Measurable X Z (borel X) (borel Z) φ := by
  borelize X Z
  intro s _
  have hpre : φ ⁻¹' s = ⋃ x : {x : X // x ∈ φ ⁻¹' s}, ({x.1} : Set X) := by
    ext z
    simp
  rw [hpre]
  exact MeasurableSet.iUnion fun x ↦ isClosed_singleton.measurableSet

/-- Post-composition `x ↦ φ ∘ x` on sequence spaces `ℕ → X → ℕ → Y` is continuous whenever `X`
carries the discrete topology (`hard.tex:L15`). -/
lemma continuous_comp_seq_of_discrete {X Y : Type*} [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] (φ : X → Y) :
    Continuous (fun (x : ℕ → X) (n : ℕ) ↦ φ (x n)) :=
  continuous_pi fun n ↦ continuous_of_discreteTopology.comp (continuous_apply n)

/-- Post-composition `x ↦ φ ∘ x` on sequence spaces `ℕ → X → ℕ → Y` is Borel measurable for any
countable $T_1$ second-countable `X` and second-countable `Y` (covering both discrete carriers and
subspaces of `ℚ` or `ℝ`). -/
lemma measurable_borel_comp_seq {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] [Countable X] [TopologicalSpace Y] [SecondCountableTopology Y]
    (φ : X → Y) :
    @Measurable (ℕ → X) (ℕ → Y) (borel (ℕ → X)) (borel (ℕ → Y))
      (fun (x : ℕ → X) (n : ℕ) ↦ φ (x n)) := by
  borelize X Y
  rw [← BorelSpace.measurable_eq (α := ℕ → X), ← BorelSpace.measurable_eq (α := ℕ → Y)]
  have hφ : Measurable φ := measurable_borel_of_countable_t1 φ
  exact Measurable.of_eval fun n ↦ hφ.comp (measurable_pi_apply n)

/-- Borel reduction underlying Theorem 3.1 (`\label{generowanie}`, `hard.tex:L4-21`): if
`φ : X → Y` preserves and reflects existence of increasing subsequences (`x ∈ L_{(X, R)} ↔
(φ ∘ x) ∈ L_{(Y, S)}`), then $L_{(X, R)}$ is Borel reducible to $L_{(Y, S)}$. -/
theorem borelReducible_incSubseqSet_of_map {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] [Countable X] [TopologicalSpace Y] [SecondCountableTopology Y]
    {R : X → X → Prop} {S : Y → Y → Prop} (φ : X → Y)
    (hφ : ∀ x : ℕ → X, x ∈ incSubseqSet R ↔ (fun n ↦ φ (x n)) ∈ incSubseqSet S) :
    Set.BorelReducible (incSubseqSet R) (incSubseqSet S) := by
  refine ⟨fun x n ↦ φ (x n), measurable_borel_comp_seq φ, ?_⟩
  ext x
  exact (hφ x).symm

/-- Theorem 3.1 (`\label{generowanie}`, `hard.tex:L4-21`, general relation form): if `X` and `Y`
are countable ($T_1$ second-countable) spaces and `φ : X → Y` satisfies
`x ∈ L_{(X, R)} ↔ (φ ∘ x) ∈ L_{(Y, S)}` for all `x : ℕ → X`, then $\boldsymbol{\Sigma}^1_1$-
completeness of $L_{(X, R)}$ implies $\boldsymbol{\Sigma}^1_1$-completeness of $L_{(Y, S)}$. -/
theorem isAnalyticComplete_incSubseqSet_of_map {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] [Countable X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [Countable Y] {R : X → X → Prop} {S : Y → Y → Prop} (φ : X → Y)
    (hφ : ∀ x : ℕ → X, x ∈ incSubseqSet R ↔ (fun n ↦ φ (x n)) ∈ incSubseqSet S)
    (hX : IsAnalyticComplete (incSubseqSet R)) :
    IsAnalyticComplete (incSubseqSet S) :=
  IsAnalyticComplete.of_borelReducible
    (analyticSet_incSubseqSet_of_countable S)
    (borelReducible_incSubseqSet_of_map φ hφ)
    hX.isAnalyticHard

/-- Theorem 3.1 (`\label{generowanie}`, `hard.tex:L4-9`, poset form): if `(X, ≤)` and `(Y, ≤)` are
countable posets and `φ : X → Y` preserves and reflects existence of `≤`-increasing subsequences,
then $\boldsymbol{\Sigma}^1_1$-completeness transfers from $L_{(X, \le)}$ to $L_{(Y, \le)}$. -/
theorem isAnalyticComplete_incSubseqSet_le_of_map {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    [TopologicalSpace X] [T1Space X] [SecondCountableTopology X] [Countable X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [Countable Y] (φ : X → Y)
    (hφ : ∀ x : ℕ → X,
      x ∈ incSubseqSet (· ≤ · : X → X → Prop) ↔
        (fun n ↦ φ (x n)) ∈ incSubseqSet (· ≤ · : Y → Y → Prop))
    (hX : IsAnalyticComplete (incSubseqSet (· ≤ · : X → X → Prop))) :
    IsAnalyticComplete (incSubseqSet (· ≤ · : Y → Y → Prop)) :=
  isAnalyticComplete_incSubseqSet_of_map φ hφ hX

/-- Order-embedding specialization of Theorem 3.1: any relation embedding `φ : X → Y` satisfying
`R a b ↔ S (φ a) (φ b)` transfers $\boldsymbol{\Sigma}^1_1$-completeness from $L_{(X, R)}$ to
$L_{(Y, S)}$. -/
theorem isAnalyticComplete_incSubseqSet_of_rel_iff {X Y : Type*} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X] [Countable X] [TopologicalSpace Y] [SecondCountableTopology Y]
    [Countable Y] {R : X → X → Prop} {S : Y → Y → Prop} (φ : X → Y)
    (hrel : ∀ a b : X, R a b ↔ S (φ a) (φ b))
    (hX : IsAnalyticComplete (incSubseqSet R)) :
    IsAnalyticComplete (incSubseqSet S) := by
  refine isAnalyticComplete_incSubseqSet_of_map φ (fun x ↦ ?_) hX
  simp only [mem_incSubseqSet_iff, hrel]

/-- Corollary 3.2 (`\label{podzbior_analityczny}`, `hard.tex:L22-28`): if `X : Set Y`,
`S : Y → Y → Prop`, and $L_{(X, S|_X)}$ is $\boldsymbol{\Sigma}^1_1$-complete, then $L_{(Y, S)}$ is
$\boldsymbol{\Sigma}^1_1$-complete. -/
theorem isAnalyticComplete_incSubseqSet_of_subset {Y : Type*} [TopologicalSpace Y] [T1Space Y]
    [SecondCountableTopology Y] [Countable Y] (X : Set Y) (S : Y → Y → Prop)
    (hX : IsAnalyticComplete (incSubseqSet (fun a b : X ↦ S a.1 b.1))) :
    IsAnalyticComplete (incSubseqSet S) :=
  isAnalyticComplete_incSubseqSet_of_rel_iff (Subtype.val : X → Y) (fun _ _ ↦ Iff.rfl) hX

/-- Corollary 3.3 (`\label{izomorfizm_analityczny}`, `hard.tex:L30-36`): if `(X, ≤)` and `(Y, ≤)`
are order-isomorphic countable posets and $L_{(X, \le)}$ is $\boldsymbol{\Sigma}^1_1$-complete,
then $L_{(Y, \le)}$ is $\boldsymbol{\Sigma}^1_1$-complete. -/
theorem isAnalyticComplete_incSubseqSet_of_orderIso {X Y : Type*} [PartialOrder X] [PartialOrder Y]
    [TopologicalSpace X] [T1Space X] [SecondCountableTopology X] [Countable X]
    [TopologicalSpace Y] [SecondCountableTopology Y] [Countable Y] (e : X ≃o Y)
    (hX : IsAnalyticComplete (incSubseqSet (· ≤ · : X → X → Prop))) :
    IsAnalyticComplete (incSubseqSet (· ≤ · : Y → Y → Prop)) :=
  isAnalyticComplete_incSubseqSet_of_rel_iff e (fun a b ↦ (e.map_rel_iff (a := a) (b := b)).symm) hX

/-- Symmetric equivalence form of Corollary 3.3. -/
theorem isAnalyticComplete_incSubseqSet_iff_of_orderIso {X Y : Type*} [PartialOrder X]
    [PartialOrder Y] [TopologicalSpace X] [T1Space X] [SecondCountableTopology X] [Countable X]
    [TopologicalSpace Y] [T1Space Y] [SecondCountableTopology Y] [Countable Y] (e : X ≃o Y) :
    IsAnalyticComplete (incSubseqSet (· ≤ · : X → X → Prop)) ↔
      IsAnalyticComplete (incSubseqSet (· ≤ · : Y → Y → Prop)) :=
  ⟨isAnalyticComplete_incSubseqSet_of_orderIso e,
    isAnalyticComplete_incSubseqSet_of_orderIso e.symm⟩

end ReductionTools

end Papers.arxiv_2305_11333

end
