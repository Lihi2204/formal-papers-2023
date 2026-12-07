module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ghurumuruhan Ganesan, "A Probabilistic
   Model for Data Redundancy in the Feature Domain", arXiv:2309.13657 (v1),
   https://arxiv.org/abs/2309.13657. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MultiplicativeChernoff
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Sym.Card
public import Mathlib.Probability.UniformOn

/-!
# Core Definitions for Feature Domain Redundancy (`arXiv:2309.13657v1`)

This module defines the paper's core mathematical objects and their basic API for Ghurumuruhan
Ganesan, *"A Probabilistic Model for Data Redundancy in the Feature Domain"*
(`arXiv:2309.13657v1`, Section 2, `main.tex`, lines 224–458), under standard Lean axioms:

1. **Mutually good constrained sets (`main.tex`, lines 353–394)**:
   - `IsGoodnessFunction` (`Definition 1`), `IsIrreflexiveGoodness`, and
     `IsMutuallyGood`.
   - `SatisfiesConstraint`, `IsConstrainedSet`, `constraintViolationSet` (`h(I)`),
     `IsStepExtensibleConstraint`, and `IsExteriorGoodnessConstraint`.
   - `graphGoodness` (`f₀`), `graphExteriorGoodness`, `graphConstraint` (`g₀`).
   - `goodFractionAll`, `badFractionAll`, `goodFractionConstrained`, `badFractionConstrained`
     (`p_i`, `q_i`, displays `(2.13)`–`(2.14)`), and `validSampleTupleSet` (`J_k`).
2. **Feature domain redundancy model (`main.tex`, lines 231–240 and 276–302)**:
   - `IsConsistentConflict`, `IsLoopFreeConflict`, `correlationGraph` (`G ⊆ K_m`),
     `IsNiceFeatureSet` (for distinct pairs `u ≠ v` per edges of `K_m` and line 293),
     `maxNiceSetCard` (`N_m`), and `IsBernoulliEdgeFamily`.
   - `maxConflictCard`, `eventConflictBounded` (`E_τ`), `conflictConstraint`
     (display `(2.6)`), and `goodOutsideIndicator`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Finset SimpleGraph
open scoped ProbabilityTheory NNReal ENNReal

namespace Papers.arxiv_2309_13657

section MutuallyGoodDefs

variable {U E : Type*}

/-! ### Section 1: Goodness Functions, Mutually Good Sets, and Constraints -/

/-- **Goodness function** (`Definition 1`, `main.tex`, lines 355–359): a map
`f : Finset U → Finset U` satisfying `(i)` `S₁ ⊆ f S₂ ↔ S₂ ⊆ f S₁` and
`(ii)` `f (S₁ ∪ S₂) = f S₁ ∩ f S₂`. -/
def IsGoodnessFunction [DecidableEq U] (f : Finset U → Finset U) : Prop :=
  (∀ S₁ S₂ : Finset U, S₁ ⊆ f S₂ ↔ S₂ ⊆ f S₁) ∧
    (∀ S₁ S₂ : Finset U, f (S₁ ∪ S₂) = f S₁ ∩ f S₂)

lemma isGoodnessFunction_def [DecidableEq U] (f : Finset U → Finset U) :
    IsGoodnessFunction f ↔
      (∀ S₁ S₂ : Finset U, S₁ ⊆ f S₂ ↔ S₂ ⊆ f S₁) ∧
        (∀ S₁ S₂ : Finset U, f (S₁ ∪ S₂) = f S₁ ∩ f S₂) :=
  Iff.rfl

/-- A goodness function `f` is irreflexive if no element is good with respect to its own
singleton. -/
def IsIrreflexiveGoodness (f : Finset U → Finset U) : Prop :=
  ∀ x : U, x ∉ f {x}

lemma isIrreflexiveGoodness_def (f : Finset U → Finset U) :
    IsIrreflexiveGoodness f ↔ ∀ x : U, x ∉ f {x} :=
  Iff.rfl

/-- **Mutually good subset** (`main.tex`, line 360): `S` is mutually good with respect to `f` if
`S \ I ⊆ f I` for every subset `I ⊆ S`. -/
def IsMutuallyGood [DecidableEq U] (f : Finset U → Finset U) (S : Finset U) : Prop :=
  ∀ I ⊆ S, S \ I ⊆ f I

lemma isMutuallyGood_def [DecidableEq U] (f : Finset U → Finset U) (S : Finset U) :
    IsMutuallyGood f S ↔ ∀ I ⊆ S, S \ I ⊆ f I :=
  Iff.rfl

@[simp]
lemma isMutuallyGood_empty [DecidableEq U] (f : Finset U → Finset U) :
    IsMutuallyGood f ∅ := by
  intro I hI
  rw [Finset.subset_empty.mp hI, Finset.sdiff_self]
  exact Finset.empty_subset _

/-- An element `x : U` satisfies the `B`-constraint with respect to `I` if `g x I ∈ B`
(`main.tex`, line 368). -/
def SatisfiesConstraint (g : U → Finset U → E) (B : Set E) (I : Finset U) (x : U) : Prop :=
  g x I ∈ B

lemma satisfiesConstraint_def (g : U → Finset U → E) (B : Set E) (I : Finset U) (x : U) :
    SatisfiesConstraint g B I x ↔ g x I ∈ B :=
  Iff.rfl

/-- **`B`-constrained subset** (`main.tex`, line 368): `I` is `B`-constrained if every `y ∈ I`
satisfies `g y (I.erase y) ∈ B`. -/
def IsConstrainedSet [DecidableEq U] (g : U → Finset U → E) (B : Set E) (I : Finset U) : Prop :=
  ∀ y ∈ I, g y (I.erase y) ∈ B

lemma isConstrainedSet_def [DecidableEq U] (g : U → Finset U → E) (B : Set E) (I : Finset U) :
    IsConstrainedSet g B I ↔ ∀ y ∈ I, g y (I.erase y) ∈ B :=
  Iff.rfl

@[simp]
lemma isConstrainedSet_empty [DecidableEq U] (g : U → Finset U → E) (B : Set E) :
    IsConstrainedSet g B ∅ :=
  fun _ hy ↦ (Finset.notMem_empty _ hy).elim

/-- **Constraint violation set `h(I)`** (`main.tex`, line 368): `{x ∈ U | g x I ∉ B}`. -/
noncomputable def constraintViolationSet [Fintype U] (g : U → Finset U → E) (B : Set E)
    (I : Finset U) : Finset U := by
  classical
  exact Finset.univ.filter fun x ↦ g x I ∉ B

@[simp]
lemma mem_constraintViolationSet [Fintype U] {g : U → Finset U → E} {B : Set E} {I : Finset U}
    {x : U} :
    x ∈ constraintViolationSet g B I ↔ g x I ∉ B := by
  classical
  simp [constraintViolationSet]

/-- Step-extensibility of `(g, B)`: adjoining a non-violating element `x ∉ I` to a
`B`-constrained set `I` yields a `B`-constrained set `insert x I`. -/
def IsStepExtensibleConstraint [Fintype U] [DecidableEq U] (g : U → Finset U → E)
    (B : Set E) : Prop :=
  ∀ (I : Finset U) (x : U),
    IsConstrainedSet g B I → x ∉ constraintViolationSet g B I → x ∉ I →
      IsConstrainedSet g B (insert x I)

lemma isStepExtensibleConstraint_def [Fintype U] [DecidableEq U] (g : U → Finset U → E)
    (B : Set E) :
    IsStepExtensibleConstraint g B ↔
      ∀ (I : Finset U) (x : U),
        IsConstrainedSet g B I → x ∉ constraintViolationSet g B I → x ∉ I →
          IsConstrainedSet g B (insert x I) :=
  Iff.rfl

/-- Exteriority of `(f, g, B)`: for every `I`, every good element `x ∈ f I` that does not violate
the constraint lies outside `I`. -/
def IsExteriorGoodnessConstraint [Fintype U] [DecidableEq U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) : Prop :=
  ∀ I : Finset U, Disjoint I (f I \ constraintViolationSet g B I)

lemma isExteriorGoodnessConstraint_def [Fintype U] [DecidableEq U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) :
    IsExteriorGoodnessConstraint f g B ↔
      ∀ I : Finset U, Disjoint I (f I \ constraintViolationSet g B I) :=
  Iff.rfl

/-! ### Section 2: Graph Goodness and Constraint Examples -/

section GraphDefs

variable [Fintype U] [DecidableEq U] (G : SimpleGraph U) [DecidableRel G.Adj]

/-- The graph goodness function `f₀(S)` returning all vertices not adjacent to any vertex in `S`
(`main.tex`, lines 283 and 362). -/
def graphGoodness (S : Finset U) : Finset U :=
  Finset.univ.filter fun u ↦ ∀ v ∈ S, ¬ G.Adj u v

lemma graphGoodness_def (S : Finset U) :
    graphGoodness G S = Finset.univ.filter fun u ↦ ∀ v ∈ S, ¬ G.Adj u v := by
  rfl

@[simp]
lemma mem_graphGoodness_iff {S : Finset U} {u : U} :
    u ∈ graphGoodness G S ↔ ∀ v ∈ S, ¬ G.Adj u v := by
  simp [graphGoodness]

@[simp]
lemma graphGoodness_empty : graphGoodness G ∅ = Finset.univ := by
  ext u
  simp

/-- The exterior graph goodness function returning all vertices `u ∉ S` not adjacent to any vertex
in `S`. -/
def graphExteriorGoodness (S : Finset U) : Finset U :=
  Finset.univ.filter fun u ↦ u ∉ S ∧ ∀ v ∈ S, ¬ G.Adj u v

lemma graphExteriorGoodness_def (S : Finset U) :
    graphExteriorGoodness G S = Finset.univ.filter fun u ↦ u ∉ S ∧ ∀ v ∈ S, ¬ G.Adj u v := by
  rfl

@[simp]
lemma mem_graphExteriorGoodness_iff {S : Finset U} {u : U} :
    u ∈ graphExteriorGoodness G S ↔ u ∉ S ∧ ∀ v ∈ S, ¬ G.Adj u v := by
  simp [graphExteriorGoodness]

/-- The binary graph constraint `g₀(x, I)` (`main.tex`, line 370) equal to `1` if `x` is not
adjacent to any vertex of `I` and `0` otherwise. -/
def graphConstraint (x : U) (I : Finset U) : ℕ :=
  if ∀ v ∈ I, ¬ G.Adj x v then 1 else 0

lemma graphConstraint_def (x : U) (I : Finset U) :
    graphConstraint G x I = if ∀ v ∈ I, ¬ G.Adj x v then 1 else 0 := by
  rfl

@[simp]
lemma graphConstraint_eq_one_iff (x : U) (I : Finset U) :
    graphConstraint G x I = 1 ↔ ∀ v ∈ I, ¬ G.Adj x v := by
  simp [graphConstraint]

end GraphDefs

/-! ### Section 3: Good/Bad Fractions (displays `(2.13)`–`(2.14)`) and Sample Tuples -/

section FractionsDefs

variable [Fintype U]

/-- The minimum fraction `p_i` of `f`-good elements over all subsets `I ⊆ U` of cardinality at most
`i` (`main.tex`, line 395). -/
noncomputable def goodFractionAll (f : Finset U → Finset U) (i : ℕ) : ℝ :=
  ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i).inf' ⟨∅, by simp⟩
    fun I ↦ (#(f I) : ℝ)) / (Fintype.card U : ℝ)

lemma goodFractionAll_def (f : Finset U → Finset U) (i : ℕ) :
    goodFractionAll f i =
      ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i).inf' ⟨∅, by simp⟩
        fun I ↦ (#(f I) : ℝ)) / (Fintype.card U : ℝ) := by
  rfl

/-- The maximum fraction `q_i` of constraint-violating elements over all subsets `I ⊆ U` of
cardinality at most `i` (`main.tex`, line 395). -/
noncomputable def badFractionAll (g : U → Finset U → E) (B : Set E) (i : ℕ) : ℝ :=
  ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i).sup' ⟨∅, by simp⟩
    fun I ↦ (#(constraintViolationSet g B I) : ℝ)) / (Fintype.card U : ℝ)

lemma badFractionAll_def (g : U → Finset U → E) (B : Set E) (i : ℕ) :
    badFractionAll g B i =
      ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i).sup' ⟨∅, by simp⟩
        fun I ↦ (#(constraintViolationSet g B I) : ℝ)) / (Fintype.card U : ℝ) := by
  rfl

/-- The minimum fraction `p_i` of `f`-good elements over all `B`-constrained subsets `I ⊆ U` of
cardinality at most `i` (display `(2.13)`, `main.tex`, lines 385–387). -/
noncomputable def goodFractionConstrained [DecidableEq U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) (i : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i ∧ IsConstrainedSet g B I).inf'
    ⟨∅, by simp [isConstrainedSet_empty]⟩ fun I ↦ (#(f I) : ℝ)) / (Fintype.card U : ℝ)

lemma goodFractionConstrained_def [DecidableEq U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) (i : ℕ) :
    goodFractionConstrained f g B i = by
      classical
      exact ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i ∧ IsConstrainedSet g B I).inf'
        ⟨∅, by simp [isConstrainedSet_empty]⟩ fun I ↦ (#(f I) : ℝ)) / (Fintype.card U : ℝ) := by
  rfl

/-- The maximum fraction `q_i` of constraint-violating elements over all `B`-constrained subsets
`I ⊆ U` of cardinality at most `i` (display `(2.14)`, `main.tex`, lines 389–391). -/
noncomputable def badFractionConstrained [DecidableEq U] (g : U → Finset U → E) (B : Set E)
    (i : ℕ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i ∧ IsConstrainedSet g B I).sup'
    ⟨∅, by simp [isConstrainedSet_empty]⟩
    fun I ↦ (#(constraintViolationSet g B I) : ℝ)) / (Fintype.card U : ℝ)

lemma badFractionConstrained_def [DecidableEq U] (g : U → Finset U → E) (B : Set E)
    (i : ℕ) :
    badFractionConstrained g B i = by
      classical
      exact ((Finset.univ.filter fun I : Finset U ↦ #I ≤ i ∧ IsConstrainedSet g B I).sup'
        ⟨∅, by simp [isConstrainedSet_empty]⟩
        fun I ↦ (#(constraintViolationSet g B I) : ℝ)) / (Fintype.card U : ℝ) := by
  rfl

lemma goodFractionAll_mul_card_le {f : Finset U → Finset U} {i : ℕ} {I : Finset U}
    (hI : #I ≤ i) :
    goodFractionAll f i * (Fintype.card U : ℝ) ≤ #(f I) := by
  by_cases hN : Fintype.card U = 0
  · simp [hN]
  · rw [goodFractionAll_def, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
    exact Finset.inf'_le (fun J : Finset U ↦ (#(f J) : ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

lemma goodFractionAll_lt_iff_exists [Nonempty U] {f : Finset U → Finset U} {i : ℕ} {c : ℝ} :
    goodFractionAll f i < c ↔
      ∃ I : Finset U, #I ≤ i ∧ (#(f I) : ℝ) < c * (Fintype.card U : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  unfold goodFractionAll
  rw [div_lt_iff₀ hN]
  constructor
  · intro h
    obtain ⟨I, hI, hlt⟩ := (Finset.inf'_lt_iff _).mp h
    exact ⟨I, (Finset.mem_filter.mp hI).2, hlt⟩
  · rintro ⟨I, hI, hlt⟩
    exact (Finset.inf'_lt_iff _).mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩, hlt⟩

lemma lt_goodFractionAll_iff [Nonempty U] {f : Finset U → Finset U} {i : ℕ} {c : ℝ} :
    c < goodFractionAll f i ↔
      ∀ I : Finset U, #I ≤ i → c * (Fintype.card U : ℝ) < (#(f I) : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  unfold goodFractionAll
  rw [lt_div_iff₀ hN]
  exact ⟨fun h I hI ↦ h.trans_le (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)),
    fun h ↦ (Finset.lt_inf'_iff _).mpr fun I hI ↦ h I (Finset.mem_filter.mp hI).2⟩

lemma le_goodFractionAll_iff [Nonempty U] {f : Finset U → Finset U} {i : ℕ} {c : ℝ} :
    c ≤ goodFractionAll f i ↔
      ∀ I : Finset U, #I ≤ i → c * (Fintype.card U : ℝ) ≤ (#(f I) : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  unfold goodFractionAll
  rw [le_div_iff₀ hN]
  exact ⟨fun h I hI ↦ h.trans (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)),
    fun h ↦ Finset.le_inf' _ _ fun I hI ↦ h I (Finset.mem_filter.mp hI).2⟩

lemma le_badFractionAll_mul_card [Nonempty U] {g : U → Finset U → E} {B : Set E} {i : ℕ}
    {I : Finset U} (hI : #I ≤ i) :
    (#(constraintViolationSet g B I) : ℝ) ≤ badFractionAll g B i * (Fintype.card U : ℝ) := by
  unfold badFractionAll
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact Finset.le_sup' (fun J : Finset U ↦ (#(constraintViolationSet g B J) : ℝ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)

lemma badFractionAll_le_iff [Nonempty U] {g : U → Finset U → E} {B : Set E} {i : ℕ} {c : ℝ} :
    badFractionAll g B i ≤ c ↔
      ∀ I : Finset U, #I ≤ i →
        (#(constraintViolationSet g B I) : ℝ) ≤ c * (Fintype.card U : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  unfold badFractionAll
  rw [div_le_iff₀ hN]
  exact ⟨fun h I hI ↦ (Finset.le_sup' _ (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩)).trans h,
    fun h ↦ Finset.sup'_le _ _ fun I hI ↦ h I (Finset.mem_filter.mp hI).2⟩

lemma lt_badFractionAll_iff_exists [Nonempty U] {g : U → Finset U → E} {B : Set E} {i : ℕ}
    {c : ℝ} :
    c < badFractionAll g B i ↔
      ∃ I : Finset U, #I ≤ i ∧
        c * (Fintype.card U : ℝ) < (#(constraintViolationSet g B I) : ℝ) := by
  have hN : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  unfold badFractionAll
  rw [lt_div_iff₀ hN]
  constructor
  · intro h
    obtain ⟨I, hI, hlt⟩ := (Finset.lt_sup'_iff _).mp h
    exact ⟨I, (Finset.mem_filter.mp hI).2, hlt⟩
  · rintro ⟨I, hI, hlt⟩
    exact (Finset.lt_sup'_iff _).mpr ⟨I, Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI⟩, hlt⟩

lemma goodFractionConstrained_mul_card_le [DecidableEq U] {f : Finset U → Finset U}
    {g : U → Finset U → E} {B : Set E} {i : ℕ} {I : Finset U} (hI : #I ≤ i)
    (hC : IsConstrainedSet g B I) :
    goodFractionConstrained f g B i * (Fintype.card U : ℝ) ≤ #(f I) := by
  classical
  unfold goodFractionConstrained
  by_cases hN : Fintype.card U = 0
  · simp [hN]
  · rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hN)]
    exact Finset.inf'_le (fun J : Finset U ↦ (#(f J) : ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI, hC⟩)

lemma le_badFractionConstrained_mul_card [DecidableEq U] [Nonempty U] {g : U → Finset U → E}
    {B : Set E} {i : ℕ} {I : Finset U} (hI : #I ≤ i) (hC : IsConstrainedSet g B I) :
    (#(constraintViolationSet g B I) : ℝ) ≤
      badFractionConstrained g B i * (Fintype.card U : ℝ) := by
  classical
  unfold badFractionConstrained
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  exact Finset.le_sup' (fun J : Finset U ↦ (#(constraintViolationSet g B J) : ℝ))
    (Finset.mem_filter.mpr ⟨Finset.mem_univ I, hI, hC⟩)

/-- Minimizing over all sets of size `≤ i` yields a lower bound on minimizing over `B`-constrained
sets of size `≤ i`. -/
theorem goodFractionAll_le_goodFractionConstrained [DecidableEq U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) (i : ℕ) :
    goodFractionAll f i ≤ goodFractionConstrained f g B i := by
  classical
  unfold goodFractionAll goodFractionConstrained
  gcongr
  exact Finset.le_inf' _ _ fun I hI ↦
    Finset.inf'_le (fun J : Finset U ↦ (#(f J) : ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, (Finset.mem_filter.mp hI).2.1⟩)

/-- Maximizing over `B`-constrained sets of size `≤ i` is bounded above by maximizing over all sets
of size `≤ i`. -/
theorem badFractionConstrained_le_badFractionAll [DecidableEq U] (g : U → Finset U → E)
    (B : Set E) (i : ℕ) :
    badFractionConstrained g B i ≤ badFractionAll g B i := by
  classical
  unfold badFractionConstrained badFractionAll
  gcongr
  exact Finset.sup'_le _ _ fun I hI ↦
    Finset.le_sup' (fun J : Finset U ↦ (#(constraintViolationSet g B J) : ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, (Finset.mem_filter.mp hI).2.1⟩)

/-- The unrestricted minimum good fraction `p_i` is antitone in `i`. -/
theorem goodFractionAll_antitone (f : Finset U → Finset U) :
    Antitone (goodFractionAll f) := by
  intro i j hij
  unfold goodFractionAll
  gcongr
  exact Finset.le_inf' _ _ fun I hI ↦
    Finset.inf'_le (fun J : Finset U ↦ (#(f J) : ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, ((Finset.mem_filter.mp hI).2).trans hij⟩)

/-- The constrained minimum good fraction `p_i` is antitone in `i`. -/
theorem goodFractionConstrained_antitone [DecidableEq U] (f : Finset U → Finset U)
    (g : U → Finset U → E) (B : Set E) :
    Antitone (goodFractionConstrained f g B) := by
  classical
  intro i j hij
  unfold goodFractionConstrained
  gcongr
  exact Finset.le_inf' _ _ fun I hI ↦
    Finset.inf'_le (fun J : Finset U ↦ (#(f J) : ℝ))
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ I, ((Finset.mem_filter.mp hI).2.1).trans hij,
          (Finset.mem_filter.mp hI).2.2⟩)

/-- The unrestricted maximum bad fraction `q_i` is monotone in `i`. -/
theorem badFractionAll_monotone (g : U → Finset U → E) (B : Set E) :
    Monotone (badFractionAll g B) := by
  intro i j hij
  unfold badFractionAll
  gcongr
  exact Finset.sup'_le _ _ fun I hI ↦
    Finset.le_sup' (fun J : Finset U ↦ (#(constraintViolationSet g B J) : ℝ))
      (Finset.mem_filter.mpr ⟨Finset.mem_univ I, ((Finset.mem_filter.mp hI).2).trans hij⟩)

/-- The constrained maximum bad fraction `q_i` is monotone in `i`. -/
theorem badFractionConstrained_monotone [DecidableEq U] (g : U → Finset U → E) (B : Set E) :
    Monotone (badFractionConstrained g B) := by
  classical
  intro i j hij
  unfold badFractionConstrained
  gcongr
  exact Finset.sup'_le _ _ fun I hI ↦
    Finset.le_sup' (fun J : Finset U ↦ (#(constraintViolationSet g B J) : ℝ))
      (Finset.mem_filter.mpr
        ⟨Finset.mem_univ I, ((Finset.mem_filter.mp hI).2.1).trans hij,
          (Finset.mem_filter.mp hI).2.2⟩)

/-- At index `0` (the empty set), `goodFractionConstrained` equals `1` when `f ∅ = Finset.univ`. -/
lemma goodFractionConstrained_zero_of_map_empty [DecidableEq U] [Nonempty U]
    {f : Finset U → Finset U} (hf0 : f ∅ = Finset.univ) (g : U → Finset U → E) (B : Set E) :
    goodFractionConstrained f g B 0 = 1 := by
  classical
  unfold goodFractionConstrained
  have hinf :
      ((Finset.univ.filter fun I : Finset U ↦ #I ≤ 0 ∧ IsConstrainedSet g B I).inf'
        ⟨∅, by simp [isConstrainedSet_empty]⟩ fun I ↦ (#(f I) : ℝ)) = (Fintype.card U : ℝ) := by
    refine le_antisymm ?_ ?_
    · rw [← Finset.card_univ, ← hf0]
      exact Finset.inf'_le (fun I : Finset U ↦ (#(f I) : ℝ))
        (Finset.mem_filter.mpr ⟨Finset.mem_univ (∅ : Finset U), by simp⟩)
    · refine Finset.le_inf' _ _ fun I hI ↦ ?_
      have hI0 : I = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (Finset.mem_filter.mp hI).2.1)
      rw [hI0, hf0, Finset.card_univ]
  rw [hinf, div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

end FractionsDefs

/-- The event `J_k` of `k`-tuples `X : Fin k → U` with pairwise distinct entries whose image is
both `f`-mutually good and `B`-constrained (`main.tex`, line 405). -/
def validSampleTupleSet [DecidableEq U] (f : Finset U → Finset U) (g : U → Finset U → E)
    (B : Set E) (k : ℕ) : Set (Fin k → U) :=
  {X | Function.Injective X ∧ IsMutuallyGood f (Finset.univ.image X) ∧
    IsConstrainedSet g B (Finset.univ.image X)}

lemma validSampleTupleSet_def [DecidableEq U] (f : Finset U → Finset U) (g : U → Finset U → E)
    (B : Set E) (k : ℕ) :
    validSampleTupleSet f g B k =
      {X | Function.Injective X ∧ IsMutuallyGood f (Finset.univ.image X) ∧
        IsConstrainedSet g B (Finset.univ.image X)} := by
  rfl

@[simp]
lemma mem_validSampleTupleSet [DecidableEq U] {f : Finset U → Finset U} {g : U → Finset U → E}
    {B : Set E} {k : ℕ} {X : Fin k → U} :
    X ∈ validSampleTupleSet f g B k ↔
      Function.Injective X ∧ IsMutuallyGood f (Finset.univ.image X) ∧
        IsConstrainedSet g B (Finset.univ.image X) :=
  Iff.rfl

end MutuallyGoodDefs

/-! ### Section 4: Feature Domain Redundancy Model (`main.tex`, lines 231–240 and 276–302) -/

/-- **Consistent multicollinearity conflict sets** (`main.tex`, line 232): a family of conflict
subsets `T : V → Finset V` is consistent if `u ∈ T v ↔ v ∈ T u` for all features `u, v : V`. -/
def IsConsistentConflict {V : Type*} (T : V → Finset V) : Prop :=
  ∀ u v : V, u ∈ T v ↔ v ∈ T u

lemma isConsistentConflict_def {V : Type*} (T : V → Finset V) :
    IsConsistentConflict T ↔ ∀ u v : V, u ∈ T v ↔ v ∈ T u :=
  Iff.rfl

lemma IsConsistentConflict.mem_comm {V : Type*} {T : V → Finset V}
    (hT : IsConsistentConflict T) (u v : V) :
    u ∈ T v ↔ v ∈ T u :=
  hT u v

/-- **Loop-free multicollinearity conflict sets**: no feature `v` belongs to its own conflict set
`T v`. -/
def IsLoopFreeConflict {V : Type*} (T : V → Finset V) : Prop :=
  ∀ v : V, v ∉ T v

lemma isLoopFreeConflict_def {V : Type*} (T : V → Finset V) :
    IsLoopFreeConflict T ↔ ∀ v : V, v ∉ T v :=
  Iff.rfl

/-- **Pairwise correlation graph $G \subseteq K_m$** (`main.tex`, line 268): the simple graph on
feature set `V` obtained by retaining all off-diagonal edges `{u, v}` satisfying `x s(u, v) = 1`. -/
def correlationGraph {V : Type*} (x : Sym2 V → ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel (fun u v ↦ x s(u, v) = 1)

@[simp, grind =]
theorem correlationGraph_adj {V : Type*} (x : Sym2 V → ℕ) (u v : V) :
    (correlationGraph x).Adj u v ↔ u ≠ v ∧ x s(u, v) = 1 := by
  simp [correlationGraph, SimpleGraph.fromRel_adj, Sym2.eq_swap]

/-- Decidable adjacency instance for `correlationGraph x` when `V` has decidable equality. -/
instance instDecidableRelCorrelationGraphAdj {V : Type*} [DecidableEq V] (x : Sym2 V → ℕ) :
    DecidableRel (correlationGraph x).Adj :=
  fun u v ↦ decidable_of_iff' _ (correlationGraph_adj x u v)

/-- **Nice feature subset** (`main.tex`, lines 232–234 and 268): a subset `D : Finset V` of
features is *nice* with respect to pairwise edge indicators `x : Sym2 V → ℕ` and conflict sets
`T : V → Finset V` if:
(i) for all distinct `u, v ∈ D`, `x s(u, v) = 0`, and
(ii) for all distinct `u, v ∈ D`, `u ∉ T v`. -/
def IsNiceFeatureSet {V : Type*} (x : Sym2 V → ℕ) (T : V → Finset V) (D : Finset V) : Prop :=
  (∀ u ∈ D, ∀ v ∈ D, u ≠ v → x s(u, v) = 0) ∧ (∀ u ∈ D, ∀ v ∈ D, u ≠ v → u ∉ T v)

lemma isNiceFeatureSet_def {V : Type*} (x : Sym2 V → ℕ) (T : V → Finset V) (D : Finset V) :
    IsNiceFeatureSet x T D ↔
      (∀ u ∈ D, ∀ v ∈ D, u ≠ v → x s(u, v) = 0) ∧ (∀ u ∈ D, ∀ v ∈ D, u ≠ v → u ∉ T v) :=
  Iff.rfl

@[simp]
theorem isNiceFeatureSet_empty {V : Type*} (x : Sym2 V → ℕ) (T : V → Finset V) :
    IsNiceFeatureSet x T ∅ := by
  simp [IsNiceFeatureSet]

@[simp]
theorem isNiceFeatureSet_singleton {V : Type*} (x : Sym2 V → ℕ) (T : V → Finset V) (v : V) :
    IsNiceFeatureSet x T {v} := by
  simp [IsNiceFeatureSet]

theorem IsNiceFeatureSet.subset {V : Type*} {x : Sym2 V → ℕ} {T : V → Finset V}
    {D₁ D₂ : Finset V} (hD : IsNiceFeatureSet x T D₂) (hsub : D₁ ⊆ D₂) :
    IsNiceFeatureSet x T D₁ :=
  ⟨fun u hu v hv ↦ hD.1 u (hsub hu) v (hsub hv), fun u hu v hv ↦ hD.2 u (hsub hu) v (hsub hv)⟩

/-- **Maximum nice feature set cardinality $N_m$** (`main.tex`, line 240): the largest size of a
nice subset of `V`. -/
noncomputable def maxNiceSetCard {V : Type*} [Fintype V]
    (x : Sym2 V → ℕ) (T : V → Finset V) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Finset V)).filter (IsNiceFeatureSet x T)).sup' ⟨∅, by simp⟩
    Finset.card

lemma maxNiceSetCard_def {V : Type*} [Fintype V] (x : Sym2 V → ℕ) (T : V → Finset V) :
    maxNiceSetCard x T = by
      classical
      exact ((Finset.univ : Finset (Finset V)).filter (IsNiceFeatureSet x T)).sup' ⟨∅, by simp⟩
        Finset.card := by
  rfl

/-- Every nice feature subset `D` has cardinality at most `maxNiceSetCard x T`. -/
theorem card_le_maxNiceSetCard_of_isNiceFeatureSet {V : Type*} [Fintype V]
    {x : Sym2 V → ℕ} {T : V → Finset V} {D : Finset V} (hD : IsNiceFeatureSet x T D) :
    #D ≤ maxNiceSetCard x T := by
  classical
  exact Finset.le_sup' Finset.card (Finset.mem_filter.mpr ⟨Finset.mem_univ D, hD⟩)

/-- There exists a nice feature subset `D` attaining `maxNiceSetCard x T`. -/
theorem exists_isNiceFeatureSet_card_eq_maxNiceSetCard {V : Type*} [Fintype V]
    (x : Sym2 V → ℕ) (T : V → Finset V) :
    ∃ D : Finset V, IsNiceFeatureSet x T D ∧ #D = maxNiceSetCard x T := by
  classical
  have hne : ((Finset.univ : Finset (Finset V)).filter (IsNiceFeatureSet x T)).Nonempty :=
    ⟨∅, by simp⟩
  obtain ⟨D, hD, hcard⟩ := Finset.exists_mem_eq_sup' hne Finset.card
  exact ⟨D, (Finset.mem_filter.mp hD).2, hcard.symm⟩

/-- `k ≤ maxNiceSetCard x T` if and only if there exists a nice feature subset of size `k`. -/
theorem le_maxNiceSetCard_iff_exists_isNiceFeatureSet {V : Type*} [Fintype V]
    (x : Sym2 V → ℕ) (T : V → Finset V) (k : ℕ) :
    k ≤ maxNiceSetCard x T ↔ ∃ D : Finset V, IsNiceFeatureSet x T D ∧ #D = k := by
  constructor
  · intro hk
    obtain ⟨D₀, hD₀, hcard₀⟩ := exists_isNiceFeatureSet_card_eq_maxNiceSetCard x T
    obtain ⟨D, hsub, rfl⟩ := Finset.exists_subset_card_eq (hcard₀.symm ▸ hk)
    exact ⟨D, hD₀.subset hsub, rfl⟩
  · rintro ⟨D, hD, rfl⟩
    exact card_le_maxNiceSetCard_of_isNiceFeatureSet hD

/-- The maximum nice feature set size never exceeds `Fintype.card V`. -/
theorem maxNiceSetCard_le_card_univ {V : Type*} [Fintype V]
    (x : Sym2 V → ℕ) (T : V → Finset V) :
    maxNiceSetCard x T ≤ Fintype.card V := by
  obtain ⟨D, _, hcard⟩ := exists_isNiceFeatureSet_card_eq_maxNiceSetCard x T
  exact hcard ▸ Finset.card_le_univ D

/-- Whenever `V` is nonempty, `1 ≤ maxNiceSetCard x T` because every singleton is nice. -/
theorem one_le_maxNiceSetCard {V : Type*} [Fintype V] [Nonempty V]
    (x : Sym2 V → ℕ) (T : V → Finset V) :
    1 ≤ maxNiceSetCard x T := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using card_le_maxNiceSetCard_of_isNiceFeatureSet (isNiceFeatureSet_singleton x T v)

/-- **Bernoulli edge indicator model on $K_m$** (`main.tex`, lines 231–232): a family of random edge
indicators `X : Sym2 (Fin m) → Ω → ℕ` whose off-diagonal indicators on
`E(K_m) = (⊤ : SimpleGraph (Fin m)).edgeFinset` are mutually independent with common law
`Ber((1 : ℕ), 0, p)`. -/
structure IsBernoulliEdgeFamily {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (p : unitInterval)
    (P : Measure Ω) (X : Sym2 (Fin m) → Ω → ℕ) : Prop where
  /-- Mutual independence of the off-diagonal edge indicators indexed by `E(K_m)`. -/
  indep_offDiag :
    ProbabilityTheory.iIndepFun
      (fun (e : (⊤ : SimpleGraph (Fin m)).edgeFinset) ω ↦ X e.1 ω) P
  /-- Common `Ber(1, 0, p)` marginal law for every off-diagonal edge `e ∈ E(K_m)`. -/
  hasLaw_offDiag :
    ∀ e ∈ (⊤ : SimpleGraph (Fin m)).edgeFinset,
      ProbabilityTheory.HasLaw (X e) Ber((1 : ℕ), 0, p) P

/-- Every `IsBernoulliEdgeFamily` lives on a probability space `(Ω, P)`. -/
theorem IsBernoulliEdgeFamily.isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    {p : unitInterval} {P : Measure Ω} {X : Sym2 (Fin m) → Ω → ℕ}
    (hX : IsBernoulliEdgeFamily m p P X) :
    IsProbabilityMeasure P :=
  hX.indep_offDiag.isProbabilityMeasure

/-- The canonical Bernoulli product space `Ω = Sym2 (Fin m) → ℕ` equipped with
`Measure.pi (fun _ ↦ Ber((1 : ℕ), 0, p))` and coordinate evaluation satisfies
`IsBernoulliEdgeFamily`. -/
theorem isBernoulliEdgeFamily_pi_bernoulliMeasure (m : ℕ) (p : unitInterval) :
    IsBernoulliEdgeFamily m p
      (Measure.pi fun _ : Sym2 (Fin m) ↦ Ber((1 : ℕ), 0, p)) (fun e ω ↦ ω e) where
  indep_offDiag :=
    (ProbabilityTheory.iIndepFun_eval_pi_bernoulliMeasure (Sym2 (Fin m)) p).precomp
      Subtype.val_injective
  hasLaw_offDiag e _ := ProbabilityTheory.hasLaw_eval_pi_bernoulliMeasure p e

/-- **Maximum conflict cardinality** $\max_{v \in V} \#\mathcal{T}(v)$ (`main.tex`, line 247). -/
def maxConflictCard {V : Type*} [Fintype V] (T : V → Finset V) : ℕ :=
  Finset.univ.sup fun v : V ↦ #(T v)

lemma maxConflictCard_def {V : Type*} [Fintype V] (T : V → Finset V) :
    maxConflictCard T = Finset.univ.sup fun v : V ↦ #(T v) := by
  rfl

/-- Each feature conflict set `T v` has cardinality at most `maxConflictCard T`. -/
lemma card_le_maxConflictCard {V : Type*} [Fintype V] (T : V → Finset V) (v : V) :
    #(T v) ≤ maxConflictCard T :=
  Finset.le_sup (f := fun w : V ↦ #(T w)) (Finset.mem_univ v)

/-- **Bounded-conflict event $E_\tau$** (`main.tex`, line 277):
`E_τ = {ω | max_v #(T ω v) ≤ τ * m ^ γ}`. -/
def eventConflictBounded {Ω : Type*} (m : ℕ) (T : Ω → Fin m → Finset (Fin m))
    (τ γ : ℝ) : Set Ω :=
  {ω | (maxConflictCard (T ω) : ℝ) ≤ τ * (m : ℝ) ^ γ}

lemma eventConflictBounded_def {Ω : Type*} (m : ℕ) (T : Ω → Fin m → Finset (Fin m))
    (τ γ : ℝ) :
    eventConflictBounded m T τ γ = {ω | (maxConflictCard (T ω) : ℝ) ≤ τ * (m : ℝ) ^ γ} := by
  rfl

@[simp]
lemma mem_eventConflictBounded {Ω : Type*} {m : ℕ} {T : Ω → Fin m → Finset (Fin m)}
    {τ γ : ℝ} {ω : Ω} :
    ω ∈ eventConflictBounded m T τ γ ↔ (maxConflictCard (T ω) : ℝ) ≤ τ * (m : ℝ) ^ γ :=
  Iff.rfl

/-- **Multicollinearity conflict constraint** (equation (2.6), `main.tex`,
lines 284–293): with `E = {0, 1}` and target `B = {1}`, `conflictConstraint T x J` equals `0`
when `x ∈ ⋃ v ∈ J, (T v ∪ {v})` and `1` otherwise. -/
def conflictConstraint {V : Type*} [DecidableEq V] (T : V → Finset V) (x : V)
    (J : Finset V) : ℕ :=
  if x ∈ J ∨ ∃ v ∈ J, x ∈ T v then 0 else 1

lemma conflictConstraint_def {V : Type*} [DecidableEq V] (T : V → Finset V) (x : V)
    (J : Finset V) :
    conflictConstraint T x J = if x ∈ J ∨ ∃ v ∈ J, x ∈ T v then 0 else 1 := by
  rfl

@[simp]
lemma conflictConstraint_eq_one_iff {V : Type*} [DecidableEq V] (T : V → Finset V)
    (x : V) (J : Finset V) :
    conflictConstraint T x J = 1 ↔ x ∉ J ∧ ∀ v ∈ J, x ∉ T v := by
  simp [conflictConstraint, not_or]

/-- Indicator that vertex `u` is adjacent to no vertex of `S` in `correlationGraph x`
(`1` if `∀ v ∈ S, x s(u, v) ≠ 1`, else `0`). -/
def goodOutsideIndicator {V : Type*} (x : Sym2 V → ℕ) (S : Finset V) (u : V) : ℝ :=
  if ∀ v ∈ S, x s(u, v) ≠ 1 then 1 else 0

lemma goodOutsideIndicator_def {V : Type*} (x : Sym2 V → ℕ) (S : Finset V) (u : V) :
    goodOutsideIndicator x S u = if ∀ v ∈ S, x s(u, v) ≠ 1 then 1 else 0 := by
  rfl

@[simp]
lemma goodOutsideIndicator_eq_one_iff {V : Type*} {x : Sym2 V → ℕ} {S : Finset V} {u : V} :
    goodOutsideIndicator x S u = 1 ↔ ∀ v ∈ S, x s(u, v) ≠ 1 := by
  simp [goodOutsideIndicator]

@[simp]
lemma goodOutsideIndicator_eq_zero_iff {V : Type*} {x : Sym2 V → ℕ} {S : Finset V} {u : V} :
    goodOutsideIndicator x S u = 0 ↔ ¬ ∀ v ∈ S, x s(u, v) ≠ 1 := by
  simp [goodOutsideIndicator]

/-- The outside-goodness indicator always lies in `[0, 1]`. -/
lemma goodOutsideIndicator_mem_Icc {V : Type*} (x : Sym2 V → ℕ) (S : Finset V) (u : V) :
    goodOutsideIndicator x S u ∈ Set.Icc (0 : ℝ) 1 := by
  rw [goodOutsideIndicator_def]
  split_ifs <;> simp

end Papers.arxiv_2309_13657
