module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vivekanand Paligadu, Oliver Johnson,
   Matthew Aldridge, "Small Error Algorithms for Tropical Group Testing", arXiv:2309.07264 (v2),
   https://arxiv.org/abs/2309.07264v2 (arXiv:2309.07264v2), DOI:
   https://doi.org/10.1109/tit.2024.3445271. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Multinomial.Deficient
public import Mathlib.Data.Fintype.WithTopBot
public import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
public import Mathlib.Probability.Distributions.Uniform

/-!
# Tropical Group Testing Model (`arXiv:2309.07264v2`, Section 2)

Formalization of the probabilistic and combinatorial model of non-adaptive tropical group testing
from Section 2 of *Small Error Algorithms for Tropical Group Testing* by Paligadu, Johnson, and
Aldridge (`arXiv:2309.07264v2`, `revised.tex`, lines 173–279).

## Main declarations

- **Carriers & outcomes**: `TestMatrix`, `DefectivityLevel`, `card_defectivityLevel`,
  `card_outcomeVectors`, `defectivityLevel_bot_eq_coe_zero`, `testOutcome`, `itemMaxOutcome`,
  `itemMaxOutcome_le`.
- **Predicates & counters**: `IsPossiblyDefectiveAt`, `IsIntruding`,
  `isTestedItem`, `testedNondefCount`, `untestedNondefCount`, `intrudingNondefCount`,
  `intrudingNondefCount_eq_untested_add_sum`, `intrudingNondefCount_bot_eq`.
- **Combinatorial space $\Sigma_{N, \mathbf{K}}$**: `levelCount`, `defectiveVectors`,
  `card_defectiveVectors`, `defectiveVectors_nonempty_iff`,
  `exists_perm_comp_eq_of_mem_defectiveVectors`.
- **Measures & witnesses**: `bernoulliRowMeasure`, `bernoulliDesignMeasure`, `splitColsEquiv`,
  `splitRowsEquiv`, `measurePreserving_splitCols_bernoulliDesignMeasure`,
  `measurePreserving_splitRows_bernoulliDesignMeasure`, `combinatorialPriorMeasure`,
  `jointTestMeasure`, `jointTestMeasure_real_eq_bernoulliDesignMeasure_of_perm_invariant`,
  `exists_isIntruding_itemMaxOutcome_eq_bot`, `jointTestMeasure_benchmark_witness`.

## Formalization Notes
- **`revised.tex` line 215**: $U_i > \mu_i$ fails for untested `⊥`
  (`exists_isIntruding_itemMaxOutcome_eq_bot`); it holds when tested
  (`itemMaxOutcome_lt_of_isIntruding_of_tested`) or `U_i ≠ ⊥`
  (`itemMaxOutcome_lt_of_isIntruding_of_ne_bot`).
- **`revised.tex` line 217**: $H_r$ uses `itemMaxOutcome x u i = r` for all $r \in \mathcal{D}_d$,
  covering $H_\infty$ (line 414) despite line 214 restricting $\mathrm{PD}(r)$ to $1 \le r \le d$.
-/

namespace Papers.arxiv_2309_07264

open MeasureTheory ProbabilityTheory PaperLib
open scoped BigOperators ENNReal

@[expose] public section

/-! ### Carriers -/

/-- Binary $T \times N$ test matrix (`x t i = true` iff item `i` is in test `t`). -/
abbrev TestMatrix (T N : ℕ) := Fin T → Fin N → Bool

/-- Defectivity levels $\mathcal{D}_d = \mathrm{WithTop}\,(\mathrm{Fin}\,d)$: `0 < ... < d-1`
model levels $1 < \dots < d$ and `⊤` models non-defective ($\infty$). -/
abbrev DefectivityLevel (d : ℕ) := WithTop (Fin d)

/-! ### Test outcomes, item upper bounds, predicates, and counters -/

section Outcomes

variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- Tropical test outcome $Y_t = \min \{U_i : x_{t i} = 1\}$, with empty tests equal to `⊤`. -/
def testOutcome {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (t : Fin T) : α :=
  (Finset.univ.filter fun i ↦ x t i = true).inf u

/-- Item upper bound $\mu_i = \max \{Y_t : x_{t i} = 1\}$, defaulting to `⊥` if untested. -/
def itemMaxOutcome {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) : α :=
  (Finset.univ.filter fun t ↦ x t i = true).sup (testOutcome x u)

/-- Item `i` is *possibly defective at level `r`* ($\mathrm{PD}(r)$) iff `r ≠ ⊤` and `μ_i = r`. -/
def IsPossiblyDefectiveAt {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (r : α) (i : Fin N) :
    Prop := r ≠ ⊤ ∧ itemMaxOutcome x u i = r

/-- Decidability of `IsPossiblyDefectiveAt`. -/
instance instDecidableIsPossiblyDefectiveAt {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (r : α) (i : Fin N) : Decidable (IsPossiblyDefectiveAt x u r i) :=
  decidable_of_iff (r ≠ ⊤ ∧ itemMaxOutcome x u i = r) Iff.rfl

/-- Item `i` is *intruding* if every test containing `i` has outcome `≠ u i`. -/
def IsIntruding {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) : Prop :=
  ∀ t : Fin T, x t i = true → testOutcome x u t ≠ u i

/-- Decidability of `IsIntruding`. -/
instance instDecidableIsIntruding {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    Decidable (IsIntruding x u i) :=
  decidable_of_iff (∀ t : Fin T, x t i = true → testOutcome x u t ≠ u i) Iff.rfl

/-- Item `i` is tested in `x` iff it appears in at least one test `t`. -/
def isTestedItem {T N : ℕ} (x : TestMatrix T N) (i : Fin N) : Prop := ∃ t : Fin T, x t i = true

/-- Decidability of `isTestedItem`. -/
instance instDecidableIsTestedItem {T N : ℕ} (x : TestMatrix T N) (i : Fin N) :
    Decidable (isTestedItem x i) := decidable_of_iff (∃ t : Fin T, x t i = true) Iff.rfl

/-- Number $H_r$ of tested non-defective items with `itemMaxOutcome x u i = r`. -/
def testedNondefCount {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (r : α) : ℕ :=
  (Finset.univ.filter fun i ↦ u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = r).card

/-- Number $G_r$ of non-defective items with `itemMaxOutcome x u i ≤ r`. -/
def intrudingNondefCount {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (r : α) : ℕ :=
  (Finset.univ.filter fun i ↦ u i = ⊤ ∧ itemMaxOutcome x u i ≤ r).card

end Outcomes

/-- Number $H_0$ of untested non-defective items. -/
def untestedNondefCount {T N : ℕ} {α : Type*} [Top α] [DecidableEq α] (x : TestMatrix T N)
    (u : Fin N → α) : ℕ := (Finset.univ.filter fun i ↦ u i = ⊤ ∧ ¬ isTestedItem x i).card

/-! ### Combinatorial defective-vector space -/

/-- Number of items in `u` with finite defectivity level `(r : DefectivityLevel d)`. -/
def levelCount {d N : ℕ} (u : Fin N → DefectivityLevel d) (r : Fin d) : ℕ :=
  (Finset.univ.filter fun i ↦ u i = (r : DefectivityLevel d)).card

/-- The finite set $\Sigma_{N, \mathbf{K}}$ of defectivity vectors with level counts `K`. -/
def defectiveVectors (d N : ℕ) (K : Fin d → ℕ) : Finset (Fin N → DefectivityLevel d) :=
  Finset.univ.filter fun u ↦ ∀ r : Fin d, levelCount u r = K r

/-! ### Measurable equivalences for block factorization -/

/-- Measurable equivalence splitting the columns of `TestMatrix T N` along `S : Finset (Fin N)`. -/
def splitColsEquiv (T : ℕ) {N : ℕ} (S : Finset (Fin N)) : TestMatrix T N ≃ᵐ
    (Fin T → {i : Fin N // i ∈ S} → Bool) × (Fin T → {i : Fin N // i ∉ S} → Bool) :=
  (MeasurableEquiv.piCongrRight fun _ ↦
    MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Bool) (· ∈ S)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow _ _ _)

/-- Measurable equivalence splitting the rows of `TestMatrix T N` along `R : Finset (Fin T)`. -/
def splitRowsEquiv {T : ℕ} (N : ℕ) (R : Finset (Fin T)) : TestMatrix T N ≃ᵐ
    ({t : Fin T // t ∈ R} → Fin N → Bool) × ({t : Fin T // t ∉ R} → Fin N → Bool) :=
  MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ Fin N → Bool) (· ∈ R)

end

public section

private lemma card_filter_equiv {N : ℕ} (e : Fin N ≃ Fin N) (p : Fin N → Prop) [DecidablePred p] :
    (Finset.univ.filter fun i ↦ p (e i)).card = (Finset.univ.filter p).card :=
  Finset.card_nbij' (fun i ↦ e i) (fun i ↦ e.symm i) (fun _ hi ↦ by simpa using hi)
    (fun _ hi ↦ by simpa using hi) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

private lemma disjoint_untested_biUnion_tested {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (s : Finset (Fin d)) :
    Disjoint (Finset.univ.filter fun i ↦ u i = ⊤ ∧ ¬ isTestedItem x i)
      (s.biUnion fun j ↦ Finset.univ.filter fun i ↦
        u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = j) :=
  Finset.disjoint_right.mpr fun _ hi ↦ by
    obtain ⟨_, _, hi'⟩ := Finset.mem_biUnion.mp hi
    have htest : isTestedItem x _ := (Finset.mem_filter.mp hi').2.2.1
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not]
    exact fun _ ↦ htest

private lemma pairwiseDisjoint_tested_level {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (s : Finset (Fin d)) : (s : Set (Fin d)).PairwiseDisjoint
      fun j ↦ Finset.univ.filter fun i ↦ u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = j :=
  fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦ hne <| WithTop.coe_injective <|
    (Finset.mem_filter.mp h1).2.2.2.symm.trans (Finset.mem_filter.mp h2).2.2.2

private lemma indepFun_of_measurePreserving_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (e : Ω ≃ᵐ α × β) (hmp : MeasurePreserving e P (μ.prod ν)) :
    IndepFun (fun ω ↦ (e ω).1) (fun ω ↦ (e ω).2) P := by
  rw [show (fun ω ↦ (e ω).1) = Prod.fst ∘ e from rfl,
    show (fun ω ↦ (e ω).2) = Prod.snd ∘ e from rfl,
    indepFun_iff_map_prod_eq_prod_map_map (measurable_fst.comp hmp.measurable).aemeasurable
      (measurable_snd.comp hmp.measurable).aemeasurable,
    show (fun ω ↦ ((Prod.fst ∘ e) ω, (Prod.snd ∘ e) ω)) = (e : Ω → α × β) from rfl, hmp.map_eq,
    (measurePreserving_fst.comp hmp).map_eq, (measurePreserving_snd.comp hmp).map_eq]

/-! ### Carrier cardinality API -/

/-- Cardinality of `DefectivityLevel d` is `d + 1`. -/
@[scoped simp] theorem card_defectivityLevel (d : ℕ) :
    Fintype.card (DefectivityLevel d) = d + 1 := by
  change Fintype.card (Option (Fin d)) = d + 1; simp

/-- Cardinality of test-outcome vectors `Fin T → DefectivityLevel d` is `(d + 1) ^ T`. -/
theorem card_outcomeVectors (T d : ℕ) :
    Fintype.card (Fin T → DefectivityLevel d) = (d + 1) ^ T := by simp

/-- For `d ≠ 0`, `⊥ : DefectivityLevel d` equals the coercion of `0 : Fin d`. -/
@[scoped simp] theorem defectivityLevel_bot_eq_coe_zero (d : ℕ) [NeZero d] :
    (⊥ : DefectivityLevel d) = ((0 : Fin d) : DefectivityLevel d) := rfl

/-! ### Test-outcome and item-upper-bound API -/

section OutcomesAPI

variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- Definitional unfolding of `testOutcome`. -/
theorem testOutcome_def {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (t : Fin T) :
    testOutcome x u t = (Finset.univ.filter fun i ↦ x t i = true).inf u := rfl

/-- A test outcome equals `⊤` iff every item included in the test has level `⊤`. -/
@[simp, grind =] theorem testOutcome_eq_top_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {t : Fin T} : testOutcome x u t = ⊤ ↔ ∀ i, x t i = true → u i = ⊤ := by
  simp [testOutcome_def]

/-- The test outcome is at most the defectivity level of every item included in the test. -/
theorem testOutcome_le {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α} {t : Fin T} {i : Fin N}
    (h : x t i = true) : testOutcome x u t ≤ u i :=
  Finset.inf_le (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)

/-- Lower bound characterization for `testOutcome`. -/
@[simp, grind =] theorem le_testOutcome_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {t : Fin T} {a : α} : a ≤ testOutcome x u t ↔ ∀ i, x t i = true → a ≤ u i := by
  simp [testOutcome_def]

/-- Strict upper bound characterization for `testOutcome`. -/
@[simp, grind =] theorem testOutcome_lt_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {t : Fin T} {a : α} : testOutcome x u t < a ↔ ∃ i, x t i = true ∧ u i < a := by
  simp [testOutcome_def]

/-- Non-strict upper bound characterization for `testOutcome` below `⊤`. -/
theorem testOutcome_le_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α} {t : Fin T} {a : α}
    (ha : a < ⊤) : testOutcome x u t ≤ a ↔ ∃ i, x t i = true ∧ u i ≤ a := by
  rw [testOutcome_def, Finset.inf_le_iff ha]; simp

/-- Any nonempty test attains its outcome at some included item. -/
theorem exists_eq_testOutcome_of_nonempty {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {t : Fin T} (h : ∃ i, x t i = true) : ∃ i, x t i = true ∧ u i = testOutcome x u t := by
  obtain ⟨i, hi, hui⟩ := Finset.inf_mem_of_nonempty (f := u)
    (let ⟨i, hi⟩ := h; ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩)
  exact ⟨i, (Finset.mem_filter.mp hi).2, hui⟩

/-- Every test whose outcome is not `⊤` contains an item with level equal to `testOutcome`. -/
theorem exists_eq_testOutcome_of_ne_top {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {t : Fin T} (h : testOutcome x u t ≠ ⊤) : ∃ i, x t i = true ∧ u i = testOutcome x u t := by
  refine exists_eq_testOutcome_of_nonempty (u := u) ?_
  by_contra hnone; push Not at hnone
  exact h (testOutcome_eq_top_iff.mpr fun i hi ↦ absurd hi (hnone i))

/-- Column permutation invariance of `testOutcome`. -/
@[simp] theorem testOutcome_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
    (u : Fin N → α) (t : Fin T) :
    testOutcome (fun t' i ↦ x t' (σ i)) (u ∘ σ) t = testOutcome x u t :=
  le_antisymm (le_testOutcome_iff.mpr fun i hi ↦ by
    simpa [Function.comp_apply] using testOutcome_le (u := u ∘ σ)
      (x := fun t' j ↦ x t' (σ j)) (t := t) (i := σ.symm i) (by simpa using hi))
    (le_testOutcome_iff.mpr fun _ hi ↦ testOutcome_le hi)

/-- Definitional unfolding of `itemMaxOutcome`. -/
theorem itemMaxOutcome_def {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    itemMaxOutcome x u i = (Finset.univ.filter fun t ↦ x t i = true).sup (testOutcome x u) := rfl

/-- An untested item has `itemMaxOutcome x u i = ⊥`. -/
theorem itemMaxOutcome_of_not_tested {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} (h : ∀ t, x t i ≠ true) : itemMaxOutcome x u i = ⊥ := by
  rw [itemMaxOutcome_def, Finset.filter_eq_empty_iff.mpr (fun t _ ↦ h t), Finset.sup_empty]

/-- The outcome of any test containing item `i` is at most `itemMaxOutcome x u i`. -/
theorem testOutcome_le_itemMaxOutcome {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {t : Fin T} {i : Fin N} (h : x t i = true) : testOutcome x u t ≤ itemMaxOutcome x u i :=
  Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ t, h⟩)

/-- Upper bound characterization for `itemMaxOutcome`. -/
@[simp, grind =] theorem itemMaxOutcome_le_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} {a : α} :
    itemMaxOutcome x u i ≤ a ↔ ∀ t, x t i = true → testOutcome x u t ≤ a := by
  simp [itemMaxOutcome_def]

/-- Strict lower bound characterization for `itemMaxOutcome`. -/
@[simp, grind =] theorem lt_itemMaxOutcome_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} {a : α} : a < itemMaxOutcome x u i ↔ ∃ t, x t i = true ∧ a < testOutcome x u t := by
  simp [itemMaxOutcome_def]

/-- Non-strict lower bound characterization for `itemMaxOutcome` above `⊥`. -/
theorem le_itemMaxOutcome_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α} {i : Fin N}
    {a : α} (ha : ⊥ < a) :
    a ≤ itemMaxOutcome x u i ↔ ∃ t, x t i = true ∧ a ≤ testOutcome x u t := by
  rw [itemMaxOutcome_def, Finset.le_sup_iff ha]; simp

/-- On a nontrivial type, `itemMaxOutcome x u i = ⊤` iff `i` is in a test of outcome `⊤`. -/
theorem itemMaxOutcome_eq_top_iff [Nontrivial α] {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} : itemMaxOutcome x u i = ⊤ ↔ ∃ t, x t i = true ∧ testOutcome x u t = ⊤ := by
  rw [itemMaxOutcome_def, Finset.sup_eq_top_iff]; simp

/-- Any tested item attains `itemMaxOutcome x u i` at some test containing it. -/
theorem exists_eq_itemMaxOutcome_of_tested {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} (h : ∃ t, x t i = true) :
    ∃ t, x t i = true ∧ testOutcome x u t = itemMaxOutcome x u i := by
  obtain ⟨t, ht, hyt⟩ := Finset.sup_mem_of_nonempty (f := testOutcome x u)
    (let ⟨t, ht⟩ := h; ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩)
  exact ⟨t, (Finset.mem_filter.mp ht).2, hyt⟩

/-- **Deduction upper bound**: for every item `i`, `itemMaxOutcome x u i ≤ u i`. -/
theorem itemMaxOutcome_le {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    itemMaxOutcome x u i ≤ u i := itemMaxOutcome_le_iff.mpr fun _ ht ↦ testOutcome_le ht

/-- Any item with `itemMaxOutcome x u i = ⊤` is necessarily non-defective (`u i = ⊤`). -/
theorem eq_top_of_itemMaxOutcome_eq_top {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} (h : itemMaxOutcome x u i = ⊤) : u i = ⊤ :=
  top_le_iff.mp (h ▸ itemMaxOutcome_le x u i)

/-- Column permutation equivariance of `itemMaxOutcome`. -/
@[simp] theorem itemMaxOutcome_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
    (u : Fin N → α) (i : Fin N) :
    itemMaxOutcome (fun t j ↦ x t (σ j)) (u ∘ σ) i = itemMaxOutcome x u (σ i) := by
  refine le_antisymm (itemMaxOutcome_le_iff.mpr fun t ht ↦ ?_)
    (itemMaxOutcome_le_iff.mpr fun t ht ↦ ?_)
  · rw [testOutcome_permCols]; exact testOutcome_le_itemMaxOutcome ht
  · rw [← testOutcome_permCols σ x u t]; exact testOutcome_le_itemMaxOutcome ht

/-! ### Key predicates and non-defective counters API -/

/-- Definitional unfolding of `IsPossiblyDefectiveAt`. -/
theorem isPossiblyDefectiveAt_def {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (r : α)
    (i : Fin N) : IsPossiblyDefectiveAt x u r i = (r ≠ ⊤ ∧ itemMaxOutcome x u i = r) := rfl

/-- Logical characterization of `IsPossiblyDefectiveAt`. -/
@[simp, grind =] theorem isPossiblyDefectiveAt_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {r : α} {i : Fin N} :
    IsPossiblyDefectiveAt x u r i ↔ r ≠ ⊤ ∧ itemMaxOutcome x u i = r := Iff.rfl

/-- Definitional unfolding of `IsIntruding`. -/
theorem isIntruding_def {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (i : Fin N) :
    IsIntruding x u i = ∀ t : Fin T, x t i = true → testOutcome x u t ≠ u i := rfl

/-- Logical characterization of `IsIntruding`. -/
@[simp, grind =] theorem isIntruding_iff {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} : IsIntruding x u i ↔ ∀ t : Fin T, x t i = true → testOutcome x u t ≠ u i := Iff.rfl

/-- If item `i` is intruding and tested, then strict inequality `μ_i < U_i` holds. -/
theorem itemMaxOutcome_lt_of_isIntruding_of_tested {T N : ℕ} {x : TestMatrix T N}
    {u : Fin N → α} {i : Fin N} (hint : IsIntruding x u i) (htest : ∃ t, x t i = true) :
    itemMaxOutcome x u i < u i := by
  obtain ⟨t, hti, hyt⟩ := exists_eq_itemMaxOutcome_of_tested (u := u) htest
  exact lt_of_le_of_ne (itemMaxOutcome_le x u i) (hyt ▸ hint t hti)

/-- If item `i` is intruding and `u i ≠ ⊥`, then strict inequality `μ_i < U_i` holds. -/
theorem itemMaxOutcome_lt_of_isIntruding_of_ne_bot {T N : ℕ} {x : TestMatrix T N}
    {u : Fin N → α} {i : Fin N} (hint : IsIntruding x u i) (hne : u i ≠ ⊥) :
    itemMaxOutcome x u i < u i := by
  by_cases htest : ∃ t, x t i = true
  · exact itemMaxOutcome_lt_of_isIntruding_of_tested hint htest
  · push Not at htest; rw [itemMaxOutcome_of_not_tested htest]; exact lt_of_le_of_ne bot_le hne.symm

/-- Any item with `itemMaxOutcome x u i < u i` is intruding. -/
theorem isIntruding_of_itemMaxOutcome_lt {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} (hlt : itemMaxOutcome x u i < u i) : IsIntruding x u i := fun _ ht ↦
  ne_of_lt (lt_of_le_of_lt (testOutcome_le_itemMaxOutcome ht) hlt)

/-- Equivalence between `IsIntruding` and `μ_i < U_i` for tested items. -/
theorem isIntruding_iff_itemMaxOutcome_lt_of_tested {T N : ℕ} {x : TestMatrix T N}
    {u : Fin N → α} {i : Fin N} (htest : ∃ t, x t i = true) :
    IsIntruding x u i ↔ itemMaxOutcome x u i < u i :=
  ⟨fun h ↦ itemMaxOutcome_lt_of_isIntruding_of_tested h htest, isIntruding_of_itemMaxOutcome_lt⟩

/-- Equivalence between `IsIntruding` and `μ_i < U_i` when `u i ≠ ⊥`. -/
theorem isIntruding_iff_itemMaxOutcome_lt_of_ne_bot {T N : ℕ} {x : TestMatrix T N}
    {u : Fin N → α} {i : Fin N} (hne : u i ≠ ⊥) :
    IsIntruding x u i ↔ itemMaxOutcome x u i < u i :=
  ⟨fun h ↦ itemMaxOutcome_lt_of_isIntruding_of_ne_bot h hne, isIntruding_of_itemMaxOutcome_lt⟩

/-- Definitional unfolding of `isTestedItem`. -/
theorem isTestedItem_def {T N : ℕ} (x : TestMatrix T N) (i : Fin N) :
    isTestedItem x i = ∃ t : Fin T, x t i = true := rfl

/-- Logical characterization of `isTestedItem`. -/
@[simp, grind =] theorem isTestedItem_iff {T N : ℕ} {x : TestMatrix T N} {i : Fin N} :
    isTestedItem x i ↔ ∃ t : Fin T, x t i = true := Iff.rfl

/-- An untested item (`¬ isTestedItem x i`) has `itemMaxOutcome x u i = ⊥`. -/
theorem itemMaxOutcome_of_not_isTestedItem {T N : ℕ} {x : TestMatrix T N} {u : Fin N → α}
    {i : Fin N} (h : ¬ isTestedItem x i) : itemMaxOutcome x u i = ⊥ :=
  itemMaxOutcome_of_not_tested fun t ht ↦ h (isTestedItem_iff.mpr ⟨t, ht⟩)

/-- Definitional unfolding of `testedNondefCount`. -/
theorem testedNondefCount_def {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (r : α) :
    testedNondefCount x u r =
      (Finset.univ.filter fun i ↦ u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = r).card := rfl

/-- Definitional unfolding of `intrudingNondefCount`. -/
theorem intrudingNondefCount_def {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α) (r : α) :
    intrudingNondefCount x u r =
      (Finset.univ.filter fun i ↦ u i = ⊤ ∧ itemMaxOutcome x u i ≤ r).card := rfl

/-- $G_r$ is at most the total number of non-defective items. -/
theorem intrudingNondefCount_le_card_nondefective {T N : ℕ} (x : TestMatrix T N) (u : Fin N → α)
    (r : α) : intrudingNondefCount x u r ≤ (Finset.univ.filter fun i ↦ u i = ⊤).card :=
  Finset.card_le_card fun _ hi ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; exact hi.1

/-- Column permutation invariance of `testedNondefCount`. -/
@[simp] theorem testedNondefCount_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N)
    (u : Fin N → α) (r : α) :
    testedNondefCount (fun t i ↦ x t (σ i)) (u ∘ σ) r = testedNondefCount x u r := by
  rw [testedNondefCount_def, testedNondefCount_def]
  simpa [isTestedItem_iff, itemMaxOutcome_permCols] using
    card_filter_equiv σ fun i ↦ u i = ⊤ ∧ (∃ t, x t i = true) ∧ itemMaxOutcome x u i = r

/-- Column permutation invariance of `intrudingNondefCount`. -/
@[simp] theorem intrudingNondefCount_permCols {T N : ℕ} (σ : Equiv.Perm (Fin N))
    (x : TestMatrix T N) (u : Fin N → α) (r : α) :
    intrudingNondefCount (fun t i ↦ x t (σ i)) (u ∘ σ) r = intrudingNondefCount x u r := by
  rw [intrudingNondefCount_def, intrudingNondefCount_def]
  simpa [itemMaxOutcome_permCols] using
    card_filter_equiv σ fun i ↦ u i = ⊤ ∧ itemMaxOutcome x u i ≤ r

end OutcomesAPI

/-- Definitional unfolding of `untestedNondefCount`. -/
theorem untestedNondefCount_def {T N : ℕ} {α : Type*} [Top α] [DecidableEq α]
    (x : TestMatrix T N) (u : Fin N → α) :
    untestedNondefCount x u = (Finset.univ.filter fun i ↦ u i = ⊤ ∧ ¬ isTestedItem x i).card := rfl

/-- Column permutation invariance of `untestedNondefCount`. -/
@[simp] theorem untestedNondefCount_permCols {T N : ℕ} {α : Type*} [Top α] [DecidableEq α]
    (σ : Equiv.Perm (Fin N)) (x : TestMatrix T N) (u : Fin N → α) :
    untestedNondefCount (fun t i ↦ x t (σ i)) (u ∘ σ) = untestedNondefCount x u := by
  rw [untestedNondefCount_def, untestedNondefCount_def]
  simpa [isTestedItem_iff] using card_filter_equiv σ fun i ↦ u i = ⊤ ∧ ¬ ∃ t, x t i = true

/-- Exact decomposition $G_r = H_0 + \sum_{j \le r} H_j$ on `DefectivityLevel d` (`d ≠ 0`). -/
theorem intrudingNondefCount_eq_untested_add_sum {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) :
    intrudingNondefCount x u (r : DefectivityLevel d) = untestedNondefCount x u +
      ∑ j ∈ Finset.Iic r, testedNondefCount x u (j : DefectivityLevel d) := by
  rw [intrudingNondefCount_def, untestedNondefCount_def]
  let S₀ := Finset.univ.filter fun i ↦ u i = ⊤ ∧ ¬ isTestedItem x i
  let Sj : Fin d → Finset (Fin N) := fun j ↦
    Finset.univ.filter fun i ↦ u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = j
  have hpart : (Finset.univ.filter fun i ↦
      u i = ⊤ ∧ itemMaxOutcome x u i ≤ (r : DefectivityLevel d)) =
      S₀ ∪ (Finset.Iic r).biUnion Sj := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, Finset.mem_Iic, S₀, Sj]
    refine ⟨?_, fun h ↦ by
      rcases h with ⟨hui, hntest⟩ | ⟨j, hjr, hui, _, hmax⟩
      · exact ⟨hui, by rw [itemMaxOutcome_of_not_isTestedItem hntest]; exact bot_le⟩
      · exact ⟨hui, by rw [hmax]; exact WithTop.coe_le_coe.mpr hjr⟩⟩
    rintro ⟨hui, hle⟩; by_cases htest : isTestedItem x i
    · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp (lt_of_le_of_lt hle (WithTop.coe_lt_top r)).ne
      exact Or.inr ⟨j, WithTop.coe_le_coe.mp (hj ▸ hle), hui, htest, hj.symm⟩
    · exact Or.inl ⟨hui, htest⟩
  rw [hpart, Finset.card_union_of_disjoint (disjoint_untested_biUnion_tested x u _),
    Finset.card_biUnion (pairwiseDisjoint_tested_level x u _)]
  simp only [testedNondefCount_def]

/-- Classical `d = 1` specialization: $G_1 = H_0 + H_1$. -/
theorem intrudingNondefCount_bot_eq {T N : ℕ} (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel 1) : intrudingNondefCount x u (⊥ : DefectivityLevel 1) =
      untestedNondefCount x u + testedNondefCount x u (⊥ : DefectivityLevel 1) := by
  have hIic : Finset.Iic (0 : Fin 1) = {0} := by ext j; fin_cases j; simp
  simpa [hIic] using intrudingNondefCount_eq_untested_add_sum x u (0 : Fin 1)

/-- Partition of all non-defective items by test status and `itemMaxOutcome` value. -/
theorem card_nondefective_eq_untested_add_sum_tested {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) :
    (Finset.univ.filter fun i ↦ u i = ⊤).card = untestedNondefCount x u +
      (∑ j : Fin d, testedNondefCount x u (j : DefectivityLevel d)) + testedNondefCount x u ⊤ := by
  rw [untestedNondefCount_def]
  let S₀ := Finset.univ.filter fun i ↦ u i = ⊤ ∧ ¬ isTestedItem x i
  let Sinf := Finset.univ.filter fun i ↦ u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = ⊤
  let Sj : Fin d → Finset (Fin N) := fun j ↦
    Finset.univ.filter fun i ↦ u i = ⊤ ∧ isTestedItem x i ∧ itemMaxOutcome x u i = j
  have hpart : (Finset.univ.filter fun i ↦ u i = ⊤) = (S₀ ∪ Finset.univ.biUnion Sj) ∪ Sinf := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_biUnion, S₀, Sinf, Sj]
    refine ⟨fun hui ↦ ?_, fun h ↦ by rcases h with (⟨h, _⟩ | ⟨_, h, _⟩) | ⟨h, _⟩ <;> exact h⟩
    by_cases htest : isTestedItem x i
    · by_cases htop : itemMaxOutcome x u i = ⊤
      · exact Or.inr ⟨hui, htest, htop⟩
      · obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp htop
        exact Or.inl (Or.inr ⟨j, hui, htest, hj.symm⟩)
    · exact Or.inl (Or.inl ⟨hui, htest⟩)
  have hdisjInf : Disjoint (S₀ ∪ Finset.univ.biUnion Sj) Sinf :=
    Finset.disjoint_right.mpr fun _ hi ↦ by
      obtain ⟨_, htest, htop⟩ := (Finset.mem_filter.mp hi).2
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, not_or, not_exists, not_and, not_not, S₀, Sj]
      exact ⟨fun _ ↦ htest, fun j _ _ hj ↦ WithTop.top_ne_coe (htop ▸ hj)⟩
  rw [hpart, Finset.card_union_of_disjoint hdisjInf,
    Finset.card_union_of_disjoint (disjoint_untested_biUnion_tested x u _),
    Finset.card_biUnion (pairwiseDisjoint_tested_level x u _)]
  simp only [Sinf, testedNondefCount_def]

/-- Partition of non-defectives around `r`: `#(non-defectives) = G_r + ∑ j > r, H_j + H_∞`. -/
theorem card_nondefective_eq_intruding_add {T N d : ℕ} [NeZero d] (x : TestMatrix T N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) :
    (Finset.univ.filter fun i ↦ u i = ⊤).card =
      intrudingNondefCount x u (r : DefectivityLevel d) +
        (∑ j ∈ Finset.Ioi r, testedNondefCount x u (j : DefectivityLevel d)) +
        testedNondefCount x u ⊤ := by
  rw [card_nondefective_eq_untested_add_sum_tested x u,
    intrudingNondefCount_eq_untested_add_sum x u r]
  have hdisj : Disjoint (Finset.Iic r) (Finset.Ioi r) := Finset.disjoint_left.mpr fun j h1 h2 ↦ by
    simp only [Finset.mem_Iic, Finset.mem_Ioi] at h1 h2; exact not_le_of_gt h2 h1
  have hsplit : ∑ j : Fin d, testedNondefCount x u (j : DefectivityLevel d) =
      (∑ j ∈ Finset.Iic r, testedNondefCount x u (j : DefectivityLevel d)) +
        (∑ j ∈ Finset.Ioi r, testedNondefCount x u (j : DefectivityLevel d)) := by
    rw [← Finset.sum_union hdisj]; congr 1; ext j; simp [le_or_gt]
  rw [hsplit]; omega

/-! ### Combinatorial defective-vector space API -/

/-- Definitional unfolding of `levelCount`. -/
theorem levelCount_def {d N : ℕ} (u : Fin N → DefectivityLevel d) (r : Fin d) :
    levelCount u r = (Finset.univ.filter fun i ↦ u i = (r : DefectivityLevel d)).card := rfl

/-- Reindexing coordinates along `e : Fin N ≃ Fin N` preserves `levelCount`. -/
@[simp, grind =] theorem levelCount_equiv {d N : ℕ} (e : Fin N ≃ Fin N)
    (u : Fin N → DefectivityLevel d) (r : Fin d) : levelCount (u ∘ e) r = levelCount u r :=
  card_filter_equiv e fun i ↦ u i = r

/-- Definitional unfolding of `defectiveVectors`. -/
theorem defectiveVectors_def (d N : ℕ) (K : Fin d → ℕ) :
    defectiveVectors d N K = Finset.univ.filter fun u : Fin N → DefectivityLevel d ↦
      ∀ r : Fin d, levelCount u r = K r := rfl

/-- Membership characterization for `defectiveVectors` ($\Sigma_{N, \mathbf{K}}$). -/
@[simp, grind =] theorem mem_defectiveVectors {d N : ℕ} {K : Fin d → ℕ}
    {u : Fin N → DefectivityLevel d} :
    u ∈ defectiveVectors d N K ↔ ∀ r : Fin d, levelCount u r = K r := by simp [defectiveVectors_def]

/-- Exact cardinality of `defectiveVectors d N K` equals `Nat.deficientMultinomial N K`. -/
theorem card_defectiveVectors (d N : ℕ) (K : Fin d → ℕ) :
    (defectiveVectors d N K).card = Nat.deficientMultinomial N K := by
  let L : Fin d → Finset ℕ := fun r ↦ {r.1 + 1}
  have hL : Finset.IsDisjointNonzeroPalettes L := ⟨fun r ↦ by simp [L], fun _ _ hne ↦
    Finset.disjoint_singleton.mpr fun h ↦ hne (Fin.ext (Nat.succ.inj h))⟩
  let enc : DefectivityLevel d → ℕ := WithTop.recTopCoe 0 fun r ↦ r.1 + 1
  let dec : ℕ → DefectivityLevel d := fun
    | 0 => ⊤ | m + 1 => if hm : m < d then (⟨m, hm⟩ : Fin d) else ⊤
  have henc_dec : ∀ x : DefectivityLevel d, dec (enc x) = x := fun x ↦ by
    induction x using WithTop.recTopCoe with | top => rfl | coe r => simp [enc, dec]
  have hcard_eq : (defectiveVectors d N K).card =
      (Finset.multiPaletteVectors (Fin N) L K).card := by
    refine Finset.card_nbij' (fun u i ↦ enc (u i)) (fun v i ↦ dec (v i)) ?_ ?_
      (fun u _ ↦ funext fun i ↦ henc_dec (u i)) fun v hv ↦ ?_
    · intro u hu; rw [Finset.mem_coe, Finset.mem_multiPaletteVectors]
      refine ⟨fun i ↦ ?_, fun r ↦ ?_⟩
      · by_cases hui : u i = ⊤
        · exact Or.inl (by simp [enc, hui])
        · obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hui
          exact Or.inr ⟨r, by simp [enc, ← hr, L]⟩
      · rw [← (mem_defectiveVectors.mp (Finset.mem_coe.mp hu) r), levelCount_def]
        refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
        by_cases hui : u i = ⊤
        · simp [enc, hui, L]
        · obtain ⟨s, hs⟩ := WithTop.ne_top_iff_exists.mp hui; simp [enc, ← hs, L, Fin.ext_iff]
    · intro v hv; rw [Finset.mem_coe, mem_defectiveVectors]
      obtain ⟨hvals, hcnt⟩ := Finset.mem_multiPaletteVectors.mp (Finset.mem_coe.mp hv)
      intro r; rw [levelCount_def, ← hcnt r]
      refine congrArg Finset.card (Finset.filter_congr fun i _ ↦ ?_)
      rcases hvals i with h0 | ⟨s, hs⟩
      · simp [dec, h0, L]
      · simp only [Finset.mem_singleton, L] at hs; simp [dec, hs, s.2, Fin.ext_iff, L]
    · obtain ⟨hvals, _⟩ := Finset.mem_multiPaletteVectors.mp (Finset.mem_coe.mp hv)
      funext i; rcases hvals i with h0 | ⟨s, hs⟩
      · simp [enc, dec, h0]
      · simp only [Finset.mem_singleton, L] at hs; simp [enc, dec, hs, s.2]
  rw [hcard_eq, Finset.card_multiPaletteVectors hL K, Fintype.card_fin]; simp [L]

/-- `defectiveVectors d N K` is nonempty if and only if `∑ r, K r ≤ N`. -/
theorem defectiveVectors_nonempty_iff {d N : ℕ} {K : Fin d → ℕ} :
    (defectiveVectors d N K).Nonempty ↔ ∑ r, K r ≤ N := by
  rw [← Finset.card_pos, card_defectiveVectors, Nat.deficientMultinomial_pos_iff]

/-- Every vector `u ∈ defectiveVectors d N K` has exactly `∑ r, K r` defective items. -/
theorem card_defectiveSet_of_mem_defectiveVectors {d N : ℕ} {K : Fin d → ℕ}
    {u : Fin N → DefectivityLevel d} (hu : u ∈ defectiveVectors d N K) :
    (Finset.univ.filter fun i ↦ u i ≠ ⊤).card = ∑ r, K r := by
  have hpart : (Finset.univ.filter fun i ↦ u i ≠ ⊤) = Finset.univ.biUnion fun r : Fin d ↦
      Finset.univ.filter fun i ↦ u i = (r : DefectivityLevel d) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun hne ↦ let ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hne; ⟨r, hr.symm⟩,
      fun ⟨r, hr⟩ ↦ hr ▸ WithTop.coe_ne_top⟩
  rw [hpart, Finset.card_biUnion fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
    hne <| WithTop.coe_injective <| (Finset.mem_filter.mp h1).2.symm.trans
      (Finset.mem_filter.mp h2).2]
  exact Finset.sum_congr rfl fun r _ ↦ by simpa [levelCount_def] using mem_defectiveVectors.mp hu r

/-- Every vector `u ∈ defectiveVectors d N K` has exactly `N - ∑ r, K r` non-defective items. -/
theorem card_nondefectiveSet_of_mem_defectiveVectors {d N : ℕ} {K : Fin d → ℕ}
    {u : Fin N → DefectivityLevel d} (hu : u ∈ defectiveVectors d N K) :
    (Finset.univ.filter fun i ↦ u i = ⊤).card = N - ∑ r, K r := by
  have hsum : (Finset.univ.filter fun i ↦ u i = ⊤).card +
      (Finset.univ.filter fun i ↦ u i ≠ ⊤).card = N := by
    simpa using Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i ↦ u i = ⊤)
  rw [card_defectiveSet_of_mem_defectiveVectors hu] at hsum; omega

/-- Membership in `defectiveVectors` is invariant under item permutations. -/
@[grind =] theorem comp_equiv_mem_defectiveVectors {d N : ℕ} {K : Fin d → ℕ}
    (e : Fin N ≃ Fin N) {u : Fin N → DefectivityLevel d} :
    u ∘ e ∈ defectiveVectors d N K ↔ u ∈ defectiveVectors d N K := by simp [mem_defectiveVectors]

/-- Any two vectors `u₁, u₂ ∈ defectiveVectors d N K` are related by a permutation of `Fin N`. -/
theorem exists_perm_comp_eq_of_mem_defectiveVectors {d N : ℕ} {K : Fin d → ℕ}
    {u₁ u₂ : Fin N → DefectivityLevel d} (hu₁ : u₁ ∈ defectiveVectors d N K)
    (hu₂ : u₂ ∈ defectiveVectors d N K) : ∃ σ : Equiv.Perm (Fin N), u₁ ∘ σ = u₂ := by
  have hfib : ∀ r : DefectivityLevel d,
      Nonempty ({i : Fin N // u₂ i = r} ≃ {i : Fin N // u₁ i = r}) := fun r ↦ by
    refine ⟨Fintype.equivOfCardEq ?_⟩; simp only [Fintype.card_subtype]
    by_cases hr : r = ⊤
    · subst hr; rw [card_nondefectiveSet_of_mem_defectiveVectors hu₁,
        card_nondefectiveSet_of_mem_defectiveVectors hu₂]
    · obtain ⟨j, rfl⟩ := WithTop.ne_top_iff_exists.mp hr
      simpa [levelCount_def] using
        (mem_defectiveVectors.mp hu₂ j).trans (mem_defectiveVectors.mp hu₁ j).symm
  let f := fun r ↦ Classical.choice (hfib r)
  exact ⟨((Equiv.sigmaFiberEquiv u₂).symm.trans (Equiv.sigmaCongrRight f)).trans
    (Equiv.sigmaFiberEquiv u₁), funext fun i ↦ (f (u₂ i) ⟨i, rfl⟩).2⟩

/-! ### Probability measures: Bernoulli test design and combinatorial prior -/

/-- The i.i.d. `Bernoulli(p)` row measure on `Fin N → Bool`. -/
noncomputable def bernoulliRowMeasure (N : ℕ) (p : unitInterval) : Measure (Fin N → Bool) :=
  Measure.pi fun _ ↦ bernoulliMeasure true false p

/-- Definitional unfolding of `bernoulliRowMeasure`. -/
theorem bernoulliRowMeasure_def (N : ℕ) (p : unitInterval) :
    bernoulliRowMeasure N p = Measure.pi fun _ ↦ bernoulliMeasure true false p := by rfl

/-- `bernoulliRowMeasure N p` is a probability measure. -/
instance isProbabilityMeasure_bernoulliRowMeasure (N : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliRowMeasure N p) := by
  rw [bernoulliRowMeasure_def]; infer_instance

/-- The i.i.d. `Bernoulli(p)` test-design measure on `TestMatrix T N`. -/
noncomputable def bernoulliDesignMeasure (T N : ℕ) (p : unitInterval) : Measure (TestMatrix T N) :=
  Measure.pi fun _ ↦ bernoulliRowMeasure N p

/-- Definitional unfolding of `bernoulliDesignMeasure`. -/
theorem bernoulliDesignMeasure_def (T N : ℕ) (p : unitInterval) :
    bernoulliDesignMeasure T N p = Measure.pi fun _ ↦ bernoulliRowMeasure N p := by rfl

/-- `bernoulliDesignMeasure T N p` is a probability measure. -/
instance isProbabilityMeasure_bernoulliDesignMeasure (T N : ℕ) (p : unitInterval) :
    IsProbabilityMeasure (bernoulliDesignMeasure T N p) := by
  rw [bernoulliDesignMeasure_def]; infer_instance

/-- Coordinates of a single row under `bernoulliRowMeasure N p` are mutually independent. -/
theorem iIndepFun_bernoulliRowMeasure (N : ℕ) (p : unitInterval) :
    iIndepFun (fun (i : Fin N) (r : Fin N → Bool) ↦ r i) (bernoulliRowMeasure N p) := by
  rw [bernoulliRowMeasure_def]; exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Each coordinate of a row under `bernoulliRowMeasure N p` has law `Ber(true, false, p)`. -/
theorem hasLaw_coord_bernoulliRowMeasure (N : ℕ) (p : unitInterval) (i : Fin N) :
    HasLaw (fun r : Fin N → Bool ↦ r i) (bernoulliMeasure true false p) (bernoulliRowMeasure N p) :=
  (measurePreserving_eval (fun _ : Fin N ↦ bernoulliMeasure true false p) i).hasLaw

/-- The rows of a Bernoulli design matrix are mutually independent. -/
theorem iIndepFun_rows_bernoulliDesignMeasure (T N : ℕ) (p : unitInterval) :
    iIndepFun (fun (t : Fin T) (x : TestMatrix T N) ↦ x t) (bernoulliDesignMeasure T N p) := by
  rw [bernoulliDesignMeasure_def]; exact iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id

/-- Every row `t` of a Bernoulli design matrix has law `bernoulliRowMeasure N p`. -/
theorem hasLaw_row_bernoulliDesignMeasure (T N : ℕ) (p : unitInterval) (t : Fin T) :
    HasLaw (fun x : TestMatrix T N ↦ x t) (bernoulliRowMeasure N p)
      (bernoulliDesignMeasure T N p) :=
  (measurePreserving_eval (fun _ : Fin T ↦ bernoulliRowMeasure N p) t).hasLaw

/-- Every entry `(t, i)` of a Bernoulli design matrix has law `Ber(true, false, p)`. -/
theorem hasLaw_entry_bernoulliDesignMeasure (T N : ℕ) (p : unitInterval) (t : Fin T) (i : Fin N) :
    HasLaw (fun x : TestMatrix T N ↦ x t i) (bernoulliMeasure true false p)
      (bernoulliDesignMeasure T N p) :=
  (hasLaw_coord_bernoulliRowMeasure N p i).comp (hasLaw_row_bernoulliDesignMeasure T N p t)

/-- Exact singleton probability under `bernoulliRowMeasure N p`. -/
theorem bernoulliRowMeasure_real_singleton {N : ℕ} (r : Fin N → Bool) (p : unitInterval) :
    (bernoulliRowMeasure N p).real {r} = ∏ i : Fin N, if r i = true then (p : ℝ) else 1 - p := by
  rw [measureReal_def, bernoulliRowMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by cases hri : r i <;> simp

/-- Exact cylinder-event probability under `bernoulliRowMeasure N p` (`p ^ |A| * (1 - p) ^ |B|`). -/
theorem bernoulliRowMeasure_real_cylinder {N : ℕ} {A B : Finset (Fin N)} (hAB : Disjoint A B)
    (p : unitInterval) : (bernoulliRowMeasure N p).real
      {r : Fin N → Bool | (∀ i ∈ A, r i = true) ∧ (∀ i ∈ B, r i = false)} =
      (p : ℝ) ^ A.card * (1 - (p : ℝ)) ^ B.card := by
  have hset : {r : Fin N → Bool | (∀ i ∈ A, r i = true) ∧ (∀ i ∈ B, r i = false)} =
      Set.univ.pi fun i ↦ if i ∈ A then {true} else if i ∈ B then {false} else Set.univ := by
    ext r; simp only [Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun ⟨hA, hB⟩ i ↦ ?_, fun h ↦ ⟨fun i hiA ↦ ?_, fun i hiB ↦ ?_⟩⟩
    · by_cases hiA : i ∈ A <;> [simp [hiA, hA i hiA]; by_cases hiB : i ∈ B <;> simp [hiA, hiB, hB]]
    · simpa [hiA] using h i
    · simpa [Finset.disjoint_right.mp hAB hiB, hiB] using h i
  rw [measureReal_def, bernoulliRowMeasure_def, hset, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ∀ i : Fin N, (bernoulliMeasure true false p
      (if i ∈ A then {true} else if i ∈ B then {false} else Set.univ)).toReal =
      if i ∈ A then (p : ℝ) else if i ∈ B then 1 - (p : ℝ) else 1 := fun i ↦ by
    by_cases hiA : i ∈ A <;> [simp [hiA]; by_cases hiB : i ∈ B <;> simp [hiA, hiB]]
  rw [Finset.prod_congr rfl fun i _ ↦ hfac i, ← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  have h1 : ∀ i ∈ A, (if i ∈ A then (p : ℝ) else if i ∈ B then 1 - (p : ℝ) else 1) = p :=
    fun _ hi ↦ by simp [hi]
  have h2 : ∀ i ∈ Finset.univ \ A,
      (if i ∈ A then (p : ℝ) else if i ∈ B then 1 - (p : ℝ) else 1) =
        if i ∈ B then 1 - (p : ℝ) else 1 := fun _ hi ↦ by simp [(Finset.mem_sdiff.mp hi).2]
  rw [Finset.prod_congr rfl h1, Finset.prod_const, Finset.prod_congr rfl h2,
    ← Finset.prod_sdiff (Finset.subset_sdiff.mpr ⟨Finset.subset_univ B, hAB.symm⟩),
    Finset.prod_eq_one (s := (Finset.univ \ A) \ B) fun _ hi ↦ by simp [(Finset.mem_sdiff.mp hi).2],
    one_mul, Finset.prod_congr rfl (g := fun _ ↦ 1 - (p : ℝ)) fun _ hi ↦ by simp [hi],
    Finset.prod_const]

/-- Exact probability that a Bernoulli row avoids all items in `S`: `(1 - p) ^ S.card`. -/
theorem bernoulliRowMeasure_real_forall_false {N : ℕ} (S : Finset (Fin N)) (p : unitInterval) :
    (bernoulliRowMeasure N p).real {r : Fin N → Bool | ∀ i ∈ S, r i = false} =
      (1 - (p : ℝ)) ^ S.card := by
  simpa using bernoulliRowMeasure_real_cylinder (Finset.disjoint_empty_left S) p

/-- Exact singleton probability under `bernoulliDesignMeasure T N p`. -/
theorem bernoulliDesignMeasure_real_singleton {T N : ℕ} (x : TestMatrix T N) (p : unitInterval) :
    (bernoulliDesignMeasure T N p).real {x} =
      ∏ t : Fin T, ∏ i : Fin N, if x t i = true then (p : ℝ) else 1 - (p : ℝ) := by
  rw [measureReal_def, bernoulliDesignMeasure_def, Measure.pi_singleton, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun t _ ↦ by
    rw [← measureReal_def, bernoulliRowMeasure_real_singleton]

/-- Probability that every test `t ∈ R` satisfies a row event `E`. -/
theorem bernoulliDesignMeasure_real_forall_rows {T N : ℕ} (R : Finset (Fin T))
    (E : Set (Fin N → Bool)) (p : unitInterval) :
    (bernoulliDesignMeasure T N p).real {x : TestMatrix T N | ∀ t ∈ R, x t ∈ E} =
      ((bernoulliRowMeasure N p).real E) ^ R.card := by
  rw [show {x : TestMatrix T N | ∀ t ∈ R, x t ∈ E} = ⋂ t ∈ R, (fun x : TestMatrix T N ↦ x t) ⁻¹' E
      by ext x; simp,
    measureReal_def, (iIndepFun_rows_bernoulliDesignMeasure T N p).meas_biInter
      fun _ _ ↦ ⟨E, MeasurableSet.of_discrete, rfl⟩, ENNReal.toReal_prod,
    Finset.prod_congr rfl (g := fun _ ↦ (bernoulliRowMeasure N p).real E) fun t _ ↦ by
      rw [← measureReal_def, measureReal_def,
        ← Measure.map_apply (measurable_pi_apply t) MeasurableSet.of_discrete,
        (hasLaw_row_bernoulliDesignMeasure T N p t).map_eq, ← measureReal_def],
    Finset.prod_const]

/-- Permuting columns preserves `bernoulliRowMeasure N p`. -/
theorem measurePreserving_permCols_bernoulliRowMeasure {N : ℕ} (p : unitInterval)
    (σ : Equiv.Perm (Fin N)) : MeasurePreserving (fun (r : Fin N → Bool) i ↦ r (σ i))
      (bernoulliRowMeasure N p) (bernoulliRowMeasure N p) :=
  measurePreserving_arrowCongr' (fun _ ↦ bernoulliMeasure true false p)
    (fun _ ↦ bernoulliMeasure true false p) σ.symm (MeasurableEquiv.refl _)
    fun _ ↦ MeasurePreserving.id _

/-- Permuting columns preserves `bernoulliDesignMeasure T N p`. -/
theorem measurePreserving_permCols_bernoulliDesignMeasure (T : ℕ) {N : ℕ} (p : unitInterval)
    (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (fun (x : TestMatrix T N) (t : Fin T) (i : Fin N) ↦ x t (σ i))
      (bernoulliDesignMeasure T N p) (bernoulliDesignMeasure T N p) :=
  measurePreserving_pi _ _ fun _ ↦ measurePreserving_permCols_bernoulliRowMeasure p σ

/-! ### Block factorization helpers -/

/-- Forward application formula for `splitColsEquiv`. -/
@[simp, grind =] theorem splitColsEquiv_apply {T N : ℕ} (S : Finset (Fin N)) (x : TestMatrix T N) :
    splitColsEquiv T S x = ((fun t (i : {i : Fin N // i ∈ S}) ↦ x t i.1),
      (fun t (i : {i : Fin N // i ∉ S}) ↦ x t i.1)) := rfl

/-- Inverse application formula for `splitColsEquiv`. -/
@[simp, grind =] theorem splitColsEquiv_symm_apply {T N : ℕ} (S : Finset (Fin N))
    (x₁ : Fin T → {i : Fin N // i ∈ S} → Bool)
    (x₂ : Fin T → {i : Fin N // i ∉ S} → Bool) (t : Fin T) (i : Fin N) :
    (splitColsEquiv T S).symm (x₁, x₂) t i = if hi : i ∈ S then x₁ t ⟨i, hi⟩ else x₂ t ⟨i, hi⟩ := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Bool) (· ∈ S)).symm
    (x₁ t, x₂ t) i = _; rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

/-- Forward application formula for `splitRowsEquiv`. -/
@[simp, grind =] theorem splitRowsEquiv_apply {T N : ℕ} (R : Finset (Fin T)) (x : TestMatrix T N) :
    splitRowsEquiv N R x =
      ((fun (t : {t : Fin T // t ∈ R}) ↦ x t.1), (fun (t : {t : Fin T // t ∉ R}) ↦ x t.1)) := rfl

/-- Inverse application formula for `splitRowsEquiv`. -/
@[simp, grind =] theorem splitRowsEquiv_symm_apply {T N : ℕ} (R : Finset (Fin T))
    (x₁ : {t : Fin T // t ∈ R} → Fin N → Bool)
    (x₂ : {t : Fin T // t ∉ R} → Fin N → Bool) (t : Fin T) :
    (splitRowsEquiv N R).symm (x₁, x₂) t = if ht : t ∈ R then x₁ ⟨t, ht⟩ else x₂ ⟨t, ht⟩ := by
  change (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin T ↦ Fin N → Bool) (· ∈ R)).symm
    (x₁, x₂) t = _; rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]

/-- Column-splitting block factorization under `bernoulliDesignMeasure T N p`. -/
theorem measurePreserving_splitCols_bernoulliDesignMeasure (T : ℕ) {N : ℕ}
    (S : Finset (Fin N)) (p : unitInterval) :
    MeasurePreserving (splitColsEquiv T S) (bernoulliDesignMeasure T N p)
      ((Measure.pi fun _ : Fin T ↦
          Measure.pi fun _ : {i : Fin N // i ∈ S} ↦ bernoulliMeasure true false p).prod
       (Measure.pi fun _ : Fin T ↦
          Measure.pi fun _ : {i : Fin N // i ∉ S} ↦ bernoulliMeasure true false p)) := by
  have hrow : MeasurePreserving
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N ↦ Bool) (· ∈ S))
      (bernoulliRowMeasure N p)
      ((Measure.pi fun _ : {i : Fin N // i ∈ S} ↦ bernoulliMeasure true false p).prod
       (Measure.pi fun _ : {i : Fin N // i ∉ S} ↦ bernoulliMeasure true false p)) := by
    rw [bernoulliRowMeasure_def]; convert measurePreserving_piEquivPiSubtypeProd
      (fun _ : Fin N ↦ bernoulliMeasure true false p) (· ∈ S)
  exact (measurePreserving_arrowProdEquivProdArrow
    ({i : Fin N // i ∈ S} → Bool) ({i : Fin N // i ∉ S} → Bool) (Fin T) _ _).comp
    (measurePreserving_pi _ _ fun _ ↦ hrow)

/-- Independence of complementary column submatrices under `bernoulliDesignMeasure T N p`. -/
theorem indepFun_splitCols_bernoulliDesignMeasure (T : ℕ) {N : ℕ} (S : Finset (Fin N))
    (p : unitInterval) :
    IndepFun (fun (x : TestMatrix T N) t (i : {i : Fin N // i ∈ S}) ↦ x t i.1)
      (fun (x : TestMatrix T N) t (i : {i : Fin N // i ∉ S}) ↦ x t i.1)
      (bernoulliDesignMeasure T N p) :=
  indepFun_of_measurePreserving_prod (splitColsEquiv T S)
    (measurePreserving_splitCols_bernoulliDesignMeasure T S p)

/-- Column-splitting block factorization into `bernoulliDesignMeasure T M₁ p` and `M₂`. -/
theorem measurePreserving_splitCols_equiv_bernoulliDesignMeasure (T : ℕ) {N M₁ M₂ : ℕ}
    (S : Finset (Fin N)) (e₁ : {i : Fin N // i ∈ S} ≃ Fin M₁)
    (e₂ : {i : Fin N // i ∉ S} ≃ Fin M₂) (p : unitInterval) :
    MeasurePreserving
      (fun (x : TestMatrix T N) ↦ ((fun t j ↦ x t (e₁.symm j).1), (fun t j ↦ x t (e₂.symm j).1)))
      (bernoulliDesignMeasure T N p)
      ((bernoulliDesignMeasure T M₁ p).prod (bernoulliDesignMeasure T M₂ p)) := by
  have hr : ∀ {κ : Type} [Fintype κ] {M : ℕ} (e : κ ≃ Fin M),
      MeasurePreserving (fun (x : Fin T → κ → Bool) t j ↦ x t (e.symm j))
        (Measure.pi fun _ : Fin T ↦ Measure.pi fun _ : κ ↦ bernoulliMeasure true false p)
        (bernoulliDesignMeasure T M p) := fun e ↦
    measurePreserving_pi _ _ fun _ ↦ measurePreserving_arrowCongr'
      (fun _ ↦ bernoulliMeasure true false p) (fun _ ↦ bernoulliMeasure true false p) e
      (MeasurableEquiv.refl _) fun _ ↦ MeasurePreserving.id _
  exact ((hr e₁).prod (hr e₂)).comp (measurePreserving_splitCols_bernoulliDesignMeasure T S p)

/-- Row-splitting block factorization under `bernoulliDesignMeasure T N p`. -/
theorem measurePreserving_splitRows_bernoulliDesignMeasure {T : ℕ} (N : ℕ) (R : Finset (Fin T))
    (p : unitInterval) :
    MeasurePreserving (splitRowsEquiv N R) (bernoulliDesignMeasure T N p)
      ((Measure.pi fun _ : {t : Fin T // t ∈ R} ↦ bernoulliRowMeasure N p).prod
       (Measure.pi fun _ : {t : Fin T // t ∉ R} ↦ bernoulliRowMeasure N p)) := by
  rw [bernoulliDesignMeasure_def]
  change MeasurePreserving (MeasurableEquiv.piEquivPiSubtypeProd _ (· ∈ R)) _ _
  convert measurePreserving_piEquivPiSubtypeProd (fun _ : Fin T ↦ bernoulliRowMeasure N p) (· ∈ R)

/-- Independence of complementary row submatrices under `bernoulliDesignMeasure T N p`. -/
theorem indepFun_splitRows_bernoulliDesignMeasure {T : ℕ} (N : ℕ) (R : Finset (Fin T))
    (p : unitInterval) :
    IndepFun (fun (x : TestMatrix T N) (t : {t : Fin T // t ∈ R}) ↦ x t.1)
      (fun (x : TestMatrix T N) (t : {t : Fin T // t ∉ R}) ↦ x t.1)
      (bernoulliDesignMeasure T N p) :=
  indepFun_of_measurePreserving_prod (splitRowsEquiv N R)
    (measurePreserving_splitRows_bernoulliDesignMeasure N R p)

/-- Row-splitting block factorization into `bernoulliDesignMeasure M₁ N p` and `M₂`. -/
theorem measurePreserving_splitRows_equiv_bernoulliDesignMeasure {T : ℕ} (N : ℕ) {M₁ M₂ : ℕ}
    (R : Finset (Fin T)) (e₁ : {t : Fin T // t ∈ R} ≃ Fin M₁)
    (e₂ : {t : Fin T // t ∉ R} ≃ Fin M₂) (p : unitInterval) :
    MeasurePreserving
      (fun (x : TestMatrix T N) ↦ ((fun s ↦ x (e₁.symm s).1), (fun s ↦ x (e₂.symm s).1)))
      (bernoulliDesignMeasure T N p)
      ((bernoulliDesignMeasure M₁ N p).prod (bernoulliDesignMeasure M₂ N p)) := by
  have hr : ∀ {ι : Type} [Fintype ι] {M : ℕ} (e : ι ≃ Fin M),
      MeasurePreserving (fun (x : ι → Fin N → Bool) s ↦ x (e.symm s))
        (Measure.pi fun _ : ι ↦ bernoulliRowMeasure N p) (bernoulliDesignMeasure M N p) := fun e ↦
    measurePreserving_arrowCongr' (fun _ ↦ bernoulliRowMeasure N p)
      (fun _ ↦ bernoulliRowMeasure N p) e (MeasurableEquiv.refl _) fun _ ↦ MeasurePreserving.id _
  exact ((hr e₁).prod (hr e₂)).comp (measurePreserving_splitRows_bernoulliDesignMeasure N R p)

/-! ### Combinatorial uniform prior and joint test measure -/

/-- The combinatorial uniform prior over $\Sigma_{N, \mathbf{K}}$ whenever `∑ r, K r ≤ N`. -/
noncomputable def combinatorialPriorMeasure {d N : ℕ} {K : Fin d → ℕ} (_hK : ∑ r, K r ≤ N) :
    Measure (Fin N → DefectivityLevel d) := Measure.uniformOfFinset (defectiveVectors d N K)

/-- Definitional unfolding of `combinatorialPriorMeasure`. -/
theorem combinatorialPriorMeasure_def {d N : ℕ} {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) :
    combinatorialPriorMeasure hK = Measure.uniformOfFinset (defectiveVectors d N K) := by rfl

/-- `combinatorialPriorMeasure hK` is a probability measure. -/
instance isProbabilityMeasure_combinatorialPriorMeasure {d N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) : IsProbabilityMeasure (combinatorialPriorMeasure hK) := by
  refine ⟨?_⟩; rw [combinatorialPriorMeasure_def, Measure.uniformOfFinset_apply]
  have hne : (defectiveVectors d N K).Nonempty := defectiveVectors_nonempty_iff.mpr hK
  simpa using ENNReal.div_self (by simpa using hne.card_pos.ne') (ENNReal.natCast_ne_top _)

/-- Exact singleton mass under `combinatorialPriorMeasure hK` in `ℝ≥0∞`. -/
theorem combinatorialPriorMeasure_apply_singleton {d N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (u : Fin N → DefectivityLevel d) : combinatorialPriorMeasure hK {u} =
      if u ∈ defectiveVectors d N K then (Nat.deficientMultinomial N K : ℝ≥0∞)⁻¹ else 0 := by
  rw [combinatorialPriorMeasure_def, Measure.uniformOfFinset_apply_singleton, card_defectiveVectors]
  split_ifs <;> rfl

/-- Exact singleton probability under `combinatorialPriorMeasure hK` in `ℝ`. -/
theorem combinatorialPriorMeasure_real_singleton {d N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (u : Fin N → DefectivityLevel d) : (combinatorialPriorMeasure hK).real {u} =
      if u ∈ defectiveVectors d N K then (Nat.deficientMultinomial N K : ℝ)⁻¹ else 0 := by
  rw [measureReal_def, combinatorialPriorMeasure_apply_singleton]; split_ifs <;> simp

/-- Singleton probability for `u ∈ defectiveVectors d N K`. -/
theorem combinatorialPriorMeasure_real_singleton_of_mem {d N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) {u : Fin N → DefectivityLevel d} (hu : u ∈ defectiveVectors d N K) :
    (combinatorialPriorMeasure hK).real {u} = (Nat.deficientMultinomial N K : ℝ)⁻¹ := by
  simp [combinatorialPriorMeasure_real_singleton hK, hu]

/-- Zero singleton probability outside `defectiveVectors d N K`. -/
theorem combinatorialPriorMeasure_real_singleton_of_notMem {d N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) {u : Fin N → DefectivityLevel d} (hu : u ∉ defectiveVectors d N K) :
    (combinatorialPriorMeasure hK).real {u} = 0 := by
  simp [combinatorialPriorMeasure_real_singleton hK, hu]

/-- Joint product probability measure `(combinatorialPriorMeasure hK).prod` with
`bernoulliDesignMeasure T N p` modeling independent $\mathbf{U}, \mathbf{X}$. -/
noncomputable def jointTestMeasure {d : ℕ} (T : ℕ) {N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    Measure ((Fin N → DefectivityLevel d) × TestMatrix T N) :=
  (combinatorialPriorMeasure hK).prod (bernoulliDesignMeasure T N p)

/-- Definitional unfolding of `jointTestMeasure`. -/
theorem jointTestMeasure_def {d : ℕ} (T : ℕ) {N : ℕ} {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) : jointTestMeasure T hK p =
      (combinatorialPriorMeasure hK).prod (bernoulliDesignMeasure T N p) := by rfl

/-- `jointTestMeasure T hK p` is a probability measure. -/
instance isProbabilityMeasure_jointTestMeasure {d : ℕ} (T : ℕ) {N : ℕ} {K : Fin d → ℕ}
    (hK : ∑ r, K r ≤ N) (p : unitInterval) :
    IsProbabilityMeasure (jointTestMeasure T hK p) := by rw [jointTestMeasure_def]; infer_instance

/-- Expansion of `jointTestMeasure T hK p` by averaging over `u ∈ defectiveVectors d N K`. -/
theorem jointTestMeasure_real_eq_sum_prior {d T N : ℕ} {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (E : Set ((Fin N → DefectivityLevel d) × TestMatrix T N)) :
    (jointTestMeasure T hK p).real E = (Nat.deficientMultinomial N K : ℝ)⁻¹ *
      ∑ u ∈ defectiveVectors d N K, (bernoulliDesignMeasure T N p).real {x | (u, x) ∈ E} := by
  rw [measureReal_def, jointTestMeasure_def, Measure.prod_apply MeasurableSet.of_discrete,
    lintegral_fintype, ENNReal.toReal_sum (by simp [ENNReal.mul_ne_top])]
  simp only [show ∀ u, (bernoulliDesignMeasure T N p (Prod.mk u ⁻¹' E) *
      combinatorialPriorMeasure hK {u}).toReal = if u ∈ defectiveVectors d N K then
      (Nat.deficientMultinomial N K : ℝ)⁻¹ * (bernoulliDesignMeasure T N p).real {x | (u, x) ∈ E}
      else 0 from fun u ↦ by
    rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def,
      combinatorialPriorMeasure_real_singleton hK u]; split_ifs <;> simp [Set.preimage],
    Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]

/-- Swapped Fubini expansion of `jointTestMeasure T hK p` by averaging over `x : TestMatrix T N`. -/
theorem jointTestMeasure_real_eq_sum_design {d T N : ℕ} {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N)
    (p : unitInterval) (E : Set ((Fin N → DefectivityLevel d) × TestMatrix T N)) :
    (jointTestMeasure T hK p).real E = ∑ x : TestMatrix T N,
      (bernoulliDesignMeasure T N p).real {x} *
        (combinatorialPriorMeasure hK).real {u | (u, x) ∈ E} := by
  rw [measureReal_def, jointTestMeasure_def, Measure.prod_apply_symm MeasurableSet.of_discrete,
    lintegral_fintype, ENNReal.toReal_sum (by simp [ENNReal.mul_ne_top])]
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [ENNReal.toReal_mul, mul_comm, ← measureReal_def, ← measureReal_def]; rfl

/-- Symmetry reduction: for any column-permutation-invariant joint event `E`, the joint
probability equals the Bernoulli design probability at any fixed `u₀ ∈ defectiveVectors d N K`. -/
theorem jointTestMeasure_real_eq_bernoulliDesignMeasure_of_perm_invariant {d T N : ℕ}
    {K : Fin d → ℕ} (hK : ∑ r, K r ≤ N) (p : unitInterval)
    {E : Set ((Fin N → DefectivityLevel d) × TestMatrix T N)}
    (hinv : ∀ (σ : Equiv.Perm (Fin N)) (u : Fin N → DefectivityLevel d) (x : TestMatrix T N),
      u ∈ defectiveVectors d N K → ((u ∘ σ, fun t i ↦ x t (σ i)) ∈ E ↔ (u, x) ∈ E))
    {u₀ : Fin N → DefectivityLevel d} (hu₀ : u₀ ∈ defectiveVectors d N K) :
    (jointTestMeasure T hK p).real E = (bernoulliDesignMeasure T N p).real {x | (u₀, x) ∈ E} := by
  rw [jointTestMeasure_real_eq_sum_prior]
  have hconst : ∀ u ∈ defectiveVectors d N K,
      (bernoulliDesignMeasure T N p).real {x | (u, x) ∈ E} =
        (bernoulliDesignMeasure T N p).real {x | (u₀, x) ∈ E} := fun u hu ↦ by
    obtain ⟨σ, rfl⟩ := exists_perm_comp_eq_of_mem_defectiveVectors hu₀ hu
    have hpre : {x : TestMatrix T N | (u₀ ∘ σ, x) ∈ E} =
        (fun (x : TestMatrix T N) t i ↦ x t (σ.symm i)) ⁻¹' {x | (u₀, x) ∈ E} := by
      ext x; simpa [Function.comp_assoc] using (hinv σ.symm (u₀ ∘ σ) x hu).symm
    rw [hpre, measureReal_def,
      (measurePreserving_permCols_bernoulliDesignMeasure T p σ.symm).measure_preimage
        MeasurableSet.of_discrete.nullMeasurableSet, ← measureReal_def]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_defectiveVectors,
    ← mul_assoc, inv_mul_cancel₀ (by exact_mod_cast (Nat.deficientMultinomial_pos_iff.mpr hK).ne'),
    one_mul]

/-! ### Intended-domain non-vacuity and edge-case witnesses -/

/-- Edge-case witness: an untested item with `u i = ⊥` is vacuously intruding yet satisfies
`itemMaxOutcome x u i = ⊥ = u i`. -/
theorem exists_isIntruding_itemMaxOutcome_eq_bot :
    ∃ (T N d : ℕ) (_ : NeZero d) (x : TestMatrix T N) (u : Fin N → DefectivityLevel d) (i : Fin N),
      IsIntruding x u i ∧ u i = ⊥ ∧ itemMaxOutcome x u i = ⊥ :=
  ⟨1, 1, 2, ⟨by decide⟩, (fun _ _ ↦ false), (fun _ ↦ ⊥), 0, fun _ ht ↦ by simp at ht,
    rfl, itemMaxOutcome_of_not_tested fun _ ↦ by simp⟩

/-- Joint non-vacuity benchmark witness on `d = 2, N = 5, K = ![1, 2], T = 4, p = 1 / 3`. -/
theorem jointTestMeasure_benchmark_witness :
    let u : Fin 5 → DefectivityLevel 2 :=
      ![(0 : DefectivityLevel 2), (1 : DefectivityLevel 2), (1 : DefectivityLevel 2), ⊤, ⊤]
    let x : TestMatrix 4 5 :=
      ![![true, false, false, true, false], ![false, true, false, true, false],
        ![false, false, true, false, false], ![false, false, false, false, false]]
    let K : Fin 2 → ℕ := ![1, 2]; let hK : ∑ r, K r ≤ 5 := by decide
    let p : unitInterval := ⟨1 / 3, by norm_num⟩
    (defectiveVectors 2 5 K).card = 30 ∧ u ∈ defectiveVectors 2 5 K ∧
      IsProbabilityMeasure (jointTestMeasure 4 hK p) ∧
      testOutcome x u 0 = (0 : DefectivityLevel 2) ∧ testOutcome x u 1 = (1 : DefectivityLevel 2) ∧
      testOutcome x u 3 = ⊤ ∧ itemMaxOutcome x u 3 = (1 : DefectivityLevel 2) ∧
      itemMaxOutcome x u 4 = ⊥ ∧ testedNondefCount x u (1 : DefectivityLevel 2) = 1 ∧
      untestedNondefCount x u = 1 ∧ intrudingNondefCount x u (1 : DefectivityLevel 2) = 2 ∧
      0 < (jointTestMeasure 4 hK p).real {(u, x)} := by
  intro u x K hK p
  refine ⟨by rw [card_defectiveVectors]; decide, by decide,
    isProbabilityMeasure_jointTestMeasure 4 hK p,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  rw [measureReal_def, jointTestMeasure_def, ← Set.singleton_prod_singleton, Measure.prod_prod,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def,
    combinatorialPriorMeasure_real_singleton_of_mem hK (by decide),
    bernoulliDesignMeasure_real_singleton,
    show (Nat.deficientMultinomial 5 K : ℝ) = 30 from by
      exact_mod_cast (show Nat.deficientMultinomial 5 K = 30 by decide)]
  norm_num [Fin.prod_univ_four, Fin.prod_univ_five, x]

end

end Papers.arxiv_2309_07264
