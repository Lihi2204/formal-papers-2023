module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hunter Chase, James Freitag, Lev Reyzin,
   "Applications of Littlestone dimension to query learning and to compression",
   arXiv:2310.04812 (v1), https://arxiv.org/abs/2310.04812v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WeightedInForest
public import PaperLib.Probability.Decision.OnlineRegret.Littlestone
public import PaperLib.Probability.Decision.OnlineRegret.LittlestoneApprox
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Thicket Query Graph, Deficient Cycles, and Query Rank Lower Bound

This module formalizes Section 2 (`\label{randomeq}`, up to Theorem 2.9 `\label{qrlowbound}`) of
Chase, Freitag, and Reyzin, *Applications of Littlestone dimension to query learning and to
compression* (`arXiv:2310.04812v1`).

## Main declarations

- `Papers.arxiv_2310_04812.conceptSymmDiff`, `Papers.arxiv_2310_04812.conceptSymmDiffFinset`:
  symmetric difference $\Delta(A, B) = \{x \in X \mid A(x) \neq B(x)\}$ of binary concepts as a
  `Set X` and as a `Finset X` on a finite domain.
- `Papers.arxiv_2310_04812.restrictTuple`, `Papers.arxiv_2310_04812.restrictPoint`,
  `Papers.arxiv_2310_04812.dimDrop`: Definition 2.1 ($\mathcal{C}_{\bar{x} = \bar{i}}$,
  $\mathcal{C}_{a = b}$, and Littlestone dimension drop
  $u(A, a) = \mathrm{Ldim}(\mathcal{C}) - \mathrm{Ldim}(\mathcal{C}_{a = A(a)})$).
- `Papers.arxiv_2310_04812.one_le_dimDrop_add_dimDrop`,
  `Papers.arxiv_2310_04812.one_le_dimDrop_add_dimDrop_of_finite`: Lemma 2.2,
  $u(A, a) + u(B, a) \ge 1$ whenever $A, B \in \mathcal{C}$ disagree at $a$.
- `Papers.arxiv_2310_04812.thicketWeight`, `Papers.arxiv_2310_04812.thicketQueryGraph`,
  `Papers.arxiv_2310_04812.queryRank`: Definitions 2.3 and 2.4, the thicket query graph
  $G_{TQ}(\mathcal{C}, \mu)$ (`WeightedDigraph`), edge weight $d(A, B)$, and extended-real query
  rank $\inf_{B \in \mathcal{C} \setminus \{A\}} d(A, B) \in \mathrm{WithTop}\,\mathbb{R}$.
- `Papers.arxiv_2310_04812.one_le_thicketWeight_add`: Lemma 2.5,
  $d(A, B) + d(B, A) \ge 1$ for distinct concepts $A \neq B \in \mathcal{C}$.
- `Papers.arxiv_2310_04812.IsDeficientCycle`, `Papers.arxiv_2310_04812.IsDegenerateCycle`,
  `Papers.arxiv_2310_04812.IsDeficientGraphCycle`: Definition 2.6, deficient (degenerate)
  $l$-cycles in a weighted directed graph.
- `Papers.arxiv_2310_04812.partitionCell`, `Papers.arxiv_2310_04812.partitionCell_comm`,
  `Papers.arxiv_2310_04812.conceptSymmDiff_eq_biUnion_partitionCell`,
  `Papers.arxiv_2310_04812.disjoint_partitionCell_of_ne`: partition cells $D(G, H)$ and
  Fact 2.8.
- `Papers.arxiv_2310_04812.not_isDeficientCycle_thicketWeight`,
  `not_isDeficientGraphCycle_thicketQueryGraph`: Theorem 2.7, the thicket query graph
  $G_{TQ}(\mathcal{C}, \mu)$ has no deficient
  $l$-cycles for $l \ge 2$.
- `Papers.arxiv_2310_04812.exists_half_le_queryRank`: Theorem 2.9,
  every nonempty concept class $\mathcal{C}$ on a finite domain contains a concept
  $A \in \mathcal{C}$ with query rank at least $1 / 2$.
-/

public section

namespace Papers.arxiv_2310_04812

open ProbabilityTheory

/-! ### Concept Symmetric Difference $\Delta(A, B)$ -/

/-- Symmetric difference $\Delta(A, B) = \{x \in X \mid A(x) \neq B(x)\}$ of two binary concepts
$A, B : X \to \mathrm{Bool}$. -/
def conceptSymmDiff {X : Type*} (A B : X → Bool) : Set X := {x : X | A x ≠ B x}

/-- Unfolding formula for `conceptSymmDiff`. -/
lemma conceptSymmDiff_def {X : Type*} (A B : X → Bool) :
    conceptSymmDiff A B = {x : X | A x ≠ B x} := by
  unfold conceptSymmDiff; rfl

/-- Membership in `conceptSymmDiff A B` holds if and only if $A$ and $B$ disagree at $x$. -/
@[simp]
lemma mem_conceptSymmDiff_iff {X : Type*} {A B : X → Bool} {x : X} :
    x ∈ conceptSymmDiff A B ↔ A x ≠ B x := by
  rw [conceptSymmDiff_def]; rfl

/-- `conceptSymmDiff` is symmetric in its two concept arguments. -/
lemma conceptSymmDiff_comm {X : Type*} (A B : X → Bool) :
    conceptSymmDiff A B = conceptSymmDiff B A := by ext x; simp [ne_comm]

/-- The symmetric difference of a concept with itself is empty. -/
@[simp]
lemma conceptSymmDiff_self {X : Type*} (A : X → Bool) : conceptSymmDiff A A = ∅ := by
  ext x; simp

/-- `conceptSymmDiff A B` is nonempty if and only if $A \neq B$. -/
@[simp]
lemma conceptSymmDiff_nonempty_iff {X : Type*} {A B : X → Bool} :
    (conceptSymmDiff A B).Nonempty ↔ A ≠ B := by
  simp [Set.Nonempty, Function.ne_iff]

/-- Finite-domain symmetric difference $\Delta(A, B) = \{x \in X \mid A(x) \neq B(x)\}$ as a
`Finset X`. -/
def conceptSymmDiffFinset {X : Type*} [Fintype X] (A B : X → Bool) : Finset X :=
  Finset.univ.filter fun x ↦ A x ≠ B x

/-- Unfolding formula for `conceptSymmDiffFinset`. -/
lemma conceptSymmDiffFinset_def {X : Type*} [Fintype X] (A B : X → Bool) :
    conceptSymmDiffFinset A B = Finset.univ.filter fun x ↦ A x ≠ B x := by
  unfold conceptSymmDiffFinset; rfl

/-- Membership in `conceptSymmDiffFinset A B` holds if and only if $A$ and $B$ disagree at $x$. -/
@[simp]
lemma mem_conceptSymmDiffFinset_iff {X : Type*} [Fintype X] {A B : X → Bool} {x : X} :
    x ∈ conceptSymmDiffFinset A B ↔ A x ≠ B x := by
  rw [conceptSymmDiffFinset_def]; simp

/-- Coercion of `conceptSymmDiffFinset A B` to `Set X` agrees with `conceptSymmDiff A B`. -/
@[simp]
lemma coe_conceptSymmDiffFinset {X : Type*} [Fintype X] (A B : X → Bool) :
    (conceptSymmDiffFinset A B : Set X) = conceptSymmDiff A B := by ext x; simp

/-- `conceptSymmDiffFinset` is symmetric in its two concept arguments. -/
lemma conceptSymmDiffFinset_comm {X : Type*} [Fintype X] (A B : X → Bool) :
    conceptSymmDiffFinset A B = conceptSymmDiffFinset B A := by ext x; simp [ne_comm]

/-- The finite symmetric difference of a concept with itself is empty. -/
@[simp]
lemma conceptSymmDiffFinset_self {X : Type*} [Fintype X] (A : X → Bool) :
    conceptSymmDiffFinset A A = ∅ := by ext x; simp

/-- `conceptSymmDiffFinset A B` is nonempty if and only if $A \neq B$. -/
@[simp]
lemma conceptSymmDiffFinset_nonempty_iff {X : Type*} [Fintype X] {A B : X → Bool} :
    (conceptSymmDiffFinset A B).Nonempty ↔ A ≠ B := by simp [Finset.Nonempty, Function.ne_iff]

/-! ### Definition 2.1 and Lemma 2.2: Restricted Classes and Littlestone Dimension Drop -/

/-- **Definition 2.1 (tuple slice)**: $\mathcal{C}_{\bar{x} = \bar{i}} =
\{A \in \mathcal{C} \mid \forall j \in \mathrm{Fin}\,n,\, A(x_j) = i_j\}$ for $\bar{x} \in X^n$ and
$\bar{i} \in \{0, 1\}^n$. -/
def restrictTuple {X : Type*} (C : Set (X → Bool)) {n : ℕ} (x : Fin n → X)
    (i : Fin n → Bool) : Set (X → Bool) :=
  {A ∈ C | ∀ j : Fin n, A (x j) = i j}

/-- Unfolding formula for `restrictTuple`. -/
lemma restrictTuple_def {X : Type*} (C : Set (X → Bool)) {n : ℕ} (x : Fin n → X)
    (i : Fin n → Bool) :
    restrictTuple C x i = {A ∈ C | ∀ j : Fin n, A (x j) = i j} := by
  unfold restrictTuple; rfl

/-- Membership characterization for `restrictTuple`. -/
@[simp]
lemma mem_restrictTuple_iff {X : Type*} {C : Set (X → Bool)} {n : ℕ} {x : Fin n → X}
    {i : Fin n → Bool} {A : X → Bool} :
    A ∈ restrictTuple C x i ↔ A ∈ C ∧ ∀ j : Fin n, A (x j) = i j := by
  rw [restrictTuple_def]; rfl

/-- `restrictTuple C x i` is a subset of `C`. -/
lemma restrictTuple_subset {X : Type*} (C : Set (X → Bool)) {n : ℕ} (x : Fin n → X)
    (i : Fin n → Bool) : restrictTuple C x i ⊆ C := fun _ h ↦ (mem_restrictTuple_iff.mp h).1

/-- **Definition 2.1 (single-point slice)**: $\mathcal{C}_{a = b} =
\{A \in \mathcal{C} \mid A(a) = b\}$ for $a \in X$ and $b \in \mathrm{Bool}$. -/
def restrictPoint {X : Type*} (C : Set (X → Bool)) (a : X) (b : Bool) : Set (X → Bool) :=
  {A ∈ C | A a = b}

/-- Unfolding formula for `restrictPoint`. -/
lemma restrictPoint_def {X : Type*} (C : Set (X → Bool)) (a : X) (b : Bool) :
    restrictPoint C a b = {A ∈ C | A a = b} := by
  unfold restrictPoint; rfl

/-- Membership characterization for `restrictPoint`. -/
@[simp]
lemma mem_restrictPoint_iff {X : Type*} {C : Set (X → Bool)} {a : X} {b : Bool}
    {A : X → Bool} : A ∈ restrictPoint C a b ↔ A ∈ C ∧ A a = b := by
  rw [restrictPoint_def]; rfl

/-- `restrictPoint C a b` is a subset of `C`. -/
lemma restrictPoint_subset {X : Type*} (C : Set (X → Bool)) (a : X) (b : Bool) :
    restrictPoint C a b ⊆ C := fun _ h ↦ (mem_restrictPoint_iff.mp h).1

/-- A $1$-tuple restriction `restrictTuple` coincides with the single-point restriction
`restrictPoint`. -/
lemma restrictTuple_one {X : Type*} (C : Set (X → Bool)) (x : Fin 1 → X) (i : Fin 1 → Bool) :
    restrictTuple C x i = restrictPoint C (x 0) (i 0) := by
  ext A; simp [Fin.forall_fin_one]

/-- **Definition 2.1 (Littlestone dimension drop)**:
$u(A, a) = \mathrm{Ldim}(\mathcal{C}) - \mathrm{Ldim}(\mathcal{C}_{a = A(a)})$. -/
noncomputable def dimDrop {X : Type*} (C : Set (X → Bool)) (A : X → Bool) (a : X) : ℕ :=
  littlestoneDim C - littlestoneDim (restrictPoint C a (A a))

/-- Unfolding lemma for `dimDrop`. -/
lemma dimDrop_def {X : Type*} (C : Set (X → Bool)) (A : X → Bool) (a : X) :
    dimDrop C A a = littlestoneDim C - littlestoneDim (restrictPoint C a (A a)) := by
  unfold dimDrop; rfl

/-- `dimDrop C A a` depends on the concept $A$ only through its boolean value $A(a)$ at $a$. -/
lemma dimDrop_congr_eval {X : Type*} (C : Set (X → Bool)) {A B : X → Bool} {a : X}
    (h : A a = B a) : dimDrop C A a = dimDrop C B a := by rw [dimDrop_def, dimDrop_def, h]

/-- Slicing a concept class $\mathcal{C}$ at a point $a \in X$ does not increase its Littlestone
dimension when the shatterable depths of $\mathcal{C}$ are bounded above. -/
theorem littlestoneDim_restrictPoint_le {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) (a : X) (b : Bool) :
    littlestoneDim (restrictPoint C a b) ≤ littlestoneDim C :=
  littlestoneDim_mono_set (restrictPoint_subset C a b) hbdd

/-- For any $a \in X$ and any concept class $\mathcal{C}$ whose shatterable depths are bounded
above, at least one of the two point slices $\mathcal{C}_{a = \mathrm{false}}$ and
$\mathcal{C}_{a = \mathrm{true}}$ either is empty or has Littlestone dimension strictly less than
$\mathrm{Ldim}(\mathcal{C})$. -/
theorem littlestoneDim_restrictPoint_lt_or {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) (a : X) :
    (restrictPoint C a false = ∅ ∨
        littlestoneDim (restrictPoint C a false) < littlestoneDim C) ∨
      (restrictPoint C a true = ∅ ∨
        littlestoneDim (restrictPoint C a true) < littlestoneDim C) := by
  by_cases hF : restrictPoint C a false = ∅
  · exact Or.inl (Or.inl hF)
  by_cases hT : restrictPoint C a true = ∅
  · exact Or.inr (Or.inl hT)
  have hF_ne : (restrictPoint C a false).Nonempty := Set.nonempty_iff_ne_empty.mpr hF
  have hT_ne : (restrictPoint C a true).Nonempty := Set.nonempty_iff_ne_empty.mpr hT
  have hC_ne : C.Nonempty := hF_ne.mono (restrictPoint_subset C a false)
  have hbddF : BddAbove {k : ℕ | HasLittlestoneDimGe (restrictPoint C a false) k} :=
    hbdd.mono fun _ hk ↦ hk.mono_set (restrictPoint_subset C a false)
  have hbddT : BddAbove {k : ℕ | HasLittlestoneDimGe (restrictPoint C a true) k} :=
    hbdd.mono fun _ hk ↦ hk.mono_set (restrictPoint_subset C a true)
  by_contra! hnot
  have hgeF := (le_littlestoneDim_iff hF_ne hbddF).mp hnot.1.2
  have hgeT := (le_littlestoneDim_iff hT_ne hbddT).mp hnot.2.2
  have hsucc : HasLittlestoneDimGe C (littlestoneDim C + 1) :=
    hasLittlestoneDimGe_succ_iff.mpr ⟨a, hgeF, hgeT⟩
  have := (le_littlestoneDim_iff hC_ne hbdd).mpr hsucc
  omega

/-- **Lemma 2.2**: For $A, B \in \mathcal{C}$ and $a \in X$ with
$A(a) \neq B(a)$, the Littlestone dimension drops satisfy $u(A, a) + u(B, a) \ge 1$. -/
theorem one_le_dimDrop_add_dimDrop {X : Type*} {C : Set (X → Bool)}
    (hbdd : BddAbove {k : ℕ | HasLittlestoneDimGe C k}) {A B : X → Bool}
    (hA : A ∈ C) (hB : B ∈ C) {a : X} (hab : A a ≠ B a) :
    1 ≤ dimDrop C A a + dimDrop C B a := by
  have hF_ne : (restrictPoint C a false).Nonempty := by
    cases hAa : A a
    · exact ⟨A, hA, hAa⟩
    · exact ⟨B, hB, by cases hB' : B a <;> simp_all⟩
  have hT_ne : (restrictPoint C a true).Nonempty := by
    cases hAa : A a
    · exact ⟨B, hB, by cases hB' : B a <;> simp_all⟩
    · exact ⟨A, hA, hAa⟩
  rcases littlestoneDim_restrictPoint_lt_or hbdd a with (hF_emp | hF_lt) | (hT_emp | hT_lt)
  · exact (hF_ne.ne_empty hF_emp).elim
  · cases hAa : A a
    · simp only [dimDrop, hAa]; omega
    · have hBa : B a = false := by cases hB' : B a <;> simp_all
      simp only [dimDrop, hBa]; omega
  · exact (hT_ne.ne_empty hT_emp).elim
  · cases hAa : A a
    · have hBa : B a = true := by cases hB' : B a <;> simp_all
      simp only [dimDrop, hBa]; omega
    · simp only [dimDrop, hAa]; omega

/-- **Lemma 2.2 (`\label{ulemma}`, finite domain specialization)**: On a finite domain $X$,
$u(A, a) + u(B, a) \ge 1$ holds for all $A, B \in \mathcal{C}$ and $a \in X$ with $A(a) \neq B(a)$
without an explicit boundedness hypothesis. -/
theorem one_le_dimDrop_add_dimDrop_of_finite {X : Type*} [Finite X] {C : Set (X → Bool)}
    {A B : X → Bool} (hA : A ∈ C) (hB : B ∈ C) {a : X} (hab : A a ≠ B a) :
    1 ≤ dimDrop C A a + dimDrop C B a :=
  one_le_dimDrop_add_dimDrop (bddAbove_hasLittlestoneDimGe_of_finite C.toFinite) hA hB hab

/-! ### Definitions 2.3 and 2.4 and Lemma 2.5: Thicket Query Graph and Query Rank -/

/-- **Definition 2.3 (thicket query graph edge weight $d(A, B)$)**: the expected value of
$u(B, x) = \mathrm{Ldim}(\mathcal{C}) - \mathrm{Ldim}(\mathcal{C}_{x = B(x)})$ over
$x \in \Delta(A, B)$ with respect to $\mu|_{\Delta(A, B)}$. -/
noncomputable def thicketWeight {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : X → Bool) : ℝ :=
  (∑ x ∈ conceptSymmDiffFinset A B, μ x * (dimDrop C B x : ℝ)) /
    (∑ x ∈ conceptSymmDiffFinset A B, μ x)

/-- Unfolding formula for `thicketWeight C μ A B`. -/
lemma thicketWeight_def {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : X → Bool) :
    thicketWeight C μ A B =
      (∑ x ∈ conceptSymmDiffFinset A B, μ x * (dimDrop C B x : ℝ)) /
        (∑ x ∈ conceptSymmDiffFinset A B, μ x) := by
  unfold thicketWeight; rfl

/-- **Definition 2.3 (thicket query graph $G_{TQ}(\mathcal{C}, \mu)$)**: the loopless complete
weighted directed graph (`WeightedDigraph`) on vertex set $\mathcal{C}$ whose directed edge from
$A$ to $B$ ($A \neq B$) has weight `thicketWeight C μ A B`. -/
noncomputable def thicketQueryGraph {X : Type*} [Fintype X] (C : Set (X → Bool))
    (μ : X → ℝ) : WeightedDigraph C where
  graph := ⟨fun A B ↦ A ≠ B⟩
  weight A B := thicketWeight C μ A.1 B.1

/-- Adjacency characterization for `thicketQueryGraph C μ`. -/
@[simp]
lemma thicketQueryGraph_adj {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : C) : (thicketQueryGraph C μ).graph.Adj A B ↔ A ≠ B := by
  unfold thicketQueryGraph; rfl

/-- Weight formula for `thicketQueryGraph C μ`. -/
@[simp]
lemma thicketQueryGraph_weight {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : C) : (thicketQueryGraph C μ).weight A B = thicketWeight C μ A.1 B.1 := by
  unfold thicketQueryGraph; rfl

/-- Clearing the denominator $\mu(\Delta(A, B))$ in `thicketWeight C μ A B` when
$\mu(\Delta(A, B)) \neq 0$. -/
lemma mul_thicketWeight {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A B : X → Bool) (hμ : ∑ x ∈ conceptSymmDiffFinset A B, μ x ≠ 0) :
    (∑ x ∈ conceptSymmDiffFinset A B, μ x) * thicketWeight C μ A B =
      ∑ x ∈ conceptSymmDiffFinset A B, μ x * (dimDrop C B x : ℝ) := by
  rw [thicketWeight_def, mul_div_cancel₀ _ hμ]

/-- `thicketWeight C μ A B` is nonnegative whenever $\mu \ge 0$. -/
lemma thicketWeight_nonneg {X : Type*} [Fintype X] (C : Set (X → Bool)) {μ : X → ℝ}
    (hμ : ∀ x : X, 0 ≤ μ x) (A B : X → Bool) : 0 ≤ thicketWeight C μ A B := by
  rw [thicketWeight_def]
  exact div_nonneg (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hμ x) (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun x _ ↦ hμ x)

/-- **Definition 2.4 (query rank)**: the query rank of $A \in \mathcal{C}$ in the loopless thicket
query graph $G_{TQ}(\mathcal{C}, \mu)$ is $\inf_{B \in \mathcal{C} \setminus \{A\}} d(A, B)$ in
`WithTop ℝ` (taking value `⊤` when $\mathcal{C} \setminus \{A\} = \emptyset$). -/
noncomputable def queryRank {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ)
    (A : X → Bool) : WithTop ℝ :=
  sInf ((fun B ↦ (thicketWeight C μ A B : WithTop ℝ)) '' (C \ {A}))

/-- Unfolding formula for `queryRank C μ A`. -/
lemma queryRank_def {X : Type*} [Fintype X] (C : Set (X → Bool)) (μ : X → ℝ) (A : X → Bool) :
    queryRank C μ A = sInf ((fun B ↦ (thicketWeight C μ A B : WithTop ℝ)) '' (C \ {A})) := by
  unfold queryRank; rfl

/-- When $\mathcal{C} \setminus \{A\} = \emptyset$, the query rank of $A$ is `⊤`. -/
lemma queryRank_eq_top_of_sdiff_singleton_empty {X : Type*} [Fintype X] {C : Set (X → Bool)}
    {μ : X → ℝ} {A : X → Bool} (h : C \ {A} = ∅) :
    queryRank C μ A = ⊤ := by
  rw [queryRank_def, h, Set.image_empty, WithTop.sInf_empty]

private lemma queryRank_eq_coe_of_nonempty {X : Type*} [Fintype X] {C : Set (X → Bool)}
    {μ : X → ℝ} {A : X → Bool} (hne : (C \ {A}).Nonempty) :
    queryRank C μ A = ((sInf (thicketWeight C μ A '' (C \ {A})) : ℝ) : WithTop ℝ) := by
  let s : Set (WithTop ℝ) := (fun B ↦ (thicketWeight C μ A B : WithTop ℝ)) '' (C \ {A})
  obtain ⟨B₀, hB₀⟩ := hne
  have hnot_top : ¬ s ⊆ {⊤} := by
    intro hsub
    have hmem : (thicketWeight C μ A B₀ : WithTop ℝ) ∈ ({⊤} : Set (WithTop ℝ)) :=
      hsub ⟨B₀, hB₀, rfl⟩
    simp at hmem
  have hs₀_fin : (thicketWeight C μ A '' (C \ {A})).Finite :=
    (C.toFinite.subset Set.sdiff_subset).image _
  obtain ⟨m, hm⟩ := hs₀_fin.bddBelow
  have hbdd : BddBelow s := by
    refine ⟨(m : WithTop ℝ), ?_⟩
    rintro y ⟨B, hB, rfl⟩
    exact WithTop.coe_le_coe.mpr (hm ⟨B, hB, rfl⟩)
  have hpre : ((↑) ⁻¹' s : Set ℝ) = thicketWeight C μ A '' (C \ {A}) := by
    ext r
    simp only [Set.mem_preimage, Set.mem_image, s, WithTop.coe_eq_coe]
  rw [queryRank_def, WithTop.sInf_eq hnot_top hbdd, hpre]

/-- A real threshold $c$ is at most `queryRank C μ A` if and only if $c \le d(A, B)$ for every
$B \in \mathcal{C}$ distinct from $A$. -/
theorem le_queryRank_iff {X : Type*} [Fintype X] {C : Set (X → Bool)}
    {μ : X → ℝ} {A : X → Bool} {c : ℝ} :
    (c : WithTop ℝ) ≤ queryRank C μ A ↔ ∀ B ∈ C, A ≠ B → c ≤ thicketWeight C μ A B := by
  by_cases hne : (C \ {A}).Nonempty
  · rw [queryRank_eq_coe_of_nonempty hne, WithTop.coe_le_coe]
    have hs₀_fin : (thicketWeight C μ A '' (C \ {A})).Finite :=
      (C.toFinite.subset Set.sdiff_subset).image _
    rw [le_csInf_iff hs₀_fin.bddBelow (hne.image _)]
    simp only [Set.mem_image, Set.mem_sdiff, Set.mem_singleton_iff, forall_exists_index, and_imp]
    exact ⟨fun h B hBC hAB ↦ h _ B hBC hAB.symm rfl,
      fun h _ B hBC hBA heq ↦ heq ▸ h B hBC (Ne.symm hBA)⟩
  · have hemp : C \ {A} = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    rw [queryRank_eq_top_of_sdiff_singleton_empty hemp]
    refine ⟨fun _ B hB hAB ↦ ?_, fun _ ↦ le_top⟩
    exfalso
    have : B ∈ C \ {A} := ⟨hB, hAB.symm⟩
    rw [hemp] at this
    exact this

/-- The query rank of $A$ is at most $d(A, B)$ for every $B \in \mathcal{C}$ with $A \neq B$. -/
theorem queryRank_le {X : Type*} [Fintype X] {C : Set (X → Bool)} {μ : X → ℝ}
    (A : X → Bool) {B : X → Bool} (hB : B ∈ C) (hAB : A ≠ B) :
    queryRank C μ A ≤ (thicketWeight C μ A B : WithTop ℝ) := by
  have hne : (C \ {A}).Nonempty := ⟨B, hB, hAB.symm⟩
  have hs₀_fin : (thicketWeight C μ A '' (C \ {A})).Finite :=
    (C.toFinite.subset Set.sdiff_subset).image _
  rw [queryRank_eq_coe_of_nonempty hne, WithTop.coe_le_coe]
  exact csInf_le hs₀_fin.bddBelow ⟨B, ⟨hB, hAB.symm⟩, rfl⟩

/-- **Lemma 2.5**: For any distinct concepts $A \neq B \in \mathcal{C}$ with
positive measure $\mu(\Delta(A, B)) > 0$, $d(A, B) + d(B, A) \ge 1$. -/
theorem one_le_thicketWeight_add {X : Type*} [Fintype X] {C : Set (X → Bool)} {μ : X → ℝ}
    (hμ_nonneg : ∀ x : X, 0 ≤ μ x) {A B : X → Bool} (hA : A ∈ C) (hB : B ∈ C)
    (_hAB : A ≠ B) (hμ_pos : 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x) :
    1 ≤ thicketWeight C μ A B + thicketWeight C μ B A := by
  rw [thicketWeight_def, thicketWeight_def,
    conceptSymmDiffFinset_comm B A, ← add_div, ← Finset.sum_add_distrib,
    le_div_iff₀ hμ_pos, one_mul]
  refine Finset.sum_le_sum fun a ha ↦ ?_
  have hab : A a ≠ B a := mem_conceptSymmDiffFinset_iff.mp ha
  have hdrop : (1 : ℝ) ≤ (dimDrop C B a : ℝ) + (dimDrop C A a : ℝ) := by
    exact_mod_cast (by
      have := one_le_dimDrop_add_dimDrop_of_finite hA hB hab
      omega : 1 ≤ dimDrop C B a + dimDrop C A a)
  calc
    μ a = μ a * 1 := (mul_one _).symm
    _ ≤ μ a * ((dimDrop C B a : ℝ) + (dimDrop C A a : ℝ)) :=
      mul_le_mul_of_nonneg_left hdrop (hμ_nonneg a)
    _ = μ a * (dimDrop C B a : ℝ) + μ a * (dimDrop C A a : ℝ) := mul_add _ _ _

/-! ### Definition 2.6: Deficient (Degenerate) Cycles -/

/-- **Definition 2.6 (`\cite{angluin2017power}`, Definition 14)**: A *deficient $l$-cycle* in a
weighted directed graph with vertex set $C$ and edge weight $d$ is a sequence $v_0, \ldots, v_{l-1}$
of $l > 1$ distinct vertices in $C$ such that $d(v_i, v_{(i+1)\bmod l}) \le 1/2$ for all
$i \in \mathrm{Fin}\,l$, with strict inequality for at least one $i \in \mathrm{Fin}\,l$. -/
def IsDeficientCycle {V : Type*} (C : Set V) (d : V → V → ℝ) (l : ℕ) (v : Fin l → V) : Prop :=
  1 < l ∧ Function.Injective v ∧ (∀ i : Fin l, v i ∈ C) ∧
    (∀ i : Fin l, d (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) ≤ 1 / 2) ∧
    (∃ i : Fin l, d (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) < 1 / 2)

/-- Unfolding formula for `IsDeficientCycle`. -/
lemma isDeficientCycle_def {V : Type*} (C : Set V) (d : V → V → ℝ) (l : ℕ) (v : Fin l → V) :
    IsDeficientCycle C d l v = (1 < l ∧ Function.Injective v ∧ (∀ i : Fin l, v i ∈ C) ∧
      (∀ i : Fin l, d (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) ≤ 1 / 2) ∧
      (∃ i : Fin l,
        d (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) < 1 / 2)) := by
  unfold IsDeficientCycle; rfl

/-- Synonym for `IsDeficientCycle`, matching the paper's interchangeable use of *deficient* and
*degenerate* $l$-cycles in Theorem 2.7. -/
abbrev IsDegenerateCycle {V : Type*} (C : Set V) (d : V → V → ℝ) (l : ℕ)
    (v : Fin l → V) : Prop :=
  IsDeficientCycle C d l v

/-- Deficient $l$-cycle predicate phrased directly on a `WeightedDigraph V`. -/
def IsDeficientGraphCycle {V : Type*} (W : WeightedDigraph V) (l : ℕ) (v : Fin l → V) : Prop :=
  1 < l ∧ Function.Injective v ∧
    (∀ i : Fin l,
      W.graph.Adj (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) ∧
    (∀ i : Fin l,
      W.weight (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) ≤ 1 / 2) ∧
    (∃ i : Fin l,
      W.weight (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) < 1 / 2)

/-- Unfolding formula for `IsDeficientGraphCycle`. -/
lemma isDeficientGraphCycle_def {V : Type*} (W : WeightedDigraph V) (l : ℕ)
    (v : Fin l → V) :
    IsDeficientGraphCycle W l v = (1 < l ∧ Function.Injective v ∧
      (∀ i : Fin l,
        W.graph.Adj (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) ∧
      (∀ i : Fin l,
        W.weight (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) ≤ 1 / 2) ∧
      (∃ i : Fin l,
        W.weight (v i) (v ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) < 1 / 2)) := by
  unfold IsDeficientGraphCycle; rfl

/-! ### Partition Cells $D(G, H)$ and Fact 2.8 -/

/-- Partition cell $D(G, H)$ of domain elements $a \in X$ on which every concept in $G$ takes a
common value, every concept in $H$ takes a common value, and the values on $G$ and $H$ differ:
$$D(G, H) = \{a \in X \mid \forall A_1, B_1 \in G,\, \forall A_2, B_2 \in H,\,
A_1(a) = B_1(a) \wedge A_2(a) = B_2(a) \wedge A_1(a) \neq A_2(a)\}.$$ -/
def partitionCell {X : Type*} (G H : Set (X → Bool)) : Set X :=
  {a : X | (∀ A₁ ∈ G, ∀ B₁ ∈ G, A₁ a = B₁ a) ∧
    (∀ A₂ ∈ H, ∀ B₂ ∈ H, A₂ a = B₂ a) ∧
    (∀ A₁ ∈ G, ∀ A₂ ∈ H, A₁ a ≠ A₂ a)}

/-- Unfolding formula for `partitionCell G H`. -/
lemma partitionCell_def {X : Type*} (G H : Set (X → Bool)) :
    partitionCell G H = {a : X | (∀ A₁ ∈ G, ∀ B₁ ∈ G, A₁ a = B₁ a) ∧
      (∀ A₂ ∈ H, ∀ B₂ ∈ H, A₂ a = B₂ a) ∧
      (∀ A₁ ∈ G, ∀ A₂ ∈ H, A₁ a ≠ A₂ a)} := by
  unfold partitionCell; rfl

/-- Membership characterization for `partitionCell G H`. -/
@[simp]
lemma mem_partitionCell_iff {X : Type*} {G H : Set (X → Bool)} {a : X} :
    a ∈ partitionCell G H ↔
      (∀ A₁ ∈ G, ∀ B₁ ∈ G, A₁ a = B₁ a) ∧
      (∀ A₂ ∈ H, ∀ B₂ ∈ H, A₂ a = B₂ a) ∧
      (∀ A₁ ∈ G, ∀ A₂ ∈ H, A₁ a ≠ A₂ a) := by
  rw [partitionCell_def]; rfl

/-- `partitionCell` is symmetric: $D(G, H) = D(H, G)$. -/
theorem partitionCell_comm {X : Type*} (G H : Set (X → Bool)) :
    partitionCell G H = partitionCell H G := by
  ext a; simp only [mem_partitionCell_iff]
  exact ⟨fun ⟨hG, hH, hGH⟩ ↦ ⟨hH, hG, fun A₂ hA₂ A₁ hA₁ ↦ (hGH A₁ hA₁ A₂ hA₂).symm⟩,
    fun ⟨hH, hG, hHG⟩ ↦ ⟨hG, hH, fun A₁ hA₁ A₂ hA₂ ↦ (hHG A₂ hA₂ A₁ hA₁).symm⟩⟩

/-- **Fact 2.8 (`\label{usefulfact}`, union decomposition)**: For any set of concepts $\mathcal{X}$
and $A, B \in \mathcal{X}$, the symmetric difference $\Delta(A, B)$ is the union of the partition
cells $D(G, \mathcal{X} \setminus G)$ over all subsets $G \subseteq \mathcal{X}$ with $A \in G$ and
$B \in \mathcal{X} \setminus G$. -/
theorem conceptSymmDiff_eq_biUnion_partitionCell {X : Type*} (S : Set (X → Bool))
    {A B : X → Bool} (hA : A ∈ S) (hB : B ∈ S) :
    conceptSymmDiff A B =
      ⋃ (G : Set (X → Bool)) (_ : G ⊆ S) (_ : A ∈ G) (_ : B ∈ S \ G),
        partitionCell G (S \ G) := by
  ext a; simp only [mem_conceptSymmDiff_iff, Set.mem_iUnion, mem_partitionCell_iff]
  refine ⟨fun hab ↦ ⟨{C ∈ S | C a = A a}, fun _ h ↦ h.1, ⟨hA, rfl⟩,
    ⟨hB, fun h ↦ hab h.2.symm⟩, ?_, ?_, ?_⟩,
    fun ⟨G, _, hAG, hBG, _, _, hGH⟩ ↦ hGH A hAG B hBG⟩
  · rintro A₁ ⟨_, hA₁⟩ B₁ ⟨_, hB₁⟩; rw [hA₁, hB₁]
  · rintro A₂ ⟨hA₂S, hA₂⟩ B₂ ⟨hB₂S, hB₂⟩
    have hA₂' : A₂ a ≠ A a := fun h ↦ hA₂ ⟨hA₂S, h⟩
    have hB₂' : B₂ a ≠ A a := fun h ↦ hB₂ ⟨hB₂S, h⟩
    cases h1 : A₂ a <;> cases h2 : B₂ a <;> cases h3 : A a <;> simp_all
  · rintro A₁ ⟨_, hA₁⟩ A₂ ⟨hA₂S, hA₂⟩; rw [hA₁]; exact fun h ↦ hA₂ ⟨hA₂S, h.symm⟩

/-- **Fact 2.8 (`\label{usefulfact}`, pairwise disjointness)**: For any $A \in S$, the partition
cells $D(G_1, S \setminus G_1)$ and $D(G_2, S \setminus G_2)$ with $G_1, G_2 \subseteq S$,
$A \in G_1 \cap G_2$, and $G_1 \neq G_2$ are disjoint. -/
theorem disjoint_partitionCell_of_ne {X : Type*} {S G₁ G₂ : Set (X → Bool)} {A : X → Bool}
    (hG₁ : G₁ ⊆ S) (hG₂ : G₂ ⊆ S) (hA₁ : A ∈ G₁) (hA₂ : A ∈ G₂) (hne : G₁ ≠ G₂) :
    Disjoint (partitionCell G₁ (S \ G₁)) (partitionCell G₂ (S \ G₂)) := by
  rw [Set.disjoint_left]; intro a ha₁ ha₂; apply hne; ext C
  exact ⟨fun hC₁ ↦ by
      by_contra hC₂; exact ha₂.2.2 A hA₂ C ⟨hG₁ hC₁, hC₂⟩ (ha₁.1 C hC₁ A hA₁).symm,
    fun hC₂ ↦ by
      by_contra hC₁; exact ha₁.2.2 A hA₁ C ⟨hG₂ hC₂, hC₁⟩ (ha₂.1 C hC₂ A hA₂).symm⟩

/-! ### Theorem 2.7 and Theorem 2.9 -/

private def cycleNext {l : ℕ} (i : Fin l) : Fin l :=
  ⟨(i.1 + 1) % l, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩

private lemma cycleNext_injective {l : ℕ} : Function.Injective (@cycleNext l) := by
  intro i j hij
  have hval : (i.1 + 1) % l = (j.1 + 1) % l := congrArg Fin.val hij
  have hi := i.2; have hj := j.2; ext
  by_cases hi1 : i.1 + 1 < l <;> by_cases hj1 : j.1 + 1 < l
  · rw [Nat.mod_eq_of_lt hi1, Nat.mod_eq_of_lt hj1] at hval; omega
  · have hj_eq : j.1 + 1 = l := by omega
    rw [Nat.mod_eq_of_lt hi1, hj_eq, Nat.mod_self] at hval; omega
  · have hi_eq : i.1 + 1 = l := by omega
    rw [hi_eq, Nat.mod_self, Nat.mod_eq_of_lt hj1] at hval; omega
  · omega

private lemma sum_cycleNext_sub_self {l : ℕ} (g : Fin l → ℝ) :
    ∑ i : Fin l, (g (cycleNext i) - g i) = 0 := by
  have hbij : Function.Bijective (@cycleNext l) :=
    (Fintype.bijective_iff_injective_and_card (@cycleNext l)).mpr ⟨cycleNext_injective, rfl⟩
  have hsum : ∑ i : Fin l, g (cycleNext i) = ∑ i : Fin l, g i :=
    Fintype.sum_bijective cycleNext hbij (fun i ↦ g (cycleNext i)) g (fun _ ↦ rfl)
  rw [Finset.sum_sub_distrib, hsum, sub_self]

private lemma bool_transition_weight_eq (uF uT : ℝ) (b₁ b₂ : Bool) :
    (if b₁ ≠ b₂ then (if b₂ then uT else uF) else 0) =
      ((uT + uF) / 2) * (if b₁ ≠ b₂ then (1 : ℝ) else 0) +
        ((uT - uF) / 2) * ((if b₂ then (1 : ℝ) else 0) - (if b₁ then (1 : ℝ) else 0)) := by
  cases b₁ <;> cases b₂ <;> simp <;> ring

private lemma half_sum_le_sum_dimDrop_cycle {X : Type*} [Finite X] (C : Set (X → Bool))
    {l : ℕ} (v : Fin l → (X → Bool)) (hvC : ∀ i : Fin l, v i ∈ C) (a : X) :
    (1 / 2 : ℝ) * ∑ i : Fin l, (if v i a ≠ v (cycleNext i) a then (1 : ℝ) else 0) ≤
      ∑ i : Fin l,
        (if v i a ≠ v (cycleNext i) a then (dimDrop C (v (cycleNext i)) a : ℝ) else 0) := by
  by_cases hex : ∃ i : Fin l, v i a ≠ v (cycleNext i) a
  · obtain ⟨i₀, hi₀⟩ := hex
    let uF : ℝ := ((littlestoneDim C - littlestoneDim (restrictPoint C a false) : ℕ) : ℝ)
    let uT : ℝ := ((littlestoneDim C - littlestoneDim (restrictPoint C a true) : ℕ) : ℝ)
    have hdrop_eq : ∀ b : X → Bool, (dimDrop C b a : ℝ) = if b a then uT else uF := fun b ↦ by
      cases hb : b a <;> simp [dimDrop_def, hb, uF, uT]
    have hu_sum : (1 : ℝ) ≤ uT + uF := by
      have h1 := one_le_dimDrop_add_dimDrop_of_finite (hvC i₀) (hvC (cycleNext i₀)) hi₀
      have h1r : (1 : ℝ) ≤ (dimDrop C (v i₀) a : ℝ) + (dimDrop C (v (cycleNext i₀)) a : ℝ) := by
        exact_mod_cast h1
      rw [hdrop_eq (v i₀), hdrop_eq (v (cycleNext i₀))] at h1r
      cases hvi : v i₀ a <;> cases hvn : v (cycleNext i₀) a <;> simp_all [add_comm]
    have hterm : ∀ i : Fin l,
        (if v i a ≠ v (cycleNext i) a then (dimDrop C (v (cycleNext i)) a : ℝ) else 0) =
          ((uT + uF) / 2) * (if v i a ≠ v (cycleNext i) a then (1 : ℝ) else 0) +
            ((uT - uF) / 2) *
              ((if v (cycleNext i) a then (1 : ℝ) else 0) -
                (if v i a then (1 : ℝ) else 0)) := fun i ↦ by
      rw [hdrop_eq (v (cycleNext i))]
      exact bool_transition_weight_eq uF uT (v i a) (v (cycleNext i) a)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_cycleNext_sub_self (fun i ↦ if v i a then (1 : ℝ) else 0), mul_zero, add_zero]
    exact mul_le_mul_of_nonneg_right (by linarith)
      (Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num)
  · push Not at hex
    have h0 : ∀ i : Fin l, ¬ (v i a ≠ v (cycleNext i) a) := fun i h ↦ h (hex i)
    simp [h0]

/-- **Theorem 2.7**: The thicket query graph $G_{TQ}(\mathcal{C}, \mu)$ has no
deficient (degenerate) $l$-cycles for any $l \ge 2$. -/
theorem not_isDeficientCycle_thicketWeight {X : Type*} [Fintype X]
    (C : Set (X → Bool)) (μ : X → ℝ) (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x)
    (l : ℕ) (v : Fin l → (X → Bool)) :
    ¬ IsDeficientCycle C (thicketWeight C μ) l v := by
  rintro ⟨hl, hv_inj, hvC, hle, ⟨i_strict, hlt⟩⟩
  have hne_next : ∀ i : Fin l, v i ≠ v (cycleNext i) := fun i heq ↦ by
    have hval : i.1 = (i.1 + 1) % l := congrArg Fin.val (hv_inj heq)
    by_cases hi1 : i.1 + 1 < l
    · rw [Nat.mod_eq_of_lt hi1] at hval; omega
    · have hi_eq : i.1 + 1 = l := by omega
      rw [hi_eq, Nat.mod_self] at hval; omega
  have hterm_le : ∀ i : Fin l,
      ∑ a ∈ conceptSymmDiffFinset (v i) (v (cycleNext i)),
        μ a * (dimDrop C (v (cycleNext i)) a : ℝ) ≤
      (1 / 2 : ℝ) * ∑ a ∈ conceptSymmDiffFinset (v i) (v (cycleNext i)), μ a := fun i ↦ by
    have hpos := hμ_pos (v i) (hvC i) (v (cycleNext i)) (hvC _) (hne_next i)
    have hwi : thicketWeight C μ (v i) (v (cycleNext i)) ≤ 1 / 2 := hle i
    rw [thicketWeight_def, div_le_iff₀ hpos] at hwi; linarith
  have hterm_lt :
      ∑ a ∈ conceptSymmDiffFinset (v i_strict) (v (cycleNext i_strict)),
        μ a * (dimDrop C (v (cycleNext i_strict)) a : ℝ) <
      (1 / 2 : ℝ) *
        ∑ a ∈ conceptSymmDiffFinset (v i_strict) (v (cycleNext i_strict)), μ a := by
    have hpos := hμ_pos (v i_strict) (hvC i_strict) (v (cycleNext i_strict))
      (hvC _) (hne_next i_strict)
    have hwi : thicketWeight C μ (v i_strict) (v (cycleNext i_strict)) < 1 / 2 := hlt
    rw [thicketWeight_def, div_lt_iff₀ hpos] at hwi; linarith
  have hsum_strict :=
    Finset.sum_lt_sum (fun i _ ↦ hterm_le i) ⟨i_strict, Finset.mem_univ _, hterm_lt⟩
  have hLHS_eq :
      (∑ i : Fin l, ∑ a ∈ conceptSymmDiffFinset (v i) (v (cycleNext i)),
        μ a * (dimDrop C (v (cycleNext i)) a : ℝ)) =
      ∑ a : X, μ a * ∑ i : Fin l,
        (if v i a ≠ v (cycleNext i) a then
          (dimDrop C (v (cycleNext i)) a : ℝ) else 0) := by
    have hfilter : ∀ i : Fin l,
        (∑ a ∈ conceptSymmDiffFinset (v i) (v (cycleNext i)),
          μ a * (dimDrop C (v (cycleNext i)) a : ℝ)) =
        ∑ a : X, μ a * (if v i a ≠ v (cycleNext i) a then
          (dimDrop C (v (cycleNext i)) a : ℝ) else 0) := fun i ↦ by
      rw [conceptSymmDiffFinset_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    simp_rw [hfilter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ by rw [← Finset.mul_sum]
  have hRHS_eq :
      (∑ i : Fin l, (1 / 2 : ℝ) *
        ∑ a ∈ conceptSymmDiffFinset (v i) (v (cycleNext i)), μ a) =
      ∑ a : X, μ a * ((1 / 2 : ℝ) *
        ∑ i : Fin l, (if v i a ≠ v (cycleNext i) a then (1 : ℝ) else 0)) := by
    have hfilter : ∀ i : Fin l,
        (∑ a ∈ conceptSymmDiffFinset (v i) (v (cycleNext i)), μ a) =
        ∑ a : X, μ a * (if v i a ≠ v (cycleNext i) a then (1 : ℝ) else 0) := fun i ↦ by
      rw [conceptSymmDiffFinset_def, Finset.sum_filter]
      exact Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
    simp_rw [hfilter]; rw [← Finset.mul_sum, Finset.sum_comm]
    simp_rw [← Finset.mul_sum]; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ by ring
  have hge :
      (∑ a : X, μ a * ((1 / 2 : ℝ) *
        ∑ i : Fin l, (if v i a ≠ v (cycleNext i) a then (1 : ℝ) else 0))) ≤
      ∑ a : X, μ a * ∑ i : Fin l,
        (if v i a ≠ v (cycleNext i) a then
          (dimDrop C (v (cycleNext i)) a : ℝ) else 0) :=
    Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
      (half_sum_le_sum_dimDrop_cycle C v hvC a) (hμ_nonneg a)
  rw [hLHS_eq, hRHS_eq] at hsum_strict
  exact not_le_of_gt hsum_strict hge

/-- **Theorem 2.7 (`\label{nocycles}`, `WeightedDigraph` form)**: the `WeightedDigraph`
`thicketQueryGraph C μ` has no deficient $l$-cycles for any $l \ge 2$. -/
theorem not_isDeficientGraphCycle_thicketQueryGraph {X : Type*} [Fintype X]
    (C : Set (X → Bool)) (μ : X → ℝ) (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x)
    (l : ℕ) (v : Fin l → C) :
    ¬ IsDeficientGraphCycle (thicketQueryGraph C μ) l v := by
  rintro ⟨hl, hv_inj, _, hle, ⟨i_strict, hlt⟩⟩
  let u : Fin l → (X → Bool) := fun i ↦ (v i).1
  have hu_inj : Function.Injective u := fun a b hab ↦ hv_inj (Subtype.ext hab)
  have hcycle : IsDeficientCycle C (thicketWeight C μ) l u := by
    refine ⟨hl, hu_inj, fun i ↦ (v i).2, fun i ↦ ?_, ⟨i_strict, ?_⟩⟩
    · simpa [u] using hle i
    · simpa [u] using hlt
  exact not_isDeficientCycle_thicketWeight C μ hμ_nonneg hμ_pos l u hcycle

private lemma exists_simple_cycle_of_endofun {α : Type*} [Finite α] (f : α → α)
    (hne_self : ∀ x : α, f x ≠ x) (x₀ : α) :
    ∃ (l : ℕ) (_ : 1 < l) (v : Fin l → α),
      Function.Injective v ∧ ∀ i : Fin l, v (cycleNext i) = f (v i) := by
  classical
  cases nonempty_fintype α
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ m : ℕ, f^[m + d] x₀ = f^[m] x₀ := by
    obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun k : Fin (Fintype.card α + 1) ↦ f^[k.1] x₀) (by simp)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨j.1 - i.1, by omega, i.1, by rw [Nat.add_sub_of_le hlt.le, heq]⟩
    · exact ⟨i.1 - j.1, by omega, j.1, by rw [Nat.add_sub_of_le hgt.le, heq]⟩
  let l : ℕ := Nat.find hex
  obtain ⟨_, m, hm⟩ : 0 < l ∧ ∃ m : ℕ, f^[m + l] x₀ = f^[m] x₀ := Nat.find_spec hex
  have hl_gt_one : 1 < l := by
    by_contra! hle1
    have hl1 : l = 1 := by omega
    rw [hl1, Nat.add_comm, Function.iterate_add_apply, Function.iterate_one] at hm
    exact hne_self (f^[m] x₀) hm
  let v : Fin l → α := fun i ↦ f^[m + i.1] x₀
  have hv_inj : Function.Injective v := fun a b hab ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact Nat.find_min hex (m := b.1 - a.1) (by omega)
        ⟨by omega, m + a.1, by rw [show m + a.1 + (b.1 - a.1) = m + b.1 by omega]; exact hab.symm⟩
    · exact Nat.find_min hex (m := a.1 - b.1) (by omega)
        ⟨by omega, m + b.1, by rw [show m + b.1 + (a.1 - b.1) = m + a.1 by omega]; exact hab⟩
  have hv_step : ∀ i : Fin l, v (cycleNext i) = f (v i) := fun i ↦ by
    dsimp only [v, cycleNext]
    by_cases hi1 : i.1 + 1 < l
    · rw [Nat.mod_eq_of_lt hi1, show m + (i.1 + 1) = (m + i.1) + 1 by omega,
        Function.iterate_succ_apply']
    · rw [show i.1 + 1 = l by omega, Nat.mod_self, Nat.add_zero, ← hm,
        show m + l = (m + i.1) + 1 by omega, Function.iterate_succ_apply']
  exact ⟨l, hl_gt_one, v, hv_inj, hv_step⟩

/-- **Theorem 2.9**: Every nonempty concept class $\mathcal{C}$ on a finite
domain $X$ has at least one element $A \in \mathcal{C}$ with query rank at least $1 / 2$. -/
theorem exists_half_le_queryRank {X : Type*} [Fintype X] {C : Set (X → Bool)}
    (hne : C.Nonempty) {μ : X → ℝ} (hμ_nonneg : ∀ x : X, 0 ≤ μ x)
    (hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x) :
    ∃ A ∈ C, ((1 / 2 : ℝ) : WithTop ℝ) ≤ queryRank C μ A := by
  classical
  by_contra! hlt
  have hex : ∀ x : C, ∃ y : C, y ≠ x ∧ thicketWeight C μ x.1 y.1 < 1 / 2 := fun ⟨A, hA⟩ ↦ by
    have hnot : ¬ ((1 / 2 : ℝ) : WithTop ℝ) ≤ queryRank C μ A := not_le_of_gt (hlt A hA)
    rw [le_queryRank_iff] at hnot; push Not at hnot
    obtain ⟨B, hB, hAB, hwt⟩ := hnot
    exact ⟨⟨B, hB⟩, fun heq ↦ hAB (congrArg Subtype.val heq).symm, hwt⟩
  choose f hf_ne hf_wt using hex
  obtain ⟨A₀, hA₀⟩ := hne
  obtain ⟨l, hl, vC, hv_inj, hv_step⟩ := exists_simple_cycle_of_endofun f hf_ne ⟨A₀, hA₀⟩
  let v : Fin l → (X → Bool) := fun i ↦ (vC i).1
  have hv_inj' : Function.Injective v := fun a b hab ↦ hv_inj (Subtype.ext hab)
  have hcycle : IsDeficientCycle C (thicketWeight C μ) l v := by
    refine ⟨hl, hv_inj', fun i ↦ (vC i).2, fun i ↦ ?_, ⟨⟨0, by omega⟩, ?_⟩⟩
    · have hstep : v (cycleNext i) = (f (vC i)).1 := congrArg Subtype.val (hv_step i)
      change thicketWeight C μ (v i) (v (cycleNext i)) ≤ 1 / 2
      rw [hstep]; exact (hf_wt (vC i)).le
    · let i0 : Fin l := ⟨0, by omega⟩
      have hstep : v (cycleNext i0) = (f (vC i0)).1 := congrArg Subtype.val (hv_step i0)
      change thicketWeight C μ (v i0) (v (cycleNext i0)) < 1 / 2
      rw [hstep]; exact hf_wt (vC i0)
  exact not_isDeficientCycle_thicketWeight C μ hμ_nonneg hμ_pos l v hcycle

/-! ### Non-Vacuity Witnesses on `Fin 3` and `Fin 4` -/

/-- Non-vacuity witness on `Fin 3`: the full binary concept class on `Fin 3` with uniform
probability measure $\mu(x) = 1 / 3$ satisfies `1 ≤ littlestoneDim C`, all positivity hypotheses of
Lemma 2.5 and Theorem 2.9, and admits a concept with query rank at least $1 / 2$. -/
theorem exists_fin3_nontrivial_queryRank_witness :
    ∃ (C : Set (Fin 3 → Bool)) (μ : Fin 3 → ℝ),
      C.Nonempty ∧ 1 ≤ littlestoneDim C ∧
      (∀ x : Fin 3, 0 ≤ μ x) ∧ (∑ x : Fin 3, μ x = 1) ∧
      (∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x) ∧
      (∃ A ∈ C, ((1 / 2 : ℝ) : WithTop ℝ) ≤ queryRank C μ A) := by
  let C : Set (Fin 3 → Bool) := Set.univ
  let μ : Fin 3 → ℝ := fun _ ↦ (1 / 3 : ℝ)
  have hC_ne : C.Nonempty := Set.univ_nonempty
  have hdim : 1 ≤ littlestoneDim C := by
    rw [le_littlestoneDim_iff hC_ne (bddAbove_hasLittlestoneDimGe_of_finite C.toFinite),
      hasLittlestoneDimGe_succ_iff]
    exact ⟨0, hasLittlestoneDimGe_zero_iff.mpr ⟨fun _ ↦ false, trivial, rfl⟩,
      hasLittlestoneDimGe_zero_iff.mpr ⟨fun _ ↦ true, trivial, rfl⟩⟩
  have hμ_nonneg : ∀ x : Fin 3, 0 ≤ μ x := fun _ ↦ by norm_num [μ]
  have hμ_pos : ∀ A ∈ C, ∀ B ∈ C, A ≠ B → 0 < ∑ x ∈ conceptSymmDiffFinset A B, μ x := by
    intro A _ B _ hAB
    obtain ⟨x₀, hx₀⟩ := conceptSymmDiffFinset_nonempty_iff.mpr hAB
    exact lt_of_lt_of_le (by norm_num [μ] : (0 : ℝ) < μ x₀)
      (Finset.single_le_sum (fun x _ ↦ hμ_nonneg x) hx₀)
  exact ⟨C, μ, hC_ne, hdim, hμ_nonneg, by simp [μ], hμ_pos,
    exists_half_le_queryRank hC_ne hμ_nonneg hμ_pos⟩

private def gtOneA : Fin 4 → Bool := ![false, false, false, false]
private def gtOneB1 : Fin 4 → Bool := ![true, true, false, false]
private def gtOneB2 : Fin 4 → Bool := ![true, false, true, false]
private def gtOneB3 : Fin 4 → Bool := ![false, false, false, true]

private def gtOneClass : Set (Fin 4 → Bool) := {gtOneA, gtOneB1, gtOneB2, gtOneB3}
private noncomputable def gtOneMu : Fin 4 → ℝ := ![1 / 10, 3 / 10, 3 / 10, 3 / 10]

private lemma littlestoneDim_gtOneClass : littlestoneDim gtOneClass = 2 := by
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite gtOneClass.toFinite
  have hne : gtOneClass.Nonempty := ⟨gtOneA, by simp [gtOneClass]⟩
  have hge2 : 2 ≤ littlestoneDim gtOneClass := by
    rw [le_littlestoneDim_iff hne hbdd, hasLittlestoneDimGe_succ_iff]
    refine ⟨0, hasLittlestoneDimGe_succ_iff.mpr ⟨3, ?_, ?_⟩,
      hasLittlestoneDimGe_succ_iff.mpr ⟨1, ?_, ?_⟩⟩
    · exact hasLittlestoneDimGe_zero_iff.mpr ⟨gtOneA, ⟨by simp [gtOneClass], rfl⟩, rfl⟩
    · exact hasLittlestoneDimGe_zero_iff.mpr ⟨gtOneB3, ⟨by simp [gtOneClass], rfl⟩, rfl⟩
    · exact hasLittlestoneDimGe_zero_iff.mpr ⟨gtOneB2, ⟨by simp [gtOneClass], rfl⟩, rfl⟩
    · exact hasLittlestoneDimGe_zero_iff.mpr ⟨gtOneB1, ⟨by simp [gtOneClass], rfl⟩, rfl⟩
  have hnot3 : ¬ HasLittlestoneDimGe gtOneClass 3 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T, hT⟩
    have hpow := two_pow_le_ncard_of_shatteredBy hT gtOneClass.toFinite
    have hcard : gtOneClass.ncard ≤ 4 := (Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
      ((Set.ncard_insert_le _ _).trans (Nat.add_le_add_right
        ((Set.ncard_insert_le _ _).trans (by simp)) 1)) 1)
    omega
  exact le_antisymm ((littlestoneDim_le_iff hbdd).mpr hnot3) hge2

private lemma littlestoneDim_gtOne_singleton {B : Fin 4 → Bool} (i : Fin 4)
    (hsub : restrictPoint gtOneClass i (B i) = {B}) :
    dimDrop gtOneClass B i = 2 := by
  have hnot1 : ¬ HasLittlestoneDimGe ({B} : Set (Fin 4 → Bool)) 1 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T, hT⟩
    have hcard := two_pow_le_ncard_of_shatteredBy hT (Set.finite_singleton B)
    norm_num at hcard
  have hdim0 : littlestoneDim (restrictPoint gtOneClass i (B i)) = 0 := by
    rw [hsub]
    exact Nat.eq_zero_of_le_zero ((littlestoneDim_le_iff
      (bddAbove_hasLittlestoneDimGe_of_finite (Set.finite_singleton B))).mpr hnot1)
  rw [dimDrop_def, littlestoneDim_gtOneClass, hdim0]

private lemma dimDrop_gtOne_zero (B : Fin 4 → Bool) (hB : B = gtOneB1 ∨ B = gtOneB2) :
    dimDrop gtOneClass B 0 = 1 := by
  have hB0 : B 0 = true := by rcases hB with rfl | rfl <;> rfl
  have hsub : restrictPoint gtOneClass 0 (B 0) = {gtOneB1, gtOneB2} := by
    rw [hB0]; ext g
    simp only [mem_restrictPoint_iff, gtOneClass, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨?_, fun hg ↦ by rcases hg with rfl | rfl <;> simp [gtOneB1, gtOneB2]⟩
    rintro ⟨rfl | rfl | rfl | rfl, hg0⟩ <;> first | exact Or.inl rfl | exact Or.inr rfl |
      (revert hg0; decide)
  have hbdd := bddAbove_hasLittlestoneDimGe_of_finite ({gtOneB1, gtOneB2} : Set _).toFinite
  have hge1 : 1 ≤ littlestoneDim ({gtOneB1, gtOneB2} : Set (Fin 4 → Bool)) := by
    rw [le_littlestoneDim_iff ⟨gtOneB1, Or.inl rfl⟩ hbdd, hasLittlestoneDimGe_succ_iff]
    exact ⟨1, hasLittlestoneDimGe_zero_iff.mpr ⟨gtOneB2, Or.inr rfl, rfl⟩,
      hasLittlestoneDimGe_zero_iff.mpr ⟨gtOneB1, Or.inl rfl, rfl⟩⟩
  have hnot2 : ¬ HasLittlestoneDimGe ({gtOneB1, gtOneB2} : Set (Fin 4 → Bool)) 2 := by
    rw [hasLittlestoneDimGe_def]; rintro ⟨T, hT⟩
    have hpow := two_pow_le_ncard_of_shatteredBy hT ({gtOneB1, gtOneB2} : Set _).toFinite
    have hcard : ({gtOneB1, gtOneB2} : Set (Fin 4 → Bool)).ncard ≤ 2 :=
      (Set.ncard_insert_le _ _).trans (by simp)
    omega
  have hdim1 : littlestoneDim (restrictPoint gtOneClass 0 (B 0)) = 1 := by
    rw [hsub]; exact le_antisymm ((littlestoneDim_le_iff hbdd).mpr hnot2) hge1
  rw [dimDrop_def, littlestoneDim_gtOneClass, hdim1]

/-- Non-clamping witness on `Fin 4`: there exist a $4$-concept class $\mathcal{C}$ with
$\mathrm{Ldim}(\mathcal{C}) = 2$, a strictly positive probability measure $\mu$ on `Fin 4`, and a
concept $A \in \mathcal{C}$ whose query rank in the loopless thicket graph exceeds $1$
(`((7 / 4 : ℝ) : WithTop ℝ) ≤ queryRank C μ A`, so `(1 : WithTop ℝ) < queryRank C μ A`). -/
theorem exists_queryRank_gt_one :
    ∃ (C : Set (Fin 4 → Bool)) (μ : Fin 4 → ℝ) (A : Fin 4 → Bool),
      A ∈ C ∧ (∀ x : Fin 4, 0 < μ x) ∧ (∑ x : Fin 4, μ x = 1) ∧
      ((1 : ℝ) : WithTop ℝ) < queryRank C μ A := by
  have hdrop1 : dimDrop gtOneClass gtOneB1 1 = 2 := by
    refine littlestoneDim_gtOne_singleton 1 ?_
    ext g; simp only [mem_restrictPoint_iff, gtOneClass, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hg ↦ by subst hg; exact ⟨Or.inr (Or.inl rfl), rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl, hg1⟩ <;> first | rfl | (revert hg1; decide)
  have hdrop2 : dimDrop gtOneClass gtOneB2 2 = 2 := by
    refine littlestoneDim_gtOne_singleton 2 ?_
    ext g; simp only [mem_restrictPoint_iff, gtOneClass, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hg ↦ by subst hg; exact ⟨Or.inr (Or.inr (Or.inl rfl)), rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl, hg2⟩ <;> first | rfl | (revert hg2; decide)
  have hdrop3 : dimDrop gtOneClass gtOneB3 3 = 2 := by
    refine littlestoneDim_gtOne_singleton 3 ?_
    ext g; simp only [mem_restrictPoint_iff, gtOneClass, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    refine ⟨?_, fun hg ↦ by subst hg; exact ⟨Or.inr (Or.inr (Or.inr rfl)), rfl⟩⟩
    rintro ⟨rfl | rfl | rfl | rfl, hg3⟩ <;> first | rfl | (revert hg3; decide)
  have hge : ((7 / 4 : ℝ) : WithTop ℝ) ≤ queryRank gtOneClass gtOneMu gtOneA := by
    rw [le_queryRank_iff]
    rintro B (rfl | rfl | rfl | rfl) hne
    · exact absurd rfl hne
    · have hsymm : conceptSymmDiffFinset gtOneA gtOneB1 = {0, 1} := by decide
      rw [thicketWeight_def, hsymm, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        dimDrop_gtOne_zero gtOneB1 (Or.inl rfl), hdrop1]
      norm_num [gtOneMu]
    · have hsymm : conceptSymmDiffFinset gtOneA gtOneB2 = {0, 2} := by decide
      rw [thicketWeight_def, hsymm, Finset.sum_pair (by decide), Finset.sum_pair (by decide),
        dimDrop_gtOne_zero gtOneB2 (Or.inr rfl), hdrop2]
      norm_num [gtOneMu]
    · have hsymm : conceptSymmDiffFinset gtOneA gtOneB3 = {3} := by decide
      rw [thicketWeight_def, hsymm, Finset.sum_singleton, Finset.sum_singleton, hdrop3]
      norm_num [gtOneMu]
  refine ⟨gtOneClass, gtOneMu, gtOneA, by simp [gtOneClass],
    fun x ↦ by fin_cases x <;> norm_num [gtOneMu],
    by simp [Fin.sum_univ_four, gtOneMu]; norm_num, ?_⟩
  exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by norm_num)) hge

end Papers.arxiv_2310_04812
