module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Ghodousian, Romina Omidi, "An exact
   algorithm for linear optimization problem subject to max-product fuzzy relational
   inequalities with fuzzy constraints", arXiv:2309.05624, https://arxiv.org/abs/2309.05624v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Crisp Max-Product Fuzzy Relational Inequalities and First Simplification

This module formalizes Section 2 of Ghodousian and Omidi (`arXiv:2309.05624v1`), establishing the
box structure of the feasible region of crisp max-product fuzzy relational inequalities
$A \varphi x \le b$ over $[0, 1]^J$, the closed-form optimal solution of linear minimization over
that feasible region, and the first matrix simplification rule preserving feasibility.

## Main declarations

- `Papers.arxiv_2309_05624.IsFuzzyMatrix`, `Papers.arxiv_2309_05624.IsFuzzyVec`: unit-interval
  entry predicates $0 \le a_{ij} \le 1$ and $0 \le b_i \le 1$.
- `Papers.arxiv_2309_05624.maxProdRow`: row-wise max-product composition
  $a_i \varphi x = \max_{j \in J} (a_{ij} x_j)$.
- `Papers.arxiv_2309_05624.crispFeasibleSet`: crisp feasible region
  $S(A, b) = \{x \in [0, 1]^J : \forall i,\; a_i \varphi x \le b_i\}$.
- `Papers.arxiv_2309_05624.dominatingRows`, `Papers.arxiv_2309_05624.maxSol`: index set
  $I(j) = \{i \in I : a_{ij} > b_i\}$ and maximum solution vector $\bar{x}$.
- `Papers.arxiv_2309_05624.crispFeasibleSet_eq_Icc`: box characterization
  $S(A, b) = [0, \bar{x}]$.
- `Papers.arxiv_2309_05624.crispOptSol`, `Papers.arxiv_2309_05624.crispOptSol_isMinOn`:
  closed-form optimal solution $x^*$ of crisp linear minimization $\min_{x \in S(A, b)} c^\top x$.
- `Papers.arxiv_2309_05624.firstSimplifiedMatrix`,
  `Papers.arxiv_2309_05624.crispFeasibleSet_firstSimplifiedMatrix`: first simplification rule
  resetting dominated entries $a_{i j_0}$ to $0$ without altering $S(A, b)$.

## Source correspondence

- Standing problem (2) (`paper.tex:78-82, 111`):
  `IsFuzzyMatrix`, `IsFuzzyVec`, `maxProdRow`, `crispFeasibleSet`.
- Definition 1(a,b) (`paper.tex:115`): `dominatingRows`, `maxSol`.
- Theorem 1(a,b) and Equation (3) (`paper.tex:119-123`): `crispFeasibleSet_eq_Icc`, `crispOptSol`,
  `crispOptSol_isMinOn`.
- Theorem 2 (`paper.tex:130-134`): `resetCrispEntry`, `crispFeasibleSet_resetCrispEntry`,
  `firstSimplifiedMatrix`, `crispFeasibleSet_firstSimplifiedMatrix`.

## Formalization Notes

- In Definition 1(a) (`paper.tex:115`), $I(j) = \{i \in I : a_{ij} > b_j\}$ writes $b_j$ instead
  of $b_i$ (the vector $b$ is indexed by $I$, where $|I| \ne |J|$ in general, and Theorem 2 writes
  $a_{k j_0} > b_k$); also when $I(j) = \emptyset$, the unit-interval minimum $\bar{x}_j$ equals
  $1$ so that $S(A, b) = [0, \bar{x}]$ holds.
- In Theorem 1(b), Equation (3) (`paper.tex:122`), the threshold $c_j < b$ vs $c_j \ge b$ writes
  $b$ instead of $0$; minimizing $c^\top x$ over $[0, \bar{x}]$ assigns $x_j^* = \bar{x}_j$ for
  $c_j < 0$ and $x_j^* = 0$ for $c_j \ge 0$. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_05624

section CrispFoundations

variable {I J : Type*}

/-- A matrix $A \in \mathbb{R}^{I \times J}$ is a fuzzy matrix if all entries lie in $[0, 1]$. -/
def IsFuzzyMatrix (A : Matrix I J ℝ) : Prop :=
  ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1

@[simp]
lemma isFuzzyMatrix_iff {A : Matrix I J ℝ} :
    IsFuzzyMatrix A ↔ ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma isFuzzyMatrix_def (A : Matrix I J ℝ) :
    IsFuzzyMatrix A = ∀ i j, 0 ≤ A i j ∧ A i j ≤ 1 :=
  propext isFuzzyMatrix_iff

lemma IsFuzzyMatrix.nonneg {A : Matrix I J ℝ} (hA : IsFuzzyMatrix A) (i : I) (j : J) :
    0 ≤ A i j := (hA i j).1

lemma IsFuzzyMatrix.le_one {A : Matrix I J ℝ} (hA : IsFuzzyMatrix A) (i : I) (j : J) :
    A i j ≤ 1 := (hA i j).2

/-- A vector $b \in \mathbb{R}^I$ is a fuzzy vector if all components lie in $[0, 1]$. -/
def IsFuzzyVec (b : I → ℝ) : Prop :=
  ∀ i, 0 ≤ b i ∧ b i ≤ 1

@[simp]
lemma isFuzzyVec_iff {b : I → ℝ} :
    IsFuzzyVec b ↔ ∀ i, 0 ≤ b i ∧ b i ≤ 1 :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma isFuzzyVec_def (b : I → ℝ) :
    IsFuzzyVec b = ∀ i, 0 ≤ b i ∧ b i ≤ 1 :=
  propext isFuzzyVec_iff

lemma IsFuzzyVec.nonneg {b : I → ℝ} (hb : IsFuzzyVec b) (i : I) :
    0 ≤ b i := (hb i).1

lemma IsFuzzyVec.le_one {b : I → ℝ} (hb : IsFuzzyVec b) (i : I) :
    b i ≤ 1 := (hb i).2

private lemma mem_unitCube_iff {x : J → ℝ} :
    x ∈ Set.Icc (0 : J → ℝ) 1 ↔ ∀ j, 0 ≤ x j ∧ x j ≤ 1 := by
  simp only [Set.mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply, ← forall_and]

/-- Row-wise max-product composition $a_i \varphi x = \max_{j \in J} (a_{ij} x_j)$. -/
def maxProdRow [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (x : J → ℝ) (i : I) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j * x j)

lemma maxProdRow_def [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (x : J → ℝ) (i : I) :
    maxProdRow A x i = Finset.univ.sup' Finset.univ_nonempty (fun j ↦ A i j * x j) :=
  le_antisymm le_rfl le_rfl

@[simp]
lemma maxProdRow_le_iff [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {x : J → ℝ} {i : I} {r : ℝ} :
    maxProdRow A x i ≤ r ↔ ∀ j, A i j * x j ≤ r := by
  simp [maxProdRow]

@[simp]
lemma lt_maxProdRow_iff [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {x : J → ℝ} {i : I} {r : ℝ} :
    r < maxProdRow A x i ↔ ∃ j, r < A i j * x j := by
  simp [maxProdRow]

lemma entry_mul_le_maxProdRow [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (x : J → ℝ)
    (i : I) (j : J) : A i j * x j ≤ maxProdRow A x i :=
  Finset.le_sup' (fun k ↦ A i k * x k) (Finset.mem_univ j)

lemma maxProdRow_nonneg [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {x : J → ℝ}
    (hA : IsFuzzyMatrix A) (hx : 0 ≤ x) (i : I) : 0 ≤ maxProdRow A x i := by
  obtain ⟨j⟩ := ‹Nonempty J›
  exact le_trans (mul_nonneg (hA.nonneg i j) (hx j)) (entry_mul_le_maxProdRow A x i j)

@[simp]
lemma maxProdRow_zero [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (i : I) :
    maxProdRow A 0 i = 0 := by
  apply le_antisymm
  · rw [maxProdRow_le_iff]
    intro j
    simp
  · obtain ⟨j⟩ := ‹Nonempty J›
    have h := entry_mul_le_maxProdRow A 0 i j
    simpa using h

lemma maxProdRow_mono_right [Fintype J] [Nonempty J] {A : Matrix I J ℝ} (hA : ∀ i j, 0 ≤ A i j)
    {x y : J → ℝ} (hxy : x ≤ y) (i : I) :
    maxProdRow A x i ≤ maxProdRow A y i := by
  rw [maxProdRow_le_iff]
  intro j
  exact le_trans (mul_le_mul_of_nonneg_left (hxy j) (hA i j)) (entry_mul_le_maxProdRow A y i j)

/-- Crisp feasible region $S(A, b) = \{x \in [0, 1]^J : \forall i \in I,\; a_i \varphi x \le b_i\}$.
-/
def crispFeasibleSet [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (b : I → ℝ) : Set (J → ℝ) :=
  {x ∈ Set.Icc (0 : J → ℝ) 1 | ∀ i, maxProdRow A x i ≤ b i}

@[simp]
lemma mem_crispFeasibleSet_iff [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {b : I → ℝ}
    {x : J → ℝ} :
    x ∈ crispFeasibleSet A b ↔ x ∈ Set.Icc (0 : J → ℝ) 1 ∧ ∀ i, maxProdRow A x i ≤ b i :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma crispFeasibleSet_def [Fintype J] [Nonempty J] (A : Matrix I J ℝ) (b : I → ℝ) :
    crispFeasibleSet A b = {x ∈ Set.Icc (0 : J → ℝ) 1 | ∀ i, maxProdRow A x i ≤ b i} :=
  Set.ext fun _ ↦ mem_crispFeasibleSet_iff

lemma zero_mem_crispFeasibleSet [Fintype J] [Nonempty J] {A : Matrix I J ℝ} {b : I → ℝ}
    (hb : IsFuzzyVec b) : (0 : J → ℝ) ∈ crispFeasibleSet A b := by
  refine ⟨⟨le_rfl, fun _ ↦ zero_le_one⟩, fun i ↦ ?_⟩
  rw [maxProdRow_zero]
  exact hb.nonneg i

/-- For column $j \in J$, the set of row indices $I(j) = \{i \in I : a_{ij} > b_i\}$ whose crisp
inequality nontrivially restricts $x_j$ on $[0, 1]$. -/
def dominatingRows (A : Matrix I J ℝ) (b : I → ℝ) (j : J) : Set I :=
  {i : I | b i < A i j}

@[simp]
lemma mem_dominatingRows_iff {A : Matrix I J ℝ} {b : I → ℝ} {j : J} {i : I} :
    i ∈ dominatingRows A b j ↔ b i < A i j :=
  ⟨fun h ↦ h, fun h ↦ h⟩

lemma dominatingRows_def (A : Matrix I J ℝ) (b : I → ℝ) (j : J) :
    dominatingRows A b j = {i : I | b i < A i j} :=
  Set.ext fun _ ↦ mem_dominatingRows_iff

/-- Componentwise upper-bound vector $\bar{x} \in [0, 1]^J$ given by
$\bar{x}_j = \min_{i \in I(j)} (b_i / a_{ij})$, taking the unit-interval top value $1$ when
$I(j) = \emptyset$. -/
noncomputable def maxSol [Fintype I] (A : Matrix I J ℝ) (b : I → ℝ) (j : J) : ℝ :=
  by
    classical
    exact Finset.univ.fold min 1 (fun i ↦ if b i < A i j then b i / A i j else 1)

private lemma fold_min_le_init {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    s.fold min init f ≤ init := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s _ ih =>
    rw [Finset.fold_insert_idem]
    exact min_le_of_right_le ih

private lemma le_fold_min_iff {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) (r : ℝ) :
    r ≤ s.fold min init f ↔ r ≤ init ∧ ∀ a ∈ s, r ≤ f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s _ ih =>
    rw [Finset.fold_insert_idem, le_min_iff, ih]
    constructor
    · rintro ⟨hrx, hinit, hs⟩
      refine ⟨hinit, fun a ha ↦ ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | hmem
      · exact hrx
      · exact hs a hmem
    · rintro ⟨hinit, hall⟩
      exact ⟨hall x (Finset.mem_insert_self x s), hinit,
        fun a ha ↦ hall a (Finset.mem_insert_of_mem ha)⟩

private lemma fold_min_mem_or_eq_init {α : Type*} (s : Finset α) (init : ℝ) (f : α → ℝ) :
    s.fold min init f = init ∨ ∃ a ∈ s, s.fold min init f = f a := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Or.inl rfl
  | insert x s _ ih =>
    rw [Finset.fold_insert_idem]
    rcases le_total (f x) (s.fold min init f) with hle | hle
    · right
      exact ⟨x, Finset.mem_insert_self x s, min_eq_left hle⟩
    · rw [min_eq_right hle]
      rcases ih with hinit | ⟨a, ha, heq⟩
      · exact Or.inl hinit
      · exact Or.inr ⟨a, Finset.mem_insert_of_mem ha, heq⟩

lemma maxSol_le_one [Fintype I] (A : Matrix I J ℝ) (b : I → ℝ) (j : J) :
    maxSol A b j ≤ 1 := by
  classical
  simpa [maxSol] using fold_min_le_init Finset.univ 1
    (fun i ↦ if b i < A i j then b i / A i j else 1)

lemma le_maxSol_iff [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {j : J} {r : ℝ} :
    r ≤ maxSol A b j ↔ r ≤ 1 ∧ ∀ i ∈ dominatingRows A b j, r ≤ b i / A i j := by
  classical
  simp only [maxSol]
  rw [le_fold_min_iff]
  constructor
  · rintro ⟨hr1, hall⟩
    refine ⟨hr1, fun i hi ↦ ?_⟩
    have h := hall i (Finset.mem_univ i)
    have hi' : b i < A i j := hi
    split_ifs at h
    exact h
  · rintro ⟨hr1, hall⟩
    refine ⟨hr1, fun i _ ↦ ?_⟩
    split_ifs with hi
    · exact hall i hi
    · exact hr1

lemma maxSol_le_div_of_mem_dominatingRows [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {j : J}
    {i : I} (hi : i ∈ dominatingRows A b j) : maxSol A b j ≤ b i / A i j :=
  (le_maxSol_iff.mp le_rfl).2 i hi

lemma maxSol_nonneg [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} (hb : IsFuzzyVec b) (j : J) :
    0 ≤ maxSol A b j := by
  rw [le_maxSol_iff]
  refine ⟨zero_le_one, fun i hi ↦ ?_⟩
  have hbi : 0 ≤ b i := hb.nonneg i
  have hai : 0 < A i j := lt_of_le_of_lt hbi hi
  exact div_nonneg hbi (le_of_lt hai)

@[simp]
lemma maxSol_eq_one_of_dominatingRows_empty [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {j : J}
    (h : dominatingRows A b j = ∅) : maxSol A b j = 1 := by
  apply le_antisymm (maxSol_le_one A b j)
  rw [le_maxSol_iff]
  refine ⟨le_rfl, fun i hi ↦ ?_⟩
  rw [h] at hi
  exact False.elim hi

lemma exists_mem_dominatingRows_maxSol_eq_div [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {j : J}
    (hb : IsFuzzyVec b) (hne : (dominatingRows A b j).Nonempty) :
    ∃ i ∈ dominatingRows A b j, maxSol A b j = b i / A i j := by
  classical
  obtain ⟨i₀, hi₀⟩ := hne
  have hlt1 : maxSol A b j < 1 := by
    have hai₀ : 0 < A i₀ j := lt_of_le_of_lt (hb.nonneg i₀) hi₀
    have hdiv : b i₀ / A i₀ j < 1 := (div_lt_one hai₀).mpr hi₀
    exact lt_of_le_of_lt (maxSol_le_div_of_mem_dominatingRows hi₀) hdiv
  have hmem := fold_min_mem_or_eq_init (Finset.univ : Finset I) 1
    (fun i ↦ if b i < A i j then b i / A i j else 1)
  have hfold : Finset.univ.fold min 1 (fun i ↦ if b i < A i j then b i / A i j else 1) =
      maxSol A b j := by
    simp [maxSol]
  rw [hfold] at hmem
  rcases hmem with heq1 | ⟨i, _, hi⟩
  · linarith
  · split_ifs at hi with hdom
    · exact ⟨i, hdom, hi⟩
    · linarith

/-- When $I(j)$ is nonempty, $\bar{x}_j$ coincides with $\min_{i \in I(j)} (b_i / a_{ij})$. -/
lemma maxSol_eq_inf'_dominatingRows [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {j : J}
    (hb : IsFuzzyVec b) (s : Finset I) (hs : (s : Set I) = dominatingRows A b j)
    (hne : s.Nonempty) :
    maxSol A b j = s.inf' hne (fun i ↦ b i / A i j) := by
  apply le_antisymm
  · rw [Finset.le_inf'_iff]
    intro i his
    have hi_dom : i ∈ dominatingRows A b j := by
      rw [← hs]
      exact Finset.mem_coe.mpr his
    exact maxSol_le_div_of_mem_dominatingRows hi_dom
  · rw [le_maxSol_iff]
    refine ⟨?_, fun i hi ↦ ?_⟩
    · obtain ⟨i₀, hi₀⟩ := hne
      have hi₀_dom : i₀ ∈ dominatingRows A b j := by
        rw [← hs]
        exact Finset.mem_coe.mpr hi₀
      have hai₀ : 0 < A i₀ j := lt_of_le_of_lt (hb.nonneg i₀) hi₀_dom
      exact le_trans (Finset.inf'_le (fun k ↦ b k / A k j) hi₀)
        (le_of_lt ((div_lt_one hai₀).mpr hi₀_dom))
    · have his : i ∈ s := by
        rw [← Finset.mem_coe, hs]
        exact hi
      exact Finset.inf'_le (fun k ↦ b k / A k j) his

/-- The feasible set $S(A, b)$ of crisp max-product fuzzy relational inequalities
$A \varphi x \le b$ over $[0, 1]^J$ equals the order box $[0, \bar{x}]$. -/
theorem crispFeasibleSet_eq_Icc [Fintype I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b : I → ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) :
    crispFeasibleSet A b = Set.Icc (0 : J → ℝ) (maxSol A b) := by
  ext x
  rw [mem_crispFeasibleSet_iff, mem_unitCube_iff, Set.mem_Icc]
  simp only [Pi.le_def, Pi.zero_apply]
  constructor
  · rintro ⟨hx01, hfeas⟩
    refine ⟨fun j ↦ (hx01 j).1, fun j ↦ ?_⟩
    rw [le_maxSol_iff]
    refine ⟨(hx01 j).2, fun i hi ↦ ?_⟩
    have hai : 0 < A i j := lt_of_le_of_lt (hb.nonneg i) hi
    have hmul : A i j * x j ≤ b i := (maxProdRow_le_iff.mp (hfeas i)) j
    rwa [le_div_iff₀ hai, mul_comm]
  · rintro ⟨hx0, hxmax⟩
    refine ⟨fun j ↦ ⟨hx0 j, le_trans (hxmax j) (maxSol_le_one A b j)⟩, fun i ↦ ?_⟩
    rw [maxProdRow_le_iff]
    intro j
    by_cases hi : b i < A i j
    · have hai : 0 < A i j := lt_of_le_of_lt (hb.nonneg i) hi
      have hxj : x j ≤ b i / A i j :=
        le_trans (hxmax j) (maxSol_le_div_of_mem_dominatingRows hi)
      calc
        A i j * x j ≤ A i j * (b i / A i j) := mul_le_mul_of_nonneg_left hxj (le_of_lt hai)
        _ = b i := mul_div_cancel₀ (b i) (ne_of_gt hai)
    · push Not at hi
      have hxj1 : x j ≤ 1 := le_trans (hxmax j) (maxSol_le_one A b j)
      calc
        A i j * x j ≤ A i j * 1 := mul_le_mul_of_nonneg_left hxj1 (hA.nonneg i j)
        _ = A i j := mul_one _
        _ ≤ b i := hi

lemma maxSol_mem_crispFeasibleSet [Fintype I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b : I → ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) :
    maxSol A b ∈ crispFeasibleSet A b := by
  rw [crispFeasibleSet_eq_Icc hA hb]
  exact ⟨fun j ↦ maxSol_nonneg hb j, le_rfl⟩

/-- Closed-form optimal solution $x^*$ of the crisp linear optimization problem
$\min_{x \in S(A, b)} c^\top x$, setting $x^*_j = \bar{x}_j$ when $c_j < 0$ and $0$ when
$c_j \ge 0$. -/
noncomputable def crispOptSol [Fintype I] (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (j : J) :
    ℝ := by
  classical
  exact if c j < 0 then maxSol A b j else 0

@[simp]
lemma crispOptSol_of_neg [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {j : J}
    (hc : c j < 0) : crispOptSol A b c j = maxSol A b j := by
  classical
  simp [crispOptSol, hc]

@[simp]
lemma crispOptSol_of_nonneg [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {j : J}
    (hc : 0 ≤ c j) : crispOptSol A b c j = 0 := by
  classical
  simp [crispOptSol, not_lt.mpr hc]

lemma crispOptSol_nonneg [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} (hb : IsFuzzyVec b)
    (c : J → ℝ) (j : J) : 0 ≤ crispOptSol A b c j := by
  by_cases hc : c j < 0
  · rw [crispOptSol_of_neg hc]
    exact maxSol_nonneg hb j
  · rw [crispOptSol_of_nonneg (not_lt.mp hc)]

lemma crispOptSol_le_maxSol [Fintype I] {A : Matrix I J ℝ} {b : I → ℝ} (hb : IsFuzzyVec b)
    (c : J → ℝ) (j : J) : crispOptSol A b c j ≤ maxSol A b j := by
  by_cases hc : c j < 0
  · rw [crispOptSol_of_neg hc]
  · rw [crispOptSol_of_nonneg (not_lt.mp hc)]
    exact maxSol_nonneg hb j

lemma crispOptSol_mem_crispFeasibleSet [Fintype I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b : I → ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (c : J → ℝ) :
    crispOptSol A b c ∈ crispFeasibleSet A b := by
  rw [crispFeasibleSet_eq_Icc hA hb]
  exact ⟨crispOptSol_nonneg hb c, crispOptSol_le_maxSol hb c⟩

/-- The vector `crispOptSol A b c` is a global minimizer of the linear objective
$x \mapsto c^\top x$ over the crisp feasible region $S(A, b)$. -/
theorem crispOptSol_isMinOn [Fintype I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b : I → ℝ} (hA : IsFuzzyMatrix A) (hb : IsFuzzyVec b) (c : J → ℝ) :
    crispOptSol A b c ∈ crispFeasibleSet A b ∧
      IsMinOn (c ⬝ᵥ ·) (crispFeasibleSet A b) (crispOptSol A b c) := by
  refine ⟨crispOptSol_mem_crispFeasibleSet hA hb c, ?_⟩
  rw [isMinOn_iff]
  intro x hx
  rw [crispFeasibleSet_eq_Icc hA hb] at hx
  rcases hx with ⟨hx0, hxmax⟩
  simp only [dotProduct]
  apply Finset.sum_le_sum
  intro j _
  by_cases hc : c j < 0
  · rw [crispOptSol_of_neg hc]
    exact mul_le_mul_of_nonpos_left (hxmax j) (le_of_lt hc)
  · have hc0 : 0 ≤ c j := not_lt.mp hc
    rw [crispOptSol_of_nonneg hc0, mul_zero]
    exact mul_nonneg hc0 (hx0 j)

/-- Matrix obtained by resetting a single entry $(i_0, j_0)$ of $A$ to $0$. -/
noncomputable def resetCrispEntry (A : Matrix I J ℝ) (i₀ : I) (j₀ : J) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then 0 else A i j

@[simp]
lemma resetCrispEntry_self (A : Matrix I J ℝ) (i₀ : I) (j₀ : J) :
    resetCrispEntry A i₀ j₀ i₀ j₀ = 0 := by
  classical
  simp [resetCrispEntry]

lemma resetCrispEntry_of_ne (A : Matrix I J ℝ) {i i₀ : I} {j j₀ : J}
    (h : ¬ (i = i₀ ∧ j = j₀)) : resetCrispEntry A i₀ j₀ i j = A i j := by
  classical
  simp [resetCrispEntry, h]

lemma isFuzzyMatrix_resetCrispEntry {A : Matrix I J ℝ} (hA : IsFuzzyMatrix A) (i₀ : I) (j₀ : J) :
    IsFuzzyMatrix (resetCrispEntry A i₀ j₀) := by
  intro i j
  by_cases h : i = i₀ ∧ j = j₀
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [resetCrispEntry_of_ne A h]
    exact hA i j

/-- Resetting a single entry $a_{i_0 j_0}$ to $0$ when $a_{i_0 j_0} \ge b_{i_0}$ and some row $k$
satisfies $a_{k j_0} > b_k$ with $b_{i_0} / a_{i_0 j_0} > b_k / a_{k j_0}$ preserves the crisp
feasible set $S(A, b)$. -/
theorem crispFeasibleSet_resetCrispEntry [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b : I → ℝ} (hb : IsFuzzyVec b) {i₀ k : I} {j₀ : J}
    (hi₀ : b i₀ ≤ A i₀ j₀) (hk : b k < A k j₀)
    (hratio : b k / A k j₀ < b i₀ / A i₀ j₀) :
    crispFeasibleSet (resetCrispEntry A i₀ j₀) b = crispFeasibleSet A b := by
  have hak : 0 < A k j₀ := lt_of_le_of_lt (hb.nonneg k) hk
  have hbk_div_nonneg : 0 ≤ b k / A k j₀ := div_nonneg (hb.nonneg k) (le_of_lt hak)
  have hbi₀_div_pos : 0 < b i₀ / A i₀ j₀ := lt_of_le_of_lt hbk_div_nonneg hratio
  have hai₀_ne : A i₀ j₀ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hbi₀_div_pos
    exact lt_irrefl 0 hbi₀_div_pos
  have hai₀ : 0 < A i₀ j₀ := lt_of_le_of_ne (le_trans (hb.nonneg i₀) hi₀) (Ne.symm hai₀_ne)
  have hki₀ : k ≠ i₀ := by
    intro hkeq
    subst hkeq
    exact lt_irrefl _ hratio
  ext x
  simp only [mem_crispFeasibleSet_iff]
  constructor
  · rintro ⟨hx01, hfeas⟩
    refine ⟨hx01, fun i ↦ ?_⟩
    rw [maxProdRow_le_iff]
    intro j
    by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩
      have hkj₀ : A k j₀ * x j₀ ≤ b k := by
        have h := (maxProdRow_le_iff.mp (hfeas k)) j₀
        rwa [resetCrispEntry_of_ne A (fun hc ↦ hki₀ hc.1)] at h
      have hxj₀ : x j₀ ≤ b k / A k j₀ := by
        rwa [le_div_iff₀ hak, mul_comm]
      have hxj₀_lt : x j₀ < b i₀ / A i₀ j₀ := lt_of_le_of_lt hxj₀ hratio
      have hlt : A i₀ j₀ * x j₀ < b i₀ := by
        have := mul_lt_mul_of_pos_left hxj₀_lt hai₀
        rwa [mul_div_cancel₀ (b i₀) (ne_of_gt hai₀)] at this
      exact le_of_lt hlt
    · have h := (maxProdRow_le_iff.mp (hfeas i)) j
      rwa [resetCrispEntry_of_ne A hij] at h
  · rintro ⟨hx01, hfeas⟩
    refine ⟨hx01, fun i ↦ ?_⟩
    rw [maxProdRow_le_iff]
    intro j
    by_cases hij : i = i₀ ∧ j = j₀
    · obtain ⟨rfl, rfl⟩ : i₀ = i ∧ j₀ = j := ⟨hij.1.symm, hij.2.symm⟩
      rw [resetCrispEntry_self, zero_mul]
      exact hb.nonneg i₀
    · rw [resetCrispEntry_of_ne A hij]
      exact (maxProdRow_le_iff.mp (hfeas i)) j

/-- Matrix $A'$ obtained from $A$ by the first simplification rule: every entry $(i, j_0)$ for which
there exists $k \in I$ with $a_{i j_0} \ge b_i$, $a_{k j_0} > b_k$, and
$b_i / a_{i j_0} > b_k / a_{k j_0}$ is reset to $0$. -/
noncomputable def firstSimplifiedMatrix (A : Matrix I J ℝ) (b : I → ℝ) : Matrix I J ℝ := by
  classical
  exact Matrix.of fun i j₀ ↦
    if ∃ k : I, b i ≤ A i j₀ ∧ b k < A k j₀ ∧ b k / A k j₀ < b i / A i j₀ then 0 else A i j₀

lemma firstSimplifiedMatrix_apply_eq_zero {A : Matrix I J ℝ} {b : I → ℝ} {i : I} {j₀ : J}
    (h : ∃ k : I, b i ≤ A i j₀ ∧ b k < A k j₀ ∧ b k / A k j₀ < b i / A i j₀) :
    firstSimplifiedMatrix A b i j₀ = 0 := by
  classical
  unfold firstSimplifiedMatrix
  rw [Matrix.of_apply]
  split_ifs
  rfl

lemma firstSimplifiedMatrix_apply_eq_self {A : Matrix I J ℝ} {b : I → ℝ} {i : I} {j₀ : J}
    (h : ¬ ∃ k : I, b i ≤ A i j₀ ∧ b k < A k j₀ ∧ b k / A k j₀ < b i / A i j₀) :
    firstSimplifiedMatrix A b i j₀ = A i j₀ := by
  classical
  unfold firstSimplifiedMatrix
  rw [Matrix.of_apply]
  split_ifs
  rfl

lemma isFuzzyMatrix_firstSimplifiedMatrix {A : Matrix I J ℝ} (hA : IsFuzzyMatrix A) (b : I → ℝ) :
    IsFuzzyMatrix (firstSimplifiedMatrix A b) := by
  intro i j
  by_cases h : ∃ k : I, b i ≤ A i j ∧ b k < A k j ∧ b k / A k j < b i / A i j
  · rw [firstSimplifiedMatrix_apply_eq_zero h]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [firstSimplifiedMatrix_apply_eq_self h]
    exact hA i j

/-- First simplification theorem: simultaneous resetting of all ratio-dominated entries in $A$ to
$0$ preserves the crisp feasible region, $S(A', b) = S(A, b)$. -/
theorem crispFeasibleSet_firstSimplifiedMatrix [Finite I] [Fintype J] [Nonempty J]
    {A : Matrix I J ℝ} {b : I → ℝ} (hb : IsFuzzyVec b) :
    crispFeasibleSet (firstSimplifiedMatrix A b) b = crispFeasibleSet A b := by
  cases nonempty_fintype I
  ext x
  simp only [mem_crispFeasibleSet_iff]
  constructor
  · rintro ⟨hx01, hfeas⟩
    refine ⟨hx01, fun i ↦ ?_⟩
    rw [maxProdRow_le_iff]
    intro j₀
    by_cases hdom : ∃ k : I, b i ≤ A i j₀ ∧ b k < A k j₀ ∧ b k / A k j₀ < b i / A i j₀
    · rcases hdom with ⟨k, hbi, hbk, hratio⟩
      have hne_dom : (dominatingRows A b j₀).Nonempty := ⟨k, hbk⟩
      obtain ⟨kStar, hkStar_dom, hkStar_eq⟩ := exists_mem_dominatingRows_maxSol_eq_div hb hne_dom
      have hnot_reset_kStar :
          ¬ ∃ m : I, b kStar ≤ A kStar j₀ ∧ b m < A m j₀ ∧
            b m / A m j₀ < b kStar / A kStar j₀ := by
        rintro ⟨m, _, hm_dom, hm_lt⟩
        have hle : b kStar / A kStar j₀ ≤ b m / A m j₀ := by
          rw [← hkStar_eq]
          exact maxSol_le_div_of_mem_dominatingRows hm_dom
        exact not_lt_of_ge hle hm_lt
      have hkStar_entry : firstSimplifiedMatrix A b kStar j₀ = A kStar j₀ :=
        firstSimplifiedMatrix_apply_eq_self hnot_reset_kStar
      have hakStar : 0 < A kStar j₀ := lt_of_le_of_lt (hb.nonneg kStar) hkStar_dom
      have hprod_kStar : A kStar j₀ * x j₀ ≤ b kStar := by
        rw [← hkStar_entry]
        exact (maxProdRow_le_iff.mp (hfeas kStar)) j₀
      have hxj₀_le_kStar : x j₀ ≤ b kStar / A kStar j₀ := by
        rwa [le_div_iff₀ hakStar, mul_comm]
      have hkStar_le_k : b kStar / A kStar j₀ ≤ b k / A k j₀ := by
        rw [← hkStar_eq]
        exact maxSol_le_div_of_mem_dominatingRows hbk
      have hxj₀_lt : x j₀ < b i / A i j₀ :=
        lt_of_le_of_lt (le_trans hxj₀_le_kStar hkStar_le_k) hratio
      have hak : 0 < A k j₀ := lt_of_le_of_lt (hb.nonneg k) hbk
      have hbi_div_pos : 0 < b i / A i j₀ :=
        lt_of_le_of_lt (div_nonneg (hb.nonneg k) (le_of_lt hak)) hratio
      have hai_ne : A i j₀ ≠ 0 := by
        intro h0
        rw [h0, div_zero] at hbi_div_pos
        exact lt_irrefl 0 hbi_div_pos
      have hai : 0 < A i j₀ := lt_of_le_of_ne (le_trans (hb.nonneg i) hbi) (Ne.symm hai_ne)
      have hlt : A i j₀ * x j₀ < b i := by
        have := mul_lt_mul_of_pos_left hxj₀_lt hai
        rwa [mul_div_cancel₀ (b i) (ne_of_gt hai)] at this
      exact le_of_lt hlt
    · rw [← firstSimplifiedMatrix_apply_eq_self hdom]
      exact (maxProdRow_le_iff.mp (hfeas i)) j₀
  · rintro ⟨hx01, hfeas⟩
    refine ⟨hx01, fun i ↦ ?_⟩
    rw [maxProdRow_le_iff]
    intro j₀
    by_cases hdom : ∃ k : I, b i ≤ A i j₀ ∧ b k < A k j₀ ∧ b k / A k j₀ < b i / A i j₀
    · rw [firstSimplifiedMatrix_apply_eq_zero hdom, zero_mul]
      exact hb.nonneg i
    · rw [firstSimplifiedMatrix_apply_eq_self hdom]
      exact (maxProdRow_le_iff.mp (hfeas i)) j₀

end CrispFoundations

end Papers.arxiv_2309_05624
