module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The
   intuitionistic-like logic based on a poset", arXiv:2308.11350,
   https://arxiv.org/abs/2308.11350v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.Setoid.Basic
public import Papers.arxiv_2308_11350.DeductiveSystems

/-!
# Finite Poset Examples for Implication, Conjunction, and Deductive Systems

This module formalizes Examples 4.2 (Fig. 3), 5.3 (Fig. 4), and 5.11 from Ivan
Chajda and Helmut Länger, *"The intuitionistic-like logic based on a poset"*
(`arXiv:2308.11350v1`), verifying every entry of the $\to$ and $\odot$ operator tables, proving
that $D = \{\{d\}, \{e\}, \{1\}\}$ is a deductive system on `Fig4Poset`, computing the induced
relation $\Theta(D) \cap P^2$ (and exhibiting a non-singleton pair in unrestricted $\Theta(D)$),
and constructing two distinct nontrivial equivalence relations on $2^{\mathrm{Fig4Poset}} \setminus
\{\emptyset\}$ that jointly satisfy `HasSubstConj` and `HasSubstImp` with the same kernel, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2308_11350.Fig3Poset`: the 7-element non-lattice bounded poset of Fig. 3, with
  complete verification of all 49 entries of its $\to$ and $\odot$ tables.
- `Papers.arxiv_2308_11350.Fig4Poset`: the 7-element non-lattice bounded poset of Fig. 4, with
  complete verification of its $\to$ and $\odot$ tables, proof that $D = \{\{d\}, \{e\}, \{1\}\}$
  is a deductive system (`isDeductiveSystem_deductiveSet`), and computation of
  $\Theta(D) \cap P^2$ (`inducedRel_deductiveSet_singletonNE_iff`).
- `Papers.arxiv_2308_11350.Fig4Poset.fig4Setoid`,
  `Papers.arxiv_2308_11350.Fig4Poset.fig4SetoidAlt`: distinct nontrivial equivalence relations on
  `NonemptySubset Fig4Poset` jointly satisfying `HasSubstConj` and `HasSubstImp` with equal
  kernels, witnessing joint non-vacuity of Lemma 5.5, Corollary 5.6, and Theorem 5.8 and sharpness
  of the restriction $\Phi \cap P^2 = \Psi \cap P^2$ in Corollary 5.6.

## Source correspondence

- `main.tex` (Example 4.2, Fig. 3, lines 380–455): `Fig3Poset`,
  `Fig3Poset.imp_rows_zero_one`, `Fig3Poset.imp_row_a`, `Fig3Poset.imp_row_b`,
  `Fig3Poset.imp_row_c`, `Fig3Poset.imp_rows_d_e`, `Fig3Poset.imp_table`, `Fig3Poset.conj_table`.
- `main.tex` (Example 5.3, Fig. 4, lines 514–585):
  `Fig4Poset`, `Fig4Poset.imp_table`, `Fig4Poset.deductiveSet`, `Fig4Poset.relA`, `Fig4Poset.relB`,
  `Fig4Poset.elemImpNE_mem_deductiveSet_iff`, `Fig4Poset.mutual_imp_mem_deductiveSet_iff`,
  `Fig4Poset.mem_deductiveSet_of_relA`, `Fig4Poset.relB_impVal_congr`,
  `Fig4Poset.isDeductiveSystem_deductiveSet`.
- `main.tex` (Example 5.11, lines 705–710):
  `Fig4Poset.inducedRel_deductiveSet_singletonNE_iff`,
  `not_inducedRel_deductiveSet_subset_singletons`.

## Formalization Notes

- In Example 5.11 (`main.tex:705-710`), the displayed identity
  writes $\Theta(D) = \{a, c\}^2 \cup D^2 \cup \{(x, x) \mid x \in P\}$ without the restriction
  $\cap P^2$ used in Theorem 5.10 (`main.tex:686-687`). On $(2^P \setminus \{\emptyset\})^2$, every
  nonempty subset $X$ satisfies $(X, X) \in \Theta(D)$ since $X \to X = \{1\} \in D$; in
  particular, the two-element antichain $\{a, b\}$ satisfies $(\{a, b\}, \{a, b\}) \in \Theta(D)$
  (`not_inducedRel_deductiveSet_subset_singletons`), while the restriction $\Theta(D) \cap P^2$
  equals $\{a, c\}^2 \cup D^2 \cup \{(x, x) \mid x \in P\}$
  (`Fig4Poset.inducedRel_deductiveSet_singletonNE_iff`).
-/

public section

namespace Papers.arxiv_2308_11350

/-- Seven-element bounded poset $\{0, a, b, c, d, e, 1\}$ consisting of the bowtie $0 < a, b <
d, e < 1$ together with an incomparable chain $0 < c < 1$. -/
inductive Fig3Poset : Type
  | zero | a | b | c | d | e | one
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFig3Poset

namespace Fig3Poset

/-- Finite enumeration of `Fig3Poset`. -/
@[nolint defsWithUnderscore]
instance instFintype : Fintype Fig3Poset where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> decide

/-- Boolean decision procedure for the partial order on `Fig3Poset`. -/
@[nolint defsWithUnderscore]
def leBool : Fig3Poset → Fig3Poset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e => true
  | .c, .c => true
  | .d, .d => true
  | .e, .e => true
  | _, _ => false

/-- Partial order structure on `Fig3Poset`. -/
@[nolint defsWithUnderscore]
instance instPartialOrder : PartialOrder Fig3Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool] <;> cases z <;> simp_all
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool]

/-- Decidable order relation on `Fig3Poset`. -/
@[nolint defsWithUnderscore]
instance instDecidableLE : DecidableRel ((· ≤ ·) : Fig3Poset → Fig3Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded poset structure on `Fig3Poset` with bottom `zero` and top `one`. -/
@[nolint defsWithUnderscore]
instance instBoundedOrder : BoundedOrder Fig3Poset where
  top := .one
  le_top x := by cases x <;> decide
  bot := .zero
  bot_le x := by cases x <;> decide

/-- `Fig3Poset` is not a meet-semilattice: `d` and `e` have no greatest lower bound. -/
theorem not_exists_isGLB_d_e : ¬ ∃ m : Fig3Poset, IsGLB {.d, .e} m := by
  rintro ⟨m, hm⟩
  have ham : .a ≤ m := hm.2 (by
    intro x hx
    rcases hx with rfl | rfl <;> decide)
  have hbm : .b ≤ m := hm.2 (by
    intro x hx
    rcases hx with rfl | rfl <;> decide)
  have hmd : m ≤ .d := hm.1 (by simp)
  have hme : m ≤ .e := hm.1 (by simp)
  cases m <;> revert ham hbm hmd hme <;> decide

private lemma elemImp_eq_of_forall {x y : Fig3Poset} {S : Set Fig3Poset}
    (h : ∀ z : Fig3Poset,
      ((∀ w : Fig3Poset, (w ≤ x ∧ w ≤ z) → w ≤ y) ∧
        ∀ u : Fig3Poset, (∀ w : Fig3Poset, (w ≤ x ∧ w ≤ u) → w ≤ y) → z ≤ u → z = u) ↔
        z ∈ S) :
    elemImp x y = S := by
  ext z
  rw [mem_elemImp_iff]
  have h1 : ∀ u : Fig3Poset,
      setLE (lowerCone x u) {y} ↔ ∀ w : Fig3Poset, (w ≤ x ∧ w ≤ u) → w ≤ y := by
    intro u
    simp only [setLE_singleton_right_iff, mem_lowerCone_iff]
  simpa only [h1] using h z

private lemma elemConj_eq_of_forall {x y : Fig3Poset} {S : Set Fig3Poset}
    (h : ∀ z : Fig3Poset,
      ((z ≤ x ∧ z ≤ y) ∧ ∀ u : Fig3Poset, (u ≤ x ∧ u ≤ y) → z ≤ u → z = u) ↔ z ∈ S) :
    elemConj x y = S := by
  ext z
  rw [mem_elemConj_iff]
  exact h z

/-- Rows `0` and `1` of the unsharp implication table on `Fig3Poset`. -/
theorem imp_rows_zero_one :
    (∀ y : Fig3Poset, elemImp Fig3Poset.zero y = {.one}) ∧
    (∀ y : Fig3Poset, elemImp Fig3Poset.one y = {y}) :=
  ⟨fun y ↦ (elemImp_eq_singleton_top_iff .zero y).mpr bot_le, fun y ↦ elemImp_top_left y⟩

/-- Row `a` of the unsharp implication table on `Fig3Poset`. -/
theorem imp_row_a :
    elemImp Fig3Poset.a .zero = {.b, .c} ∧
    elemImp Fig3Poset.a .a = {.one} ∧
    elemImp Fig3Poset.a .b = {.b, .c} ∧
    elemImp Fig3Poset.a .c = {.b, .c} ∧
    elemImp Fig3Poset.a .d = {.one} ∧
    elemImp Fig3Poset.a .e = {.one} ∧
    elemImp Fig3Poset.a .one = {.one} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply elemImp_eq_of_forall
    intro z
    cases z <;> decide

/-- Row `b` of the unsharp implication table on `Fig3Poset`. -/
theorem imp_row_b :
    elemImp Fig3Poset.b .zero = {.a, .c} ∧
    elemImp Fig3Poset.b .a = {.a, .c} ∧
    elemImp Fig3Poset.b .b = {.one} ∧
    elemImp Fig3Poset.b .c = {.a, .c} ∧
    elemImp Fig3Poset.b .d = {.one} ∧
    elemImp Fig3Poset.b .e = {.one} ∧
    elemImp Fig3Poset.b .one = {.one} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply elemImp_eq_of_forall
    intro z
    cases z <;> decide

/-- Row `c` of the unsharp implication table on `Fig3Poset`. -/
theorem imp_row_c :
    elemImp Fig3Poset.c .zero = {.d, .e} ∧
    elemImp Fig3Poset.c .a = {.d, .e} ∧
    elemImp Fig3Poset.c .b = {.d, .e} ∧
    elemImp Fig3Poset.c .c = {.one} ∧
    elemImp Fig3Poset.c .d = {.d, .e} ∧
    elemImp Fig3Poset.c .e = {.d, .e} ∧
    elemImp Fig3Poset.c .one = {.one} := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply elemImp_eq_of_forall
    intro z
    cases z <;> decide

/-- Rows `d` and `e` of the unsharp implication table on `Fig3Poset`. -/
theorem imp_rows_d_e :
    (elemImp Fig3Poset.d .zero = {.c} ∧
     elemImp Fig3Poset.d .a = {.a, .c} ∧
     elemImp Fig3Poset.d .b = {.b, .c} ∧
     elemImp Fig3Poset.d .c = {.c} ∧
     elemImp Fig3Poset.d .d = {.one} ∧
     elemImp Fig3Poset.d .e = {.c, .e} ∧
     elemImp Fig3Poset.d .one = {.one}) ∧
    (elemImp Fig3Poset.e .zero = {.c} ∧
     elemImp Fig3Poset.e .a = {.a, .c} ∧
     elemImp Fig3Poset.e .b = {.b, .c} ∧
     elemImp Fig3Poset.e .c = {.c} ∧
     elemImp Fig3Poset.e .d = {.c, .d} ∧
     elemImp Fig3Poset.e .e = {.one} ∧
     elemImp Fig3Poset.e .one = {.one}) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals
    apply elemImp_eq_of_forall
    intro z
    cases z <;> decide

/-- Complete $7 \times 7$ evaluation table of $x \to y$ on `Fig3Poset`. -/
theorem imp_table (x y : Fig3Poset) :
    elemImp x y =
      match x, y with
      | .zero, _ | _, .one => {.one}
      | .one, z => {z}
      | .a, .a | .a, .d | .a, .e => {.one}
      | .a, _ => {.b, .c}
      | .b, .b | .b, .d | .b, .e => {.one}
      | .b, _ => {.a, .c}
      | .c, .c => {.one}
      | .c, _ => {.d, .e}
      | .d, .zero | .d, .c => {.c}
      | .d, .a => {.a, .c}
      | .d, .b => {.b, .c}
      | .d, .d => {.one}
      | .d, .e => {.c, .e}
      | .e, .zero | .e, .c => {.c}
      | .e, .a => {.a, .c}
      | .e, .b => {.b, .c}
      | .e, .d => {.c, .d}
      | .e, .e => {.one} := by
  cases x <;> cases y <;>
    (apply elemImp_eq_of_forall; intro z; cases z <;> decide)

/-- Complete $7 \times 7$ evaluation table of $x \odot y$ on `Fig3Poset`. -/
theorem conj_table (x y : Fig3Poset) :
    elemConj x y =
      match x, y with
      | .zero, _ | _, .zero => {.zero}
      | .one, z | z, .one => {z}
      | .a, .a | .a, .d | .a, .e | .d, .a | .e, .a => {.a}
      | .b, .b | .b, .d | .b, .e | .d, .b | .e, .b => {.b}
      | .c, .c => {.c}
      | .d, .d => {.d}
      | .e, .e => {.e}
      | .d, .e | .e, .d => {.a, .b}
      | _, _ => {.zero} := by
  cases x <;> cases y <;>
    (apply elemConj_eq_of_forall; intro z; cases z <;> decide)

end Fig3Poset

/-- Seven-element bounded poset $\{0, a, b, c, d, e, 1\}$ with covering relations $0 < a < c < d <
1$, $0 < b < d$, $a < e < 1$, and $b < e < 1$. -/
inductive Fig4Poset : Type
  | zero | a | b | c | d | e | one
  deriving DecidableEq

attribute [nolint defsWithUnderscore] instDecidableEqFig4Poset

namespace Fig4Poset

/-- Finite enumeration of `Fig4Poset`. -/
@[nolint defsWithUnderscore]
instance instFintype : Fintype Fig4Poset where
  elems := {.zero, .a, .b, .c, .d, .e, .one}
  complete x := by cases x <;> decide

/-- Boolean decision procedure for the partial order on `Fig4Poset`. -/
@[nolint defsWithUnderscore]
def leBool : Fig4Poset → Fig4Poset → Bool
  | .zero, _ => true
  | _, .one => true
  | .a, .a | .a, .c | .a, .d | .a, .e => true
  | .b, .b | .b, .d | .b, .e => true
  | .c, .c | .c, .d => true
  | .d, .d => true
  | .e, .e => true
  | _, _ => false

/-- Partial order structure on `Fig4Poset`. -/
@[nolint defsWithUnderscore]
instance instPartialOrder : PartialOrder Fig4Poset where
  le x y := leBool x y = true
  le_refl x := by cases x <;> decide
  le_trans x y z h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool] <;> cases z <;> simp_all
  le_antisymm x y h1 h2 := by
    cases x <;> cases y <;> simp_all [leBool]

/-- Decidable order relation on `Fig4Poset`. -/
@[nolint defsWithUnderscore]
instance instDecidableLE : DecidableRel ((· ≤ ·) : Fig4Poset → Fig4Poset → Prop) :=
  fun x y ↦ inferInstanceAs (Decidable (leBool x y = true))

/-- Bounded poset structure on `Fig4Poset` with bottom `zero` and top `one`. -/
@[nolint defsWithUnderscore]
instance instBoundedOrder : BoundedOrder Fig4Poset where
  top := .one
  le_top x := by cases x <;> decide
  bot := .zero
  bot_le x := by cases x <;> decide

/-- `Fig4Poset` is not a meet-semilattice: `d` and `e` have incomparable maximal lower bounds `a`
and `b`, hence no greatest lower bound. -/
theorem not_exists_isGLB_d_e : ¬ ∃ m : Fig4Poset, IsGLB {.d, .e} m := by
  rintro ⟨m, hm⟩
  have ham : .a ≤ m := hm.2 (by
    intro x hx
    rcases hx with rfl | rfl <;> decide)
  have hbm : .b ≤ m := hm.2 (by
    intro x hx
    rcases hx with rfl | rfl <;> decide)
  have hmd : m ≤ .d := hm.1 (by simp)
  have hme : m ≤ .e := hm.1 (by simp)
  cases m <;> revert ham hbm hmd hme <;> decide

private lemma elemImp_eq_of_forall {x y : Fig4Poset} {S : Set Fig4Poset}
    (h : ∀ z : Fig4Poset,
      ((∀ w : Fig4Poset, (w ≤ x ∧ w ≤ z) → w ≤ y) ∧
        ∀ u : Fig4Poset, (∀ w : Fig4Poset, (w ≤ x ∧ w ≤ u) → w ≤ y) → z ≤ u → z = u) ↔
        z ∈ S) :
    elemImp x y = S := by
  ext z
  rw [mem_elemImp_iff]
  have h1 : ∀ u : Fig4Poset,
      setLE (lowerCone x u) {y} ↔ ∀ w : Fig4Poset, (w ≤ x ∧ w ≤ u) → w ≤ y := by
    intro u
    simp only [setLE_singleton_right_iff, mem_lowerCone_iff]
  simpa only [h1] using h z

private lemma elemConj_eq_of_forall {x y : Fig4Poset} {S : Set Fig4Poset}
    (h : ∀ z : Fig4Poset,
      ((z ≤ x ∧ z ≤ y) ∧ ∀ u : Fig4Poset, (u ≤ x ∧ u ≤ y) → z ≤ u → z = u) ↔ z ∈ S) :
    elemConj x y = S := by
  ext z
  rw [mem_elemConj_iff]
  exact h z

/-- Single-element value `impVal x y` such that $x \to y = \{\mathrm{impVal}(x, y)\}$ in
`Fig4Poset`. -/
@[nolint defsWithUnderscore]
def impVal : Fig4Poset → Fig4Poset → Fig4Poset
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .a => .one
  | .a, .b => .b
  | .a, _ => .one
  | .b, .zero | .b, .a | .b, .c => .c
  | .b, _ => .one
  | .c, .zero | .c, .b => .b
  | .c, .a | .c, .e => .e
  | .c, _ => .one
  | .d, .d => .one
  | .d, y => y
  | .e, .zero => .zero
  | .e, .a | .e, .c => .c
  | .e, .b => .b
  | .e, .d => .d
  | .e, .e | .e, .one => .one
  | .one, y => y

/-- Complete $7 \times 7$ evaluation table of $x \to y$ on `Fig4Poset`. -/
theorem imp_table (x y : Fig4Poset) : elemImp x y = {impVal x y} := by
  cases x <;> cases y <;>
    (apply elemImp_eq_of_forall; intro z; cases z <;> decide)

lemma elemImpNE_eq_singletonNE_impVal (x y : Fig4Poset) :
    elemImpNE x y = singletonNE (impVal x y) := by
  apply Subtype.ext
  rw [val_elemImpNE, val_singletonNE, imp_table]

/-- Complete $7 \times 7$ evaluation table of $x \odot y$ on `Fig4Poset`. -/
theorem conj_table (x y : Fig4Poset) :
    elemConj x y =
      match x, y with
      | .zero, _ | _, .zero => {.zero}
      | .one, z | z, .one => {z}
      | .a, .a | .a, .c | .a, .d | .a, .e | .c, .a | .d, .a | .e, .a => {.a}
      | .b, .b | .b, .d | .b, .e | .d, .b | .e, .b => {.b}
      | .c, .c | .c, .d | .d, .c => {.c}
      | .c, .e | .e, .c => {.a}
      | .d, .d => {.d}
      | .e, .e => {.e}
      | .d, .e | .e, .d => {.a, .b}
      | _, _ => {.zero} := by
  cases x <;> cases y <;>
    (apply elemConj_eq_of_forall; intro z; cases z <;> decide)

/-- The subset $D := \{\{d\}, \{e\}, \{1\}\} \subseteq 2^P \setminus \{\emptyset\}$ of
`Fig4Poset`. -/
@[nolint defsWithUnderscore]
def deductiveSet : Set (NonemptySubset Fig4Poset) :=
  {singletonNE .d, singletonNE .e, singletonNE .one}

/-- Boolean membership test for `{d, e, 1}` in `Fig4Poset`. -/
@[nolint defsWithUnderscore]
def isDeductiveElem : Fig4Poset → Bool
  | .d | .e | .one => true
  | _ => false

lemma singletonNE_mem_deductiveSet_iff (x : Fig4Poset) :
    singletonNE x ∈ deductiveSet ↔ isDeductiveElem x = true := by
  simp only [deductiveSet, Set.mem_insert_iff, Set.mem_singleton_iff, singletonNE_inj]
  cases x <;> decide

/-- Auxiliary relation $A := \{(c, a), (c, e)\} \cup \{d, e, 1\}^2 \cup \{(x, y) \mid x \le y\}$
characterizing $x \to y \in D$ in `Fig4Poset`. -/
@[nolint defsWithUnderscore]
def relA (x y : Fig4Poset) : Prop :=
  (x = .c ∧ y = .a) ∨ (x = .c ∧ y = .e) ∨
    (isDeductiveElem x = true ∧ isDeductiveElem y = true) ∨ x ≤ y

/-- Auxiliary equivalence relation $B := \{a, c\}^2 \cup \{d, e, 1\}^2 \cup \{(x, x) \mid x \in P\}$
characterizing $x \to y, y \to x \in D$ in `Fig4Poset`. -/
@[nolint defsWithUnderscore]
def relB (x y : Fig4Poset) : Prop :=
  ((x = .a ∨ x = .c) ∧ (y = .a ∨ y = .c)) ∨
    (isDeductiveElem x = true ∧ isDeductiveElem y = true) ∨ x = y

/-- In `Fig4Poset`, $x \to y \in D$ holds if and only if $(x, y) \in A$. -/
theorem elemImpNE_mem_deductiveSet_iff (x y : Fig4Poset) :
    elemImpNE x y ∈ deductiveSet ↔ relA x y := by
  rw [elemImpNE_eq_singletonNE_impVal, singletonNE_mem_deductiveSet_iff]
  have hle : x ≤ y ↔ leBool x y = true := Iff.rfl
  cases x <;> cases y <;> simp [impVal, isDeductiveElem, relA, hle, leBool]

/-- In `Fig4Poset`, $x \to y, y \to x \in D$ holds if and only if $(x, y) \in B$. -/
theorem mutual_imp_mem_deductiveSet_iff (x y : Fig4Poset) :
    (elemImpNE x y ∈ deductiveSet ∧ elemImpNE y x ∈ deductiveSet) ↔ relB x y := by
  rw [elemImpNE_mem_deductiveSet_iff, elemImpNE_mem_deductiveSet_iff]
  have hxy : x ≤ y ↔ leBool x y = true := Iff.rfl
  have hyx : y ≤ x ↔ leBool y x = true := Iff.rfl
  cases x <;> cases y <;> simp [relA, relB, isDeductiveElem, hxy, hyx, leBool]

/-- If $x \in \{d, e, 1\}$ and $(x, y) \in A$, then $y \in \{d, e, 1\}$. -/
theorem mem_deductiveSet_of_relA {x y : Fig4Poset}
    (hx : singletonNE x ∈ deductiveSet) (hxy : relA x y) :
    singletonNE y ∈ deductiveSet := by
  rw [singletonNE_mem_deductiveSet_iff] at hx ⊢
  have hle : x ≤ y ↔ leBool x y = true := Iff.rfl
  rw [relA, hle] at hxy
  cases x <;> cases y <;> simp_all [isDeductiveElem, leBool]

/-- Compatibility of `relB` with `impVal` on both sides. -/
theorem relB_impVal_congr {x y : Fig4Poset} (hxy : relB x y) (z : Fig4Poset) :
    relB (impVal z x) (impVal z y) ∧ relB (impVal x z) (impVal y z) := by
  cases x <;> cases y <;> cases z <;> simp_all [relB, impVal, isDeductiveElem]

/-- The set $D = \{\{d\}, \{e\}, \{1\}\}$ is a deductive system of `Fig4Poset`. -/
theorem isDeductiveSystem_deductiveSet : IsDeductiveSystem deductiveSet where
  top_mem := (singletonNE_mem_deductiveSet_iff .one).mpr rfl
  imp_mp x y z u hxy hxyzu := by
    rw [elemImpNE_eq_singletonNE_impVal x y, elemImpNE_eq_singletonNE_impVal z u,
      setImpNE_singletonNE_singletonNE, elemImpNE_mem_deductiveSet_iff] at hxyzu
    rw [elemImpNE_eq_singletonNE_impVal x y] at hxy
    rw [elemImpNE_eq_singletonNE_impVal z u]
    exact mem_deductiveSet_of_relA hxy hxyzu
  imp_congr x y z hxy hyx := by
    have hB := relB_impVal_congr ((mutual_imp_mem_deductiveSet_iff x y).mp ⟨hxy, hyx⟩) z
    rw [elemImpNE_eq_singletonNE_impVal z x, elemImpNE_eq_singletonNE_impVal z y,
      elemImpNE_eq_singletonNE_impVal x z, elemImpNE_eq_singletonNE_impVal y z,
      setImpNE_singletonNE_singletonNE, setImpNE_singletonNE_singletonNE]
    exact ⟨((mutual_imp_mem_deductiveSet_iff _ _).mpr hB.1).1,
      ((mutual_imp_mem_deductiveSet_iff _ _).mpr hB.2).1⟩

/-- The restriction of the induced relation $\Theta(D)$ to singletons in `Fig4Poset` coincides
with $B = \{a, c\}^2 \cup \{d, e, 1\}^2 \cup \{(x, x) \mid x \in P\}$. -/
theorem inducedRel_deductiveSet_singletonNE_iff (x y : Fig4Poset) :
    inducedRel deductiveSet (singletonNE x) (singletonNE y) ↔ relB x y := by
  rw [inducedRel_def, setImpNE_singletonNE_singletonNE, setImpNE_singletonNE_singletonNE]
  exact mutual_imp_mem_deductiveSet_iff x y

/-- Canonical class representative on `Set Fig4Poset` merging `{{d}, {e}, {1}, {a, b}}` and
`{{a}, {c}}`. -/
@[nolint defsWithUnderscore]
noncomputable def fig4Rep (S : Set Fig4Poset) : Set Fig4Poset := by
  classical
  exact if S = {.d} ∨ S = {.e} ∨ S = {.one} ∨ S = {.a, .b} then {.one}
    else if S = {.a} ∨ S = {.c} then {.a}
    else S

/-- Nontrivial equivalence relation on `NonemptySubset Fig4Poset` merging `{{d}, {e}, {1}, {a, b}}`
and `{{a}, {c}}`. -/
@[nolint defsWithUnderscore]
noncomputable def fig4Setoid : Setoid (NonemptySubset Fig4Poset) :=
  Setoid.ker (fun X ↦ fig4Rep X.1)

/-- Variant class representative on `Set Fig4Poset` that additionally merges `{{0, a}, {0, c}}`. -/
@[nolint defsWithUnderscore]
noncomputable def fig4RepAlt (S : Set Fig4Poset) : Set Fig4Poset := by
  classical
  exact if S = {.zero, .a} ∨ S = {.zero, .c} then {.zero, .a} else fig4Rep S

/-- Second nontrivial equivalence relation on `NonemptySubset Fig4Poset` sharing the same kernel as
`fig4Setoid` while differing off $P^2$. -/
@[nolint defsWithUnderscore]
noncomputable def fig4SetoidAlt : Setoid (NonemptySubset Fig4Poset) :=
  Setoid.ker (fun X ↦ fig4RepAlt X.1)

private lemma top_eq_one : (⊤ : Fig4Poset) = .one := rfl

private lemma fig4Setoid_iff (X Y : NonemptySubset Fig4Poset) :
    fig4Setoid X Y ↔ fig4Rep X.1 = fig4Rep Y.1 := Iff.rfl

private lemma fig4SetoidAlt_iff (X Y : NonemptySubset Fig4Poset) :
    fig4SetoidAlt X Y ↔ fig4RepAlt X.1 = fig4RepAlt Y.1 := Iff.rfl

private lemma pair_a_b_ne_singleton (x : Fig4Poset) :
    ({x} : Set Fig4Poset) ≠ {.a, .b} := by
  intro h
  have ha : Fig4Poset.a ∈ ({x} : Set Fig4Poset) := by rw [h]; simp
  have hb : Fig4Poset.b ∈ ({x} : Set Fig4Poset) := by rw [h]; simp
  rw [Set.mem_singleton_iff] at ha hb
  exact absurd (ha.trans hb.symm) (by decide)

private lemma fig4Rep_singleton (x : Fig4Poset) :
    fig4Rep {x} =
      match x with
      | .d | .e | .one => {.one}
      | .a | .c => {.a}
      | .zero => {.zero}
      | .b => {.b} := by
  classical
  have hpair := pair_a_b_ne_singleton x
  cases x <;>
    simp only [fig4Rep, Set.singleton_eq_singleton_iff, hpair, or_false, reduceCtorEq, or_self,
      or_true, ↓reduceIte]

private lemma fig4Rep_pair_a_b : fig4Rep {.a, .b} = {.one} := by
  classical
  simp [fig4Rep]

private lemma fig4RepAlt_eq_fig4Rep_of_singleton (x : Fig4Poset) :
    fig4RepAlt {x} = fig4Rep {x} := by
  classical
  have hne1 : ({x} : Set Fig4Poset) ≠ {.zero, .a} := by
    intro h
    have h0 : Fig4Poset.zero ∈ ({x} : Set Fig4Poset) := by rw [h]; simp
    have ha : Fig4Poset.a ∈ ({x} : Set Fig4Poset) := by rw [h]; simp
    rw [Set.mem_singleton_iff] at h0 ha
    exact absurd (h0.trans ha.symm) (by decide)
  have hne2 : ({x} : Set Fig4Poset) ≠ {.zero, .c} := by
    intro h
    have h0 : Fig4Poset.zero ∈ ({x} : Set Fig4Poset) := by rw [h]; simp
    have hc : Fig4Poset.c ∈ ({x} : Set Fig4Poset) := by rw [h]; simp
    rw [Set.mem_singleton_iff] at h0 hc
    exact absurd (h0.trans hc.symm) (by decide)
  simp [fig4RepAlt, hne1, hne2]

private lemma fig4RepAlt_pair_a_b : fig4RepAlt {.a, .b} = {.one} := by
  classical
  have hne1 : ({.a, .b} : Set Fig4Poset) ≠ {.zero, .a} := by
    intro h
    have hb : Fig4Poset.b ∈ ({.zero, .a} : Set Fig4Poset) := by rw [← h]; simp
    rcases hb with hb | hb <;> cases hb
  have hne2 : ({.a, .b} : Set Fig4Poset) ≠ {.zero, .c} := by
    intro h
    have hb : Fig4Poset.b ∈ ({.zero, .c} : Set Fig4Poset) := by rw [← h]; simp
    rcases hb with hb | hb <;> cases hb
  simp [fig4RepAlt, hne1, hne2, fig4Rep_pair_a_b]

/-- `fig4Setoid` satisfies the substitution property with respect to $\odot$ on the non-lattice
poset `Fig4Poset`. -/
theorem hasSubstConj_fig4Setoid : HasSubstConj fig4Setoid := by
  rw [hasSubstConj_def]
  intro x y htop
  rw [elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE, val_singletonNE,
    top_eq_one] at htop
  rw [setConjNE_singletonNE_top_right, setConjNE_singletonNE_elemImpNE, fig4Setoid_iff,
    val_singletonNE, val_elemConjNE, conj_table]
  cases x <;> cases y <;>
    simp_all [impVal, fig4Rep_singleton, fig4Rep_pair_a_b]

/-- `fig4Setoid` satisfies the substitution property with respect to $\to$ on the non-lattice poset
`Fig4Poset`. -/
theorem hasSubstImp_fig4Setoid : HasSubstImp fig4Setoid where
  subst_self x y hxy := by
    rw [fig4Setoid_iff, val_singletonNE, val_singletonNE] at hxy
    rw [elemImpNE_self, elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE,
      val_singletonNE, top_eq_one]
    cases x <;> cases y <;> simp_all [impVal, fig4Rep_singleton]
  subst_left x y z hxy := by
    rw [fig4Setoid_iff, val_singletonNE, val_singletonNE] at hxy
    rw [setImpNE_elemImpNE_self, elemImpNE_eq_singletonNE_impVal z x,
      elemImpNE_eq_singletonNE_impVal z y, setImpNE_singletonNE_singletonNE,
      elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE, val_singletonNE,
      top_eq_one]
    cases x <;> cases y <;> cases z <;> simp_all [impVal, fig4Rep_singleton]
  subst_right x y z hxy := by
    rw [fig4Setoid_iff, val_singletonNE, val_singletonNE] at hxy
    rw [setImpNE_elemImpNE_self, elemImpNE_eq_singletonNE_impVal x z,
      elemImpNE_eq_singletonNE_impVal y z, setImpNE_singletonNE_singletonNE,
      elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE, val_singletonNE,
      top_eq_one]
    cases x <;> cases y <;> cases z <;> simp_all [impVal, fig4Rep_singleton]
  subst_top_imp x y z u hxy := by
    rw [elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE, val_singletonNE,
      top_eq_one] at hxy
    rw [setImpNE_singletonNE_top_elemImpNE, elemImpNE_eq_singletonNE_impVal x y,
      elemImpNE_eq_singletonNE_impVal z u, setImpNE_singletonNE_singletonNE,
      elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE, val_singletonNE]
    generalize impVal x y = w at hxy ⊢
    generalize impVal z u = v
    cases w <;> cases v <;> simp_all [impVal, fig4Rep_singleton]

/-- `fig4SetoidAlt` also satisfies the substitution property with respect to $\odot$. -/
theorem hasSubstConj_fig4SetoidAlt : HasSubstConj fig4SetoidAlt := by
  rw [hasSubstConj_def]
  intro x y htop
  rw [elemImpNE_eq_singletonNE_impVal, fig4SetoidAlt_iff, val_singletonNE, val_singletonNE,
    top_eq_one, fig4RepAlt_eq_fig4Rep_of_singleton, fig4RepAlt_eq_fig4Rep_of_singleton] at htop
  have hbase := (hasSubstConj_def fig4Setoid).mp hasSubstConj_fig4Setoid x y (by
    rw [elemImpNE_eq_singletonNE_impVal, fig4Setoid_iff, val_singletonNE, val_singletonNE,
      top_eq_one]
    exact htop)
  rw [setConjNE_singletonNE_top_right, setConjNE_singletonNE_elemImpNE, fig4Setoid_iff,
    val_singletonNE, val_elemConjNE] at hbase
  rw [setConjNE_singletonNE_top_right, setConjNE_singletonNE_elemImpNE, fig4SetoidAlt_iff,
    val_singletonNE, val_elemConjNE, fig4RepAlt_eq_fig4Rep_of_singleton, hbase, conj_table]
  cases x <;> cases y <;>
    simp [fig4RepAlt_eq_fig4Rep_of_singleton, fig4RepAlt_pair_a_b, fig4Rep_pair_a_b]

private lemma fig4SetoidAlt_singleton_iff (x y : Fig4Poset) :
    fig4SetoidAlt (singletonNE x) (singletonNE y) ↔
      fig4Setoid (singletonNE x) (singletonNE y) := by
  rw [fig4SetoidAlt_iff, fig4Setoid_iff, val_singletonNE, val_singletonNE,
    fig4RepAlt_eq_fig4Rep_of_singleton, fig4RepAlt_eq_fig4Rep_of_singleton]

private lemma fig4Rep_pair_zero (x : Fig4Poset) :
    fig4Rep {.zero, x} =
      if x = .zero then {.zero} else {.zero, x} := by
  classical
  cases x with
  | zero => simp [fig4Rep_singleton]
  | a | b | c | d | e | one =>
    simp only [reduceCtorEq, ↓reduceIte]
    unfold fig4Rep
    split_ifs with h1 h2
    · exfalso
      rcases h1 with h1 | h1 | h1 | h1
      · have h0 : Fig4Poset.zero ∈ ({.d} : Set Fig4Poset) := by rw [← h1]; simp
        cases Set.mem_singleton_iff.mp h0
      · have h0 : Fig4Poset.zero ∈ ({.e} : Set Fig4Poset) := by rw [← h1]; simp
        cases Set.mem_singleton_iff.mp h0
      · have h0 : Fig4Poset.zero ∈ ({.one} : Set Fig4Poset) := by rw [← h1]; simp
        cases Set.mem_singleton_iff.mp h0
      · have h0 : Fig4Poset.zero ∈ ({.a, .b} : Set Fig4Poset) := by rw [← h1]; simp
        rcases h0 with h0 | h0 <;> cases h0
    · exfalso
      rcases h2 with h2 | h2
      · have h0 : Fig4Poset.zero ∈ ({.a} : Set Fig4Poset) := by rw [← h2]; simp
        cases Set.mem_singleton_iff.mp h0
      · have h0 : Fig4Poset.zero ∈ ({.c} : Set Fig4Poset) := by rw [← h2]; simp
        cases Set.mem_singleton_iff.mp h0
    · rfl

private lemma one_ne_pair_zero (x : Fig4Poset) :
    ({.one} : Set Fig4Poset) ≠ {.zero, x} := by
  intro h
  have hmem : Fig4Poset.zero ∈ ({.one} : Set Fig4Poset) := by rw [h]; simp
  cases Set.mem_singleton_iff.mp hmem

/-- `fig4SetoidAlt` also satisfies the substitution property with respect to $\to$. -/
theorem hasSubstImp_fig4SetoidAlt : HasSubstImp fig4SetoidAlt where
  subst_self x y hxy := by
    rw [elemImpNE_self, elemImpNE_eq_singletonNE_impVal, fig4SetoidAlt_singleton_iff]
    have h := hasSubstImp_fig4Setoid.subst_self x y ((fig4SetoidAlt_singleton_iff x y).mp hxy)
    rwa [elemImpNE_self, elemImpNE_eq_singletonNE_impVal] at h
  subst_left x y z hxy := by
    have h := hasSubstImp_fig4Setoid.subst_left x y z ((fig4SetoidAlt_singleton_iff x y).mp hxy)
    rw [setImpNE_elemImpNE_self, elemImpNE_eq_singletonNE_impVal z x,
      elemImpNE_eq_singletonNE_impVal z y, setImpNE_singletonNE_singletonNE,
      elemImpNE_eq_singletonNE_impVal] at h ⊢
    exact (fig4SetoidAlt_singleton_iff _ _).mpr h
  subst_right x y z hxy := by
    have h := hasSubstImp_fig4Setoid.subst_right x y z ((fig4SetoidAlt_singleton_iff x y).mp hxy)
    rw [setImpNE_elemImpNE_self, elemImpNE_eq_singletonNE_impVal x z,
      elemImpNE_eq_singletonNE_impVal y z, setImpNE_singletonNE_singletonNE,
      elemImpNE_eq_singletonNE_impVal] at h ⊢
    exact (fig4SetoidAlt_singleton_iff _ _).mpr h
  subst_top_imp x y z u hxy := by
    rw [elemImpNE_eq_singletonNE_impVal, fig4SetoidAlt_singleton_iff,
      ← elemImpNE_eq_singletonNE_impVal] at hxy
    have h := hasSubstImp_fig4Setoid.subst_top_imp x y z u hxy
    rw [setImpNE_singletonNE_top_elemImpNE, elemImpNE_eq_singletonNE_impVal x y,
      elemImpNE_eq_singletonNE_impVal z u, setImpNE_singletonNE_singletonNE,
      elemImpNE_eq_singletonNE_impVal] at h ⊢
    exact (fig4SetoidAlt_singleton_iff _ _).mpr h

/-- `fig4Setoid` and `fig4SetoidAlt` have the exact same kernel class, are neither discrete nor
indiscrete, and differ on non-singleton subsets of `Fig4Poset`. -/
theorem fig4Setoid_nonvacuity_and_sharpness :
    HasSubstConj fig4Setoid ∧
    HasSubstImp fig4Setoid ∧
    HasSubstConj fig4SetoidAlt ∧
    HasSubstImp fig4SetoidAlt ∧
    kernelClass fig4Setoid = kernelClass fig4SetoidAlt ∧
    fig4Setoid (singletonNE .a) (singletonNE .c) ∧
    ¬ fig4Setoid (singletonNE .zero) (singletonNE .one) ∧
    fig4Setoid ≠ fig4SetoidAlt := by
  refine ⟨hasSubstConj_fig4Setoid, hasSubstImp_fig4Setoid, hasSubstConj_fig4SetoidAlt,
    hasSubstImp_fig4SetoidAlt, ?_, ?_, ?_, ?_⟩
  · ext X
    simp only [mem_kernelClass_iff, fig4Setoid_iff, fig4SetoidAlt_iff, val_singletonNE, top_eq_one]
    classical
    rw [fig4RepAlt_eq_fig4Rep_of_singleton, fig4Rep_singleton]
    unfold fig4RepAlt
    split_ifs with h
    · rcases h with h | h
      · rw [h, fig4Rep_pair_zero]
        simp only [reduceCtorEq, ↓reduceIte]
      · rw [h, fig4Rep_pair_zero]
        simp only [reduceCtorEq, ↓reduceIte]
        exact iff_of_false (one_ne_pair_zero _) (one_ne_pair_zero _)
    · rfl
  · rw [fig4Setoid_iff, val_singletonNE, val_singletonNE]
    simp [fig4Rep_singleton]
  · rw [fig4Setoid_iff, val_singletonNE, val_singletonNE, fig4Rep_singleton, fig4Rep_singleton]
    intro h
    cases Set.singleton_eq_singleton_iff.mp h
  · intro heq
    let X : NonemptySubset Fig4Poset := ⟨{.zero, .a}, ⟨.zero, by simp⟩⟩
    let Y : NonemptySubset Fig4Poset := ⟨{.zero, .c}, ⟨.zero, by simp⟩⟩
    have hAlt : fig4SetoidAlt X Y := by
      rw [fig4SetoidAlt_iff]
      classical
      simp [X, Y, fig4RepAlt]
    have hBase : fig4Setoid X Y := heq ▸ hAlt
    rw [fig4Setoid_iff] at hBase
    change fig4Rep {.zero, .a} = fig4Rep {.zero, .c} at hBase
    rw [fig4Rep_pair_zero, fig4Rep_pair_zero] at hBase
    simp only [reduceCtorEq, ↓reduceIte] at hBase
    have ha : Fig4Poset.a ∈ ({.zero, .c} : Set Fig4Poset) := by rw [← hBase]; simp
    rcases ha with ha | ha <;> cases ha

end Fig4Poset

/-- On `NonemptySubset Fig4Poset`, the unrestricted relation $\Theta(D)$ contains the diagonal pair
$(\{a, b\}, \{a, b\})$ where $\{a, b\}$ is a two-element antichain not of the form $\{x\}$
($x \in \mathrm{Fig4Poset}$), showing that $\Theta(D) \cap P^2$ is strictly smaller than
$\Theta(D)$. -/
theorem not_inducedRel_deductiveSet_subset_singletons :
    ∃ X : NonemptySubset Fig4Poset,
      IsAntichain (· ≤ ·) X.1 ∧
      inducedRel Fig4Poset.deductiveSet X X ∧
      ¬ ∃ x : Fig4Poset, X = singletonNE x := by
  let X : NonemptySubset Fig4Poset := ⟨{.a, .b}, ⟨.a, by simp⟩⟩
  refine ⟨X, ?_, ?_, ?_⟩
  · intro u hu v hv hne hle
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact hne rfl
    · revert hle; decide
    · revert hle; decide
    · exact hne rfl
  · rw [inducedRel_def]
    have hXX : setImpNE X X = singletonNE (⊤ : Fig4Poset) := by
      apply Subtype.ext
      rw [val_setImpNE, val_singletonNE]
      exact (setImp_eq_singleton_top_iff X.1 X.1).mpr (setLE1_refl X.1)
    rw [hXX]
    exact ⟨Fig4Poset.isDeductiveSystem_deductiveSet.top_mem,
      Fig4Poset.isDeductiveSystem_deductiveSet.top_mem⟩
  · rintro ⟨x, hx⟩
    have hval : ({.a, .b} : Set Fig4Poset) = {x} := by
      simpa [X] using congrArg Subtype.val hx
    have ha : Fig4Poset.a ∈ ({x} : Set Fig4Poset) := by rw [← hval]; simp
    have hb : Fig4Poset.b ∈ ({x} : Set Fig4Poset) := by rw [← hval]; simp
    rw [Set.mem_singleton_iff] at ha hb
    exact absurd (ha.trans hb.symm) (by decide)

end Papers.arxiv_2308_11350
