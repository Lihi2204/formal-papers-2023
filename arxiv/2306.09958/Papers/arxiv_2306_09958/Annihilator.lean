module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Miroslav Kolařík, Helmut
   Länger, "Special filters in bounded lattices", arXiv:2306.09958,
   https://arxiv.org/abs/2306.09958. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Heyting.Subdirect
public import PaperLib.Order.Lattice.FilterIdeal
public import PaperLib.Order.Pseudocomplemented.Basic
public import Mathlib.Order.Closure
public import Mathlib.Order.Minimal

/-!
# Maximal Annihilators, Polar Operators, and D-Filters in Bounded Lattices

This module formalizes Sections 1 and 2 of Ivan Chajda, Miroslav Kolařík, and Helmut Länger,
"Special filters in bounded lattices" (`arXiv:2306.09958`). It develops pointwise set-lattice
operations, maximal annihilators `A^0` and `a^0` on bounded lattices (with the Ascending Chain
Condition modeled by `[WellFoundedGT L]`), dense and sharp elements, the bridge to
pseudocomplemented and completely distributive lattices, the polar operators `\overline{A}` and
`A^D` together with their Galois connections and closure systems, the calculus of maximal
annihilators, and the lattice of `D`-filters.

## Main declarations

- `setSup`, `setInf`, `annihilator`, `maxAnn`, `elemAnn`, `elemDoubleAnn`: pointwise set joins
  and meets, annihilators, and sets of maximal annihilators.
- `IsDenseElem`, `denseSet`, `IsSharpElem`, `sharpSet`: dense and sharp elements of a bounded
  lattice, together with bridges to `CompleteDistribLattice` and `ComplPseudocomplementedLattice`.
- `SetLe`, `SetLeOne`, `SetLeTwo`, `SetEqOne`, `polarBar`, `elemPolarBar`, `polarD`, `elemPolarD`,
  `IsClosedSet`, `polarBarClosureOperator`, `polarDClosureOperator`: binary set relations, polar
  operators, Galois connections, and closure systems.
- `IsDFilter`, `denseFilter`, `polarBarFilter`: `D`-filters, the least `D`-filter `denseFilter L`,
  and sufficient conditions for `polarBar A` to be a `D`-filter.

## Source correspondence

From `main.tex` (`arXiv:2306.09958`), Sections 1 and 2:

- Section 1 (lines 78–99): `setSup`, `setInf`, `annihilator`, `maxAnn`, `elemAnn`,
  `elemDoubleAnn`, `exists_le_mem_maxAnn`, `maxAnn_nonempty`, `maxAnn_empty`, `elemAnn_bot`,
  `elemAnn_top`, `elemDoubleAnn_bot`, `elemDoubleAnn_top`, `isGreatest_annihilator_sSup`,
  `elemAnn_eq_singleton_sSup`, `IsDenseElem`, `denseSet`, `IsSharpElem`, `sharpSet`,
  `isDenseElem_iff_elemDoubleAnn_eq_top`, `isDenseElem_top`, `isSharpElem_bot`, `isSharpElem_top`,
  `denseSet_inter_sharpSet`.
- Section 1 (lines 100–130): `SetLe`, `SetLeOne`, `SetLeTwo`, `SetEqOne`, `polarBar`,
  `elemPolarBar`, `polarD`, `elemPolarD`, `IsClosedSet`, `elemPolarBar_bot`, `elemPolarBar_top`,
  `polarBar_empty`, Lemma 1.1 (`\label{lem4}`: `polarBar_denseSet`, `polarBar_univ`),
  Remark 1.2 (`polarBar_gc`, `polarBarClosureOperator`, `isClosedSet_sInter`,
  `instCompleteLatticeCloseds`, `polarD_gc`, `polarDClosureOperator`), `isPrincipal_of_finite`,
  `IsDFilter`.
- Section 2 (line 134): `elemAnn_eq_singleton_compl`, `elemDoubleAnn_eq_singleton_compl_compl`.
- Theorem 2.2, items (i)–(xi): `inf_eq_bot_of_mem_maxAnn`,
  `setLeOne_maxAnn_of_forall_inf_eq_bot`, `setLeOne_maxAnn_maxAnn`,
  `maxAnn_setLeOne_maxAnn_of_setLeOne`, `setLeOne_maxAnn_iff`,
  `singleton_eq_maxAnn_of_setEqOne`, `maxAnn_eq_maxAnn_of_setEqOne`, `maxAnn_maxAnn_maxAnn`,
  `maxAnn_setSup_setLeOne_setInf_maxAnn`, `maxAnn_maxAnn_setInf_setEqOne`,
  `maxAnn_setSup_maxAnn_maxAnn_setEqOne`, and their element specializations.
- Remark 2.3: `setInf_elemAnn_eq_bot_of_top_mem_setSup_elemDoubleAnn`.
- Proposition 2.4: `IsSharpElem.inf`, `inf_mem_sharpSet`.
- Proposition 2.6: `denseFilter`, `isDFilter_denseFilter`,
  `isDFilter_iff_denseFilter_le`, `instCompleteLatticeDFilter`.
- Theorem 2.7: `isPFilter_polarBar`, `polarBarFilter`, `isDFilter_polarBarFilter`
  (generalized to arbitrary `A ⊆ L`, since `polarBar ∅ = Set.univ` is already a `D`-filter).

## Formalization Notes

Two statements in Theorem 2.2 of `arXiv:2306.09958` require mild extra hypotheses as stated:
1. Item (vi) (`a =_1 B \implies a = B`) requires `B` to be an antichain (`IsAntichain (· ≤ ·) B`,
   which holds automatically when `B = maxAnn C`, as used in the paper's proof). Counterexample
   without antichain: `not_forall_singleton_eq_of_setEqOne`.
2. Item (ix) (`(A \vee B)^0 \le_1 A^0 \wedge B^0`) requires `A.Nonempty` and `B.Nonempty`.
   Counterexample when `A = ∅`: `not_forall_maxAnn_setSup_setLeOne_setInf_maxAnn`.
-/

@[expose] public section

namespace Papers.arxiv_2306_09958

open PaperLib

/-! ### Pointwise Set Lattice Operations and Maximal Annihilators -/

section SetOperations

variable {L : Type*} [Lattice L]

/-- Pointwise join `A ∨ B = {x ⊔ y | x ∈ A, y ∈ B}` of two subsets of a lattice `L`. -/
def setSup (A B : Set L) : Set L :=
  Set.image2 (· ⊔ ·) A B

lemma setSup_def (A B : Set L) : setSup A B = Set.image2 (· ⊔ ·) A B := rfl

@[simp, grind =]
lemma mem_setSup_iff {A B : Set L} {z : L} :
    z ∈ setSup A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊔ y = z :=
  Set.mem_image2

lemma sup_mem_setSup {A B : Set L} {x y : L} (hx : x ∈ A) (hy : y ∈ B) :
    x ⊔ y ∈ setSup A B :=
  ⟨x, hx, y, hy, rfl⟩

lemma setSup_comm (A B : Set L) : setSup A B = setSup B A :=
  Set.image2_comm sup_comm

lemma setSup_assoc (A B C : Set L) : setSup (setSup A B) C = setSup A (setSup B C) :=
  Set.image2_assoc sup_assoc

@[simp]
lemma setSup_singleton_singleton (a b : L) : setSup ({a} : Set L) {b} = {a ⊔ b} :=
  Set.image2_singleton

@[simp]
lemma setSup_empty_left (B : Set L) : setSup (∅ : Set L) B = ∅ :=
  Set.image2_empty_left

@[simp]
lemma setSup_empty_right (A : Set L) : setSup A (∅ : Set L) = ∅ :=
  Set.image2_empty_right

lemma setSup_subset_setSup {A₁ A₂ B₁ B₂ : Set L} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setSup A₁ B₁ ⊆ setSup A₂ B₂ :=
  Set.image2_subset hA hB

/-- Pointwise meet `A ∧ B = {x ⊓ y | x ∈ A, y ∈ B}` of two subsets of a lattice `L`. -/
def setInf (A B : Set L) : Set L :=
  Set.image2 (· ⊓ ·) A B

lemma setInf_def (A B : Set L) : setInf A B = Set.image2 (· ⊓ ·) A B := rfl

@[simp, grind =]
lemma mem_setInf_iff {A B : Set L} {z : L} :
    z ∈ setInf A B ↔ ∃ x ∈ A, ∃ y ∈ B, x ⊓ y = z :=
  Set.mem_image2

lemma inf_mem_setInf {A B : Set L} {x y : L} (hx : x ∈ A) (hy : y ∈ B) :
    x ⊓ y ∈ setInf A B :=
  ⟨x, hx, y, hy, rfl⟩

lemma setInf_comm (A B : Set L) : setInf A B = setInf B A :=
  Set.image2_comm inf_comm

lemma setInf_assoc (A B C : Set L) : setInf (setInf A B) C = setInf A (setInf B C) :=
  Set.image2_assoc inf_assoc

@[simp]
lemma setInf_singleton_singleton (a b : L) : setInf ({a} : Set L) {b} = {a ⊓ b} :=
  Set.image2_singleton

@[simp]
lemma setInf_empty_left (B : Set L) : setInf (∅ : Set L) B = ∅ :=
  Set.image2_empty_left

@[simp]
lemma setInf_empty_right (A : Set L) : setInf A (∅ : Set L) = ∅ :=
  Set.image2_empty_right

lemma setInf_subset_setInf {A₁ A₂ B₁ B₂ : Set L} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setInf A₁ B₁ ⊆ setInf A₂ B₂ :=
  Set.image2_subset hA hB

end SetOperations

section Annihilators

variable {L : Type*} [Lattice L] [OrderBot L]

/-- The annihilator `{x ∈ L | ∀ y ∈ A, x ⊓ y = ⊥}` of a subset `A ⊆ L`. -/
def annihilator (A : Set L) : Set L :=
  {x : L | ∀ y ∈ A, x ⊓ y = ⊥}

lemma annihilator_def (A : Set L) : annihilator A = {x : L | ∀ y ∈ A, x ⊓ y = ⊥} := rfl

@[simp, grind =]
lemma mem_annihilator_iff {A : Set L} {x : L} :
    x ∈ annihilator A ↔ ∀ y ∈ A, x ⊓ y = ⊥ :=
  Iff.rfl

lemma bot_mem_annihilator (A : Set L) : (⊥ : L) ∈ annihilator A :=
  fun _ _ ↦ bot_inf_eq _

lemma isLowerSet_annihilator (A : Set L) : IsLowerSet (annihilator A) :=
  fun _ _ hxy hy z hz ↦ le_bot_iff.mp ((inf_le_inf_right z hxy).trans_eq (hy z hz))

lemma annihilator_anti {A B : Set L} (h : A ⊆ B) : annihilator B ⊆ annihilator A :=
  fun _ hx y hy ↦ hx y (h hy)

@[simp]
lemma annihilator_empty : annihilator (∅ : Set L) = Set.univ := by
  ext x; simp

@[simp]
lemma annihilator_singleton_bot : annihilator ({(⊥ : L)} : Set L) = Set.univ := by
  ext x; simp

/-- The set `A^0` of all maximal elements of the annihilator of `A`. -/
def maxAnn (A : Set L) : Set L :=
  {x : L | Maximal (· ∈ annihilator A) x}

lemma maxAnn_def (A : Set L) : maxAnn A = {x : L | Maximal (· ∈ annihilator A) x} := rfl

@[simp, grind =]
lemma mem_maxAnn_iff {A : Set L} {x : L} :
    x ∈ maxAnn A ↔ Maximal (· ∈ annihilator A) x :=
  Iff.rfl

lemma maxAnn_subset_annihilator (A : Set L) : maxAnn A ⊆ annihilator A :=
  fun _ hx ↦ hx.prop

lemma isAntichain_maxAnn (A : Set L) : IsAntichain (· ≤ ·) (maxAnn A) :=
  fun _ hx _ hy hne hle ↦ hne (hx.eq_of_le hy.prop hle)

/-- The maximal annihilator set `a^0 = ({a})^0` of an element `a : L`. -/
def elemAnn (a : L) : Set L :=
  maxAnn ({a} : Set L)

lemma elemAnn_def (a : L) : elemAnn a = maxAnn ({a} : Set L) := rfl

@[simp]
lemma maxAnn_singleton (a : L) : maxAnn ({a} : Set L) = elemAnn a := rfl

lemma mem_elemAnn_iff {a x : L} : x ∈ elemAnn a ↔ Maximal (· ∈ annihilator {a}) x :=
  Iff.rfl

lemma isAntichain_elemAnn (a : L) : IsAntichain (· ≤ ·) (elemAnn a) :=
  isAntichain_maxAnn {a}

/-- The double maximal annihilator `a^{00} = (a^0)^0` of an element `a : L`. -/
def elemDoubleAnn (a : L) : Set L :=
  maxAnn (elemAnn a)

lemma elemDoubleAnn_def (a : L) : elemDoubleAnn a = maxAnn (elemAnn a) := rfl

@[simp]
lemma maxAnn_elemAnn (a : L) : maxAnn (elemAnn a) = elemDoubleAnn a := rfl

lemma isAntichain_elemDoubleAnn (a : L) : IsAntichain (· ≤ ·) (elemDoubleAnn a) :=
  isAntichain_maxAnn (elemAnn a)

/-- Under ACC (`[WellFoundedGT L]`), every element of the annihilator of `A` lies below some
maximal annihilator in `maxAnn A`. -/
lemma exists_le_mem_maxAnn [WellFoundedGT L] {A : Set L} {x : L} (hx : x ∈ annihilator A) :
    ∃ m ∈ maxAnn A, x ≤ m := by
  obtain ⟨m, hxm, hm⟩ := exists_maximal_ge_of_wellFoundedGT (· ∈ annihilator A) x hx
  exact ⟨m, hm, hxm⟩

/-- Under ACC (`[WellFoundedGT L]`), `maxAnn A` is nonempty for every subset `A ⊆ L`. -/
lemma maxAnn_nonempty [WellFoundedGT L] (A : Set L) : (maxAnn A).Nonempty :=
  let ⟨m, hm, _⟩ := exists_le_mem_maxAnn (bot_mem_annihilator A)
  ⟨m, hm⟩

lemma elemAnn_nonempty [WellFoundedGT L] (a : L) : (elemAnn a).Nonempty :=
  maxAnn_nonempty {a}

lemma elemDoubleAnn_nonempty [WellFoundedGT L] (a : L) : (elemDoubleAnn a).Nonempty :=
  maxAnn_nonempty (elemAnn a)

end Annihilators

section BoundedAnnihilators

variable {L : Type*} [Lattice L] [BoundedOrder L]

@[simp]
lemma annihilator_singleton_top : annihilator ({(⊤ : L)} : Set L) = {⊥} := by
  ext x; simp

/-- The maximal annihilator set of `∅` in a bounded lattice is `{⊤}`. -/
@[simp, grind =]
lemma maxAnn_empty : maxAnn (∅ : Set L) = {(⊤ : L)} := by
  ext x
  simp only [mem_maxAnn_iff, annihilator_empty, Set.mem_univ, maximal_true, isMax_iff_eq_top,
    Set.mem_singleton_iff]

/-- The maximal annihilator set of `⊥` in a bounded lattice is `{⊤}`. -/
@[simp, grind =]
lemma elemAnn_bot : elemAnn (⊥ : L) = {(⊤ : L)} := by
  ext x
  simp only [mem_elemAnn_iff, annihilator_singleton_bot, Set.mem_univ, maximal_true,
    isMax_iff_eq_top, Set.mem_singleton_iff]

/-- The maximal annihilator set of `⊤` in a bounded lattice is `{⊥}`. -/
@[simp, grind =]
lemma elemAnn_top : elemAnn (⊤ : L) = {(⊥ : L)} := by
  ext x
  simp only [mem_elemAnn_iff, annihilator_singleton_top, Set.mem_singleton_iff, maximal_eq_iff]

/-- The double maximal annihilator of `⊥` in a bounded lattice is `{⊥}`. -/
@[simp, grind =]
lemma elemDoubleAnn_bot : elemDoubleAnn (⊥ : L) = {(⊥ : L)} := by
  rw [elemDoubleAnn_def, elemAnn_bot, maxAnn_singleton, elemAnn_top]

/-- The double maximal annihilator of `⊤` in a bounded lattice is `{⊤}`. -/
@[simp, grind =]
lemma elemDoubleAnn_top : elemDoubleAnn (⊤ : L) = {(⊤ : L)} := by
  rw [elemDoubleAnn_def, elemAnn_top, maxAnn_singleton, elemAnn_bot]

end BoundedAnnihilators

/-! ### Dense Elements, Sharp Elements, and Lattice Bridges -/

section DenseAndSharp

section OrderBotOnly

variable {L : Type*} [Lattice L] [OrderBot L]

/-- An element `a : L` is dense if `elemAnn a = {⊥}`. -/
def IsDenseElem (a : L) : Prop :=
  elemAnn a = {⊥}

lemma isDenseElem_def (a : L) : IsDenseElem a = (elemAnn a = {⊥}) := rfl

@[simp, grind =]
lemma isDenseElem_iff {a : L} : IsDenseElem a ↔ elemAnn a = {⊥} := Iff.rfl

/-- Characterization of dense elements via the full annihilator: `a` is dense iff
`annihilator {a} = {⊥}`. -/
lemma isDenseElem_iff_annihilator_eq_bot {a : L} :
    IsDenseElem a ↔ annihilator ({a} : Set L) = {⊥} := by
  refine ⟨fun h ↦ Set.Subset.antisymm (fun x hx ↦ ?_) (by simp), fun h ↦ ?_⟩
  · have hbot : (⊥ : L) ∈ elemAnn a := h ▸ Set.mem_singleton ⊥
    exact le_bot_iff.mp (hbot.2 hx bot_le)
  · ext x
    simp [elemAnn, maxAnn, h]

lemma IsDenseElem.inf_eq_bot_iff {a x : L} (ha : IsDenseElem a) : x ⊓ a = ⊥ ↔ x = ⊥ := by
  rw [isDenseElem_iff_annihilator_eq_bot] at ha
  refine ⟨fun h ↦ ?_, by rintro rfl; exact bot_inf_eq a⟩
  have hx : x ∈ annihilator ({a} : Set L) := fun y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy]; exact h
  rw [ha, Set.mem_singleton_iff] at hx
  exact hx

/-- Dense elements are upward closed (even without ACC). -/
lemma IsDenseElem.mono {a b : L} (hab : a ≤ b) (ha : IsDenseElem a) : IsDenseElem b := by
  rw [isDenseElem_iff_annihilator_eq_bot]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (by simp)
  have hxa : x ⊓ a = ⊥ := le_bot_iff.mp ((inf_le_inf_left x hab).trans_eq (hx b rfl))
  exact ha.inf_eq_bot_iff.mp hxa

/-- Dense elements are closed under binary meets (even without ACC). -/
lemma IsDenseElem.inf {a b : L} (ha : IsDenseElem a) (hb : IsDenseElem b) :
    IsDenseElem (a ⊓ b) := by
  rw [isDenseElem_iff_annihilator_eq_bot]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (by simp)
  have hxb : (x ⊓ a) ⊓ b = ⊥ := by rw [inf_assoc]; exact hx (a ⊓ b) rfl
  have hxa : x ⊓ a = ⊥ := hb.inf_eq_bot_iff.mp hxb
  exact ha.inf_eq_bot_iff.mp hxa

variable (L) in
/-- The set `D` of all dense elements of `L`. -/
def denseSet : Set L :=
  {a : L | IsDenseElem a}

variable (L) in
lemma denseSet_def : denseSet L = {a : L | IsDenseElem a} := rfl

@[simp, grind =]
lemma mem_denseSet_iff {a : L} : a ∈ denseSet L ↔ IsDenseElem a := Iff.rfl

/-- An element `a : L` is sharp if `elemDoubleAnn a = {a}`. -/
def IsSharpElem (a : L) : Prop :=
  elemDoubleAnn a = {a}

lemma isSharpElem_def (a : L) : IsSharpElem a = (elemDoubleAnn a = {a}) := rfl

@[simp, grind =]
lemma isSharpElem_iff {a : L} : IsSharpElem a ↔ elemDoubleAnn a = {a} := Iff.rfl

variable (L) in
/-- The set `S` of all sharp elements of `L`. -/
def sharpSet : Set L :=
  {a : L | IsSharpElem a}

variable (L) in
lemma sharpSet_def : sharpSet L = {a : L | IsSharpElem a} := rfl

@[simp, grind =]
lemma mem_sharpSet_iff {a : L} : a ∈ sharpSet L ↔ IsSharpElem a := Iff.rfl

end OrderBotOnly

section Bounded

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Under ACC (`[WellFoundedGT L]`), `a` is dense iff `elemDoubleAnn a = {⊤}`. -/
lemma isDenseElem_iff_elemDoubleAnn_eq_top [WellFoundedGT L] {a : L} :
    IsDenseElem a ↔ elemDoubleAnn a = {⊤} := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [elemDoubleAnn_def, isDenseElem_iff.mp h, maxAnn_singleton, elemAnn_bot]
  · obtain ⟨b, hb⟩ := elemAnn_nonempty a
    have htop : (⊤ : L) ∈ elemDoubleAnn a := h ▸ Set.mem_singleton ⊤
    have hbot : b = ⊥ := by
      have := (maxAnn_subset_annihilator (elemAnn a) htop) b hb
      simpa using this
    refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
    · have htop' : (⊤ : L) ∈ elemDoubleAnn a := h ▸ Set.mem_singleton ⊤
      have hxb := (maxAnn_subset_annihilator (elemAnn a) htop') x hx
      simpa using hxb
    · rintro x rfl
      exact hbot ▸ hb

lemma mem_denseSet_iff_elemDoubleAnn_eq_top [WellFoundedGT L] {a : L} :
    a ∈ denseSet L ↔ elemDoubleAnn a = {⊤} :=
  isDenseElem_iff_elemDoubleAnn_eq_top

/-- The top element `⊤` is dense in every bounded lattice. -/
lemma isDenseElem_top : IsDenseElem (⊤ : L) :=
  elemAnn_top

lemma top_mem_denseSet : (⊤ : L) ∈ denseSet L :=
  isDenseElem_top

/-- The bottom element `⊥` is sharp in every bounded lattice. -/
lemma isSharpElem_bot : IsSharpElem (⊥ : L) :=
  elemDoubleAnn_bot

/-- The top element `⊤` is sharp in every bounded lattice. -/
lemma isSharpElem_top : IsSharpElem (⊤ : L) :=
  elemDoubleAnn_top

lemma bot_mem_sharpSet : (⊥ : L) ∈ sharpSet L :=
  isSharpElem_bot

lemma top_mem_sharpSet : (⊤ : L) ∈ sharpSet L :=
  isSharpElem_top

/-- The intersection of `denseSet L` and `sharpSet L` in a bounded lattice is `{⊤}`. -/
lemma denseSet_inter_sharpSet : denseSet L ∩ sharpSet L = {(⊤ : L)} := by
  ext a
  refine ⟨fun ⟨haD, haS⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [mem_denseSet_iff, isDenseElem_iff] at haD
    rw [mem_sharpSet_iff, isSharpElem_iff, elemDoubleAnn_def, haD, maxAnn_singleton,
      elemAnn_bot] at haS
    exact (Set.singleton_eq_singleton_iff.mp haS).symm
  · rw [Set.mem_singleton_iff.mp h]
    exact ⟨top_mem_denseSet, top_mem_sharpSet⟩

end Bounded

/-- In a complete distributive lattice, every element has a greatest annihilator, namely
`⨆ x ∈ annihilator {a}, x`. -/
lemma isGreatest_annihilator_sSup {L : Type*} [CompleteDistribLattice L] (a : L) :
    IsGreatest (annihilator ({a} : Set L)) (⨆ x ∈ annihilator ({a} : Set L), x) := by
  refine ⟨fun y hy ↦ ?_, fun x hx ↦ le_iSup₂ (f := fun x _ ↦ x) x hx⟩
  rw [Set.mem_singleton_iff.mp hy, iSup₂_inf_eq]
  simp only [iSup_eq_bot]
  intro x hx
  exact hx a rfl

/-- In a complete distributive lattice, `elemAnn a` is `{⨆ x ∈ annihilator {a}, x}`. -/
lemma elemAnn_eq_singleton_sSup {L : Type*} [CompleteDistribLattice L] (a : L) :
    elemAnn a = {⨆ x ∈ annihilator ({a} : Set L), x} := by
  have hg := isGreatest_annihilator_sSup a
  ext x
  rw [mem_elemAnn_iff, Set.mem_singleton_iff]
  exact maximal_iff_eq hg.1 fun y hy ↦ hg.2 hy

/-- In any pseudocomplemented lattice, `elemAnn x = {xᶜ}`. -/
@[simp]
lemma elemAnn_eq_singleton_compl {L : Type*} [ComplPseudocomplementedLattice L] (x : L) :
    elemAnn x = {xᶜ} := by
  ext y
  rw [mem_elemAnn_iff, Set.mem_singleton_iff]
  refine maximal_iff_eq (fun z hz ↦ ?_) (fun z hz ↦ ?_)
  · rw [Set.mem_singleton_iff.mp hz]
    exact ComplPseudocomplementedLattice.compl_inf_eq_bot x
  · rw [← ComplPseudocomplementedLattice.inf_eq_bot_iff, inf_comm]
    exact hz x rfl

/-- In any pseudocomplemented lattice, `elemDoubleAnn x = {xᶜᶜ}`. -/
@[simp]
lemma elemDoubleAnn_eq_singleton_compl_compl {L : Type*} [ComplPseudocomplementedLattice L]
    (x : L) : elemDoubleAnn x = {xᶜᶜ} := by
  rw [elemDoubleAnn_def, elemAnn_eq_singleton_compl, maxAnn_singleton,
    elemAnn_eq_singleton_compl]

end DenseAndSharp

/-! ### Binary Set Relations, Polar Operators, and Closure Systems -/

section Relations

variable {L : Type*} [Lattice L]

/-- Strong set order `A ≤ B` meaning `∀ x ∈ A, ∀ y ∈ B, x ≤ y`. -/
def SetLe (A B : Set L) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x ≤ y

lemma setLe_def (A B : Set L) : SetLe A B = (∀ x ∈ A, ∀ y ∈ B, x ≤ y) := rfl

@[simp, grind =]
lemma setLe_iff {A B : Set L} : SetLe A B ↔ ∀ x ∈ A, ∀ y ∈ B, x ≤ y := Iff.rfl

/-- Upper preorder `A ≤_1 B` on subsets: `∀ x ∈ A, ∃ y ∈ B, x ≤ y`. -/
def SetLeOne (A B : Set L) : Prop :=
  ∀ x ∈ A, ∃ y ∈ B, x ≤ y

lemma setLeOne_def (A B : Set L) : SetLeOne A B = (∀ x ∈ A, ∃ y ∈ B, x ≤ y) := rfl

@[simp, grind =]
lemma setLeOne_iff {A B : Set L} : SetLeOne A B ↔ ∀ x ∈ A, ∃ y ∈ B, x ≤ y := Iff.rfl

lemma setLeOne_refl (A : Set L) : SetLeOne A A :=
  fun x hx ↦ ⟨x, hx, le_rfl⟩

lemma setLeOne_trans {A B C : Set L} (hAB : SetLeOne A B) (hBC : SetLeOne B C) :
    SetLeOne A C := by
  intro x hx
  obtain ⟨y, hy, hxy⟩ := hAB x hx
  obtain ⟨z, hz, hyz⟩ := hBC y hy
  exact ⟨z, hz, hxy.trans hyz⟩

lemma setLeOne_of_subset {A B : Set L} (h : A ⊆ B) : SetLeOne A B :=
  fun x hx ↦ ⟨x, h hx, le_rfl⟩

lemma setLeOne_setInf_of_setLeOne {A₁ A₂ B₁ B₂ : Set L}
    (hA : SetLeOne A₁ A₂) (hB : SetLeOne B₁ B₂) :
    SetLeOne (setInf A₁ B₁) (setInf A₂ B₂) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x', hx', hxx'⟩ := hA x hx
  obtain ⟨y', hy', hyy'⟩ := hB y hy
  exact ⟨x' ⊓ y', inf_mem_setInf hx' hy', inf_le_inf hxx' hyy'⟩

lemma setLeOne_setSup_of_setLeOne {A₁ A₂ B₁ B₂ : Set L}
    (hA : SetLeOne A₁ A₂) (hB : SetLeOne B₁ B₂) :
    SetLeOne (setSup A₁ B₁) (setSup A₂ B₂) := by
  rintro z ⟨x, hx, y, hy, rfl⟩
  obtain ⟨x', hx', hxx'⟩ := hA x hx
  obtain ⟨y', hy', hyy'⟩ := hB y hy
  exact ⟨x' ⊔ y', sup_mem_setSup hx' hy', sup_le_sup hxx' hyy'⟩

/-- Lower preorder `A ≤_2 B` on subsets: `∀ y ∈ B, ∃ x ∈ A, x ≤ y`. -/
def SetLeTwo (A B : Set L) : Prop :=
  ∀ y ∈ B, ∃ x ∈ A, x ≤ y

lemma setLeTwo_def (A B : Set L) : SetLeTwo A B = (∀ y ∈ B, ∃ x ∈ A, x ≤ y) := rfl

@[simp, grind =]
lemma setLeTwo_iff {A B : Set L} : SetLeTwo A B ↔ ∀ y ∈ B, ∃ x ∈ A, x ≤ y := Iff.rfl

lemma setLeTwo_refl (A : Set L) : SetLeTwo A A :=
  fun y hy ↦ ⟨y, hy, le_rfl⟩

lemma setLeTwo_trans {A B C : Set L} (hAB : SetLeTwo A B) (hBC : SetLeTwo B C) :
    SetLeTwo A C := by
  intro z hz
  obtain ⟨y, hy, hyz⟩ := hBC z hz
  obtain ⟨x, hx, hxy⟩ := hAB y hy
  exact ⟨x, hx, hxy.trans hyz⟩

/-- Equivalence `A =_1 B` induced by `≤_1`: `SetLeOne A B ∧ SetLeOne B A`. -/
def SetEqOne (A B : Set L) : Prop :=
  SetLeOne A B ∧ SetLeOne B A

lemma setEqOne_def (A B : Set L) : SetEqOne A B = (SetLeOne A B ∧ SetLeOne B A) := rfl

@[simp, grind =]
lemma setEqOne_iff {A B : Set L} : SetEqOne A B ↔ SetLeOne A B ∧ SetLeOne B A := Iff.rfl

lemma setEqOne_refl (A : Set L) : SetEqOne A A :=
  ⟨setLeOne_refl A, setLeOne_refl A⟩

lemma setEqOne_symm {A B : Set L} (h : SetEqOne A B) : SetEqOne B A :=
  ⟨h.2, h.1⟩

lemma setEqOne_trans {A B C : Set L} (hAB : SetEqOne A B) (hBC : SetEqOne B C) :
    SetEqOne A C :=
  ⟨setLeOne_trans hAB.1 hBC.1, setLeOne_trans hBC.2 hAB.2⟩

end Relations

section Polars

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- The polar operator `\overline{A} = {x ∈ L | ∀ y ∈ A, ⊤ ∈ x^{00} ∨ y^{00}}`. -/
def polarBar (A : Set L) : Set L :=
  {x : L | ∀ y ∈ A, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)}

lemma polarBar_def (A : Set L) :
    polarBar A = {x : L | ∀ y ∈ A, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y)} :=
  rfl

@[simp, grind =]
lemma mem_polarBar_iff {A : Set L} {x : L} :
    x ∈ polarBar A ↔ ∀ y ∈ A, (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn y) :=
  Iff.rfl

/-- The element polar `\overline{a} = \overline{\{a\}}`. -/
def elemPolarBar (a : L) : Set L :=
  polarBar ({a} : Set L)

lemma elemPolarBar_def (a : L) : elemPolarBar a = polarBar ({a} : Set L) := rfl

@[simp]
lemma polarBar_singleton (a : L) : polarBar ({a} : Set L) = elemPolarBar a := rfl

lemma mem_elemPolarBar_iff {a x : L} :
    x ∈ elemPolarBar a ↔ (⊤ : L) ∈ setSup (elemDoubleAnn x) (elemDoubleAnn a) := by
  rw [elemPolarBar_def, mem_polarBar_iff]
  simp

/-- The `D`-polar operator `A^D = {x ∈ L | ∀ y ∈ A, x ⊔ y ∈ denseSet L}`. -/
def polarD (A : Set L) : Set L :=
  {x : L | ∀ y ∈ A, x ⊔ y ∈ denseSet L}

lemma polarD_def (A : Set L) : polarD A = {x : L | ∀ y ∈ A, x ⊔ y ∈ denseSet L} := rfl

@[simp, grind =]
lemma mem_polarD_iff {A : Set L} {x : L} :
    x ∈ polarD A ↔ ∀ y ∈ A, x ⊔ y ∈ denseSet L :=
  Iff.rfl

/-- The element `D`-polar `a^D = \{a\}^D`. -/
def elemPolarD (a : L) : Set L :=
  polarD ({a} : Set L)

lemma elemPolarD_def (a : L) : elemPolarD a = polarD ({a} : Set L) := rfl

@[simp]
lemma polarD_singleton (a : L) : polarD ({a} : Set L) = elemPolarD a := rfl

lemma mem_elemPolarD_iff {a x : L} : x ∈ elemPolarD a ↔ x ⊔ a ∈ denseSet L := by
  rw [elemPolarD_def, mem_polarD_iff]
  simp

/-- A subset `A ⊆ L` is closed if `\overline{\overline{A}} = A`. -/
def IsClosedSet (A : Set L) : Prop :=
  polarBar (polarBar A) = A

lemma isClosedSet_def (A : Set L) : IsClosedSet A = (polarBar (polarBar A) = A) := rfl

@[simp, grind =]
lemma isClosedSet_iff {A : Set L} : IsClosedSet A ↔ polarBar (polarBar A) = A := Iff.rfl

/-- Under ACC (`[WellFoundedGT L]`), `elemPolarBar ⊥` equals `denseSet L`. -/
@[simp]
lemma elemPolarBar_bot [WellFoundedGT L] : elemPolarBar (⊥ : L) = denseSet L := by
  ext x
  rw [mem_elemPolarBar_iff, elemDoubleAnn_bot, mem_setSup_iff,
    mem_denseSet_iff_elemDoubleAnn_eq_top]
  refine ⟨fun ⟨u, hu, v, hv, huv⟩ ↦ ?_, fun hx ↦ ⟨⊤, hx ▸ rfl, ⊥, rfl, by simp⟩⟩
  rw [Set.mem_singleton_iff.mp hv, sup_bot_eq] at huv
  subst huv
  ext z
  exact ⟨fun hz ↦ Set.mem_singleton_iff.mpr ((isAntichain_elemDoubleAnn x).eq hz hu le_top),
    fun hz ↦ Set.mem_singleton_iff.mp hz ▸ hu⟩

/-- Under ACC (`[WellFoundedGT L]`), `elemPolarBar ⊤` equals `Set.univ`. -/
@[simp]
lemma elemPolarBar_top [WellFoundedGT L] : elemPolarBar (⊤ : L) = Set.univ := by
  ext x
  simp only [mem_elemPolarBar_iff, elemDoubleAnn_top, mem_setSup_iff, Set.mem_singleton_iff,
    exists_eq_left, sup_top_eq, Set.mem_univ, iff_true]
  obtain ⟨u, hu⟩ := elemDoubleAnn_nonempty x
  exact ⟨u, hu, trivial⟩

/-- The polar `polarBar ∅` equals `Set.univ`. -/
@[simp]
lemma polarBar_empty : polarBar (∅ : Set L) = Set.univ := by
  ext x; simp

/-- Under ACC (`[WellFoundedGT L]`), the polar of `denseSet L` equals `Set.univ`. -/
lemma polarBar_denseSet [WellFoundedGT L] : polarBar (denseSet L) = Set.univ := by
  ext x
  simp only [mem_polarBar_iff, Set.mem_univ, iff_true]
  intro y hy
  rw [mem_denseSet_iff_elemDoubleAnn_eq_top.mp hy]
  obtain ⟨u, hu⟩ := elemDoubleAnn_nonempty x
  exact ⟨u, hu, ⊤, rfl, sup_top_eq u⟩

/-- Under ACC (`[WellFoundedGT L]`), the polar of `Set.univ` equals `denseSet L`. -/
lemma polarBar_univ [WellFoundedGT L] : polarBar (Set.univ : Set L) = denseSet L := by
  ext x
  refine ⟨fun hx ↦ ?_, fun hx y _ ↦ ?_⟩
  · rw [← elemPolarBar_bot, mem_elemPolarBar_iff]
    exact hx ⊥ (Set.mem_univ ⊥)
  · rw [mem_denseSet_iff_elemDoubleAnn_eq_top.mp hx]
    obtain ⟨v, hv⟩ := elemDoubleAnn_nonempty y
    exact ⟨⊤, rfl, v, hv, top_sup_eq v⟩

lemma polarBar_anti {A B : Set L} (h : A ⊆ B) : polarBar B ⊆ polarBar A :=
  fun _ hx y hy ↦ hx y (h hy)

lemma subset_polarBar_iff {A B : Set L} : A ⊆ polarBar B ↔ B ⊆ polarBar A := by
  refine ⟨fun h y hy x hx ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [setSup_comm]
    exact h hx y hy
  · rw [setSup_comm]
    exact h hy x hx

lemma subset_polarBar_polarBar (A : Set L) : A ⊆ polarBar (polarBar A) :=
  subset_polarBar_iff.mp Set.Subset.rfl

@[simp]
lemma polarBar_polarBar_polarBar (A : Set L) : polarBar (polarBar (polarBar A)) = polarBar A :=
  Set.Subset.antisymm (polarBar_anti (subset_polarBar_polarBar A))
    (subset_polarBar_polarBar (polarBar A))

/-- The antitone Galois connection induced by `polarBar` on `Set L`. -/
lemma polarBar_gc :
    GaloisConnection (fun A : Set L ↦ OrderDual.toDual (polarBar A))
      (fun B : (Set L)ᵒᵈ ↦ polarBar (OrderDual.ofDual B)) :=
  fun _ _ ↦ subset_polarBar_iff

/-- Closure operator `A ↦ \overline{\overline{A}}` on `Set L`. -/
def polarBarClosureOperator : ClosureOperator (Set L) where
  toFun A := polarBar (polarBar A)
  monotone' _ _ h := polarBar_anti (polarBar_anti h)
  le_closure' := subset_polarBar_polarBar
  idempotent' _ := by rw [polarBar_polarBar_polarBar]
  IsClosed := IsClosedSet
  isClosed_iff := Iff.rfl

/-- Any intersection of `polarBar`-closed subsets of `L` is `polarBar`-closed. -/
lemma isClosedSet_sInter {S : Set (Set L)} (hS : ∀ A ∈ S, IsClosedSet A) :
    IsClosedSet (⋂₀ S) :=
  (polarBarClosureOperator (L := L)).sInf_isClosed hS

lemma isClosedSet_polarBar (A : Set L) : IsClosedSet (polarBar A) :=
  polarBar_polarBar_polarBar A

lemma isClosedSet_univ : IsClosedSet (Set.univ : Set L) :=
  Set.Subset.antisymm (Set.subset_univ _) (subset_polarBar_polarBar _)

lemma isClosedSet_denseSet [WellFoundedGT L] : IsClosedSet (denseSet L) := by
  rw [isClosedSet_iff, polarBar_denseSet, polarBar_univ]

/-- The complete lattice of `polarBar`-closed subsets of `L`. -/
instance instCompleteLatticeCloseds : CompleteLattice {A : Set L // IsClosedSet A} :=
  (polarBarClosureOperator (L := L)).gi.liftCompleteLattice

lemma bot_closeds_eq_denseSet [WellFoundedGT L] :
    ((⊥ : {A : Set L // IsClosedSet A}) : Set L) = denseSet L := by
  change polarBar (polarBar (∅ : Set L)) = denseSet L
  rw [polarBar_empty, polarBar_univ]

lemma top_closeds_eq_univ :
    ((⊤ : {A : Set L // IsClosedSet A}) : Set L) = Set.univ := rfl

lemma polarD_anti {A B : Set L} (h : A ⊆ B) : polarD B ⊆ polarD A :=
  fun _ hx y hy ↦ hx y (h hy)

lemma subset_polarD_iff {A B : Set L} : A ⊆ polarD B ↔ B ⊆ polarD A := by
  refine ⟨fun h y hy x hx ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · rw [sup_comm]
    exact h hx y hy
  · rw [sup_comm]
    exact h hy x hx

lemma subset_polarD_polarD (A : Set L) : A ⊆ polarD (polarD A) :=
  subset_polarD_iff.mp Set.Subset.rfl

@[simp]
lemma polarD_polarD_polarD (A : Set L) : polarD (polarD (polarD A)) = polarD A :=
  Set.Subset.antisymm (polarD_anti (subset_polarD_polarD A))
    (subset_polarD_polarD (polarD A))

/-- The antitone Galois connection induced by `polarD` on `Set L`. -/
lemma polarD_gc :
    GaloisConnection (fun A : Set L ↦ OrderDual.toDual (polarD A))
      (fun B : (Set L)ᵒᵈ ↦ polarD (OrderDual.ofDual B)) :=
  fun _ _ ↦ subset_polarD_iff

/-- Closure operator `A ↦ A^{DD}` on `Set L`. -/
def polarDClosureOperator : ClosureOperator (Set L) where
  toFun A := polarD (polarD A)
  monotone' _ _ h := polarD_anti (polarD_anti h)
  le_closure' := subset_polarD_polarD
  idempotent' _ := by rw [polarD_polarD_polarD]

end Polars

/-! ### Filters and D-Filters -/

section FiltersBasics

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Every filter of a finite bounded lattice is principal. -/
lemma isPrincipal_of_finite [Finite L] (F : Order.PFilter L) : F.IsPrincipal := by
  classical
  let s : Finset L := (F : Set L).toFinite.toFinset
  refine ⟨s.inf id, SetLike.ext' ?_⟩
  ext x
  simp only [SetLike.mem_coe, Order.PFilter.mem_principal]
  refine ⟨fun hx ↦ Finset.inf_le (f := id) ((Set.Finite.mem_toFinset _).mpr hx), fun hle ↦ ?_⟩
  have hinf : s.inf id ∈ F := by
    change OrderDual.toDual (s.inf id) ∈ F.dual
    have hs : ∀ i ∈ s, OrderDual.toDual i ∈ F.dual :=
      fun i hi ↦ (Set.Finite.mem_toFinset _).mp hi
    exact (Order.Ideal.finsetSup_mem_iff F.dual).mpr hs
  exact F.mem_of_le hle hinf

/-- A filter `F : Order.PFilter L` is a `D`-filter if it contains `denseSet L`. -/
def IsDFilter (F : Order.PFilter L) : Prop :=
  denseSet L ⊆ (F : Set L)

lemma isDFilter_def (F : Order.PFilter L) : IsDFilter F = (denseSet L ⊆ (F : Set L)) := rfl

@[simp, grind =]
lemma isDFilter_iff {F : Order.PFilter L} : IsDFilter F ↔ denseSet L ⊆ (F : Set L) := Iff.rfl

lemma isDFilter_top : IsDFilter (⊤ : Order.PFilter L) := by
  simp [IsDFilter]

lemma isDFilter_inf {F G : Order.PFilter L} (hF : IsDFilter F) (hG : IsDFilter G) :
    IsDFilter (F ⊓ G) := by
  intro x hx
  exact ⟨hF hx, hG hx⟩

lemma isDFilter_sup_left {F G : Order.PFilter L} (hF : IsDFilter F) :
    IsDFilter (F ⊔ G) :=
  hF.trans (le_sup_left : F ≤ F ⊔ G)

lemma isDFilter_sup_right {F G : Order.PFilter L} (hG : IsDFilter G) :
    IsDFilter (F ⊔ G) :=
  hG.trans (le_sup_right : G ≤ F ⊔ G)

lemma isDFilter_sInf {S : Set (Order.PFilter L)} (hS : ∀ F ∈ S, IsDFilter F) :
    IsDFilter (sInf S) := by
  intro x hx
  rw [SetLike.mem_coe, Order.PFilter.mem_sInf]
  exact fun F hF ↦ hS F hF hx

lemma isDFilter_sSup_of_nonempty {S : Set (Order.PFilter L)} (hne : S.Nonempty)
    (hS : ∀ F ∈ S, IsDFilter F) : IsDFilter (sSup S) := by
  obtain ⟨F, hF⟩ := hne
  exact (hS F hF).trans (le_sSup hF)

lemma polarD_principal_eq_elemPolarD (x : L) :
    polarD (Order.PFilter.principal x : Set L) = elemPolarD x := by
  ext y
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hz]
    exact h x (Order.PFilter.mem_principal.mpr le_rfl)
  · rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hz
    have hxy : y ⊔ x ∈ denseSet L := h x rfl
    exact IsDenseElem.mono (sup_le_sup_left hz y) hxy

end FiltersBasics

/-! ### Calculus of Maximal Annihilators -/

section Theorem22

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Part (i), set form: every element of `A` is disjoint from every element of `maxAnn A`. -/
lemma inf_eq_bot_of_mem_maxAnn {A : Set L} {a b : L} (ha : a ∈ A) (hb : b ∈ maxAnn A) :
    a ⊓ b = ⊥ :=
  inf_comm (a := b) (b := a) ▸ (maxAnn_subset_annihilator A hb a ha)

lemma setInf_maxAnn_subset_bot (A : Set L) : setInf A (maxAnn A) ⊆ {(⊥ : L)} := by
  rintro z ⟨a, ha, b, hb, rfl⟩
  exact Set.mem_singleton_iff.mpr (inf_eq_bot_of_mem_maxAnn ha hb)

/-- Part (i), element form: `x ⊓ b = ⊥` for every `b ∈ elemAnn x`. -/
lemma inf_eq_bot_of_mem_elemAnn {x b : L} (hb : b ∈ elemAnn x) : x ⊓ b = ⊥ :=
  inf_eq_bot_of_mem_maxAnn (Set.mem_singleton x) hb

lemma setInf_singleton_elemAnn [WellFoundedGT L] (x : L) :
    setInf ({x} : Set L) (elemAnn x) = {⊥} := by
  refine Set.Subset.antisymm (setInf_maxAnn_subset_bot {x}) ?_
  obtain ⟨b, hb⟩ := elemAnn_nonempty x
  rintro _ rfl
  exact ⟨x, rfl, b, hb, inf_eq_bot_of_mem_elemAnn hb⟩

/-- Part (ii), set form: if `a ⊓ b = ⊥` for all `a ∈ A` and `b ∈ B`, then `A ≤_1 maxAnn B`. -/
lemma setLeOne_maxAnn_of_forall_inf_eq_bot [WellFoundedGT L] {A B : Set L}
    (h : ∀ a ∈ A, ∀ b ∈ B, a ⊓ b = ⊥) : SetLeOne A (maxAnn B) :=
  fun a ha ↦ exists_le_mem_maxAnn (fun b hb ↦ h a ha b hb)

/-- Part (ii), element form: `x ⊓ y = ⊥` implies `{x} ≤_1 elemAnn y`. -/
lemma setLeOne_elemAnn_of_inf_eq_bot [WellFoundedGT L] {x y : L} (h : x ⊓ y = ⊥) :
    SetLeOne ({x} : Set L) (elemAnn y) :=
  setLeOne_maxAnn_of_forall_inf_eq_bot fun a ha b hb ↦ by
    rw [Set.mem_singleton_iff.mp ha, Set.mem_singleton_iff.mp hb]; exact h

/-- Part (iii), set form: `A ≤_1 maxAnn (maxAnn A)`. -/
lemma setLeOne_maxAnn_maxAnn [WellFoundedGT L] (A : Set L) :
    SetLeOne A (maxAnn (maxAnn A)) :=
  setLeOne_maxAnn_of_forall_inf_eq_bot fun _ ha _ hb ↦ inf_eq_bot_of_mem_maxAnn ha hb

/-- Part (iii), element form: `{x} ≤_1 elemDoubleAnn x`. -/
lemma setLeOne_elemDoubleAnn [WellFoundedGT L] (x : L) :
    SetLeOne ({x} : Set L) (elemDoubleAnn x) :=
  setLeOne_maxAnn_maxAnn {x}

/-- Part (iv), set form: `A ≤_1 B` implies `maxAnn B ≤_1 maxAnn A`. -/
lemma maxAnn_setLeOne_maxAnn_of_setLeOne [WellFoundedGT L] {A B : Set L}
    (h : SetLeOne A B) : SetLeOne (maxAnn B) (maxAnn A) := by
  refine setLeOne_maxAnn_of_forall_inf_eq_bot fun x hx a ha ↦ ?_
  obtain ⟨b, hb, hab⟩ := h a ha
  exact le_bot_iff.mp ((inf_le_inf_left x hab).trans_eq (maxAnn_subset_annihilator B hx b hb))

/-- Part (iv), element form: `x ≤ y` implies `elemAnn y ≤_1 elemAnn x`. -/
lemma elemAnn_setLeOne_elemAnn_of_le [WellFoundedGT L] {x y : L} (h : x ≤ y) :
    SetLeOne (elemAnn y) (elemAnn x) :=
  maxAnn_setLeOne_maxAnn_of_setLeOne fun _ ha ↦ ⟨y, rfl, (Set.mem_singleton_iff.mp ha) ▸ h⟩

lemma elemDoubleAnn_setLeOne_elemDoubleAnn_of_le [WellFoundedGT L] {x y : L} (h : x ≤ y) :
    SetLeOne (elemDoubleAnn x) (elemDoubleAnn y) :=
  maxAnn_setLeOne_maxAnn_of_setLeOne (elemAnn_setLeOne_elemAnn_of_le h)

lemma polarBar_principal_eq_elemPolarBar [WellFoundedGT L] (x : L) :
    polarBar (Order.PFilter.principal x : Set L) = elemPolarBar x := by
  ext y
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ ?_⟩
  · rw [Set.mem_singleton_iff.mp hz]
    exact h x (Order.PFilter.mem_principal.mpr le_rfl)
  · rw [SetLike.mem_coe, Order.PFilter.mem_principal] at hz
    obtain ⟨u, hu, v, hv, huv⟩ := h x rfl
    obtain ⟨w, hw, hvw⟩ := elemDoubleAnn_setLeOne_elemDoubleAnn_of_le hz v hv
    refine ⟨u, hu, w, hw, top_unique ?_⟩
    exact huv.symm.trans_le (sup_le_sup_left hvw u)

/-- Part (v), set form: `A ≤_1 maxAnn B ↔ B ≤_1 maxAnn A`. -/
lemma setLeOne_maxAnn_iff [WellFoundedGT L] {A B : Set L} :
    SetLeOne A (maxAnn B) ↔ SetLeOne B (maxAnn A) :=
  ⟨fun h ↦ setLeOne_trans (setLeOne_maxAnn_maxAnn B) (maxAnn_setLeOne_maxAnn_of_setLeOne h),
   fun h ↦ setLeOne_trans (setLeOne_maxAnn_maxAnn A) (maxAnn_setLeOne_maxAnn_of_setLeOne h)⟩

/-- Part (v), element form: `{x} ≤_1 elemAnn y ↔ {y} ≤_1 elemAnn x`. -/
lemma setLeOne_elemAnn_iff [WellFoundedGT L] {x y : L} :
    SetLeOne ({x} : Set L) (elemAnn y) ↔ SetLeOne ({y} : Set L) (elemAnn x) :=
  setLeOne_maxAnn_iff

omit [BoundedOrder L] in
/-- Part (vi), repaired general antichain form: if `B` is an antichain and `{a} =_1 B`, then
`{a} = B`. -/
lemma singleton_eq_of_setEqOne_of_isAntichain {a : L} {B : Set L}
    (hB : IsAntichain (· ≤ ·) B) (h : SetEqOne ({a} : Set L) B) : ({a} : Set L) = B := by
  obtain ⟨c, hc, hac⟩ := h.1 a rfl
  ext b
  rw [Set.mem_singleton_iff]
  refine ⟨fun hba ↦ ?_, fun hb ↦ ?_⟩
  · rw [hba]
    have hca : c ≤ a := by
      obtain ⟨x, hx, hcx⟩ := h.2 c hc
      rwa [Set.mem_singleton_iff.mp hx] at hcx
    exact (hac.antisymm hca).symm ▸ hc
  · obtain ⟨x, hx, hbx⟩ := h.2 b hb
    rw [Set.mem_singleton_iff.mp hx] at hbx
    have hbc : b = c := hB.eq hb hc (hbx.trans hac)
    exact hbx.antisymm (hbc ▸ hac)

/-- Part (vi) as proved in the source paper for `maxAnn B`: `{a} =_1 maxAnn B` implies
`{a} = maxAnn B`. -/
lemma singleton_eq_maxAnn_of_setEqOne {a : L} {B : Set L}
    (h : SetEqOne ({a} : Set L) (maxAnn B)) : ({a} : Set L) = maxAnn B :=
  singleton_eq_of_setEqOne_of_isAntichain (isAntichain_maxAnn B) h

/-- Counterexample showing Part (vi) fails without assuming `B` is an antichain: on `Bool`,
`{true} =_1 {false, true}` yet `{true} ≠ {false, true}`. -/
theorem not_forall_singleton_eq_of_setEqOne :
    ¬ ∀ (a : Bool) (B : Set Bool), SetEqOne ({a} : Set Bool) B → ({a} : Set Bool) = B := by
  intro h
  have hEq : SetEqOne ({true} : Set Bool) {false, true} := by
    refine ⟨fun x hx ↦ ⟨true, Or.inr rfl, ?_⟩, fun y _ ↦ ⟨true, rfl, Bool.le_true y⟩⟩
    rw [Set.mem_singleton_iff.mp hx]
  have hset := h true {false, true} hEq
  have hf : false ∈ ({true} : Set Bool) := hset ▸ Or.inl rfl
  simp at hf

omit [BoundedOrder L] in
lemma eq_of_setEqOne_of_isAntichain {A B : Set L}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B) (h : SetEqOne A B) :
    A = B := by
  refine Set.Subset.antisymm (fun b hb ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨c, hc, hbc⟩ := h.1 b hb
    obtain ⟨d, hd, hcd⟩ := h.2 c hc
    obtain rfl : b = d := hA.eq hb hd (hbc.trans hcd)
    exact (hbc.antisymm hcd) ▸ hc
  · obtain ⟨c, hc, hbc⟩ := h.2 b hb
    obtain ⟨d, hd, hcd⟩ := h.1 c hc
    obtain rfl : b = d := hB.eq hb hd (hbc.trans hcd)
    exact (hbc.antisymm hcd) ▸ hc

/-- Part (vii): `maxAnn A =_1 maxAnn B` implies `maxAnn A = maxAnn B`. -/
lemma maxAnn_eq_maxAnn_of_setEqOne {A B : Set L}
    (h : SetEqOne (maxAnn A) (maxAnn B)) : maxAnn A = maxAnn B :=
  eq_of_setEqOne_of_isAntichain (isAntichain_maxAnn A) (isAntichain_maxAnn B) h

/-- Part (viii), set form: `maxAnn (maxAnn (maxAnn A)) = maxAnn A`. -/
@[simp]
lemma maxAnn_maxAnn_maxAnn [WellFoundedGT L] (A : Set L) :
    maxAnn (maxAnn (maxAnn A)) = maxAnn A :=
  maxAnn_eq_maxAnn_of_setEqOne
    ⟨maxAnn_setLeOne_maxAnn_of_setLeOne (setLeOne_maxAnn_maxAnn A),
     setLeOne_maxAnn_maxAnn (maxAnn A)⟩

/-- Part (viii), element form: `maxAnn (elemDoubleAnn x) = elemAnn x`. -/
@[simp]
lemma maxAnn_elemDoubleAnn [WellFoundedGT L] (x : L) :
    maxAnn (elemDoubleAnn x) = elemAnn x :=
  maxAnn_maxAnn_maxAnn {x}

/-- Part (ix), repaired set form: if `A` and `B` are nonempty, then
`maxAnn (setSup A B) ≤_1 setInf (maxAnn A) (maxAnn B)`. -/
lemma maxAnn_setSup_setLeOne_setInf_maxAnn [WellFoundedGT L] {A B : Set L}
    (hA : A.Nonempty) (hB : B.Nonempty) :
    SetLeOne (maxAnn (setSup A B)) (setInf (maxAnn A) (maxAnn B)) := by
  have h1 : SetLeOne (maxAnn (setSup A B)) (maxAnn A) := by
    refine maxAnn_setLeOne_maxAnn_of_setLeOne fun a ha ↦ ?_
    obtain ⟨b, hb⟩ := hB
    exact ⟨a ⊔ b, sup_mem_setSup ha hb, le_sup_left⟩
  have h2 : SetLeOne (maxAnn (setSup A B)) (maxAnn B) := by
    refine maxAnn_setLeOne_maxAnn_of_setLeOne fun b hb ↦ ?_
    obtain ⟨a, ha⟩ := hA
    exact ⟨a ⊔ b, sup_mem_setSup ha hb, le_sup_right⟩
  intro z hz
  obtain ⟨u, hu, hzu⟩ := h1 z hz
  obtain ⟨v, hv, hzv⟩ := h2 z hz
  exact ⟨u ⊓ v, inf_mem_setInf hu hv, le_inf hzu hzv⟩

/-- Part (ix), element form: `elemAnn (x ⊔ y) ≤_1 setInf (elemAnn x) (elemAnn y)`. -/
lemma elemAnn_sup_setLeOne_setInf_elemAnn [WellFoundedGT L] (x y : L) :
    SetLeOne (elemAnn (x ⊔ y)) (setInf (elemAnn x) (elemAnn y)) := by
  rw [elemAnn_def, ← setSup_singleton_singleton x y]
  exact maxAnn_setSup_setLeOne_setInf_maxAnn (Set.singleton_nonempty x) (Set.singleton_nonempty y)

/-- Counterexample showing Part (ix) fails in general when `A` is empty: on `Bool`,
`maxAnn (setSup ∅ {true}) = {true}` is not `≤_1 {false} = setInf (maxAnn ∅) (maxAnn {true})`. -/
theorem not_forall_maxAnn_setSup_setLeOne_setInf_maxAnn :
    ¬ ∀ (A B : Set Bool),
      SetLeOne (maxAnn (setSup A B)) (setInf (maxAnn A) (maxAnn B)) := by
  intro h
  have h1 := h ∅ {(⊤ : Bool)}
  rw [setSup_empty_left, maxAnn_empty, maxAnn_singleton, elemAnn_top,
    setInf_singleton_singleton] at h1
  obtain ⟨y, hy, hty⟩ := h1 ⊤ rfl
  simp only [Set.mem_singleton_iff] at hy
  subst hy
  simp only [inf_bot_eq] at hty
  exact absurd hty (by decide)

/-- Part (x) auxiliary identity: `(A ∧ B)^{00} = (A^{00} ∧ B^{00})^{00}`. -/
lemma maxAnn_maxAnn_setInf_eq [WellFoundedGT L] (A B : Set L) :
    maxAnn (maxAnn (setInf A B)) =
      maxAnn (maxAnn (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B)))) := by
  have hleft :
      SetLeOne (maxAnn (maxAnn (setInf A B)))
        (maxAnn (maxAnn (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B))))) :=
    maxAnn_setLeOne_maxAnn_of_setLeOne <| maxAnn_setLeOne_maxAnn_of_setLeOne <|
      setLeOne_setInf_of_setLeOne (setLeOne_maxAnn_maxAnn A) (setLeOne_maxAnn_maxAnn B)
  have hkey :
      ∀ z ∈ maxAnn (setInf A B), ∀ u ∈ maxAnn (maxAnn A), ∀ v ∈ maxAnn (maxAnn B),
        z ⊓ (u ⊓ v) = ⊥ := by
    intro z hz u hu v hv
    have hstep1 : ∀ a ∈ A, ((z ⊓ u) ⊓ v) ⊓ a = ⊥ := by
      intro a ha
      have hB : ∀ b ∈ B, ((z ⊓ u) ⊓ a) ⊓ b = ⊥ := by
        intro b hb
        have hzab : z ⊓ (a ⊓ b) = ⊥ :=
          inf_comm (a := a ⊓ b) (b := z) ▸ inf_eq_bot_of_mem_maxAnn (inf_mem_setInf ha hb) hz
        calc
          ((z ⊓ u) ⊓ a) ⊓ b = u ⊓ (z ⊓ (a ⊓ b)) := by ac_rfl
          _ = u ⊓ ⊥ := by rw [hzab]
          _ = ⊥ := inf_bot_eq u
      obtain ⟨b₀, hb₀, hleB⟩ := exists_le_mem_maxAnn (A := B) (x := (z ⊓ u) ⊓ a) hB
      have hvb₀ : v ⊓ b₀ = ⊥ :=
        inf_comm (a := b₀) (b := v) ▸ inf_eq_bot_of_mem_maxAnn hb₀ hv
      have hle : ((z ⊓ u) ⊓ v) ⊓ a ≤ v ⊓ b₀ := by
        calc
          ((z ⊓ u) ⊓ v) ⊓ a = v ⊓ ((z ⊓ u) ⊓ a) := by ac_rfl
          _ ≤ v ⊓ b₀ := inf_le_inf_left v hleB
      exact le_bot_iff.mp (hle.trans_eq hvb₀)
    obtain ⟨a₀, ha₀, hleA⟩ := exists_le_mem_maxAnn (A := A) (x := (z ⊓ u) ⊓ v) hstep1
    have hua₀ : u ⊓ a₀ = ⊥ :=
      inf_comm (a := a₀) (b := u) ▸ inf_eq_bot_of_mem_maxAnn ha₀ hu
    have hle1 : z ⊓ (u ⊓ v) ≤ u := by
      calc
        z ⊓ (u ⊓ v) ≤ u ⊓ v := inf_le_right
        _ ≤ u := inf_le_left
    have hle2 : z ⊓ (u ⊓ v) ≤ a₀ := by
      calc
        z ⊓ (u ⊓ v) = (z ⊓ u) ⊓ v := (inf_assoc z u v).symm
        _ ≤ a₀ := hleA
    exact le_bot_iff.mp ((le_inf hle1 hle2).trans_eq hua₀)
  have hmid :
      SetLeOne (maxAnn (setInf A B))
        (maxAnn (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B)))) := by
    refine setLeOne_maxAnn_of_forall_inf_eq_bot fun z hz w hw ↦ ?_
    obtain ⟨u, hu, v, hv, rfl⟩ := hw
    exact hkey z hz u hu v hv
  have hright :
      SetLeOne (maxAnn (maxAnn (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B)))))
        (maxAnn (maxAnn (setInf A B))) :=
    maxAnn_setLeOne_maxAnn_of_setLeOne hmid
  exact maxAnn_eq_maxAnn_of_setEqOne ⟨hleft, hright⟩

/-- Part (x), set form: `(A ∧ B)^{00} =_1 A^{00} ∧ B^{00}`. -/
lemma maxAnn_maxAnn_setInf_setEqOne [WellFoundedGT L] (A B : Set L) :
    SetEqOne (maxAnn (maxAnn (setInf A B)))
      (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B))) := by
  rw [maxAnn_maxAnn_setInf_eq]
  have hA : SetLeOne (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B))) (maxAnn (maxAnn A)) := by
    rintro w ⟨u, hu, _, _, rfl⟩
    exact ⟨u, hu, inf_le_left⟩
  have hB : SetLeOne (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B))) (maxAnn (maxAnn B)) := by
    rintro w ⟨_, _, v, hv, rfl⟩
    exact ⟨v, hv, inf_le_right⟩
  have hA' :
      SetLeOne (maxAnn (maxAnn (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B)))))
        (maxAnn (maxAnn A)) := by
    have h := maxAnn_setLeOne_maxAnn_of_setLeOne (maxAnn_setLeOne_maxAnn_of_setLeOne hA)
    rwa [maxAnn_maxAnn_maxAnn] at h
  have hB' :
      SetLeOne (maxAnn (maxAnn (setInf (maxAnn (maxAnn A)) (maxAnn (maxAnn B)))))
        (maxAnn (maxAnn B)) := by
    have h := maxAnn_setLeOne_maxAnn_of_setLeOne (maxAnn_setLeOne_maxAnn_of_setLeOne hB)
    rwa [maxAnn_maxAnn_maxAnn] at h
  refine ⟨fun z hz ↦ ?_, setLeOne_maxAnn_maxAnn _⟩
  obtain ⟨u, hu, hzu⟩ := hA' z hz
  obtain ⟨v, hv, hzv⟩ := hB' z hz
  exact ⟨u ⊓ v, inf_mem_setInf hu hv, le_inf hzu hzv⟩

/-- Part (x), element form: `(x ⊓ y)^{00} =_1 x^{00} ∧ y^{00}`. -/
lemma elemDoubleAnn_inf_setEqOne [WellFoundedGT L] (x y : L) :
    SetEqOne (elemDoubleAnn (x ⊓ y)) (setInf (elemDoubleAnn x) (elemDoubleAnn y)) := by
  rw [elemDoubleAnn_def, elemAnn_def, ← setInf_singleton_singleton x y]
  exact maxAnn_maxAnn_setInf_setEqOne {x} {y}

/-- Part (xi), set form: if `A^{00} ∨ B^{00} ≤_1 (A^0 ∧ B^0)^0`, then
`(A^{00} ∨ B^{00})^0 =_1 A^0 ∧ B^0`. -/
lemma maxAnn_setSup_maxAnn_maxAnn_setEqOne [WellFoundedGT L] {A B : Set L}
    (h : SetLeOne (setSup (maxAnn (maxAnn A)) (maxAnn (maxAnn B)))
      (maxAnn (setInf (maxAnn A) (maxAnn B)))) :
    SetEqOne (maxAnn (setSup (maxAnn (maxAnn A)) (maxAnn (maxAnn B))))
      (setInf (maxAnn A) (maxAnn B)) := by
  refine ⟨?_, ?_⟩
  · have hix := maxAnn_setSup_setLeOne_setInf_maxAnn
      (maxAnn_nonempty (maxAnn A)) (maxAnn_nonempty (maxAnn B))
    simpa only [maxAnn_maxAnn_maxAnn] using hix
  · exact setLeOne_trans (setLeOne_maxAnn_maxAnn (setInf (maxAnn A) (maxAnn B)))
      (maxAnn_setLeOne_maxAnn_of_setLeOne h)

/-- Part (xi), element form: if `x^{00} ∨ y^{00} ≤_1 (x^0 ∧ y^0)^0`, then
`(x^{00} ∨ y^{00})^0 =_1 x^0 ∧ y^0`. -/
lemma maxAnn_setSup_elemDoubleAnn_setEqOne [WellFoundedGT L] {x y : L}
    (h : SetLeOne (setSup (elemDoubleAnn x) (elemDoubleAnn y))
      (maxAnn (setInf (elemAnn x) (elemAnn y)))) :
    SetEqOne (maxAnn (setSup (elemDoubleAnn x) (elemDoubleAnn y)))
      (setInf (elemAnn x) (elemAnn y)) :=
  maxAnn_setSup_maxAnn_maxAnn_setEqOne h

end Theorem22

/-! ### Consequences for Sharp Elements and D-Filters -/

section Section2Consequences

variable {L : Type*} [Lattice L] [BoundedOrder L]

/-- Chain of implications when `a^{00} ∨ b^{00} ≤_1 (a^0 ∧ b^0)^0`: if `⊤ ∈ a^{00} ∨ b^{00}`,
then `a^0 ∧ b^0 = {⊥}`. -/
lemma setInf_elemAnn_eq_bot_of_top_mem_setSup_elemDoubleAnn [WellFoundedGT L] {a b : L}
    (h : SetLeOne (setSup (elemDoubleAnn a) (elemDoubleAnn b))
      (maxAnn (setInf (elemAnn a) (elemAnn b))))
    (htop : (⊤ : L) ∈ setSup (elemDoubleAnn a) (elemDoubleAnn b)) :
    setInf (elemAnn a) (elemAnn b) = {⊥} := by
  have h1 : SetLeOne {(⊤ : L)} (setSup (elemDoubleAnn a) (elemDoubleAnn b)) :=
    fun x hx ↦ ⟨⊤, htop, (Set.mem_singleton_iff.mp hx).le⟩
  have h2 : SetLeOne (maxAnn (setSup (elemDoubleAnn a) (elemDoubleAnn b))) {(⊥ : L)} := by
    have h' := maxAnn_setLeOne_maxAnn_of_setLeOne h1
    rwa [maxAnn_singleton, elemAnn_top] at h'
  have h3 : maxAnn (setSup (elemDoubleAnn a) (elemDoubleAnn b)) = {(⊥ : L)} := by
    refine Set.Subset.antisymm (fun x hx ↦ ?_) ?_
    · obtain ⟨y, hy, hxy⟩ := h2 x hx
      rw [Set.mem_singleton_iff.mp hy] at hxy
      exact Set.mem_singleton_iff.mpr (le_bot_iff.mp hxy)
    · obtain ⟨x, hx⟩ := maxAnn_nonempty (setSup (elemDoubleAnn a) (elemDoubleAnn b))
      obtain ⟨y, hy, hxy⟩ := h2 x hx
      rw [Set.mem_singleton_iff.mp hy] at hxy
      obtain rfl : x = ⊥ := le_bot_iff.mp hxy
      exact Set.singleton_subset_iff.mpr hx
  have h4 := maxAnn_setSup_elemDoubleAnn_setEqOne h
  rw [h3] at h4
  refine Set.Subset.antisymm (fun z hz ↦ ?_) ?_
  · obtain ⟨y, hy, hzy⟩ := h4.2 z hz
    rw [Set.mem_singleton_iff.mp hy] at hzy
    exact Set.mem_singleton_iff.mpr (le_bot_iff.mp hzy)
  · obtain ⟨w, hw, _⟩ := h4.1 ⊥ rfl
    have hbot : w = ⊥ := by
      obtain ⟨y, hy, hwy⟩ := h4.2 w hw
      rw [Set.mem_singleton_iff.mp hy] at hwy
      exact le_bot_iff.mp hwy
    exact Set.singleton_subset_iff.mpr (hbot ▸ hw)

/-- The set `sharpSet L` of sharp elements is closed under binary meets. -/
lemma IsSharpElem.inf [WellFoundedGT L] {a b : L} (ha : IsSharpElem a) (hb : IsSharpElem b) :
    IsSharpElem (a ⊓ b) := by
  have h := elemDoubleAnn_inf_setEqOne a b
  rw [isSharpElem_iff.mp ha, isSharpElem_iff.mp hb, setInf_singleton_singleton] at h
  exact (singleton_eq_maxAnn_of_setEqOne (setEqOne_symm h)).symm

/-- Under ACC (`[WellFoundedGT L]`), `sharpSet L` is closed under binary meets. -/
lemma inf_mem_sharpSet [WellFoundedGT L] {a b : L} (ha : a ∈ sharpSet L)
    (hb : b ∈ sharpSet L) : a ⊓ b ∈ sharpSet L :=
  ha.inf hb

variable (L) in
/-- The filter `denseFilter L` formed by the dense elements `denseSet L`. -/
def denseFilter : Order.PFilter L :=
  (Order.IsPFilter.of_def (P := L) (F := denseSet L)
    ⟨⊤, top_mem_denseSet⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, IsDenseElem.inf ha hb, inf_le_left, inf_le_right⟩)
    (fun {_ _} hxy ha ↦ IsDenseElem.mono hxy ha)).toPFilter

@[simp, norm_cast]
lemma coe_denseFilter : (denseFilter L : Set L) = denseSet L := by
  ext x; rfl

@[simp]
lemma mem_denseFilter_iff {a : L} : a ∈ denseFilter L ↔ IsDenseElem a := by
  rw [← SetLike.mem_coe, coe_denseFilter, mem_denseSet_iff]

/-- The filter `denseFilter L` is a `D`-filter of `L`. -/
lemma isDFilter_denseFilter : IsDFilter (denseFilter L) := by
  rw [isDFilter_iff, coe_denseFilter]

/-- A filter `F` is a `D`-filter of `L` iff `denseFilter L ≤ F`. -/
lemma isDFilter_iff_denseFilter_le {F : Order.PFilter L} :
    IsDFilter F ↔ denseFilter L ≤ F := by
  rw [isDFilter_iff, ← coe_denseFilter]
  rfl

/-- `InfSet` instance on the subtype of `D`-filters of `L`. -/
instance instInfSetDFilter : InfSet {F : Order.PFilter L // IsDFilter F} where
  sInf S := ⟨sInf (Subtype.val '' S), isDFilter_sInf (by rintro _ ⟨F, _, rfl⟩; exact F.2)⟩

/-- `SupSet` instance on the subtype of `D`-filters of `L`. -/
noncomputable instance instSupSetDFilter : SupSet {F : Order.PFilter L // IsDFilter F} where
  sSup S :=
    @dite _ S.Nonempty (Classical.propDecidable _)
      (fun h ↦ ⟨sSup (Subtype.val '' S), isDFilter_sSup_of_nonempty (h.image _)
        (by rintro _ ⟨F, _, rfl⟩; exact F.2)⟩)
      (fun _ ↦ ⟨denseFilter L, isDFilter_denseFilter⟩)

/-- The `D`-filters of `L` form a complete lattice with bottom element `denseFilter L`. -/
noncomputable instance instCompleteLatticeDFilter :
    CompleteLattice {F : Order.PFilter L // IsDFilter F} where
  sup F G := ⟨F.1 ⊔ G.1, isDFilter_sup_left F.2⟩
  le_sup_left F G := le_sup_left (a := F.1) (b := G.1)
  le_sup_right F G := le_sup_right (a := F.1) (b := G.1)
  sup_le F G H hFH hGH := sup_le (a := F.1) (b := G.1) (c := H.1) hFH hGH
  inf F G := ⟨F.1 ⊓ G.1, isDFilter_inf F.2 G.2⟩
  inf_le_left F G := inf_le_left (a := F.1) (b := G.1)
  inf_le_right F G := inf_le_right (a := F.1) (b := G.1)
  le_inf F G H hFG hFH := _root_.le_inf (a := G.1) (b := H.1) (c := F.1) hFG hFH
  top := ⟨⊤, isDFilter_top⟩
  le_top F := le_top (a := F.1)
  bot := ⟨denseFilter L, isDFilter_denseFilter⟩
  bot_le F := isDFilter_iff_denseFilter_le.mp F.2
  isLUB_sSup S := by
    refine ⟨fun F hF ↦ ?_, fun F hF ↦ ?_⟩
    · have hne : S.Nonempty := ⟨F, hF⟩
      dsimp only [sSup]
      split_ifs
      exact le_sSup (Set.mem_image_of_mem Subtype.val hF)
    · dsimp only [sSup]
      split_ifs with hne
      · change sSup (Subtype.val '' S) ≤ F.1
        refine sSup_le ?_
        rintro _ ⟨G, hG, rfl⟩
        exact hF hG
      · exact isDFilter_iff_denseFilter_le.mp F.2
  isGLB_sInf S := by
    refine ⟨fun F hF ↦ sInf_le (Set.mem_image_of_mem Subtype.val hF), fun F hF ↦ ?_⟩
    change F.1 ≤ sInf (Subtype.val '' S)
    refine le_sInf ?_
    rintro _ ⟨G, hG, rfl⟩
    exact hF hG

@[simp]
lemma bot_dFilter_coe : ((⊥ : {F : Order.PFilter L // IsDFilter F}).1 : Order.PFilter L) =
    denseFilter L := rfl

/-- Sufficient condition for `\overline{A}` to be a filter (and hence a `D`-filter). -/
lemma isPFilter_polarBar [WellFoundedGT L] {A : Set L}
    (hcond : ∀ x ∈ polarBar A, ∀ y ∈ polarBar A,
      (∀ z ∈ A, (⊤ : L) ∈ setInf (setSup (elemDoubleAnn x) (elemDoubleAnn z))
        (setSup (elemDoubleAnn y) (elemDoubleAnn z))) →
      ∀ z ∈ A, (⊤ : L) ∈ setSup (setInf (elemDoubleAnn x) (elemDoubleAnn y))
        (elemDoubleAnn z)) :
    Order.IsPFilter (polarBar A) := by
  have hD : denseSet L ⊆ polarBar A :=
    subset_polarBar_iff.mp (polarBar_denseSet (L := L) ▸ Set.subset_univ A)
  have hmem : ∀ a ∈ polarBar A, ∀ b ∈ polarBar A, a ⊓ b ∈ polarBar A := by
    intro a ha b hb z hz
    have hsup := hcond a ha b hb
      (fun w hw ↦ inf_idem (⊤ : L) ▸ inf_mem_setInf (ha w hw) (hb w hw)) z hz
    obtain ⟨u, hu, v, hv, huv⟩ := hsup
    have hle := (elemDoubleAnn_inf_setEqOne a b).2 u hu
    obtain ⟨w, hw, huw⟩ := hle
    refine ⟨w, hw, v, hv, top_unique ?_⟩
    exact huv.symm.trans_le (sup_le_sup_right huw v)
  have hup : ∀ {a b : L}, a ≤ b → a ∈ polarBar A → b ∈ polarBar A := by
    intro a b hab ha z hz
    obtain ⟨u, hu, v, hv, huv⟩ := ha z hz
    obtain ⟨w, hw, huw⟩ := elemDoubleAnn_setLeOne_elemDoubleAnn_of_le hab u hu
    refine ⟨w, hw, v, hv, top_unique ?_⟩
    exact huv.symm.trans_le (sup_le_sup_right huw v)
  exact Order.IsPFilter.of_def
    ⟨⊤, hD top_mem_denseSet⟩
    (fun a ha b hb ↦ ⟨a ⊓ b, hmem a ha b hb, inf_le_left, inf_le_right⟩)
    (fun {_ _} hab ha ↦ hup hab ha)

/-- The `D`-filter `\overline{A}` under the hypothesis of `isPFilter_polarBar`. -/
def polarBarFilter [WellFoundedGT L] {A : Set L}
    (hcond : ∀ x ∈ polarBar A, ∀ y ∈ polarBar A,
      (∀ z ∈ A, (⊤ : L) ∈ setInf (setSup (elemDoubleAnn x) (elemDoubleAnn z))
        (setSup (elemDoubleAnn y) (elemDoubleAnn z))) →
      ∀ z ∈ A, (⊤ : L) ∈ setSup (setInf (elemDoubleAnn x) (elemDoubleAnn y))
        (elemDoubleAnn z)) :
    Order.PFilter L :=
  (isPFilter_polarBar hcond).toPFilter

@[simp, norm_cast]
lemma coe_polarBarFilter [WellFoundedGT L] {A : Set L}
    (hcond : ∀ x ∈ polarBar A, ∀ y ∈ polarBar A,
      (∀ z ∈ A, (⊤ : L) ∈ setInf (setSup (elemDoubleAnn x) (elemDoubleAnn z))
        (setSup (elemDoubleAnn y) (elemDoubleAnn z))) →
      ∀ z ∈ A, (⊤ : L) ∈ setSup (setInf (elemDoubleAnn x) (elemDoubleAnn y))
        (elemDoubleAnn z)) :
    (polarBarFilter hcond : Set L) = polarBar A := by
  ext x; rfl

/-- Under the hypothesis of `isPFilter_polarBar`, `polarBarFilter hcond` is a `D`-filter
of `L`. -/
lemma isDFilter_polarBarFilter [WellFoundedGT L] {A : Set L}
    (hcond : ∀ x ∈ polarBar A, ∀ y ∈ polarBar A,
      (∀ z ∈ A, (⊤ : L) ∈ setInf (setSup (elemDoubleAnn x) (elemDoubleAnn z))
        (setSup (elemDoubleAnn y) (elemDoubleAnn z))) →
      ∀ z ∈ A, (⊤ : L) ∈ setSup (setInf (elemDoubleAnn x) (elemDoubleAnn y))
        (elemDoubleAnn z)) :
    IsDFilter (polarBarFilter hcond) := by
  rw [isDFilter_iff, coe_polarBarFilter]
  exact subset_polarBar_iff.mp (polarBar_denseSet (L := L) ▸ Set.subset_univ A)

end Section2Consequences

end Papers.arxiv_2306_09958
