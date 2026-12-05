module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Chajda, Helmut Länger, "The logic with
   unsharp implication and negation", arXiv:2301.02205, https://arxiv.org/abs/2301.02205.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Lattice.OrthomodularPoset.Basic

/-!
# Preliminaries and Core Operators for Logic with Unsharp Implication and Negation

This module formalizes Section 2 (Preliminaries) and the foundational operator and predicate
definitions from Sections 3–5 of Ivan Chajda and Helmut Länger, *The logic with unsharp
implication and negation* (`arXiv:2301.02205v1`), under standard Lean axioms on canonical
`Mathlib` and `PaperLib` order carriers.

## Main declarations

- Section 2 preliminaries (`main.tex:83-96`):
  - `Papers.arxiv_2301_02205.wellFoundedGT_of_finite`,
    `Papers.arxiv_2301_02205.exists_le_mem_maxElements`,
    `Papers.arxiv_2301_02205.maxElements_eq_singleton_top`: Ascending Chain Condition
    (`WellFoundedGT`) consequences and maximal elements.
  - `Papers.arxiv_2301_02205.isPreorder_isCofinalFor`,
    `Papers.arxiv_2301_02205.equivalence_cofinalEquiv`,
    `Papers.arxiv_2301_02205.isCofinalFor_maximalElements_of_subset`,
    `Papers.arxiv_2301_02205.isCofinalFor_singleton_right_iff_setStrongLe`,
    `Papers.arxiv_2301_02205.cofinalEquiv_singleton_bot_iff`,
    `Papers.arxiv_2301_02205.maximalElements_isCofinalFor_eq_of_isAntichain`: properties of the
    subset relations $A \le B$ (`Order.SetStrongLe`), $A \le_1 B$ (`IsCofinalFor`), and
    $A \approx_1 B$ (`Order.CofinalEquiv`).
  - `Papers.arxiv_2301_02205.setInf`: elementwise meet $A \wedge B = \{a \wedge b \mid a \in A,
    b \in B\}$ on subsets of a meet-semilattice and its algebraic and order-theoretic API.
- Section 3 definitions (`main.tex:100-107`):
  - `Papers.arxiv_2301_02205.unsharpNeg` ($a^0$),
    `Papers.arxiv_2301_02205.setUnsharpNeg` ($A^0$),
    `Papers.arxiv_2301_02205.IsSharp` ($a^{00} = \{a\}$).
- Section 4 definitions (`main.tex:353-364`):
  - `Papers.arxiv_2301_02205.unsharpImp` ($a \rightarrow b$),
    `Papers.arxiv_2301_02205.setUnsharpImp` ($A \rightarrow B$), and
    `Papers.arxiv_2301_02205.unsharpNeg_eq_unsharpImp_bot` ($x^0 = x \rightarrow 0$).
- Section 5 definitions (`main.tex:552-570`):
  - `Papers.arxiv_2301_02205.IsDeductiveSystem`,
    `Papers.arxiv_2301_02205.filterRel` ($\Theta(A)$), and
    `Papers.arxiv_2301_02205.congrClass` ($[u]\Phi$).

## Source correspondence

- `main.tex` (`arXiv:2301.02205v1`), lines 83–96 (Section 2),
  100–107 (Section 3), 353–364 (Section 4), and 552–570 (Section 5).
-/

public section

namespace Papers.arxiv_2301_02205

open PaperLib

/-! ### Section 2: Ascending Chain Condition and Subset Relations -/

section PosetPreliminaries

/-- Every finite partially ordered set satisfies the Ascending Chain Condition (`WellFoundedGT`). -/
theorem wellFoundedGT_of_finite (P : Type*) [PartialOrder P] [Finite P] : WellFoundedGT P :=
  Finite.to_wellFoundedGT

/-- In a poset satisfying the Ascending Chain Condition (`WellFoundedGT`), every element lies below
a maximal element of the poset. -/
theorem exists_le_mem_maxElements {P : Type*} [PartialOrder P] [WellFoundedGT P] (x : P) :
    ∃ m ∈ Order.maxElements P, x ≤ m := by
  rw [Order.maxElements_eq_maximalElements_univ]
  exact Order.exists_le_mem_maximalElements_of_wellFoundedGT (Set.mem_univ x)

/-- A nonempty poset satisfying the Ascending Chain Condition has at least one maximal element. -/
theorem maxElements_nonempty {P : Type*} [PartialOrder P] [WellFoundedGT P] [Nonempty P] :
    (Order.maxElements P).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty P›
  obtain ⟨m, hm, _⟩ := exists_le_mem_maxElements x
  exact ⟨m, hm⟩

/-- In a poset with a greatest element `⊤`, the set of maximal elements is `{⊤}`. -/
@[simp]
theorem maxElements_eq_singleton_top (P : Type*) [PartialOrder P] [OrderTop P] :
    Order.maxElements P = {⊤} := by
  ext x
  simp only [Order.mem_maxElements_iff, Set.mem_singleton_iff]
  exact ⟨fun hx ↦ top_unique (hx le_top), fun hx ↦ hx ▸ isMax_top⟩

/-- The relation `IsCofinalFor` ($A \le_1 B$) is a quasiorder (reflexive and transitive) on
`Set P`. -/
theorem isPreorder_isCofinalFor (P : Type*) [Preorder P] :
    (∀ A : Set P, IsCofinalFor A A) ∧
      (∀ ⦃A B C : Set P⦄, IsCofinalFor A B → IsCofinalFor B C → IsCofinalFor A C) :=
  ⟨fun _ a ha ↦ ⟨a, ha, le_rfl⟩,
    fun _ _ _ hAB hBC _ ha ↦
      let ⟨_, hb, hab⟩ := hAB ha
      let ⟨c, hc, hbc⟩ := hBC hb
      ⟨c, hc, hab.trans hbc⟩⟩

/-- The relation `Order.CofinalEquiv` ($A \approx_1 B$) is an equivalence relation on `Set P`. -/
theorem equivalence_cofinalEquiv (P : Type*) [Preorder P] :
    Equivalence (Order.CofinalEquiv (P := P)) :=
  Order.equivalence_cofinalEquiv

/-- In a poset satisfying the Ascending Chain Condition, `A ⊆ B` implies `A ≤₁ Max B`. -/
theorem isCofinalFor_maximalElements_of_subset {P : Type*} [PartialOrder P] [WellFoundedGT P]
    {A B : Set P} (h : A ⊆ B) : IsCofinalFor A (Order.maximalElements B) :=
  Order.isCofinalFor_maximalElements_of_subset h

/-- For a subset `A` and an element `b`, `A ≤₁ {b}` is equivalent to `A ≤ {b}`. -/
theorem isCofinalFor_singleton_right_iff_setStrongLe {P : Type*} [Preorder P] {A : Set P}
    {b : P} : IsCofinalFor A {b} ↔ Order.SetStrongLe A {b} := by
  simp only [IsCofinalFor, Order.setStrongLe_def, Set.mem_singleton_iff, exists_eq_left,
    forall_eq]

@[simp, grind =]
lemma isCofinalFor_singleton_left_iff {P : Type*} [Preorder P] {a : P} {B : Set P} :
    IsCofinalFor ({a} : Set P) B ↔ ∃ b ∈ B, a ≤ b := by
  simp only [IsCofinalFor, Set.mem_singleton_iff, forall_eq]

@[simp, grind =]
lemma isCofinalFor_singleton_right_iff {P : Type*} [Preorder P] {A : Set P} {b : P} :
    IsCofinalFor A ({b} : Set P) ↔ ∀ a ∈ A, a ≤ b := by
  simp only [IsCofinalFor, Set.mem_singleton_iff, exists_eq_left]

/-- In a poset with bottom `⊥`, `A ≈₁ {⊥}` holds if and only if `A = {⊥}`. -/
theorem cofinalEquiv_singleton_bot_iff {P : Type*} [PartialOrder P] [OrderBot P] {A : Set P} :
    Order.CofinalEquiv A {⊥} ↔ A = {⊥} := by
  rw [Order.cofinalEquiv_def, isCofinalFor_singleton_right_iff, isCofinalFor_singleton_left_iff]
  constructor
  · rintro ⟨hle, b, hb, _⟩
    ext x
    simp only [Set.mem_singleton_iff]
    exact ⟨fun hx ↦ le_bot_iff.mp (hle x hx), fun hx ↦ hx ▸ le_bot_iff.mp (hle b hb) ▸ hb⟩
  · rintro rfl
    exact ⟨fun _ hx ↦ le_of_eq hx, ⊥, rfl, le_rfl⟩

/-- If `T` is an antichain in a poset `P`, the maximal elements of `{z : P | {z} ≤₁ T}` coincide
with `T`. -/
theorem maximalElements_isCofinalFor_eq_of_isAntichain {P : Type*} [PartialOrder P] {T : Set P}
    (hT : IsAntichain (· ≤ ·) T) :
    Order.maximalElements {z : P | IsCofinalFor ({z} : Set P) T} = T := by
  ext z
  rw [Order.mem_maximalElements_iff]
  simp only [Set.mem_ofPred_eq, isCofinalFor_singleton_left_iff]
  constructor
  · rintro ⟨⟨u, hu, hzu⟩, hmax⟩
    have hu_le : ∃ w ∈ T, u ≤ w := ⟨u, hu, le_rfl⟩
    have huz : u = z := hmax u hu_le hzu
    exact huz ▸ hu
  · intro hz
    refine ⟨⟨z, hz, le_rfl⟩, fun u ⟨w, hw, huw⟩ hzu ↦ ?_⟩
    have hzw : z = w := by
      by_contra hne
      exact hT hz hw hne (hzu.trans huw)
    exact le_antisymm (hzw ▸ huw) hzu

end PosetPreliminaries

/-! ### Section 2: Elementwise Meet of Subsets -/

section SubsetMeet

variable {S : Type*} [SemilatticeInf S]

/-- Elementwise meet `A ∧ B = {a ⊓ b | a ∈ A, b ∈ B}` of two subsets of a meet-semilattice. -/
def setInf (A B : Set S) : Set S :=
  {z : S | ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = z}

@[simp, grind =]
lemma mem_setInf_iff {A B : Set S} {z : S} :
    z ∈ setInf A B ↔ ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = z :=
  Iff.rfl

/-- Explicit set-comprehension characterization of `setInf`. -/
theorem setInf_def (A B : Set S) :
    setInf A B = {z : S | ∃ a ∈ A, ∃ b ∈ B, a ⊓ b = z} :=
  Set.ext fun _ ↦ mem_setInf_iff

@[simp]
lemma setInf_singleton_singleton (a b : S) :
    setInf ({a} : Set S) {b} = {a ⊓ b} := by
  ext z
  simp only [mem_setInf_iff, Set.mem_singleton_iff, exists_eq_left]
  exact eq_comm

@[simp]
lemma setInf_empty_left (B : Set S) : setInf (∅ : Set S) B = ∅ := by
  ext z
  simp only [mem_setInf_iff, Set.mem_empty_iff_false, false_and, exists_false]

@[simp]
lemma setInf_empty_right (A : Set S) : setInf A (∅ : Set S) = ∅ := by
  ext z
  simp only [mem_setInf_iff, Set.mem_empty_iff_false, false_and, exists_false, and_false]

lemma mem_setInf_singleton_left {a z : S} {B : Set S} :
    z ∈ setInf ({a} : Set S) B ↔ ∃ b ∈ B, a ⊓ b = z := by
  simp only [mem_setInf_iff, Set.mem_singleton_iff, exists_eq_left]

lemma mem_setInf_singleton_right {b z : S} {A : Set S} :
    z ∈ setInf A ({b} : Set S) ↔ ∃ a ∈ A, a ⊓ b = z := by
  simp only [mem_setInf_iff, Set.mem_singleton_iff, exists_eq_left]

/-- `setInf A B` is nonempty if and only if both `A` and `B` are nonempty. -/
theorem setInf_nonempty_iff {A B : Set S} :
    (setInf A B).Nonempty ↔ A.Nonempty ∧ B.Nonempty := by
  constructor
  · rintro ⟨_, a, ha, b, hb, rfl⟩
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    exact ⟨a ⊓ b, a, ha, b, hb, rfl⟩

/-- Commutativity of elementwise subset meet: `A ∧ B = B ∧ A`. -/
theorem setInf_comm (A B : Set S) : setInf A B = setInf B A := by
  ext z
  simp only [mem_setInf_iff]
  exact ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨b, hb, a, ha, inf_comm b a ▸ h⟩,
    fun ⟨b, hb, a, ha, h⟩ ↦ ⟨a, ha, b, hb, inf_comm a b ▸ h⟩⟩

/-- Associativity of elementwise subset meet: `(A ∧ B) ∧ C = A ∧ (B ∧ C)`. -/
theorem setInf_assoc (A B C : Set S) : setInf (setInf A B) C = setInf A (setInf B C) := by
  ext z
  simp only [mem_setInf_iff]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    exact ⟨a, ha, b ⊓ c, ⟨b, hb, c, hc, rfl⟩, (inf_assoc a b c).symm⟩
  · rintro ⟨a, ha, _, ⟨b, hb, c, hc, rfl⟩, rfl⟩
    exact ⟨a ⊓ b, ⟨a, ha, b, hb, rfl⟩, c, hc, inf_assoc a b c⟩

/-- Inclusion monotonicity of `setInf`. -/
theorem setInf_subset_setInf {A₁ A₂ B₁ B₂ : Set S} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    setInf A₁ B₁ ⊆ setInf A₂ B₂ := by
  rintro _ ⟨a, ha, b, hb, rfl⟩
  exact ⟨a, hA ha, b, hB hb, rfl⟩

/-- Every element of `A ∧ B` lies below an element of `A`, so `A ∧ B ≤₁ A`. -/
theorem isCofinalFor_setInf_left (A B : Set S) : IsCofinalFor (setInf A B) A := by
  rintro _ ⟨a, ha, b, _, rfl⟩
  exact ⟨a, ha, inf_le_left⟩

/-- Every element of `A ∧ B` lies below an element of `B`, so `A ∧ B ≤₁ B`. -/
theorem isCofinalFor_setInf_right (A B : Set S) : IsCofinalFor (setInf A B) B := by
  rintro _ ⟨_, _, b, hb, rfl⟩
  exact ⟨b, hb, inf_le_right⟩

/-- Strong inequality `{a} ∧ B ≤ {a}`. -/
theorem setStrongLe_setInf_singleton_left (a : S) (B : Set S) :
    Order.SetStrongLe (setInf ({a} : Set S) B) {a} := by
  rw [Order.setStrongLe_def]
  rintro _ ⟨_, rfl, b, _, rfl⟩ _ rfl
  exact inf_le_left

/-- Strong inequality `A ∧ {b} ≤ {b}`. -/
theorem setStrongLe_setInf_singleton_right (A : Set S) (b : S) :
    Order.SetStrongLe (setInf A ({b} : Set S)) {b} := by
  rw [Order.setStrongLe_def]
  rintro _ ⟨a, _, _, rfl, rfl⟩ _ rfl
  exact inf_le_right

/-- Monotonicity of `setInf` with respect to `IsCofinalFor` ($≤₁$). -/
theorem isCofinalFor_setInf {A₁ A₂ B₁ B₂ : Set S} (hA : IsCofinalFor A₁ A₂)
    (hB : IsCofinalFor B₁ B₂) : IsCofinalFor (setInf A₁ B₁) (setInf A₂ B₂) := by
  rintro _ ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  obtain ⟨a₂, ha₂, ha⟩ := hA ha₁
  obtain ⟨b₂, hb₂, hb⟩ := hB hb₁
  exact ⟨a₂ ⊓ b₂, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, inf_le_inf ha hb⟩

/-- Congruence of `setInf` with respect to `Order.CofinalEquiv` ($≈₁$). -/
theorem cofinalEquiv_setInf {A₁ A₂ B₁ B₂ : Set S} (hA : Order.CofinalEquiv A₁ A₂)
    (hB : Order.CofinalEquiv B₁ B₂) : Order.CofinalEquiv (setInf A₁ B₁) (setInf A₂ B₂) :=
  ⟨isCofinalFor_setInf hA.1 hB.1, isCofinalFor_setInf hA.2 hB.2⟩

/-- Characterization of `A ∧ {x} = {⊥}` in a meet-semilattice with `⊥`. -/
theorem setInf_singleton_eq_singleton_bot_iff [OrderBot S] {A : Set S} {x : S} :
    setInf A {x} = {⊥} ↔ A.Nonempty ∧ ∀ a ∈ A, a ⊓ x = ⊥ := by
  constructor
  · intro h
    have hne : (setInf A {x}).Nonempty := by
      rw [h]
      exact Set.singleton_nonempty ⊥
    refine ⟨(setInf_nonempty_iff.mp hne).1, fun a ha ↦ ?_⟩
    have hmem : a ⊓ x ∈ setInf A {x} := ⟨a, ha, x, rfl, rfl⟩
    rw [h, Set.mem_singleton_iff] at hmem
    exact hmem
  · rintro ⟨⟨a₀, ha₀⟩, hbot⟩
    ext z
    simp only [mem_setInf_singleton_right, Set.mem_singleton_iff]
    exact ⟨fun ⟨a, ha, hz⟩ ↦ hz ▸ hbot a ha, fun hz ↦ ⟨a₀, ha₀, hz ▸ hbot a₀ ha₀⟩⟩

/-- Characterization of `{a} ∧ B = {⊥}` in a meet-semilattice with `⊥`. -/
theorem singleton_setInf_eq_singleton_bot_iff [OrderBot S] {a : S} {B : Set S} :
    setInf {a} B = {⊥} ↔ B.Nonempty ∧ ∀ b ∈ B, a ⊓ b = ⊥ := by
  rw [setInf_comm, setInf_singleton_eq_singleton_bot_iff]
  simp only [inf_comm]

end SubsetMeet

/-! ### Section 3: Unsharp Negation and Sharp Elements -/

section UnsharpNegationDefs

variable {S : Type*} [SemilatticeInf S] [OrderBot S]

/-- Unsharp negation `a^0 = Max {x ∈ S | a ⊓ x = ⊥}` of an element `a` in a meet-semilattice with
bottom `⊥`. -/
def unsharpNeg (a : S) : Set S :=
  Order.maximalElements {x : S | a ⊓ x = ⊥}

@[simp, grind =]
lemma mem_unsharpNeg_iff {a x : S} :
    x ∈ unsharpNeg a ↔ a ⊓ x = ⊥ ∧ ∀ y : S, a ⊓ y = ⊥ → x ≤ y → y = x := by
  simp only [unsharpNeg, Order.mem_maximalElements_iff, Set.mem_ofPred_eq]

/-- Definitional unfolding of `unsharpNeg`. -/
theorem unsharpNeg_def (a : S) :
    unsharpNeg a = Order.maximalElements {x : S | a ⊓ x = ⊥} := by
  ext x
  rw [mem_unsharpNeg_iff, Order.mem_maximalElements_iff]
  simp only [Set.mem_ofPred_eq]

/-- Every `x ∈ a^0` satisfies `a ⊓ x = ⊥`. -/
theorem inf_eq_bot_of_mem_unsharpNeg {a x : S} (hx : x ∈ unsharpNeg a) : a ⊓ x = ⊥ :=
  (mem_unsharpNeg_iff.mp hx).1

/-- Under the Ascending Chain Condition, every element `x` with `a ⊓ x = ⊥` lies below some
maximal orthogonal element `m ∈ a^0`. -/
theorem exists_le_mem_unsharpNeg [WellFoundedGT S] {a x : S} (hx : a ⊓ x = ⊥) :
    ∃ m ∈ unsharpNeg a, x ≤ m := by
  rw [unsharpNeg_def]
  exact Order.exists_le_mem_maximalElements_of_wellFoundedGT hx

/-- Under the Ascending Chain Condition, `a^0` is nonempty for every `a : S`. -/
theorem unsharpNeg_nonempty [WellFoundedGT S] (a : S) : (unsharpNeg a).Nonempty := by
  obtain ⟨m, hm, _⟩ := exists_le_mem_unsharpNeg (inf_bot_eq (a := a))
  exact ⟨m, hm⟩

/-- Unsharp negation `A^0 = Max {x ∈ S | A ∧ {x} = {⊥}}` of a subset `A ⊆ S`. -/
def setUnsharpNeg (A : Set S) : Set S :=
  Order.maximalElements {x : S | setInf A {x} = {⊥}}

@[simp, grind =]
lemma mem_setUnsharpNeg_iff {A : Set S} {x : S} :
    x ∈ setUnsharpNeg A ↔
      setInf A {x} = {⊥} ∧ ∀ y : S, setInf A {y} = {⊥} → x ≤ y → y = x := by
  simp only [setUnsharpNeg, Order.mem_maximalElements_iff, Set.mem_ofPred_eq]

/-- Definitional unfolding of `setUnsharpNeg`. -/
theorem setUnsharpNeg_def (A : Set S) :
    setUnsharpNeg A = Order.maximalElements {x : S | setInf A {x} = {⊥}} := by
  ext x
  rw [mem_setUnsharpNeg_iff, Order.mem_maximalElements_iff]
  simp only [Set.mem_ofPred_eq]

/-- Subset unsharp negation on a singleton `{a}` coincides with `unsharpNeg a`. -/
@[simp]
theorem setUnsharpNeg_singleton (a : S) : setUnsharpNeg ({a} : Set S) = unsharpNeg a := by
  ext x
  simp only [mem_setUnsharpNeg_iff, mem_unsharpNeg_iff, setInf_singleton_singleton,
    Set.singleton_eq_singleton_iff]

/-- For a nonempty subset `A`, `A^0 = Max {x ∈ S | ∀ a ∈ A, a ⊓ x = ⊥}`. -/
theorem setUnsharpNeg_eq_of_nonempty {A : Set S} (hA : A.Nonempty) :
    setUnsharpNeg A = Order.maximalElements {x : S | ∀ a ∈ A, a ⊓ x = ⊥} := by
  ext x
  simp only [mem_setUnsharpNeg_iff, Order.mem_maximalElements_iff, Set.mem_ofPred_eq,
    setInf_singleton_eq_singleton_bot_iff, hA, true_and]

/-- An element `a : S` is *sharp* if `a^{00} = {a}`. -/
def IsSharp (a : S) : Prop :=
  setUnsharpNeg (unsharpNeg a) = {a}

@[simp, grind =]
lemma isSharp_iff {a : S} : IsSharp a ↔ setUnsharpNeg (unsharpNeg a) = {a} :=
  Iff.rfl

/-- Definitional unfolding of `IsSharp`. -/
theorem isSharp_def (a : S) : IsSharp a = (setUnsharpNeg (unsharpNeg a) = {a}) :=
  propext isSharp_iff

end UnsharpNegationDefs

/-! ### Section 4: Unsharp Implication -/

section UnsharpImplicationDefs

variable {S : Type*} [SemilatticeInf S]

/-- Unsharp implication `a → b = Max {x ∈ S | a ⊓ x ≤ b}` of elements `a, b` in a
meet-semilattice. -/
def unsharpImp (a b : S) : Set S :=
  Order.maximalElements {x : S | a ⊓ x ≤ b}

@[simp, grind =]
lemma mem_unsharpImp_iff {a b x : S} :
    x ∈ unsharpImp a b ↔ a ⊓ x ≤ b ∧ ∀ y : S, a ⊓ y ≤ b → x ≤ y → y = x := by
  simp only [unsharpImp, Order.mem_maximalElements_iff, Set.mem_ofPred_eq]

/-- Definitional unfolding of `unsharpImp`. -/
theorem unsharpImp_def (a b : S) :
    unsharpImp a b = Order.maximalElements {x : S | a ⊓ x ≤ b} := by
  ext x
  rw [mem_unsharpImp_iff, Order.mem_maximalElements_iff]
  simp only [Set.mem_ofPred_eq]

/-- Every `x ∈ a → b` satisfies `a ⊓ x ≤ b`. -/
theorem inf_le_of_mem_unsharpImp {a b x : S} (hx : x ∈ unsharpImp a b) : a ⊓ x ≤ b :=
  (mem_unsharpImp_iff.mp hx).1

/-- Under the Ascending Chain Condition, every `x` with `a ⊓ x ≤ b` lies below some `m ∈ a → b`. -/
theorem exists_le_mem_unsharpImp [WellFoundedGT S] {a b x : S} (hx : a ⊓ x ≤ b) :
    ∃ m ∈ unsharpImp a b, x ≤ m := by
  rw [unsharpImp_def]
  exact Order.exists_le_mem_maximalElements_of_wellFoundedGT hx

/-- Under the Ascending Chain Condition, `a → b` is nonempty for all `a, b : S`. -/
theorem unsharpImp_nonempty [WellFoundedGT S] (a b : S) : (unsharpImp a b).Nonempty := by
  obtain ⟨m, hm, _⟩ := exists_le_mem_unsharpImp (inf_le_right (a := a) (b := b))
  exact ⟨m, hm⟩

/-- Unsharp negation coincides with unsharp implication into `⊥`: `x^0 = x → ⊥`. -/
theorem unsharpNeg_eq_unsharpImp_bot [OrderBot S] (x : S) :
    unsharpNeg x = unsharpImp x ⊥ := by
  ext z
  simp only [mem_unsharpNeg_iff, mem_unsharpImp_iff, le_bot_iff]

/-- Subset unsharp implication `A → B = Max {x ∈ S | A ∧ {x} ≤ B}`. -/
def setUnsharpImp (A B : Set S) : Set S :=
  Order.maximalElements {x : S | Order.SetStrongLe (setInf A {x}) B}

@[simp, grind =]
lemma mem_setUnsharpImp_iff {A B : Set S} {x : S} :
    x ∈ setUnsharpImp A B ↔
      Order.SetStrongLe (setInf A {x}) B ∧
        ∀ y : S, Order.SetStrongLe (setInf A {y}) B → x ≤ y → y = x := by
  simp only [setUnsharpImp, Order.mem_maximalElements_iff, Set.mem_ofPred_eq]

/-- Definitional unfolding of `setUnsharpImp`. -/
theorem setUnsharpImp_def (A B : Set S) :
    setUnsharpImp A B = Order.maximalElements {x : S | Order.SetStrongLe (setInf A {x}) B} := by
  ext x
  rw [mem_setUnsharpImp_iff, Order.mem_maximalElements_iff]
  simp only [Set.mem_ofPred_eq]

/-- Subset unsharp implication on singletons `{a}` and `{b}` coincides with `unsharpImp a b`. -/
@[simp]
theorem setUnsharpImp_singleton (a b : S) :
    setUnsharpImp ({a} : Set S) {b} = unsharpImp a b := by
  ext x
  simp only [mem_setUnsharpImp_iff, mem_unsharpImp_iff, setInf_singleton_singleton,
    Order.setStrongLe_singleton]

/-- For a nonempty subset `A`, `A^0 = A → {⊥}`. -/
theorem setUnsharpNeg_eq_setUnsharpImp_bot [OrderBot S] {A : Set S} (hA : A.Nonempty) :
    setUnsharpNeg A = setUnsharpImp A {⊥} := by
  have hiff : ∀ z : S, setInf A {z} = {⊥} ↔ Order.SetStrongLe (setInf A {z}) {⊥} := by
    intro z
    rw [setInf_singleton_eq_singleton_bot_iff, Order.setStrongLe_def]
    constructor
    · rintro ⟨_, hbot⟩ w hw b hb
      rcases mem_setInf_singleton_right.mp hw with ⟨a, ha, rfl⟩
      rw [Set.mem_singleton_iff.mp hb]
      exact le_of_eq (hbot a ha)
    · intro h
      refine ⟨hA, fun a ha ↦ le_bot_iff.mp ?_⟩
      exact h (mem_setInf_singleton_right.mpr ⟨a, ha, rfl⟩) (Set.mem_singleton ⊥)
  ext x
  simp only [mem_setUnsharpNeg_iff, mem_setUnsharpImp_iff, hiff]

end UnsharpImplicationDefs

/-! ### Section 5: Deductive Systems and Filter-Induced Relations -/

section DeductiveSystemDefs

/-- A *deductive system* of a meet-semilattice `S` is a subset `D ⊆ S` meeting `Max S` and closed
under unsharp detachment (`x ∈ D` and `(x → y) ∩ D ≠ ∅` imply `y ∈ D`). -/
def IsDeductiveSystem {S : Type*} [SemilatticeInf S] (D : Set S) : Prop :=
  (Order.maxElements S ∩ D).Nonempty ∧
    ∀ ⦃x y : S⦄, x ∈ D → (unsharpImp x y ∩ D).Nonempty → y ∈ D

@[simp, grind =]
lemma isDeductiveSystem_iff {S : Type*} [SemilatticeInf S] {D : Set S} :
    IsDeductiveSystem D ↔
      (Order.maxElements S ∩ D).Nonempty ∧
        ∀ ⦃x y : S⦄, x ∈ D → (unsharpImp x y ∩ D).Nonempty → y ∈ D :=
  Iff.rfl

/-- Definitional unfolding of `IsDeductiveSystem`. -/
theorem isDeductiveSystem_def {S : Type*} [SemilatticeInf S] (D : Set S) :
    IsDeductiveSystem D =
      ((Order.maxElements S ∩ D).Nonempty ∧
        ∀ ⦃x y : S⦄, x ∈ D → (unsharpImp x y ∩ D).Nonempty → y ∈ D) :=
  propext isDeductiveSystem_iff

/-- Binary relation `Θ(A)` on a meet-semilattice `S` associated with `A ⊆ S`: `(x, y) ∈ Θ(A)` iff
there exists `a ∈ A` with `x ⊓ a = y ⊓ a`. -/
def filterRel {S : Type*} [SemilatticeInf S] (A : Set S) (x y : S) : Prop :=
  ∃ a ∈ A, x ⊓ a = y ⊓ a

@[simp, grind =]
lemma filterRel_iff {S : Type*} [SemilatticeInf S] {A : Set S} {x y : S} :
    filterRel A x y ↔ ∃ a ∈ A, x ⊓ a = y ⊓ a :=
  Iff.rfl

/-- Definitional unfolding of `filterRel`. -/
theorem filterRel_def {S : Type*} [SemilatticeInf S] (A : Set S) (x y : S) :
    filterRel A x y = (∃ a ∈ A, x ⊓ a = y ⊓ a) :=
  propext filterRel_iff

/-- The relation class `[u]r = {x : S | r x u}` of an element `u : S` under a binary relation
`r : S → S → Prop`. -/
def congrClass {S : Type*} (r : S → S → Prop) (u : S) : Set S :=
  {x : S | r x u}

@[simp, grind =]
lemma mem_congrClass_iff {S : Type*} {r : S → S → Prop} {u x : S} :
    x ∈ congrClass r u ↔ r x u :=
  Iff.rfl

/-- Definitional unfolding of `congrClass`. -/
theorem congrClass_def {S : Type*} (r : S → S → Prop) (u : S) :
    congrClass r u = {x : S | r x u} :=
  Set.ext fun _ ↦ mem_congrClass_iff

end DeductiveSystemDefs

end Papers.arxiv_2301_02205
