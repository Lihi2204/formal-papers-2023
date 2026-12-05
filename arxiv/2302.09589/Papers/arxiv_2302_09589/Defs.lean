module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Torsion.GeneralizedTorsion.Basic

import Mathlib.Tactic.Group

/-!
# Shared Paper Definitions for Generalized Torsion Elements

This module collects the paper-specific definitions and basic API used across the formalization of
Raimundo Bastos, Csaba Schneider, and Danilo Silveira, *"Generalized torsion elements in groups"*
(`arXiv:2302.09589v1`), built on the canonical generalized torsion API from
`PaperLib.GroupTheory.GeneralizedTorsion.Basic` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2302_09589.torsionSet`: the classical torsion subset $\mathrm{T}(G)$ of a
  group $G$, with membership characterization and inclusion into `Group.generalizedTorsion G`.
* `Papers.arxiv_2302_09589.prodOneTupleCount`: the conjugacy-class product-one tuple count
  $\alpha_{C, k}$, with base-case, positivity, and finite-filter formulas.
* `Papers.arxiv_2302_09589.rightConj` and `Papers.arxiv_2302_09589.rightComm`: right-handed
  conjugation $x^y = y^{-1} x y$ and right-handed commutators $[x, y] = x^{-1} y^{-1} x y$.
* `Papers.arxiv_2302_09589.CommutatorTree`: formal binary commutator trees with `weight`,
  `firstEntry`, `entries`, and group evaluation `eval`.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`):

* Section 1: torsion set $\mathrm{T}(G)$ and inclusion
  $\mathrm{T}(G) \subseteq \mathrm{T}_{\bullet}(G)$.
* Section 3: conjugacy-class product-one tuple count $\alpha_{C, k}$.
* Section 4: right-handed conjugation $x^y$, right-handed commutators
  $[x, y]$, and formal commutator trees.
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

section TorsionSet

/-- The set $\mathrm{T}(G)$ of torsion (finite-order) elements of a group $G$. -/
@[expose]
def torsionSet (G : Type*) [Group G] : Set G := {x : G | IsOfFinOrder x}

/-- Definitional formula for `torsionSet`. -/
theorem torsionSet_def (G : Type*) [Group G] :
    torsionSet G = {x : G | IsOfFinOrder x} := rfl

/-- Membership characterization for `torsionSet`. -/
@[simp, grind =]
theorem mem_torsionSet_iff {G : Type*} [Group G] {x : G} :
    x ∈ torsionSet G ↔ IsOfFinOrder x := Iff.rfl

/-- The identity element belongs to `torsionSet G`. -/
theorem one_mem_torsionSet {G : Type*} [Group G] : (1 : G) ∈ torsionSet G :=
  IsOfFinOrder.one

/-- Every torsion element of a group is a generalized torsion element. -/
theorem torsionSet_subset_generalizedTorsion {G : Type*} [Group G] :
    torsionSet G ⊆ Group.generalizedTorsion G :=
  fun _ hx ↦ Group.mem_generalizedTorsion_iff.mpr (Group.IsGeneralizedTorsion.of_isOfFinOrder hx)

end TorsionSet

section ProductOneTupleCount

/-- The number $\alpha_{C, k}$ of $k$-tuples $(g_1, \dots, g_k) \in C^k$ in a conjugacy class $C$
whose product $g_1 \cdots g_k$ equals $1$. -/
@[expose]
noncomputable def prodOneTupleCount {G : Type*} [Group G] (C : ConjClasses G) (k : ℕ) : ℕ :=
  Nat.card {t : Fin k → G // (∀ i, t i ∈ C.carrier) ∧ (List.ofFn t).prod = 1}

/-- Definitional formula for `prodOneTupleCount`. -/
theorem prodOneTupleCount_def {G : Type*} [Group G] (C : ConjClasses G) (k : ℕ) :
    prodOneTupleCount C k =
      Nat.card {t : Fin k → G // (∀ i, t i ∈ C.carrier) ∧ (List.ofFn t).prod = 1} := rfl

/-- There is a unique $0$-tuple in $C^0$ with empty product $1$. -/
@[simp]
theorem prodOneTupleCount_zero {G : Type*} [Group G] (C : ConjClasses G) :
    prodOneTupleCount C 0 = 1 := by
  have : Unique {t : Fin 0 → G // (∀ i, t i ∈ C.carrier) ∧ (List.ofFn t).prod = 1} :=
    { default := ⟨Fin.elim0, fun i ↦ Fin.elim0 i, by simp⟩
      uniq := fun ⟨_, _⟩ ↦ Subtype.ext (funext fun i ↦ Fin.elim0 i) }
  rw [prodOneTupleCount_def, Nat.card_unique]

/-- In a finite group, `prodOneTupleCount C k` is positive iff there exists a $k$-tuple in $C^k$
whose product equals $1$. -/
theorem prodOneTupleCount_pos_iff {G : Type*} [Group G] [Finite G] {C : ConjClasses G} {k : ℕ} :
    0 < prodOneTupleCount C k ↔
      ∃ t : Fin k → G, (∀ i, t i ∈ C.carrier) ∧ (List.ofFn t).prod = 1 := by
  rw [prodOneTupleCount_def, Finite.card_pos_iff, nonempty_subtype]

/-- In a finite group with decidable equality, `prodOneTupleCount C k` equals the cardinality of
the filtered `Finset` of $k$-tuples in $C^k$ with product $1$. -/
theorem prodOneTupleCount_eq_card_filter {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    [DecidableEq (ConjClasses G)] (C : ConjClasses G) (k : ℕ) :
    prodOneTupleCount C k =
      (Finset.univ.filter fun t : Fin k → G ↦
        (∀ i, ConjClasses.mk (t i) = C) ∧ (List.ofFn t).prod = 1).card := by
  rw [prodOneTupleCount_def]
  simp only [ConjClasses.mem_carrier_iff_mk_eq]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

end ProductOneTupleCount

section RightCommutatorCalculus

variable {G : Type*} [Group G]

/-- Right-handed conjugation $x^y = y^{-1} x y$ of $x$ by $y$ in a group $G$. -/
@[expose]
def rightConj (x y : G) : G := y⁻¹ * x * y

/-- Definitional formula for `rightConj`. -/
theorem rightConj_def (x y : G) : rightConj x y = y⁻¹ * x * y := rfl

/-- Right-handed conjugation of the identity equals the identity. -/
@[simp, grind =]
theorem rightConj_one_left (y : G) : rightConj (1 : G) y = 1 := by
  simp [rightConj_def]

/-- Right-handed conjugation by the identity fixes every element. -/
@[simp, grind =]
theorem rightConj_one_right (x : G) : rightConj x (1 : G) = x := by
  simp [rightConj_def]

/-- Right-handed conjugation distributes over multiplication in its left argument. -/
theorem rightConj_mul_left (x y z : G) :
    rightConj (x * y) z = rightConj x z * rightConj y z := by
  simp only [rightConj_def]
  group

/-- Right-handed commutator $[x, y] = x^{-1} y^{-1} x y$ in a group $G$. -/
@[expose]
def rightComm (x y : G) : G := x⁻¹ * y⁻¹ * x * y

/-- Definitional formula for `rightComm`. -/
theorem rightComm_def (x y : G) : rightComm x y = x⁻¹ * y⁻¹ * x * y := rfl

/-- Every element commutes with itself under `rightComm`. -/
@[simp, grind =]
theorem rightComm_self (x : G) : rightComm x x = 1 := by
  simp [rightComm_def]

/-- The right-handed commutator with `1` on the left is `1`. -/
@[simp, grind =]
theorem rightComm_one_left (y : G) : rightComm (1 : G) y = 1 := by
  simp [rightComm_def]

/-- The right-handed commutator with `1` on the right is `1`. -/
@[simp, grind =]
theorem rightComm_one_right (x : G) : rightComm x (1 : G) = 1 := by
  simp [rightComm_def]

/-- Inverting `rightComm x y` swaps its arguments. -/
theorem inv_rightComm (x y : G) : (rightComm x y)⁻¹ = rightComm y x := by
  simp only [rightComm_def]
  group

end RightCommutatorCalculus

section CommutatorTrees

/-- Formal binary trees of group elements representing bracketed right-handed commutators. -/
inductive CommutatorTree (G : Type*) : Type _
  /-- A weight-$1$ generator leaf. -/
  | leaf (g : G) : CommutatorTree G
  /-- Formal bracket `[c₁, c₂]` of two commutator trees. -/
  | comm (c₁ c₂ : CommutatorTree G) : CommutatorTree G

namespace CommutatorTree

section PureTree

variable {G : Type*}

/-- The weight (total number of leaves) of a formal commutator tree. -/
@[expose]
def weight : CommutatorTree G → ℕ
  | leaf _ => 1
  | comm c₁ c₂ => c₁.weight + c₂.weight

/-- The weight of a leaf is $1$. -/
@[simp, grind =]
theorem weight_leaf (g : G) : (leaf g).weight = 1 := rfl

/-- The weight of a commutator node is the sum of the weights of its children. -/
@[simp, grind =]
theorem weight_comm (c₁ c₂ : CommutatorTree G) :
    (comm c₁ c₂).weight = c₁.weight + c₂.weight := rfl

/-- The leftmost leaf entry of a formal commutator tree. -/
@[expose]
def firstEntry : CommutatorTree G → G
  | leaf g => g
  | comm c₁ _ => c₁.firstEntry

/-- The leftmost entry of a leaf is its generator. -/
@[simp, grind =]
theorem firstEntry_leaf (g : G) : (leaf g).firstEntry = g := rfl

/-- The leftmost entry of a commutator node is the leftmost entry of its left child. -/
@[simp, grind =]
theorem firstEntry_comm (c₁ c₂ : CommutatorTree G) :
    (comm c₁ c₂).firstEntry = c₁.firstEntry := rfl

/-- The list of all leaf entries of a formal commutator tree from left to right. -/
@[expose]
def entries : CommutatorTree G → List G
  | leaf g => [g]
  | comm c₁ c₂ => c₁.entries ++ c₂.entries

/-- The entry list of a leaf is the singleton list of its generator. -/
@[simp, grind =]
theorem entries_leaf (g : G) : (leaf g).entries = [g] := rfl

/-- The entry list of a commutator node concatenates the entry lists of its children. -/
@[simp, grind =]
theorem entries_comm (c₁ c₂ : CommutatorTree G) :
    (comm c₁ c₂).entries = c₁.entries ++ c₂.entries := rfl

/-- Every formal commutator tree has weight at least $1$. -/
theorem one_le_weight (c : CommutatorTree G) : 1 ≤ c.weight := by
  induction c with
  | leaf _ => exact le_rfl
  | comm _ _ ih₁ ih₂ => rw [weight_comm]; omega

/-- A formal commutator tree has weight at least $2$ iff it is a `comm` node. -/
theorem two_le_weight_iff_exists_comm {c : CommutatorTree G} :
    2 ≤ c.weight ↔ ∃ c₁ c₂ : CommutatorTree G, c = comm c₁ c₂ := by
  cases c with
  | leaf _ => simp
  | comm c₁ c₂ =>
    have h₁ := one_le_weight c₁
    have h₂ := one_le_weight c₂
    exact ⟨fun _ ↦ ⟨c₁, c₂, rfl⟩, fun _ ↦ by rw [weight_comm]; omega⟩

/-- The leftmost leaf entry of any formal commutator tree belongs to its list of entries. -/
theorem firstEntry_mem_entries (c : CommutatorTree G) : c.firstEntry ∈ c.entries := by
  induction c with
  | leaf _ => simp
  | comm _ _ ih₁ _ => simp [ih₁]

end PureTree

section Eval

variable {G : Type*} [Group G]

/-- Evaluates a formal commutator tree in $G$ using `rightComm`. -/
@[expose]
def eval : CommutatorTree G → G
  | leaf g => g
  | comm c₁ c₂ => rightComm c₁.eval c₂.eval

/-- Evaluation of a leaf returns its generator. -/
@[simp, grind =]
theorem eval_leaf (g : G) : (leaf g).eval = g := rfl

/-- Evaluation of a commutator node applies `rightComm` to the evaluated children. -/
@[simp, grind =]
theorem eval_comm (c₁ c₂ : CommutatorTree G) :
    (comm c₁ c₂).eval = rightComm c₁.eval c₂.eval := rfl

end Eval

end CommutatorTree

end CommutatorTrees

end Papers.arxiv_2302_09589
