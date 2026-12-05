module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Verscht, Benjamin Kaminski,
   "Hoare-Like Triples and Kleene Algebras with Top and Tests: Towards a Holistic Perspective on
   Hoare Logic, Incorrectness Logic, and Beyond", arXiv:2312.09662,
   https://arxiv.org/abs/2312.09662. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09662.TopKAT

import Mathlib.Data.Set.BooleanAlgebra
import Mathlib.Logic.Relation

/-!
# Two-Sorted `KAT`/`TopKAT` Syntax and Inexpressibility Results

This module formalizes two-sorted `KAT` and `TopKAT` term syntax (`main.tex:359, 368`) together
with the three expressibility/inexpressibility results referenced in Section 4 of Verscht and
Kaminski (`arXiv:2312.09662`, `main.tex:381, 394-396`):

1. **Incorrectness is inexpressible in `KAT`** (`main.tex:381`, citing Zhang–de Amorim–Gaboardi
   2022), whereas it is expressed by `⊤ * b * p * c = ⊤ * c` in `TopKAT`.
2. **Total correctness (both angelic and demonic) is inexpressible in `KAT`** (`main.tex:394`,
   citing von Wright 2002), whereas angelic total correctness is expressed by
   `b * p * c * ⊤ = b * ⊤` in `TopKAT`.
3. **Demonic total correctness with explicit nontermination is inexpressible in relational
   `TopKAT`** (`main.tex:394-395`), because dropping nonterminating executions collapses `skip` and
   `skip [] diverge` to the same terminating relation, while angelic total correctness factors
   faithfully through the terminating relation.

## Main definitions

* `TestExpr`, `KATExpr`, `TopKATExpr`: two-sorted syntax for tests, `KAT` terms, and `TopKAT`
  terms (`main.tex:359, 368`).
* `evalTest`, `evalKAT`, `evalTopKAT`: interpretation in any `KAT` / `TopKAT`.
* `DivProgram`, `terminatingRel`, `DemonicTotalCorrectnessDiv`, `AngelicTotalCorrectnessDiv`:
  nondeterministic relational semantics with explicit divergence outcomes `none`.

## Main results

* `incorrectness_inexpressible_in_KAT` (`main.tex:381`): no family of `KAT` equations characterizes
  `Incorrectness` across relational models.
* `angelicTotalCorrectness_inexpressible_in_KAT` and `demonicTotalCorrectness_inexpressible_in_KAT`
  (`main.tex:394`): no family of `KAT` equations characterizes angelic or demonic total correctness
  across relational models.
* `demonicTotalCorrectnessDiv_inexpressible_in_relTopKAT` (`main.tex:394-395`): no family of
  `TopKAT` equations evaluated on `terminatingRel` characterizes demonic total correctness with
  explicit divergence.
* `angelicTotalCorrectnessDiv_iff_topKATExpr` and `incorrectness_iff_topKATExpr`: explicit
  syntactic `TopKATExpr` witness equations expressing angelic total correctness and incorrectness.
-/

public section

namespace Papers.arxiv_2312_09662

open Set
open scoped Computability SetRel

universe u v

section SyntaxAndSemantics

/-- Boolean test expressions over a test alphabet `β` (`main.tex:359`). -/
inductive TestExpr (β : Type u) : Type u
  /-- Constant false (`0`). -/
  | bot : TestExpr β
  /-- Constant true (`1`). -/
  | top : TestExpr β
  /-- Atomic test symbol. -/
  | atom : β → TestExpr β
  /-- Disjunction of tests. -/
  | or : TestExpr β → TestExpr β → TestExpr β
  /-- Conjunction of tests. -/
  | and : TestExpr β → TestExpr β → TestExpr β
  /-- Negation of a test. -/
  | neg : TestExpr β → TestExpr β

/-- Two-sorted `KAT` expressions over program symbols `π` and test symbols `β` (`main.tex:359`). -/
inductive KATExpr (π : Type u) (β : Type v) : Type (max u v)
  /-- Embedded Boolean test. -/
  | test : TestExpr β → KATExpr π β
  /-- Atomic program symbol. -/
  | prog : π → KATExpr π β
  /-- Nondeterministic choice (`+`). -/
  | add : KATExpr π β → KATExpr π β → KATExpr π β
  /-- Sequential composition (`*`). -/
  | mul : KATExpr π β → KATExpr π β → KATExpr π β
  /-- Kleene star iteration (`∗`). -/
  | star : KATExpr π β → KATExpr π β

/-- Two-sorted `TopKAT` expressions extending `KATExpr` with the top constant `⊤`
(`main.tex:368`). -/
inductive TopKATExpr (π : Type u) (β : Type v) : Type (max u v)
  /-- Embedded Boolean test. -/
  | test : TestExpr β → TopKATExpr π β
  /-- Atomic program symbol. -/
  | prog : π → TopKATExpr π β
  /-- Universal top element (`⊤`). -/
  | top : TopKATExpr π β
  /-- Nondeterministic choice (`+`). -/
  | add : TopKATExpr π β → TopKATExpr π β → TopKATExpr π β
  /-- Sequential composition (`*`). -/
  | mul : TopKATExpr π β → TopKATExpr π β → TopKATExpr π β
  /-- Kleene star iteration (`∗`). -/
  | star : TopKATExpr π β → TopKATExpr π β

/-- Evaluate a `TestExpr` in any `BooleanAlgebra B`. -/
def evalTest {β : Type u} {B : Type v} [BooleanAlgebra B] (valB : β → B) : TestExpr β → B
  | .bot => ⊥
  | .top => ⊤
  | .atom a => valB a
  | .or t₁ t₂ => evalTest valB t₁ ⊔ evalTest valB t₂
  | .and t₁ t₂ => evalTest valB t₁ ⊓ evalTest valB t₂
  | .neg t => (evalTest valB t)ᶜ

/-- Evaluate a `KATExpr` in any `KAT K B`. -/
def evalKAT {π : Type u} {β : Type v} {K B : Type*} [KleeneAlgebra K] [BooleanAlgebra B]
    [KAT K B] (valP : π → K) (valB : β → B) : KATExpr π β → K
  | .test t => KAT.test (evalTest valB t)
  | .prog a => valP a
  | .add e₁ e₂ => evalKAT valP valB e₁ + evalKAT valP valB e₂
  | .mul e₁ e₂ => evalKAT valP valB e₁ * evalKAT valP valB e₂
  | .star e => (evalKAT valP valB e)∗

/-- Evaluate a `TopKATExpr` in any `TopKAT K B`. -/
def evalTopKAT {π : Type u} {β : Type v} {K B : Type*} [KleeneAlgebra K] [BooleanAlgebra B]
    [OrderTop K] [TopKAT K B] (valP : π → K) (valB : β → B) : TopKATExpr π β → K
  | .test t => KAT.test (evalTest valB t)
  | .prog a => valP a
  | .top => ⊤
  | .add e₁ e₂ => evalTopKAT valP valB e₁ + evalTopKAT valP valB e₂
  | .mul e₁ e₂ => evalTopKAT valP valB e₁ * evalTopKAT valP valB e₂
  | .star e => (evalTopKAT valP valB e)∗

/-- Standard single-program, two-test valuation `(b, p, c)` on `Unit` and `Bool` (`false` = `b`,
`true` = `c`). -/
def tripleTestVal {α : Type u} (b c : Set α) : Bool → Set α
  | false => b
  | true => c

/-- Syntactic `TopKATExpr` equation expressing incorrectness (`⊤ * b * p * c = ⊤ * c`,
`main.tex:381, 423`). -/
theorem incorrectness_iff_topKATExpr {α : Type u} (b c : Set α) (p : RelTopKAT α) :
    let lhs : TopKATExpr Unit Bool :=
      .mul (.mul (.mul .top (.test (.atom false))) (.prog ())) (.test (.atom true))
    let rhs : TopKATExpr Unit Bool :=
      .mul .top (.test (.atom true))
    evalTopKAT (fun _ ↦ p) (tripleTestVal b c) lhs =
      evalTopKAT (fun _ ↦ p) (tripleTestVal b c) rhs ↔ Incorrectness b p.toRel c := by
  simpa only [evalTopKAT, evalTest, tripleTestVal, RelTopKAT.kat_test_eq] using
    top_bpc_eq_top_c_iff_incorrectness b c p

/-- Syntactic `TopKATExpr` equation expressing angelic total correctness (`b * p * c * ⊤ = b * ⊤`,
boxed novel theorem `main.tex:399-410, 419`). -/
theorem angelicTotalCorrectness_iff_topKATExpr {α : Type u} (b c : Set α) (p : RelTopKAT α) :
    let lhs : TopKATExpr Unit Bool :=
      .mul (.mul (.mul (.test (.atom false)) (.prog ())) (.test (.atom true))) .top
    let rhs : TopKATExpr Unit Bool :=
      .mul (.test (.atom false)) .top
    evalTopKAT (fun _ ↦ p) (tripleTestVal b c) lhs =
      evalTopKAT (fun _ ↦ p) (tripleTestVal b c) rhs ↔ AngelicTotalCorrectness b p.toRel c := by
  simpa only [evalTopKAT, evalTest, tripleTestVal, RelTopKAT.kat_test_eq] using
    bpc_top_eq_b_top_iff_angelicTotalCorrectness b c p

end SyntaxAndSemantics

section KATInexpressibility

private inductive ShiftStar (S : Set ℕ) : ℕ → Prop
  | zero : ShiftStar S 0
  | step {a d : ℕ} : ShiftStar S a → d ∈ S → ShiftStar S (a + d)

private def shiftAdd (S₁ S₂ : Set ℕ) : Set ℕ :=
  {k | ∃ k₁ ∈ S₁, ∃ k₂ ∈ S₂, k = k₁ + k₂}

private def shiftStarSet (S : Set ℕ) : Set ℕ :=
  {k | ShiftStar S k}

private def shiftNat (S : Set ℕ) : RelTopKAT ℕ :=
  ⟨{(m, n) | ∃ k ∈ S, n = m + k}⟩

private def shiftInt (S : Set ℕ) : RelTopKAT ℤ :=
  ⟨{(x, y) | ∃ k ∈ S, y = x + (k : ℤ)}⟩

private def predShiftNat (S : Set ℕ) : RelTopKAT ℕ :=
  ⟨{(m, n) | ∃ k ∈ S, m = n + k}⟩

private def predShiftInt (S : Set ℕ) : RelTopKAT ℤ :=
  ⟨{(x, y) | ∃ k ∈ S, x = y + (k : ℤ)}⟩

private def evalTestBool {β : Type u} : TestExpr β → Bool
  | .bot => false
  | .top => true
  | .atom _ => true
  | .or t₁ t₂ => evalTestBool t₁ || evalTestBool t₂
  | .and t₁ t₂ => evalTestBool t₁ && evalTestBool t₂
  | .neg t => !evalTestBool t

private theorem evalTest_univ_eq {α : Type v} {β : Type u} (t : TestExpr β) :
    evalTest (fun _ : β ↦ (univ : Set α)) t = if evalTestBool t then univ else ∅ := by
  induction t with
  | bot => rfl
  | top => rfl
  | atom _ => rfl
  | or t₁ t₂ ih₁ ih₂ =>
    simp only [evalTest, evalTestBool, ih₁, ih₂]
    rcases Bool.eq_false_or_eq_true (evalTestBool t₁) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (evalTestBool t₂) with h₂ | h₂ <;>
      simp [h₁, h₂]
  | and t₁ t₂ ih₁ ih₂ =>
    simp only [evalTest, evalTestBool, ih₁, ih₂]
    rcases Bool.eq_false_or_eq_true (evalTestBool t₁) with h₁ | h₁ <;>
      rcases Bool.eq_false_or_eq_true (evalTestBool t₂) with h₂ | h₂ <;>
      simp [h₁, h₂]
  | neg t ih =>
    simp only [evalTest, evalTestBool, ih]
    rcases Bool.eq_false_or_eq_true (evalTestBool t) with h₁ | h₁ <;>
      simp [h₁]

private def katShiftSet {π : Type u} {β : Type v} : KATExpr π β → Set ℕ
  | .test t => if evalTestBool t then {0} else ∅
  | .prog _ => {1}
  | .add e₁ e₂ => katShiftSet e₁ ∪ katShiftSet e₂
  | .mul e₁ e₂ => shiftAdd (katShiftSet e₁) (katShiftSet e₂)
  | .star e => shiftStarSet (katShiftSet e)

private theorem shiftNat_empty : shiftNat ∅ = 0 := by
  ext ⟨m, n⟩
  simp only [shiftNat, mem_ofPred_eq, mem_empty_iff_false, false_and, exists_false,
    RelTopKAT.toRel_zero]

private theorem shiftNat_zero : shiftNat {0} = 1 := by
  ext ⟨m, n⟩
  simp only [shiftNat, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, Nat.add_zero,
    RelTopKAT.toRel_one, SetRel.mem_id, eq_comm]

private theorem shiftNat_union (S₁ S₂ : Set ℕ) :
    shiftNat (S₁ ∪ S₂) = shiftNat S₁ + shiftNat S₂ := by
  ext ⟨m, n⟩
  simp only [shiftNat, RelTopKAT.toRel_add, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk₁ | hk₂, rfl⟩
    · exact Or.inl ⟨k, hk₁, rfl⟩
    · exact Or.inr ⟨k, hk₂, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, Or.inl hk, rfl⟩
    · exact ⟨k, Or.inr hk, rfl⟩

private theorem shiftNat_mul (S₁ S₂ : Set ℕ) :
    shiftNat (shiftAdd S₁ S₂) = shiftNat S₁ * shiftNat S₂ := by
  ext ⟨m, n⟩
  simp only [shiftNat, shiftAdd, RelTopKAT.toRel_mul, SetRel.mem_comp, mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
    exact ⟨m + k₁, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, (Nat.add_assoc m k₁ k₂).symm⟩⟩
  · rintro ⟨r, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, rfl⟩⟩
    exact ⟨k₁ + k₂, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, Nat.add_assoc m k₁ k₂⟩

private theorem shiftNat_star (S : Set ℕ) :
    shiftNat (shiftStarSet S) = (shiftNat S)∗ := by
  ext ⟨m, n⟩
  rw [RelTopKAT.mem_toRel_kstar]
  simp only [shiftNat, shiftStarSet, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    induction hk with
    | zero => exact Relation.ReflTransGen.refl
    | @step a d _ hd ih =>
      exact Relation.ReflTransGen.tail ih ⟨d, hd, (Nat.add_assoc m a d).symm⟩
  · intro h
    induction h with
    | refl => exact ⟨0, .zero, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨a, ha, rfl⟩ := ih
      obtain ⟨d, hd, rfl⟩ := hstep
      exact ⟨a + d, .step ha hd, Nat.add_assoc m a d⟩

private theorem shiftInt_empty : shiftInt ∅ = 0 := by
  ext ⟨x, y⟩
  simp only [shiftInt, mem_ofPred_eq, mem_empty_iff_false, false_and, exists_false,
    RelTopKAT.toRel_zero]

private theorem shiftInt_zero : shiftInt {0} = 1 := by
  ext ⟨x, y⟩
  simp only [shiftInt, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, Int.ofNat_zero,
    Int.add_zero, RelTopKAT.toRel_one, SetRel.mem_id, eq_comm]

private theorem shiftInt_union (S₁ S₂ : Set ℕ) :
    shiftInt (S₁ ∪ S₂) = shiftInt S₁ + shiftInt S₂ := by
  ext ⟨x, y⟩
  simp only [shiftInt, RelTopKAT.toRel_add, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk₁ | hk₂, rfl⟩
    · exact Or.inl ⟨k, hk₁, rfl⟩
    · exact Or.inr ⟨k, hk₂, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, Or.inl hk, rfl⟩
    · exact ⟨k, Or.inr hk, rfl⟩

private theorem shiftInt_mul (S₁ S₂ : Set ℕ) :
    shiftInt (shiftAdd S₁ S₂) = shiftInt S₁ * shiftInt S₂ := by
  ext ⟨x, y⟩
  simp only [shiftInt, shiftAdd, RelTopKAT.toRel_mul, SetRel.mem_comp, mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
    exact ⟨x + (k₁ : ℤ), ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, by omega⟩⟩
  · rintro ⟨z, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, rfl⟩⟩
    exact ⟨k₁ + k₂, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, by omega⟩

private theorem shiftInt_star (S : Set ℕ) :
    shiftInt (shiftStarSet S) = (shiftInt S)∗ := by
  ext ⟨x, y⟩
  rw [RelTopKAT.mem_toRel_kstar]
  simp only [shiftInt, shiftStarSet, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    induction hk with
    | zero =>
      simpa only [Int.ofNat_zero, Int.add_zero] using Relation.ReflTransGen.refl
    | @step a d _ hd ih =>
      exact Relation.ReflTransGen.tail ih ⟨d, hd, by omega⟩
  · intro h
    induction h with
    | refl => exact ⟨0, .zero, by omega⟩
    | tail _ hstep ih =>
      obtain ⟨a, ha, rfl⟩ := ih
      obtain ⟨d, hd, rfl⟩ := hstep
      exact ⟨a + d, .step ha hd, by omega⟩

private theorem predShiftNat_empty : predShiftNat ∅ = 0 := by
  ext ⟨m, n⟩
  simp only [predShiftNat, mem_ofPred_eq, mem_empty_iff_false, false_and, exists_false,
    RelTopKAT.toRel_zero]

private theorem predShiftNat_zero : predShiftNat {0} = 1 := by
  ext ⟨m, n⟩
  simp only [predShiftNat, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, Nat.add_zero,
    RelTopKAT.toRel_one, SetRel.mem_id]

private theorem predShiftNat_union (S₁ S₂ : Set ℕ) :
    predShiftNat (S₁ ∪ S₂) = predShiftNat S₁ + predShiftNat S₂ := by
  ext ⟨m, n⟩
  simp only [predShiftNat, RelTopKAT.toRel_add, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk₁ | hk₂, rfl⟩
    · exact Or.inl ⟨k, hk₁, rfl⟩
    · exact Or.inr ⟨k, hk₂, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, Or.inl hk, rfl⟩
    · exact ⟨k, Or.inr hk, rfl⟩

private theorem predShiftNat_mul (S₁ S₂ : Set ℕ) :
    predShiftNat (shiftAdd S₁ S₂) = predShiftNat S₁ * predShiftNat S₂ := by
  ext ⟨m, n⟩
  simp only [predShiftNat, shiftAdd, RelTopKAT.toRel_mul, SetRel.mem_comp, mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
    refine ⟨n + k₂, ⟨k₁, hk₁, ?_⟩, ⟨k₂, hk₂, rfl⟩⟩
    rw [Nat.add_assoc, Nat.add_comm k₂ k₁]
  · rintro ⟨r, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, rfl⟩⟩
    refine ⟨k₁ + k₂, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, ?_⟩
    rw [Nat.add_assoc, Nat.add_comm k₁ k₂]

private theorem predShiftNat_star (S : Set ℕ) :
    predShiftNat (shiftStarSet S) = (predShiftNat S)∗ := by
  ext ⟨m, n⟩
  rw [RelTopKAT.mem_toRel_kstar]
  simp only [predShiftNat, shiftStarSet, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    induction hk generalizing n with
    | zero => exact Relation.ReflTransGen.refl
    | @step a d ha hd ih =>
      have h1 : Relation.ReflTransGen (fun x y ↦ ∃ k ∈ S, x = y + k) (n + a + d) (n + a) :=
        Relation.ReflTransGen.single ⟨d, hd, rfl⟩
      rw [← Nat.add_assoc]
      exact Relation.ReflTransGen.trans h1 (ih n)
  · intro h
    induction h with
    | refl => exact ⟨0, .zero, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨a, ha, hma⟩ := ih
      obtain ⟨d, hd, hbd⟩ := hstep
      refine ⟨a + d, .step ha hd, ?_⟩
      rw [hma, hbd, Nat.add_assoc, Nat.add_comm d a]

private theorem predShiftInt_empty : predShiftInt ∅ = 0 := by
  ext ⟨x, y⟩
  simp only [predShiftInt, mem_ofPred_eq, mem_empty_iff_false, false_and, exists_false,
    RelTopKAT.toRel_zero]

private theorem predShiftInt_zero : predShiftInt {0} = 1 := by
  ext ⟨x, y⟩
  simp only [predShiftInt, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, Int.ofNat_zero,
    Int.add_zero, RelTopKAT.toRel_one, SetRel.mem_id]

private theorem predShiftInt_union (S₁ S₂ : Set ℕ) :
    predShiftInt (S₁ ∪ S₂) = predShiftInt S₁ + predShiftInt S₂ := by
  ext ⟨x, y⟩
  simp only [predShiftInt, RelTopKAT.toRel_add, mem_union, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk₁ | hk₂, rfl⟩
    · exact Or.inl ⟨k, hk₁, rfl⟩
    · exact Or.inr ⟨k, hk₂, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact ⟨k, Or.inl hk, rfl⟩
    · exact ⟨k, Or.inr hk, rfl⟩

private theorem predShiftInt_mul (S₁ S₂ : Set ℕ) :
    predShiftInt (shiftAdd S₁ S₂) = predShiftInt S₁ * predShiftInt S₂ := by
  ext ⟨x, y⟩
  simp only [predShiftInt, shiftAdd, RelTopKAT.toRel_mul, SetRel.mem_comp, mem_ofPred_eq]
  constructor
  · rintro ⟨k, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, rfl⟩
    exact ⟨y + (k₂ : ℤ), ⟨k₁, hk₁, by omega⟩, ⟨k₂, hk₂, rfl⟩⟩
  · rintro ⟨z, ⟨k₁, hk₁, rfl⟩, ⟨k₂, hk₂, rfl⟩⟩
    exact ⟨k₁ + k₂, ⟨k₁, hk₁, k₂, hk₂, rfl⟩, by omega⟩

private theorem predShiftInt_star (S : Set ℕ) :
    predShiftInt (shiftStarSet S) = (predShiftInt S)∗ := by
  ext ⟨x, y⟩
  rw [RelTopKAT.mem_toRel_kstar]
  simp only [predShiftInt, shiftStarSet, mem_ofPred_eq]
  constructor
  · rintro ⟨k, hk, rfl⟩
    induction hk generalizing y with
    | zero =>
      simpa only [Int.ofNat_zero, Int.add_zero] using Relation.ReflTransGen.refl
    | @step a d _ hd ih =>
      have h1 : Relation.ReflTransGen (fun u v ↦ ∃ k ∈ S, u = v + (k : ℤ))
          (y + ((a + d : ℕ) : ℤ)) (y + (a : ℤ)) :=
        Relation.ReflTransGen.single ⟨d, hd, by omega⟩
      exact Relation.ReflTransGen.trans h1 (ih y)
  · intro h
    induction h with
    | refl => exact ⟨0, .zero, by omega⟩
    | tail _ hstep ih =>
      obtain ⟨a, ha, hxa⟩ := ih
      obtain ⟨d, hd, hbd⟩ := hstep
      exact ⟨a + d, .step ha hd, by omega⟩

private theorem shiftNat_injective : Function.Injective shiftNat := by
  intro S₁ S₂ h
  ext k
  have hmem : (0, k) ∈ (shiftNat S₁).toRel ↔ (0, k) ∈ (shiftNat S₂).toRel := by rw [h]
  simpa only [shiftNat, mem_ofPred_eq, Nat.zero_add, exists_eq_right'] using hmem

private theorem shiftInt_injective : Function.Injective shiftInt := by
  intro S₁ S₂ h
  ext k
  have hmem : (0, (k : ℤ)) ∈ (shiftInt S₁).toRel ↔ (0, (k : ℤ)) ∈ (shiftInt S₂).toRel := by
    rw [h]
  simpa only [shiftInt, mem_ofPred_eq, Int.zero_add, Int.ofNat_inj, exists_eq_right'] using hmem

private theorem predShiftNat_injective : Function.Injective predShiftNat := by
  intro S₁ S₂ h
  ext k
  have hmem : (k, 0) ∈ (predShiftNat S₁).toRel ↔ (k, 0) ∈ (predShiftNat S₂).toRel := by rw [h]
  simpa only [predShiftNat, mem_ofPred_eq, Nat.zero_add, exists_eq_right'] using hmem

private theorem predShiftInt_injective : Function.Injective predShiftInt := by
  intro S₁ S₂ h
  ext k
  have hmem : ((k : ℤ), 0) ∈ (predShiftInt S₁).toRel ↔ ((k : ℤ), 0) ∈ (predShiftInt S₂).toRel := by
    rw [h]
  simpa only [predShiftInt, mem_ofPred_eq, Int.zero_add, Int.ofNat_inj, exists_eq_right'] using hmem

private theorem evalKAT_succNat {π : Type u} {β : Type v} (e : KATExpr π β) :
    evalKAT (fun _ : π ↦ shiftNat {1}) (fun _ : β ↦ (univ : Set ℕ)) e =
      shiftNat (katShiftSet e) := by
  induction e with
  | test t =>
    simp only [evalKAT, katShiftSet, evalTest_univ_eq]
    cases evalTestBool t
    · simpa only [Bool.false_eq_true, ↓reduceIte, RelTopKAT.kat_test_eq, ← bot_eq_empty,
        KAT.test_bot] using shiftNat_empty.symm
    · simpa only [↓reduceIte, RelTopKAT.kat_test_eq, ← top_eq_univ, KAT.test_top] using
        shiftNat_zero.symm
  | prog _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, shiftNat_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, shiftNat_mul]
  | star e ih =>
    simp only [evalKAT, katShiftSet, ih, shiftNat_star]

private theorem evalKAT_succInt {π : Type u} {β : Type v} (e : KATExpr π β) :
    evalKAT (fun _ : π ↦ shiftInt {1}) (fun _ : β ↦ (univ : Set ℤ)) e =
      shiftInt (katShiftSet e) := by
  induction e with
  | test t =>
    simp only [evalKAT, katShiftSet, evalTest_univ_eq]
    cases evalTestBool t
    · simpa only [Bool.false_eq_true, ↓reduceIte, RelTopKAT.kat_test_eq, ← bot_eq_empty,
        KAT.test_bot] using shiftInt_empty.symm
    · simpa only [↓reduceIte, RelTopKAT.kat_test_eq, ← top_eq_univ, KAT.test_top] using
        shiftInt_zero.symm
  | prog _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, shiftInt_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, shiftInt_mul]
  | star e ih =>
    simp only [evalKAT, katShiftSet, ih, shiftInt_star]

private theorem evalKAT_predNat {π : Type u} {β : Type v} (e : KATExpr π β) :
    evalKAT (fun _ : π ↦ predShiftNat {1}) (fun _ : β ↦ (univ : Set ℕ)) e =
      predShiftNat (katShiftSet e) := by
  induction e with
  | test t =>
    simp only [evalKAT, katShiftSet, evalTest_univ_eq]
    cases evalTestBool t
    · simpa only [Bool.false_eq_true, ↓reduceIte, RelTopKAT.kat_test_eq, ← bot_eq_empty,
        KAT.test_bot] using predShiftNat_empty.symm
    · simpa only [↓reduceIte, RelTopKAT.kat_test_eq, ← top_eq_univ, KAT.test_top] using
        predShiftNat_zero.symm
  | prog _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, predShiftNat_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, predShiftNat_mul]
  | star e ih =>
    simp only [evalKAT, katShiftSet, ih, predShiftNat_star]

private theorem evalKAT_predInt {π : Type u} {β : Type v} (e : KATExpr π β) :
    evalKAT (fun _ : π ↦ predShiftInt {1}) (fun _ : β ↦ (univ : Set ℤ)) e =
      predShiftInt (katShiftSet e) := by
  induction e with
  | test t =>
    simp only [evalKAT, katShiftSet, evalTest_univ_eq]
    cases evalTestBool t
    · simpa only [Bool.false_eq_true, ↓reduceIte, RelTopKAT.kat_test_eq, ← bot_eq_empty,
        KAT.test_bot] using predShiftInt_empty.symm
    · simpa only [↓reduceIte, RelTopKAT.kat_test_eq, ← top_eq_univ, KAT.test_top] using
        predShiftInt_zero.symm
  | prog _ => rfl
  | add e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, predShiftInt_union]
  | mul e₁ e₂ ih₁ ih₂ =>
    simp only [evalKAT, katShiftSet, ih₁, ih₂, predShiftInt_mul]
  | star e ih =>
    simp only [evalKAT, katShiftSet, ih, predShiftInt_star]

/-- The successor relation on `ℕ` and on `ℤ` satisfy the exact same `KAT` equations when all tests
are `univ`. -/
theorem evalKAT_succNat_eq_iff_succInt {π : Type u} {β : Type v} (e₁ e₂ : KATExpr π β) :
    evalKAT (fun _ : π ↦ (⟨{(m, n) | n = m + 1}⟩ : RelTopKAT ℕ))
        (fun _ : β ↦ (univ : Set ℕ)) e₁ =
      evalKAT (fun _ : π ↦ (⟨{(m, n) | n = m + 1}⟩ : RelTopKAT ℕ))
        (fun _ : β ↦ (univ : Set ℕ)) e₂ ↔
    evalKAT (fun _ : π ↦ (⟨{(x, y) | y = x + 1}⟩ : RelTopKAT ℤ))
        (fun _ : β ↦ (univ : Set ℤ)) e₁ =
      evalKAT (fun _ : π ↦ (⟨{(x, y) | y = x + 1}⟩ : RelTopKAT ℤ))
        (fun _ : β ↦ (univ : Set ℤ)) e₂ := by
  have hN : (⟨{(m, n) | n = m + 1}⟩ : RelTopKAT ℕ) = shiftNat {1} := by
    ext ⟨m, n⟩
    simp only [shiftNat, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
  have hZ : (⟨{(x, y) | y = x + 1}⟩ : RelTopKAT ℤ) = shiftInt {1} := by
    ext ⟨x, y⟩
    simp only [shiftInt, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, Int.ofNat_one]
  rw [hN, hZ, evalKAT_succNat, evalKAT_succNat, evalKAT_succInt, evalKAT_succInt,
    shiftNat_injective.eq_iff, shiftInt_injective.eq_iff]

/-- The predecessor relation on `ℕ` and on `ℤ` satisfy the exact same `KAT` equations when all
tests are `univ`. -/
theorem evalKAT_predNat_eq_iff_predInt {π : Type u} {β : Type v} (e₁ e₂ : KATExpr π β) :
    evalKAT (fun _ : π ↦ (⟨{(m, n) | m = n + 1}⟩ : RelTopKAT ℕ))
        (fun _ : β ↦ (univ : Set ℕ)) e₁ =
      evalKAT (fun _ : π ↦ (⟨{(m, n) | m = n + 1}⟩ : RelTopKAT ℕ))
        (fun _ : β ↦ (univ : Set ℕ)) e₂ ↔
    evalKAT (fun _ : π ↦ (⟨{(x, y) | x = y + 1}⟩ : RelTopKAT ℤ))
        (fun _ : β ↦ (univ : Set ℤ)) e₁ =
      evalKAT (fun _ : π ↦ (⟨{(x, y) | x = y + 1}⟩ : RelTopKAT ℤ))
        (fun _ : β ↦ (univ : Set ℤ)) e₂ := by
  have hN : (⟨{(m, n) | m = n + 1}⟩ : RelTopKAT ℕ) = predShiftNat {1} := by
    ext ⟨m, n⟩
    simp only [predShiftNat, mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
  have hZ : (⟨{(x, y) | x = y + 1}⟩ : RelTopKAT ℤ) = predShiftInt {1} := by
    ext ⟨x, y⟩
    simp only [predShiftInt, mem_ofPred_eq, mem_singleton_iff, exists_eq_left, Int.ofNat_one]
  rw [hN, hZ, evalKAT_predNat, evalKAT_predNat, evalKAT_predInt, evalKAT_predInt,
    predShiftNat_injective.eq_iff, predShiftInt_injective.eq_iff]

/-- Inexpressibility of incorrectness in `KAT` (`main.tex:381`, citing Zhang–de Amorim–Gaboardi
2022): no family of `KAT` equations (in particular, no single equation) over `(p, b, c)`
characterizes `Incorrectness b p.toRel c` across all relational `KAT` models. -/
theorem incorrectness_inexpressible_in_KAT {ι : Type u}
    (eqs : ι → KATExpr Unit Bool × KATExpr Unit Bool) :
    ¬ ∀ (α : Type) (b c : Set α) (p : RelTopKAT α),
      (∀ i, evalKAT (fun _ ↦ p) (tripleTestVal b c) (eqs i).1 =
        evalKAT (fun _ ↦ p) (tripleTestVal b c) (eqs i).2) ↔
      Incorrectness b p.toRel c := by
  intro h
  have hval : ∀ {α : Type}, tripleTestVal (univ : Set α) univ = fun _ ↦ (univ : Set α) := by
    intro α; funext x; cases x <;> rfl
  let succNat : RelTopKAT ℕ := ⟨{(m, n) | n = m + 1}⟩
  let succInt : RelTopKAT ℤ := ⟨{(x, y) | y = x + 1}⟩
  have hInt : Incorrectness univ succInt.toRel univ := by
    rw [incorrectness_iff_subset_asp]
    intro y _
    rw [mem_asp]
    exact ⟨y - 1, trivial, (Int.sub_add_cancel y 1).symm⟩
  have heqZ := (h ℤ univ univ succInt).mpr hInt
  have heqN : ∀ i, evalKAT (fun _ ↦ succNat) (tripleTestVal (univ : Set ℕ) univ) (eqs i).1 =
      evalKAT (fun _ ↦ succNat) (tripleTestVal (univ : Set ℕ) univ) (eqs i).2 := by
    intro i
    rw [hval (α := ℕ)]
    exact (evalKAT_succNat_eq_iff_succInt (eqs i).1 (eqs i).2).mpr
      (by simpa only [hval (α := ℤ)] using heqZ i)
  have hNat : Incorrectness univ succNat.toRel univ := (h ℕ univ univ succNat).mp heqN
  rw [incorrectness_iff_subset_asp] at hNat
  obtain ⟨m, _, hm⟩ := mem_asp.mp (hNat (a := 0) trivial)
  exact Nat.succ_ne_zero m hm.symm

/-- Single-equation specialization of `incorrectness_inexpressible_in_KAT` (`main.tex:381`). -/
theorem incorrectness_not_expressible_by_KAT_eq (e₁ e₂ : KATExpr Unit Bool) :
    ¬ ∀ (α : Type) (b c : Set α) (p : RelTopKAT α),
      evalKAT (fun _ ↦ p) (tripleTestVal b c) e₁ =
        evalKAT (fun _ ↦ p) (tripleTestVal b c) e₂ ↔
      Incorrectness b p.toRel c := by
  intro h
  exact incorrectness_inexpressible_in_KAT (fun _ : Unit ↦ (e₁, e₂)) fun α b c p ↦ by
    simpa only [forall_const] using h α b c p

/-- Inexpressibility of angelic total correctness in `KAT` (`main.tex:394`): no family of `KAT`
equations characterizes `AngelicTotalCorrectness b p.toRel c` across all relational models. -/
theorem angelicTotalCorrectness_inexpressible_in_KAT {ι : Type u}
    (eqs : ι → KATExpr Unit Bool × KATExpr Unit Bool) :
    ¬ ∀ (α : Type) (b c : Set α) (p : RelTopKAT α),
      (∀ i, evalKAT (fun _ ↦ p) (tripleTestVal b c) (eqs i).1 =
        evalKAT (fun _ ↦ p) (tripleTestVal b c) (eqs i).2) ↔
      AngelicTotalCorrectness b p.toRel c := by
  intro h
  have hval : ∀ {α : Type}, tripleTestVal (univ : Set α) univ = fun _ ↦ (univ : Set α) := by
    intro α; funext x; cases x <;> rfl
  let predNat : RelTopKAT ℕ := ⟨{(m, n) | m = n + 1}⟩
  let predInt : RelTopKAT ℤ := ⟨{(x, y) | x = y + 1}⟩
  have hInt : AngelicTotalCorrectness univ predInt.toRel univ := by
    rw [angelicTotalCorrectness_iff_subset_awp]
    intro x _
    rw [mem_awp]
    exact ⟨x - 1, trivial, (Int.sub_add_cancel x 1).symm⟩
  have heqZ := (h ℤ univ univ predInt).mpr hInt
  have heqN : ∀ i, evalKAT (fun _ ↦ predNat) (tripleTestVal (univ : Set ℕ) univ) (eqs i).1 =
      evalKAT (fun _ ↦ predNat) (tripleTestVal (univ : Set ℕ) univ) (eqs i).2 := by
    intro i
    rw [hval (α := ℕ)]
    exact (evalKAT_predNat_eq_iff_predInt (eqs i).1 (eqs i).2).mpr
      (by simpa only [hval (α := ℤ)] using heqZ i)
  have hNat : AngelicTotalCorrectness univ predNat.toRel univ := (h ℕ univ univ predNat).mp heqN
  rw [angelicTotalCorrectness_iff_subset_awp] at hNat
  obtain ⟨n, _, hn⟩ := mem_awp.mp (hNat (a := 0) trivial)
  exact Nat.succ_ne_zero n hn.symm

/-- Inexpressibility of demonic total correctness in `KAT` (`main.tex:394`, citing von Wright
2002): no family of `KAT` equations characterizes `DemonicTotalCorrectness b p.toRel c` across all
relational models. -/
theorem demonicTotalCorrectness_inexpressible_in_KAT {ι : Type u}
    (eqs : ι → KATExpr Unit Bool × KATExpr Unit Bool) :
    ¬ ∀ (α : Type) (b c : Set α) (p : RelTopKAT α),
      (∀ i, evalKAT (fun _ ↦ p) (tripleTestVal b c) (eqs i).1 =
        evalKAT (fun _ ↦ p) (tripleTestVal b c) (eqs i).2) ↔
      DemonicTotalCorrectness b p.toRel c := by
  intro h
  have hval : ∀ {α : Type}, tripleTestVal (univ : Set α) univ = fun _ ↦ (univ : Set α) := by
    intro α; funext x; cases x <;> rfl
  let predNat : RelTopKAT ℕ := ⟨{(m, n) | m = n + 1}⟩
  let predInt : RelTopKAT ℤ := ⟨{(x, y) | x = y + 1}⟩
  have hInt : DemonicTotalCorrectness univ predInt.toRel univ := by
    rw [demonicTotalCorrectness_iff_subset_dwp]
    intro x _
    rw [mem_dwp]
    exact ⟨⟨x - 1, (Int.sub_add_cancel x 1).symm⟩, fun _ _ ↦ trivial⟩
  have heqZ := (h ℤ univ univ predInt).mpr hInt
  have heqN : ∀ i, evalKAT (fun _ ↦ predNat) (tripleTestVal (univ : Set ℕ) univ) (eqs i).1 =
      evalKAT (fun _ ↦ predNat) (tripleTestVal (univ : Set ℕ) univ) (eqs i).2 := by
    intro i
    rw [hval (α := ℕ)]
    exact (evalKAT_predNat_eq_iff_predInt (eqs i).1 (eqs i).2).mpr
      (by simpa only [hval (α := ℤ)] using heqZ i)
  have hNat : DemonicTotalCorrectness univ predNat.toRel univ := (h ℕ univ univ predNat).mp heqN
  rw [demonicTotalCorrectness_iff_subset_dwp] at hNat
  obtain ⟨⟨n, hn⟩, _⟩ := mem_dwp.mp (hNat (a := 0) trivial)
  exact Nat.succ_ne_zero n hn.symm

end KATInexpressibility

section NonterminationAndTopKAT

variable {α : Type u}

/-- Nondeterministic program semantics with explicit nontermination (`main.tex:394-395`):
`(s, some s') ∈ P` denotes a terminating execution from `s` to `s'`, while `(s, none) ∈ P`
denotes a diverging execution from `s`. -/
abbrev DivProgram (α : Type u) : Type u := SetRel α (Option α)

/-- Terminating input-output relation obtained by forgetting nonterminating executions
(`main.tex:395`). -/
def terminatingRel (P : DivProgram α) : RelTopKAT α :=
  ⟨{(s, s') | (s, some s') ∈ P}⟩

/-- Demonic total correctness with explicit nontermination (`main.tex:176, 388, 394-395`): every
initial state in `b` has a terminating execution, has no diverging execution, and all of its
terminating executions land in `c`. -/
def DemonicTotalCorrectnessDiv (b : Set α) (P : DivProgram α) (c : Set α) : Prop :=
  ∀ ⦃s⦄, s ∈ b → (∃ s', (s, some s') ∈ P) ∧ ¬ (s, none) ∈ P ∧ ∀ ⦃s'⦄, (s, some s') ∈ P → s' ∈ c

/-- Angelic total correctness with explicit nontermination (`main.tex:388-396`): from every initial
state in `b`, there exists a terminating execution landing in `c`. -/
def AngelicTotalCorrectnessDiv (b : Set α) (P : DivProgram α) (c : Set α) : Prop :=
  ∀ ⦃s⦄, s ∈ b → ∃ s' ∈ c, (s, some s') ∈ P

/-- Angelic total correctness with explicit nontermination depends only on the terminating relation
and is characterized by `b * p * c * ⊤ = b * ⊤` in `TopKAT` (`main.tex:396-410`). -/
theorem angelicTotalCorrectnessDiv_iff_topKAT (b c : Set α) (P : DivProgram α) :
    AngelicTotalCorrectnessDiv b P c ↔
      RelTopKAT.test b * terminatingRel P * RelTopKAT.test c * ⊤ = RelTopKAT.test b * ⊤ := by
  rw [bpc_top_eq_b_top_iff_angelicTotalCorrectness, angelicTotalCorrectness_iff_subset_awp]
  constructor
  · intro h s hs
    rw [mem_awp]
    exact h hs
  · intro h s hs
    exact mem_awp.mp (h hs)

/-- Witness pair `skip` and `skip [] diverge` on any nonempty state space (`main.tex:394-395`):
they have identical terminating relations, yet `skip` satisfies demonic total correctness while
`skip [] diverge` does not. -/
theorem exists_same_terminatingRel_different_demonicTotalCorrectnessDiv [Nonempty α] :
    ∃ P₁ P₂ : DivProgram α,
      terminatingRel P₁ = terminatingRel P₂ ∧
      DemonicTotalCorrectnessDiv univ P₁ univ ∧
      ¬ DemonicTotalCorrectnessDiv univ P₂ univ := by
  let P₁ : DivProgram α := {p | p.2 = some p.1}
  let P₂ : DivProgram α := {p | p.2 = some p.1 ∨ p.2 = none}
  refine ⟨P₁, P₂, ?_, ?_, ?_⟩
  · ext ⟨s, s'⟩
    simp only [terminatingRel, P₁, P₂, mem_ofPred_eq, reduceCtorEq, or_false]
  · intro s _
    refine ⟨⟨s, rfl⟩, ?_, fun _ _ ↦ trivial⟩
    intro h
    cases h
  · intro h
    obtain ⟨s₀⟩ := ‹Nonempty α›
    exact (h (s := s₀) trivial).2.1 (Or.inr rfl)

/-- Inexpressibility of demonic total correctness with nontermination in relational `TopKAT`
(`main.tex:394-395`): no family of `TopKAT` equations evaluated on the terminating relation
`terminatingRel P` can characterize `DemonicTotalCorrectnessDiv`. -/
theorem demonicTotalCorrectnessDiv_inexpressible_in_relTopKAT [Nonempty α] {ι : Type v}
    (eqs : ι → TopKATExpr Unit Bool × TopKATExpr Unit Bool) :
    ¬ ∀ (b c : Set α) (P : DivProgram α),
      (∀ i, evalTopKAT (fun _ ↦ terminatingRel P) (tripleTestVal b c) (eqs i).1 =
        evalTopKAT (fun _ ↦ terminatingRel P) (tripleTestVal b c) (eqs i).2) ↔
      DemonicTotalCorrectnessDiv b P c := by
  intro h
  obtain ⟨P₁, P₂, hrel, hP₁, hnotP₂⟩ :=
    exists_same_terminatingRel_different_demonicTotalCorrectnessDiv (α := α)
  have heq₁ := (h univ univ P₁).mpr hP₁
  rw [hrel] at heq₁
  exact hnotP₂ ((h univ univ P₂).mp heq₁)

end NonterminationAndTopKAT

end Papers.arxiv_2312_09662
