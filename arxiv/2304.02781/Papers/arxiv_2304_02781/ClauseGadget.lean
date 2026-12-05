module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Kozachinskiy, "Inapproximability
   of sufficient reasons for decision trees", arXiv:2304.02781,
   https://arxiv.org/abs/2304.02781. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_02781.Defs
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Clause Gadget `L_C`, Read-Once Laws, and Fat-Word Bound (`arXiv:2304.02781`, Section 4)

Formalizes the decision-tree constructions and probability analyses from Section 4 of
`main.tex`:

* Read-once / disjoint-variable composition laws for `evalProb`.
* `clauseTree` (`L_C`) and **Lemma `\ref{cases}`** (`lemma_cases_good`, `lemma_cases_bad`,
  `main.tex:226-233`).
* Central binomial lower bound `choose_two_mul_div_pow_ge` (`main.tex:279`).
* Base decision tree `buildL` (`L`, `main.tex:216-225`) with completeness `7 / 8` and soundness
  `≤ 7 / 8 - 1 / (128 * √l)` (`main.tex:245-283`).
* Gap-amplified repeated tree `repeatTree` (`T`, `main.tex:202-212`) with Hoeffding completeness
  `≥ 1 - κ` and soundness `< κ`.

## Main definitions

* `queriesSet`, `dtBind`: queried variable set and leaf-substitution composition of decision trees.
* `clauseTreeAux`, `clauseTree`, `IsGoodClauseInput`: the clause gadget `L_C`.
* `numVarsOf`, `paramL`, `buildLTree`, `buildL`: the base decision tree `L`.
* `repeatCopies`, `repeatThresh`, `repeatTree`, `buildRepeatTree`: the `K`-fold repeated tree `T`.

## Main results

* `lemma_cases_good`, `lemma_cases_bad`: **Lemma `\ref{cases}`** (`main.tex:226-233`).
* `evalProb_buildL_completeness`, `evalProb_buildL_soundness`.
* `evalProb_buildRepeatTree_completeness`, `evalProb_buildRepeatTree_soundness`.
-/

public section

namespace Papers.arxiv_2304_02781

open Cslib Cslib.BitString Cslib.Probability

/-! ### Part 1: Read-once and disjoint-variable laws for `evalProb` -/

/-- Set of variable indices queried anywhere in a decision tree. -/
@[expose] def queriesSet {α : Type*} [DecidableEq α] : DecisionTree α Bool → Finset α
  | .leaf _ => ∅
  | .node i t₀ t₁ => insert i (queriesSet t₀ ∪ queriesSet t₁)

@[simp]
theorem queriesSet_leaf {α : Type*} [DecidableEq α] (b : Bool) :
    queriesSet (.leaf b : DecisionTree α Bool) = ∅ := rfl

@[simp]
theorem queriesSet_node {α : Type*} [DecidableEq α] (i : α) (t₀ t₁ : DecisionTree α Bool) :
    queriesSet (.node i t₀ t₁) = insert i (queriesSet t₀ ∪ queriesSet t₁) := rfl

/-- Evaluating a decision tree depends only on the coordinates in `queriesSet`. -/
theorem eval_eq_of_eq_on_queries {α : Type*} [DecidableEq α] (t : DecisionTree α Bool)
    {x x' : α → Bool} (h : ∀ i ∈ queriesSet t, x i = x' i) :
    t.eval x = t.eval x' := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [DecisionTree.eval]
    have hi : x i = x' i := h i (by simp [queriesSet])
    rw [hi]
    cases x' i
    · exact ih₀ fun j hj => h j (by simp [queriesSet, hj])
    · exact ih₁ fun j hj => h j (by simp [queriesSet, hj])

/-- Leaf substitution (monadic bind) for decision trees: replace `.leaf b` by `g b`. -/
@[expose] def dtBind {α : Type*} : DecisionTree α Bool → (Bool → DecisionTree α Bool) →
    DecisionTree α Bool
  | .leaf b, g => g b
  | .node i t₀ t₁, g => .node i (dtBind t₀ g) (dtBind t₁ g)

@[simp]
theorem dtBind_leaf {α : Type*} (b : Bool) (g : Bool → DecisionTree α Bool) :
    dtBind (.leaf b) g = g b := rfl

@[simp]
theorem dtBind_node {α : Type*} (i : α) (t₀ t₁ : DecisionTree α Bool)
    (g : Bool → DecisionTree α Bool) :
    dtBind (.node i t₀ t₁) g = .node i (dtBind t₀ g) (dtBind t₁ g) := rfl

/-- Evaluating `dtBind t g` equals evaluating `g (t.eval x)`. -/
theorem eval_dtBind {α : Type*} (t : DecisionTree α Bool) (g : Bool → DecisionTree α Bool)
    (x : α → Bool) : (dtBind t g).eval x = (g (t.eval x)).eval x := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    simp only [dtBind, DecisionTree.eval]
    cases x i <;> [exact ih₀; exact ih₁]

/-- Queried variables of `dtBind t g` are contained in `queriesSet t ∪ queriesSet (g false) ∪ ...`.
-/
theorem queriesSet_dtBind_subset {α : Type*} [DecidableEq α] (t : DecisionTree α Bool)
    (g : Bool → DecisionTree α Bool) :
    queriesSet (dtBind t g) ⊆ queriesSet t ∪ queriesSet (g false) ∪ queriesSet (g true) := by
  induction t with
  | leaf b =>
    cases b <;> intro j hj <;> simp [dtBind, queriesSet] at hj ⊢ <;> tauto
  | node i t₀ t₁ ih₀ ih₁ =>
    intro j hj
    simp only [dtBind, queriesSet, Finset.mem_insert, Finset.mem_union] at hj ⊢
    rcases hj with rfl | h₀ | h₁
    · left; left; left; rfl
    · have := ih₀ h₀
      simp only [Finset.mem_union] at this
      tauto
    · have := ih₁ h₁
      simp only [Finset.mem_union] at this
      tauto

/-- Updating a partial input at a coordinate outside `queriesSet t` does not change `evalProb`. -/
private theorem evalProb_update_of_not_mem {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (y : PartialAssignment (Fin n)) {i : Fin n} (hi : i ∉ queriesSet t) (b : Bool)
    (hyi : y i = none) :
    evalProb t (Function.update y i (some b)) = evalProb t y := by
  classical
  let y' := Function.update y i (some b)
  let flip (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)
  have hflip_inv : ∀ x, flip (flip x) = x := fun x => by
    funext j
    by_cases hj : j = i
    · subst hj; simp [flip]
    · simp [flip, hj]
  have hflip_eval : ∀ x, t.eval (flip x) = t.eval x := fun x =>
    eval_eq_of_eq_on_queries t fun j hj => by
      have hne : j ≠ i := fun h => hi (h ▸ hj)
      simp [flip, hne]
  have hcomp_eq : completions y' = (completions y).filter fun x => x i = b := by
    ext x
    rw [Finset.mem_filter, mem_completions_iff, mem_completions_iff]
    constructor
    · intro h
      refine ⟨fun j c hj => ?_, h i b (by simp [y'])⟩
      by_cases hji : j = i
      · subst hji; simp [hyi] at hj
      · exact h j c (by simp [y', hji, hj])
    · rintro ⟨h, hxi⟩ j c hj
      by_cases hji : j = i
      · subst hji
        simp only [y', Function.update_self, Option.some.injEq] at hj
        exact hj ▸ hxi
      · simp only [y', Function.update_of_ne hji] at hj
        exact h j c hj
  have hcard_half : (completions y).card = 2 * (completions y').card := by
    rw [card_completions_eq_two_pow, card_completions_eq_two_pow]
    have hset : (Finset.univ.filter fun j : Fin n => y' j = none) =
        (Finset.univ.filter fun j : Fin n => y j = none).erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y']
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    have hmem : i ∈ Finset.univ.filter fun j : Fin n => y j = none :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hyi⟩
    rw [hset, Finset.card_erase_of_mem hmem]
    have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n => y j = none).card :=
      Finset.card_pos.2 ⟨i, hmem⟩
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hgood_half : ((completions y).filter fun x => t.eval x = true).card =
      2 * ((completions y').filter fun x => t.eval x = true).card := by
    have hpart : ((completions y).filter fun x => t.eval x = true) =
        ((completions y).filter fun x => t.eval x = true ∧ x i = b) ∪
        ((completions y).filter fun x => t.eval x = true ∧ x i = !b) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · intro ⟨hx, ht⟩
        cases hxb : x i <;> cases b <;> simp_all
      · rintro (⟨hx, ht, _⟩ | ⟨hx, ht, _⟩) <;> exact ⟨hx, ht⟩
    have hdisj : Disjoint ((completions y).filter fun x => t.eval x = true ∧ x i = b)
        ((completions y).filter fun x => t.eval x = true ∧ x i = !b) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      have hb1 := (Finset.mem_filter.1 h1).2.2
      have hb2 := (Finset.mem_filter.1 h2).2.2
      rw [hb1] at hb2; cases b <;> simp at hb2
    have hbij : ((completions y).filter fun x => t.eval x = true ∧ x i = !b).card =
        ((completions y).filter fun x => t.eval x = true ∧ x i = b).card := by
      refine Finset.card_bij (fun x _ => flip x) (fun x hx => ?_)
        (fun x₁ _ x₂ _ h => by have := congrArg flip h; simpa [hflip_inv] using this)
        (fun x hx => ⟨flip x, ?_, hflip_inv x⟩)
      · obtain ⟨hx, ht, hxi⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨?_, by rwa [hflip_eval], by simp [flip, hxi]⟩
        rw [mem_completions_iff] at hx ⊢
        intro j c hj
        by_cases hji : j = i
        · subst hji; simp [hyi] at hj
        · simpa [flip, hji] using hx j c hj
      · obtain ⟨hx, ht, hxi⟩ := Finset.mem_filter.1 hx
        refine Finset.mem_filter.2 ⟨?_, by rwa [hflip_eval], by simp [flip, hxi]⟩
        rw [mem_completions_iff] at hx ⊢
        intro j c hj
        by_cases hji : j = i
        · subst hji; simp [hyi] at hj
        · simpa [flip, hji] using hx j c hj
    have heq1 : ((completions y).filter fun x => t.eval x = true ∧ x i = b) =
        ((completions y').filter fun x => t.eval x = true) := by
      rw [hcomp_eq]; ext x; simp only [Finset.mem_filter]; tauto
    rw [hpart, Finset.card_union_of_disjoint hdisj, hbij, heq1, two_mul]
  rw [evalProb_eq_iff]
  have hmul := evalProb_mul_card_completions t y
  have h1 : ((completions y).card : ℝ) = 2 * ((completions y').card : ℝ) := by
    exact_mod_cast hcard_half
  have h2 : (((completions y).filter fun x => t.eval x = true).card : ℝ) =
      2 * (((completions y').filter fun x => t.eval x = true).card : ℝ) := by
    exact_mod_cast hgood_half
  dsimp only [y'] at h1 h2
  rw [h1, h2] at hmul
  have h3 : evalProb t y * (2 * ((completions (Function.update y i (some b))).card : ℝ)) =
      2 * (evalProb t y * ((completions (Function.update y i (some b))).card : ℝ)) := by
    ring
  linarith

/-- **Read-once node rule for `evalProb`**: if `i` is not queried in `t₀` or `t₁`, then `evalProb`
at `.node i t₀ t₁` splits cleanly according to `y i`. -/
theorem evalProb_node_of_not_mem {n : ℕ} {i : Fin n} {t₀ t₁ : DecisionTree (Fin n) Bool}
    (h₀ : i ∉ queriesSet t₀) (h₁ : i ∉ queriesSet t₁) (y : PartialAssignment (Fin n)) :
    evalProb (.node i t₀ t₁) y =
      match y i with
      | some false => evalProb t₀ y
      | some true => evalProb t₁ y
      | none => (evalProb t₀ y + evalProb t₁ y) / 2 := by
  classical
  cases hy : y i with
  | some b =>
    cases b
    · have heq : ((completions y).filter fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
          ((completions y).filter fun x => t₀.eval x = true) := by
        ext x
        simp only [Finset.mem_filter]
        refine and_congr_right fun hx => ?_
        have hxi : x i = false := (mem_completions_iff.1 hx) i false hy
        simp [DecisionTree.eval, hxi]
      rw [evalProb_eq_iff, heq, evalProb_mul_card_completions]
    · have heq : ((completions y).filter fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
          ((completions y).filter fun x => t₁.eval x = true) := by
        ext x
        simp only [Finset.mem_filter]
        refine and_congr_right fun hx => ?_
        have hxi : x i = true := (mem_completions_iff.1 hx) i true hy
        simp [DecisionTree.eval, hxi]
      rw [evalProb_eq_iff, heq, evalProb_mul_card_completions]
  | none =>
    let y₀ := Function.update y i (some false)
    let y₁ := Function.update y i (some true)
    have hcomp0 : completions y₀ = (completions y).filter fun x => x i = false := by
      ext x
      rw [Finset.mem_filter, mem_completions_iff, mem_completions_iff]
      constructor
      · intro h
        refine ⟨fun j c hj => ?_, h i false (by simp [y₀])⟩
        by_cases hji : j = i
        · subst hji; simp [hy] at hj
        · exact h j c (by simp [y₀, hji, hj])
      · rintro ⟨h, hxi⟩ j c hj
        by_cases hji : j = i
        · subst hji; simp only [y₀, Function.update_self, Option.some.injEq] at hj; exact hj ▸ hxi
        · simp only [y₀, Function.update_of_ne hji] at hj; exact h j c hj
    have hcomp1 : completions y₁ = (completions y).filter fun x => x i = true := by
      ext x
      rw [Finset.mem_filter, mem_completions_iff, mem_completions_iff]
      constructor
      · intro h
        refine ⟨fun j c hj => ?_, h i true (by simp [y₁])⟩
        by_cases hji : j = i
        · subst hji; simp [hy] at hj
        · exact h j c (by simp [y₁, hji, hj])
      · rintro ⟨h, hxi⟩ j c hj
        by_cases hji : j = i
        · subst hji; simp only [y₁, Function.update_self, Option.some.injEq] at hj; exact hj ▸ hxi
        · simp only [y₁, Function.update_of_ne hji] at hj; exact h j c hj
    have hcard0 : (completions y).card = 2 * (completions y₀).card := by
      rw [card_completions_eq_two_pow, card_completions_eq_two_pow]
      have hset : (Finset.univ.filter fun j : Fin n => y₀ j = none) =
          (Finset.univ.filter fun j : Fin n => y j = none).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y₀]
        by_cases hji : j = i <;> simp [hji]
      have hmem : i ∈ Finset.univ.filter fun j : Fin n => y j = none :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
      rw [hset, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n => y j = none).card :=
        Finset.card_pos.2 ⟨i, hmem⟩
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have hcard1 : (completions y).card = 2 * (completions y₁).card := by
      rw [card_completions_eq_two_pow, card_completions_eq_two_pow]
      have hset : (Finset.univ.filter fun j : Fin n => y₁ j = none) =
          (Finset.univ.filter fun j : Fin n => y j = none).erase i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, y₁]
        by_cases hji : j = i <;> simp [hji]
      have hmem : i ∈ Finset.univ.filter fun j : Fin n => y j = none :=
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hy⟩
      rw [hset, Finset.card_erase_of_mem hmem]
      have hpos : 1 ≤ (Finset.univ.filter fun j : Fin n => y j = none).card :=
        Finset.card_pos.2 ⟨i, hmem⟩
      rw [← pow_succ', Nat.sub_add_cancel hpos]
    have hsplit : ((completions y).filter fun x => (DecisionTree.node i t₀ t₁).eval x = true) =
        ((completions y₀).filter fun x => t₀.eval x = true) ∪
        ((completions y₁).filter fun x => t₁.eval x = true) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_union, hcomp0, hcomp1, DecisionTree.eval]
      cases hxi : x i <;> simp [hxi]
    have hdisj : Disjoint ((completions y₀).filter fun x => t₀.eval x = true)
        ((completions y₁).filter fun x => t₁.eval x = true) := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      have h0' := (mem_completions_iff.1 (Finset.mem_filter.1 hx0).1) i false (by simp [y₀])
      have h1' := (mem_completions_iff.1 (Finset.mem_filter.1 hx1).1) i true (by simp [y₁])
      rw [h0'] at h1'; simp at h1'
    have he0 : evalProb t₀ y₀ = evalProb t₀ y := evalProb_update_of_not_mem t₀ y h₀ false hy
    have he1 : evalProb t₁ y₁ = evalProb t₁ y := evalProb_update_of_not_mem t₁ y h₁ true hy
    rw [← he0, ← he1, evalProb_eq_iff, hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
      ← evalProb_mul_card_completions t₀ y₀, ← evalProb_mul_card_completions t₁ y₁]
    have hc0 : ((completions y).card : ℝ) = 2 * ((completions y₀).card : ℝ) := by
      exact_mod_cast hcard0
    have hc1 : ((completions y).card : ℝ) = 2 * ((completions y₁).card : ℝ) := by
      exact_mod_cast hcard1
    have hceq : ((completions y₀).card : ℝ) = ((completions y₁).card : ℝ) := by linarith
    rw [hc0, ← hceq]
    ring

/-- A decision tree is read-once (no variable is queried twice along any root-to-leaf path). -/
@[expose] def IsReadOnce {α : Type*} [DecidableEq α] : DecisionTree α Bool → Prop
  | .leaf _ => True
  | .node i t₀ t₁ => i ∉ queriesSet t₀ ∧ i ∉ queriesSet t₁ ∧ IsReadOnce t₀ ∧ IsReadOnce t₁

@[simp]
theorem isReadOnce_leaf {α : Type*} [DecidableEq α] (b : Bool) :
    IsReadOnce (.leaf b : DecisionTree α Bool) := trivial

theorem IsReadOnce.node {α : Type*} [DecidableEq α] {i : α} {t₀ t₁ : DecisionTree α Bool}
    (h₀ : i ∉ queriesSet t₀) (h₁ : i ∉ queriesSet t₁)
    (hr₀ : IsReadOnce t₀) (hr₁ : IsReadOnce t₁) :
    IsReadOnce (.node i t₀ t₁) :=
  ⟨h₀, h₁, hr₀, hr₁⟩

theorem IsReadOnce.not_mem_left {α : Type*} [DecidableEq α] {i : α}
    {t₀ t₁ : DecisionTree α Bool} (h : IsReadOnce (.node i t₀ t₁)) : i ∉ queriesSet t₀ :=
  h.1

theorem IsReadOnce.not_mem_right {α : Type*} [DecidableEq α] {i : α}
    {t₀ t₁ : DecisionTree α Bool} (h : IsReadOnce (.node i t₀ t₁)) : i ∉ queriesSet t₁ :=
  h.2.1

theorem IsReadOnce.left {α : Type*} [DecidableEq α] {i : α}
    {t₀ t₁ : DecisionTree α Bool} (h : IsReadOnce (.node i t₀ t₁)) : IsReadOnce t₀ :=
  h.2.2.1

theorem IsReadOnce.right {α : Type*} [DecidableEq α] {i : α}
    {t₀ t₁ : DecisionTree α Bool} (h : IsReadOnce (.node i t₀ t₁)) : IsReadOnce t₁ :=
  h.2.2.2

/-- **Disjoint-variable composition law for `evalProb`**: if `t` is read-once and its queried
variables are disjoint from those of `g false` and `g true`, then
`evalProb (dtBind t g) y =
  evalProb t y * evalProb (g true) y + (1 - evalProb t y) * evalProb (g false) y`. -/
theorem evalProb_dtBind_disjoint {n : ℕ} (t : DecisionTree (Fin n) Bool)
    (g : Bool → DecisionTree (Fin n) Bool) (ht : IsReadOnce t)
    (hdisj0 : Disjoint (queriesSet t) (queriesSet (g false)))
    (hdisj1 : Disjoint (queriesSet t) (queriesSet (g true)))
    (y : PartialAssignment (Fin n)) :
    evalProb (dtBind t g) y =
      evalProb t y * evalProb (g true) y + (1 - evalProb t y) * evalProb (g false) y := by
  induction t with
  | leaf b =>
    simp only [dtBind, evalProb_leaf]
    cases b <;> simp
  | node i t₀ t₁ ih₀ ih₁ =>
    obtain ⟨hi0, hi1, hr0, hr1⟩ := ht
    have hsub0 : queriesSet t₀ ⊆ queriesSet (.node i t₀ t₁) := fun j hj => by
      simp [queriesSet, hj]
    have hsub1 : queriesSet t₁ ⊆ queriesSet (.node i t₀ t₁) := fun j hj => by
      simp [queriesSet, hj]
    have hi_g0 : i ∉ queriesSet (g false) :=
      Finset.disjoint_left.1 hdisj0 (by simp [queriesSet])
    have hi_g1 : i ∉ queriesSet (g true) :=
      Finset.disjoint_left.1 hdisj1 (by simp [queriesSet])
    have hnot0 : i ∉ queriesSet (dtBind t₀ g) := fun h => by
      have := queriesSet_dtBind_subset t₀ g h
      simp only [Finset.mem_union] at this
      tauto
    have hnot1 : i ∉ queriesSet (dtBind t₁ g) := fun h => by
      have := queriesSet_dtBind_subset t₁ g h
      simp only [Finset.mem_union] at this
      tauto
    rw [dtBind, evalProb_node_of_not_mem hnot0 hnot1, evalProb_node_of_not_mem hi0 hi1]
    have h0 := ih₀ hr0 (Finset.disjoint_of_subset_left hsub0 hdisj0)
      (Finset.disjoint_of_subset_left hsub0 hdisj1)
    have h1 := ih₁ hr1 (Finset.disjoint_of_subset_left hsub1 hdisj0)
      (Finset.disjoint_of_subset_left hsub1 hdisj1)
    cases y i with
    | some b => cases b <;> [exact h0; exact h1]
    | none => simp only [h0, h1]; ring

/-! ### Part 2: The clause gadget `L_C` and Lemma `\ref{cases}` (`main.tex:222-243`) -/

/-- Auxiliary builder for `L_C`: queries every variable in `c` in order, tracking the count of
`0`-branches (`zeros`), and then queries `zIdx`, outputting `1` iff `zeros = 1` or
`(zeros = 0 ∧ z = 0)`. -/
@[expose] def clauseTreeAux : List ℕ → ℕ → ℕ → DecisionTree ℕ Bool
  | [], zIdx, zeros =>
      .node zIdx (.leaf (decide (zeros ≤ 1))) (.leaf (decide (zeros = 1)))
  | v :: vs, zIdx, zeros =>
      .node v (clauseTreeAux vs zIdx (zeros + 1)) (clauseTreeAux vs zIdx zeros)

@[simp]
theorem clauseTreeAux_nil (zIdx zeros : ℕ) :
    clauseTreeAux [] zIdx zeros =
      .node zIdx (.leaf (decide (zeros ≤ 1))) (.leaf (decide (zeros = 1))) := rfl

@[simp]
theorem clauseTreeAux_cons (v : ℕ) (vs : List ℕ) (zIdx zeros : ℕ) :
    clauseTreeAux (v :: vs) zIdx zeros =
      .node v (clauseTreeAux vs zIdx (zeros + 1)) (clauseTreeAux vs zIdx zeros) := rfl

/-- Map a `DecisionTree ℕ Bool` whose queries are all `< N` into `DecisionTree (Fin N) Bool`. -/
@[expose] def toFinTree (N : ℕ) : DecisionTree ℕ Bool → DecisionTree (Fin N) Bool
  | .leaf b => .leaf b
  | .node i t₀ t₁ =>
      if h : i < N then .node ⟨i, h⟩ (toFinTree N t₀) (toFinTree N t₁) else .leaf false

@[simp]
theorem toFinTree_leaf (N : ℕ) (b : Bool) :
    toFinTree N (.leaf b) = .leaf b := rfl

@[simp]
theorem toFinTree_node (N i : ℕ) (t₀ t₁ : DecisionTree ℕ Bool) :
    toFinTree N (.node i t₀ t₁) =
      if h : i < N then .node ⟨i, h⟩ (toFinTree N t₀) (toFinTree N t₁) else .leaf false := rfl

/-- `toFinTree N t` maps back to `t` under `mapQueries Fin.val` when all queries are `< N`. -/
theorem mapQueries_toFinTree {N : ℕ} (t : DecisionTree ℕ Bool)
    (hlt : ∀ i ∈ queriesSet t, i < N) :
    (toFinTree N t).mapQueries Fin.val = t := by
  induction t with
  | leaf b => rfl
  | node i t₀ t₁ ih₀ ih₁ =>
    have hi : i < N := hlt i (by simp [queriesSet])
    simp only [toFinTree, hi, ↓reduceDIte, DecisionTree.mapQueries]
    rw [ih₀ (fun j hj => hlt j (by simp [queriesSet, hj])),
      ih₁ (fun j hj => hlt j (by simp [queriesSet, hj]))]

/-- Queries of `clauseTreeAux c zIdx zeros` are exactly `c ∪ {zIdx}`. -/
theorem queriesSet_clauseTreeAux (c : List ℕ) (zIdx zeros : ℕ) :
    queriesSet (clauseTreeAux c zIdx zeros) = insert zIdx c.toFinset := by
  induction c generalizing zeros with
  | nil => simp [clauseTreeAux, queriesSet]
  | cons v vs ih =>
    ext j
    simp only [clauseTreeAux, queriesSet, ih, List.toFinset_cons, Finset.mem_insert,
      Finset.mem_union]
    tauto

/-- Queries of `toFinTree N t` have their `.val` inside `queriesSet t`. -/
theorem mem_queriesSet_toFinTree_val {N : ℕ} {t : DecisionTree ℕ Bool} {i : Fin N}
    (hi : i ∈ queriesSet (toFinTree N t)) : i.val ∈ queriesSet t := by
  induction t with
  | leaf b => simp at hi
  | node v t₀ t₁ ih₀ ih₁ =>
    simp only [toFinTree] at hi
    split_ifs at hi with hv
    · simp only [queriesSet, Finset.mem_insert, Finset.mem_union] at hi ⊢
      rcases hi with rfl | h₀ | h₁
      · left; rfl
      · right; left; exact ih₀ h₀
      · right; right; exact ih₁ h₁
    · simp [queriesSet] at hi

/-- `toFinTree N (clauseTreeAux c zIdx zeros)` is read-once whenever `c.Nodup` and `zIdx ∉ c`. -/
theorem isReadOnce_toFinTree_clauseTreeAux {N : ℕ} (c : List ℕ) (zIdx zeros : ℕ)
    (hnd : c.Nodup) (hz : zIdx ∉ c) :
    IsReadOnce (toFinTree N (clauseTreeAux c zIdx zeros)) := by
  induction c generalizing zeros with
  | nil =>
    simp only [clauseTreeAux, toFinTree]
    split_ifs <;> simp [IsReadOnce, queriesSet]
  | cons v vs ih =>
    obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.1 hnd
    have hz_vs : zIdx ∉ vs := fun h => hz (List.mem_cons_of_mem _ h)
    have hzv : zIdx ≠ v := fun h => hz (h ▸ List.mem_cons_self ..)
    simp only [clauseTreeAux, toFinTree]
    split_ifs with hv
    · refine ⟨?_, ?_, ih (zeros + 1) hnd_vs hz_vs, ih zeros hnd_vs hz_vs⟩
      · intro hmem
        have := mem_queriesSet_toFinTree_val hmem
        rw [queriesSet_clauseTreeAux] at this
        simp only [Finset.mem_insert, List.mem_toFinset] at this
        exact this.elim hzv.symm hv_not
      · intro hmem
        have := mem_queriesSet_toFinTree_val hmem
        rw [queriesSet_clauseTreeAux] at this
        simp only [Finset.mem_insert, List.mem_toFinset] at this
        exact this.elim hzv.symm hv_not
    · simp [IsReadOnce]

/-- Exact evaluation probability of `toFinTree N (clauseTreeAux c zIdx zeros)` on a `{1, ⊥}`
partial input `p` (`zeros` = 0, 1, or ≥ 2). -/
private theorem evalProb_clauseTreeAux_exact {N : ℕ} (c : List ℕ) (zIdx : ℕ)
    (hnd : c.Nodup) (hc : ∀ v ∈ c, v < N) (hz : zIdx < N) (hzc : zIdx ∉ c)
    (p : PartialAssignment (Fin N)) (hp : IsOneBot p) :
    ∀ zeros : ℕ,
      let u := c.countP fun v => if h : v < N then decide (p ⟨v, h⟩ = none) else false
      evalProb (toFinTree N (clauseTreeAux c zIdx zeros)) p =
        match zeros with
        | 0 =>
          match u with
          | 0 => if p ⟨zIdx, hz⟩ = none then (1 : ℝ) / 2 else 0
          | _ => (u : ℝ) / (2 : ℝ) ^ u +
              (if p ⟨zIdx, hz⟩ = none then 1 / (2 : ℝ) ^ (u + 1) else 0)
        | 1 => 1 / (2 : ℝ) ^ u
        | _ + 2 => 0 := by
  induction c with
  | nil =>
    intro zeros
    simp only [clauseTreeAux, toFinTree, hz, ↓reduceDIte, List.countP_nil]
    have hnot : (⟨zIdx, hz⟩ : Fin N) ∉ queriesSet (.leaf (decide (zeros ≤ 1))) ∧
        (⟨zIdx, hz⟩ : Fin N) ∉ queriesSet (.leaf (decide (zeros = 1))) := by
      simp [queriesSet]
    rw [evalProb_node_of_not_mem hnot.1 hnot.2, evalProb_leaf, evalProb_leaf]
    rcases zeros with _ | _ | zeros
    · cases hzp : p ⟨zIdx, hz⟩ with
      | none => simp
      | some b =>
        cases b
        · exact absurd hzp (hp _)
        · simp
    · cases hzp : p ⟨zIdx, hz⟩ with
      | none => simp
      | some b =>
        cases b
        · exact absurd hzp (hp _)
        · simp
    · cases hzp : p ⟨zIdx, hz⟩ with
      | none => simp
      | some b =>
        cases b
        · exact absurd hzp (hp _)
        · simp
  | cons v vs ih =>
    obtain ⟨hv_not, hnd_vs⟩ := List.nodup_cons.1 hnd
    have hvs_lt : ∀ w ∈ vs, w < N := fun w hw => hc w (List.mem_cons_of_mem _ hw)
    have hv_lt : v < N := hc v (List.mem_cons_self ..)
    have hzv : zIdx ≠ v := fun h => hzc (h ▸ List.mem_cons_self ..)
    have hz_vs : zIdx ∉ vs := fun h => hzc (List.mem_cons_of_mem _ h)
    intro zeros
    simp only [clauseTreeAux, toFinTree, hv_lt, ↓reduceDIte]
    have hnot1 : (⟨v, hv_lt⟩ : Fin N) ∉
        queriesSet (toFinTree N (clauseTreeAux vs zIdx (zeros + 1))) := fun hmem => by
      have := mem_queriesSet_toFinTree_val hmem
      rw [queriesSet_clauseTreeAux] at this
      simp only [Finset.mem_insert, List.mem_toFinset] at this
      exact this.elim hzv.symm hv_not
    have hnot0 : (⟨v, hv_lt⟩ : Fin N) ∉
        queriesSet (toFinTree N (clauseTreeAux vs zIdx zeros)) := fun hmem => by
      have := mem_queriesSet_toFinTree_val hmem
      rw [queriesSet_clauseTreeAux] at this
      simp only [Finset.mem_insert, List.mem_toFinset] at this
      exact this.elim hzv.symm hv_not
    rw [evalProb_node_of_not_mem hnot1 hnot0]
    have ih1 := ih hnd_vs hvs_lt hz_vs (zeros + 1)
    have ih0 := ih hnd_vs hvs_lt hz_vs zeros
    cases hvp : p ⟨v, hv_lt⟩ with
    | some b =>
      cases b
      · exact absurd hvp (hp _)
      · simp only [List.countP_cons, hv_lt, ↓reduceDIte, hvp, reduceCtorEq, decide_false,
          Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih0
    | none =>
      simp only [List.countP_cons, hv_lt, ↓reduceDIte, hvp, decide_true, ↓reduceIte]
      rw [ih1, ih0]
      generalize vs.countP (fun w => if h : w < N then decide (p ⟨w, h⟩ = none) else false) = u'
      rcases zeros with _ | _ | zeros
      · rcases u' with _ | u'
        · cases hzp : p ⟨zIdx, hz⟩ <;> simp; ring
        · cases hzp : p ⟨zIdx, hz⟩ <;> simp [pow_succ] <;> field_simp <;> ring
      · simp [pow_succ]; field_simp
      · simp

/-- Standalone clause decision tree `L_C` over `k + 1` variables (`0..k-1` for `x_{i_1}..x_{i_k}`
and `k` for `z`, `main.tex:222`). -/
@[expose] def clauseTree (k : ℕ) : DecisionTree (Fin (k + 1)) Bool :=
  toFinTree (k + 1) (clauseTreeAux (List.range k) k 0)

/-- Predicate for a "good" partial input `p ∈ {1, ⊥}^{k+1}` to `L_C` (`main.tex:228-229`):
`z` is undefined and exactly one among `x_0, …, x_{k-1}` is undefined. -/
@[expose] def IsGoodClauseInput {k : ℕ} (p : PartialAssignment (Fin (k + 1))) : Prop :=
  p ⟨k, Nat.lt_succ_self k⟩ = none ∧
    (Finset.univ.filter fun i : Fin k => p i.castSucc = none).card = 1

/-- **Lemma `\ref{cases}` (good case, `main.tex:226-233`)**: if `p ∈ {1, ⊥}^{k+1}` is good, then
`L_C(p) = 3 / 4`. -/
theorem lemma_cases_good {k : ℕ} (p : PartialAssignment (Fin (k + 1)))
    (hp : IsOneBot p) (hgood : IsGoodClauseInput p) :
    evalProb (clauseTree k) p = 3 / 4 := by
  have h := evalProb_clauseTreeAux_exact (List.range k) k List.nodup_range
    (fun v hv => by have := List.mem_range.1 hv; omega) (Nat.lt_succ_self k)
    (by simp [List.mem_range]) p hp 0
  have hcnt : ((List.range k).countP fun v =>
      if h : v < k + 1 then decide (p ⟨v, h⟩ = none) else false) = 1 := by
    refine Eq.trans ?_ hgood.2
    rw [List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
    refine Finset.card_bij (fun v hv => ⟨v, List.mem_range.1 (List.mem_toFinset.1
      (Finset.mem_filter.1 hv).1)⟩) (fun v hv => ?_) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.val, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_range.2 i.isLt), by
        have hlt : i.val < k + 1 := by omega
        have heq : (⟨i.val, hlt⟩ : Fin (k + 1)) = i.castSucc := rfl
        rw [dite_eq_left hlt, heq]
        exact decide_eq_true (Finset.mem_filter.1 hi).2⟩, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hlt : v < k + 1 := by have := List.mem_range.1 (List.mem_toFinset.1 hv.1); omega
    have hv2 := hv.2
    rw [dite_eq_left hlt] at hv2
    exact of_decide_eq_true hv2
  rw [clauseTree]
  simp only [hcnt, hgood.1, ↓reduceIte] at h
  norm_num at h
  exact h

/-- Helper: `u / 2^u + 1 / 2^(u+1) ≤ 5 / 8` for all `u ≥ 2` (`main.tex:240`). -/
private theorem clause_bad_arith {u : ℕ} (hu : 2 ≤ u) :
    (u : ℝ) / (2 : ℝ) ^ u + 1 / (2 : ℝ) ^ (u + 1) ≤ 5 / 8 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu
  clear hu
  induction d with
  | zero => norm_num
  | succ d ih =>
    have hstep : ((2 + (d + 1) : ℕ) : ℝ) / (2 : ℝ) ^ (2 + (d + 1)) +
        1 / (2 : ℝ) ^ (2 + (d + 1) + 1) ≤
        ((2 + d : ℕ) : ℝ) / (2 : ℝ) ^ (2 + d) + 1 / (2 : ℝ) ^ (2 + d + 1) := by
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 + d) := by positivity
      have hrew1 : (2 : ℝ) ^ (2 + (d + 1)) = 2 * (2 : ℝ) ^ (2 + d) := by
        rw [show 2 + (d + 1) = (2 + d) + 1 by omega, pow_succ']
      have hrew2 : (2 : ℝ) ^ (2 + (d + 1) + 1) = 4 * (2 : ℝ) ^ (2 + d) := by
        rw [show 2 + (d + 1) + 1 = (2 + d) + 2 by omega, pow_add]; ring
      have hrew3 : (2 : ℝ) ^ (2 + d + 1) = 2 * (2 : ℝ) ^ (2 + d) := by rw [pow_succ']
      rw [hrew1, hrew2, hrew3]
      push_cast
      rw [← sub_nonneg]
      have hsimp : ((2 + (d : ℝ)) / (2 : ℝ) ^ (2 + d) + 1 / (2 * (2 : ℝ) ^ (2 + d))) -
          ((2 + ((d : ℝ) + 1)) / (2 * (2 : ℝ) ^ (2 + d)) + 1 / (4 * (2 : ℝ) ^ (2 + d))) =
          (2 * (d : ℝ) + 3) / (4 * (2 : ℝ) ^ (2 + d)) := by field_simp; ring
      rw [hsimp]
      positivity
    exact hstep.trans ih

/-- **Lemma `\ref{cases}` (bad case, `main.tex:226-233`)**: if `p ∈ {1, ⊥}^{k+1}` is bad, then
`L_C(p) ≤ 5 / 8`. -/
theorem lemma_cases_bad {k : ℕ} (p : PartialAssignment (Fin (k + 1)))
    (hp : IsOneBot p) (hbad : ¬ IsGoodClauseInput p) :
    evalProb (clauseTree k) p ≤ 5 / 8 := by
  have h := evalProb_clauseTreeAux_exact (List.range k) k List.nodup_range
    (fun v hv => by have := List.mem_range.1 hv; omega) (Nat.lt_succ_self k)
    (by simp [List.mem_range]) p hp 0
  set u := (List.range k).countP fun v =>
    if h : v < k + 1 then decide (p ⟨v, h⟩ = none) else false
  have hu_eq : u = (Finset.univ.filter fun i : Fin k => p i.castSucc = none).card := by
    simp only [u, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter]
    refine Finset.card_bij (fun v hv => ⟨v, List.mem_range.1 (List.mem_toFinset.1
      (Finset.mem_filter.1 hv).1)⟩) (fun v hv => ?_) (fun _ _ _ _ h => congrArg Fin.val h)
      (fun i hi => ⟨i.val, Finset.mem_filter.2 ⟨List.mem_toFinset.2 (List.mem_range.2 i.isLt), by
        have hlt : i.val < k + 1 := by omega
        have heq : (⟨i.val, hlt⟩ : Fin (k + 1)) = i.castSucc := rfl
        rw [dite_eq_left hlt, heq]
        exact decide_eq_true (Finset.mem_filter.1 hi).2⟩, rfl⟩)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    have hlt : v < k + 1 := by have := List.mem_range.1 (List.mem_toFinset.1 hv.1); omega
    have hv2 := hv.2
    rw [dite_eq_left hlt] at hv2
    exact of_decide_eq_true hv2
  rw [clauseTree, h]
  rcases u with _ | _ | u
  · split_ifs <;> norm_num
  · have hzne : p ⟨k, Nat.lt_succ_self k⟩ ≠ none := fun hz => hbad ⟨hz, hu_eq.symm⟩
    simp only [hzne, ↓reduceIte]
    norm_num
  · have hle : ((u + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + 2) +
        (if p ⟨k, Nat.lt_succ_self k⟩ = none then 1 / (2 : ℝ) ^ (u + 2 + 1) else 0) ≤
        ((u + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + 2) + 1 / (2 : ℝ) ^ (u + 2 + 1) := by
      split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (u + 2 + 1) by positivity]
    exact hle.trans (clause_bad_arith (by omega))

/-- Generalization of Lemma `\ref{cases}` to `toFinTree N (clauseTreeAux c zIdx 0)`. -/
theorem evalProb_clauseTreeAux_le_three_fourths {N : ℕ} (c : List ℕ) (zIdx : ℕ)
    (hnd : c.Nodup) (hc : ∀ v ∈ c, v < N) (hz : zIdx < N) (hzc : zIdx ∉ c)
    (p : PartialAssignment (Fin N)) (hp : IsOneBot p) :
    evalProb (toFinTree N (clauseTreeAux c zIdx 0)) p ≤ 3 / 4 := by
  rw [evalProb_clauseTreeAux_exact c zIdx hnd hc hz hzc p hp 0]
  set u := c.countP fun v => if h : v < N then decide (p ⟨v, h⟩ = none) else false
  rcases u with _ | _ | u
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num
  · have hle : ((u + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + 2) +
        (if p ⟨zIdx, hz⟩ = none then 1 / (2 : ℝ) ^ (u + 2 + 1) else 0) ≤
        ((u + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + 2) + 1 / (2 : ℝ) ^ (u + 2 + 1) := by
      split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (u + 2 + 1) by positivity]
    exact hle.trans ((clause_bad_arith (by omega)).trans (by norm_num))

/-- Bad-clause bound (`≤ 5 / 8`) for `toFinTree N (clauseTreeAux c zIdx 0)` whenever the count of
undefined variables in `c` is `≠ 1`. -/
theorem evalProb_clauseTreeAux_bad_of_ne_one {N : ℕ} (c : List ℕ) (zIdx : ℕ)
    (hnd : c.Nodup) (hc : ∀ v ∈ c, v < N) (hz : zIdx < N) (hzc : zIdx ∉ c)
    (p : PartialAssignment (Fin N)) (hp : IsOneBot p)
    (hne : (c.countP fun v => if h : v < N then decide (p ⟨v, h⟩ = none) else false) ≠ 1) :
    evalProb (toFinTree N (clauseTreeAux c zIdx 0)) p ≤ 5 / 8 := by
  rw [evalProb_clauseTreeAux_exact c zIdx hnd hc hz hzc p hp 0]
  set u := c.countP fun v => if h : v < N then decide (p ⟨v, h⟩ = none) else false
  rcases u with _ | _ | u
  · split_ifs <;> norm_num
  · exact absurd rfl hne
  · have hle : ((u + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + 2) +
        (if p ⟨zIdx, hz⟩ = none then 1 / (2 : ℝ) ^ (u + 2 + 1) else 0) ≤
        ((u + 2 : ℕ) : ℝ) / (2 : ℝ) ^ (u + 2) + 1 / (2 : ℝ) ^ (u + 2 + 1) := by
      split_ifs <;> linarith [show (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (u + 2 + 1) by positivity]
    exact hle.trans (clause_bad_arith (by omega))

/-- Good-clause equality (`= 3 / 4`) for `toFinTree N (clauseTreeAux c zIdx 0)`. -/
theorem evalProb_clauseTreeAux_good {N : ℕ} (c : List ℕ) (zIdx : ℕ)
    (hnd : c.Nodup) (hc : ∀ v ∈ c, v < N) (hz : zIdx < N) (hzc : zIdx ∉ c)
    (p : PartialAssignment (Fin N)) (hp : IsOneBot p) (hpz : p ⟨zIdx, hz⟩ = none)
    (h1 : (c.countP fun v => if h : v < N then decide (p ⟨v, h⟩ = none) else false) = 1) :
    evalProb (toFinTree N (clauseTreeAux c zIdx 0)) p = 3 / 4 := by
  rw [evalProb_clauseTreeAux_exact c zIdx hnd hc hz hzc p hp 0]
  simp only [h1, hpz, ↓reduceIte]
  norm_num

/-! ### Part 3: Central binomial bound and fat-word probability (`main.tex:275-282`) -/

/-- **Central binomial lower bound (`main.tex:279`)**: for every `l ≥ 1`,
`C(2l, l) / 2^(2l) ≥ 1 / (2 * √l)`. -/
theorem choose_two_mul_div_pow_ge {l : ℕ} (hl : 1 ≤ l) :
    1 / (2 * Real.sqrt (l : ℝ)) ≤ (Nat.choose (2 * l) l : ℝ) / (2 : ℝ) ^ (2 * l) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hl
  clear hl
  induction d with
  | zero => norm_num
  | succ d ih =>
    set n := 1 + d
    have hn : 1 ≤ n := by omega
    have hstep_nat : (n + 1) * Nat.choose (2 * (n + 1)) (n + 1) =
        (4 * n + 2) * Nat.choose (2 * n) n := by
      have hA : (n + 1) * Nat.choose (2 * n + 2) (n + 1) =
          (2 * n + 2) * Nat.choose (2 * n + 1) n := by
        have h1 := Nat.choose_succ_right_eq (2 * n + 2) n
        have h2 := Nat.choose_mul_succ_eq (2 * n + 1) n
        rw [show 2 * n + 1 + 1 = 2 * n + 2 by omega] at h2
        linarith
      have hB : (n + 1) * Nat.choose (2 * n + 1) n = (2 * n + 1) * Nat.choose (2 * n) n := by
        have h1 := Nat.choose_mul_succ_eq (2 * n) n
        rw [show 2 * n + 1 - n = n + 1 by omega] at h1
        linarith
      have hC : Nat.choose (2 * (n + 1)) (n + 1) = Nat.choose (2 * n + 2) (n + 1) := by
        congr 1
      rw [hC]
      nlinarith
    have hratio : ((Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (2 : ℝ) ^ (2 * (n + 1))) =
        ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
          ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) := by
      have hR : ((n : ℝ) + 1) * (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) =
          (4 * (n : ℝ) + 2) * (Nat.choose (2 * n) n : ℝ) := by exact_mod_cast hstep_nat
      have hpow : (2 : ℝ) ^ (2 * (n + 1)) = 4 * (2 : ℝ) ^ (2 * n) := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add]; ring
      rw [hpow]
      have hne1 : (2 : ℝ) ^ (2 * n) ≠ 0 := by positivity
      have hne2 : 2 * (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne1, hne2]
      linarith
    have hsqrt : Real.sqrt (n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) ≤
        (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by
      have h1 : 0 ≤ Real.sqrt (n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ) := by positivity
      have h2 : 0 ≤ (2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2) := by positivity
      rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
      apply Real.sqrt_le_sqrt
      rw [div_pow, div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      push_cast
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    change 1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ)) ≤
      (Nat.choose (2 * (n + 1)) (n + 1) : ℝ) / (2 : ℝ) ^ (2 * (n + 1))
    rw [hratio]
    calc 1 / (2 * Real.sqrt ((n + 1 : ℕ) : ℝ))
        = (Real.sqrt (n : ℝ) / Real.sqrt ((n + 1 : ℕ) : ℝ)) * (1 / (2 * Real.sqrt (n : ℝ))) := by
          have hsn : Real.sqrt (n : ℝ) ≠ 0 := by positivity
          have hsn1 : Real.sqrt ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          field_simp [hsn, hsn1]
      _ ≤ ((2 * (n : ℝ) + 1) / (2 * (n : ℝ) + 2)) *
            ((Nat.choose (2 * n) n : ℝ) / (2 : ℝ) ^ (2 * n)) :=
          mul_le_mul hsqrt ih (by positivity) (by positivity)

/-- Lower bound on the fat-word probability when at least one `y`-coordinate is fixed to `true`
(`main.tex:275-281`): `Pr[fat] ≥ 1 / 2 + C(2l, l) / (2 * 2^(2l))`. -/
theorem prob_fat_ge_of_one_fixed {l : ℕ}
    (py : PartialAssignment (Fin (2 * l + 1))) (hpy : IsOneBot py)
    (hfix : ∃ j : Fin (2 * l + 1), py j = some true) :
    (1 : ℝ) / 2 + (Nat.choose (2 * l) l : ℝ) / (2 * (2 : ℝ) ^ (2 * l)) ≤
      (((completions py).filter fun w =>
        l + 1 ≤ (Finset.univ.filter fun j : Fin (2 * l + 1) => w j = true).card).card : ℝ) /
        ((completions py).card : ℝ) := by
  classical
  -- Step 1: monotonicity — fixing more coordinates to `true` only increases `Pr[fat]`
  -- Prove by comparing `py` with `py₀ := fun j => if j = j₀ then some true else none`.
  obtain ⟨j₀, hj₀⟩ := hfix
  let py₀ : PartialAssignment (Fin (2 * l + 1)) := fun j => if j = j₀ then some true else none
  have hmono : ∀ (q : PartialAssignment (Fin (2 * l + 1))), IsOneBot q → q j₀ = some true →
      (((completions py₀).filter fun w =>
        l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
        ((completions py₀).card : ℝ) ≤
      (((completions q).filter fun w =>
        l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
        ((completions q).card : ℝ) := by
    intro q hq hqj0
    -- Represent `evalProb` of the fat-indicator tree via `completions`!
    -- Even simpler: prove directly by induction on `k := #{j | q j = some true} - 1`!
    have hstep : ∀ (q₁ : PartialAssignment (Fin (2 * l + 1))) (j₁ : Fin (2 * l + 1)),
        q₁ j₁ = none →
        let q₂ := Function.update q₁ j₁ (some true)
        (((completions q₁).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
          ((completions q₁).card : ℝ) ≤
        (((completions q₂).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
          ((completions q₂).card : ℝ) := by
      intro q₁ j₁ hq1
      let q₂ := Function.update q₁ j₁ (some true)
      let q₃ := Function.update q₁ j₁ (some false)
      have hcard : (completions q₁).card = 2 * (completions q₂).card ∧
          (completions q₃).card = (completions q₂).card := by
        have hset2 : (Finset.univ.filter fun j => q₂ j = none) =
            (Finset.univ.filter fun j => q₁ j = none).erase j₁ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, q₂]
          by_cases h : j = j₁ <;> simp [h]
        have hset3 : (Finset.univ.filter fun j => q₃ j = none) =
            (Finset.univ.filter fun j => q₁ j = none).erase j₁ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, q₃]
          by_cases h : j = j₁ <;> simp [h]
        have hmem : j₁ ∈ Finset.univ.filter fun j => q₁ j = none :=
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hq1⟩
        rw [card_completions_eq_two_pow, card_completions_eq_two_pow, card_completions_eq_two_pow,
          hset2, hset3, Finset.card_erase_of_mem hmem]
        have hpos : 1 ≤ (Finset.univ.filter fun j => q₁ j = none).card :=
          Finset.card_pos.2 ⟨j₁, hmem⟩
        exact ⟨by rw [← pow_succ', Nat.sub_add_cancel hpos], rfl⟩
      have hpart : (completions q₁) = completions q₃ ∪ completions q₂ := by
        ext w
        rw [Finset.mem_union, mem_completions_iff, mem_completions_iff, mem_completions_iff]
        constructor
        · intro h
          cases hw : w j₁
          · left; intro j b hj; by_cases hji : j = j₁
            · subst hji
              simp only [q₃, Function.update_self, Option.some.injEq] at hj; exact hj ▸ hw
            · simp only [q₃, Function.update_of_ne hji] at hj; exact h j b hj
          · right; intro j b hj; by_cases hji : j = j₁
            · subst hji
              simp only [q₂, Function.update_self, Option.some.injEq] at hj; exact hj ▸ hw
            · simp only [q₂, Function.update_of_ne hji] at hj; exact h j b hj
        · rintro (h | h) j b hj <;>
          · by_cases hji : j = j₁
            · subst hji; simp [hq1] at hj
            · exact h j b (by simp [q₂, q₃, hji, hj])
      have hdisj : Disjoint (completions q₃) (completions q₂) := by
        rw [Finset.disjoint_left]
        intro w hw3 hw2
        have h3 := (mem_completions_iff.1 hw3) j₁ false (by simp [q₃])
        have h2 := (mem_completions_iff.1 hw2) j₁ true (by simp [q₂])
        rw [h3] at h2; simp at h2
      have hfat_le : ((completions q₃).filter fun w =>
            l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card ≤
          ((completions q₂).filter fun w =>
            l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card := by
        refine Finset.card_le_card_of_injOn (fun w => Function.update w j₁ true)
          (fun w hw => ?_) (fun w₁ hw₁ w₂ hw₂ h => ?_)
        · obtain ⟨hw3, hfat⟩ := Finset.mem_filter.1 hw
          refine Finset.mem_filter.2 ⟨mem_completions_iff.2 fun j b hj => ?_, ?_⟩
          · by_cases hji : j = j₁
            · subst hji; simp only [q₂, Function.update_self, Option.some.injEq] at hj; simp [← hj]
            · simp only [q₂, Function.update_of_ne hji] at hj ⊢
              exact (mem_completions_iff.1 hw3) j b (by simp [q₃, hji, hj])
          · refine hfat.trans (Finset.card_le_card fun j hj => ?_)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            by_cases hji : j = j₁
            · subst hji; simp
            · simp [hji, hj]
        · funext j
          by_cases hji : j = j₁
          · subst hji
            have h1 := (mem_completions_iff.1 (Finset.mem_filter.1 hw₁).1) j false (by simp [q₃])
            have h2 := (mem_completions_iff.1 (Finset.mem_filter.1 hw₂).1) j false (by simp [q₃])
            exact h1.trans h2.symm
          · have := congrFun h j; simpa [hji] using this
      dsimp only
      change (((completions q₁).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
          ((completions q₁).card : ℝ) ≤
        (((completions q₂).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
          ((completions q₂).card : ℝ)
      rw [hcard.1, hpart, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj),
        Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
      have hpos : (0 : ℝ) < (completions q₂).card := Nat.cast_pos.2 (card_completions_pos q₂)
      have hleR : (((completions q₃).filter fun w =>
            l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) ≤
          (((completions q₂).filter fun w =>
            l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) :=
        Nat.cast_le.2 hfat_le
      rw [div_le_div_iff₀ (by positivity) hpos]
      nlinarith
    -- Induction on `S := {j | q j = some true ∧ j ≠ j₀}`
    let S := Finset.univ.filter fun j : Fin (2 * l + 1) => q j = some true ∧ j ≠ j₀
    have haux : ∀ (T : Finset (Fin (2 * l + 1))) (r : PartialAssignment (Fin (2 * l + 1))),
        IsOneBot r → r j₀ = some true →
        (Finset.univ.filter fun j => r j = some true ∧ j ≠ j₀) = T →
        (((completions py₀).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
          ((completions py₀).card : ℝ) ≤
        (((completions r).filter fun w =>
          l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card : ℝ) /
          ((completions r).card : ℝ) := by
      intro T
      induction T using Finset.induction with
      | empty =>
        intro r hr hr0 hT
        have hreq : r = py₀ := by
          funext j
          by_cases hj : j = j₀
          · subst hj; simp [py₀, hr0]
          · simp only [py₀, hj, ↓reduceIte]
            cases hrj : r j with
            | none => rfl
            | some b =>
              cases b
              · exact absurd hrj (hr j)
              · exfalso
                have : j ∈ (∅ : Finset (Fin (2 * l + 1))) :=
                  hT ▸ Finset.mem_filter.2 ⟨Finset.mem_univ _, hrj, hj⟩
                exact Finset.notMem_empty _ this
        rw [hreq]
      | insert a T ha ih =>
        intro r hr hr0 hT
        have ha_mem : a ∈ Finset.univ.filter fun j => r j = some true ∧ j ≠ j₀ :=
          hT ▸ Finset.mem_insert_self _ _
        obtain ⟨hra, hane⟩ := (Finset.mem_filter.1 ha_mem).2
        let r' := Function.update r a none
        have hr' : IsOneBot r' := fun j => by
          by_cases hja : j = a
          · subst hja; simp [r']
          · simpa [r', hja] using hr j
        have hr'0 : r' j₀ = some true := by simp [r', hane.symm, hr0]
        have hr'T : (Finset.univ.filter fun j => r' j = some true ∧ j ≠ j₀) = T := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, r']
          by_cases hja : j = a
          · subst hja; simp [ha]
          · have : j ∈ insert a T ↔ j ∈ T := by simp [hja]
            rw [← this, ← hT]
            simp [hja]
        have hupd : Function.update r' a (some true) = r := by
          funext j; by_cases hja : j = a <;> simp [r', hja, hra]
        have h1 := ih r' hr' hr'0 hr'T
        have h2 := hstep r' a (by simp [r'])
        rw [hupd] at h2
        exact h1.trans h2
    exact haux S q hq hqj0 rfl
  refine (le_trans ?_ (hmono py hpy hj₀))
  -- Step 2: exact computation for `py₀` (only `j₀` fixed to `true`, remaining `2l` free)
  have hcard0 : (completions py₀).card = 2 ^ (2 * l) := by
    rw [card_completions_eq_two_pow]
    have hset : (Finset.univ.filter fun j : Fin (2 * l + 1) => py₀ j = none) =
        Finset.univ.erase j₀ := by
      ext j; simp [py₀]
    rw [hset, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    simp
  -- Biject `completions py₀` with `Fin (2 * l) → Bool` via `Fin.insertNth j₀ true`
  let ins : (Fin (2 * l) → Bool) → (Fin (2 * l + 1) → Bool) :=
    fun u => j₀.insertNth (α := fun _ => Bool) true u
  have hins_mem : ∀ u, ins u ∈ completions py₀ := fun u => by
    rw [mem_completions_iff]
    intro j b hj
    by_cases h : j = j₀
    · subst h
      simp only [py₀, ↓reduceIte, Option.some.injEq] at hj
      simp [ins, ← hj]
    · simp [py₀, h] at hj
  have hins_inj : Function.Injective ins := fun u₁ u₂ h =>
    funext fun i => by
      have := congrFun h (j₀.succAbove i)
      simpa [ins] using this
  have hins_cnt : ∀ u, (Finset.univ.filter fun j : Fin (2 * l + 1) => ins u j = true).card =
      (Finset.univ.filter fun i : Fin (2 * l) => u i = true).card + 1 := fun u => by
    have hset : (Finset.univ.filter fun j : Fin (2 * l + 1) => ins u j = true) =
        insert j₀ ((Finset.univ.filter fun i : Fin (2 * l) => u i = true).map
          ⟨j₀.succAbove, j₀.succAbove_right_injective⟩) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      by_cases hj : j = j₀
      · subst hj; simp [ins]
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        simp [ins, hj]
    rw [hset, Finset.card_insert_of_notMem, Finset.card_map]
    simp [Fin.succAbove_ne]
  have hfat_eq : ((completions py₀).filter fun w =>
        l + 1 ≤ (Finset.univ.filter fun j => w j = true).card).card =
      (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        l ≤ (Finset.univ.filter fun i => u i = true).card).card := by
    refine Finset.card_bij (fun w hw => fun i => w (j₀.succAbove i)) (fun w hw => ?_)
      (fun w₁ hw₁ w₂ hw₂ h => ?_) (fun u hu => ⟨ins u, ?_, funext fun i => by simp [ins]⟩)
    · obtain ⟨hw0, hfat⟩ := Finset.mem_filter.1 hw
      have hwj0 : w j₀ = true := (mem_completions_iff.1 hw0) j₀ true (by simp [py₀])
      have hrew : ins (fun i => w (j₀.succAbove i)) = w := by
        funext j
        by_cases hj : j = j₀
        · subst hj; simp [ins, hwj0]
        · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; simp [ins]
      have hc := hins_cnt (fun i => w (j₀.succAbove i))
      rw [hrew] at hc
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      dsimp only at hc ⊢
      omega
    · funext j
      by_cases hj : j = j₀
      · subst hj
        have h1 := (mem_completions_iff.1 (Finset.mem_filter.1 hw₁).1) j true (by simp [py₀])
        have h2 := (mem_completions_iff.1 (Finset.mem_filter.1 hw₂).1) j true (by simp [py₀])
        exact h1.trans h2.symm
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj; exact congrFun h i
    · refine Finset.mem_filter.2 ⟨hins_mem u, ?_⟩
      rw [hins_cnt u]
      have := (Finset.mem_filter.1 hu).2
      omega
  -- Count `#{u : Fin (2 * l) → Bool | l ≤ count u}` via complement symmetry (`u ↦ !u`)
  have hge_le : (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        l ≤ (Finset.univ.filter fun i => u i = true).card).card +
      (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        l ≤ (Finset.univ.filter fun i => u i = true).card).card =
      2 ^ (2 * l) + (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        (Finset.univ.filter fun i => u i = true).card = l).card := by
    have hcompl_card : ∀ u : Fin (2 * l) → Bool,
        (Finset.univ.filter fun i => (!u i) = true).card +
          (Finset.univ.filter fun i => u i = true).card = 2 * l := fun u => by
      have hpart : (Finset.univ.filter fun i : Fin (2 * l) => (!u i) = true) ∪
          (Finset.univ.filter fun i : Fin (2 * l) => u i = true) = Finset.univ := by
        ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        cases u i <;> simp
      have hdisj : Disjoint (Finset.univ.filter fun i : Fin (2 * l) => (!u i) = true)
          (Finset.univ.filter fun i : Fin (2 * l) => u i = true) := by
        rw [Finset.disjoint_left]; intro i h1 h2
        have hb1 := (Finset.mem_filter.1 h1).2
        have hb2 := (Finset.mem_filter.1 h2).2
        rw [hb2] at hb1; simp at hb1
      rw [← Finset.card_union_of_disjoint hdisj, hpart, Finset.card_univ, Fintype.card_fin]
    have hbij_le : (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          (Finset.univ.filter fun i => u i = true).card ≤ l).card =
        (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          l ≤ (Finset.univ.filter fun i => u i = true).card).card := by
      refine Finset.card_bij (fun u _ => fun i => !u i) (fun u hu => ?_)
        (fun u₁ _ u₂ _ h => funext fun i => by
          have := congrFun h i; cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all)
        (fun u hu => ⟨fun i => !u i, ?_, funext fun i => by simp⟩)
      · have hle := (Finset.mem_filter.1 hu).2
        have hc := hcompl_card u
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega
      · have hge := (Finset.mem_filter.1 hu).2
        have hc := hcompl_card u
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        dsimp only; omega
    have hunion : (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          l ≤ (Finset.univ.filter fun i => u i = true).card) ∪
        (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          (Finset.univ.filter fun i => u i = true).card ≤ l) = Finset.univ := by
      ext u; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      omega
    have hinter : (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          l ≤ (Finset.univ.filter fun i => u i = true).card) ∩
        (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          (Finset.univ.filter fun i => u i = true).card ≤ l) =
        Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          (Finset.univ.filter fun i => u i = true).card = l := by
      ext u; simp only [Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have huc := Finset.card_union_add_card_inter
      (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        l ≤ (Finset.univ.filter fun i => u i = true).card)
      (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        (Finset.univ.filter fun i => u i = true).card ≤ l)
    rw [hbij_le, hunion, hinter, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin] at huc
    exact huc.symm
  have hmid : (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        (Finset.univ.filter fun i => u i = true).card = l).card = Nat.choose (2 * l) l := by
    have hpow := Finset.card_powersetCard l (Finset.univ : Finset (Fin (2 * l)))
    rw [Finset.card_univ, Fintype.card_fin] at hpow
    rw [← hpow]
    refine Finset.card_bij (fun u _ => Finset.univ.filter fun i => u i = true)
      (fun u hu => Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hu).2⟩)
      (fun u₁ _ u₂ _ h => funext fun i => by
        have := Finset.ext_iff.1 h i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
        cases h1 : u₁ i <;> cases h2 : u₂ i <;> simp_all)
      (fun S hS => ⟨fun i => decide (i ∈ S),
        Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_powersetCard.1 hS).2⟩, by ext i; simp⟩)
  rw [hfat_eq, hcard0]
  have hR : (2 : ℝ) * ((Finset.univ.filter fun u : Fin (2 * l) → Bool =>
        l ≤ (Finset.univ.filter fun i => u i = true).card).card : ℝ) =
      (2 : ℝ) ^ (2 * l) + (Nat.choose (2 * l) l : ℝ) := by
    rw [← hmid]
    have : 2 * (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          l ≤ (Finset.univ.filter fun i => u i = true).card).card =
        2 ^ (2 * l) + (Finset.univ.filter fun u : Fin (2 * l) → Bool =>
          (Finset.univ.filter fun i => u i = true).card = l).card := by omega
    exact_mod_cast this
  have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 * l) := by positivity
  rw [Nat.cast_pow, Nat.cast_ofNat]
  linarith [show (((Finset.univ.filter fun u : Fin (2 * l) → Bool =>
      l ≤ (Finset.univ.filter fun i => u i = true).card).card : ℝ) / (2 : ℝ) ^ (2 * l)) =
      (1 : ℝ) / 2 + (Nat.choose (2 * l) l : ℝ) / (2 * (2 : ℝ) ^ (2 * l)) by
    field_simp; linarith]


end Papers.arxiv_2304_02781
